// Source-package checks. Editorial review is still needed for rights and credit.
import assert from 'node:assert/strict';
import {execFileSync} from 'node:child_process';
import {createHash} from 'node:crypto';
import {readFileSync} from 'node:fs';
import {packageText,selectedFiles,views} from './Snapshot.mjs';

const read=p=>readFileSync(p,'utf8').replaceAll('\r\n','\n');
const digest=s=>createHash('sha256').update(s).digest('hex');
// SHA-256 of the words in https://www.apache.org/licenses/LICENSE-2.0.txt
// in source order, with whitespace runs replaced by one ASCII space.
const canonical='0ffddef9e48f8a09aed5caf2d44f7ba1c1be2d9b8e0a6f693b1635b2d5566645';
function license(text){
  assert.equal(digest(text.trim().split(/\s+/u).join(' ')),canonical,'Changed Apache-2.0 terms');
}
function citation(cff,config){
  const version=config.match(/^version = "([^"]+)"$/m)?.[1];
  assert.ok(version && config.includes('license = "Apache-2.0"'),'Missing package metadata');
  for(const line of ['cff-version: 1.2.0','type: software','version: "'+version+'"',
      'license: Apache-2.0','repository-code: "https://github.com/Flamel-NW/PhilLib"']){
    assert.equal(cff.split('\n').filter(l=>l.startsWith(line.split(':')[0]+':')).join('\n'),line,
      'Missing or ambiguous citation field '+line.split(':')[0]);
  }
  const authors=cff.match(/^authors:\n(?:[ \t].*(?:\n|$))+/gm);
  assert.deepEqual(authors?.map(s=>s.trimEnd()),[
    'authors:\n  - family-names: "Zheng"\n    given-names: "Xiuyuan"'
  ],'Check the first-stage software author and the order of the name fields');
  return version;
}
// Validate the specific tag and calendar date chosen by the maintainer.
// The ordinary development checks also exercise this path with synthetic inputs.
function release(version,date,source){
  assert.match(version??'',/^(0|[1-9]\d*)(\.(0|[1-9]\d*)){2}$/,'Expected a numeric version');
  const day = new Date(date);
  assert.ok(/^\d{4}-\d\d-\d\d$/.test(date) && Number.isFinite(day.getTime()) &&
    day.toISOString().slice(0,10)===date,'Expected a calendar date');
  const tags='https://github.com/Flamel-NW/PhilLib/releases/tag/';
  const url=tags+version;
  const field=(file,pattern,expected)=>assert.deepEqual(source(file).split('\n').filter(s=>pattern.test(s)),
    [expected],'Check '+file+' for '+expected);
  field('lakefile.toml',/^version\s*=/,'version = "'+version+'"');
  field('CITATION.cff',/^version:/,'version: "'+version+'"');
  field('CITATION.cff',/^date-released:/,'date-released: '+date);
  assert.equal(source('CHANGELOG.md').match(/^## .+$/m)?.[0],
    '## ['+version+']('+url+') · '+date,'Check the current changelog entry');
  const guide=source('README.md');
  // Check the introduction and the Lake installation section independently.
  const [intro,...sections]=guide.split(/^## /m);
  for(const section of [intro,sections.find(s=>/^rev\s*=/m.test(s))]){
    const links=[...(section??'').matchAll(/\]\(([^)\n]+)\)/g)].map(m=>m[1]);
    assert.deepEqual(links.filter(link=>link.startsWith(tags)),[url],'Check README release link');
  }
  assert.ok(!/\bunreleased\b/i.test(guide),'Check README release status');
  field('README.md',/^git clone /,'git clone --branch '+version+' --depth 1 https://github.com/Flamel-NW/PhilLib.git PhilLib');
  field('README.md',/^rev\s*=/,'rev = "'+version+'"');
  assert.ok(source('docs/Mathlib.md').match(/^## .+$/m)?.[0].endsWith(' '+version),'Check Mathlib guide version');
}

function testRelease(){
  const version='1.2.3', date='2000-02-29', url='https://github.com/Flamel-NW/PhilLib/releases/tag/'+version;
  const sample={
    'lakefile.toml':'version = "1.2.3"',
    'CITATION.cff':'version: "1.2.3"\ndate-released: '+date,
    'CHANGELOG.md':'## [1.2.3]('+url+') · '+date+'\n## Earlier entry',
    'README.md':['**1.2.3** [Release notes]('+url+')','## Install',
      '[source archive]('+url+')','git clone --branch 1.2.3 --depth 1 https://github.com/Flamel-NW/PhilLib.git PhilLib',
      'rev = "1.2.3"'].join('\n'),
    'docs/Mathlib.md':'## Integration with 1.2.3'
  };
  const source=p=>sample[p];
  release(version,date,source);
  assert.throws(()=>release(version+'-dev',date,source),/numeric/);
  assert.throws(()=>release(version,'2001-02-29',source),/calendar/);
  for(const file of Object.keys(sample))
    assert.throws(()=>release(version,date,p=>p===file?source(p).replaceAll(version,'1.2.2'):source(p)));
  for(const key of ['--branch 1.2.3','rev = "1.2.3"','date-released: '+date])
    assert.throws(()=>release(version,date,p=>source(p).replace(key,'stale')));
  for(const label of ['Release notes','source archive']){
    const link='['+label+']('+url+')';
    const stale=source('README.md').replace(link,link.replace(version,'1.2.2'));
    const guide=stale+'\n## Elsewhere\n[Another link]('+url+')';
    assert.throws(()=>release(version,date,p=>p==='README.md'?guide:source(p)),/release link/);
  }
}

function screen(file,text){
  assert.ok(!/[\w.+-]@[\w.-]+\.[a-z]{2,}\b/i.test(text),'Review contact details in '+file);
  assert.ok(!/-----BEGIN (?:RSA |EC |OPENSSH )?PRIVATE KEY-----|github_pat_[A-Za-z0-9_]{20,}|gh[pousr]_[A-Za-z0-9]{32,}/.test(text),
    'Inspect potential credential in '+file);
  assert.ok(!/(?:[A-Z]:[\\/](?:Users|Documents)[\\/]|\/root\/workspace\/)/i.test(text),
    'Inspect machine path in '+file);
}
const proposal=new Map(selectedFiles('.','preview'));
for(const file of ['LICENSE','CREDITS.md','CITATION.cff','docs/Reproduction.md','docs/ReviewGuide.md'])
  assert.ok(proposal.has(file),'Missing distribution file '+file);
license(read('LICENSE'));
assert.ok(read('README.md').includes('[Xiuyuan Zheng](CREDITS.md)') &&
  read('CREDITS.md').includes('**Xiuyuan Zheng** (Flamel-NW) founded PhilLib') &&
  read('CREDITS.md').includes('Copyright 2026 Xiuyuan Zheng'),'Check founder attribution');
const version=citation(read('CITATION.cff'),read('lakefile.toml'));
assert.ok(read('README.md').includes('**'+version+'**'),'Check README version');
testRelease();
const args=process.argv.slice(2);
if(args.length) {
  assert.ok(args.length===3 && args[0]==='--release','Usage: CheckDistribution.mjs [--release X.Y.Z YYYY-MM-DD]');
  release(args[1],args[2],read);
  // Preserve immutable historical examples and baseline files.
  for(const file of ['README.md','docs/Mathlib.md','docs/CaseRegister.md',...views.map(v=>'docs/'+v)])
    assert.ok(!read(file).includes(args[1]+'-dev'),'Development metadata in '+file);
  execFileSync(process.execPath,['scripts/BuildDocs.mjs','--check'],{stdio:'inherit',windowsHide:true});
}
for(const file of proposal.keys())screen(file,packageText('.',file));
assert.throws(()=>license(read('LICENSE').replace('patent','changed')),/Changed Apache/);
assert.throws(()=>citation(read('CITATION.cff')+'\nlicense: other',read('lakefile.toml')),/ambiguous/);
assert.throws(()=>citation(read('CITATION.cff').replace('given-names: "Xiuyuan"','given-names: "Zheng"'),
  read('lakefile.toml')),/software author/);
assert.throws(()=>screen('sample','person'+'@'+'example.org'),/contact/);
assert.throws(()=>screen('sample','github_pat_'+'x'.repeat(32)),/credential/);
assert.throws(()=>screen('sample','/root/'+'workspace/'+'private'),/machine path/);
console.log('Checked the Apache-2.0 text, citation fields and %d proposed files.',proposal.size);
