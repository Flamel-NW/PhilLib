// Audit the bytes being shared. Never echo a matching line or a Git error buffer.
import assert from 'node:assert/strict';
import {execFileSync} from 'node:child_process';
import {createHash} from 'node:crypto';
import {existsSync,readFileSync} from 'node:fs';
import {resolve} from 'node:path';
import {fileURLToPath} from 'node:url';
import {checkReviewRegister} from './ReviewEvidence.mjs';

const inventory='catalog/distribution.json';
const decoder=new TextDecoder('utf-8',{fatal:true});
const decode=b=>typeof b==='string'?b:decoder.decode(b);
const register='catalog/reviews.json';
const form='docs/reviews/README.md';
// Update only after reviewing the complete blank form. Keep prior versions
// for the history check. Hash normalized bytes so CRLF checkouts agree.
const blankForms=new Set([
  'd87d6bdc42640857cc1dd019ecad8a8456a188b0dd2537553dc12c8f80163c65',
  'b13b9e1c0ef7fd4c04f8cf55ddc6f9837f6cc2e87f88b82ff5e1c34adf3cbf2b'
]);
const escape=/%[0-9a-f]{2}/i;
function normalized(s) {
  for(let depth=0; ; depth++) {
    s=s.normalize('NFKC').replace(/[\u200b-\u200f\ufeff]/g,'');
    if(!escape.test(s))return s.replace(/[\\\u2215\u2044]/g,'/');
    if(depth===4)throw Error('Excessive encoding');
    // A malformed escape elsewhere in the text must not mask a link.
    s=s.replace(/(?:%[0-9a-f]{2})+/gi,run=>Buffer.from(run.replaceAll('%',''),'hex').toString('utf8'));
  }
}
const protectedName=/(?:^|\/)(?:roadmap|vision|development|opensource|originality|publication|release|materials|relatedwork|outreach|promotion|publicity|internal[-_ ]assessment)(?:[-_. ][^/]*)?\.(?:md|txt|html|json|rst)$/i;
const confidential=/(?:^|\/)(?:private|\.private|internal|outreach|promotion|drafts|docs\/research)(?:\/|$)/i;
const versionedRecord=/\b(?:fidelity|applications|integration|development|release(?:[-_. ](?:audit|checks|readiness))?)[-_. ]v?\d[\w.-]*\.(?:md|txt|html|json|rst)\b/i;
const rules=[
  ['internal record',versionedRecord],
  ['private reference',/(?:^|[\/\s("'<>\x60=])(?:\.?private|internal|outreach|promotion|drafts|docs\/research)\/(?=[^\s\x60])/im],
  ['local research directory',/(?:^|[\s("'<>\x60=])(?:\.{0,2}\/)*research\/(?=[^\s\x60])/im],
  ['private directory link',/(?:\]\(|\b(?:href|src)\s*=\s*["']|https?:\/\/)(?:[^\s\x60"'<>)]*\/)?(?:\.?private|internal|outreach|promotion|drafts|docs\/research)(?=\/|[?#)"']|$)/im],
  ['internal document',/\b(?:roadmap|vision|opensource|originality|publication|release(?:[-_. ](?:audit|checks|readiness))?|materials|relatedwork)\.md\b/i],
  ['planning material',/(?:^|[\s"'<>#*\x60])(?:roadmap|outreach|publicity|marketing|promotion(?:al)? (?:plan|material|copy)|(?:community|development|publication|publishing|release|launch|academic|research|submission) (?:plan|strategy|schedule)|research papers and preprints|paper and preprint|publication (?:potential|decision|tests)|originality assessment|research positioning|private research record|internal (?:assessment|evaluation)|not for (?:publication|distribution)|confidential draft)\b/i],
  ['internal survey',/\bgithub repository search\.\s+public results only\b/i],
  ['submission instructions',/\b(?:send|submit|pitch|forward)\s+(?:(?:the|our|this|a)\s+)?(?:manuscript|preprint|paper|abstract|press release)\s+to\b/i],
  ['nonpublic dossier',/\[(?:investigation|research assessment|assessment)\]\(\.\.\/ResearchScope\.md\)/i],
  ['local path',/(?:\b[A-Z]:\/+(?:users|documents)\/|(?:^|[\s("'<>\x60=])\/(?:Users|home)\/[\w.-]+\/|\/root\/workspace\/)/im],
  ['contact information',/\b[\w.+-]{1,64}@[\w.-]{1,200}\.[a-z]{2,}\b/i],
  ['possible credential',/-----BEGIN (?:RSA |EC |OPENSSH )?PRIVATE KEY-----|github_pat_[A-Za-z0-9_]{20,}|gh[pousr]_[A-Za-z0-9]{32,}/]
];

function pathReason(file) {
  let path;
  try { path=normalized(file); } catch { return 'invalid path'; }
  if(!path || path.startsWith('/') || /[\x00-\x1f\x7f]/.test(path) ||
      path.split('/').some(p=>!p || /[. ]$/.test(p)))return 'invalid path';
  if(confidential.test(path) || protectedName.test(path) || versionedRecord.test(path))return 'internal path';
  if(/(?:^|\/)reviews\//i.test(path) && file!==form)return 'review evidence';
  if(path.toLowerCase()===register && file!==register)return 'noncanonical register';
}

function contentReason(data,file) {
  let text;
  try { text=decode(data); } catch { return 'invalid UTF-8'; }
  if(file===register) {
    try { checkReviewRegister(text); } catch { return 'invalid public review'; }
  }
  if(file===form && !blankForms.has(createHash('sha256').update(text.replaceAll('\r\n','\n')).digest('hex')))
    return 'unverified review form';
  if(text.includes('\0'))return 'binary content';
  // An exclusion rule can name the very file that it excludes.
  if(file==='.gitignore')text=text.split(/\r?\n/).filter(line=>
    !/^\/?(?:docs\/)?[\w.*-]+\.md$/i.test(line)).join('\n');
  if(file==='.gitattributes')text=text.replace(/^private\/\*\* export-ignore\r?$/gm,'');
  try { text=normalized(text); } catch { return 'excessive encoding'; }
  return rules.find(([,pattern])=>pattern.test(text))?.[0];
}

// The same check runs before a source-only export and on Git objects.
export function checkPublic(paths,read,{legacy=false,cache}={}) {
  const issues=[];
  const reject=(path,reason)=>issues.push(JSON.stringify(path)+' ('+reason+')');
  const files=new Set(paths);
  if(files.size!==paths.length)throw Error('Repeated public path');
  if(files.has(inventory)) {
    let list;
    try {list=JSON.parse(decode(read(inventory)));} catch {throw Error('Invalid public inventory');}
    if(!Array.isArray(list) || list.some((p,i)=>typeof p!=='string' || (i && p<=list[i-1])))
      throw Error('Expected a sorted, unique public inventory');
    const allowed=new Set(list);
    for(const path of files)if(!allowed.has(path))reject(path,'outside public inventory');
    if(list.some(p=>!files.has(p)))reject(inventory,'listed file missing');
  } else if(!legacy || files.has('scripts/Snapshot.mjs') || files.has('scripts/CheckPrivacy.mjs'))
    throw Error('Missing public inventory');
  for(const path of files) {
    const blocked=pathReason(path);
    if(blocked){reject(path,blocked);continue;}
    const bytes=read(path);
    const shared=!['.gitignore','.gitattributes',register,form].includes(path);
    const reason=shared && cache?.has(bytes)?cache.get(bytes):contentReason(bytes,path);
    if(shared)cache?.set(bytes,reason);
    if(reason)reject(path,reason);
  }
  if(issues.length)throw Error('Public checks failed: '+issues.slice(0,20).join(', '));
}

const git=(args,input)=>execFileSync('git',['--no-replace-objects',...args],
  {input,stdio:'pipe',maxBuffer:128*1024*1024,windowsHide:true});
const output=args=>decode(git(args)).trimEnd();
const blobs=new Map();
const scanned=new Map();
function checkTree(rev,legacy=false) {
  const listing=rev?['ls-tree','-rz',rev]:['ls-files','--stage','-z'];
  const entries=new Map();
  for(const row of decode(git(listing)).split('\0')) {
    if(!row)continue;
    const entry=/^100(?:644|755) (?:blob )?([0-9a-f]+)(?: 0)?\t([\s\S]+)$/.exec(row);
    if(!entry)throw Error('Nonregular file, submodule or unresolved merge');
    entries.set(entry[2],entry[1]);
  }
  // Read by object ID. An unstaged edit cannot mask the indexed content.
  const missing=[...new Set(entries.values())].filter(id=>!blobs.has(id));
  if(missing.length) {
    const data=git(['cat-file','--batch'],missing.join('\n')+'\n');
    let i=0;
    for(const id of missing) {
      const end=data.indexOf(10,i);
      const [oid,kind,size]=data.toString('ascii',i,end).split(' ');
      i=end+1;
      if(oid!==id || kind!=='blob' || !/^\d+$/.test(size) || data[i+Number(size)]!==10)
        throw Error('Cannot read a public Git object');
      blobs.set(id,data.subarray(i,i+Number(size)));
      i+=Number(size)+1;
    }
  }
  checkPublic([...entries.keys()],path=>{
    const id=entries.get(path), data=blobs.get(id);
    // Only the unchanged 0.3.0 checker has this literal negative fixture.
    // Scan the remaining bytes and check every edited or relocated copy in full.
    if(path==='scripts/CheckPrivacy.mjs' && id==='3dbce6fb3fb90d7353644d72c5b84432448158a4')
      return decode(data).replace('docs/PRI'+'VATE/x','');
    return data;
  },{legacy,cache:scanned});
  return entries.size;
}

function checkHistory(refs) {
  if(output(['rev-parse','--is-shallow-repository'])!=='false')
    throw Error('History audit requires a complete clone');
  if(refs.length===1 && refs[0]==='--all') {
    refs=output(['for-each-ref','--format=%(refname)','refs/heads','refs/remotes','refs/tags']).split('\n').filter(Boolean);
    // A CI checkout can point directly to a merge commit outside named branches.
    if(output(['rev-parse','--symbolic-full-name','HEAD'])==='HEAD')refs.push('HEAD');
  }
  const tips=new Set();
  for(const ref of refs) {
    const oid=output(['rev-parse','--verify','--end-of-options',ref]);
    if(output(['cat-file','-t',oid])==='tag' && contentReason(output(['cat-file','tag',oid]).split('\n\n').slice(1).join('\n\n')))
      throw Error('Review annotated tag message '+oid);
    tips.add(output(['rev-parse','--verify',oid+'^{commit}']));
  }
  const commits=output(['log','-z','--format=%H%x00%B',...tips,'--']).split('\0');
  let failures=0;
  for(let i=0;i<commits.length-1;i+=2) {
    const rev=commits[i];
    try {
      if(contentReason(commits[i+1]))throw Error('Review commit message');
      checkTree(rev,true);
    } catch(error) {
      console.error(rev,diagnostic(error));
      failures++;
    }
  }
  if(failures || commits.length<3)throw Error('History check failed for '+failures+' revisions');
  console.log('Checked %d public revisions from %d refs.',(commits.length-1)/2,refs.length);
}

function selfTest() {
  const sample='docs/Guide.md';
  const test=(path,body)=>checkPublic([inventory,path],p=>p===inventory?JSON.stringify([inventory,path].sort()):body);
  test(sample,'A scholarly preprint on conditional logic.');
  test(sample,'[Scope](../docs/Fidelity.md) [Source](../docs/SourceReview.md) 50% confidence.');
  test('.gitattributes','private'+'/** export-ignore\n');
  test('.gitignore','/Road'+'map.md\nprivate'+'/\n');
  test(sample,'[Article](https://example.edu/research/logic.pdf)');
  assert.throws(()=>test(form,'Completed assessment.'),/unverified review form/);
  assert.throws(()=>test('docs/reviews/response.md','Ordinary text.'),/review evidence/);
  assert.throws(()=>test('catalog/reviews/response.json','{}'),/review evidence/);
  assert.throws(()=>test('.gitattributes','private'+'/** export-ignore\n../pri'+'vate/log'),/private reference/);
  const sign={role:'technical',scope:'module',decision:'approve',date:'2000-02-29',
    independent:true,publicConsent:true,fingerprint:'a'.repeat(64),reference:'1'.repeat(32)};
  const record=extra=>JSON.stringify({'PhilLib.Test.Topic':{technical:{...sign,...extra}}});
  test(register,record());
  for(const bad of [record({report:'text'}),record({publicConsent:false}),record({independent:false}),
      record().replace('"role":','"role":"hidden","role":')])
    assert.throws(()=>test(register,bad),/invalid public review/);
  for(const path of ['PrIv'+'AtE/Notes.txt','docs/PRI'+'VATE/x','docs/Road'+'map.md',
      'docs/Integra'+'tion-1.0.md','docs/Rel'+'ease-Audit-1.0.md','x/%70ri'+'vate/x'])
    assert.throws(()=>test(path,''),/internal path/);
  for(const body of ['Develop'+'ment plan','Private'+' research record','[notes](../pri'+'%76ate/notes.md)',
      'https://example.org/tree/main/'+'private'+'/notes.txt','[notes](Fidel'+'ity-1.0.md)',
      '[notes](../tree/main/pri'+'vate/notes.md)','[notes](..%5Cpri'+'vate%5Cnotes.md)',
      '[notes](../Rel'+'ease-Audit-0.4.0.md)','[notes](../Rel'+'ease_Checks_v1.0.MD)',
      '[notes](..%255C.pri'+'vate%255Cnotes.md)','[notes](tree/pri'+'vate)',
      '50% and %QZ [notes](%2E%2E%2Fpri'+'vate%2Fx)','[notes](../dir/Rel'+'ease-Audit.md)',
      '<a href="tree/main/INTE'+'RNAL/draft">notes</a>','[notes](../nested/dra'+'fts/paper.md)',
      '[notes](..%EF%BC%8Fpr'+'i%E2%80%8Bvate%2Fnotes.md)','[notes](../docs/rese'+'arch/a)',
      '[notes](../rese'+'arch/a)','[notes](tree/docs/rese'+'arch/a)',
      'Send the manu'+'script to the journal before the announcement.',
      'person'+'@'+'example.org','C:/'+'Users/test/file',Buffer.from([0xff])])
    assert.throws(()=>test(sample,body),/Public checks failed/);
  assert.throws(()=>checkPublic([sample,inventory],()=>JSON.stringify([inventory])),/outside public inventory/);
}

function diagnostic(error) {
  return error.code || error.stderr || error.status!==undefined ? 'Cannot read Git or source inputs' : error.message;
}

async function main() {
  selfTest();
  const [mode,...args]=process.argv.slice(2);
  if(mode==='--source' && !args.length) {
    const {manifest}=await import('./Snapshot.mjs');
    const paths=manifest('.').map(([p])=>p);
    checkPublic(paths,p=>readFileSync(p));
    if(existsSync('.git')) {
      const visible=decode(git(['ls-files','--cached','--others','--exclude-standard','-z'])).split('\0').filter(Boolean);
      const selected=new Set(paths);
      if(visible.length!==selected.size || visible.some(p=>!selected.has(p)))
        throw Error('Git paths differ from the public inventory. Inspect tracked and nonignored files.');
    }
    console.log('Checked %d public source files.',paths.length);
  } else if(mode==='--history' && args.length)checkHistory(args);
  else if(mode==='--staged' && !args.length)console.log('Checked %d staged files.',checkTree());
  else if(mode==='--ref' && args.length===1) {
    const rev=output(['rev-parse','--verify','--end-of-options',args[0]+'^{commit}']);
    console.log('Checked %d files at %s.',checkTree(rev),rev);
  } else throw Error('Usage: node scripts/CheckPrivacy.mjs --source | --staged | --ref HEAD | --history REF... | --history --all');
}

if(process.argv[1] && resolve(process.argv[1])===fileURLToPath(import.meta.url)) {
  main().catch(error=>{
    console.error(diagnostic(error));
    process.exitCode=1;
  });
}
