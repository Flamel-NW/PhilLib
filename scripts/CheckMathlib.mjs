// Offline policy checks. The dedicated CI job compiles the locked dependency graph.
import assert from 'node:assert/strict';
import {readFileSync,readdirSync} from 'node:fs';
import {clientLines,exampleCount} from './ClientChecks.mjs';

const read=path=>readFileSync(path,'utf8').replaceAll('\r\n','\n');
const base='examples/Mathlib/';
const toolchain=read('lean-toolchain').trim();
const release='v4.37.1';
const revision='58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf';
const upstream='https://github.com/leanprover-community/mathlib4.git';
assert.equal(toolchain,'leanprover/lean4:'+release,'Review the adapter pin after a toolchain change');
assert.equal(read(base+'lean-toolchain').trim(),toolchain);
assert.deepEqual(JSON.parse(read('lake-manifest.json')).packages,[]);
assert.doesNotMatch(read('lakefile.toml'),/^\s*\[\[\s*require\s*\]\]/m,'Keep core dependencies empty');
const config=read(base+'lakefile.toml');
assert.ok(config.includes('git = "'+upstream+'"\nrev = "'+release+'"'));
assert.ok(config.includes('name = "PhilLib"\npath = "../.."'));
const {packages}=JSON.parse(read(base+'lake-manifest.json'));
assert.deepEqual(packages.filter(p=>!p.inherited).map(p=>p.name).sort(),['PhilLib','mathlib']);
assert.deepEqual(packages.filter(p=>p.type==='path').map(p=>[p.name,p.dir]),[['PhilLib','../..']]);
for(const pkg of packages.filter(p=>p.name!=='PhilLib')) {
  assert.equal(pkg.type,'git');
  assert.match(pkg.rev,/^[a-f0-9]{40}$/);
}
const mathlib=packages.find(p=>p.name==='mathlib');
assert.deepEqual([mathlib.url,mathlib.inputRev,mathlib.rev],[upstream,release,revision]);

function imports(name) {
  const source=read(base+name+'.lean');
  const code=clientLines(source).map(line=>line.replace(/--.*/,'')).join('\n');
  assert.doesNotMatch(code,/\b(sorry|admit|axiom|unsafe|native_decide)\b/,name);
  if(name.startsWith('PhilLibMathlibTest/') || name.endsWith('First'))
    assert.ok(exampleCount(source)>0,'Missing client proof in '+name);
  return [...code.matchAll(/^import (\S+)\s*$/gm)].map(m=>m[1]);
}
assert.deepEqual(imports('PhilLibFirst'),['PhilLib','Mathlib']);
assert.deepEqual(imports('MathlibFirst'),['Mathlib','PhilLib']);
const api=imports('PhilLibMathlib'), tests=imports('PhilLibMathlibTest');
for(const dir of ['PhilLibMathlib','PhilLibMathlibTest']) {
  for(const f of readdirSync(base+dir).filter(f=>f.endsWith('.lean'))) {
    const mod=f.slice(0,-5);
    assert.ok((dir==='PhilLibMathlib'?api:tests).includes(dir+'.'+mod),'Unbuilt module '+f);
    const deps=imports(dir+'/'+mod);
    assert.ok(!deps.includes('Mathlib') && !deps.includes('PhilLib'),'Use narrow imports in '+f);
    if(dir==='PhilLibMathlib') {
      assert.ok(deps.some(dep=>dep.startsWith('Mathlib.')),'Missing Mathlib interface in '+f);
      assert.ok(imports('PhilLibMathlibTest/'+mod).includes(dir+'.'+mod),'Missing paired test for '+f);
    }
  }
}
console.log('Verified isolated Mathlib %s pins, adapter clients and both import orders offline.',release);
