// The tagged release is compared literally. Legacy world generalizations apply
// only to earlier contracts. Keep generated names separate from authored claims.
import assert from 'node:assert/strict';
import {createHash} from 'node:crypto';

export const tag='0.3.0';
export const commit='d9d644d68667432e27271707f897a83d701dc04d';
export const baselinePath='catalog/api-'+tag+'.json';
export const release04={tag:'0.4.0',commit:'115eebf6c836bfc5cc70ddfda61039d7188f6ae9'};
export const deltaPath='catalog/api-'+release04.tag+'-delta.json';
const digest=value=>createHash('sha256').update(JSON.stringify(value)).digest('hex');
const sorted=map=>Object.fromEntries([...map.keys()].sort().map(k=>[k,map.get(k)]));

export function surface(rows,generated,graph,toolchain) {
  assert.equal('leanprover/lean4:v'+generated.compiler,toolchain,
    'The API extractor must use the pinned Lean compiler');
  function signature({name,mod,category,explicitSig}) {
    assert.ok(Object.hasOwn(graph,mod),'Unknown import path for '+name);
    const sig=explicitSig.replace(/\s+/g,' ').trim();
    assert.ok(sig && !sig.includes('⋯'),'Truncated public signature for '+name);
    return [category,sig];
  }
  const authored=new Map(), additional=new Map();
  for (const row of rows) {
    assert.ok(!authored.has(row.name),'Duplicate public declaration '+row.name);
    authored.set(row.name,[row.mod,...signature(row)]);
  }
  // Lean can synthesize an equation lemma independently in several modules.
  // Keep each provider so removing one cannot be hidden by importing the root.
  for (const row of generated.rows) {
    if (!additional.has(row.mod)) additional.set(row.mod,new Map());
    const names=additional.get(row.mod);
    assert.ok(!authored.has(row.name) && !names.has(row.name),'Duplicate public declaration '+row.name);
    names.set(row.name,signature(row));
  }
  for (const [mod,names] of additional) additional.set(mod,sorted(names));
  const imports=Object.fromEntries(Object.keys(graph).sort().map(m=>[m,
    [...new Set(graph[m].filter(c=>c!=='Init' && c!=='Std'))].sort()]));
  return {toolchain,public:sorted(authored),generated:sorted(additional),imports};
}

export function verifyFrozen(baseline) {
  assert.equal(baseline.tag,tag);
  assert.equal(baseline.commit,commit);
  assert.equal(digest(baseline),
    'c7db2a43b86e479d4ed3d563604400a674676746f0e847a081fdad55f6f7dd20',
    'Changed 0.3.0 release inventory. Reproduce it from the tag before review.');
}

// Both releases have identical generated providers and import lists. The
// complete tagged inventory must be recoverable by adding authored names only.
export function extendBaseline(base,delta) {
  verifyFrozen(base);
  assert.equal(digest(delta),'0a27df52e023fda340e4f0ae9f7200cad9294f4dd5f38fa4fba51aba11cf05cd',
    'Changed 0.4.0 release delta. Reproduce it from the tags before review.');
  assert.equal(delta.base,base.tag);
  assert.equal(delta.tag,release04.tag);
  assert.equal(delta.commit,release04.commit);
  const names=new Map(Object.entries(base.public));
  for (const [name,entry] of Object.entries(delta.public)) {
    assert.ok(!names.has(name),'Release delta redefines '+name);
    names.set(name,entry);
  }
  const full={...base,...release04,public:sorted(names)};
  assert.equal(digest(full),delta.sha256,'The reconstructed 0.4.0 inventory differs from the release');
  return full;
}

export function checkSurface(current,baseline) {
  assert.equal(current.toolchain,baseline.toolchain,'Review the release contract on the new toolchain');
  function checkNames(before,after,group) {
    for (const [name,signature] of Object.entries(before)) {
      assert.ok(after && Object.hasOwn(after,name),'Missing '+group+' declaration '+name);
      assert.deepEqual(after[name],signature,'Public API changed since '+baseline.tag+' at '+name);
    }
  }
  checkNames(baseline.public,current.public,'public');
  for (const [mod,names] of Object.entries(baseline.generated))
    checkNames(names,current.generated[mod],'generated '+mod);
  // Keeping every old local import edge reachable preserves its entire transitive
  // closure. Additional modules and new intermediate import paths remain possible.
  for (const [mod,children] of Object.entries(baseline.imports)) {
    assert.ok(Object.hasOwn(current.imports,mod),'Missing release import '+mod);
    const available=new Set(current.imports[mod]);
    for (const next of available) {
      for (const child of current.imports[next]??[]) available.add(child);
    }
    for (const child of children) {
      assert.ok(available.has(child),'Lost access to '+child+' from '+mod);
    }
  }
}
