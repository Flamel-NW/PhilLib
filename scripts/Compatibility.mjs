// The tagged release is compared literally. Legacy world generalizations apply
// only to earlier contracts. Keep generated names separate from authored claims.
import assert from 'node:assert/strict';
import {createHash} from 'node:crypto';

export const tag='0.3.0';
export const commit='d9d644d68667432e27271707f897a83d701dc04d';
export const baselinePath='catalog/api-'+tag+'.json';

export function surface(rows,generated,graph,toolchain) {
  assert.equal('leanprover/lean4:v'+generated.compiler,toolchain,
    'The API extractor must use the pinned Lean compiler');
  const sorted=map=>Object.fromEntries([...map.keys()].sort().map(k=>[k,map.get(k)]));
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
  assert.equal(createHash('sha256').update(JSON.stringify(baseline)).digest('hex'),
    'c7db2a43b86e479d4ed3d563604400a674676746f0e847a081fdad55f6f7dd20',
    'Changed 0.3.0 release inventory. Reproduce it from the tag before review.');
}

export function checkSurface(current,baseline) {
  assert.equal(current.toolchain,baseline.toolchain,'Review the release contract on the new toolchain');
  function checkNames(before,after,group) {
    for (const [name,signature] of Object.entries(before)) {
      assert.ok(after && Object.hasOwn(after,name),'Missing '+group+' declaration '+name);
      assert.deepEqual(after[name],signature,'Public API changed since '+tag+' at '+name);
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
