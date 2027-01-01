// Shared by the privacy check and the catalog. Never echo rejected content.
import assert from 'node:assert/strict';

const roles = ['technical','philosophical'];
const fields = [...roles,'experimental','stable'];
const approval = ['role','scope','decision','date','independent','publicConsent','fingerprint','reference'];
const maintenance = ['decision','version','fingerprint','reference'];
const object = value => value !== null && typeof value === 'object' &&
  Object.getPrototypeOf(value) === Object.prototype;
const matches = (value,pattern) => typeof value === 'string' && pattern.test(value);
const exact = (value,keys) => object(value) && Object.keys(value).length === keys.length &&
  keys.every(key=>Object.hasOwn(value,key));

function checkReference(id,seen) {
  assert.ok(matches(id,/^[0-9a-f]{32}$/) && !seen.has(id),'Invalid or reused decision reference');
  seen.add(id);
}

function checkRecord(record,seen) {
  assert.ok(object(record) && Object.keys(record).length &&
    Object.keys(record).every(key=>fields.includes(key)),'Invalid review record');
  if (Object.hasOwn(record,'experimental'))
    assert.ok(record.experimental===true,'Invalid experimental flag');
  for (const role of roles) {
    if (!Object.hasOwn(record,role)) continue;
    const sign = record[role];
    assert.ok(exact(sign,approval),'Invalid public approval fields');
    assert.ok(sign.role===role && sign.scope==='module' && sign.decision==='approve' &&
      sign.independent===true && sign.publicConsent===true,'Independent consented module approval required');
    assert.ok(matches(sign.date,/^\d{4}-\d\d-\d\d$/) && Number.isFinite(Date.parse(sign.date)) &&
      new Date(sign.date).toISOString().slice(0,10)===sign.date,'Invalid review date');
    assert.ok(matches(sign.fingerprint,/^[0-9a-f]{64}$/),'Invalid review fingerprint');
    checkReference(sign.reference,seen);
  }
  const both = record.technical && record.philosophical;
  if (both) assert.ok(record.technical.fingerprint===record.philosophical.fingerprint,
    'Reviews cover different fingerprints');
  if (Object.hasOwn(record,'stable')) {
    const decision = record.stable;
    assert.ok(both && !record.experimental && exact(decision,maintenance) &&
      decision.decision==='maintain-api' && matches(decision.version,/^(0|[1-9]\d*)(\.(0|[1-9]\d*)){2}$/),
      'Stability requires two approvals and a versioned maintenance decision');
    assert.ok(decision.fingerprint===record.technical.fingerprint,'Stale maintenance decision');
    checkReference(decision.reference,seen);
  }
}

export function checkReviewRegister(data) {
  if (data instanceof Uint8Array) data = new TextDecoder('utf-8',{fatal:true}).decode(data);
  let register = data;
  if (typeof data==='string') {
    try { register = JSON.parse(data); }
    catch { throw new Error('Invalid review register JSON'); }
  }
  assert.ok(object(register),'Expected a review register object');
  const seen = new Set();
  for (const [name,record] of Object.entries(register)) {
    assert.ok(/^PhilLib(?:\.[A-Za-z_][A-Za-z0-9_]*){2,}$/.test(name),'Invalid review target');
    checkRecord(record,seen);
  }
  // The closed vocabulary above contains no whitespace or escapes. Compare raw
  // input after validation so duplicate keys cannot hide text from JSON.parse.
  if (typeof data==='string') assert.ok(data.replace(/[ \t\r\n]/g,'')===JSON.stringify(register),
    'Duplicate or escaped review register content');
  return register;
}
