# Independent review form and public attestations

Use a [claim or module worksheet](../ReviewGuide.md) and follow the [review policy](../../FORMALIZATION_GUIDELINES.md). This directory contains only this blank form. Keep completed forms, reports, correspondence, consent records, identity and contact details in access-controlled private storage outside the [public distribution](../Reproduction.md#public-file-boundary).

## Private report

Agree on permissions for collecting and retaining identifying information and the assessment before recording them. Use a separate report for each role.

| Field | Record |
| --- | --- |
| Topic and fingerprint | Give the full module name, the [current fingerprint](../Audit.md), the exact claims assessed and any omissions. |
| Reviewer and role | Identify the reviewer privately and specify the technical or philosophical task. |
| Date and independence | Record an ISO date, contribution history and relevant conflicts. |
| Materials checked | Name the toolchain, examples or source editions and exact passages inspected. |
| Challenges | Give a possible countermodel or rival reading and its effect. |
| Findings | State limitations, corrections made, open objections and any dissent. |
| Decision | Approve, request changes or withhold judgment. Specify whether the decision covers the whole module. |
| Publication permission | Record separate, explicit consent to publish the exact attestation below, including the date and reference. |

## Public register

The [register](../../catalog/reviews.json) starts as `{}`. Key each nonempty record by the full module name. A maintainer may set `experimental` to `true`. Omit absent fields. Use plain JSON with unique keys and literal ASCII strings.

Before entering an approval, a maintainer must verify the original decision, independence, scope and permissions. Show the reviewer the proposed public fields and explain that copies can persist in archives and version history. Leave the role absent if any condition is unresolved, the reader reviewed only selected claims or public consent is missing.

Each approved role has its own object under `technical` or `philosophical` with exactly these fields.

| Field | Required value |
| --- | --- |
| `role` | The enclosing key, either `technical` or `philosophical`. |
| `scope` | `module` for the whole named module. |
| `decision` | `approve`. |
| `date` | The calendar date of the decision in YYYY-MM-DD format. |
| `independent` | Boolean `true` after checking independence. |
| `publicConsent` | Boolean `true` after obtaining permission for this public entry. |
| `fingerprint` | All 64 lowercase hexadecimal digits from the module's current audit entry. |
| `reference` | A fresh random 16-byte identifier encoded as 32 lowercase hexadecimal digits. |

Keep the mapping from each reference to its decision private. Never derive references from personal details or reuse one across roles, modules or decisions. Exclude names, contact details, prose, file paths and links from the register.

A documented module with both approvals and no experimental flag may acquire a `stable` object. A pair of approvals alone establishes no maintenance commitment. Retain the rationale for the maintenance decision privately and record exactly four fields.

| Field | Required value |
| --- | --- |
| `decision` | `maintain-api`. |
| `version` | A numeric release string in X.Y.Z form without leading zeros in any component. |
| `fingerprint` | The same current module fingerprint as both approvals. |
| `reference` | A fresh decision identifier in the format above. |

Remove invalidated approvals and any dependent stability entry when consent is withdrawn or the fingerprint changes. Drop empty records. Keep historical evidence only under the agreed retention terms. Recheck changed material and obtain fresh decisions before restoring entries. Validation checks the format and current fingerprint. People must verify the underlying evidence.
