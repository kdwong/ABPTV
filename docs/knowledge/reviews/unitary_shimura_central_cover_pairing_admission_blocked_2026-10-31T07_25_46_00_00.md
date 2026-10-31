---
agent: admission-pipeline
decision: blocked
blocked_gate: schema
target:
  node_id: unitary_shimura.central_cover_pairing
created_at: "2026-10-31T07:25:46+00:00"
---

# Admission Blocked: unitary_shimura.central_cover_pairing

Blocked gate: `schema`

## Required Action

- source span references unknown artifact: 'abptv-unitary-shimura-2007'

## Resolution

Resolved on 2026-10-31. The source was registered in `mdblueprint.yml`; the
admission tool had failed to load the project source library. After correcting
that local tool defect, all admission checks passed. See the
[admission decision](abptv-algebraic-admission-2026-10-31.md). This report
records the initial attempt, not the current status of the theorem.
