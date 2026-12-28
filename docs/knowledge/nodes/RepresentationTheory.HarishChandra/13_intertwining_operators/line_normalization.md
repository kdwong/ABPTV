---
id: unitary_shimura.line_normalization
title: Simultaneous normalization along a complex line
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- harish_chandra.line_value
- unitary_shimura.chamber_normalization
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Normalization.LineNormalization
  declarations:
  - Langlands.RealCoveringGroups.StandardIntegral.line_normalization
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Simultaneous normalization along a complex line

Let $`C_i`$ be the sets of separating walls for the chambers of a
finite real central arrangement, measured from a fixed chamber.
Assume rational compact actions of finite multiplicity, generic
simplicity off countably many points of a common complex line,
and a nonzero ordinary eigenform space at the opposite chamber.
For every increasing adjacent pair suppose some regular
specialization on this line induces an injection on the indicated
eigenform spaces. Then there exist nonzero representatives
$`B_{ji}`$ on all increasing intervals with $`B_{ii}=1`$ and
$`B_{kj}B_{ji}=B_{ki}`$ for $`C_i\subseteq C_j\subseteq C_k`$.
Each spans the line of all regular specializations, even for a
different countable exceptional set on the same parameter line.

**Proof.** Take the union of the exceptional sets of the finitely
many chosen families and of the simplicity conditions. This
union is countable. Its complement is Zariski dense in the line.
Apply simultaneous normalization there. The proportionality
theorem on the intersection of two such complements makes the
description independent of the exceptional sets. $`\square`$
