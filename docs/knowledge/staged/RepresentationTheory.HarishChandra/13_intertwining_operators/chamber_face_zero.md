---
id: unitary_shimura.chamber_face_zero
title: A supporting functional along a chamber face
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.restricted_interior
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.ChamberFaceZero
  declarations:
  - Langlands.RealCoveringGroups.StandardIntegral.chamber_face_zero
---

# A supporting functional along a chamber face

**Lemma.** Let $`x`$ vanish on the simple roots in $`J`$ and
be strictly positive on the other simple roots. If a real
linear functional $`f`$ on the space of split directions is
nonnegative in the open chamber and $`f(x)=0`$, then $`f(y)=0`$
for every $`y`$ vanishing on $`J`$.

**Proof.** Fix an interior point $`z`$. For every real $`t`$ the
point $`z+ty+cx`$ belongs to the open chamber for all sufficiently
large $`c`$. Indeed the simple root evaluations on $`J`$ are unchanged
and there are only finitely many other inequalities. Consequently
$`f(z)+tf(y)\geq 0`$ for every $`t`$. This implies $`f(y)=0`$. $`\square`$
