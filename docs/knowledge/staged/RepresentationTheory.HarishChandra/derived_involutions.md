---
id: harish_chandra.derived_involutions
title: Involutions and the projection onto the derived algebra
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.derived_killing
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.DerivedInvolutions
  declarations:
  - Langlands.HarishChandra.Parabolic.negative_derived_component
  - Langlands.HarishChandra.Parabolic.real_derived_component
---

# Involutions and the projection onto the derived algebra

**Lemma.** Let $`\mathfrak l`$ be a finite-dimensional reductive
complex Lie algebra and write $`X=Z+Y`$ with $`Z`$ central and
$`Y\in[\mathfrak l,\mathfrak l]`$. If a complex Lie involution
$`\theta`$ sends $`X`$ to $`-X`$, then $`\theta Y=-Y`$.
Let $`j:\mathfrak l\to\mathfrak g`$ be an injective Lie map and
$`\sigma`$ a conjugate-linear Lie involution of $`\mathfrak g`$ preserving
$`j(\mathfrak l)`$. If $`\sigma(jX)=jX`$, then $`\sigma(jY)=jY`$.

**Proof.** Each involution preserves the centre and the derived
algebra. For the latter assertion inside $`j(\mathfrak l)`$,
brackets map to brackets and a conjugate-linear map preserves the
complex span of a stable family. For the centre, commute with the
involutive image of an arbitrary element of $`j(\mathfrak l)`$
and apply the involution once more. The two conclusions follow
from uniqueness in the direct sum of centre and derived
algebra. $`\square`$
