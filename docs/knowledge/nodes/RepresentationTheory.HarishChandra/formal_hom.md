---
id: harish_chandra.formal_hom
title: A formal morphism at the inverse spectral parameter
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.is_compact_family
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.IntertwiningOperators.FormalHom
  declarations:
  - Langlands.HarishChandra.IsFormalHom
  - Langlands.HarishChandra.IsFormalHom.coefficients
  - Langlands.HarishChandra.IsFormalHom.leading
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# A formal morphism at the inverse spectral parameter

Let $`D(z)=D_0+z\dot D`$ and $`C(z)=C_0+z\dot C`$ be affine actions
on fixed compact representations. Write $`t=z^{-1}`$. The derivatives
are the differences of the actions at one and zero.

**Definition.** A formal morphism at infinity is a sequence of
compact equivariant maps $`F_n`$ satisfying
$`F_0\dot D(X)=\dot C(X)F_0`$ and

$$
 F_n D_0(X)+F_{n+1}\dot D(X)=
 C_0(X) F_n+\dot C(X) F_{n+1}
$$

for every $`X`$ and every $`n\ge0`$.

**Lemma.** The difference of the two affine actions composed
with $`\sum_n F_n t^n`$ has zero coefficient in every degree.

**Proof.** Multiply by $`t`$ first. The constant term is the
leading equation and the coefficient at $`t^{n+1}`$ is the
second equation, with the right side subtracted. $`\square`$
