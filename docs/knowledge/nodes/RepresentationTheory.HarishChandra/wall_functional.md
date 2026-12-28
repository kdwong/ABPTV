---
id: harish_chandra.wall_functional
title: Vanishing of a functional on the derived ideal of a wall Levi
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.wall_direction
- harish_chandra.radical_brackets
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.WallFunctional
  declarations:
  - Langlands.HarishChandra.Parabolic.annihilates_derived
  - Langlands.HarishChandra.Parabolic.WallDirection.functional
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Vanishing of a functional on the derived ideal of a wall Levi

**Lemma.** A linear form vanishing on all brackets vanishes
on the derived ideal. Take a transverse direction $`b`$ for inner
opposite parabolics of a wall Levi $`L`$, put $`d=nb`$ and let $`F`$
be a linear functional on $`\mathfrak l`$ satisfying

$$
 F([d,\mathfrak l])=F(n[\mathfrak m,\mathfrak m])
 =F(\mathfrak k_L)=0,\qquad F(d)=0 .
$$

Then $`F([\mathfrak l,\mathfrak l])=0`$.

**Proof.** The derived ideal is the span of brackets, proving the
first assertion. For the second, the lemma on parabolic radicals
reduces the assertion to $`n\mathfrak m\cap[\mathfrak l,\mathfrak l]`$.
By the rank-one condition every element there is the sum of a
vector in $`n[\mathfrak m,\mathfrak m]`$, a compact vector and a
multiple of $`d`$. All three summands have zero value. $`\square`$
