---
id: unitary_shimura.minimal_wall_family
title: A common minimal parabolic for all simple reflections
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- harish_chandra.separating_grading
- harish_chandra.minimal_centralizer
- harish_chandra.exist_graded_opposite
- unitary_shimura.simple_real_wall
- harish_chandra.minimal_wall_grading
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.MinimalWallFamily
  declarations:
  - Langlands.RealCoveringGroups.StandardIntegral.minimal_wall_family
---

# A common minimal parabolic for all simple reflections

**Theorem.** Let $`D:V\to[\mathfrak g,\mathfrak g]`$ satisfy
the assumptions of [[node:harish_chandra.minimal_centralizer|the minimal centralizer proposition]],
with a conjugate-linear involution and a finite family of
weight lines $`\gamma_i`$ admitting a common positive point.
Let $`i:\mathfrak u\to\mathfrak g`$ have image the positive
subspace for every $`D(x)`$ with all $`\gamma_i(x)>0`$.
Write $`Z(v,w)=D(v)+\mathrm iD(w)`$.

Let $`(s_j)`$ be a family of transformations of $`V`$. For each
$`j`$ assume that the line $`\gamma_{r(j)}`$ occurs, that $`s_j`$
fixes its kernel pointwise and that $`s_j`$ sends every positive
$`x`$ to a point where $`\gamma_{r(j)}`$ has value
$`-\gamma_{r(j)}(x)`$ and every other form is positive.
Suppose each $`s_j`$ admits a representative in $`K`$ on $`D(V)`$.
Then there exists a single function $`\rho`$ on $`V\times V`$
such that every $`s_j`$ acting on both factors has a minimal
wall Levi with split directions $`Z`$, minimal radical $`i`$ and
initial half trace $`\rho`$.

**Proof.** Choose $`x`$ in the positive chamber with compact
stabilizer equal to the common stabilizer. Construct the minimal
pair centralizing $`D(V)`$ and one opposite pair for its grading
at $`x`$. Define $`\rho`$ by the half trace of this initial
parabolic. For each $`j`$ construct the graded splitting for
$`s_j(x)`$, which is regular. Its representative belongs to
the larger compact wall Levi by
[[node:unitary_shimura.simple_real_wall|the single crossing proposition]].
Conjugation on the split directions extends by complex linearity.
The result now follows from
[[node:harish_chandra.minimal_wall_grading|the conjugate grading proposition]]
with the original splitting at $`x`$ throughout. $`\square`$
