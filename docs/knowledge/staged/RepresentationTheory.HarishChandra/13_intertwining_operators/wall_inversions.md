---
id: unitary_shimura.wall_inversions
title: The roots reversed in a single relative wall crossing
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.weyl_inclusion
- unitary_shimura.nested_inversions
- unitary_shimura.relative_walls
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.WallInversions
  declarations:
  - Langlands.RealCoveringGroups.StandardIntegral.inverted_at_wall
  - Langlands.RealCoveringGroups.StandardIntegral.wall_inversions
---

# The roots reversed in a single relative wall crossing

**Proposition.** Let $`u`$ and $`vu`$ correspond to the relative
chambers $`Q\le T`$ for a fixed dominant parameter $`\xi`$. Suppose
that exactly one wall $`r`$ belongs to $`T`$ and not to $`Q`$.
Normalize every wall form to have value one at $`\xi`$. Then

$$
 \mathcal I(v)=u\lbrace\alpha\mid
   \langle\xi,\alpha^\vee\rangle>0,\quad
   \alpha^\vee|_{X_J}/\langle\xi,\alpha^\vee\rangle=r\rbrace.
$$

**Proof.** An inversion of $`vu`$ outside $`\mathcal I(u)`$ is
positive. Its coroot has strictly positive pairing with $`\xi`$,
since an admissible element preserves the positive Levi roots.
For each root of strictly positive pairing, the difference of
the two inversion sets is exactly the difference of the two wall
sets, pulled back along the normalized restriction map. Apply
the formula for nested inversions. $`\square`$
