---
id: harish_chandra.minimal_transverse
title: The full family of transverse lines at a minimal wall
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.minimal_split_dual
- harish_chandra.wall_fixed_split
- harish_chandra.split_family_twist
- harish_chandra.minimal_wall_levi
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Families.MinimalTransverse
  declarations:
  - Langlands.HarishChandra.Parabolic.minimal_transverse
---

# The full family of transverse lines at a minimal wall

**Proposition.** Choose the parabolics of a simple restricted reflection $`s`$ with representative $`k`$ as in the definition of the minimal wall Levi. Assume the Killing form is nondegenerate on the split summand. Use the linear family $`\nu_z=\kappa_G(z,-)`$ there. For linear functionals $`c,b`$ on $`\mathfrak g`$ such that $`b(Z_{sy})\ne b(Z_y)`$ for some $`y`$ there exist $`x,w`$ with $`\alpha(w)\ne0`$ and

$$
 \nu_{x+tw}(Y_y)+r(y)=c(Z_y)+t\thinspace b(Z_y)
$$

for every $`t\in\mathbb C`$ and $`y`$.

**Proof.** Represent the restriction of $`c`$ less the source half trace by $`x`$ and the restriction of $`b`$ by $`w`$ using the preceding lemma. If $`\alpha(w)=0`$, the representative $`k`$ fixes $`w`$. Invariance of the Killing form gives $`b(Z_{sy})=b(Z_y)`$ for every $`y`$, a contradiction. Linearity gives the claimed formula. $`\square`$
