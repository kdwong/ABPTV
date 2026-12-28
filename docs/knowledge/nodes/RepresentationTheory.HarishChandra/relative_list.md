---
id: harish_chandra.relative_list
title: Strict affine bounds for relative ordinary exponents
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.relative_joint
- harish_chandra.joint_shifts
- harish_chandra.persistent_weights
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.RelativeList
  declarations:
  - Langlands.HarishChandra.Jacquet.sum_real_shifts
  - Langlands.HarishChandra.Jacquet.relative_list
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Strict affine bounds for relative ordinary exponents

**Theorem.** Suppose the simultaneous ordinary weights of a family of finitely generated nilpotent Lie algebra modules belong, for $`z`$ in an uncountable set $`D`$, to a countable list $`r_i+zb_i`$. Fix one of the commuting grading directions $`x`$, a number $`\chi`$ and a slope $`\eta`$. Assume each occurring entry satisfies

$$
 \mathrm{Re}r_i(x)>\mathrm{Re}\chi
 \quad\text{or}\quad r_i(x)=\chi,\quad b_i=\eta.
$$

Suppose the homogeneous generators have weights $`\alpha_j`$ from a countable family, with $`\alpha_j(x)`$ nonnegative real. Let $`U`$ be stable under all the operators. Suppose that for each $`c`$ with $`c(x)=\chi`$, the relative weight $`c+z\eta`$ occurs on $`(U/\mathfrak u_z U)^*`$ at only countably many $`z\in D`$. Then outside a countable subset of $`D`$, every relative ordinary exponent at $`x`$ belongs to the list

$$
 r_i(x)+\alpha_{j_1}(x)+\cdots+\alpha_{j_m}(x)+zb_i(x)
$$

with constant term of real part strictly greater than $`\mathrm{Re}\chi`$.

**Proof.** First extend the prescribed relative weight at $`x`$ to all commuting directions. By the shift proposition it is an ambient ordinary weight plus a sum of the $`\alpha_j`$. These sums are nonnegative real at $`x`$, so the only possible failure of strictness has $`r_i(x)=\chi`$, $`b_i=\eta`$ and total shift zero at $`x`$. The resulting constant functions $`c=r_i+\sum_k\alpha_{j_k}`$ form a countable family. Delete the union of the corresponding countable exceptional sets. $`\square`$
