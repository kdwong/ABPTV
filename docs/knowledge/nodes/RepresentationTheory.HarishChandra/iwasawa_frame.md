---
id: harish_chandra.iwasawa_frame
title: A regular frame from adjoint Iwasawa coordinates
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.extremal_coefficient
- harish_chandra.iwasawa_differential
- harish_chandra.dominant_damping
- harish_chandra.regular_frame
- harish_chandra.regular_weight
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Asymptotics.IwasawaFrame
  declarations:
  - Langlands.HarishChandra.Jacquet.iwasawa_frame
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# A regular frame from adjoint Iwasawa coordinates

Let $`a,X_i`$ have Iwasawa expansions with $`Y=a,0`$ respectively and coefficients $`b,c`$ and $`B_i,C_i`$. Suppose on the compact real form the $`b_i`$ are nonnegative real, the $`c_j`$ are real and $`\det C(1)\ne0`$. Suppose an extremal pair exists. Let $`q`$ be an ordinary form killing the nilradical with weights $`\chi`$ at $`a`$ and $`\mu_i`$ at $`H_i`$.

**Theorem.** For a suitable regular weight $`d'`$ equal to one at the identity, $`v\mapsto d'F_v`$ satisfies the regular frame conditions for $`\sigma(a)-\chi`$ and $`\sigma(X_i)`$.

**Proof.** Let $`d`$ be the coefficient of the extremal pair with positive weight $`\eta`$. The Iwasawa formula yields the operators $`T_{b_\mu,D_c}`$ and $`T_{(B_i)_\mu,D_{C_i}}`$. On multiplication by $`d^n`$ the first scalar term becomes $`b_\mu+n b_\eta`$, whose real part is nonnegative for sufficiently large $`n`$. The other scalar terms remain regular, since each $`D_{C_i}d`$ is divisible by $`d`$. The matrix of derivatives is unchanged. $`\square`$
