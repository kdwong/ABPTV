---
id: harish_chandra.wall_levi_stage
title: Inducing characters at every relative wall
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.wall_levi
- harish_chandra.inner_wall_character
- harish_chandra.outer_wall_character
- harish_chandra.inverse_parabolic_stage
- harish_chandra.wall_stage
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Induction.WallLeviStage
  declarations:
  - Langlands.HarishChandra.Parabolic.WallLevi.stage
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Inducing characters at every relative wall

**Theorem.** Given a larger Levi at the wall, a split family $`D`$, and a $`K_M`$-invariant character $`\nu`$ trivial on $`\mathfrak k_M`$, the character

$$
\xi_z(X)=\nu(X)+\kappa_G(jn D(z),jnX)
$$

admits a common expression by induction in stages for the two adjacent parabolics. The inner character varies on a grading line with parameter $`\alpha(z)`$.

**Proof.** Put $`d=nb`$ and $`r=\kappa_G(jd,jd)/\kappa_L(d,d)>0`$. The preceding character lemmas give

$$
\begin{aligned}
\mu_t(X)&=\nu(X)+t\kappa_L(rd,nX),\\
\eta_z(Y)&=\kappa_G(jn D(z),jY)-\alpha(z)\kappa_L(rd,Y).
\end{aligned}
$$

Thus $`\eta_z(nX)+\mu_{\alpha(z)}(X)=\xi_z(X)`$ for every $`X\in\mathfrak m`$. The lemma on parabolic inverse images applies on both sides of the wall. Positive rescaling preserves the two inner parabolics. $`\square`$
