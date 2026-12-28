---
id: unitary_shimura.restricted_cone
title: The split and compact coefficients of a regular grading
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.split_cartan_maximum
- unitary_shimura.restricted_iwasawa
- harish_chandra.iwasawa_projection
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.RestrictedCone
  declarations:
  - Langlands.RealCoveringGroups.StandardIntegral.RestrictedIwasawa.coefficients
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# The split and compact coefficients of a regular grading

**Proposition.** Let $x$ be strictly positive and $a=A(x)$. In the
preceding Iwasawa coordinates one has regular coefficients for
$\operatorname{Ad}(k^{-1})a$ with constant term $a$ for which the
split coefficients are real and nonnegative on the compact real
form, and the compact coefficients are real there.

**Proof.** Apply the projection formula to the difference
$\operatorname{Ad}(k^{-1})a-a$. The split coefficient is
$$
 b_i(k)=\kappa(D_i,a)-\kappa(D_i,\operatorname{Ad}(k^{-1})a).
$$
Both terms are real and the first dominates the second by the compact
bound. Each compact coefficient is a difference of real values of
$r_j$, the second at the identity. $\square$
