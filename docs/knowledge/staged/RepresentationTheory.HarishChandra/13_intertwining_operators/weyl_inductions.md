---
id: unitary_shimura.weyl_inductions
title: Weyl products for the conjugated normalized inductions
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- harish_chandra.conjugate_equivalence
- harish_chandra.standard_transport
- unitary_shimura.weyl_chambers
- unitary_shimura.weyl_products
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.IntertwiningOperators.WeylInductions
  declarations:
  - Langlands.RealCoveringGroups.StandardIntegral.weyl_inductions
---

# Weyl products for the conjugated normalized inductions

**Theorem.** Let $`J`$ be a subset of the simple restricted roots and
$`\xi`$ a dominant parameter vanishing precisely on the simple coroots
in $`J`$. Take a normalized standard system $`D`$ on the compact
realizations $`I_C`$ of the inductions for the relative chambers $`C`$.
For every chamber choose $`k_C\in K`$. Let $`U_C`$ be the normalized
induction for the parabolic and Levi conjugated by $`k_C`$, using the
same abstract inducing representation and character under the
conjugated embedding. Write $`e_C`$ for evaluation on $`I_C`$ and
$`e'_C`$ for evaluation on $`U_C`$.

There are isomorphisms $`a_C:I_C\to U_C`$ characterized by
$`e'_Ca_C=e_C\rho(k_C^{-1})`$. Put $`T_{BC}=a_BD_{BC}a_C^{-1}`$.
These maps preserve identities, are nonzero on increasing
intervals, and compose on nested intervals. Let $`u_0=1`$,
$`u_{i+1}=v_i u_i`$ for $`0\le i<n`$ be restricted Weyl elements
with $`u_i J`$ simple for every $`i\le n`$ and
$`\ell(u_n)=\sum_{i<n}\ell(v_i)`$. For the chambers
$`C_i=C(u_i)`$ one has

$$
T_{C_nC_0}=T_{C_nC_{n-1}}\cdots T_{C_1C_0}.
$$

**Proof.** The conjugation theorem constructs each $`a_C`$ and
proves its uniqueness by separation by the translates of
evaluation. Apply transport of the standard system. The
inversion sets increase by length additivity. The description
of the walls of $`C(u_i)`$ in terms of these inversion sets shows
that the chambers form an increasing string. Composition along
this string gives the asserted equality. $`\square`$
