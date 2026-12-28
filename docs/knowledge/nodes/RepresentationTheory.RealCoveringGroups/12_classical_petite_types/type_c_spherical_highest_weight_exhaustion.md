---
id: unitary_shimura.type_c_spherical_highest_weight_exhaustion
title: Highest-weight exhaustion for linear symplectic spherical types
kind: proposition
status: formalized
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.type_c_phase_highest_weights
- unitary_shimura.type_c_spherical_phase_weights
- unitary_shimura.type_c_symplectic_petite_table
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeCSymplecticPetiteTable
  declarations:
  - Langlands.RealCoveringGroups.exists_symplecticBalancedHighestWeight_of_antitone
  - Langlands.RealCoveringGroups.exists_symplecticRelevantWeight_of_spherical_phase_bounds
  - Langlands.RealCoveringGroups.typeC_sphericalMultiplicity_equiv_of_highestWeight_table
verification:
  lean: pending
  mathematical: pending
  alignment: pending
---

# Highest-weight exhaustion for linear symplectic spherical types

Put $`K=\mathrm{Sp}(2n,\mathbb R)\cap\mathrm{O}(2n)`$ and
$`M=K\cap A`$, where $`A`$ is the diagonal symplectic subgroup. Assume that
$`K`$ is connected. Let $`\beta_i`$ and $`\alpha_{ij}`$ be the coordinate-phase
and two-coordinate rotation subgroups defined in
[[node:unitary_shimura.type_c_spherical_phase_weights|the coordinate rotation definition]],
and assume that these subgroups are smooth. Put
$`Z_i=\beta_i'(0)`$ and $`Y_{ij}=\alpha_{ij}'(0)`$ for $`i\ne j`$.
Write $`\mathfrak k=\mathrm{Lie}(K)`$. Fix an identification
$`\mathbb C\otimes_{\mathbb R}\mathfrak k\simeq\mathfrak{gl}_n(\mathbb C)`$
carrying $`\mathrm i\otimes Z_i`$ to the diagonal matrix unit $`E_{ii}`$,
and use the upper triangular positive roots.

**Proposition.** Let $`V`$ be a smooth irreducible finite-dimensional
complex representation of $`K`$, with action $`\rho`$ and differential
$`d\rho\colon\mathfrak k\to\mathrm{End}_{\mathbb C}(V)`$.
Suppose that, for every $`i`$, every eigenvalue $`\lambda`$ of
$`\mathrm i\thinspace d\rho(Z_i)`$ satisfies $`|\lambda|\leq2`$. Suppose also that,
for every pair $`i\ne j`$, every eigenvalue $`\lambda`$ of
$`\mathrm i\thinspace d\rho(Y_{ij})`$ satisfies $`|\lambda|\leq2`$.
If $`\mathrm{Hom}_M(V,\mathbb C)\ne0`$, then $`V`$ has a
highest weight of one of the forms

$$
(2^k,0^{n-k}),\qquad (0^{n-k},(-2)^k),\qquad
(1^k,0^{n-2k},(-1)^k),
$$

where $`0\leq k\leq n`$ in the first two forms and $`0\leq2k\leq n`$
in the third form.

**Proof.** Averaging over $`M`$ gives a nonzero fixed vector. The bounded
phase decomposition supplies a nonzero even integral phase weight.
If that weight is zero, the central identity matrix acts by zero on
the irreducible differentiated module. Hence every occurring integral
weight has total zero. The existing maximum-weight argument supplies
an antitone tuple with entries in $`\lbrace-1,0,1\rbrace`$ and equally many entries
$`1`$ and $`-1`$. Its positive and negative supports are respectively the
initial and final intervals of the same length, giving the third form.
If the even weight is nonzero, its nonzero entries have one sign.
A compact normalizer permutation puts the tuple in decreasing order.
Every positive matrix-unit shift then violates the coordinate bounds,
so the associated vector is highest. The initial or final support gives
the first or second form. $`\square`$

**Proposition.** If an
irreducible smooth representation $`V`$ has the highest weight of a
representation in the compact table, then their spherical multiplicities
are equivalent as representations of the full quotient $`N_K(A)/M`$.

**Proof.** Highest-weight uniqueness identifies the differentiated
irreducible representations. Connectedness makes this isomorphism an
intertwiner for the original compact group. The induced equivalence of
Cartan multiplicities respects the normalizer action and hence its
quotient action. Compose it with the table equivalence. $`\square`$
