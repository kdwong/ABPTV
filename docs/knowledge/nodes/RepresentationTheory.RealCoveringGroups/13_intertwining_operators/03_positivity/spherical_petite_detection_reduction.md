---
id: unitary_shimura.spherical_petite_detection_reduction
title: Deduction of detection for a compact family from Theorem 13.23
kind: theorem
status: admitted
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.spherical_unitarity_detection
- unitary_shimura.petite_positivity_transfer
---

# Deduction of detection for a compact family from ABPTV 13.23

Let $`K`$ be a group, let $`\mathfrak l`$ be a real Lie algebra, and
let $`V`$ be a complex vector space with compatible actions $`\pi`$
of $`K`$ and $`\sigma`$ of $`\mathfrak l`$. Let $`b`$ be a
sesquilinear form on $`V`$. For a family $`\mathcal A`$ of
finite-dimensional $`K`$-representations, write $`N(\mathcal A)`$
for nonnegativity of $`b`$ on every isotypic subspace indexed by
$`\mathcal A`$, in the sense of [[result:13.11]].

**Theorem.** Let $`\mathcal C`$ and $`\mathcal P`$ be two such
families. Suppose that

$$
(\pi,\sigma)\text{ is unitarizable}\quad\Longleftrightarrow\quad
N(\mathcal P).
$$

In the intended classical spherical application, $`\mathcal P`$ is
the full spherical petite family and this is the admitted
[[result:13.23]]. Suppose, in addition, that the following objects and
identities are supplied.

For a finite group $`\Gamma`$, attach a finite-dimensional complex
$`\Gamma`$-representation $`E_\mu`$ to every
$`\mu\in\mathcal C`$, and $`F_\tau`$ to every
$`\tau\in\mathcal P`$. Equip these spaces with positive definite
Hermitian inner products and symmetric operators $`T_\mu`$ and
$`U_\tau`$. Suppose that the positivity of these operators is
equivalent to $`N(\mathcal C)`$ and $`N(\mathcal P)`$,
respectively. Suppose that every $`\Gamma`$-equivariant map between
any two of these spaces commutes with the corresponding operators.
Finally, suppose that an irreducible $`\Gamma`$-representation
embeds into some $`E_\mu`$ if and only if it embeds into some
$`F_\tau`$. Then

$$
(\pi,\sigma)\text{ is unitarizable}\quad\Longleftrightarrow\quad
N(\mathcal C).
$$

**Proof.** The theorem on ordinary operators in
[[node:unitary_shimura.petite_positivity_transfer|Proposition 13.21]]
gives equivalence of positivity on the two families of multiplicity
spaces. The two form identifications therefore give
$`N(\mathcal C)\Longleftrightarrow N(\mathcal P)`$. Composing
this equivalence with the stated detection equivalence on
$`\mathcal P`$ proves the assertion. $`\square`$

In Lemmas 12.1, 12.4, 12.7, and 12.9, the multiplicity representations
must be the actual spherical Weyl multiplicities. The form
identifications and operator naturality must be supplied from [Theorem 13.10](https://doi.org/10.1090/S0894-0347-06-00530-3) and [Corollary 13.19](https://doi.org/10.1090/S0894-0347-06-00530-3) on their established parameter domain. The
displayed tables and the classical classification of petite Weyl
representations must supply the equality of irreducible supports.
These applications are not asserted merely by the general deduction.
They remain explicit obligations until the original families and
operators have been identified. No family-specific detection assertion
is admitted here.

For the type A family with positive exterior degree, first adjoin the
trivial compact representation when comparing irreducible Weyl supports.
The spherical normalization already makes the form positive on its
isotypic subspace. Adjoining this representation therefore leaves the
required nonnegativity condition unchanged.

The earlier Lean edition contains the proof in [`SphericalPetiteDetection.lean`](https://github.com/kdwong/ABPTV/blob/975b0697b5c2249e2b5329775a985cd1792dda7d/lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/SphericalPetiteDetection.lean#L35).
