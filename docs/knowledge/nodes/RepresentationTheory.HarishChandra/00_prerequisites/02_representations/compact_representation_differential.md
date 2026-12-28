---
id: unitary_shimura.compact_representation_differential
title: The actual differential of a smooth finite representation
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.smooth_locally_finite
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Equation (4.3), p. 710; Definition 4.9(2), p. 711; paragraph preceding
      Remark 4.10, p. 712
generality:
  reviewed: true
  prompt: Are the actual maps and the stated assumptions retained without asserting unproved geometric comparisons?
  verdict: The statement is restricted to its explicit conditional scope; existence, integration and period assertions are not inferred.
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.FiniteRepresentationDifferential
  declarations:
  - Langlands.RealCoveringGroups.finiteRepresentationDifferential
  - Langlands.RealCoveringGroups.finiteRepresentationDifferential_apply
  - Langlands.RealCoveringGroups.complexifiedFiniteRepresentationDifferential
  - Langlands.RealCoveringGroups.complexifiedFiniteRepresentationDifferential_tmul
  - Langlands.RealCoveringGroups.imaginaryFiniteRepresentationDifferential
  - Langlands.RealCoveringGroups.imaginaryFiniteRepresentationDifferential_apply
  - Langlands.RealCoveringGroups.imaginaryFiniteRepresentationDifferential_intertwines
  - Langlands.RealCoveringGroups.imaginaryFiniteRepresentationDifferential_neg
---

# The actual differential of a smooth finite representation

**Source in ABPTV.** [ABPTV](https://doi.org/10.1090/S0894-0347-06-00530-3), Equation (4.3), p. 710; [Definition 4.9(2)](https://doi.org/10.1090/S0894-0347-06-00530-3), p. 711; paragraph preceding [Remark 4.10](https://doi.org/10.1090/S0894-0347-06-00530-3), p. 712. The differential of the compact representation is the operator appearing in the spectral definition. This entry proves the underlying differentiation and complexification facts; those general facts are not separately numbered in ABPTV.

Let $`K`$ be a real Lie group and let $`\rho`$ be a smooth representation on a finite-dimensional complex vector space $`V`$. The topology of $`V`$ is its usual finite-dimensional topology.

**Theorem.** Differentiation of the actual orbit maps at the identity gives a real-linear map

$$
d\rho:\mathrm{Lie}(K)\longrightarrow\mathrm{End}_{\mathbb C}(V),\qquad
(d\rho(X))v=d(k\mapsto\rho(k)v)_1(X).
$$

Its complex-linear extension is a map from $`\mathbb C\otimes_{\mathbb R}\mathrm{Lie}(K)`$ to $`\mathrm{End}_{\mathbb C}(V)`$, with value $`z\thinspace d\rho(X)`$ on $`z\otimes X`$. In particular, $`d\rho(iX)=i\thinspace d\rho(X)`$.

If $`T:V\to W`$ is an existing complex-linear equivalence intertwining two smooth representations $`\rho`$ and $`\sigma`$, then

$$
T(d\rho(X)v)=d\sigma(X)(Tv).
$$

No Lie-bracket preservation or global exponentiation theorem is asserted here.

**Proof.** Differentiate the addition, complex scalar, and intertwining identities for the actual orbit maps. The derivative is real linear in the tangent variable. The universal property of the tensor product gives the complex-linear extension. These computations may be performed after a finite-dimensional linear identification by the established orbit-derivative comparison. $`\square`$

The [earlier edition](https://github.com/kdwong/ABPTV/blob/975b0697b5c2249e2b5329775a985cd1792dda7d/lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/FiniteRepresentationDifferential.lean#L201) includes supplementary proofs for this entry.
