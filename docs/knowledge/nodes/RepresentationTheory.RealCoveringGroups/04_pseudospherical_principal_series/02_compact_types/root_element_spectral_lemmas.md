---
id: unitary_shimura.root_element_spectral_lemmas
title: Eigenvalues of root elements in a central double cover
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.central_double_cover_definition
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Remark 4.10, p. 712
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
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.RootElementSpectral
  declarations:
  - Langlands.RealCoveringGroups.not_hasEigenvalue_neg_one_iff_eq_one
  - Langlands.RealCoveringGroups.not_hasEigenvalue_neg_one_of_sq_eq_neg_one
  - Langlands.RealCoveringGroups.eigenvalue_eq_I_or_neg_I_of_sq_eq_neg_one
  - Langlands.RealCoveringGroups.representation_inverse_neg_eigenvector
  - Langlands.RealCoveringGroups.hasEigenvalue_inv_neg_one_iff
  - Langlands.RealCoveringGroups.representation_not_hasEigenvalue_neg_one_iff_eq_one
  - Langlands.RealCoveringGroups.representation_eq_one_of_generated_by_involutions
  - Langlands.RealCoveringGroups.genuine_not_hasEigenvalue_neg_one
---

# Eigenvalues of root elements in a central double cover

**Source in ABPTV.** [ABPTV](https://doi.org/10.1090/S0894-0347-06-00530-3), [Remark 4.10](https://doi.org/10.1090/S0894-0347-06-00530-3), p. 712. These are the algebraic spectral consequences of the prescribed element's square and of genuineness, as used in that remark. They do not by themselves establish the root-rotation existence or period theorem.

Let $`\rho`$ be a complex representation of a group $`D`$, and let $`m\in D`$.

**Theorem.** The exclusion of the eigenvalue $`-1`$ is unchanged by replacing $`m`$ by $`m^{-1}`$. If $`m^2=1`$, then $`-1`$ is not an eigenvalue of $`\rho(m)`$ if and only if $`\rho(m)=1`$.

Suppose additionally that $`D`$ is the total group of Ma's existing central double cover, with distinguished element $`\epsilon`$, that $`\rho`$ is genuine, and that $`m^2=\epsilon`$. Then every complex eigenvalue of $`\rho(m)`$ is $`i`$ or $`-i`$; in particular, $`-1`$ is not an eigenvalue.

No finiteness, irreducibility, or centrality of $`m`$ is required. These are operator consequences to be applied to the prescribed rank-one root elements; they do not define metaplecticity or prove geometric root-element period relations.

**Proof.** The inverse relation transports the $`-1`$ eigenvector equation. If $`T^2=1`$, then $`Tv-v`$ is a $`-1`$ eigenvector unless it vanishes, so exclusion forces $`T=1`$. If $`T^2=-1`$, an eigenvalue $`\gamma`$ satisfies $`\gamma^2=-1`$, hence $`\gamma=\pm i`$. The cover and genuineness give precisely this operator-square identity. $`\square`$

The [earlier edition](https://github.com/kdwong/ABPTV/blob/975b0697b5c2249e2b5329775a985cd1792dda7d/lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/RootElementSpectral.lean#L175) includes supplementary proofs for this entry.
