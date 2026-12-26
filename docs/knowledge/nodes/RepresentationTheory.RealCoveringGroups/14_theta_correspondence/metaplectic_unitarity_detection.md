---
id: unitary_shimura.metaplectic_unitarity_detection
title: Metaplectic Petite Unitarity Detection
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.unitarity_detection
- unitary_shimura.petite_positivity_transfer
- unitary_shimura.theta_unitarity_equivalence
- unitary_shimura.spherical_unitarity_detection
- unitary_shimura.original_petite_weyl_constituents
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.MetaplecticUnitarityDetection
  declarations:
  - Langlands.RealCoveringGroups.corollary1412
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Corollary 14.12, p. 750; Definition 13.11, p. 738
generality:
  reviewed: true
  prompt: Does the deduction use the original compact families and normalized forms, and does it retain the domains and admissions of its prerequisites?
  verdict: The proved deduction retains the original compact isotypic subspaces and the exact domains of Proposition 13.21. Theorem 13.23 is admitted on the full spherical petite family. Theorem 14.2 is invoked through its proved deduction from Lemma 14.8, signed normalization and a sufficiently large auxiliary rank. The agreed Section 8/13 and theta assumptions are unchanged; neither additional operator comparison nor orthogonal coordinate bound is admitted.
tags:
- unitary-shimura
- abptv
---

# Metaplectic Petite Unitarity Detection

The proof uses the ordered coordinate bound in [Lemma 14.8](https://doi.org/10.1090/S0894-0347-06-00530-3), signed
normalization and an auxiliary rank exceeding the given rank. The bound
for the orthogonal group is unnecessary.

Let \(G_M=\operatorname{Mp}(2n,\mathbb R)\) and
\(G_O=O(n+1,n)\), with the choices of Section 14. Write
\(J_M(\nu)\) and \(J_O(\nu)\) for the corresponding original
distinguished pseudospherical and spherical constituents. Their compact
subgroups are denoted by \(K_M\) and \(K_O\).

**Definition.** Let \(J\) be an irreducible Hermitian distinguished
constituent with distinguished compact type \(\mu_0\). A normalized
invariant Hermitian form is a nondegenerate invariant Hermitian form
positive definite on the \(\mu_0\)-isotypic subspace. For a compact
family \(\Sigma\), nonnegativity on \(\Sigma\) means that the form
is nonnegative on the isotypic subspace of every member of \(\Sigma\).
The family detects unitarity when, for every such constituent, this
nonnegativity is equivalent to unitarizability. These are the original
conditions of [[node:unitary_shimura.unitarity_detection|Definition 13.11]].

Let \(\Sigma_M\) be the metaplectic petite family used in [Theorem 13.24](https://doi.org/10.1090/S0894-0347-06-00530-3), and let \(\Sigma_O\) be the full spherical petite family for
\(G_O\). Use the prescribed original normalized forms \(B_M\) and
\(B_O\), with the form comparisons of [Theorem 13.10](https://doi.org/10.1090/S0894-0347-06-00530-3). The ordinary
operator comparisons of [Corollary 13.19](https://doi.org/10.1090/S0894-0347-06-00530-3), the parameter comparison of
[Lemma 13.7](https://doi.org/10.1090/S0894-0347-06-00530-3), and the equality of irreducible Weyl supports are retained
with precisely the hypotheses of [[node:unitary_shimura.petite_positivity_transfer|Proposition 13.21]]. The assertion below
concerns their common parameter domain; it does not extend a
real-parameter comparison to other parameters without that comparison.

**Admitted prerequisites.** [Theorem 13.10](https://doi.org/10.1090/S0894-0347-06-00530-3) gives nonnegativity of the
normalized form of a unitary constituent. [[node:unitary_shimura.spherical_unitarity_detection|Theorem 13.23]] detects
spherical unitarity on the full family \(\Sigma_O\). The factorization
(13.12) remains the admitted prerequisite of the ordinary operator
comparisons. The proof of [Theorem 14.2](https://doi.org/10.1090/S0894-0347-06-00530-3) retains its existing admissions:
Facts 1--2, the Adams--Barbasch induction principle and joint harmonics,
Li's stable-range and low-rank theorems, and Przebinda's character
correspondence. No metaplectic detection assertion is admitted.

**Corollary (ABPTV, [Corollary 14.12](https://doi.org/10.1090/S0894-0347-06-00530-3), on the prescribed comparisons).**
For every Hermitian constituent \(J_M(\nu)\) with the prescribed
original normalized-form and ordinary-operator comparisons,
\[
J_M(\nu)\text{ is unitarizable}
\quad\Longleftrightarrow\quad
B_M\text{ is nonnegative on }\Sigma_M.
\]
Consequently \(\Sigma_M\) detects pseudospherical unitarity in this
domain.

**Proof.** Suppose first that \(J_M(\nu)\) is unitarizable. The
normalized-form implication of [Theorem 13.10](https://doi.org/10.1090/S0894-0347-06-00530-3) makes \(B_M\)
nonnegative on every compact type, hence on \(\Sigma_M\).

Conversely, suppose that \(B_M\) is nonnegative on \(\Sigma_M\).
Apply the proved
[[node:unitary_shimura.petite_positivity_transfer|positivity transfer of Proposition 13.21]]
to the prescribed original forms and multiplicities. Its hypotheses
identify the two ordinary operators with the corresponding Weyl
products, compare their coroot parameters, and identify their sets of
irreducible Weyl constituents. It follows that \(B_O\) is nonnegative
on the full family \(\Sigma_O\). The admitted [[node:unitary_shimura.spherical_unitarity_detection|Theorem 13.23]] implies
that \(J_O(\nu)\) is unitarizable. Apply the proved
[[node:unitary_shimura.theta_unitarity_equivalence|unitarity equivalence of Theorem 14.2]]
using the proved [Lemma 14.8](https://doi.org/10.1090/S0894-0347-06-00530-3), signed normalization and the auxiliary-rank
argument, with the agreed theta hypotheses. The result is unitarizability of
\(J_M(\nu)\). This completes the proof. \(\square\)

**Remark.** If a constituent in this domain is nonunitary, the
equivalence gives a compact type in \(\Sigma_M\) and a vector in
its original isotypic subspace on which \(B_M\) has strictly negative
real diagonal value. This follows directly from the negation of the
universal nonnegativity condition. Zero eigenvalues are permitted
throughout; no invertibility of the long operator is required.
