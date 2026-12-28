---
id: unitary_shimura.conjectural_correspondence
title: "The conjectural unitary Shimura correspondence"
kind: concept
status: staged
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
  - RepresentationTheory.RealCoveringGroups
uses:
  - unitary_shimura.distinguished_factor
  - unitary_shimura.associated_linear_group
  - unitary_shimura.complementary_series_of_constituents
  - unitary_shimura.distinguished_constituent_actions
  - unitary_shimura.associated_cartan_differential
  - unitary_shimura.normalized_principal_series
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Conjecture 1.3, p. 703, and Conjecture 7.1, p. 723
generality:
  reviewed: true
  prompt: "Are the mathematical assumptions and the scope of this proposed statement explicit?"
  verdict: "The statement retains the specified assumptions; no Lean proof or independent statement review is asserted."
tags:
  - unitary-shimura
  - abptv
---

# The conjectural unitary Shimura correspondence

**Source in ABPTV.** [ABPTV](https://doi.org/10.1090/S0894-0347-06-00530-3), [Conjecture 1.3](https://doi.org/10.1090/S0894-0347-06-00530-3), p. 703, and [Conjecture 7.1](https://doi.org/10.1090/S0894-0347-06-00530-3), p. 723. This entry records the conjectural correspondence in the paper. Its conjectural status is retained; the separate classical injection and symplectic equivalence are the proved results stated by ABPTV.

Let $`G`$, its connected double cover $`\widetilde G`$, the associated
linear group $`G^\sharp`$, the parameter isomorphism $`D^t`$, and the
distinguished representations be as in the cited definitions.
Fix a genuine pseudospherical $`\widetilde M`$-representation
$`\widetilde\delta`$, and a pseudospherical character $`\delta^\sharp`$
of $`M^\sharp`$. Define

$$
\begin{aligned}
\mathrm{CS}(\widetilde\delta,\widetilde G)
&=\lbrace\nu\in\mathfrak a^*_{\mathbb C}:
J_{\widetilde G}(\widetilde\delta,\nu)\text{ is unitarizable}\rbrace,\\
\mathrm{CS}(\delta^\sharp,G^\sharp)
&=\lbrace\eta\in(\mathfrak a^\sharp)^*_{\mathbb C}:
J_{G^\sharp}(\delta^\sharp,\eta)\text{ is unitarizable}\rbrace.
\end{aligned}
$$

**Conjecture (ABPTV, Conjectures 1.3 and 7.1).** For every $`\nu`$,

$$
J_{\widetilde G}(\widetilde\delta,\nu)\text{ is unitarizable}
\quad\Longleftrightarrow\quad
J_{G^\sharp}(\delta^\sharp,D^t\nu)\text{ is unitarizable}.
$$

Equivalently, $`D^t`$ restricts to a bijection of the two complementary
series sets.

The [[node:unitary_shimura.complementary_series_of_constituents|set formulation]]
and its equivalence to the pointwise assertion are formalized for supplied
families of distinguished constituents.
The [[node:unitary_shimura.distinguished_constituent_actions|subquotient formulation]]
constructs the complementary series directly from the supplied principal
series actions and the chosen compact types.
The [[node:unitary_shimura.associated_cartan_differential|parameter pullback]]
is the transpose of the differential of the algebraic Cartan homomorphism
on its real points. This differential is invertible. The
[[node:unitary_shimura.normalized_principal_series|normalized principal series]]
has the actual differentiated Lie action. The smooth Iwasawa factorizations
and the inducing component homomorphisms on the specified groups must still
be supplied to identify the two families in the conjecture.

[[node:unitary_shimura.classical_injection|Theorem 1.4]] establishes the
forward implication for classical groups.
[[node:unitary_shimura.theta_unitarity_equivalence|Theorems 1.5 and 14.2]]
establish the two implications for the specified metaplectic representations
containing $`\det^{1/2}`$.
Neither assertion is a proof of the displayed conjecture for arbitrary
split simple groups. The present statement records the status of the
assertions in ABPTV; it does not assert that no subsequent work exists.
