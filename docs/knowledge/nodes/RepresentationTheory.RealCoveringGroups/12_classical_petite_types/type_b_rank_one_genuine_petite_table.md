---
id: unitary_shimura.type_b_rank_one_genuine_petite_table
title: Rank-one genuine petite compact types and their Weyl multiplicities
kind: lemma
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.pseudospherical_types
- unitary_shimura.multiplicity_weyl_action
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Lemma 12.2 and the rank-one case of Lemma 12.10
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBOriginalRankOneTableMultiplicities
  declarations:
  - Langlands.RealCoveringGroups.exists_typeBRankOneOriginalTable_of_algebraic_group
verification:
  alignment: aligned
---

# Rank-one genuine petite compact types and their Weyl multiplicities

**Definitions.** Let $`G=\mathrm{Spin}(2,1)`$ and let
$`\widetilde G\to G`$ be its connected nonlinear double cover. Fix the
split Cartan and normalized root homomorphism as in Section 4 of ABPTV.
Let $`\gamma:\mathbb R\to\widetilde K`$ be the lifted compact rotation.
Its kernel is $`4\pi\mathbb Z`$. Put
$`\widetilde M=\langle\gamma(\pi)\rangle`$ and
$`W=N_{\widetilde K}(\widetilde A)/\widetilde M`$.
For $`m\in\frac12\mathbb Z`$, write
$`\chi_m(\gamma(t))=e^{imt}`$.

**Lemma.** The irreducible genuine petite compact types are exactly
$`\chi_m`$ with $`m\in\lbrace-3/2,-1/2,1/2,3/2\rbrace`$. The genuine
pseudospherical inducing types are
$`\delta_{m_0}=\chi_{m_0}|_{\widetilde M}`$ for $`m_0=\pm1/2`$.
For every such $`m,m_0`$, the contravariant multiplicity
$`\mathrm{Hom}_{\widetilde M}(\chi_m,\delta_{m_0})`$
has dimension one if $`m-m_0\in2\mathbb Z`$, and dimension zero
otherwise. On a nonzero multiplicity, the nonidentity Weyl element
acts by $`1`$ if $`m=m_0`$, and by $`-1`$ otherwise.

**Proof.** The original root homomorphism identifies $`\widetilde K`$
with the circle of period $`4\pi`$ and identifies the compact Cartan
generator with $`\gamma(\pi)`$. Every irreducible finite-dimensional
complex representation of this circle is a character $`\chi_m`$.
Genuineness requires $`m`$ to be a half-integer of odd numerator.
The petite bound $`|m|\leq2`$ therefore leaves precisely the four
listed weights. The pseudospherical bound $`|m_0|\leq1/2`$ leaves
precisely $`m_0=\pm1/2`$.

Restriction to the generator $`\gamma(\pi)`$ shows that the two
characters agree on $`\widetilde M`$ if and only if
$`e^{i(m-m_0)\pi}=1`$, equivalently $`m-m_0\in2\mathbb Z`$.
Schur's lemma gives the asserted dimensions. The original Weyl
reflection is represented by $`\gamma(\pi/2)`$. [Definition 10.5](https://doi.org/10.1090/S0894-0347-06-00530-3)
therefore gives its action on the multiplicity as
$`e^{i(m_0-m)\pi/2}`$. This scalar is $`1`$ when $`m=m_0`$ and $`-1`$
for the other allowed weight in the same congruence class.
This completes the proof. $`\square`$

The formal declaration uses the doubled integer weights
$`2m\in\lbrace-3,-1,1,3\rbrace`$ and $`2m_0=\pm1`$; its congruence is
$`2m-2m_0\in4\mathbb Z`$. The original rotation kernel and
quarter-turn comparison are conclusions of the original-group theorem.
