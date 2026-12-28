# Admitted results

<details>
<summary>Admitted results</summary>

The results listed below are retained as hypotheses in the indicated deductions.
Their proofs are not discharged by those deductions. Independently verified
components retain the scope stated in their numbered entries. An assumption supplied as a theorem hypothesis
remains an admitted mathematical result even when the resulting declaration
uses only the standard Lean axioms. The [numbered statements](status.json)
record the scope of each result. The [progress page](https://kdwong.github.io/ABPTV/progress.html)
uses the corresponding [list of assumptions](admissions.json).

For Lemma 14.6, the spherical cases of Theorem 13.10 and (13.12) enter through
the single project axiom
[`section13_spherical_standard_intertwiners`](../../../lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/SphericalFPP/Section13SphericalIntertwiners.lean#L52).
It assumes the normalized intertwiners, their Lie equivariance, the Hermitian
form and the implication from unitarity to opposition and nonnegativity at
real dominant parameters. It also specifies the normalization by rank-one
integrals, meromorphic continuation and reduced factorization. The action
of the simple factors on the Cartan subspace is proved separately.

1. **Theorem 13.10.** The distinguished irreducible module and its invariant
   Hermitian form are obtained from the normalized long intertwining operator.
   The Hermitian-dual parameter comparison and normalized form identifications
   are included in this assumption. **Direct uses:** Definition 13.11,
   Proposition 13.21, Corollary 13.22, Theorem 13.24, and Lemmas 14.6 and 14.8.
   Lemma 14.8 uses only the implication from unitarity to opposition and
   nonnegativity on the prescribed multiplicity. See [Section 13](13.md).
2. **Factorization (13.12).** The normalized long intertwining operator factors
   into the operators for the constituent simple reflections.
   **Direct uses:** Corollary 13.19, Proposition 13.21, and Lemmas 14.6 and 14.8.
3. **Barbasch's spherical unitarity detection (Theorem 13.23).** Nonnegativity
   on the full spherical petite compact family detects spherical unitarity.
   **Direct uses:** Lemmas 12.1, 12.4, 12.7, and 12.9, Theorem 13.24, and Corollary 14.12.
   The four detection assertions use this single admitted result; they are
   not independent admissions. See [Section 12](12.md) and [Section 13](13.md).
4. **Knapp's parabolic-induction results.** The normalized induction identities
   and unitarity equivalences (8.2)(a) and (8.3)(a).
   **Direct use:** Proposition 8.1. See [Section 8](08.md).

5. **Reduction to real parameters, (8.3)(a)--(b).** Unitarity passes to the
   Levi centralizing the imaginary parameter and to its real semisimple
   factors. The imaginary central character is removed by a unitary twist.
   **Direct uses:** Lemmas 14.6 and 14.8. The particular type-B root factor is proved
   separately. See [Section 14](14.md).
6. **Forward reduction of Section 8 for Theorem 1.4.** The real-parameter
   inclusions on the connected classical simple Levi factors imply the
   inclusion for all complex parameters and every linear pseudospherical
   inducing character. **Direct use:** Theorem 1.4. See [Section 8](08.md).
7. **Some assumed facts in theta-correspondence.** The following six assumptions are used in [Theorem 14.2](14.md#theorem-142--equality-of-the-complementary-series).

   1. **Lemma 14.1.** The same-rank theta correspondence identifies the
      distinguished orthogonal and metaplectic representations, including
      nonvanishing and the inverse identification. **Direct uses:** Theorems 1.5 and 14.2.
   2. **Section 14, Facts 1–2.** The unitarity equivalence after adjoining
      the specified coordinates and the low-rank
      assertion. **Direct use:** Theorem 14.2.
   3. **Adams–Barbasch induction.** The induction principle used in (14.3).
      **Direct use:** Theorem 14.2.
   4. **Li's stable-range and low-rank theorems.** Preservation of unitarity
      in the stable range and the realization of low-rank unitary representations
      as theta lifts. **Direct use:** Theorem 14.2.
   5. **Joint harmonics.** The compact-type comparisons accompanying (14.3)
      and following (14.4), including removal of the orthogonal character twist.
      **Direct use:** Theorem 14.2.
   6. **Przebinda's infinitesimal-character correspondence.** The relation
      between infinitesimal characters in (14.5). **Direct use:** Theorem 14.2.


Theorem 14.2 is proved relative to these assumptions for all complex parameters
on the supplied distinguished isomorphism classes. The construction of the
oscillator representation and the proofs of the external theorems are not
asserted. The corrected proof uses the proved Lemma 14.8 and signed
normalization. An auxiliary rank chosen above the fixed parameter removes
the orthogonal bound from the deduction of Theorem 14.2 and Corollary 14.12.
Lemma 14.6 applies the general spherical theorem to the real factor
specified by (8.3), with the Cartan coordinates inherited from the full
orthogonal parameter. Its rank-one Cartan calculation is proved.
See [Section 14](14.md).

</details>

Proposition 12.11 was verified in its permanent original-cover formulation on
21 November 2026: all 100 tracked statements passed, and both final forms and
the three case results have axiom reports containing only `propext`,
`Classical.choice`, and `Quot.sound`. The original Table 6 assertion is
constructed within the proof, rather than retained as an additional hypothesis.
The focused verification does not establish whole-project verification.
