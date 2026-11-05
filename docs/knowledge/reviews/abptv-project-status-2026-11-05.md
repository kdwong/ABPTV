# ABPTV formalization status, 5 November 2026

The [section catalogue](../nodes/RepresentationTheory.RealCoveringGroups/topics.md)
records the status of each part of the paper. The counts below refer to
mathematical entries. An entry may contain several Lean declarations.

| Recorded status | Entire project | ABPTV topic |
|---|---:|---:|
| Admitted | 250 | 1 |
| Proved | 121 | 111 |
| Formalized | 28 | 20 |
| Proposed (`staged`) | 26 | 25 |
| Awaiting definition review | 1 | 0 |
| Total | 426 | 157 |

The sole admitted ABPTV entry is the root-rotation proof overview. Each proved
result retains its stated hypotheses. The count of formalized definitions
records the definitions and their accompanying declarations, with existence
assertions recorded separately where needed.

## Established results and their scope

- **Section 3.** For an even lattice \(L\) with integral dual \(L^*\), the
  radical of the induced form modulo two is \((L\cap 2L^*)/2L\). The
  identification of the image of the center of the covering Cartan with this
  radical assumes the covering commutator formula. [Lattice radical](../nodes/RepresentationTheory.RealCoveringGroups/03_root_lattices/lattice_radical.md)
- **Section 4.** Theorems I and II construct the normalized rank-one
  homomorphisms and their compact rotations, respectively, under their
  original hypotheses. Theorem II applies to supplied normalized maps
  independently of Theorem I. The period theorem III and spectral corollary IV
  are proved under their stated hypotheses. [Section 4 catalogue](../nodes/RepresentationTheory.RealCoveringGroups/04_pseudospherical_principal_series/topics.md)
- **Metaplectic roots and pseudospherical types.** ABPTV Lemmas 4.5, 4.8,
  and 4.11 have formal proofs under their original hypotheses. The character
  action is free and transitive between any two classes; nonemptiness remains
  a separate assertion. [Metaplectic roots, centrality, and Weyl invariance](../nodes/RepresentationTheory.RealCoveringGroups/04_pseudospherical_principal_series/02_compact_types/pseudospherical_weyl_invariance.md)
- **Section 5.** For the normalized rank-one homomorphisms and rotations of
  Section 4 with an irreducible root system, compact extension and uniqueness
  are proved when the inverse image of the maximal compact subgroup is
  compact and connected
  and the lifted root endpoints generate the inverse image of the
  intersection of the split Cartan with the maximal compact subgroup. A separate
  result establishes compact extension when the algebraic coroots span
  the cocharacter lattice over \(\mathbb Z\), under its stated group
  hypotheses. The normalized principal series is admissible under the
  product hypothesis \(G=BK\), where \(B\) is the inducing subgroup and
  \(K\) is the compact subgroup. With smooth product factors and a supplied
  compact type whose restriction agrees with the irreducible inducing type
  on \(B\cap K\), the distinguished simple subquotient is characterized up
  to isomorphism by that compact type. [Compact extension](../nodes/RepresentationTheory.RealCoveringGroups/05_pseudospherical_representations/pseudospherical_cartan_compact_extension.md),
  [cocharacter spanning result](../nodes/RepresentationTheory.RealCoveringGroups/05_pseudospherical_representations/pseudospherical_extension_on_split_cartan.md),
  [normalized principal series](../nodes/RepresentationTheory.RealCoveringGroups/05_pseudospherical_representations/normalized_principal_series.md)
- **Sections 6 and 7.** The associated root datum, the conditional comparison
  of the Cartan image with the image of the center, and the differential of
  the Cartan comparison are formalized. The associated split linear group
  is defined with existence of the requisite split algebraic realization as
  a hypothesis. [Associated linear group](../nodes/RepresentationTheory.RealCoveringGroups/06_associated_linear_group/topics.md),
  [Cartan differential](../nodes/RepresentationTheory.RealCoveringGroups/07_conjectural_correspondence/associated_cartan_differential.md)
- **Section 8.** The formal results identify the algebraic centralizer of
  the imaginary parameter and the unipotent radical of the subgroup defined
  by its cocharacter filtration. They establish exponential coordinates on
  the radical and compute the factor by which conjugation by a Cartan
  exponential scales Haar measure. Induction in stages on smooth
  compact-finite equivariant functions and the complementary half-sum twist
  are proved under their stated hypotheses. [Section 8 catalogue](../nodes/RepresentationTheory.RealCoveringGroups/08_real_parameters/topics.md)

## Outstanding assertions

- Proposition 5.2 in the original group setting, the exceptional global
  central-character assertions, and the distinguished constituent in the
  original principal series retain separate proposed entries. [Section 5 catalogue](../nodes/RepresentationTheory.RealCoveringGroups/05_pseudospherical_representations/topics.md)
- The one-direction reduction in Proposition 8.1 still requires identifying the
  algebraic centralizer with the standard Levi for the vanishing coroots,
  establishing the required Levi modular character on Cartan exponentials,
  and proving the irreducibility and unitarity assertions for parabolic
  induction and the simple Levi factors. [Reduction to real parameters](../staged/RepresentationTheory.RealCoveringGroups/08_real_parameters/complex_parameter_reduction.md)
- Theorem 1.4, the classical complementary-series injection, and Theorem
  1.5, the metaplectic unitarity equivalence under the Howe correspondence,
  remain open in the formalization. The general unitary Shimura
  correspondence remains conjectural. [Theorem 1.4](../staged/RepresentationTheory.RealCoveringGroups/13_intertwining_operators/04_classical_injection/classical_injection.md),
  [Theorem 1.5](../staged/RepresentationTheory.RealCoveringGroups/14_theta_correspondence/theta_unitarity_equivalence.md),
  [conjectural correspondence](../staged/RepresentationTheory.RealCoveringGroups/07_conjectural_correspondence/conjectural_correspondence.md)

## Verification

For all 426 entries, the regenerated statement pages, individual records,
and dependency graph agree with the recorded statuses. The individual records
and graph also agree with the direct dependencies in the mathematical
entries. The reverse-reference check reported zero conflicting references.

The catalogue check reported 26 warnings and flagged two declarations on
Harish-Chandra subquotients as missing. The check skips declaration names
with explicit universe parameters. Lean resolved both declarations and
reported only `propext`, `Classical.choice`, and `Quot.sound` among their
axioms. [Harish-Chandra subquotients](../../../lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/HarishChandraSubquotients.lean),
[joint action algebra](../../../lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/JointActionAlgebra.lean)

The Section 5 modules for normalized root families and normalized principal
series passed their respective Lean checks. The [4 November review](abptv-project-status-2026-11-04.md)
records the preceding whole-project Lean check.
