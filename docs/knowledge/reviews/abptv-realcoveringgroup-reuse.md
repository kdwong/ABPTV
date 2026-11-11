# Shared foundations from RealCoveringGroup

## Present relationship and recommendation (2026-11-11)

ABPTV should remain an independently maintained project with one paper-ordered
blueprint, while retaining compatible shared mathematical foundations.
There are two distinct relationships:

1. The repository inherits algebraic-group, torus, root-datum, and exposition
   material from [Langlandsproject/Langlands](https://github.com/Langlandsproject/Langlands).
   That is its historical and mathematical foundation.
2. The Lean project imports [Jia-Jun Ma's realcoveringgroup](https://github.com/jiajunma/realcoveringgroup)
   at the fixed revision below. This is a direct mathematical dependency.
   The present imports use all three substantive modules: algebraic double
   covers, genuine representations, and matrix groups. Seven ABPTV source
   files import these modules directly; further proofs use them through
   those files.

For example, `CommutatorPairing.lean` uses the original `AlgebraicDoubleCover`,
`CentralCharacter.lean` uses its genuine-representation predicate, and
`RankOneRotationLift.lean` uses its real special linear group. These are actual
uses, not only acknowledgements. The displayed blueprint is organized around
ABPTV's conclusions, so these foundational definitions occur below the main
list of numbered results.

Ma's current [project description](https://github.com/jiajunma/realcoveringgroup/blob/be76493e5a4a835dd723eece3037feb048febff8/README.md)
centres on Renard–Trapa character theory and Kazhdan–Patterson lifting.
ABPTV centres on pseudospherical types, intertwining operators, and the unitary
Shimura correspondence. The shared definitions are valuable, but the two
principal theorem programmes are distinct. The current external project
does not supply completed Harish-Chandra-module, standard-module, or character
theory constructions. Its proposed definitions must not be counted as
available formal theorems.

Retain the existing revision until a specific update has been checked with
ABPTV's prescribed Lean and Mathlib versions. Keep ABPTV's statements, proofs,
progress records, and release decisions in this repository. General results
about central covers, genuineness, and Lie groups are suitable for a future
shared library when their definitions and hypotheses agree. Compare full
Cartans with connected split factors, covering kernels, normalized induction,
and the module category explicitly before sharing further results. Preserve
the inherited authorship and source history. Removing a working dependency or
absorbing the whole external programme would not advance the current ABPTV
proof obligations.

The source examined is
[jiajunma/realcoveringgroup](https://github.com/jiajunma/realcoveringgroup),
revision `be76493e5a4a835dd723eece3037feb048febff8`.
The complete repository tree contains three substantive Lean source files,
an umbrella import, and a file of type and axiom-dependency checks.
The distinction between existing declarations and proposed definitions is
explicit in its definition register.

## Existing foundations and their mathematical use

| Existing source | Mathematical content | Corresponding ABPTV work |
|---|---|---|
| [Groups/DoubleCover.lean](https://github.com/jiajunma/realcoveringgroup/blob/be76493e5a4a835dd723eece3037feb048febff8/RealCoveringGroup/Groups/DoubleCover.lean) | `AlgebraicDoubleCover G E`: independently specified groups, a surjective homomorphism, and a distinguished central element of order two giving the entire kernel. Proved results include `proj_z`, `same_fibre_iff`, `deck_involutive`, and `deck_ne`. | The algebraic hypotheses of the commutator pairing, the image-of-center lemma, and the finite genuine central-character theorem in Division I. This should be the shared algebraic definition, rather than an independently repeated definition. |
| [Representations/Genuine.lean](https://github.com/jiajunma/realcoveringgroup/blob/be76493e5a4a835dd723eece3037feb048febff8/RealCoveringGroup/Representations/Genuine.lean) | `IsGenuine` means that the distinguished kernel element acts as minus the identity. `Descends` means factorization through the specified projection. `genuine_fixed_eq_zero` and `genuine_not_descends` are proved, the latter on a nonzero complex vector space. | The genuine-representation condition in Divisions I and III, before adding continuity, smoothness, admissibility, or Harish-Chandra compatibility. |
| [Groups/Matrix.lean](https://github.com/jiajunma/realcoveringgroup/blob/be76493e5a4a835dd723eece3037feb048febff8/RealCoveringGroup/Groups/Matrix.lean) | Existing mathlib general and special linear matrix groups, the determinant homomorphism, and the defining real general-linear representation. | Concrete matrix groups in the classical examples, especially the special linear family. The symplectic, spin, and odd-orthogonal constructions needed in ABPTV are not supplied by this file. |

The ordinary central-cover notation corresponds to
\(p=\texttt{proj}\) and \(\epsilon=\texttt{z}\). The hypotheses used in
the draft commutator-pairing theorem are precisely the algebraic hypotheses
recorded in `AlgebraicDoubleCover`. Thus a first formal theorem can take
that already defined structure as its input.

A Lie-group double cover must additionally specify topological and smooth
structures, the covering-map property, and smooth compatibility of the
projection. Those hypotheses are not consequences of finite fibers or
algebraic exactness. A future Lie-group definition should retain the
algebraic extension as its underlying structure, with a theorem identifying
the differential with the required Lie algebra isomorphism.

## Definitions proposed in the source

[docs/DEFINITIONS.md](https://github.com/jiajunma/realcoveringgroup/blob/be76493e5a4a835dd723eece3037feb048febff8/docs/DEFINITIONS.md)
contains useful specifications for continuous and smooth representations,
smooth compact-finite vectors, Harish-Chandra modules, normalized parabolic
induction, and infinitesimal characters. The register expressly labels the
entries beyond the three initial source files as planned. Those
specifications can inform a joint definition review; they are not existing
formal theorems or declarations available for import.

There is no existing formal construction there of the pseudospherical
compact types, the ABPTV comparison map \(\Psi\), petite compact or Weyl
representations, the normalized analytic intertwining operators, or the
unitary Shimura theorems. The source's principal aim is the Renard--Trapa
character theory, so its later proposed results concern different theorems
from the main ABPTV targets.

## Required comparisons of conventions

1. In the source's Cartan specifications, \(H\) denotes a full Cartan
   subgroup and \(A=\exp(\mathfrak a_0)\) its connected split part. In
   ABPTV's split setting, \(A\) is the entire split Cartan subgroup and
   \(A^0\) its connected part. The relevant comparison is therefore
   \(H_{\rm source}=A_{\rm ABPTV}\) and
   \(A_{\rm source}=A^0_{\rm ABPTV}\), not equality of the two symbols
   \(A\) without qualification.
2. The proposed Renard--Trapa notion of a genuine cover uses its own
   root-length convention in type \(G_2\). ABPTV uses ordinary root
   lengths and declares every \(G_2\) root metaplectic. This requires
   a comparison of conventions. Genuineness of a representation is a
   different condition and already has the direct definition above.
3. The source's proposed algebraic Harish-Chandra pair uses a complex
   algebraic compact-group complexification, whereas the present ABPTV
   notation uses the real compact group and its differential action.
   A comparison theorem is required before identifying these module
   categories. The complexification must be that of the actual covered
   compact group, retaining its central kernel, rather than silently
   replacing it by the uncovered compact group.
4. Both specifications use normalized induction with right translation
   and the positive half-modulus in the transformation law. The modulus,
   the selected positive roots, and the parameter sign must still be
   compared in the actual constructions.
5. The source uses \(\Gamma\) for a Cartan representation in a
   pseudocharacter. ABPTV Section 3 uses \(\Gamma\) for the isomorphism
   from the weight space to the coroot space. These objects must have
   distinct names when both theories are present.
6. The proposed Renard--Trapa standard-module convention selects a unique
   irreducible submodule. ABPTV selects the irreducible factor containing
   its specified pseudospherical compact type. Relating that factor to a
   submodule or a quotient requires the appropriate chamber, duality, and
   intertwining-image theorems.

## Verification and compatibility

The source prescribes Lean `v4.24.0` and mathlib revision
`f897ebcf72cd16f89ab4577d0c826cd14afaafc7`. Our inherited project
prescribes Lean `v4.33.0` and mathlib revision
`db584cd6d46c92f209a44c0f1c829460d327499d`.
On 2026-10-31, the unchanged `RealCoveringGroup.Groups.DoubleCover` module
was compiled successfully with the latter versions. The source revision above
is now a pinned dependency; its definitions are imported rather than copied.
All nine previous dependency revisions are retained. This compatibility check
concerns the double-cover module, not every declaration in the external project.

The source's
[recorded successful check](https://github.com/jiajunma/realcoveringgroup/actions/runs/40639556428)
was independently confirmed to have conclusion `success` at revision
`5e7870570685747da884877e4925e87152119870`.
The comparison from that revision to the examined revision changes only
`README.md` and `docs/STATUS.md`; the Lean source and its prescribed
dependencies are unchanged. The
[status record](https://github.com/jiajunma/realcoveringgroup/blob/be76493e5a4a835dd723eece3037feb048febff8/docs/STATUS.md)
lists the actual axiom dependencies of five initial theorems. This is
evidence about those initial declarations at the stated version; it is
not a proof of the later proposed theory or a compatibility result for
our prescribed version.

## Consequence for the proposed formalization

Division I should first extend the existing algebraic double-cover
definition with the commutator pairing and its radical, instead of
introducing a second algebraic extension structure. Division III should
use the same genuineness predicate and add the analytic hypotheses
separately. The planned Harish-Chandra and induction definitions should
be coordinated with the collaborator before either project makes them
formal. The first practical prerequisite for sharing declarations is a
recorded compatibility check at a common Lean and mathlib revision.
