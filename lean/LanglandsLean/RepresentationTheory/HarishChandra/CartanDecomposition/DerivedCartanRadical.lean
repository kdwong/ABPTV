import LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.ReductiveRootNormalization

/-!
# Central radical from the actual derived Cartan form

The home node is `unitary_shimura.semisimple_root_normalization`, in
`RepresentationTheory.HarishChandra`. These are structural Lie-theoretic
lemmas for the normalization following ABPTV (4.3), p. 710, without a
separate theorem number in the paper.

If the actual derived ideal has trivial solvable radical, its intersection
with the ambient solvable radical is zero. Every bracket with that ambient
radical lies in this intersection, so the ambient radical is central.
Positive definiteness of the existing twisted intrinsic Killing form on
the actual derived ideal supplies its Killing nondegeneracy and hence
this central-radical hypothesis.

## Conversion glossary

The derived ideal, solvable radical, Killing form, positive quadratic
form and automorphism restriction are the existing ones. The proof-local
map from the intersection to the ambient radical is its literal inclusion.
No alternative reductivity or Cartan-involution predicate is introduced.
-/

noncomputable section
open LieAlgebra LieModule

namespace Langlands.RealCoveringGroups

/-- Trivial solvable radical of the actual derived ideal forces the ambient
solvable radical to be central.

Blueprint: unitary_shimura.semisimple_root_normalization
-/
theorem hasCentralRadical_of_hasTrivialRadical_derivedSeries
    {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]
    [HasTrivialRadical K (derivedSeries K L 1)] : HasCentralRadical K L := by
  let D : LieIdeal K L := derivedSeries K L 1
  let R : LieIdeal K L := radical K L
  let J : LieIdeal K D := R.comap D.incl
  let f : J →ₗ⁅K⁆ R :=
    { toFun := fun x ↦ ⟨x.1.1, x.2⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      map_lie' := rfl }
  have hf : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun z : R ↦ (z : L)) h
  have hJsolv : IsSolvable J := hf.lieAlgebra_isSolvable
  have hJle : J ≤ radical K D := (J.solvable_iff_le_radical).mp hJsolv
  have hJbot : J = ⊥ := by
    apply le_antisymm _ bot_le
    simpa only [radical_eq_bot] using hJle
  apply hasCentralRadical_of_radical_le
  intro x hx
  apply (mem_maxTrivSubmodule K L L x).mpr
  intro y
  have hbD : ⁅y, x⁆ ∈ D := by
    change ⁅y, x⁆ ∈ ⁅(⊤ : LieIdeal K L), ⊤⁆
    exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top y) (LieSubmodule.mem_top x)
  have hbR : ⁅y, x⁆ ∈ R := R.lie_mem hx
  let z : D := ⟨⁅y, x⁆, hbD⟩
  have hz : z ∈ J := hbR
  have hz0 : z = 0 := by simpa only [hJbot, LieSubmodule.mem_bot] using hz
  exact congrArg (fun w : D ↦ (w : L)) hz0

/-- A positive twisted Killing form forces the original Killing form to be
nondegenerate; no semisimplicity hypothesis is required.

Blueprint: unitary_shimura.semisimple_root_normalization
-/
theorem isKilling_of_posDef_cartanForm
    {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    (ϑ : L ≃ₗ⁅ℝ⁆ L) (hpos : (cartanForm ϑ).toQuadraticMap.PosDef) : IsKilling ℝ L := by
  constructor
  apply le_antisymm _ bot_le
  intro x hx
  change x = 0
  apply hpos.anisotropic
  change -killingForm ℝ L x (ϑ x) = 0
  change ∀ y ∈ (⊤ : LieIdeal ℝ L), killingForm ℝ L y x = 0 at hx
  have he := hx (ϑ x) (LieSubmodule.mem_top _)
  have hz : killingForm ℝ L x (ϑ x) = 0 :=
    (LieModule.traceForm_comm ℝ L L x (ϑ x)).trans he
  exact neg_eq_zero.mpr hz

/-- Positive definiteness of the twisted intrinsic Killing form on the actual
derived ideal implies centrality of the ambient solvable radical.

Blueprint: unitary_shimura.semisimple_root_normalization
-/
theorem hasCentralRadical_of_posDef_derived_cartanForm
    {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
    (ϑ : L ≃ₗ⁅ℝ⁆ L)
    (hpos : (cartanForm (derivedLieEquiv ϑ)).toQuadraticMap.PosDef) :
    HasCentralRadical ℝ L := by
  have : IsKilling ℝ (derivedSeries ℝ L 1) :=
    isKilling_of_posDef_cartanForm (derivedLieEquiv ϑ) hpos
  exact hasCentralRadical_of_hasTrivialRadical_derivedSeries

end Langlands.RealCoveringGroups
