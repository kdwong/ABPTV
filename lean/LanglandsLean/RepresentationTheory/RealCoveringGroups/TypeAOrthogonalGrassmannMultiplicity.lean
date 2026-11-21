import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAHighestWeightPairing
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAOddGrassmannOrthogonalTypes
import LanglandsLean.RepresentationTheory.RealCoveringGroups.FiniteSubrepresentationDifferential

/-! # Multiplicity one in orthogonal Grassmannian functions -/

noncomputable section

open Matrix Representation
open scoped Manifold ContDiff Matrix.Norms.Operator MonoidAlgebra

namespace Langlands.RealCoveringGroups

open scoped SpecialOrthogonalCayley
attribute [local instance] LieRing.ofAssociativeRing
set_option quotPrecheck false

local notation "K[" U "]" => typeAGeneralLinearOrthogonalSubgroup U
local notation "SO[" U "]" => ↥(Matrix.specialOrthogonalGroup U ℝ)
local notation "Iₛ[" U "]" => 𝓘(ℝ, ↥(LieSubalgebra.toSubmodule (LieAlgebra.Orthogonal.so U ℝ)))
local notation "N[" U "]" => (GeneralLinearGroup.det.comp (K[U]).subtype).ker
local notation "ιₛ[" U "]" => (N[U].subtype.comp (typeASpecialOrthogonalToDeterminantKernel (J := U)))
local notation "B[" A "]" => typeAOrthogonalBlockSubgroup A
local notation "P[" A "]" => coind (B[A]).subtype (Representation.trivial ℂ (B[A]) ℂ)
local notation "H[" A "," U "]" => (B[A]).comap ιₛ[U]
local notation "D[" A "," U "]" => coind (H[A,U]).subtype (Representation.trivial ℂ (H[A,U]) ℂ)
local notation "T₀[" r "]" => (Fin r ⊕ Fin r)
local notation "T₁[" r "]" => (Unit ⊕ (Fin r ⊕ Fin r))

local instance grassmannMultiplicityRegularity {J : Type*} [Fintype J] [DecidableEq J] :
    LieGroup Iₛ[J] (minSmoothness ℝ 3) SO[J] :=
  LieGroup.of_le (n := ∞) (by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact ENat.LEInfty.out)

set_option backward.isDefEq.respectTransparency false in
private theorem exists_grassmannIntertwiner_scalar_of_connectedEvaluation
    {J V W : Type*} [Fintype J] [DecidableEq J]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (A : Finset J) (b : J) (ρ : Representation ℂ K[J] V) [Representation.IsIrreducible ρ]
    (τ : Representation ℂ SO[J] W) [Representation.IsIrreducible τ]
    (j : τ.IntertwiningMap (ρ.comp ιₛ[J])) (hj : Function.Injective j)
    (f : ρ.IntertwiningMap P[A]) (hf : f ≠ 0)
    (he : ∀ a : τ.IntertwiningMap D[A,J], a ≠ 0 →
      ∃ v : W, v ≠ 0 ∧ (a v).val 1 ≠ 0 ∧
        ∀ t : τ.IntertwiningMap D[A,J], (t v).val 1 = 0 → t = 0)
    (g : ρ.IntertwiningMap P[A]) : ∃ c : ℂ, g = c • f := by
  let R := typeARestrictOrthogonalGrassmannFunctions A
  have hR : Function.Injective R := typeARestrictOrthogonalGrassmannFunctions_injective A b
  let κ (a : ρ.IntertwiningMap P[A]) : τ.IntertwiningMap D[A,J] :=
    let a' : IntertwiningMap (ρ.comp ιₛ[J]) ((P[A]).comp ιₛ[J]) :=
      ⟨a.toLinearMap, fun s ↦ a.isIntertwining' (ιₛ[J] s)⟩
    R.comp (a'.comp j)
  have hfinj := (IsIrreducible.injective_or_eq_zero f).resolve_right hf
  let : Nontrivial τ.asModule := IsSimpleModule.nontrivial ℂ[SO[J]] τ.asModule
  let : Nontrivial W := (τ.asModuleEquiv.symm.toEquiv).nontrivial
  have hf' : κ f ≠ 0 := by
    obtain ⟨w, hw⟩ := exists_ne (0 : W)
    intro h
    apply hw
    apply hR.comp (hfinj.comp hj)
    change κ f w = κ f 0
    rw [h]
    rfl
  obtain ⟨v, hv, hev, hzero⟩ := he (κ f) hf'
  have hk (a : ρ.IntertwiningMap P[A]) : (κ a v).val 1 = (a (j v)).val 1 := by
    change (a (j v)).val (ιₛ[J] 1) = _
    rw [map_one]
  have hval : (f (j v)).val 1 ≠ 0 := (hk f) ▸ hev
  have hdet (a : ρ.IntertwiningMap P[A]) (ha : (a (j v)).val 1 = 0) : a = 0 := by
    have hκ := hzero (κ a) ((hk a).trans ha)
    have hv₀ : a (j v) = 0 := by
      apply hR
      change κ a v = R 0
      rw [hκ, map_zero]
      rfl
    refine (IsIrreducible.injective_or_eq_zero a).resolve_left (fun hinj ↦ hv (hj (hinj ?_)))
    rw [hv₀, map_zero, map_zero]
  let : AddCommGroup (coindV (B[A]).subtype (Representation.trivial ℂ (B[A]) ℂ)) :=
    Submodule.addCommGroup (R := ℂ) (M := K[J] → ℂ) _
  let c := (g (j v)).val 1 / (f (j v)).val 1
  refine ⟨c, sub_eq_zero.mp (hdet (g - c • f) ?_)⟩
  change (g (j v)).val 1 - ((g (j v)).val 1 / (f (j v)).val 1) * (f (j v)).val 1 = 0
  rw [div_mul_cancel₀ _ hval, sub_self]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1800000 in
/-- Intertwiners of an irreducible even orthogonal type into the
Grassmannian are proportional to any fixed nonzero intertwiner.

Blueprint: unitary_shimura.type_a_orthogonal_grassmann_multiplicity
-/
theorem exists_typeAEvenGrassmannIntertwiner_scalar
    (r q : ℕ) (hq : q ≤ r + 1) {V W : Type*}
    [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]
    [AddCommGroup W] [Module ℂ W] [Module ℝ W] [IsScalarTower ℝ ℂ W]
    (hV : Module.Finite ℂ V) (hW : Module.Finite ℂ W)
    (ρ : Representation ℂ K[T₀[r + 1]] V) [Representation.IsIrreducible ρ]
    (hρ : IsSmoothFiniteRepresentation (I := Iₛ[T₀[r + 1]]) hV (ρ.comp ιₛ[T₀[r + 1]]))
    (τ : Representation ℂ SO[T₀[r + 1]] W) [Representation.IsIrreducible τ]
    (j : τ.IntertwiningMap (ρ.comp ιₛ[T₀[r + 1]])) (hj : Function.Injective j) :
    let x : Fin (r + 1) ↪ T₀[r + 1] := ⟨Sum.inl, Sum.inl_injective⟩
    let A := typeAGrassmannCoordinateBlock x hq
    ∀ (f : ρ.IntertwiningMap P[A]), f ≠ 0 → ∀ (g : ρ.IntertwiningMap P[A]),
      ∃ c : ℂ, g = c • f := by
  intro x A f hf
  let ρ₀ : Representation ℂ SO[T₀[r + 1]] V := ρ.comp ιₛ[T₀[r + 1]]
  have hτ : IsSmoothFiniteRepresentation (I := Iₛ[T₀[r + 1]]) hW τ :=
    isSmoothFiniteRepresentation_of_injective_intertwining hV hW ρ₀ τ
      hρ j.toLinearMap hj (j.isIntertwining τ ρ₀)
  apply exists_grassmannIntertwiner_scalar_of_connectedEvaluation A (.inr (Fin.last r)) ρ τ j hj f hf
  intro a ha
  obtain ⟨_, _, _, _, _, _, v, _, hv, _, _, _, _, _, hev, hzero⟩ :=
    exists_typeAEvenGrassmannHighestWeight_with_matrix (r + 1) q hq hW τ hτ a ha
  exact ⟨v, hv, hev, hzero⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1300000 in
/-- Intertwiners of an irreducible odd orthogonal type into the
Grassmannian are proportional to any fixed nonzero intertwiner.

Blueprint: unitary_shimura.type_a_orthogonal_grassmann_multiplicity
-/
theorem exists_typeAOddGrassmannIntertwiner_scalar
    (r q : ℕ) (hq : q ≤ r) {V : Type*}
    [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]
    (hV : Module.Finite ℂ V) (ρ : Representation ℂ K[T₁[r]] V) [Representation.IsIrreducible ρ]
    (hρ : IsSmoothFiniteRepresentation (I := Iₛ[T₁[r]]) hV (ρ.comp ιₛ[T₁[r]])) :
    let x : Fin r ↪ T₁[r] := ⟨fun i ↦ .inr (.inl i), fun _ _ h ↦ Sum.inl.inj (Sum.inr.inj h)⟩
    let A := typeAGrassmannCoordinateBlock x hq
    ∀ (f : ρ.IntertwiningMap P[A]), f ≠ 0 → ∀ (g : ρ.IntertwiningMap P[A]),
      ∃ c : ℂ, g = c • f := by
  intro x A f hf
  let τ : Representation ℂ SO[T₁[r]] V := ρ.comp ιₛ[T₁[r]]
  have hodd : Odd (Fintype.card T₁[r]) := by
    simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_fin]
    exact ⟨r, by omega⟩
  let : Representation.IsIrreducible τ := isIrreducible_typeAOddGrassmannRestriction A (.inl ()) hodd ρ f hf
  apply exists_grassmannIntertwiner_scalar_of_connectedEvaluation A (.inl ()) ρ τ (IntertwiningMap.id τ)
    Function.injective_id f hf
  intro a ha
  obtain ⟨_, _, _, v, _, hv, _, _, _, _, _, _, hev, hzero⟩ :=
    exists_typeAOddGrassmannHighestWeight_with_evaluation r q hq hV τ hρ a ha
  exact ⟨v, hv, hev, hzero⟩

end Langlands.RealCoveringGroups
