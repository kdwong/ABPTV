import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAOrthogonalGrassmannCompactFinite
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAOrthogonalGrassmannMultiplicity
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAEvenGrassmannFirstOccurrence
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAOddGrassmannFirstOccurrence
import LanglandsLean.RepresentationTheory.RealCoveringGroups.MultiplicityFreeEmbedding

/-! # Inclusions of the smooth compact-finite real Grassmannian representations -/

noncomputable section

open Matrix Representation
open scoped ContDiff Manifold Matrix.Norms.Operator MonoidAlgebra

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
local notation "Z[" A "," b "]" => typeAOrthogonalGrassmannCompactFiniteFunctions A b
local notation "T₀[" r "]" => (Fin r ⊕ Fin r)
local notation "T₁[" r "]" => (Unit ⊕ (Fin r ⊕ Fin r))

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3000000 in
private theorem exists_grassmannCompactFiniteEmbedding_of_occurrence.{u}
    {J : Type u} [Fintype J] [DecidableEq J] (A A' : Finset J) (b : J) :
    let := typeAOrthogonalChartedSpace b
    (∀ {V : Type u} [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]
      (hV : Module.Finite ℂ V) (ρ : Representation ℂ K[J] V) [Representation.IsIrreducible ρ],
      IsSmoothFiniteRepresentation (I := Iₛ[J]) hV (ρ.comp ιₛ[J]) →
      ∀ f : ρ.IntertwiningMap P[A], f ≠ 0 →
        (∀ g : ρ.IntertwiningMap P[A], ∃ c : ℂ, g = c • f) ∧
        (∃ g : ρ.IntertwiningMap P[A'], Function.Injective g ∧
          ∀ w, ContMDiff Iₛ[J] 𝓘(ℝ, ℂ) ∞ (g w).val ∧ g w ∈ kFiniteVectors P[A'])) →
    ∃ e : (Z[A,b]).toRepresentation.IntertwiningMap (Z[A',b]).toRepresentation, Function.Injective e := by
  intro atlas hlaw
  let := atlas
  let Z := Z[A,b]
  let Y := Z[A',b]
  let : AddCommGroup (coindV (B[A]).subtype (Representation.trivial ℂ (B[A]) ℂ)) :=
    Submodule.addCommGroup (R := ℂ) (M := K[J] → ℂ) _
  let : AddCommGroup (coindV (B[A']).subtype (Representation.trivial ℂ (B[A']) ℂ)) :=
    Submodule.addCommGroup (R := ℂ) (M := K[J] → ℂ) _
  let : AddCommGroup Z.toSubmodule := Submodule.addCommGroup (R := ℂ) Z.toSubmodule
  let : AddCommGroup Y.toSubmodule := Submodule.addCommGroup (R := ℂ) Y.toSubmodule
  let j : Z.toRepresentation.IntertwiningMap P[A] := ⟨Z.toSubmodule.subtype, fun _ ↦ by ext; rfl⟩
  let i (S : Subrepresentation Z.toRepresentation) : S.toRepresentation.IntertwiningMap Z.toRepresentation :=
    ⟨S.toSubmodule.subtype, fun _ ↦ by ext; rfl⟩
  let f (S : Subrepresentation Z.toRepresentation) := j.comp (i S)
  have hfi (S : Subrepresentation Z.toRepresentation) : Function.Injective (f S) :=
    Subtype.val_injective.comp Subtype.val_injective
  have hf (S : Subrepresentation Z.toRepresentation)
      [Representation.IsIrreducible (k := ℂ) (G := K[J]) (V := S.toSubmodule) S.toRepresentation] :
      f S ≠ 0 := by
    let : Nontrivial S.toRepresentation.asModule :=
      IsSimpleModule.nontrivial ℂ[K[J]] S.toRepresentation.asModule
    let : Nontrivial S.toSubmodule := S.toRepresentation.asModuleEquiv.symm.toEquiv.nontrivial
    obtain ⟨v, hv⟩ := exists_ne (0 : S.toSubmodule)
    intro h
    apply hv
    apply hfi S
    rw [h]
    rfl
  have hdata (S : Subrepresentation Z.toRepresentation)
      [Representation.IsIrreducible (k := ℂ) (G := K[J]) (V := S.toSubmodule) S.toRepresentation] :
      (∀ g : S.toRepresentation.IntertwiningMap P[A], ∃ c : ℂ, g = c • f S) ∧
      (∃ g : S.toRepresentation.IntertwiningMap P[A'], Function.Injective g ∧
        ∀ w, ContMDiff Iₛ[J] 𝓘(ℝ, ℂ) ∞ (g w).val ∧ g w ∈ kFiniteVectors P[A']) := by
    let := Module.restrictScalars ℝ ℂ S.toSubmodule
    let := IsScalarTower.restrictScalars ℝ ℂ S.toSubmodule
    obtain ⟨hS, hs⟩ := finite_smooth_of_typeAOrthogonalGrassmannCompactFiniteFunctions
      A b S.toRepresentation (i S) Subtype.val_injective
    have hss : IsSmoothFiniteRepresentation (I := Iₛ[J]) hS (S.toRepresentation.comp ιₛ[J]) :=
      hs.comp (ιₛ[J]) (contMDiff_typeASpecialOrthogonal_inclusion b)
    exact hlaw hS S.toRepresentation hss (f S) (hf S)
  apply exists_injective_intertwiningMap_of_multiplicityFree Z.toRepresentation Y.toRepresentation
    (isSemisimple_typeAOrthogonalGrassmannCompactFiniteFunctions A b)
  · rintro S T hS hT ⟨e⟩
    let := hS
    let := hT
    obtain ⟨c, hc⟩ := (hdata S).1 ((f T).comp e.toIntertwiningMap)
    have he (w : S.toSubmodule) : (e w).val = c • w.val := by
      apply Subtype.ext
      exact DFunLike.congr_fun hc w
    have hc₀ : c ≠ 0 := by
      intro hz
      apply hf T
      apply DFunLike.ext
      intro w
      obtain ⟨v, rfl⟩ := e.surjective w
      have h := DFunLike.congr_fun hc v
      rwa [hz, zero_smul] at h
    apply le_antisymm
    · intro w hw
      have hz : c • w ∈ T := (he ⟨w, hw⟩) ▸ (e ⟨w, hw⟩).property
      have ht := T.toSubmodule.smul_mem c⁻¹ hz
      change w ∈ T.toSubmodule
      simpa only [smul_smul, inv_mul_cancel₀ hc₀, one_smul] using ht
    · intro w hw
      obtain ⟨v, hv⟩ := e.surjective (⟨w, hw⟩ : T.toSubmodule)
      have hw' : w = c • v.val := (congrArg Subtype.val hv).symm.trans (he v)
      exact hw'.symm ▸ S.toSubmodule.smul_mem c v.property
  · intro S hS
    let := hS
    obtain ⟨g, hg, hprop⟩ := (hdata S).2
    refine ⟨⟨g.toLinearMap.codRestrict Y.toSubmodule (fun w ↦ ?_),
      fun k ↦ LinearMap.ext fun w ↦ Subtype.ext (g.isIntertwining _ _ k w)⟩,
      fun _ _ h ↦ hg (congrArg Subtype.val h)⟩
    exact (mem_typeAOrthogonalGrassmannCompactFiniteFunctions_iff A' b (g w)).mpr (hprop w)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2600000 in
/-- The orthogonal Grassmannian functions in smaller degree embed into the
smooth compact-finite functions in larger degree in even dimension.

Blueprint: unitary_shimura.type_a_orthogonal_grassmann_embedding
-/
theorem exists_typeAEvenGrassmannCompactFiniteEmbedding
    (r q p : ℕ) (hqp : q < p) (hp : p ≤ r + 1) :
    let x : Fin (r + 1) ↪ T₀[r + 1] := ⟨Sum.inl, Sum.inl_injective⟩
    let b : T₀[r + 1] := .inr (Fin.last r)
    let A := typeAGrassmannCoordinateBlock x ((Nat.le_of_lt hqp).trans hp)
    let A' := typeAGrassmannCoordinateBlock x hp
    ∃ e : (Z[A,b]).toRepresentation.IntertwiningMap (Z[A',b]).toRepresentation, Function.Injective e := by
  intro x b A A'
  let hq := (Nat.le_of_lt hqp).trans hp
  apply exists_grassmannCompactFiniteEmbedding_of_occurrence A A' b
  intro V _ _ _ _ hV ρ hI hρ f hf
  let := hV
  let τ : Representation ℂ SO[T₀[r + 1]] V := ρ.comp ιₛ[T₀[r + 1]]
  let : Nontrivial ρ.asModule := IsSimpleModule.nontrivial ℂ[K[T₀[r + 1]]] ρ.asModule
  let : Nontrivial V := ρ.asModuleEquiv.symm.toEquiv.nontrivial
  let : Nontrivial τ.asModule := τ.asModuleEquiv.toEquiv.nontrivial
  let : IsArtinian ℂ[SO[T₀[r + 1]]] τ.asModule := isArtinian_of_tower ℂ inferInstance
  obtain ⟨S, hS⟩ := IsAtomic.exists_atom (Submodule ℂ[SO[T₀[r + 1]]] τ.asModule)
  let σ := Representation.ofModule (k := ℂ) (G := SO[T₀[r + 1]]) S
  let : Representation.IsIrreducible σ := (isSimpleModule_iff_irreducible_ofModule S).mp
    (isSimpleModule_iff_isAtom.mpr hS)
  let E : σ.asModule ≃ₗ[ℂ[SO[T₀[r + 1]]]] S :=
    { σ.asModuleEquiv.toAddEquiv.trans (RestrictScalars.addEquiv ℂ ℂ[SO[T₀[r + 1]]] S) with
      map_smul' := Representation.smul_ofModule_asModule S }
  let j : σ.IntertwiningMap τ :=
    (IntertwiningMap.equivLinearMapAsModule σ τ).symm (S.subtype.comp E.toLinearMap)
  have hj : Function.Injective j := S.subtype_injective.comp E.injective
  let hW := Module.Finite.of_injective j.toLinearMap hj
  let := Module.restrictScalars ℝ ℂ (RestrictScalars ℂ ℂ[SO[T₀[r + 1]]] S)
  let := IsScalarTower.restrictScalars ℝ ℂ (RestrictScalars ℂ ℂ[SO[T₀[r + 1]]] S)
  refine ⟨exists_typeAEvenGrassmannIntertwiner_scalar r q hq hV hW ρ hρ σ j hj f hf, ?_⟩
  obtain ⟨_, _, _, _, m, _, _, _, _, _, _, hz, hocc⟩ :=
    exists_typeAEvenGrassmannWeight_with_orthogonalOccurrence r q hq hV hW ρ hρ σ j hj f hf
  exact hocc p hp (fun i hi ↦ hz i ((Nat.le_of_lt hqp).trans hi)) (hz _ (by change q ≤ r; omega))

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2500000 in
/-- The orthogonal Grassmannian functions in smaller degree embed into the
smooth compact-finite functions in larger degree in odd dimension.

Blueprint: unitary_shimura.type_a_orthogonal_grassmann_embedding
-/
theorem exists_typeAOddGrassmannCompactFiniteEmbedding
    (r q p : ℕ) (hqp : q < p) (hp : p ≤ r) :
    let x : Fin r ↪ T₁[r] := ⟨fun i ↦ .inr (.inl i), fun _ _ h ↦ Sum.inl.inj (Sum.inr.inj h)⟩
    let b : T₁[r] := .inl ()
    let A := typeAGrassmannCoordinateBlock x ((Nat.le_of_lt hqp).trans hp)
    let A' := typeAGrassmannCoordinateBlock x hp
    ∃ e : (Z[A,b]).toRepresentation.IntertwiningMap (Z[A',b]).toRepresentation, Function.Injective e := by
  intro x b A A'
  let hq := (Nat.le_of_lt hqp).trans hp
  apply exists_grassmannCompactFiniteEmbedding_of_occurrence A A' b
  intro V _ _ _ _ hV ρ hI hρ f hf
  refine ⟨exists_typeAOddGrassmannIntertwiner_scalar r q hq hV ρ hρ f hf, ?_⟩
  obtain ⟨_, _, _, m, _, _, _, _, _, _, hz, hocc⟩ :=
    exists_typeAOddGrassmannWeight_with_orthogonalOccurrence r q hq hV ρ hρ f hf
  exact hocc p hp (fun i hi ↦ hz i ((Nat.le_of_lt hqp).trans hi))

end Langlands.RealCoveringGroups
