import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAOrthogonalExteriorBlockOccurrence
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAEvenGrassmannReflectedSummand
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalReflectedIrreducibility

/-! # Irreducibility of actual orthogonal exterior orbit spans -/

noncomputable section

open Matrix Representation
open scoped TensorProduct

namespace Langlands.RealCoveringGroups

set_option quotPrecheck false

variable {J : Type*} [Fintype J] [LinearOrder J]

local notation "K" => typeAGeneralLinearOrthogonalSubgroup J
local notation "SO" => ↥(Matrix.specialOrthogonalGroup J ℝ)
local notation "N" => (GeneralLinearGroup.det.comp (K).subtype).ker
local notation "ιₛ" => ((N).subtype.comp (typeASpecialOrthogonalToDeterminantKernel (J := J)))
local notation "W[" k "]" => (⋀[ℂ]^k (J → ℂ))
local notation "V[" k "]" => (W[k] ⊗[ℂ] W[k])
local notation "E[" k "]" => typeAOrthogonalExteriorTensorRepresentation (J := J) k
local notation "C[" k "," y "]" => compactExteriorTensorOrbitSpan k y
local notation "P[" k "," x "]" => typeAOrthogonalExteriorOrbit k x

local instance orbitIrreducibilityTensorGroup (k : ℕ) : AddCommGroup V[k] :=
  Module.addCommMonoidToAddCommGroup ℂ

set_option backward.isDefEq.respectTransparency false in
private def connectedExteriorOrbitIn (k : ℕ) (x y : V[k]) :
    Subrepresentation ((P[k,x]).toRepresentation.comp ιₛ) where
  toSubmodule := (C[k,y]).toSubmodule.comap (P[k,x]).toSubmodule.subtype
  apply_mem_toSubmodule t z hz := by
    change E[k] (ιₛ t) z.val ∈ (C[k,y]).toSubmodule
    rw [typeAOrthogonalExteriorTensor_apply_specialOrthogonal]
    exact (C[k,y]).apply_mem_toSubmodule t hz

set_option backward.isDefEq.respectTransparency false in
private def connectedExteriorOrbitInEquiv (k : ℕ) (x y : V[k])
    (h : (C[k,y]).toSubmodule ≤ (P[k,x]).toSubmodule) :
    (C[k,y]).toRepresentation.Equiv (connectedExteriorOrbitIn k x y).toRepresentation := by
  let S := connectedExteriorOrbitIn k x y
  let i : (C[k,y]).toRepresentation.IntertwiningMap S.toRepresentation :=
    ⟨(Submodule.inclusion h).codRestrict S.toSubmodule (fun z ↦ z.property), fun t ↦
      LinearMap.ext fun z ↦ Subtype.ext (Subtype.ext (by
        change (compactExteriorTensorRepresentation k t) z.val = E[k] (ιₛ t) z.val
        rw [typeAOrthogonalExteriorTensor_apply_specialOrthogonal]))⟩
  exact i.ofBijective ⟨fun _ _ he ↦ Subtype.ext (congrArg (fun z : S.toSubmodule ↦ z.val.val) he),
    fun z ↦ ⟨⟨z.val.val, z.property⟩, Subtype.ext (Subtype.ext rfl)⟩⟩

/-- Irreducibility is preserved by an equivalence of representations. -/
theorem irreducible_of_exteriorOrbitEquiv {G V₁ V₂ : Type*} [Group G]
    [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
    {ρ : Representation ℂ G V₁} {σ : Representation ℂ G V₂} [Representation.IsIrreducible ρ]
    (e : ρ.Equiv σ) : Representation.IsIrreducible σ :=
  (irreducible_iff_isSimpleModule_asModule σ).mpr (IsSimpleModule.congr
    (LinearEquiv.ofBijective (IntertwiningMap.equivLinearMapAsModule σ ρ e.symm.toIntertwiningMap) e.symm.bijective))

set_option backward.isDefEq.respectTransparency false in
private theorem disjoint_exteriorOrbitSubrepresentations {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ G V} (S T : Subrepresentation ρ)
    [Representation.IsIrreducible S.toRepresentation] [Representation.IsIrreducible T.toRepresentation]
    (h : ¬ Nonempty (S.toRepresentation.Equiv T.toRepresentation)) :
    Disjoint S.toSubmodule T.toSubmodule := by
  by_contra hd
  let U := S ⊓ T
  let : Nontrivial U.toSubmodule := Submodule.nontrivial_iff_ne_bot.mpr (fun he ↦ hd (disjoint_iff.mpr he))
  let i : U.toRepresentation.IntertwiningMap S.toRepresentation :=
    ⟨Submodule.inclusion inf_le_left, fun _ ↦ by ext; rfl⟩
  let j : U.toRepresentation.IntertwiningMap T.toRepresentation :=
    ⟨Submodule.inclusion inf_le_right, fun _ ↦ by ext; rfl⟩
  have hi : Function.Injective i := Submodule.inclusion_injective inf_le_left
  have hj : Function.Injective j := Submodule.inclusion_injective inf_le_right
  have hi₀ : i ≠ 0 := fun he ↦ (LinearMap.ne_zero_of_injective (f := i.toLinearMap) hi) (by rw [he]; rfl)
  have hj₀ : j ≠ 0 := fun he ↦ (LinearMap.ne_zero_of_injective (f := j.toLinearMap) hj) (by rw [he]; rfl)
  let ei := i.ofBijective ⟨hi, (IsIrreducible.surjective_or_eq_zero i).resolve_right hi₀⟩
  let ej := j.ofBijective ⟨hj, (IsIrreducible.surjective_or_eq_zero j).resolve_right hj₀⟩
  exact h ⟨ei.symm.trans ej⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 950000 in
/-- Below half the dimension the irreducible connected orbit gives an
irreducible orthogonal orbit.

Blueprint: unitary_shimura.type_a_orthogonal_exterior_irreducible
-/
theorem isIrreducible_typeAOrthogonalExteriorOrbit_of_lt (k : ℕ)
    (p : Fin k × Bool ↪ J) (c : Fin k → ℂ) (hk : 2 * k < Fintype.card J) :
    let x := coordinatePairWedge p c ⊗ₜ[ℂ] coordinatePairWedge p c
    Representation.IsIrreducible (k := ℂ) (G := SO) (V := (C[k,x]).toSubmodule) (C[k,x]).toRepresentation →
    Representation.IsIrreducible (k := ℂ) (G := K) (V := (P[k,x]).toSubmodule) (P[k,x]).toRepresentation := by
  intro x hI
  let := hI
  let P := P[k,x]
  let C := C[k,x]
  let τ : Representation ℂ SO P.toSubmodule := P.toRepresentation.comp ιₛ
  have hspan : P.toSubmodule = C.toSubmodule := typeAOrthogonalExteriorOrbitSpan_eq_of_lt k p c hk
  let E := LinearEquiv.ofEq C.toSubmodule P.toSubmodule hspan.symm
  let i : C.toRepresentation.IntertwiningMap τ :=
    ⟨E.toLinearMap, fun t ↦ LinearMap.ext fun v ↦ Subtype.ext (by
      change compactExteriorTensorRepresentation k t v.val = E[k] (ιₛ t) v.val
      rw [typeAOrthogonalExteriorTensor_apply_specialOrthogonal])⟩
  let : Representation.IsIrreducible τ := irreducible_of_exteriorOrbitEquiv (i.ofBijective E.bijective)
  let restrict (S : Subrepresentation P.toRepresentation) : Subrepresentation τ :=
    ⟨S.toSubmodule, fun t _ hv ↦ S.apply_mem_toSubmodule (ιₛ t) hv⟩
  have hbt : (⊥ : Subrepresentation P.toRepresentation) ≠ ⊤ := fun h ↦
    (bot_ne_top : (⊥ : Subrepresentation τ) ≠ ⊤) (congrArg restrict h)
  refine { exists_pair_ne := ⟨⊥, ⊤, hbt⟩, eq_bot_or_eq_top := fun S ↦
    (eq_bot_or_eq_top (restrict S)).imp (fun h ↦ ?_) (fun h ↦ ?_) }
  · exact Subrepresentation.toSubmodule_injective
      (congrArg (fun R : Subrepresentation τ ↦ R.toSubmodule) h)
  · exact Subrepresentation.toSubmodule_injective
      (congrArg (fun R : Subrepresentation τ ↦ R.toSubmodule) h)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1300000 in
/-- Inequivalent reflected connected exterior orbits give an irreducible
orthogonal exterior orbit.

Blueprint: unitary_shimura.type_a_orthogonal_exterior_irreducible
-/
theorem isIrreducible_typeAOrthogonalExteriorOrbit_of_reflectedConnected
    (j : J) (k : ℕ) (x : V[k]) (hV : Module.Finite ℂ V[k]) :
    let y := E[k] (typeAOrthogonalReflection j) x
    Representation.IsIrreducible (k := ℂ) (G := SO) (V := (C[k,x]).toSubmodule) (C[k,x]).toRepresentation →
    Representation.IsIrreducible (k := ℂ) (G := SO) (V := (C[k,y]).toSubmodule) (C[k,y]).toRepresentation →
    ¬ Nonempty ((C[k,x]).toRepresentation.Equiv (C[k,y]).toRepresentation) →
    Representation.IsIrreducible (k := ℂ) (G := K) (V := (P[k,x]).toSubmodule) (P[k,x]).toRepresentation := by
  intro y hx hy hne
  let := hV
  let := hx
  let := hy
  let g := typeAOrthogonalReflection j
  let P := P[k,x]
  let S := connectedExteriorOrbitIn k x x
  let T := connectedExteriorOrbitIn k x y
  have hspan : P.toSubmodule = (C[k,x]).toSubmodule ⊔ (C[k,y]).toSubmodule :=
    typeAOrthogonalExteriorOrbitSpan_eq_sup j k x
  have hS : (C[k,x]).toSubmodule ≤ P.toSubmodule := by rw [hspan]; exact le_sup_left
  have hT : (C[k,y]).toSubmodule ≤ P.toSubmodule := by rw [hspan]; exact le_sup_right
  let eS := connectedExteriorOrbitInEquiv k x x hS
  let eT := connectedExteriorOrbitInEquiv k x y hT
  let : Representation.IsIrreducible (k := ℂ) (G := SO) (V := S.toSubmodule) S.toRepresentation :=
    irreducible_of_exteriorOrbitEquiv eS
  let : Representation.IsIrreducible (k := ℂ) (G := SO) (V := T.toSubmodule) T.toRepresentation :=
    irreducible_of_exteriorOrbitEquiv eT
  have hne' : ¬ Nonempty (S.toRepresentation.Equiv T.toRepresentation) := fun ⟨e⟩ ↦
    hne ⟨eS.trans (e.trans eT.symm)⟩
  have hST : IsCompl S.toSubmodule T.toSubmodule := by
    refine ⟨disjoint_exteriorOrbitSubrepresentations S T hne', codisjoint_iff.mpr (top_unique ?_)⟩
    intro v _
    have hv : v.val ∈ (C[k,x]).toSubmodule ⊔ (C[k,y]).toSubmodule :=
      (congrArg (fun U : Submodule ℂ V[k] ↦ v.val ∈ U) hspan).mp v.property
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp hv
    exact Submodule.mem_sup.mpr ⟨⟨a, hS ha⟩, ha, ⟨b, hT hb⟩, hb, Subtype.ext hab⟩
  have hmap (w : V[k]) (hw : (C[k,w]).toSubmodule ≤ P.toSubmodule) :
      (connectedExteriorOrbitIn k x w).toSubmodule.map (P.toRepresentation g) =
        (connectedExteriorOrbitIn k x (E[k] g w)).toSubmodule := by
    ext v
    change _ ↔ v.val ∈ (C[k,E[k] g w]).toSubmodule
    rw [← typeAOrthogonalExteriorTensor_map_connectedOrbit]
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z.val, hz, rfl⟩
    · rintro ⟨z, hz, he⟩
      exact ⟨⟨z, hw hz⟩, hz, Subtype.ext he⟩
  have hswap : S.toSubmodule.map (P.toRepresentation g) = T.toSubmodule := hmap x hS
  have hrr : E[k] g y = x := by
    change E[k] g (E[k] g x) = x
    rw [← Module.End.mul_apply, ← map_mul, typeAOrthogonalReflection_mul_self j, map_one, Module.End.one_apply]
  have hswap' : T.toSubmodule.map (P.toRepresentation g) = S.toSubmodule := by
    simpa only [hrr] using hmap y hT
  let : Module.Finite ℂ P.toSubmodule := Module.Finite.of_injective P.toSubmodule.subtype Subtype.val_injective
  exact isIrreducible_of_inequivalent_exchanged_summands ιₛ P.toRepresentation S T hST hne' g hswap hswap'

end Langlands.RealCoveringGroups
