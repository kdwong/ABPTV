import LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.ChamberCoordinates
import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.GradingStabilizer

/-! # The derived ideal and the split embedding in a chamber -/

noncomputable section

open scoped Classical
open RootPairing TauCeti Module LieAlgebra
open Representation (IntertwiningMap)

namespace Langlands.RealCoveringGroups.StandardIntegral

open HarishChandra HarishChandra.Parabolic HarishChandra.Jacquet

attribute [local instance 100] LieRing.ofAssociativeRing

universe w₀ κ γ ε

variable {ι X Y : Type*}
  [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
  {R : RootPairing ι ℝ X Y}
  {b : R.Base} {J : Set ι}
  {K : Type κ} {g : Type γ} {l : Type ε} {H p u : Type*} [Group H] [Group K]
  [LieRing p] [LieAlgebra ℂ p] [LieRing l] [LieAlgebra ℂ l] [LieRing g] [LieAlgebra ℂ g]
  [LieRing u] [LieAlgebra ℂ u]
  {P : HarishChandraPair K g} {Q : HarishChandraPair H l} {e : PairEmbedding Q P}

variable {A : Splitting e p} {a : l} {i : u →ₗ⁅ℂ⁆ g} {N : Set l}

section

variable (C : CartanRootData b J A a i N)
include C

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

set_option maxHeartbeats 1400000 in
/-- The negative eigenspace lies in the derived ideal.

Blueprint: unitary_shimura.chamber_involution
-/
theorem CartanRootData.negative_derived (θ : g ≃ₗ⁅ℂ⁆ g)
    (hk : ∀ Z, θ (P.embedding Z) = P.embedding Z) (v) (hv : θ v = -v) :
    v ∈ derivedSeries ℂ g 1 := by
  obtain ⟨x,w,U,h⟩ := C.hb v
  obtain ⟨Y,hY⟩ := C.hr.positive w
  have he : v - P.embedding U = C.j ((C.Z x).val + Y.val) := by
    rw [map_add,C.hZ,hY,h,add_sub_cancel_right]
  have hm : v - P.embedding U ∈ derivedSeries ℂ g 1 :=
    he.symm ▸ Osborne.semisimple_image C.j _
  have ht : θ (v - P.embedding U) ∈ derivedSeries ℂ g 1 :=
    LieIdeal.derivedSeries_map_le (f := θ.toLieHom) 1 (LieIdeal.mem_map hm)
  have hw := (derivedSeries ℂ g 1).sub_mem hm ht
  rw [map_sub,hv,hk,sub_sub_sub_cancel_right,sub_neg_eq_add,← two_smul ℂ] at hw
  have h₂ := (derivedSeries ℂ g 1).smul_mem ((2 : ℂ)⁻¹) hw
  rwa [inv_smul_smul₀ two_ne_zero] at h₂

set_option maxHeartbeats 1700000 in
/-- The negative of the real split embedding is real linear, with abelian complex span.

Blueprint: unitary_shimura.chamber_involution
-/
theorem CartanRootData.split_coordinates :
    ∃ L : Dual ℝ X →ₗ[ℝ] g, (∀ x, L x = -e.b (C.H₀ (x,0))) ∧
      ∀ v ∈ Submodule.span ℂ (Set.range L), ∀ w ∈ Submodule.span ℂ (Set.range L), ⁅v,w⁆ = 0 := by
  obtain ⟨ha,hc,_⟩ := C.coordinates
  have h (y z) : C.Z (y+z,0) = C.Z (y,0) + C.Z (z,0) :=
    sub_eq_iff_eq_add.mp (by rw [← ha,add_sub_cancel_right])
  let L : Dual ℝ X →ₗ[ℝ] g :=
    { toFun := fun y ↦ -C.j (C.Z (y,0))
      map_add' := fun y z ↦ by
        rw [h]
        change -C.j ((C.Z (y,0)).val + (C.Z (z,0)).val) = _
        rw [map_add,neg_add]
      map_smul' := fun r y ↦ by
        rw [hc]
        change -C.j ((r : ℂ) • (C.Z (y,0)).val) = r • -C.j (C.Z (y,0))
        rw [map_smul,Complex.coe_smul,smul_neg] }
  refine ⟨L,fun x ↦ by change -C.j (C.Z (x,0)) = _; rw [C.hZ],?_⟩
  let T := C.t.toSubmodule.map C.j.toLinearMap
  have hu : Submodule.span ℂ (Set.range L) ≤ T := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨y,rfl⟩
    exact T.neg_mem ⟨_,(C.Z (y,0)).property,rfl⟩
  intro v hv w hw
  obtain ⟨Y,hY,rfl⟩ := hu hv
  obtain ⟨Z,hZ,rfl⟩ := hu hw
  change ⁅C.j Y,C.j Z⁆ = 0
  have h₀ : ⁅Y,Z⁆ = 0 :=
    congrArg Subtype.val (trivial_lie_zero C.t C.t ⟨Y,hY⟩ ⟨Z,hZ⟩)
  rw [← C.j.map_lie,h₀,map_zero]

end

section

variable (C : CartanPresentation b J A a i N)
include C

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The same assertion for a Cartan presentation.

Blueprint: unitary_shimura.chamber_involution
-/
theorem CartanPresentation.negative_derived (θ : g ≃ₗ⁅ℂ⁆ g)
    (hk : ∀ Z, θ (P.embedding Z) = P.embedding Z) (v) (hv : θ v = -v) :
    v ∈ derivedSeries ℂ g 1 :=
  C.toCartanRootData.negative_derived θ hk v hv

/-- The same assertion for a Cartan presentation.

Blueprint: unitary_shimura.chamber_involution
-/
theorem CartanPresentation.split_coordinates :
    ∃ L : Dual ℝ X →ₗ[ℝ] g, (∀ x, L x = -e.b (C.H₀ (x,0))) ∧
      ∀ v ∈ Submodule.span ℂ (Set.range L), ∀ w ∈ Submodule.span ℂ (Set.range L), ⁅v,w⁆ = 0 :=
  C.toCartanRootData.split_coordinates

end

variable (C : CartanChamber.{w₀} b J A a i N)
include C

/-- The same conclusion for a chamber equipped with its minimal walls.

Blueprint: unitary_shimura.chamber_involution
-/
theorem CartanChamber.negative_derived (θ : g ≃ₗ⁅ℂ⁆ g)
    (hk : ∀ Z, θ (P.embedding Z) = P.embedding Z) (v) (hv : θ v = -v) :
    v ∈ derivedSeries ℂ g 1 :=
  C.toCartanPresentation.negative_derived θ hk v hv

/-- The same conclusion for a chamber equipped with its minimal walls.

Blueprint: unitary_shimura.chamber_involution
-/
theorem CartanChamber.split_coordinates :
    ∃ L : Dual ℝ X →ₗ[ℝ] g, (∀ x, L x = -e.b (C.H₀ (x,0))) ∧
      ∀ v ∈ Submodule.span ℂ (Set.range L), ∀ w ∈ Submodule.span ℂ (Set.range L), ⁅v,w⁆ = 0 :=
  C.toCartanPresentation.split_coordinates

end Langlands.RealCoveringGroups.StandardIntegral
