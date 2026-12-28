import LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.TransportPresentation
import LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.ChamberRegular
import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.RestrictCartan
import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.RegularParabolic

/-! # Construct the opposite Cartan presentation from the initial one -/

noncomputable section

open scoped Classical
open RootPairing TauCeti Module LieAlgebra
open Representation (IntertwiningMap)

namespace Langlands.RealCoveringGroups.StandardIntegral

open HarishChandra HarishChandra.Parabolic HarishChandra.Jacquet

attribute [local instance 100] LieRing.ofAssociativeRing

universe κ γ ε

variable {ι X Y : Type*}
  [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
  {R : RootPairing ι ℝ X Y}
  {b : R.Base} {J : Set ι}
  {K : Type κ} {g : Type γ} {l : Type ε} {H p u : Type*} [Group H] [Group K]
  [LieRing p] [LieAlgebra ℂ p] [LieRing l] [LieAlgebra ℂ l] [LieRing g] [LieAlgebra ℂ g]
  [LieRing u] [LieAlgebra ℂ u]
  {P : HarishChandraPair K g} {Q : HarishChandraPair H l} {e : PairEmbedding Q P}

variable {A : Splitting e p} {a : l} {i : u →ₗ⁅ℂ⁆ g} {N : Set l}

variable (C : CartanPresentation b J A a i N)
include C

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable [Fintype ι] [R.IsRootSystem] [R.IsCrystallographic] [R.IsReduced] [R.flip.IsReduced]

variable {q : Type*} [LieRing q] [LieAlgebra ℂ q] {B : Splitting e q} [HasCentralRadical ℂ g]

set_option maxHeartbeats 3500000 in
/-- One Cartan presentation suffices. Its opposite has the same positive grading values.

Blueprint: unitary_shimura.opposite_presentation
-/
theorem CartanPresentation.opposite (ho : Opposite A B a)
    (hc : ∃ δ : Dual ℝ X, (∀ j ∈ b.support, 0 < δ (R.root j)) ∧
      ∀ V ∈ Set.range i, V ≠ 0 → ∀ z : ℂ, ⁅e.b (C.H₀ (δ,0)),V⁆ = z • V → 0 < z.re)
    (θ : g ≃ₗ⁅ℂ⁆ g) (hi : Function.Involutive θ)
    (hK : ∀ U, θ (P.embedding U) = P.embedding U)
    (ht : ∀ v, θ (e.b (C.H₀ (v,0))) = -e.b (C.H₀ (v,0))) :
    ∃ (M : Set l) (F : CartanPresentation b J B (-a) (θ.toLieHom.comp i) M),
      (∀ v, F.H₀ (v,0) = -C.H₀ (v,0)) ∧
      ∀ δ, (∀ V ∈ Set.range i, V ≠ 0 → ∀ z : ℂ, ⁅e.b (C.H₀ (δ,0)),V⁆ = z • V → 0 < z.re) →
        ∀ V ∈ Set.range (θ.toLieHom.comp i), V ≠ 0 →
          ∀ z : ℂ, ⁅e.b (F.H₀ (δ,0)),V⁆ = z • V → 0 < z.re := by
  obtain ⟨L,hL,ha⟩ := C.split_coordinates
  have hf := (C.chamber_regular L hL ha θ hK ht hc).1
  have had := compact_commutes θ hi hK hf (C.negative_derived θ hK)
  have hθ (X) : θ X = X ↔ ∃ U, P.embedding U = X := by
    refine ⟨hf X,?_⟩
    rintro ⟨U,rfl⟩
    exact hK U
  have hh : θ (e.b a) = -e.b a := by rw [← C.h₀,ht]
  have hz (X) : ⁅e.b a,X⁆ = 0 ↔ ∃ Y, e.b Y = X := by
    rw [ho.centralizer]
    exact exists_congr fun _ ↦ eq_comm
  obtain ⟨φ,_,he,_⟩ := restrict_cartan hz A.compact_intersection θ hi hθ hh
  obtain ⟨F,hF⟩ := C.transport ho θ hi hK had hh φ he
  refine ⟨_,F,fun v ↦ ?_,fun δ hp ↦ ?_⟩
  · apply e.faithful
    rw [hF,he,ht,map_neg]
  rintro _ ⟨X,rfl⟩ hn z hv
  have hn' : i X ≠ 0 := fun h ↦ hn (show θ (i X) = 0 by rw [h,map_zero])
  apply hp (i X) ⟨X,rfl⟩ hn' z
  apply θ.injective
  change θ ⁅e.b (C.H₀ (δ,0)),i X⁆ = θ (z • i X)
  rw [θ.map_lie,map_smul,← he,← hF]
  exact hv

end Langlands.RealCoveringGroups.StandardIntegral
