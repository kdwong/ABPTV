import LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.CentralizerArrangement
import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.RelativeLeviExists
import LanglandsLean.RepresentationTheory.HarishChandra.Induction.InducingFamily
import LanglandsLean.RepresentationTheory.HarishChandra.Induction.InducingWeights
import LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.RelativeOccurrence
import LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.CentralSplitCoordinates
import LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.WeylSigns

/-! # The entire chamber family from the original Cartan refinements -/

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

variable (C : CartanChamber.{w₀} b J A a i N)
include C

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable [Fintype ι] [R.IsRootSystem] [R.IsCrystallographic] [R.IsReduced] [R.flip.IsReduced]

variable {I : Type*} [Fintype I] {Z : I → P.group.Lie} {S : SplitCartan P b Z}

universe w₁

variable {p' u' : Type*} [LieRing p'] [LieAlgebra ℂ p'] [LieRing u'] [LieAlgebra ℂ u']
  {B : Splitting e p'} {i' : u' →ₗ⁅ℂ⁆ g} {M : Set l}

variable {N' M' : Set g} [HasCentralRadical ℂ g]

variable [HasCentralRadical ℂ l] {D : Type*} {r : D → H}

set_option maxHeartbeats 4450000 in
/-- All intermediate parabolics, opposition, and both inverse images at each wall.

Blueprint: unitary_shimura.cartan_arrangement
-/
theorem CartanChamber.arrangement {ξ : X}
    (F : CartanChamber.{w₁} b J B (-a) i' M) (ho : Opposite A B a)
    (hstab : ∀ k, P.adjoint k (e.b a) = e.b a → ∃ h, k = e.i h)
    (hμ : ∀ y, killingForm ℂ g (e.b a) (e.b (C.H₀ (y,0))) = (y ξ : ℂ))
    (W : RestrictedIwasawa S N' M')
    (hA : ∀ y, S.A y = -e.b (C.H₀ (y,0)))
    (hneg : ∀ y, F.H₀ (y,0) = -C.H₀ (y,0))
    (hC : Submodule.span ℂ (Set.range i) = Submodule.span ℂ M')
    (hi : Submodule.span ℂ (Set.range i') = Submodule.span ℂ N')
    (hd : ∀ f : Q.group.Coord, (∀ k, Q.group.point (r k) f = 0) → f = 0)
    (hk : ∀ k, ∃ l, S.compact.a l = e.i (r k))
    (θ : g ≃ₗ⁅ℂ⁆ g) (hK : ∀ U, θ (P.embedding U) = P.embedding U)
    (ht : ∀ x, θ (e.b (C.H₀ (x,0))) = -e.b (C.H₀ (x,0)))
    (hc : ∃ δ : Dual ℝ X, (∀ j ∈ b.support, 0 < δ (R.root j)) ∧
      ∀ V ∈ Set.range i, V ≠ 0 → ∀ z : ℂ, ⁅e.b (C.H₀ (δ,0)),V⁆ = z • V → 0 < z.re)
    (hinv : Function.Involutive θ)
    {σ : g →ₗ⋆[ℂ] g} (hσ : Function.Involutive σ) (hb : ∀ X Y, σ ⁅X,Y⁆ = ⁅σ X,σ Y⁆)
    (hreal : ∀ y, σ (e.b (C.H₀ (y,0))) = e.b (C.H₀ (y,0)))
    (hz : ∀ U, P.embedding U ∈ Submodule.span ℂ (Set.range fun j ↦ P.embedding (Z j)))
    (hreal₀ : ∀ j, σ (P.embedding (Z j)) = P.embedding (Z j)) :
    ∃ s t : RelativeChamber R J ξ, s.val = ∅ ∧ t.val = Finset.univ ∧
      ∃ (T : RelativeChamber R J ξ → LieSubalgebra ℂ g) (U : ∀ i, Splitting e (T i)),
        (∀ i : RelativeChamber R J ξ, ∀ v, (∀ r : ↥(relativeWalls R J ξ), r.val v ≠ 0) →
          (∀ r : ↥(relativeWalls R J ξ), r ∈ i.val ↔ r.val v < 0) →
          (U i).IsGradedBy (C.inducingDirection v)) ∧
        Opposite (U s) (U t) a ∧ (∀ i, ∃ j c, Opposite (U i) (U j) c) ∧
        ∀ (i j : RelativeChamber R J ξ) r, i.val ⊆ j.val → j.val \ i.val = {r} →
          Nonempty (WallLevi.{γ} (U i) (U j) (splitExtension C.inducingDirection) (complexWall r.val)) := by
  obtain ⟨hξ,he⟩ := C.inducing_grade hμ
  let o : leviSpace R J := ⟨ξ,(mem_leviSpace _ _ _).mpr hξ.2.1⟩
  have he' : C.inducingDirection o = a := he
  have hp (r : ↥(relativeWalls R J ξ)) : r.val o = 1 := relative_wall_one R J ξ o.property r
  obtain ⟨s,t,hs,ht'⟩ := SignChamber.ends (γ := fun r : ↥(relativeWalls R J ξ) ↦ r.val) o hp
  obtain ⟨ha,hf,_⟩ := C.inducing_properties ho W hA hd hk
  have hw := C.inducing_weights F hξ W hA hneg hC hi
  obtain ⟨L,h₀,h₁⟩ := C.split_coordinates
  have hθ (v : g) : θ v = v ↔ ∃ U, P.embedding U = v := by
    refine ⟨(C.chamber_regular L h₀ h₁ θ hK ht hc).1 v,?_⟩
    rintro ⟨U,rfl⟩
    exact hK U
  have hL (r₀ : ↥(relativeWalls R J ξ)) : Nonempty (RelativeLevi.{γ} e C.inducingDirection r₀.val) :=
    exists_relative_levi hw r₀.val ha hf S.compact hz θ hinv hθ
      (fun μ ↦ ht (C.metric_dual.choose μ.val)) hb
      (fun μ ↦ hreal (C.metric_dual.choose μ.val)) hreal₀ hd hk
  have ho' : Opposite A B (C.inducingDirection o) := by rw [he'];exact ho
  have hst (k) (hk : P.adjoint k (e.b (C.inducingDirection o)) = e.b (C.inducingDirection o)) :
      ∃ h, k = e.i h := hstab k (by rwa [he'] at hk)
  have hsys := centralizer_arrangement hw hf ha θ hinv hθ
    (fun μ ↦ ht (C.metric_dual.choose μ.val)) hσ hb
    (fun μ ↦ hreal (C.metric_dual.choose μ.val))
    (C.central_split_coordinates ho θ hK ht hc) ho' hst hp
    (C.relative_occurrence hA) hL hs ht'
  rw [he'] at hsys
  exact ⟨s,t,hs,ht',hsys⟩

end Langlands.RealCoveringGroups.StandardIntegral
