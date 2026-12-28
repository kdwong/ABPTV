import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.LeviRepresentative
import LanglandsLean.RepresentationTheory.HarishChandra.Temperedness.LeviSpectra
import LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.ChamberCentre
import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.OppositionHalfSum
import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.SpectralExchange

/-! # Levi opposition for two compatible Cartan decompositions -/

noncomputable section

open scoped Classical
open RootPairing TauCeti Module LieAlgebra
open Representation (IntertwiningMap)

namespace Langlands.RealCoveringGroups.StandardIntegral

open HarishChandra HarishChandra.Parabolic HarishChandra.Jacquet

attribute [local instance 100] LieRing.ofAssociativeRing

universe w₀ w₁ κ γ ε

variable {ι X Y : Type*} [Fintype ι]
  [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
  {R : RootPairing ι ℝ X Y}
  {b : R.Base} {J : Set ι}
  {K : Type κ} {g : Type γ} {l : Type ε} {H p q u : Type*} [Group H] [Group K]
  [LieRing q] [LieAlgebra ℂ q] [LieRing p] [LieAlgebra ℂ p] [LieRing l] [LieAlgebra ℂ l] [LieRing g] [LieAlgebra ℂ g]
  [LieRing u] [LieAlgebra ℂ u]
  {P : HarishChandraPair K g} {Q : HarishChandraPair H l} {e : PairEmbedding Q P}

variable {A : Splitting e p} {B : Splitting e q} {a : l} {i : u →ₗ⁅ℂ⁆ g} {N M : Set l} {u' : Type*} [LieRing u'] [LieAlgebra ℂ u'] {i' : u' →ₗ⁅ℂ⁆ g}

variable (C : CartanChamber.{w₀} b J A a i N)
  (F : CartanChamber.{w₁} b J B (-a) i' M)
include C F

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {I : Type*} [Fintype I] {Z : I → P.group.Lie} {S : SplitCartan P b Z}
  {N' M' : Set g} (ho : Opposite A B a) (W : RestrictedIwasawa S N' M')
  (hA : ∀ y, S.A y = -e.b (C.H₀ (y,0)))
  (hi : Submodule.span ℂ (Set.range i) = Submodule.span ℂ M')
  (hi' : Submodule.span ℂ (Set.range i') = Submodule.span ℂ N')

include ho W hA hi hi'

variable [R.IsRootSystem] [R.IsCrystallographic] [R.IsReduced] [R.flip.IsReduced]

set_option maxHeartbeats 2300000 in
/-- Opposition is determined by the ordinary restricted root and Iwasawa data.
The exchange of radicals and the half-trace identity are conclusions.

Blueprint: unitary_shimura.chamber_opposition
-/
theorem CartanChamber.opposition [HasCentralRadical ℂ l]
    (hstab : ∀ k, P.adjoint k (e.b a) = e.b a → ∃ h, k = e.i h)
    {ξ ρM : X} (hξ : IsParabolicallyPositive R b J (R.toLinearMap ξ))
    (hneg : ∀ y, F.H₀ (y,0) = -C.H₀ (y,0))
    (hρ : IsNilradicalHalfSum N (fun y ↦ C.H₀ (y,0)) ρM) :
    ∃ (k : H) (D : Dual ℝ X → Dual ℝ X) (π : _root_.Equiv.Perm J),
      Function.Involutive D ∧ (∀ y, D y ρM = y ρM) ∧
      (∀ y (j : J), D y (R.root (π j)) = y (R.root j)) ∧
      (∀ y, Q.adjoint k (C.H₀ (y,0)) = F.H₀ (D y,0)) ∧
      Submodule.span ℂ (Q.adjoint k '' N) = Submodule.span ℂ M := by
  obtain ⟨w,hw,_,h₂,π,hπ,hp⟩ := levi_opposition hξ
  obtain ⟨k,hk⟩ := C.levi_representative hstab hξ w hw
  let D := fun y : Dual ℝ X ↦ -(y.comp (R.weylGroupRootRep w))
  have hD : Function.Involutive D := by
    intro y
    refine LinearMap.ext fun x ↦ ?_
    change -(-y (w • w • x)) = y x
    rw [neg_neg,← mul_smul,h₂,one_smul]
  have hα (y : Dual ℝ X) (j : J) : D y (R.root (π j)) = y (R.root j) := by
    change -y (w • R.root (π j)) = _
    rw [hp,hπ j,map_neg,neg_neg]
  have hs (y) : e.b (C.H₀ (y,0)) = -S.A y := by rw [hA,neg_neg]
  have hH (y) : Q.adjoint k (C.H₀ (y,0)) = -C.H₀ (D y,0) := by
    have ht : splitPull R w (y,0) = (-D y,0) :=
      Prod.ext (neg_neg _).symm (LinearMap.ext fun _ ↦ rfl)
    rw [hk,ht]
    apply e.faithful
    rw [map_neg,hs,hs,map_neg]
  let δ := b.toWeightBasis.constr ℝ (fun _ ↦ (1 : ℝ))
  have hδ (j) (hj : j ∈ b.support) : δ (R.root j) = 1 := by
    have he : δ (b.toWeightBasis ⟨j,hj⟩) = 1 := Basis.constr_basis _ _ _ _
    rwa [b.toWeightBasis_apply] at he
  have hd (j) (hj : j ∈ J) : (D δ - δ) (R.root j) = 0 := by
    have he := hα δ (π ⟨j,hj⟩)
    rw [hπ,hδ _ (hξ.1 (π _).property)] at he
    rw [LinearMap.sub_apply,hδ j (hξ.1 hj),sub_eq_zero]
    exact he
  have hc (Y : l) : ⁅C.H₀ (D δ,0),Y⁆ = ⁅C.H₀ (δ,0),Y⁆ := by
    have h' := C.central ho.central hd Y
    have hsub : C.H₀ (D δ - δ,0) = C.H₀ (D δ,0) - C.H₀ (δ,0) := by
      apply e.faithful
      rw [map_sub,hs,hs,hs,map_sub]
      abel
    rwa [hsub,sub_lie,sub_eq_zero] at h'
  obtain ⟨hn,hm,hu,hv⟩ := C.levi_spectra F ho W hA hi hi' δ (fun j hj ↦
    by rw [hδ j hj]; exact zero_lt_one)
  have hb : Function.Bijective (Q.adjoint k) := by
    refine ⟨(PairEmbedding.inner Q k).faithful,fun v ↦ ⟨Q.adjoint k⁻¹ v,?_⟩⟩
    rw [← End.mul_apply,← map_mul,mul_inv_cancel,map_one,End.one_apply]
  have he : Submodule.span ℂ (Q.adjoint k '' N) = Submodule.span ℂ M := by
    refine spectral_exchange (ad ℂ l (C.H₀ (δ,0))) _ hb ?_ hn hm
    intro v
    rw [ad_apply,ad_apply,Q.map_lie,hH,neg_lie,hc]
  exact ⟨k,D,π,hD,hρ.opposition Q k D hH he (C.levi_span_opposites F ho W hA hi hi')
    hu hv,hα,fun y ↦ (hH y).trans (hneg _).symm,he⟩

end Langlands.RealCoveringGroups.StandardIntegral
