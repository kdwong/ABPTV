import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.ChamberRadicals
import LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.RestrictedPerturbation
import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.ProjectedSigns
import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.ThreeSigns

/-! # Spectral characterization of the minimal Levi radicals -/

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

variable [R.IsCrystallographic] [R.IsReduced] [R.flip.IsReduced]

set_option maxHeartbeats 1300000 in
/-- The two minimal Levi radicals exhaust the positive and negative spaces for
one interior direction. Together with the split centralizer they sum directly.

Blueprint: unitary_shimura.levi_spectra
-/
theorem CartanChamber.levi_spectra (y : Dual ℝ X) (hy : ∀ j ∈ b.support, 0 < y (R.root j)) :
    Submodule.span ℂ N = (⨆ c ∈ {c : ℂ | 0 < c.re}, (ad ℂ l (C.H₀ (y,0))).eigenspace c) ∧
    Submodule.span ℂ M = (⨆ c ∈ {c : ℂ | c.re < 0}, (ad ℂ l (C.H₀ (y,0))).eigenspace c) ∧
    Disjoint (Submodule.span ℂ N) (Submodule.span ℂ M) ∧
    Disjoint (Submodule.span ℂ N ⊔ Submodule.span ℂ M)
      (⨅ z, LinearMap.ker (ad ℂ l (C.H₀ (z,0)))) := by
  obtain ⟨hm,hn⟩ := W.perturbations C.hx hy
  have hp := hn.interior
  have hq := hm.interior
  rw [hA,neg_neg] at hp
  rw [hA] at hq
  have hu (Y) (hY : Y ∈ N) : e.b Y ∈ Submodule.span ℂ M' := by
    rw [← hi,C.hi]
    exact Submodule.subset_span (Or.inr ⟨Y,hY,rfl⟩)
  have hv (Y) (hY : Y ∈ M) : e.b Y ∈ Submodule.span ℂ N' := by
    rw [← hi',F.hi]
    exact Submodule.subset_span (Or.inr ⟨Y,hY,rfl⟩)
  obtain ⟨hu',hv'⟩ := ho.projected_signs (C.H₀ (y,0)) hu hv hp hq
  refine three_signs _ _ _ _ (C.levi_span_opposites F ho W hA hi hi') hu' hv' ?_
  intro v h
  rw [End.mem_eigenspace_iff,zero_smul]
  exact (Submodule.mem_iInf _).mp h y

end Langlands.RealCoveringGroups.StandardIntegral
