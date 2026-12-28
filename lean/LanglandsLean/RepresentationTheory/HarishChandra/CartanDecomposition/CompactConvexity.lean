import LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.CartanCritical
import LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.SplitPerturbation

/-! # Compact orbit inequalities from commuting translates -/

noncomputable section

open Module LieAlgebra Langlands.RealCoveringGroups

namespace Langlands.HarishChandra.Jacquet

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K J g : Type*} [Group K] [Fintype J] [LieRing g] [LieAlgebra ℂ g]
  {P : HarishChandraPair K g} {Z : J → P.group.Lie}
  (M : CompactRealForm P.group Z)

open Filter Topology

variable [HasCentralRadical ℂ g]

set_option maxHeartbeats 1300000 in
/-- The inequality at the commuting translates suffices even on a closed chamber wall.

Blueprint: harish_chandra.compact_convexity
-/
theorem CompactRealForm.maximum_of_commuting
    (s : Submodule ℂ g)
    (hs : ∀ X, ∃ Y W, W ∈ s ∧ X = P.embedding Y + W)
    (ho : ∀ x ∈ s, ∀ Z, killingForm ℂ g x (P.embedding Z) = 0)
    (hC : ∀ x ∈ s, ∀ y ∈ s, ∃ Z, ⁅x,y⁆ = P.embedding Z)
    (hZ : ∀ U, P.embedding U ∈ Submodule.span ℂ (Set.range fun j ↦ P.embedding (Z j)))
    {a H : g} (ha : a ∈ s) (hH : H ∈ s)
    (hy : ∀ k, P.adjoint (M.a k)⁻¹ a ∈ s)
    (hra : ∀ k j, (killingForm ℂ g a ⁅P.embedding (Z j),P.adjoint (M.a k)⁻¹ a⁆).im = 0)
    (hrH : ∀ k j, (killingForm ℂ g H ⁅P.embedding (Z j),P.adjoint (M.a k)⁻¹ a⁆).im = 0)
    {I : Type*} [Finite I] (f : I → g) (hspan : Submodule.span ℂ (Set.range f) = ⊤)
    {α β : I → ℂ} (hf : ∀ i, ⁅a,f i⁆ = α i • f i) (hf' : ∀ i, ⁅H,f i⁆ = β i • f i)
    (hmax : ∀ k, ⁅P.adjoint (M.a k)⁻¹ a,a⁆ = 0 →
      (killingForm ℂ g H (P.adjoint (M.a k)⁻¹ a)).re ≤ (killingForm ℂ g H a).re) (l : M.L) :
    (killingForm ℂ g H (P.adjoint (M.a l)⁻¹ a)).re ≤ (killingForm ℂ g H a).re := by
  have := P.finite
  let y (k) := P.adjoint (M.a k)⁻¹ a
  let L (x z : g) := (killingForm ℂ g x z).re
  obtain ⟨u,hu,_⟩ := M.orbit_maximum (killingForm ℂ g a) a
  have hf₀ (x b : ℝ) : Tendsto (fun t : ℝ ↦ x + t * b) (𝓝[>] 0) (𝓝 x) := by
    have hh : Continuous (fun t : ℝ ↦ x + t * b) := by fun_prop
    simpa using (hh.continuousWithinAt (s := Set.Ioi 0) (x := 0)).tendsto
  refine le_of_tendsto_of_tendsto (hf₀ (L H (y l)) (L a (y l))) (hf₀ (L H a) (L a (y u))) ?_
  filter_upwards [eventually_commute f hspan hf hf',self_mem_nhdsWithin] with t ht ht'
  have hs' : H + (t : ℂ) • a ∈ s := s.add_mem hH (s.smul_mem _ ha)
  have hr (k : M.L) (j : J) :
      (killingForm ℂ g (H + (t : ℂ) • a) ⁅P.embedding (Z j),y k⁆).im = 0 := by
    simp [y,map_add,Complex.mul_im,hrH,hra]
  obtain ⟨k,hk,hk'⟩ := M.commuting_maximum s hs ho hC hZ a _ hs' hy hr
  have h₀ : L H (y k) ≤ L H a := hmax k (ht _ hk')
  have h₁ : L a (y k) ≤ L a (y u) := hu k
  have h₂ : L H (y l) + t * L a (y l) ≤ L H (y k) + t * L a (y k) := by
    simpa [L,y,map_add,map_smul,Complex.mul_re] using hk l
  exact h₂.trans (add_le_add h₀ (mul_le_mul_of_nonneg_left h₁ (le_of_lt ht')))

end Langlands.HarishChandra.Jacquet
