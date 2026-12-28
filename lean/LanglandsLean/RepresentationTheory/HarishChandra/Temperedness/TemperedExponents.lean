import LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.WeylExponent
import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.TorsionWeight
import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.CommonEigenform

/-! # The minimal Levi exponent criterion and generalized dual weights -/

noncomputable section

open RootPairing TauCeti Module

namespace Langlands.RealCoveringGroups

open HarishChandra.Jacquet

variable {ι X Y E : Type*}
  [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
  [AddCommGroup E] [Module ℂ E]
  {P : RootPairing ι ℝ X Y} {b : P.Base} {J : Set ι} [Fintype J]
  {ρM : X} {H : Dual ℝ X → End ℂ E} {N : Set (End ℂ E)}

/-- The ordinary minimal exponent criterion, before the unramified
twist and with the half sum still included in the ordinary action.

Blueprint: unitary_shimura.tempered_exponents
-/
def HasTemperedExponents (P : RootPairing ι ℝ X Y) (J : Set ι) [Fintype J]
    (ρM : X) (H : Dual ℝ X → End ℂ E) (N : Set (End ℂ E)) : Prop :=
  ∀ (η : Dual ℝ X → ℂ) (f : Dual ℂ E), f ≠ 0 → (∀ v ∈ power N 1, f v = 0) →
    (∀ y v, f (H y v) = η y • f v) →
    ∃ c : J → ℝ, (∀ i, 0 ≤ c i) ∧
      ∀ y, (η y).re = y ρM + ∑ i : J, c i * y (P.root i)

set_option maxHeartbeats 720000 in
/-- The test on simultaneous ordinary exponents controls the full
torsion dual in every direction transported by a minimal representative.

Blueprint: unitary_shimura.tempered_exponents
-/
theorem HasTemperedExponents.torsion_bound [Module.Finite ℂ (E ⧸ power N 1)]
    (ht : HasTemperedExponents P J ρM H N)
    (hc : ∀ i j v, H i (H j v) = H j (H i v))
    (hN : ∀ Z ∈ N, ∃ (i : ι) (c : ℝ), 0 < c ∧ b.IsPos i ∧ P.coroot i ∈ Submodule.span ℝ (P.coroot '' J) ∧
      ∀ y : Dual ℝ X, ∀ v, H y (Z v) - Z (H y v) = ((c * y (P.root i) : ℝ) : ℂ) • Z v)
    (hJ : J ⊆ b.support) {x : Dual ℝ X} (hx : ∀ i, b.IsPos i → 0 ≤ x (P.root i))
    {w : P.weylGroup}
    (hw : ∀ i ∈ inversions P b w, P.coroot i ∉ Submodule.span ℝ (P.coroot '' J))
    {f : Dual ℂ E} (hf : f ≠ 0) (hF : f ∈ torsion N) {μ : ℂ} (k : ℕ)
    (he : ((-(H (x.comp (P.weylGroupRootRep w))).dualMap -
      μ • (1 : End ℂ (Dual ℂ E))) ^ k) f = 0) :
    μ.re ≤ -x (w • ρM) := by
  let y := x.comp (P.weylGroupRootRep w)
  have hpos (i) (hi : b.IsPos i) (hj : P.coroot i ∈ Submodule.span ℝ (P.coroot '' J)) :
      0 ≤ y (P.root i) := by
    change 0 ≤ x (w • P.root i)
    rw [P.weylGroup_apply_root]
    exact hx _ (Classical.byContradiction fun hn ↦ hw i ⟨hi,hn⟩ hj)
  have hy : ∀ Z ∈ N, ∃ c : ℝ, 0 ≤ c ∧ ∀ v, H y (Z v) - Z (H y v) = (c : ℂ) • Z v := by
    intro Z hz
    obtain ⟨i,c,hc,hi,hj,e⟩ := hN Z hz
    exact ⟨_,mul_nonneg hc.le (hpos i hi hj),e y⟩
  have hs (a) : ∀ v ∈ power N 1, H a v ∈ power N 1 := by
    refine fun _ hv ↦ stable (H a) ?_ 1 hv
    intro Z hz
    obtain ⟨i,c,_,_,_,e⟩ := hN Z hz
    rw [show H a * Z - Z * H a = ((c * a (P.root i) : ℝ) : ℂ) • Z from LinearMap.ext (e a)]
    exact Submodule.smul_mem _ _ (Submodule.subset_span hz)
  obtain ⟨δ,g,hg,h₁,h₂,hδ⟩ := ordinary_of_torsion hy hf hF k he
  obtain ⟨η,l,hl,h₃,h₄,hη⟩ := common_eigenform H hc _ hs y hg h₁ h₂
  obtain ⟨c,hc',h⟩ := ht η l hl h₃ h₄
  have hd : y ρM ≤ δ.re := by
    rw [← hη,h]
    refine le_add_of_nonneg_right (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hc' i) ?_)
    exact hpos _ (b.isPos_of_mem_support (hJ i.property))
      (Submodule.subset_span ⟨_,i.property,rfl⟩)
  change μ.re ≤ -(y ρM)
  linarith

end Langlands.RealCoveringGroups
