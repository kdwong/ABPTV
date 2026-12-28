import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.ResolventSeparation

/-! # A relative exponent obtained from a bounded approximation -/

noncomputable section

open Module Filter Topology

namespace Langlands.HarishChandra.Jacquet

variable {V ι : Type*} [AddCommGroup V] [Module ℂ V] [Fintype ι]
    {A : End ℂ V} {p : Seminorm ℂ V} {B : ι → End ℂ V} {α : ι → ℝ}

variable {Y S : Type*} [AddCommGroup Y] [Module ℂ Y]
    {C : End ℂ Y} {T : S → End ℂ Y} {χ : ℂ}
    {R : ℝ} (hR : 0 < R)
    (ha : ∀ t : ℝ, 0 ≤ t → ∀ x, p x ≤ p (x + (t : ℂ) • A x))
    (hα : ∀ i, 0 ≤ α i) (hB : ∀ i v, B i (A v) = A (B i v) + (α i : ℂ) • B i v)
    (hd : ∀ x, Tendsto (fun n : ℕ ↦ (R / ((n+1 : ℕ) : ℝ))^(n+1) *
      graphSeminorm p B ((A^(n+1)) x)) atTop (𝓝 0))

include hR ha hα hB hd

/-- Separation gives a nonzero ordinary form on the approximating space.

Blueprint: harish_chandra.resolvent_relative
-/
theorem resolvent_relative (q : Dual ℂ V) (hq : q ≠ 0) (hz : ∀ v, q (A v) = 0)
    (hb : ∀ x, ‖q x‖ ≤ graphSeminorm p B x)
    (j : Y →ₗ[ℂ] Dual ℂ V) (U : Submodule ℂ Y)
    (hw : ∀ ε : ℝ, 0 < ε → ∃ y ∈ U, ∀ v, ‖q v - j y v‖ ≤ ε * graphSeminorm p B v)
    (hp : ∀ y ∈ U, ∃ c : ℝ, 0 ≤ c ∧ ∀ v, ‖j y v‖ ≤ c * p v)
    (hc : ∀ y ∈ U, j (C y - χ • y) = (j y).comp A)
    (ht : ∀ s, ∃ i, 0 < α i ∧ ∀ y ∈ U, j (T s y) = -(j y).comp (B i)) :
    ∃ f : Dual ℂ Y, (∃ y ∈ U, f y ≠ 0) ∧ (∀ s, ∀ y ∈ U, f (T s y) = 0) ∧
      ∀ y ∈ U, f (C y) = χ • f y := by
  have hn := resolvent_separation hR (graph_accretive ha hα hB) hd q hq hz
    zero_le_one (fun v ↦ by rw [one_mul]; exact hb v) (U.map j) (fun ε he ↦ by
      obtain ⟨y,hy,h⟩ := hw ε he
      exact ⟨j y,⟨y,hy,rfl⟩,h⟩)
  let S₀ := (resolventForms A (graphSeminorm p B)).comap j
  have hn' : ¬U ≤ S₀ := mt Submodule.map_le_iff_le_comap.mpr hn
  obtain ⟨y,hy,hy'⟩ := Set.not_subset.mp hn'
  obtain ⟨f,hf,hf'⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hy' inferInstance
  have hf₀ (z : Y) (hs : j z ∈ resolventForms A (graphSeminorm p B)) : f z = 0 := by
    have hm : f z ∈ S₀.map f := ⟨z,hs,rfl⟩
    rwa [hf',Submodule.mem_bot] at hm
  refine ⟨f,⟨y,hy,hf⟩,?_,?_⟩
  · intro s z hz
    obtain ⟨i,hi,he⟩ := ht s
    obtain ⟨c,hc',hh⟩ := hp z hz
    apply hf₀
    rw [he z hz]
    exact Submodule.neg_mem _ (radical_control ha hα hB i hi _ hc' hh)
  intro z hz
  obtain ⟨c,hc',hh⟩ := hp z hz
  have hh' := hf₀ (C z - χ • z) (by rw [hc z hz]; exact grading_control ha B _ hc' hh)
  rwa [map_sub,map_smul,sub_eq_zero] at hh'

end Langlands.HarishChandra.Jacquet
