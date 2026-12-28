import LanglandsLean.RepresentationTheory.HarishChandra.Specialization.ManyDivisions

/-! # Removing a denominator up to a power of the parameter -/

noncomputable section

open Module Polynomial

namespace Langlands.HarishChandra.Jacquet

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {T : End ℂ W}

/-- Division at uncountably many scalars gives a multiple by a power at the origin.

Blueprint: harish_chandra.parameter_denominator
-/
theorem parameter_denominator {s : Set W} (hs : s.Countable) (hW : Submodule.span ℂ s = ⊤)
    (L : Submodule ℂ W) (hL : L ≤ L.comap T) (e : W →ₗ[ℂ] V) (he : ∀ w, e (T w) = 0)
    {D : Set ℂ} (hD : ¬D.Countable) (f : W)
    (hf : ∀ z ∈ D, ∃ w, f - (T w - z • w) ∈ L) :
    ∃ (d : ℕ) (y : W), (T ^ d) y ∈ L ∧ e y = e f := by
  let A := L.mapQ L T hL
  have hq (w) : L.mkQ (T w) = A (L.mkQ w) := rfl
  have h : Submodule.span ℂ (L.mkQ '' s) = ⊤ := by
    rw [← Submodule.map_span,hW,Submodule.map_top,LinearMap.range_eq_top.mpr L.mkQ_surjective]
  have hr (z) (hz : z ∈ D) : ∃ w, A w - z • w = L.mkQ f := by
    obtain ⟨w,hw⟩ := hf z hz
    refine ⟨L.mkQ w,?_⟩
    have hh : L.mkQ (f - (T w - z • w)) = 0 := (Submodule.Quotient.mk_eq_zero _).mpr hw
    rw [map_sub,map_sub,hq,map_smul,sub_eq_zero] at hh
    exact hh.symm
  obtain ⟨p,hp,hp'⟩ := torsion_of_divisions (hs.image L.mkQ) h hD hr
  rw [← polynomial_intertwine hq] at hp'
  have hx : aeval T p f ∈ L := (Submodule.Quotient.mk_eq_zero _).mp hp'
  obtain ⟨q,hq',hn⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp 0
  have hn' : q.eval 0 ≠ 0 := fun h ↦ hn (dvd_iff_isRoot.mpr h)
  rw [map_zero,sub_zero] at hq'
  refine ⟨p.rootMultiplicity 0,(q.eval 0)⁻¹ • aeval T q f,?_,?_⟩
  · rw [hq',map_mul,map_pow,aeval_X,End.mul_apply] at hx
    rw [map_smul]
    exact L.smul_mem _ hx
  have h₀ (w) : e (T w) = (0 : ℂ) • e w := by rw [he,zero_smul]
  rw [map_smul,polynomial_weight h₀,inv_smul_smul₀ hn']

end Langlands.HarishChandra.Jacquet
