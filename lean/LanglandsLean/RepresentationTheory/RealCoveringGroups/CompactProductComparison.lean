import LanglandsLean.RepresentationTheory.RealCoveringGroups.DoubleCoverDifference

/-! Identification of a connected compact covering group from the
lifts of its two definite factors and the two scalar endpoints. -/

noncomputable section

open RealCoveringGroup
open scoped unitInterval

namespace Langlands.RealCoveringGroups

variable {A B L R E : Type*}
  [Group A] [TopologicalSpace A] [Group B] [TopologicalSpace B]
  [Group L] [TopologicalSpace L] [PreconnectedSpace L] [CompactSpace L]
  [Group R] [TopologicalSpace R] [CompactSpace R]
  [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [PathConnectedSpace E] [T2Space E]

/-- Suppose a connected covering group of a product admits lifts of the
two double covers of the factors. If the image of the first scalar
differs from both the identity and the image of the diagonal scalar,
and the diagonal scalar has nonidentity image, the two lifts identify
the covering group with the product of the double covers. -/
theorem exists_compactCover_equiv_of_distinct_scalar_endpoints
    (SL : AlgebraicDoubleCover A L) (SR : AlgebraicDoubleCover B R)
    (hSL : IsCoveringMap (SL.proj : L → A)) (hSR : IsCoveringMap (SR.proj : R → B))
    (p : E →* A × B) (hp : IsCoveringMap (p : E → A × B))
    (fL : L →* E) (fR : R →* E) (hfL : Continuous fL) (hfR : Continuous fR)
    (heL : ∀ x, p (fL x) = (SL.proj x, 1)) (heR : ∀ y, p (fR y) = (1, SR.proj y))
    (hL : fL SL.z ≠ 1) (hDiag : fL SL.z * fR SR.z ≠ 1)
    (hDiff : fL SL.z ≠ fL SL.z * fR SR.z) :
    ∃ e : (L × R) ≃ₜ* E,
      (∀ x y, e (x, y) = fL x * fR y) ∧
      ∀ x, p (e x) = (SL.proj x.1, SR.proj x.2) := by
  have hc (x : L) (y : R) : Commute (fL x) (fR y) := by
    let f (u : L) := fL u * fR y * (fL u)⁻¹
    have hf : Continuous f := (hfL.mul continuous_const).mul hfL.inv
    have he : (p : E → A × B) ∘ f = p ∘ fun _ : L ↦ fR y := by
      funext u
      change p (fL u * fR y * (fL u)⁻¹) = p (fR y)
      rw [map_mul, map_mul, map_inv, heL, heR]
      ext <;> simp
    have h := hp.eq_of_comp_eq hf continuous_const he (1 : L) (by simp [f])
    exact mul_inv_eq_iff_eq_mul.mp (congrFun h x)
  let F : L × R →* E :=
    { toFun := fun x ↦ fL x.1 * fR x.2
      map_one' := by simp
      map_mul' := fun x y ↦ by
        change fL (x.1 * y.1) * fR (x.2 * y.2) =
          (fL x.1 * fR x.2) * (fL y.1 * fR y.2)
        rw [map_mul, map_mul]
        exact (hc y.1 x.2).mul_mul_mul_comm (fL x.1) (fR y.2) }
  have hF : Continuous F := (hfL.comp continuous_fst).mul (hfR.comp continuous_snd)
  have hproj (x : L × R) : p (F x) = (SL.proj x.1, SR.proj x.2) := by
    change p (fL x.1 * fR x.2) = _
    rw [map_mul, heL, heR]
    ext <;> simp
  have hR : fR SR.z ≠ 1 := fun h ↦ hDiff (by rw [h, mul_one])
  have hinj : Function.Injective F := by
    intro x y hxy
    have h : F (x * y⁻¹) = 1 := by rw [map_mul, map_inv, hxy, mul_inv_cancel]
    have hpr : p (F (x * y⁻¹)) = 1 := h ▸ map_one p
    rw [hproj] at hpr
    have hl := (SL.kernel_iff _).mp (congrArg Prod.fst hpr)
    have hr := (SR.kernel_iff _).mp (congrArg Prod.snd hpr)
    change fL (x * y⁻¹).1 * fR (x * y⁻¹).2 = 1 at h
    rcases hl with hl | hl <;> rcases hr with hr | hr
    · exact mul_inv_eq_one.mp (Prod.ext hl hr)
    · exact (hR (by simpa only [hl, hr, map_one, one_mul] using h)).elim
    · exact (hL (by simpa only [hl, hr, map_one, mul_one] using h)).elim
    · exact (hDiag (by simpa only [hl, hr] using h)).elim
  have hsurj : Function.Surjective F := by
    intro e
    let γ : Path (1 : E) e := PathConnectedSpace.somePath 1 e
    let γL : Path (1 : A) (p e).1 :=
      { toFun := fun t ↦ (p (γ t)).1
        continuous_toFun := continuous_fst.comp (hp.continuous.comp γ.continuous)
        source' := by rw [γ.source, map_one]; rfl
        target' := by rw [γ.target] }
    let γR : Path (1 : B) (p e).2 :=
      { toFun := fun t ↦ (p (γ t)).2
        continuous_toFun := continuous_snd.comp (hp.continuous.comp γ.continuous)
        source' := by rw [γ.source, map_one]; rfl
        target' := by rw [γ.target] }
    let bL := γL.source.trans SL.proj.map_one.symm
    let bR := γR.source.trans SR.proj.map_one.symm
    let u := hSL.liftPath γL 1 bL
    let v := hSR.liftPath γR 1 bR
    let δ (t : I) := F (u t, v t)
    have hδ : Continuous δ := hF.comp (u.continuous.prodMk v.continuous)
    have hδp : (p : E → A × B) ∘ δ = p ∘ γ := by
      funext t
      change p (F (u t, v t)) = p (γ t)
      rw [hproj]
      exact Prod.ext (congrFun (hSL.liftPath_lifts γL 1 bL) t)
        (congrFun (hSR.liftPath_lifts γR 1 bR) t)
    have hδ₀ : δ 0 = γ 0 := by
      change F (u 0, v 0) = γ 0
      rw [hSL.liftPath_zero γL 1 bL, hSR.liftPath_zero γR 1 bR, γ.source]
      exact F.map_one
    refine ⟨(u 1, v 1), ?_⟩
    exact (congrFun (hp.eq_of_comp_eq hδ γ.continuous hδp 0 hδ₀) 1).trans γ.target
  let e := MulEquiv.ofBijective F ⟨hinj, hsurj⟩
  let h := Continuous.homeoOfEquivCompactToT2 (f := e.toEquiv) hF
  exact ⟨⟨e, h.continuous, h.symm.continuous⟩, fun _ _ ↦ rfl, hproj⟩

end Langlands.RealCoveringGroups
