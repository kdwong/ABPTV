import LanglandsLean.RepresentationTheory.RealCoveringGroups.DoubleCoverPullbackMonodromy
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAGenuinePetiteLiftedPlanes

/-! # Comparison of a compact product cover with a double cover -/

noncomputable section

namespace Langlands.RealCoveringGroups

open RealCoveringGroup

section Factor

variable {K E L : Type*}
  [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [T2Space E]
  [Group L] [TopologicalSpace L] [IsTopologicalGroup L]
  [PathConnectedSpace L] [LocallyPathConnectedSpace L] [T2Space L]

set_option backward.isDefEq.respectTransparency false in
/-- A homomorphism out of a connected twofold cover of the compact
orthogonal group in dimension at least three lifts through every
central double covering of its target. The composed orthogonal
cover would have at least three points over the identity if its
total space were connected. -/
theorem exists_coverLift_of_specialOrthogonal_doubleCover
    {n : ℕ} (hn : 2 ≤ n)
    (S : AlgebraicDoubleCover (Matrix.specialOrthogonalGroup (Fin (n + 1)) ℝ) L)
    (hS : IsCoveringMap S.proj)
    (C : AlgebraicDoubleCover K E) (hC : IsTopologicalDoubleCover C)
    (f : L →* K) (hf : Continuous f) :
    ∃ s : L →* E, Continuous s ∧ C.proj.comp s = f := by
  let P := doubleCoverPullbackSubgroup C f
  let B := doubleCoverPullback C f
  have hB := isTopologicalDoubleCover_doubleCoverPullback C f hC hf
  have hdis : ¬ PathConnectedSpace P := by
    intro h
    letI : PathConnectedSpace P := h
    let q := S.proj.comp B.proj
    have hqs : Function.Surjective q := S.surjective.comp B.surjective
    have hq : IsCoveringMap q := LieGroups.isCoveringMap_hom_of_isLocalHomeomorph q
      (hS.isLocalHomeomorph.comp hB.isLocalHomeomorph) hqs
    obtain ⟨z, _, _, hker⟩ := exists_ker_specialOrthogonal_cover_eq_one_or_fullTurn hn q hq hqs
    have hb : q B.z = 1 := by change S.proj (B.proj B.z) = 1; rw [B.proj_z, map_one]
    have hz : B.z = z := (hker B.z hb).resolve_left B.z_ne_one
    obtain ⟨u, hu⟩ := B.surjective S.z
    have hqu : q u = 1 := by change S.proj (B.proj u) = 1; rw [hu, S.proj_z]
    have hu₁ : u ≠ 1 := fun h₁ ↦ S.z_ne_one
      (hu.symm.trans ((congrArg B.proj h₁).trans B.proj.map_one))
    have hu₂ : u ≠ B.z := fun h₂ ↦ S.z_ne_one
      (hu.symm.trans ((congrArg B.proj h₂).trans B.proj_z))
    exact hu₂ (((hker u hqu).resolve_left hu₁).trans hz.symm)
  obtain ⟨s, hs, hsπ⟩ := exists_doubleCoverPullback_section_of_not_pathConnected C f hC hf hdis
  obtain ⟨F, hF, hproj, _⟩ :=
    exists_coverLift_of_doubleCoverPullback C f (MonoidHom.id _) s hs hsπ
  exact ⟨F, hF, hproj⟩

end Factor

variable {K E L R : Type*}
  [Group K] [TopologicalSpace K]
  [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [T2Space E]
  [Group L] [TopologicalSpace L] [PreconnectedSpace L] [CompactSpace L]
  [Group R] [TopologicalSpace R] [PreconnectedSpace R] [CompactSpace R]

set_option backward.isDefEq.respectTransparency false in
private theorem exists_compactProductCover_lift_of_factorLifts
    (D : AlgebraicDoubleCover K (L × R)) (C : AlgebraicDoubleCover K E)
    (hC : IsCoveringMap (C.proj : E → K))
    (sL : L →* E) (sR : R →* E) (hsL : Continuous sL) (hsR : Continuous sR)
    (hpL : ∀ x, C.proj (sL x) = D.proj (x, 1))
    (hpR : ∀ y, C.proj (sR y) = D.proj (1, y)) :
    ∃ F : L × R →* E, Continuous F ∧
      (∀ x y, F (x, y) = sL x * sR y) ∧ ∀ g, C.proj (F g) = D.proj g := by
  have hcomm (x : L) (y : R) : Commute (sL x) (sR y) := by
    let f (g : L) := sL g * sR y * (sL g)⁻¹
    have hf : Continuous f := (hsL.mul continuous_const).mul hsL.inv
    have hproj : (C.proj : E → K) ∘ f = C.proj ∘ fun _ : L ↦ sR y := by
      funext g
      change C.proj (sL g * sR y * (sL g)⁻¹) = C.proj (sR y)
      rw [map_mul, map_mul, map_inv, hpL, hpR, ← map_inv, ← map_mul, ← map_mul]
      simp
    have h := hC.eq_of_comp_eq hf continuous_const hproj (1 : L) (by simp [f])
    exact mul_inv_eq_iff_eq_mul.mp (congrFun h x)
  let F : L × R →* E :=
    { toFun := fun g ↦ sL g.1 * sR g.2
      map_one' := by simp
      map_mul' := by
        intro g h
        change sL (g.1 * h.1) * sR (g.2 * h.2) =
          (sL g.1 * sR g.2) * (sL h.1 * sR h.2)
        rw [map_mul, map_mul]
        exact ((hcomm h.1 g.2).mul_mul_mul_comm (sL g.1) (sR h.2)) }
  have hF : Continuous F := (hsL.comp continuous_fst).mul (hsR.comp continuous_snd)
  have hp (g : L × R) : C.proj (F g) = D.proj g := by
    change C.proj (sL g.1 * sR g.2) = _
    rw [map_mul, hpL, hpR, ← map_mul]
    simp
  exact ⟨F, hF, fun _ _ ↦ rfl, hp⟩

private theorem exists_compactProductCover_equiv_of_lift
    (D : AlgebraicDoubleCover K (L × R)) (C : AlgebraicDoubleCover K E)
    (F : L × R →* E) (hF : Continuous F) (hp : ∀ g, C.proj (F g) = D.proj g)
    (hz : F D.z = C.z) : ∃ e : (L × R) ≃ₜ* E, ∀ g, e g = F g := by
  have hinj : Function.Injective F := by
    intro g h hgh
    have hg : F (g * h⁻¹) = 1 := by rw [map_mul, map_inv, hgh, mul_inv_cancel]
    have hD : D.proj (g * h⁻¹) = 1 := by rw [← hp, hg, map_one]
    rcases (D.kernel_iff _).mp hD with he | he
    · exact mul_inv_eq_one.mp he
    · rw [he, hz] at hg
      exact (C.z_ne_one hg).elim
  have hsurj : Function.Surjective F := by
    intro x
    obtain ⟨g, hg⟩ := D.surjective (C.proj x)
    have hker : C.proj (x * (F g)⁻¹) = 1 := by rw [map_mul, map_inv, hp, hg, mul_inv_cancel]
    rcases (C.kernel_iff _).mp hker with hx | hx
    · exact ⟨g, (mul_inv_eq_one.mp hx).symm⟩
    · refine ⟨D.z * g, ?_⟩
      rw [map_mul, hz, ← hx, inv_mul_cancel_right]
  let e := MulEquiv.ofBijective F ⟨hinj, hsurj⟩
  let hₑ := Continuous.homeoOfEquivCompactToT2 (f := e.toEquiv) hF
  exact ⟨⟨e, hₑ.continuous, hₑ.symm.continuous⟩, fun _ ↦ rfl⟩

set_option backward.isDefEq.respectTransparency false in
/-- A connected double cover whose two definite factors lift is the
product covering. If the diagonal scalar were killed, the product lift
would give a section of the connected cover. -/
theorem exists_compactProductCover_equiv_of_connected
    [IsTopologicalGroup K] [T2Space K] [ConnectedSpace E]
    [IsTopologicalGroup L] [PathConnectedSpace L] [LocallyPathConnectedSpace L] [T2Space L]
    [IsTopologicalGroup R] [PathConnectedSpace R] [LocallyPathConnectedSpace R] [T2Space R]
    {n : ℕ} (hn : 2 ≤ n)
    (SL : AlgebraicDoubleCover (Matrix.specialOrthogonalGroup (Fin (n + 1)) ℝ) L)
    (SR : AlgebraicDoubleCover (Matrix.specialOrthogonalGroup (Fin (n + 1)) ℝ) R)
    (hSL : IsCoveringMap SL.proj) (hSR : IsCoveringMap SR.proj)
    (D : AlgebraicDoubleCover K (L × R)) (C : AlgebraicDoubleCover K E)
    (hD : Continuous D.proj) (hC : IsTopologicalDoubleCover C) :
    ∃ e : (L × R) ≃ₜ* E, (∀ g, C.proj (e g) = D.proj g) ∧ e D.z = C.z := by
  obtain ⟨sL, hsL, hL⟩ := exists_coverLift_of_specialOrthogonal_doubleCover hn SL hSL C hC
    (D.proj.comp (MonoidHom.inl L R)) (hD.comp (continuous_id.prodMk continuous_const))
  obtain ⟨sR, hsR, hR⟩ := exists_coverLift_of_specialOrthogonal_doubleCover hn SR hSR C hC
    (D.proj.comp (MonoidHom.inr L R)) (hD.comp (continuous_const.prodMk continuous_id))
  obtain ⟨F, hF, _, hp⟩ := exists_compactProductCover_lift_of_factorLifts D C hC sL sR hsL hsR
    (DFunLike.congr_fun hL) (DFunLike.congr_fun hR)
  have hZ : C.proj (F D.z) = 1 := (hp D.z).trans D.proj_z
  have hz : F D.z = C.z := by
    rcases (C.kernel_iff _).mp hZ with H | H
    · exfalso
      have hEq (x y : L × R) (he : D.proj x = D.proj y) : F x = F y := by
        have hk : D.proj (x * y⁻¹) = 1 := by rw [map_mul, map_inv, he, mul_inv_cancel]
        have hF' : F (x * y⁻¹) = 1 := by
          rcases (D.kernel_iff _).mp hk with hh | hh
          · rw [hh, map_one]
          · rw [hh, H]
        rw [map_mul, map_inv] at hF'
        exact mul_inv_eq_one.mp hF'
      let s (k : K) := F ((D.surjective k).choose)
      have he (g : L × R) : s (D.proj g) = F g := hEq _ _ (D.surjective (D.proj g)).choose_spec
      have hq := hD.isClosedMap.isQuotientMap hD D.surjective
      have hs : Continuous s := by
        apply hq.continuous_iff.mpr
        change Continuous (fun g : L × R ↦ s (D.proj g))
        simpa only [he] using hF
      exact doubleCover_not_exists_continuous_section C hC
        ⟨⟨s, hs⟩, funext fun k ↦ (hp _).trans (D.surjective k).choose_spec⟩
    · exact H
  obtain ⟨e, he⟩ := exists_compactProductCover_equiv_of_lift D C F hF hp hz
  exact ⟨e, fun g ↦ (congrArg C.proj (he g)).trans (hp g), (he D.z).trans hz⟩

end Langlands.RealCoveringGroups
