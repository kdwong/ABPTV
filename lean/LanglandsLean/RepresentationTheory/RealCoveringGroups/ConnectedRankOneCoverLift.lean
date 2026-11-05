import LanglandsLean.RepresentationTheory.RealCoveringGroups.RankOneLiftedRotations
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ConnectedRankOneRotationPeriod

/-!
# Smooth lifts from any connected rank-one double cover

The home entry is `unitary_shimura.rank_one_cover_factorization`.
The source is any given connected smooth double cover of the original real SL2.
The constructed quotient cover is used only to prove existence; the resulting
homomorphism has the original prescribed source and target.
-/

noncomputable section
open scoped Manifold ContDiff
namespace Langlands.RealCoveringGroups

variable {U V G WU WV WG : Type*}
  [Group U] [TopologicalSpace U] [T2Space U] [ConnectedSpace U]
  [Group V] [TopologicalSpace V] [T2Space V]
  [Group G] [TopologicalSpace G] [T2Space G]
  [NormedAddCommGroup WU] [NormedSpace ℝ WU] [FiniteDimensional ℝ WU]
  [NormedAddCommGroup WV] [NormedSpace ℝ WV] [FiniteDimensional ℝ WV]
  [NormedAddCommGroup WG] [NormedSpace ℝ WG] [FiniteDimensional ℝ WG]
  [ChartedSpace WU U] [LieGroup 𝓘(ℝ, WU) ∞ U]
  [ChartedSpace WV V] [LieGroup 𝓘(ℝ, WV) ∞ V]
  [ChartedSpace WG G] [LieGroup 𝓘(ℝ, WG) ∞ G]

set_option maxHeartbeats 600000 in
set_option backward.isDefEq.respectTransparency false in
/-- Every smooth homomorphism from real SL2 has a unique smooth lift from
any prescribed connected smooth double cover to any smooth central double cover.

Blueprint: unitary_shimura.rank_one_cover_factorization
-/
theorem existsUnique_smooth_connectedRankOneCoverLift
    (q : RealCoveringGroup.AlgebraicDoubleCover (RealCoveringGroup.RealSL 2) U)
    (hq : IsLieGroupDoubleCover (IG := 𝓘(ℝ, ℝ × ℝ × ℝ)) (IE := 𝓘(ℝ, WU)) q)
    (C : RealCoveringGroup.AlgebraicDoubleCover G V)
    (hC : IsLieGroupDoubleCover (IG := 𝓘(ℝ, WG)) (IE := 𝓘(ℝ, WV)) C)
    (f : RealCoveringGroup.RealSL 2 →* G)
    (hf : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, WG) ∞ f) :
    ∃! F : U →* V,
      ContMDiff 𝓘(ℝ, WU) 𝓘(ℝ, WV) ∞ F ∧ C.proj.comp F = f.comp q.proj := by
  let : IsTopologicalGroup U := topologicalGroup_of_lieGroup 𝓘(ℝ, WU) ∞
  let : IsTopologicalGroup V := topologicalGroup_of_lieGroup 𝓘(ℝ, WV) ∞
  let : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, WG) ∞
  have hqcover : IsCoveringMap (q.proj : U → RealCoveringGroup.RealSL 2) := hq.1
  have hCcover : IsCoveringMap (C.proj : V → G) := hC.1
  obtain ⟨e, ⟨he, hep⟩, _⟩ :=
    hq.existsUnique_smooth_rankOneCoverLift (MonoidHom.id _) contMDiff_id
  have hep' (x) : q.proj (e x) = sl2DoubleCover.proj x := DFunLike.congr_fun hep x
  have hrot : (fun t ↦ e (sl2RotationLift sl2DoubleCover
      sl2DoubleCover_isCoveringMap t)) = sl2RotationLift q hqcover := by
    apply hqcover.eq_of_comp_eq
      (he.continuous.comp (sl2RotationLift sl2DoubleCover
        sl2DoubleCover_isCoveringMap).continuous) (sl2RotationLift q hqcover).continuous (a := 0)
    · funext t
      change q.proj (e (sl2RotationLift sl2DoubleCover sl2DoubleCover_isCoveringMap t)) =
        q.proj (sl2RotationLift q hqcover t)
      rw [hep', sl2RotationLift_proj, sl2RotationLift_proj]
    · simp only [Function.comp_apply, sl2RotationLift_zero, map_one]
  have hez : e sl2DoubleCover.z = q.z := by
    have h := congrFun hrot (2 * Real.pi)
    rw [sl2RotationLift_two_pi_eq_z q hqcover] at h
    simpa only [sl2RotationLift_two_pi_eq_z] using h
  have hei : Function.Injective e := by
    apply (e.ker_eq_bot_iff).mp
    apply bot_unique
    intro x hx
    change x = 1
    have hx' : e x = 1 := hx
    have hp : sl2DoubleCover.proj x = 1 := by rw [← hep', hx', map_one]
    rcases (sl2DoubleCover.kernel_iff x).mp hp with h | h
    · exact h
    · subst x
      exact (q.z_ne_one (hez.symm.trans hx')).elim
  have hes : Function.Surjective e := by
    intro y
    obtain ⟨x, hx⟩ := sl2DoubleCover.surjective (q.proj y)
    rcases (q.same_fibre_iff y (e x)).mp ((hep' x).trans hx).symm with h | h
    · exact ⟨x, h.symm⟩
    · exact ⟨sl2DoubleCover.z * x, by rw [map_mul, hez]; exact h.symm⟩
  let e₀ := MulEquiv.ofBijective e ⟨hei, hes⟩
  have heopen : IsOpenMap e := by
    have hp : (q.proj : U → RealCoveringGroup.RealSL 2) ∘ e = sl2DoubleCover.proj :=
      funext hep'
    have hl : IsLocalHomeomorph ((q.proj : U → RealCoveringGroup.RealSL 2) ∘ e) :=
      hp.symm ▸ sl2DoubleCover_isCoveringMap.isLocalHomeomorph
    exact (hl.of_comp hqcover.isLocalHomeomorph he.continuous).isOpenMap
  have heic : Continuous e₀.symm :=
    (e₀.toEquiv.toHomeomorphOfContinuousOpen he.continuous heopen).continuous_symm
  have heip (x : U) : sl2DoubleCover.proj (e₀.symm x) = q.proj x := by
    rw [← hep']
    exact congrArg q.proj (e₀.apply_symm_apply x)
  have heis : ContMDiff 𝓘(ℝ, WU) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ e₀.symm := by
    have hs : ContMDiff 𝓘(ℝ, WU) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞
        ((sl2DoubleCover.proj : _ → RealCoveringGroup.RealSL 2) ∘ e₀.symm) := by
      convert hq.2 using 1
      exact funext heip
    intro x
    have hl := sl2DoubleCover_isConnectedLieGroupDoubleCover.1.isLocalDiffeomorph
      (e₀.symm x)
    apply (hl.localInverse_contMDiffAt.comp x hs.contMDiffAt).congr_of_eventuallyEq
    filter_upwards [hl.localInverse_eventuallyEq_left.comp_tendsto (heic.tendsto x)] with y hy
    exact hy.symm
  obtain ⟨F₀, ⟨hF₀, hpF₀⟩, _⟩ := hC.existsUnique_smooth_rankOneCoverLift f hf
  let F := F₀.comp e₀.symm.toMonoidHom
  have hFp : C.proj.comp F = f.comp q.proj := by
    ext x
    exact (DFunLike.congr_fun hpF₀ (e₀.symm x)).trans (congrArg f (heip x))
  refine ⟨F, ⟨hF₀.comp heis, hFp⟩, ?_⟩
  intro F' hF'
  apply MonoidHom.ext
  have h := hCcover.eq_of_comp_eq hF'.1.continuous (hF₀.comp heis).continuous (a := 1)
    (by
      funext x
      exact (DFunLike.congr_fun hF'.2 x).trans (DFunLike.congr_fun hFp x).symm)
    (by simp only [Function.comp_apply, map_one])
  exact congrFun h

end Langlands.RealCoveringGroups
