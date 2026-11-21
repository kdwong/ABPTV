import LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizedDistinguishedHarishChandra

/-! # The global central character of the chosen constituent -/

noncomputable section

open scoped ContDiff Manifold TensorProduct

namespace Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing

local instance distinguishedGlobalCentralCharacterRegularity : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 200000 in
/-- A global central character of the inducing type acts by the same
scalar on its compact extension and its distinguished constituent.

Blueprint: unitary_shimura.pseudospherical_central_character_transfer
-/
theorem normalized_distinguished_globalCentralCharacter
    {E G A W : Type*}
    [Group G] [TopologicalSpace G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]
    [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [AddCommGroup A] [Module ℝ A]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedSpace ℂ W]
    [IsScalarTower ℝ ℂ W] [Module.Finite ℂ W]
    (B K M : Subgroup G) (hMB : M ≤ B) (hMK : M ≤ K) (hZ : Subgroup.center G ≤ M)
    (m : B →* M) (logA : B →* Multiplicative A) (δ : Representation ℂ M W)
    (roots : Finset (A →ₗ[ℝ] ℝ)) (ν : A →ₗ[ℝ] ℂ)
    (hret : ∀ x : M, m (Subgroup.inclusion hMB x) = x)
    (hlogM : logA.comp (Subgroup.inclusion hMB) = 1)
    (μ : Representation ℂ K W) (hμ : μ.comp (Subgroup.inclusion hMK) = δ)
    (centralChar : Subgroup.center G →* ℂˣ)
    (hcentral : ∀ z : Subgroup.center G, ∀ w : W,
      δ (Subgroup.inclusion hZ z) w = (centralChar z : ℂ) • w) :
    let P := normalizedPrincipalSeries 𝓘(ℝ, E) B K m logA δ roots ν
    let : AddCommGroup P.toSubmodule := Submodule.addCommGroup (R := ℂ) P.toSubmodule
    let d := normalizedPrincipalSeriesLieAction 𝓘(ℝ, E) B K m logA δ roots ν
    ∀ hJ : HasDistinguishedJointTypeSubquotient (W := P.toSubmodule) μ P.toRepresentation d,
      let J := distinguishedJointRepresentation (V := P.toSubmodule) hJ
      ∀ z : Subgroup.center G,
        (∀ w : W, μ (Subgroup.inclusion (hZ.trans hMK) z) w = (centralChar z : ℂ) • w) ∧
        ∀ v : J.V, J.compactAction (Subgroup.inclusion (hZ.trans hMK) z) v = (centralChar z : ℂ) • v := by
  intro P instP d hJ J z
  have hm : m.comp (Subgroup.inclusion hMB) = MonoidHom.id M := MonoidHom.ext hret
  constructor
  · intro w
    exact (DFunLike.congr_fun (DFunLike.congr_fun hμ (Subgroup.inclusion hZ z)) w).trans (hcentral z w)
  · intro v
    let V : Type _ := P.toSubmodule
    let ρ : Representation ℂ K V := P.toRepresentation
    let R : Subalgebra ℂ (Module.End ℂ V) := jointActionAlgebra ρ d
    let : Module R V := Subalgebra.moduleLeft R
    let : IsScalarTower ℂ R V := ⟨fun _ _ _ ↦ rfl⟩
    let κ : K →* R := jointActionCompactHom ρ d
    let h : HasDistinguishedTypeSubquotient (A := R) (V := V) κ μ := hJ
    let Q : Type _ := h.constituent
    change algebraActionRepresentation (A := R) κ Q
      (Subgroup.inclusion (hZ.trans hMK) z) v = (centralChar z : ℂ) • v
    exact normalizedPrincipalSeries_jointAction_globalCenter 𝓘(ℝ, E)
      B K M hMB hMK hZ m logA δ roots ν hm hlogM centralChar hcentral Q z v

end Langlands.RealCoveringGroups
