import LanglandsLean.RepresentationTheory.RealCoveringGroups.LeviRotationTransport
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalLeviFactorConstituentUnitarity

/-! # Factor rotations on the original covering Levi -/

noncomputable section

open RealCoveringGroup RootPairing

namespace Langlands.RealCoveringGroups

/-- The coroots annihilated by the imaginary part of the parameter
are closed under their own reflections.

Blueprint: unitary_shimura.imaginary_levi_cartan
-/
theorem originalLevi_vanishingCoroots_reflection_closed
    {J V A : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup A] [Module ℝ A]
    (Q : RootPairing J ℝ V A) (ν : A →ₗ[ℝ] ℂ)
    (a b : J) (ha : (ν (Q.coroot a)).im = 0) (hb : (ν (Q.coroot b)).im = 0) :
    (ν (Q.coroot (Q.reflectionPerm b a))).im = 0 := by
  let νI := Complex.imLm.comp ν
  change νI (Q.coroot a) = 0 at ha
  change νI (Q.coroot b) = 0 at hb
  change νI (Q.coroot (Q.reflectionPerm b a)) = 0
  rw [Q.coroot_reflectionPerm, Q.coreflection_apply, map_sub, map_smul, ha, hb, smul_zero, sub_zero]

set_option backward.isDefEq.respectTransparency false in
/-- The compact rotations of the connected pullback match the ambient
rotations under the actual second projection. The simple rank-one maps
commute with the factor homomorphism. The quarter-turn relations give
the comparison at all roots, within the retained subset.

Blueprint: unitary_shimura.imaginary_levi_cartan
-/
theorem originalLevi_factorRotations_match_ambient
    {G H X I J A B A' B' : Type*}
    [Group G] [Group H] [Group X]
    [TopologicalSpace G] [TopologicalSpace H] [TopologicalSpace X]
    [IsTopologicalGroup G] [IsTopologicalGroup H] [IsTopologicalGroup X]
    [Finite I] [AddCommGroup A] [Module ℝ A] [AddCommGroup B] [Module ℝ B]
    [AddCommGroup A'] [Module ℝ A'] [AddCommGroup B'] [Module ℝ B']
    (P : RootPairing I ℝ A B) (Q : RootPairing J ℝ A' B')
    [P.IsCrystallographic] [P.IsReduced] (Δ : P.Base)
    (C : AlgebraicDoubleCover G X) (hC : IsTopologicalDoubleCover C)
    (f : H →* G) (K : Subgroup G)
    (p : I → RealSL 2 →* H) (q : J → RealSL 2 →* G) (j : Δ.support → J)
    (S : Set J) (hj : ∀ a, j a ∈ S)
    (hS : ∀ a ∈ S, ∀ b ∈ S, Q.reflectionPerm b a ∈ S)
    (hsimple : ∀ a : Δ.support, f.comp (p a) = q (j a)) :
    let D := doubleCoverPullback C f
    let R := Subgroup.connectedComponentOfOne (doubleCoverPullbackSubgroup C f)
    let s := D.proj.comp R.subtype
    let K_H := K.comap f
    let K_R := K_H.comap s
    let K_F := D.preimage K_H
    let kRA : K_R →* C.preimage K :=
      (doubleCoverPullbackPreimageToAmbient C f K).comp (R.subtype.subgroupComap K_F)
    ∀ (γ : I → ℝ → K_R) (ξ : J → ℝ → C.preimage K),
    (∀ a, Continuous (γ a)) → (∀ b, Continuous (ξ b)) →
    (∀ a, γ a 0 = 1) → (∀ b, ξ b 0 = 1) →
    (∀ a t, s (γ a t) = p a (sl2Rotation t)) →
    (∀ b t, C.proj (ξ b t) = q b (sl2Rotation t)) →
    (∀ b t, ξ b (-t) = (ξ b t)⁻¹) →
    (∀ a b, ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ∀ t : ℝ,
      γ b (Real.pi / 2) * γ a t * (γ b (Real.pi / 2))⁻¹ =
        γ (P.reflectionPerm b a) (ε * t)) →
    (∀ a b, ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ∀ t : ℝ,
      ξ b (Real.pi / 2) * ξ a t * (ξ b (Real.pi / 2))⁻¹ =
        ξ (Q.reflectionPerm b a) (ε * t)) →
    ∀ a, ∃ b ∈ S, (∀ t, kRA (γ a t) = ξ b t) ∨
      (∀ t, kRA (γ a t) = ξ b (-t)) := by
  intro D R s K_H K_R K_F kRA γ ξ hγ hξ hγ₀ hξ₀ hγproj hξproj hξneg hquarterR hquarterA
  let T := doubleCoverPullbackSubgroup C f
  let F := doubleCoverPullbackToTotal C f
  let i_R : K_R →* T := R.subtype.comp K_R.subtype
  let i_A := (C.preimage K).subtype
  have hF : Continuous F := continuous_snd.comp continuous_subtype_val
  have hi_R : Continuous i_R := continuous_subtype_val.comp continuous_subtype_val
  let r (a : I) (t : ℝ) := i_R (γ a t)
  let u (a : J) (t : ℝ) := i_A (ξ a t)
  have hquarter (a b : I) : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ∀ t : ℝ,
      r b (Real.pi / 2) * r a t * (r b (Real.pi / 2))⁻¹ =
        r (P.reflectionPerm b a) (ε * t) := by
    obtain ⟨ε, hε, h⟩ := hquarterR a b
    exact ⟨ε, hε, fun t ↦ by simpa only [r, map_mul, map_inv] using congrArg i_R (h t)⟩
  have hquarter' (a b : J) : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ∀ t : ℝ,
      u b (Real.pi / 2) * u a t * (u b (Real.pi / 2))⁻¹ =
        u (Q.reflectionPerm b a) (ε * t) := by
    obtain ⟨ε, hε, h⟩ := hquarterA a b
    exact ⟨ε, hε, fun t ↦ by simpa only [u, map_mul, map_inv] using congrArg i_A (h t)⟩
  have hsimpleLift (a : Δ.support) : ∀ t, F (r a t) = u (j a) t :=
    map_rankOneRotationLift_eq_of_coverHom C D hC f F hF
      (doubleCoverPullback_commutes C f)
      (p a) (q (j a)) (hsimple a) (r a) (u (j a))
      (hi_R.comp (hγ a)) (continuous_subtype_val.comp (hξ (j a)))
      ((congrArg i_R (hγ₀ a)).trans i_R.map_one)
      ((congrArg i_A (hξ₀ (j a))).trans i_A.map_one) (hγproj a) (hξproj (j a))
  have hmatch := exists_map_rotation_eq_or_reverse_of_simple_in P Q Δ F r u j S hj hS
    hsimpleLift (fun b t ↦ by simp only [u, hξneg, map_inv]) hquarter hquarter'
  intro a
  obtain ⟨b, hb, ε, hε, h⟩ := hmatch a
  refine ⟨b, hb, ?_⟩
  rcases hε with rfl | rfl
  · refine Or.inl (fun t ↦ Subtype.ext ?_)
    change F (r a t) = u b t
    simpa only [one_mul] using h t
  · refine Or.inr (fun t ↦ Subtype.ext ?_)
    change F (r a t) = u b (-t)
    simpa only [neg_one_mul] using h t

end Langlands.RealCoveringGroups
