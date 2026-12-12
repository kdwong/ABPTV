import LanglandsLean.RepresentationTheory.RealCoveringGroups.RealGroupPointTopology
import LanglandsLean.RepresentationTheory.RealCoveringGroups.FiniteCartanProductFactors
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SplitTorusFactorRetraction

/-!
# Smooth global factors from the original split torus projection

The original torus section and projection determine the finite Cartan
retraction. Its kernel is contained in the ambient identity component.
The complementary tangent sum then gives smooth factors in the original
inducing and compact subgroups, with the compact factor in the same
ambient component as the original point.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory
open Langlands.AlgebraicGeometry Langlands.Tori
open scoped CategoryTheory.MonObj ContDiff Manifold

namespace Langlands.RealCoveringGroups

set_option maxHeartbeats 1800000

local notation "R" => CommRingCat.of ℝ
local notation "pt" => specOver ℝ ℝ

abbrev torusProductOver := fun T ↦ @RealGroupPoints.over T
abbrev torusProductGrpObj := fun T ↦ @RealGroupPoints.groupObject T
abbrev torusProductTopology := fun T ↦ @RealGroupPoints.topology T
attribute [local instance] torusProductOver torusProductGrpObj torusProductTopology

set_option backward.isDefEq.respectTransparency false in
/-- The original split torus projection, its compact-times-positive
factorization, and the complementary tangent sum produce smooth global
factors in the original subgroups. The first factor is in the ambient
identity component, and the second has the same ambient component as
the original point.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem exists_smooth_factors_of_splitTorus_projection
    (T : Grp (Over (Spec R))) (hT : IsSplitTorus ℝ T)
    {G EG EB EK : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup EG] [NormedSpace ℝ EG] [CompleteSpace EG]
    [NormedAddCommGroup EB] [NormedSpace ℝ EB] [CompleteSpace EB]
    [NormedAddCommGroup EK] [NormedSpace ℝ EK] [CompleteSpace EK]
    [ChartedSpace EG G] [LieGroup 𝓘(ℝ, EG) ∞ G]
    (B K : Subgroup G)
    [ChartedSpace EB B] [LieGroup 𝓘(ℝ, EB) ∞ B]
    [ChartedSpace EK K] [LieGroup 𝓘(ℝ, EK) ∞ K]
    [DiscreteTopology ↥(B ⊓ K)]
    (hB : IsClosed (B : Set G)) (hK : IsCompact (K : Set G))
    (hBi : ContMDiff 𝓘(ℝ, EB) 𝓘(ℝ, EG) ∞ (B.subtype : B → G))
    (hKi : ContMDiff 𝓘(ℝ, EK) 𝓘(ℝ, EG) ∞ (K.subtype : K → G))
    (hmeet : ∀ g : G, ∃ k : K, (k : G) ∈ connectedComponent g)
    (j : (pt ⟶ T.X) →* G) (hj : Function.Injective j) (hjc : Continuous j)
    (hM : ∀ x : ↥(B ⊓ K), (x : G) ^ 2 = 1) (hMr : B ⊓ K ≤ j.range)
    (p : B →* (pt ⟶ T.X)) (s : (pt ⟶ T.X) →* B)
    (hps : p.comp s = MonoidHom.id (pt ⟶ T.X)) (hs : B.subtype.comp s = j)
    (m : B →* ↥(B ⊓ K)) (hm : Continuous m) (a : B → (pt ⟶ T.X))
    (ha : ∀ b, a b ∈ connectedComponent (1 : pt ⟶ T.X))
    (hfactor : ∀ b, (m b : G) * j (a b) = j (p b))
    (hcomp : ∀ b : B,
      (b : G) ∈ Subgroup.connectedComponentOfOne G ↔
        j (p b) ∈ Subgroup.connectedComponentOfOne G)
    (hsum : Function.Bijective
      ((mfderiv 𝓘(ℝ, EB) 𝓘(ℝ, EG) B.subtype 1).coprod
        (mfderiv 𝓘(ℝ, EK) 𝓘(ℝ, EG) K.subtype 1))) :
    ∃ b : G → B, ∃ k : G → K,
      ContMDiff 𝓘(ℝ, EG) 𝓘(ℝ, EB) ∞ b ∧
      ContMDiff 𝓘(ℝ, EG) 𝓘(ℝ, EK) ∞ k ∧
      (∀ g, (b g : G) * (k g : G) = g ∧ m (b g) = 1 ∧
        (b g : G) ∈ Subgroup.connectedComponentOfOne G ∧
        ((k g : G) ∈ Subgroup.connectedComponentOfOne G ↔
          g ∈ Subgroup.connectedComponentOfOne G)) ∧
      ∀ x : K, b x = 1 ∧ k x = x := by
  have hpi (x : ↥(B ⊓ K)) : j (p (Subgroup.inclusion inf_le_left x)) = (x : G) := by
    obtain ⟨t, ht⟩ := hMr x.property
    have hst : s t = Subgroup.inclusion inf_le_left x := by
      apply Subtype.ext
      exact (DFunLike.congr_fun hs t).trans ht
    rw [← hst]
    exact (congrArg j (DFunLike.congr_fun hps t)).trans ht
  have hret := retraction_of_splitTorus_factorization T hT (B ⊓ K) j hj hM hMr
    p (Subgroup.inclusion inf_le_left) hpi m a ha hfactor
  have hker := kernel_le_identityComponent_of_splitTorus_factorization T B (B ⊓ K)
    j hjc p m a ha hfactor hcomp
  obtain ⟨b, k, hbs, hks, hbk, hOnK⟩ :=
    exists_smooth_factors_of_discrete_cartan_retraction B K hB hK hBi hKi hmeet m hm hret hsum
  refine ⟨b, k, hbs, hks, ?_, hOnK⟩
  intro g
  have hb : (b g : G) ∈ Subgroup.connectedComponentOfOne G :=
    hker ⟨b g, (hbk g).2, rfl⟩
  refine ⟨(hbk g).1, (hbk g).2, hb, ?_⟩
  constructor
  · intro hk
    exact (hbk g).1 ▸ (Subgroup.connectedComponentOfOne G).mul_mem hb hk
  · intro hg
    have h := (Subgroup.connectedComponentOfOne G).mul_mem
      ((Subgroup.connectedComponentOfOne G).inv_mem hb) hg
    have he : (k g : G) = (b g : G)⁻¹ * g := eq_inv_mul_iff_mul_eq.mpr (hbk g).1
    exact he.symm ▸ h

end Langlands.RealCoveringGroups
