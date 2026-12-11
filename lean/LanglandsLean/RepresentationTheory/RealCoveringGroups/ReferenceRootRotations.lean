import LanglandsLean.RepresentationTheory.RealCoveringGroups.CartanFixedDifferential
import LanglandsLean.RepresentationTheory.RealCoveringGroups.LieGroupExponential
import LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizedRootHomomorphisms
import LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizedRootRotationExistence

/-! # Transport of the prescribed root rotations to a reference group -/

noncomputable section

open LieAlgebra LieModule
open scoped ContDiff Manifold

namespace Langlands.RealCoveringGroups

variable {L E V G : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [CompleteSpace V]
  [Group G] [TopologicalSpace G] [T2Space G] [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]

local notation "I" => 𝓘(ℝ, E)
local notation "J" => 𝓘(ℝ, V)
local notation "𝔤" => GroupLieAlgebra I G
local notation "𝔰" => SpecialLinear.sl (Fin 2) ℝ

local instance referenceRootRegularity : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

local instance referenceRootFinite : FiniteDimensional ℝ 𝔤 :=
  inferInstanceAs (FiniteDimensional ℝ E)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 4200000 in
/-- The specified rank-one family transports through a Cartan-preserving
Lie isomorphism. The reference compact rotation is determined by the
transported compact generator.

Blueprint: unitary_shimura.reductive_split_cartan_product
-/
theorem exists_reference_normalizedRootRotations
    (u : L ≃ₗ⁅ℝ⁆ 𝔤) (ξ : L ≃ₗ⁅ℝ⁆ L) (θ : MulAut G)
    (hs : ContMDiff I I ∞ θ) (hi : ContMDiff I I ∞ θ.symm)
    (hξ : ∀ X, u (ξ X) = mulAutDifferential θ hs hi (u X))
    (K : Subgroup G) (hfixed : cartanFixedSubgroup θ = K)
    [ChartedSpace V K] [LieGroup J ∞ K] [CompactSpace K]
    (hK : ContMDiff J I ∞ K.subtype)
    (a : LieSubalgebra ℝ L) [a.IsCartanSubalgebra]
    (b : LieSubalgebra ℝ 𝔤) [b.IsCartanSubalgebra]
    (c : b ≃ₗ[ℝ] a) (hc : ∀ Y : b, u (c Y : L) = (Y : 𝔤))
    (r : a.root ≃ b.root) (hr : ∀ α Y, (r α).1 Y = α.1 (c Y))
    (φ : a.root → 𝔰 →ₗ⁅ℝ⁆ L)
    (hn : ∀ α, φ α ≠ 0) (hH : ∀ α, φ α sl2H ∈ a)
    (hE : ∀ α, φ α sl2E ∈ weightSpace L (α.1 : a → ℝ))
    (hτ : ∀ α X, φ α (sl2NegativeTranspose X) = ξ (φ α X)) :
    let ψ := fun β ↦ u.toLieHom.comp (φ (r.symm β))
    (∀ β, IsNormalizedRootHom (IG := I) (IC := J) b K.subtype θ hs hi β (ψ β)) ∧
    ∃ η : b.root → ℝ → K,
      (∀ β, IsNormalizedRootRotation (IG := I) (IK := J) K.subtype (ψ β) (η β)) ∧
      ∀ β t, (η β t : G) = lieGroupExp («I» := I)
        (t • u (normalizedRootGenerator (φ (r.symm β)))) := by
  classical
  subst K
  let K := cartanFixedSubgroup θ
  intro ψ
  have hIntertwine (β : b.root) (X : 𝔰) :
      ψ β (sl2NegativeTranspose X) = mulAutDifferential θ hs hi (ψ β X) := by
    change u (φ (r.symm β) (sl2NegativeTranspose X)) =
      mulAutDifferential θ hs hi (u (φ (r.symm β) X))
    rw [hτ, hξ]
  have hnormalized (β : b.root) :
      IsNormalizedRootHom (IG := I) (IC := J) b K.subtype θ hs hi β (ψ β) := by
    let α := r.symm β
    refine ⟨hK, ?_, ?_, ?_, ?_, hIntertwine β⟩
    · intro h
      apply hn α
      apply DFunLike.ext
      intro X
      apply u.injective
      have h' := congrArg (fun f : 𝔰 →ₗ⁅ℝ⁆ 𝔤 ↦ f X) h
      change u (φ α X) = 0 at h'
      exact h'.trans (u.map_zero).symm
    · let Y : a := ⟨φ α sl2H, hH α⟩
      have h := hc (c.symm Y)
      rw [c.apply_symm_apply] at h
      exact h.symm ▸ (c.symm Y).property
    · apply (mem_weightSpace _ _).mpr
      intro Y
      have hweight := (mem_weightSpace _ _).mp (hE α) (c Y)
      have hβ : β.1 Y = α.1 (c Y) := by
        simpa only [α, r.apply_symm_apply] using hr α Y
      change ⁅(Y : 𝔤), u (φ α sl2E)⁆ = β.1 Y • u (φ α sl2E)
      rw [← hc Y, ← u.map_lie, hβ, ← map_smul]
      exact congrArg u hweight
    · rw [range_mfderiv_cartanFixedSubgroup θ hs hi hK]
      change normalizedRootGenerator (ψ β) ∈ fixedLieSubalgebra (mulAutDifferential θ hs hi)
      rw [mem_fixedLieSubalgebra]
      simpa only [normalizedRootGenerator, sl2NegativeTranspose_compactGenerator] using
        (hIntertwine β sl2CompactGenerator).symm
  refine ⟨hnormalized, ?_⟩
  letI : Finite K.subtype.ker := by rw [Subgroup.ker_subtype]; infer_instance
  choose η hη using fun β ↦
    (exists_unique_normalizedRootRotation b K.subtype θ hs hi β (ψ β) (hnormalized β)).exists
  refine ⟨η, hη, fun β t ↦ ?_⟩
  let γ : ℝ → G := fun s ↦ K.subtype (η β s)
  have hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ := hK.comp (hη β).1
  have hγ₀ : γ 0 = 1 := by simp only [γ, (hη β).2.1, map_one]
  have hγm (s t : ℝ) : γ (s + t) = γ s * γ t := by simp only [γ, (hη β).2.2.1, map_mul]
  have hΓ : mfderiv 𝓘(ℝ, ℝ) I γ 0 (1 : ℝ) =
      u (normalizedRootGenerator (φ (r.symm β))) := (hη β).2.2.2
  exact (oneParameter_eq_lieGroupExp hγ hγ₀ hγm t).trans
    (congrArg (fun X : 𝔤 ↦ lieGroupExp («I» := I) (t • X)) hΓ)

end Langlands.RealCoveringGroups
