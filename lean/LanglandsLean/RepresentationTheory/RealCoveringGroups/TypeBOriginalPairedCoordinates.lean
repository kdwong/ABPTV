import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBOriginalCartan
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalPairedLieCoordinates

/-! # The original Cartan in paired odd orthogonal coordinates -/

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme LieAlgebra LieAlgebra.Orthogonal LieModule Matrix
open Langlands.AlgebraicGeometry Langlands.ClassicalAndExceptionalGroups
open scoped CategoryTheory.MonObj ContDiff Manifold Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

attribute [local instance] originalRealLieSimplicityOver originalRealLieSimplicityGrpObj
  originalRealLieSimplicityTopology originalRealLieSimplicitySmooth
  originalRealLieSimplicityCharts originalRealLieSimplicityLieGroup
  originalRealLieSimplicityT2 originalRealLieSimplicityRegularity
  originalRealLieSimplicityAlgClosure
attribute [local instance] isCartanSubalgebra_typeBDiagonalCartan
  isTriangularizable_typeBDiagonalCartan LieRing.ofAssociativeRing

local notation "R" => CommRingCat.of ℝ
local notation "Sℝ" => specOver ℝ ℝ
local notation "E" G:arg => (Fin (realPointsDimension (Over.left (Grp.X G))) → ℝ)
local notation "IG" G:arg => 𝓘(ℝ, E G)

variable (G : Grp (Over (Spec R))) [IsAffine G.X.left] [Smooth G.X.hom]
  [GeometricallyConnected G.X.hom]

local notation "𝔤" => GroupLieAlgebra (IG G) (Sℝ ⟶ G.X)

local instance originalTypeBPairedFinite : FiniteDimensional ℝ 𝔤 :=
  inferInstanceAs (FiniteDimensional ℝ (E G))

set_option quotPrecheck false in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 4000000 in
/-- The original split Cartan and its roots admit the same paired
coordinates in which the Cartan involution is negative transpose.

Blueprint: unitary_shimura.type_b_original_cartan
-/
theorem exists_typeBPairedLieEquiv_matching_originalCartan
    [IsKilling ℝ 𝔤] (ϑ : G ⟶ G) (hϑ : ϑ ≫ ϑ = 𝟙 G)
    (θ : MulAut (Sℝ ⟶ G.X)) (hθ : ∀ x, θ x = x ≫ ϑ.hom.hom)
    (hc : @IsCompact (points ℝ G.X.left ℂ) (complexPointsTopology G.X.left)
      {z | z ≫ ϑ.hom.hom = points.map ℝ G.X.left Complex.conjAe.toAlgHom z})
    (hs : ContMDiff (IG G) (IG G) ∞ θ) (hi : ContMDiff (IG G) (IG G) ∞ θ.symm)
    {r : ℕ} (e₀ : typeB (Fin r) ℝ ≃ₗ⁅ℝ⁆ 𝔤)
    (a : LieSubalgebra ℝ 𝔤) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a 𝔤]
    (ha : ∀ X : a, mulAutDifferential θ hs hi (X : 𝔤) = -(X : 𝔤)) :
    let J := Fin r
    let M := Matrix ((Unit ⊕ J) ⊕ J) ((Unit ⊕ J) ⊕ J) ℝ
    let a₀ : LieSubalgebra ℝ (typeB J ℝ) := typeBDiagonalCartan
    ∃ (d : 𝔤 ≃ₗ⁅ℝ⁆ so' (Unit ⊕ J) J ℝ) (x : a ≃ₗ[ℝ] (J → ℝ))
      (u : a.root ≃ a₀.root),
      (∀ X, (d (mulAutDifferential θ hs hi X) : M) = -(d X : M)ᵀ) ∧
      (∀ H : a, (d (H : 𝔤) : M) =
        Matrix.fromBlocks 0 (orthogonalProductSplitDiagonal Function.Embedding.inr (x H))
          (orthogonalProductSplitDiagonal Function.Embedding.inr (x H))ᵀ 0) ∧
      ∀ (α : a.root) (H : a), α.1 H = (u α).1 (typeBDiagonalLinearEquiv (-(x H))) := by
  classical
  intro J M a₀
  obtain ⟨e, hθe, hmap⟩ :=
    exists_typeBLieEquiv_matching_originalCartan G ϑ hϑ θ hθ hc hs hi e₀ a ha
  let : IsKilling ℝ (typeB J ℝ) := isKilling_of_equiv e.symm
  let eₐ : a₀ ≃ₗ⁅ℝ⁆ a := e.ofSubalgebras a₀ a hmap
  let y : a ≃ₗ[ℝ] (J → ℝ) := eₐ.symm.toLinearEquiv.trans typeBDiagonalLinearEquiv.symm
  let x := y.trans (LinearEquiv.neg ℝ)
  let d := e.symm.trans (typeBEquivSo' J ℝ)
  obtain ⟨F, _, hroot, _⟩ := Langlands.RootData.exists_rootPairingEquiv_of_lieEquiv a₀ a e hmap
  refine ⟨d, x, F.indexEquiv.symm, ?_, ?_, ?_⟩
  · intro X
    have h : e.symm (mulAutDifferential θ hs hi X) = typeBMatrixInvolution (e.symm X) := by
      apply e.injective
      change e (e.symm (mulAutDifferential θ hs hi X)) = e (typeBMatrixInvolution (e.symm X))
      rw [e.apply_symm_apply, hθe, e.apply_symm_apply]
    change (typeBEquivSo' J ℝ (e.symm (mulAutDifferential θ hs hi X)) : M) =
      -(typeBEquivSo' J ℝ (e.symm X) : M)ᵀ
    rw [h, typeBEquivSo'_matrixInvolution]
  · intro H
    have h : (typeBDiagonalLinearEquiv (y H) : typeB J ℝ) = e.symm (H : 𝔤) :=
      congrArg Subtype.val (typeBDiagonalLinearEquiv.apply_symm_apply (eₐ.symm H))
    change (typeBEquivSo' J ℝ (e.symm (H : 𝔤)) : M) = _
    rw [← h, typeBEquivSo'_diagonalCartan]
    rfl
  · intro α H
    let β := F.indexEquiv.symm α
    have hy : typeBDiagonalLinearEquiv (-(x H)) = eₐ.symm H := by
      change typeBDiagonalLinearEquiv (-(- (y H))) = _
      rw [neg_neg]
      exact typeBDiagonalLinearEquiv.apply_symm_apply (eₐ.symm H)
    obtain ⟨v, hv, hvne⟩ := β.1.exists_ne_zero
    have he : e v ∈ rootSpace a (α.1 : a → ℝ) := by
      have hw := (hroot β v).mpr hv
      rwa [show F.indexEquiv β = α from F.indexEquiv.apply_symm_apply α] at hw
    have h₁ := IsKilling.lie_eq_smul_of_mem_rootSpace he H
    have h₂ := IsKilling.lie_eq_smul_of_mem_rootSpace hv (eₐ.symm H)
    have h₂' := congrArg e h₂
    change e ⁅e.symm (H : 𝔤), v⁆ = e (β.1 (eₐ.symm H) • v) at h₂'
    rw [e.map_lie, e.apply_symm_apply, map_smul] at h₂'
    change ⁅(H : 𝔤), e v⁆ = α.1 H • e v at h₁
    rw [hy]
    have hne : e v ≠ 0 := fun hz ↦ hvne (e.injective (hz.trans e.map_zero.symm))
    exact smul_left_injective ℝ hne (h₁.symm.trans h₂')

end Langlands.RealCoveringGroups
