import LanglandsLean.RepresentationTheory.RealCoveringGroups.SymplecticMatrixCompactImage
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SymplecticOrthogonalComplexAction

/-! # The normalized compact root rotations on a symplectic graph -/

noncomputable section

open Matrix LieGroups LieAlgebra
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

attribute [local instance] LieRing.ofAssociativeRing

variable {E H G E' H' G' V S K ι κ : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [Group G] [TopologicalSpace G] [ChartedSpace H G] [LieGroup I ∞ G]
  [BoundarylessManifold I G] [T2Space G]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [Group G'] [TopologicalSpace G']
  [ChartedSpace H' G'] [LieGroup J ∞ G'] [BoundarylessManifold J G'] [T2Space G']
  [NormedAddCommGroup V] [NormedSpace ℝ V] [TopologicalSpace S]
  {Iₖ : ModelWithCorners ℝ V S} [Group K] [TopologicalSpace K] [ChartedSpace S K]

local notation "M" => Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ
local notation "Iₘ" => 𝓘(ℝ, M)
local notation "𝔤" => GroupLieAlgebra J G'
local notation "𝔰𝔭" => LieAlgebra.Symplectic.sp ι ℝ

local instance (priority := 2000) symplecticRootGraphMatrixTopology : TopologicalSpace M :=
  let n : NormedAddCommGroup M := inferInstance
  n.toSeminormedAddCommGroup.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace

local instance symplecticRootGraphMatrixComplete : CompleteSpace M := FiniteDimensional.complete ℝ M

local instance symplecticRootGraphRegularity : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1800000 in
/-- The actual normalized compact rotations lift through the differential
of the graph projection. Their symplectic matrix projections are
orthogonal and are the exponentials of the prescribed normalized
generators, with smooth matrix entries.

Blueprint: unitary_shimura.type_c_prescribed_root_rotations
-/
theorem exists_compactSymplectic_projections_of_normalizedRootRotations
    (i₀ : ι) (p : G →* G') (hp : ContMDiff I J ∞ p)
    (hsurj : Function.Surjective (homLieDifferential (I := I) (J := J) p))
    (f : G →* Mˣ) (hf : ContMDiff I Iₘ ∞ f)
    (hSp : ∀ g, (f g : M) ∈ symplecticGroup ι ℝ)
    (d : 𝔤 ≃ₗ⁅ℝ⁆ 𝔰𝔭)
    (hD : ∀ X, matrixGroupLieDifferential f hf X = (d (homLieDifferential (I := I) (J := J) p X) : M))
    (θ : MulAut G') (hs : ContMDiff J J ∞ θ) (hi : ContMDiff J J ∞ θ.symm)
    (hθd : ∀ X, (d (mulAutDifferential θ hs hi X) : M) = -(d X : M)ᵀ)
    (b : K →* G') (hb : ContMDiff Iₖ J ∞ b) (hK : ∀ k, θ (b k) = b k)
    (φ : κ → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ 𝔤) (γ : κ → ℝ → K)
    (hr : ∀ α, IsNormalizedRootRotation (IG := J) (IK := Iₖ) b (φ α) (γ α)) :
    ∃ (Y : κ → GroupLieAlgebra I G) (η : κ → ℝ → symplecticOrthogonalSubgroup ι),
      (∀ α, homLieDifferential (I := I) (J := J) p (Y α) = normalizedRootGenerator (φ α)) ∧
      (∀ α t, p (lieGroupExp (I := I) (t • Y α)) = b (γ α t)) ∧
      (∀ α t, (η α t).val.val = (f (lieGroupExp (I := I) (t • Y α)) : M)) ∧
      (∀ α t, (η α t).val.val = NormedSpace.exp (t • (d (normalizedRootGenerator (φ α)) : M))) ∧
      ∀ α, ContMDiff 𝓘(ℝ, ℝ) Iₘ ∞ (fun t ↦ (η α t).val.val) := by
  classical
  choose Y hY using fun α ↦ hsurj (normalizedRootGenerator (φ α))
  let l (α : κ) (t : ℝ) := lieGroupExp (I := I) (t • Y α)
  have hLift (α : κ) (t : ℝ) : p (l α t) = b (γ α t) := by
    have hBase := oneParameter_eq_lieGroupExp (I := J) (γ := fun s ↦ b (γ α s))
      (hb.comp (hr α).1) (by rw [(hr α).2.1, map_one])
      (fun s u ↦ (congrArg b ((hr α).2.2.1 s u)).trans (map_mul b _ _)) t
    rw [(hr α).2.2.2] at hBase
    change p (lieGroupExp (I := I) (t • Y α)) = _
    rw [lieGroupExp_naturality p hp, map_smul]
    change lieGroupExp (I := J) (t • homLieDifferential (I := I) (J := J) p (Y α)) = _
    rw [hY α]
    exact hBase.symm
  have hOrth (α : κ) (t : ℝ) : (f (l α t) : M)ᵀ * (f (l α t) : M) = 1 := by
    have hFix : θ (p (l α t)) = p (l α t) := by rw [hLift]; exact hK (γ α t)
    exact symplecticMatrixHom_orthogonal_of_fixed_projection i₀ p hp hsurj f hf d hD θ hs hi hθd
      (l α t) (hSp _) hFix
  let η (α : κ) (t : ℝ) : symplecticOrthogonalSubgroup ι :=
    ⟨⟨f (l α t), hSp _⟩, (Matrix.mem_orthogonalGroup_iff' (A := (f (l α t) : M))).mpr (hOrth α t)⟩
  refine ⟨Y, η, hY, hLift, fun _ _ ↦ rfl, ?_, ?_⟩
  · intro α t
    change (f (lieGroupExp (I := I) (t • Y α)) : M) = _
    rw [lieGroupExp_naturality f hf, units_val_lieGroupExp]
    change NormedSpace.exp (matrixGroupLieDifferential f hf (t • Y α)) = _
    rw [hD, map_smul, hY α, map_smul]
    rfl
  · intro α
    exact Units.contMDiff_val.comp (hf.comp (contMDiff_lieGroupExp_smul (I := I) (Y α)))

end Langlands.RealCoveringGroups
