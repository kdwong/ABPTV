import LanglandsLean.RepresentationTheory.RealCoveringGroups.AlgebraicAdjointWeights
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactAdjointVariation

/-! # Differentiating the adjoint action of an affine real group -/

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme
open Langlands.AlgebraicGeometry LieGroups
open scoped CategoryTheory.MonObj ContDiff Manifold Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

local notation "R" => CommRingCat.of ℝ

variable (G : Scheme) [G.Over (Spec R)] [IsAlgebraicGroup G (Spec R)]
  [Smooth (G ↘ Spec R)]

local instance algebraicAdjointDifferentialAffine : IsAffine G := isAffine_of_isAffineHom (G ↘ Spec R)
local instance algebraicAdjointDifferentialTopology : TopologicalSpace (points ℝ G ℝ) :=
  realPointsTopology G
local instance algebraicAdjointDifferentialCharts :
    ChartedSpace (Fin (realPointsDimension G) → ℝ) (points ℝ G ℝ) :=
  realPointsChartedSpace G
local instance algebraicAdjointDifferentialLieGroup :
    LieGroup 𝓘(ℝ, Fin (realPointsDimension G) → ℝ) ∞ (points ℝ G ℝ) :=
  realPoints_lieGroup G
local instance algebraicAdjointDifferentialT2 : T2Space (points ℝ G ℝ) := realPoints_t2Space G
local instance algebraicAdjointDifferentialRegularity : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

local notation "IG" => 𝓘(ℝ, Fin (realPointsDimension G) → ℝ)
local notation "LG" => GroupLieAlgebra IG (points ℝ G ℝ)

set_option backward.isDefEq.respectTransparency false in
/-- The derivative at zero of the adjoint action along a one-parameter
subgroup is the bracket with its generator.

Blueprint: unitary_shimura.algebraic_adjoint_differential
-/
theorem hasDerivAt_realPoints_lieAdjoint_exp (Z X : LG) :
    HasDerivAt (fun t : ℝ ↦
      (lieAdjoint (I := IG) (lieGroupExp (I := IG) (t • Z)) X :
        Fin (realPointsDimension G) → ℝ))
      ((⁅Z, X⁆ : LG) : Fin (realPointsDimension G) → ℝ) 0 := by
  obtain ⟨n, f, hf⟩ := exists_closedImmersion_generalLinear (k := ℝ) G
  let M := Matrix (Fin n) (Fin n) ℝ
  let : CompleteSpace M := FiniteDimensional.complete ℝ M
  let r : points ℝ G ℝ →* Mˣ := generalLinearRealPointHom G n f
  let : IsClosedImmersion f.hom.hom.left := hf
  have hri : Function.Injective r := injective_generalLinearRealPointHom G n f
  have hr : ContMDiff IG 𝓘(ℝ, M) ∞ r := TauCeti.Lie.contMDiff_of_continuous_monoidHom r
    (continuous_generalLinearRealPointHom G n f)
  let : Finite r.ker := by
    rw [r.ker_eq_bot_iff.mpr hri]
    infer_instance
  exact (continuous_lieAdjoint_and_hasDerivAt_of_injective_differential r hr
    (injective_mfderiv_of_finite_ker r hr)).2 Z X

section Intertwining

local notation "Chart" P:arg => 𝓘(ℝ, Fin (realPointsDimension P) → ℝ)
local notation "Tangent" P:arg => GroupLieAlgebra (Chart P) (points ℝ P ℝ)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- Intertwining the adjoint actions on the real points implies the
corresponding relation on differentials when the target Lie algebra
has zero center.

Blueprint: unitary_shimura.algebraic_adjoint_differential
-/
theorem homLieDifferential_eq_of_realAdjoint_intertwining
    (Q H : Scheme) [Q.Over (Spec R)] [H.Over (Spec R)]
    [IsAlgebraicGroup Q (Spec R)] [IsAlgebraicGroup H (Spec R)]
    [Smooth (Q ↘ Spec R)] [Smooth (H ↘ Spec R)]
    (f : points ℝ Q ℝ →* points ℝ G ℝ) (g : points ℝ Q ℝ →* points ℝ H ℝ)
    (hf : ContMDiff (Chart Q) IG ∞ f) (hg : ContMDiff (Chart Q) (Chart H) ∞ g)
    (e : LG ≃ₗ⁅ℝ⁆ Tangent H) (hZ : LieAlgebra.center ℝ (Tangent H) = ⊥)
    (h : ∀ (q : points ℝ Q ℝ) (X : LG),
      e (lieAdjoint (I := IG) (f q) X) = lieAdjoint (I := Chart H) (g q) (e X))
    (Z : Tangent Q) :
    homLieDifferential (I := Chart Q) (J := Chart H) g Z =
      e (homLieDifferential (I := Chart Q) (J := IG) f Z) := by
  let Y := homLieDifferential (I := Chart Q) (J := IG) f Z
  let W := homLieDifferential (I := Chart Q) (J := Chart H) g Z
  let : FiniteDimensional ℝ LG := inferInstanceAs
    (FiniteDimensional ℝ (Fin (realPointsDimension G) → ℝ))
  let c : (Fin (realPointsDimension G) → ℝ) →L[ℝ] (Fin (realPointsDimension H) → ℝ) :=
    e.toLinearMap.toContinuousLinearMap
  have hbr (X : LG) : e ⁅Y, X⁆ = ⁅W, e X⁆ := by
    have d₁ := c.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_realPoints_lieAdjoint_exp G Y X)
    have d₂ := hasDerivAt_realPoints_lieAdjoint_exp H W (e X)
    have heq : c ∘ (fun t : ℝ ↦
        (lieAdjoint (I := IG) (lieGroupExp (I := IG) (t • Y)) X :
          Fin (realPointsDimension G) → ℝ)) =
        fun t : ℝ ↦ (lieAdjoint (I := Chart H) (lieGroupExp (I := Chart H) (t • W)) (e X) :
          Fin (realPointsDimension H) → ℝ) := by
      funext t
      have h₁ := lieGroupExp_naturality f hf (t • Z)
      have h₂ := lieGroupExp_naturality g hg (t • Z)
      change f (lieGroupExp (I := Chart Q) (t • Z)) =
        lieGroupExp (I := IG) (homLieDifferential (I := Chart Q) (J := IG) f (t • Z)) at h₁
      change g (lieGroupExp (I := Chart Q) (t • Z)) =
        lieGroupExp (I := Chart H)
          (homLieDifferential (I := Chart Q) (J := Chart H) g (t • Z)) at h₂
      rw [map_smul] at h₁ h₂
      change e (lieAdjoint (I := IG) (lieGroupExp (I := IG) (t • Y)) X) =
        lieAdjoint (I := Chart H) (lieGroupExp (I := Chart H) (t • W)) (e X)
      exact (congrArg (fun p ↦ e (lieAdjoint (I := IG) p X)) h₁).symm.trans
        ((h _ X).trans (congrArg (fun p ↦ lieAdjoint (I := Chart H) p (e X)) h₂))
    rw [heq] at d₁
    exact d₁.unique d₂
  have hc : W - e Y ∈ LieAlgebra.center ℝ (Tangent H) := by
    apply (LieModule.mem_maxTrivSubmodule ℝ (Tangent H) (Tangent H) _).mpr
    intro U
    obtain ⟨X, rfl⟩ := e.surjective U
    change ⁅e X, W - e Y⁆ = 0
    have hb : ⁅W - e Y, e X⁆ = 0 := by rw [sub_lie, ← e.map_lie, hbr, sub_self]
    rw [← lie_skew, hb, neg_zero]
  rw [hZ] at hc
  exact sub_eq_zero.mp (show W - e Y = 0 from hc)

end Intertwining

end Langlands.RealCoveringGroups
