import LanglandsLean.RepresentationTheory.RealCoveringGroups.PetiteNormalizerRotations
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PetiteSimplyLacedRankTwo
import LanglandsLean.RepresentationTheory.RealCoveringGroups.FiniteRepresentationLieDifferential
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactTypeLevel

/-! The petite Weyl restriction from compact rotations, without an ambient cover. -/

noncomputable section

open RootPairing
open scoped ContDiff Manifold TensorProduct

namespace Langlands.RealCoveringGroups

set_option Elab.async false
set_option autoImplicit false
attribute [local instance] LieRing.ofAssociativeRing

variable {ι M₀ N₀ E H K N V F : Type*}
  [Fintype ι] [AddCommGroup M₀] [Module ℝ M₀] [FiniteDimensional ℝ M₀]
  [AddCommGroup N₀] [Module ℝ N₀]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [Group K] [TopologicalSpace K] [ChartedSpace H K] [LieGroup I ∞ K] [T2Space K]
  [Group N]
  [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
  [AddCommGroup F] [Module ℂ F] [Module.Finite ℂ F] [Nontrivial F]
  [Module ℝ F] [IsScalarTower ℝ ℂ F]

local instance compactNecessityTensorRealModule : Module ℝ (V ⊗[ℂ] F) :=
  Module.restrictScalars ℝ ℂ _
local instance compactNecessityTensorScalarTower : IsScalarTower ℝ ℂ (V ⊗[ℂ] F) :=
  IsScalarTower.restrictScalars ℝ ℂ _
local instance compactNecessityRegularity : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2500000 in
/-- For equal-length root data, compact rotations with the actual double
bracket and endpoint anticommutation relations force the Weyl factor of
a petite normalizer tensor extension to be petite. All rotations, tangents,
and spectral bounds belong to the given compact Lie group; no extension
of its double cover to an ambient special linear group is assumed. -/
theorem isPetiteWeylRepresentation_of_compact_rotation_relations
    (P : RootPairing ι ℝ M₀ N₀) [P.IsRootSystem] [P.IsCrystallographic] [P.IsReduced]
    (B : P.InvariantForm)
    (hlen : ∀ α β, B.form (P.root α) (P.root α) = B.form (P.root β) (P.root β))
    (b : P.Base)
    (γ : ι → ℝ → K) (hγ : ∀ α, ContMDiff 𝓘(ℝ, ℝ) I ∞ (γ α))
    (h0 : ∀ α, γ α 0 = 1) (hadd : ∀ α s t, γ α (s + t) = γ α s * γ α t)
    (hperiod : ∀ α, γ α (4 * Real.pi) = 1)
    (D : Subgroup N) [D.Normal] (j : N →* K) (q : ι → N)
    (hq : ∀ α, j (q α) = γ α (Real.pi / 2))
    (w : N ⧸ D ≃* P.weylGroup)
    (hw : ∀ α, w (QuotientGroup.mk (q α)) = weylGroup.ofIdx P α)
    (σ : Representation ℂ P.weylGroup V) (μ₀ : Representation ℂ K F)
    (hμ₀ : IsSmoothFiniteRepresentation (I := I) inferInstance μ₀)
    (μ : Representation ℂ K (V ⊗[ℂ] F))
    (hμ : IsSmoothFiniteRepresentation (I := I) inferInstance μ)
    (hres : μ.comp j = normalizerTensorRepresentation D (μ₀.comp j) (σ.comp w.toMonoidHom))
    (hg₀ : ∀ α, μ₀ (γ α (2 * Real.pi)) = -1)
    (hg : ∀ α, μ (γ α (2 * Real.pi)) = -1)
    (hlev₀ : HasRepresentationLevelAtMost (I := I) inferInstance μ₀ hμ₀
      (fun α ↦ rootCompactGenerator (I := I) (γ α) (h0 α)) (1 / 2))
    (hlev : HasRepresentationLevelAtMost (I := I) inferInstance μ hμ
      (fun α ↦ rootCompactGenerator (I := I) (γ α) (h0 α)) 2)
    (hanti : ∀ α β, AreAdjacentRoots P α β →
      μ₀ (γ α Real.pi) * μ₀ (γ β Real.pi) =
        -(μ₀ (γ β Real.pi) * μ₀ (γ α Real.pi)))
    (hdouble : ∀ α β, AreAdjacentRoots P α β →
      ⁅rootCompactGenerator (I := I) (γ α) (h0 α),
        ⁅rootCompactGenerator (I := I) (γ α) (h0 α),
          rootCompactGenerator (I := I) (γ β) (h0 β)⁆⁆ =
        -rootCompactGenerator (I := I) (γ β) (h0 β)) :
    IsPetiteWeylRepresentation P b σ := by
  let A (α : ι) := μ₀ (γ α Real.pi)
  let Z (α : ι) := rootCompactGenerator (I := I) (γ α) (h0 α)
  let L := finiteRepresentationDifferential inferInstance μ hμ
  have hA (α : ι) : A α * A α = -1 := by
    change μ₀ (γ α Real.pi) * μ₀ (γ α Real.pi) = -1
    rw [← map_mul, ← hadd, ← two_mul]
    exact hg₀ α
  have hL (α : ι) : L (Z α) =
      (A α).lTensor V * ((σ (weylGroup.ofIdx P α)).rTensor F - (1 / 2 : ℂ) • 1) := by
    have hs : (QuotientGroup.mk (q α) : N ⧸ D) ^ 2 = 1 := by
      apply w.injective
      rw [map_pow, hw, pow_two, weylGroup.ofIdx_mul_self, map_one]
    have h := petite_normalizerTensor_rotation_differential D j (σ.comp w.toMonoidHom)
      inferInstance μ₀ hμ₀ inferInstance μ hμ hres (γ α) (hγ α) (h0 α)
      (hadd α) (hperiod α) (hlev₀.2 α) (hlev.2 α) (hg α) (hA α) (q α) (hq α) hs
    simpa only [L, Z, A, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, hw] using h
  letI := isEmpty_embeddedG2_of_equal_rootLengths P B hlen
  refine ⟨?_, fun S ↦ isEmptyElim S⟩
  intro α _ β _ hAdj
  have hOdd := (not_even_pairingIn_iff_areAdjacentRoots P B hlen α β).mpr hAdj
  have hMap (X Y : GroupLieAlgebra I K) : L ⁅X, Y⁆ = ⁅L X, L Y⁆ :=
    finiteRepresentationDifferential_map_lie inferInstance μ hμ X Y
  have hDoubleL : ⁅L (Z α), ⁅L (Z α), L (Z β)⁆⁆ = -(L (Z β)) := by
    rw [← hMap, ← hMap, hdouble α β hAdj, map_neg]
  apply (petite_compact_rankTwo_relation_iff_of_odd_pairingIn P B hlen
    σ α β hOdd (A α) (A β) (hA α) (hA β) (hanti α β hAdj)).mp
  rw [← hL α, ← hL β, hDoubleL, neg_add_cancel]

end Langlands.RealCoveringGroups
