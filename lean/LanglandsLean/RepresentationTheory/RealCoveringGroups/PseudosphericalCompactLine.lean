import LanglandsLean.RepresentationTheory.RealCoveringGroups.DistinguishedSubquotientOrbit
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalCompactPrincipalSeriesAffine
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PseudosphericalCompactTypeCoefficients

/-!
# Reflection along a complex line of normalized inducing parameters

The positive odd intertwiners and the affine compact realization determine
the distinguished constituents on the full line.
-/

noncomputable section

open LieAlgebra
open scoped ContDiff Manifold TensorProduct

namespace Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing

local instance compactLineRegularity : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

local instance compactLineCoinducedAddCommGroup
    {B G K V : Type*} [Monoid B] [Monoid G] [Monoid K]
    [AddCommGroup V] [Module ℂ V] (i : K →* G) (χ : B →* G)
    (σ : Representation ℂ B V)
    (S : Subrepresentation ((Representation.coind χ σ).comp i)) :
    AddCommGroup S.toSubmodule :=
  Submodule.addCommGroup (R := ℂ) (M := Representation.coindV χ σ) S.toSubmodule

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1400000 in
/-- Joint intertwiners at the positive odd parameters in the original
normalized principal series identify the distinguished constituents
throughout the affine line, including at singular parameters.

Blueprint: unitary_shimura.pseudospherical_compact_type_coefficients
-/
theorem exists_equiv_normalizedPrincipalSeries_compactType_subquotients_of_odd_intertwiners
    {EG EB EK G A M V : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [NormedAddCommGroup EG] [NormedSpace ℝ EG] [CompleteSpace EG]
    [FiniteDimensional ℝ EG] [ChartedSpace EG G] [LieGroup 𝓘(ℝ, EG) ∞ G]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    [Group M] [TopologicalSpace M] [DiscreteTopology M]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V]
    [IsScalarTower ℝ ℂ V] [Module.Finite ℂ V] [CompleteSpace V] [Nontrivial V]
    (B K : Subgroup G) [CompactSpace K] [IsTopologicalGroup K]
    [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
    [ChartedSpace EB B] [LieGroup 𝓘(ℝ, EB) ∞ B]
    [NormedAddCommGroup EK] [NormedSpace ℝ EK] [FiniteDimensional ℝ EK]
    [ChartedSpace EK K] [LieGroup 𝓘(ℝ, EK) ∞ K]
    (m : B →* M) (logA : B →* Multiplicative A) (hm : Continuous m)
    (hlog : ContMDiff 𝓘(ℝ, EB) 𝓘(ℝ, A) ∞ (fun y : B ↦ (logA y).toAdd))
    (δ : Representation ℂ M V) (μ : Representation ℂ K V)
    [Representation.IsIrreducible μ]
    [Representation.IsIrreducible (μ.comp (B.comap K.subtype).subtype)]
    (hμ : IsSmoothFiniteRepresentation (I := 𝓘(ℝ, EK)) (inferInstance : Module.Finite ℂ V) μ)
    (hlogM : logA.comp (K.subtype.subgroupComap B) = 1)
    (hres : δ.comp (m.comp (K.subtype.subgroupComap B)) =
      μ.comp (B.comap K.subtype).subtype)
    (b : G → B) (k : G → K) (hBK : ∀ g, (b g : G) * (k g : G) = g)
    (hb : ContMDiff 𝓘(ℝ, EG) 𝓘(ℝ, EB) ∞ b)
    (hk : ContMDiff 𝓘(ℝ, EG) 𝓘(ℝ, EK) ∞ k)
    (roots : Finset (A →ₗ[ℝ] ℝ)) (ν₀ η : A →ₗ[ℝ] ℂ) :
    let L := ℂ ⊗[ℝ] GroupLieAlgebra 𝓘(ℝ, EG) G
    let P := fun z : ℂ ↦ normalizedPrincipalSeries 𝓘(ℝ, EG) B K m logA δ roots (ν₀ + z • η)
    let ρ := fun z : ℂ ↦ (P z).toRepresentation
    let d := fun z : ℂ ↦ normalizedPrincipalSeriesLieAction 𝓘(ℝ, EG)
      B K m logA δ roots (ν₀ + z • η)
    (∀ n : ℕ,
      let w : ℂ := 2 * (n : ℂ) + 1
      ∃ c : ℂ, c ≠ 0 ∧
        ∃ T : (ρ w).IntertwiningMap (ρ (-w)),
          (∀ (X : L) (f : (P w).toSubmodule), T (d w X f) = d (-w) X (T f)) ∧
          ∀ (f : (P w).toSubmodule) (g : (P (-w)).toSubmodule) (v : V),
            (∀ u : K, f.val.val (u : G) = μ u v) →
            (∀ u : K, g.val.val (u : G) = μ u v) → T f = c • g) →
    ∀ z : ℂ, JointCompactTypeSubquotientsEquivalent
      (g := L) (W₁ := (P z).toSubmodule) (W₂ := (P (-z)).toSubmodule)
      μ (ρ z) (d z) (ρ (-z)) (d (-z)) := by
  intro L P ρ d hOdd z
  classical
  let IK := 𝓘(ℝ, EK)
  let C := B.comap K.subtype
  let U := smoothFiniteCoinducedSubrepresentation IK (MonoidHom.id K) C.subtype (μ.comp C.subtype)
  obtain ⟨e, he, _, haff⟩ := compactPrincipalSeries_lieAction_affine_of_discrete_cartan
    B K m logA hm hlog δ μ hlogM hres b k hBK hb hk roots
  let E₀ : ∀ w : ℂ, Representation.Equiv (ρ w) U.toRepresentation := fun w ↦ e (ν₀ + w • η)
  have hμOrbit : ∀ v : V, ContMDiff IK 𝓘(ℝ, V) ∞ (fun k : K ↦ μ k v) := by
    have h := (isSmoothFiniteRepresentation_iff_contMDiff (I := IK)
      (inferInstance : Module.Finite ℂ V) μ (LinearEquiv.refl ℂ V)).mp hμ
    exact h
  have horbit := exists_orbitEmbedding_and_haarRetraction IK C μ hμOrbit
  obtain ⟨i, p, hi, _, hp⟩ := horbit
  have hi₀ : i ≠ 0 := by
    intro h
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    apply hv
    have hv' := hp v
    rw [h] at hv'
    change p 0 = v at hv'
    rw [map_zero] at hv'
    exact hv'.symm
  have hfin : Module.finrank ℂ (μ.IntertwiningMap U.toRepresentation) = 1 :=
    finrank_intertwiningMap_smoothFiniteCoinduced_compact C μ hμOrbit
  have hU : IsSmoothLocallyFinite (I := IK) (K := K) (V := U.toSubmodule) U.toRepresentation :=
    isSmoothLocallyFinite_smoothFiniteCoinduced IK IK (MonoidHom.id K)
      C.subtype (μ.comp C.subtype) contMDiff_id
  let D (w : ℂ) : L →ₗ⁅ℂ⁆ Module.End ℂ U.toSubmodule := ((E₀ w).toLinearEquiv.lieConj.toLieHom).comp (d w)
  have hAffine (w : ℂ) (X : L) : D w X = D 0 X + w • (D 1 X - D 0 X) := by
    let D₁ (ξ : A →ₗ[ℝ] ℂ) : L →ₗ⁅ℂ⁆ Module.End ℂ U.toSubmodule :=
      ((e ξ).toLinearEquiv.lieConj.toLieHom).comp
        (normalizedPrincipalSeriesLieAction 𝓘(ℝ, EG) B K m logA δ roots ξ)
    change D₁ (ν₀ + w • η) X =
      D₁ (ν₀ + (0 : ℂ) • η) X + w • (D₁ (ν₀ + (1 : ℂ) • η) X - D₁ (ν₀ + (0 : ℂ) • η) X)
    rw [zero_smul, add_zero, one_smul]
    exact haff ν₀ η w X
  choose c hc T hT hTi using hOdd
  have hTμ (n : ℕ) (v : V) :
      E₀ (-(2 * (n : ℂ) + 1))
        (T n ((E₀ (2 * (n : ℂ) + 1)).symm (i v))) = c n • i v := by
    let w : ℂ := 2 * (n : ℂ) + 1
    have hval (q : ℂ) (u : K) : ((E₀ q).symm (i v)).val.val (u : G) = μ u v := by
      have h := he (ν₀ + q • η) ((E₀ q).symm (i v)) u
      change (E₀ q ((E₀ q).symm (i v))).val.val u = _ at h
      rw [(E₀ q).apply_symm_apply] at h
      exact h.symm.trans (hi v u)
    have h := hTi n ((E₀ w).symm (i v)) ((E₀ (-w)).symm (i v)) v (hval w) (hval (-w))
    calc
      E₀ (-w) (T n ((E₀ w).symm (i v))) =
          E₀ (-w) (c n • (E₀ (-w)).symm (i v)) := congrArg (E₀ (-w)) h
      _ = c n • i v := by
        change (E₀ (-w)).toLinearEquiv (c n • (E₀ (-w)).symm (i v)) = _
        rw [map_smul]
        exact congrArg (fun y : U.toSubmodule ↦ c n • y) ((E₀ (-w)).apply_symm_apply (i v))
  unfold JointCompactTypeSubquotientsEquivalent
  intro R₁ R₂ κ₁ κ₂ S N S' N' hS hS' f f' hf hf'
  exact exists_equiv_original_compactType_subquotients_of_affine_reflection
    (fun w ↦ (P w).toSubmodule) ρ d U.toRepresentation E₀ hμ hU hfin i hi₀ p hp
    (fun X ↦ D 0 X) (fun X ↦ D 1 X - D 0 X) hAffine T hT c hc hTμ
      z S N S' N' hS hS' f hf f' hf'

end Langlands.RealCoveringGroups
