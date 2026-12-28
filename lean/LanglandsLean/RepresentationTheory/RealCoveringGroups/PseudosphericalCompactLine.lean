import LanglandsLean.RepresentationTheory.RealCoveringGroups.DistinguishedConstituentActions
import LanglandsLean.RepresentationTheory.HarishChandra.CompactPicture.CommonCompactPrincipalSeries
import LanglandsLean.RepresentationTheory.HarishChandra.Induction.NormalizedInducingManifoldDerivative
import LanglandsLean.RepresentationTheory.HarishChandra.Modules.DistinguishedSubquotientOrbit
import LanglandsLean.RepresentationTheory.HarishChandra.MatrixCoefficients.PseudosphericalCompactTypeCoefficients

/-!
# Reflection along a complex line of normalized inducing parameters

The positive odd intertwiners and the affine compact realization determine
the distinguished constituents on the full line.
-/

noncomputable section

namespace Langlands.RealCoveringGroups

section

open scoped ContDiff Manifold TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

attribute [local instance] compactCoinducedAddCommGroup

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 6000000 in
/-- On the same literal compact realization, every original normalized
principal-series Lie action is affine along every complex parameter line.
No formula for that dependence is assumed.

Blueprint: unitary_shimura.pseudospherical_compact_type_coefficients
-/
theorem compactPrincipalSeries_lieAction_affine_of_discrete_cartan
    {EG EB EK G A M V : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [NormedAddCommGroup EG] [NormedSpace ℝ EG] [CompleteSpace EG]
    [FiniteDimensional ℝ EG] [ChartedSpace EG G] [LieGroup 𝓘(ℝ, EG) ∞ G]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    [Group M] [TopologicalSpace M] [DiscreteTopology M]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V]
    [IsScalarTower ℝ ℂ V] [Module.Finite ℂ V]
    (B K : Subgroup G)
    [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
    [ChartedSpace EB B] [LieGroup 𝓘(ℝ, EB) ∞ B]
    [NormedAddCommGroup EK] [NormedSpace ℝ EK] [FiniteDimensional ℝ EK]
    [ChartedSpace EK K] [LieGroup 𝓘(ℝ, EK) ∞ K]
    (m : B →* M) (logA : B →* Multiplicative A) (hm : Continuous m)
    (hlog : ContMDiff 𝓘(ℝ, EB) 𝓘(ℝ, A) ∞ (fun y : B ↦ (logA y).toAdd))
    (δ : Representation ℂ M V) (μ : Representation ℂ K V)
    (hlogM : logA.comp (K.subtype.subgroupComap B) = 1)
    (hres : δ.comp (m.comp (K.subtype.subgroupComap B)) =
      μ.comp (B.comap K.subtype).subtype)
    (b : G → B) (k : G → K) (hBK : ∀ g, (b g : G) * (k g : G) = g)
    (hb : ContMDiff 𝓘(ℝ, EG) 𝓘(ℝ, EB) ∞ b)
    (hk : ContMDiff 𝓘(ℝ, EG) 𝓘(ℝ, EK) ∞ k)
    (roots : Finset (A →ₗ[ℝ] ℝ)) :
    let C := B.comap K.subtype
    let Q := smoothFiniteCoinducedSubrepresentation 𝓘(ℝ, EK)
      (MonoidHom.id K) C.subtype (μ.comp C.subtype)
    let P := fun ν ↦ normalizedPrincipalSeries 𝓘(ℝ, EG) B K m logA
      δ roots ν
    let d := fun ν ↦ normalizedPrincipalSeriesLieAction 𝓘(ℝ, EG) B K m logA
      δ roots ν
    ∃ e : ∀ ν : A →ₗ[ℝ] ℂ,
        Representation.Equiv (P ν).toRepresentation Q.toRepresentation,
      (∀ ν f u, (e ν f).val.val u = f.val.val (u : G)) ∧
      (∀ ν F g, ((e ν).symm F).val.val g =
        Complex.exp ((ν + (1 / 2 : ℝ) • (Algebra.linearMap ℝ ℂ).comp
          (∑ α ∈ roots, α)) (logA (b g)).toAdd) • δ (m (b g)) (F.val.val (k g))) ∧
      let D := fun ν ↦ ((e ν).toLinearEquiv.lieConj.toLieHom).comp (d ν)
      ∀ (ν₀ «λ» : A →ₗ[ℝ] ℂ) (z : ℂ) (X : ℂ ⊗[ℝ] GroupLieAlgebra 𝓘(ℝ, EG) G),
        D (ν₀ + z • «λ») X = D ν₀ X + z • (D (ν₀ + «λ») X - D ν₀ X) := by
  classical
  intro C Q P d
  let ρ₀ := (1 / 2 : ℝ) • (Algebra.linearMap ℝ ℂ).comp (∑ α ∈ roots, α)
  have hE := exists_common_compact_principalSeries_of_discrete_cartan
    B K m logA hm hlog δ μ hlogM hres b k hBK hb hk roots
  choose e he heInv using hE
  refine ⟨e, he, heInv, ?_⟩
  intro D ν₀ «λ» z
  have hpoint (ν : A →ₗ[ℝ] ℂ) (c : ℂ) (X : GroupLieAlgebra 𝓘(ℝ, EG) G)
      (F : Q.toSubmodule) (u : K) :
      (D ν (c ⊗ₜ[ℝ] X) F).val.val u =
        c • rightTranslationDerivative 𝓘(ℝ, EG) X
          ((e ν).symm F).val.val (u : G) := by
    change (e ν (d ν (c ⊗ₜ[ℝ] X) ((e ν).symm F))).val.val u = _
    rw [he]
    exact differentiatedInducedAction_tmul_apply
      (I := 𝓘(ℝ, EG)) K.subtype B.subtype
        (normalizedInducingRepresentation m logA δ
          roots ν) c X ((e ν).symm F) (u : G)
  have hreal (X : GroupLieAlgebra 𝓘(ℝ, EG) G) (F : Q.toSubmodule) (u : K) :
      (D (ν₀ + z • «λ») (1 ⊗ₜ[ℝ] X) F).val.val u =
        (D ν₀ (1 ⊗ₜ[ℝ] X) F).val.val u +
          z • ((D (ν₀ + «λ») (1 ⊗ₜ[ℝ] X) F).val.val u -
            (D ν₀ (1 ⊗ₜ[ℝ] X) F).val.val u) := by
    let h : G → A := fun g ↦ (logA (b g)).toAdd
    let F₀ : G → V := fun g ↦ δ (m (b g)) (F.val.val (k g))
    have hh : ContMDiff 𝓘(ℝ, EG) 𝓘(ℝ, A) ∞ h := hlog.comp hb
    have hF₀ : ContMDiff 𝓘(ℝ, EG) 𝓘(ℝ, V) ∞ F₀ := by
      intro x
      let : FiniteDimensional ℝ V := FiniteDimensional.trans ℝ ℂ V
      let L : V →L[ℝ] V := ((δ (m (b x))).restrictScalars ℝ).toContinuousLinearMap
      have hl : IsLocallyConstant (fun g : G ↦ m (b g)) :=
        (IsLocallyConstant.iff_continuous _).mpr (hm.comp hb.continuous)
      apply (L.contMDiff.comp (F.property.1.comp hk)).contMDiffAt.congr_of_eventuallyEq
      filter_upwards [hl.eventually_eq x] with y hy
      change δ (m (b y)) (F.val.val (k y)) = δ (m (b x)) (F.val.val (k y))
      rw [hy]
    have hzero : h (u : G) = 0 := by
      have hu : ((b (u : G)) : G) ∈ K := by
        have he := eq_mul_inv_of_mul_eq (hBK (u : G))
        rw [he]
        exact K.mul_mem u.property (K.inv_mem (k (u : G)).property)
      let x : C := ⟨⟨b (u : G), hu⟩, (b (u : G)).property⟩
      have hx := DFunLike.congr_fun hlogM x
      change logA (b (u : G)) = 1 at hx
      change (logA (b (u : G))).toAdd = 0
      rw [hx]
      rfl
    let Y := mulInvariantVectorField X (u : G)
    have hthree := normalized_exponential_mvfderiv_three_parameters_vector
      𝓘(ℝ, EG) (ν₀ + ρ₀) «λ» h F₀ (u : G)
        (hh.mdifferentiableAt (by simp)) (hF₀.mdifferentiableAt (by simp)) hzero Y z
    have hfun (ν : A →ₗ[ℝ] ℂ) :
        ((e ν).symm F).val.val =
          (fun g ↦ Complex.exp ((ν + ρ₀) (h g)) • F₀ g) := by
      funext g
      exact heInv ν F g
    have hnormalized (w : ℂ) : ν₀ + w • «λ» + ρ₀ = ν₀ + ρ₀ + w • «λ» := by abel
    have hnormalized₁ : ν₀ + «λ» + ρ₀ = ν₀ + ρ₀ + «λ» := by abel
    simp only [hpoint, one_smul]
    rw [rightTranslationDerivative_eq_invariantField (((e (ν₀ + z • «λ»)).symm F).property.1),
      rightTranslationDerivative_eq_invariantField (((e ν₀).symm F).property.1),
      rightTranslationDerivative_eq_invariantField (((e (ν₀ + «λ»)).symm F).property.1)]
    simp only [hfun, hnormalized, hnormalized₁]
    exact hthree
  intro X
  induction X using TensorProduct.induction_on with
  | zero => simp only [map_zero, sub_self, smul_zero, add_zero]
  | tmul c X =>
    apply LinearMap.ext
    intro F
    apply Subtype.ext
    apply Subtype.ext
    funext u
    change (D (ν₀ + z • «λ») (c ⊗ₜ[ℝ] X) F).val.val u =
      (D ν₀ (c ⊗ₜ[ℝ] X) F).val.val u +
        z • ((D (ν₀ + «λ») (c ⊗ₜ[ℝ] X) F).val.val u -
          (D ν₀ (c ⊗ₜ[ℝ] X) F).val.val u)
    have hscale (ν : A →ₗ[ℝ] ℂ) :
        (D ν (c ⊗ₜ[ℝ] X) F).val.val u =
          c • (D ν (1 ⊗ₜ[ℝ] X) F).val.val u := by
      rw [hpoint, hpoint, one_smul]
    rw [hscale, hscale, hscale, hreal]
    module
  | add X Y hX hY =>
    simp only [map_add, hX, hY]
    module

end

open LieAlgebra
open scoped ContDiff Manifold TensorProduct MonoidAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

attribute [local instance] compactCoinducedAddCommGroup

variable {EG EB EK G A M V : Type*}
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
  (roots : Finset (A →ₗ[ℝ] ℝ))

include hm hlog hμ hlogM hres hBK hb hk

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1400000 in
/-- Joint intertwiners at the positive odd parameters in the original
normalized principal series identify the distinguished constituents
throughout the affine line, including at singular parameters.

Blueprint: unitary_shimura.pseudospherical_compact_type_coefficients
-/
theorem exists_equiv_normalizedPrincipalSeries_compactType_subquotients_of_odd_intertwiners
    (ν₀ η : A →ₗ[ℝ] ℂ) :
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
  have hfin : Module.finrank ℂ (μ.IntertwiningMap U.toRepresentation) = 1 :=
    finrank_intertwiningMap_smoothFiniteCoinduced_compact C μ hμOrbit
  have hU : IsSmoothLocallyFinite (I := IK) (K := K) (V := U.toSubmodule) U.toRepresentation :=
    isSmoothLocallyFinite_smoothFiniteCoinduced IK IK (MonoidHom.id K)
      C.subtype (μ.comp C.subtype) contMDiff_id
  choose j hj using fun v ↦ exists_orbitFunction_smoothFiniteCoinduced_compact C μ hμOrbit v
  let i : μ.IntertwiningMap U.toRepresentation :=
    { toLinearMap :=
        { toFun := j
          map_add' := fun v w ↦ Subtype.ext (Subtype.ext (funext fun k ↦ by
            change (j (v + w)).val.val k = (j v).val.val k + (j w).val.val k
            rw [hj, hj, hj, map_add]))
          map_smul' := fun c v ↦ Subtype.ext (Subtype.ext (funext fun k ↦ by
            change (j (c • v)).val.val k = c • (j v).val.val k
            rw [hj, hj, map_smul])) }
      isIntertwining' := fun k ↦ LinearMap.ext fun v ↦ Subtype.ext (Subtype.ext (funext fun u ↦ by
        change (j (μ k v)).val.val u = (j v).val.val (u * k)
        rw [hj, hj, map_mul, Module.End.mul_apply])) }
  have hi : ∀ v k, (i v).val.val k = μ k v := hj
  have hinj : Function.Injective i := by
    intro v w hw
    simpa only [hi, map_one, Module.End.one_apply] using
      congrArg (fun f : U.toSubmodule ↦ f.val.val 1) hw
  letI : IsSemisimpleModule ℂ[K] U.toRepresentation.asModule :=
    (Representation.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule _).mp
      (isSemisimpleRepresentation_of_smoothLocallyFinite U.toRepresentation hU)
  let J := Representation.IntertwiningMap.equivLinearMapAsModule μ U.toRepresentation i
  obtain ⟨q, hq⟩ := IsSemisimpleModule.extension_property J
    (show Function.Injective J from hinj) LinearMap.id
  let p := (Representation.IntertwiningMap.equivLinearMapAsModule U.toRepresentation μ).symm q
  have hp (v : V) : p (i v) = v := LinearMap.congr_fun hq v
  have hi₀ : i ≠ 0 := by
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    exact fun h ↦ hv (hinj (by rw [h]; rfl))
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

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2000000 in
/-- A simple reflection identifies the distinguished joint subquotients if
the compact type is carried by a nonzero scalar at each positive odd
coroot parameter. The compact group and its action are unchanged.

Blueprint: unitary_shimura.pseudospherical_compact_type_coefficients
-/
theorem exists_equiv_normalizedPrincipalSeries_subquotients_of_simple_reflection
    (H : A) (α : A →ₗ[ℝ] ℂ) (hslope : ((1 / 2 : ℝ) • α) H = 1) (ν : A →ₗ[ℝ] ℂ) :
    let L := ℂ ⊗[ℝ] GroupLieAlgebra 𝓘(ℝ, EG) G
    let P := fun ξ ↦ normalizedPrincipalSeries 𝓘(ℝ, EG) B K m logA δ roots ξ
    let ρ := fun ξ ↦ (P ξ).toRepresentation
    let d := fun ξ ↦ normalizedPrincipalSeriesLieAction 𝓘(ℝ, EG) B K m logA δ roots ξ
    (∀ (ξ : A →ₗ[ℝ] ℂ) (n : ℕ), ξ H = ((2 * n + 1 : ℕ) : ℂ) →
      let ξ' := ξ - ξ H • α
      ∃ c : ℂ, c ≠ 0 ∧ ∃ T : (ρ ξ).IntertwiningMap (ρ ξ'),
        (∀ (X : L) (f : (P ξ).toSubmodule), T (d ξ X f) = d ξ' X (T f)) ∧
        ∀ (f : (P ξ).toSubmodule) (g : (P ξ').toSubmodule) (v : V),
          (∀ u : K, f.val.val (u : G) = μ u v) →
          (∀ u : K, g.val.val (u : G) = μ u v) → T f = c • g) →
    let η := ν - ν H • α
    JointCompactTypeSubquotientsEquivalent (g := L)
      (W₁ := (P ν).toSubmodule) (W₂ := (P η).toSubmodule) μ (ρ ν) (d ν) (ρ η) (d η) := by
  intro L P ρ d hOdd η
  let slope := (1 / 2 : ℝ) • α
  let ν₀ := ν - ν H • slope
  let line (w : ℂ) := ν₀ + w • slope
  have heval (w : ℂ) : line w H = w := by
    change (ν H - ν H * slope H) + w * slope H = w
    rw [show slope H = 1 from hslope, mul_one, sub_self, zero_add, mul_one]
  have hs (w : ℂ) : line w - line w H • α = line (-w) := by
    rw [heval]
    apply LinearMap.ext
    intro x
    simp only [line, slope, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply,
      smul_eq_mul, Complex.real_smul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
    <;> ring
  have hν : line (ν H) = ν := sub_add_cancel _ _
  have hη : line (-(ν H)) = η := by
    have h := hs (ν H)
    rw [hν] at h
    exact h.symm
  let R (ξ ξ' : A →ₗ[ℝ] ℂ) := JointCompactTypeSubquotientsEquivalent (g := L)
    (W₁ := (P ξ).toSubmodule) (W₂ := (P ξ').toSubmodule) μ (ρ ξ) (d ξ) (ρ ξ') (d ξ')
  refine Eq.mp (congrArg₂ R hν hη)
    (exists_equiv_normalizedPrincipalSeries_compactType_subquotients_of_odd_intertwiners
      B K m logA hm hlog δ μ hμ hlogM hres b k hBK hb hk roots ν₀ slope ?_ (ν H))
  intro n w
  have h := hOdd (line w) n (by rw [heval]; dsimp only [w]; push_cast; rfl)
  dsimp only at h
  rw [hs w] at h
  exact h

end Langlands.RealCoveringGroups
