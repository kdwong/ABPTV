import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalSimpleRootIntegralIntertwiner
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PseudosphericalCompactLine
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TrivialSphericalPetiteType

/-!
# Simple-root reflection of the normalized spherical principal series

The rank-one integral operators act by a nonzero scalar on the trivial
compact type at the positive odd parameters. The algebraic comparison of
joint subquotients gives the assertion at every complex parameter.
-/

noncomputable section

open LieAlgebra LieModule MeasureTheory
open scoped ContDiff Manifold TensorProduct

namespace Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] originalRootFiniteDimensional
open scoped Classical


set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3000000 in
/-- Every original complex parameter has the same distinguished
spherical unitarity predicate as its actual original simple reflection.
The full original inducing Cartan and original subquotients are retained.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem original_normalizedPrincipalSeries_simple_reflection_unitarity
    {EG EB EK G A D : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [NormedAddCommGroup EG] [NormedSpace ℝ EG] [CompleteSpace EG]
    [FiniteDimensional ℝ EG] [ChartedSpace EG G] [LieGroup 𝓘(ℝ, EG) ∞ G]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    (B K M : Subgroup G) [Finite M] [CompactSpace K] (hM : M = B ⊓ K)
    (hsq : ∀ x : M, x ^ 2 = 1)
    [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
    [ChartedSpace EB B] [LieGroup 𝓘(ℝ, EB) ∞ B]
    [NormedAddCommGroup EK] [NormedSpace ℝ EK] [FiniteDimensional ℝ EK]
    [ChartedSpace EK K] [LieGroup 𝓘(ℝ, EK) ∞ K]
    (hB : ContMDiff 𝓘(ℝ, EB) 𝓘(ℝ, EG) ∞ (B.subtype : B → G))
    (hK : ContMDiff 𝓘(ℝ, EK) 𝓘(ℝ, EG) ∞ (K.subtype : K → G))
    [NormedRing D] [NormedAlgebra ℝ D] [CompleteSpace D]
    (R : G →* Dˣ) (hR : ContMDiff 𝓘(ℝ, EG) 𝓘(ℝ, D) ∞ R)
    (hRi : Function.Injective R)
    [HasCentralRadical ℝ (GroupLieAlgebra 𝓘(ℝ, EG) G)]
    (a : LieSubalgebra ℝ (GroupLieAlgebra 𝓘(ℝ, EG) G))
    [a.IsCartanSubalgebra] [IsTriangularizable ℝ a (GroupLieAlgebra 𝓘(ℝ, EG) G)]
    (ϑ : GroupLieAlgebra 𝓘(ℝ, EG) G ≃ₗ⁅ℝ⁆ GroupLieAlgebra 𝓘(ℝ, EG) G)
    (ha : ∀ X : a, ϑ (X : GroupLieAlgebra 𝓘(ℝ, EG) G) =
      -(X : GroupLieAlgebra 𝓘(ℝ, EG) G))
    (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ GroupLieAlgebra 𝓘(ℝ, EG) G)
    (hφ : ∀ β, φ β ≠ 0) (hH : ∀ β, φ β sl2H ∈ a)
    (hE : ∀ β, φ β sl2E ∈ weightSpace (GroupLieAlgebra 𝓘(ℝ, EG) G) (β.1 : a → ℝ))
    (hτ : ∀ β X, φ β (sl2NegativeTranspose X) = ϑ (φ β X))
    (H₀ : a) (hreg : ∀ β : a.root, β.1 H₀ ≠ 0)
    (hBimage : (LieGroups.homLieDifferential (I := 𝓘(ℝ, EB)) (J := 𝓘(ℝ, EG))
      B.subtype).toLinearMap.range = a.toSubmodule ⊔
        (⨆ β : {β : a.root // 0 < β.1 H₀},
          (rootSpace a (β.1.1 : a → ℝ)).toSubmodule))
    (hsum : Function.Surjective
      ((mfderiv 𝓘(ℝ, EB) 𝓘(ℝ, EG) B.subtype 1).coprod
        (mfderiv 𝓘(ℝ, EK) 𝓘(ℝ, EG) K.subtype 1)))
    (m : B →* M) (logA : B →* Multiplicative A) (hm : Continuous m)
    (hlog : ContMDiff 𝓘(ℝ, EB) 𝓘(ℝ, A) ∞ (fun y : B ↦ (logA y).toAdd))
    (c₀ : a ≃ₗ[ℝ] A)
    (hlogCartan : ∀ (Y : GroupLieAlgebra 𝓘(ℝ, EB) B)
      (hY : mfderiv 𝓘(ℝ, EB) 𝓘(ℝ, EG) B.subtype 1 Y ∈ a),
      mfderiv 𝓘(ℝ, EB) 𝓘(ℝ, A) (fun b : B ↦ (logA b).toAdd) 1 Y =
        c₀ ⟨mfderiv 𝓘(ℝ, EB) 𝓘(ℝ, EG) B.subtype 1 Y, hY⟩)
    (b : G → B) (k : G → K) (hBK : ∀ g, (b g : G) * (k g : G) = g)
    (hb : ContMDiff 𝓘(ℝ, EG) 𝓘(ℝ, EB) ∞ b)
    (hk : ContMDiff 𝓘(ℝ, EG) 𝓘(ℝ, EK) ∞ k)
    (α : a.root)
    (hSimple : IsAddIndecomposable (fun β : a.root ↦ (β.1 : a →ₗ[ℝ] ℝ))
      {β : a.root | 0 < β.1 H₀} α)
    (r : ℝ → K)
    (hr : IsNormalizedRootRotation (IG := 𝓘(ℝ, EG)) (IK := 𝓘(ℝ, EK))
      K.subtype (φ α) r)
    (hpi : r Real.pi ∈ B.comap K.subtype)
    (hconj : ∀ x : B.comap K.subtype,
      (∀ t : ℝ, r t * (x : K) = (x : K) * r t) ∨
      (∀ t : ℝ, r t * (x : K) = (x : K) * r (-t)))
    (Φ : RealCoveringGroup.RealSL 2 →* G)
    (hΦ : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, EG) ∞ Φ)
    (hdΦ : ∀ X : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ × ℝ) (RealCoveringGroup.RealSL 2),
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, EG) Φ 1 X = φ α (sl2TangentLieEquiv X))
    (ν : A →ₗ[ℝ] ℂ) :
    let roots := (Finset.univ.filter (fun β : a.root ↦ 0 < β.1 H₀)).image
      (fun β ↦ (β.1 : a →ₗ[ℝ] ℝ).comp c₀.symm.toLinearMap)
    let Hα := c₀ ⟨φ α sl2H, hH α⟩
    let αA := (α.1 : a →ₗ[ℝ] ℝ).comp c₀.symm.toLinearMap
    let η := ν - ν Hα • (Algebra.linearMap ℝ ℂ).comp αA
    let P := fun ξ ↦ normalizedPrincipalSeries 𝓘(ℝ, EG) B K m logA
      (Representation.trivial ℂ M ℂ) roots ξ
    let d := fun ξ ↦ normalizedPrincipalSeriesLieAction 𝓘(ℝ, EG) B K m logA
      (Representation.trivial ℂ M ℂ) roots ξ
    IsUnitarizableDistinguishedConstituent (V := (P ν).toSubmodule)
          (L := GroupLieAlgebra 𝓘(ℝ, EG) G) (P ν).toRepresentation (d ν)
      (Representation.trivial ℂ K ℂ) ↔
        IsUnitarizableDistinguishedConstituent (V := (P η).toSubmodule)
          (L := GroupLieAlgebra 𝓘(ℝ, EG) G) (P η).toRepresentation (d η)
          (Representation.trivial ℂ K ℂ) := by
  intro roots Hα αA η P d
  classical
  let αC := (Algebra.linearMap ℝ ℂ).comp αA
  let δ := Representation.trivial ℂ M ℂ
  let μ := Representation.trivial ℂ K ℂ
  let : DiscreteTopology M := Finite.instDiscreteTopology
  let : IsTopologicalGroup K := topologicalGroup_of_lieGroup 𝓘(ℝ, EK) ∞
  let : Representation.IsIrreducible μ := trivialComplexRepresentation_irreducible
  let : Representation.IsIrreducible (μ.comp (B.comap K.subtype).subtype) :=
    trivialComplexRepresentation_irreducible
  have hlogM := logarithm_compact_restriction_eq_one B K M hM hsq logA
  have hJ (ξ : A →ₗ[ℝ] ℂ) := exists_distinguished_normalizedPrincipalSeries
    𝓘(ℝ, EG) B K 𝓘(ℝ, EB) 𝓘(ℝ, EK) m logA δ roots ξ hK b k hBK hb hk
    (contMDiff_normalizedInducingRepresentation 𝓘(ℝ, EB) m logA δ roots ξ hm hlog)
    μ (fun _ ↦ contMDiff_const) hlogM rfl
  have hcoords := original_simple_root_normalized_parameter_coordinates
    a ϑ ha φ hφ hH hE hτ H₀ hreg c₀ α hSimple
  refine JointCompactTypeSubquotientsEquivalent.unitarizable_iff
    (L := GroupLieAlgebra 𝓘(ℝ, EG) G) ?_ (hJ ν) (hJ η)
  refine exists_equiv_normalizedPrincipalSeries_subquotients_of_simple_reflection
    B K m logA hm hlog δ μ trivialComplexRepresentation_smooth hlogM rfl b k hBK hb hk
    roots Hα αC hcoords.choose_spec.2.2.1 ν ?_
  intro ξ n hξ ξ'
  have hraw := exists_original_simple_root_integral_lie_intertwiner
    B K M hM hsq hB hK R hR hRi a ϑ ha φ hφ hH hE hτ H₀ hreg hBimage hsum
    m logA hm hlog c₀ hlogCartan b k hBK hb hk α hSimple r hr hpi hconj Φ hΦ hdΦ ξ n hξ
  refine hraw.elim fun T h ↦ ⟨_, h.2.2.2.1, T, h.2.1, ?_⟩
  intro f g v hf hg
  apply Subtype.ext
  apply restrictCoinduced_injective B K (normalizedInducingRepresentation m logA δ roots ξ')
    (fun y ↦ ⟨b y, k y, hBK y⟩)
  apply Subtype.ext
  funext u
  change (T f).val.val (u : G) =
    (∫ t in (0 : ℝ)..Real.pi, (Real.sin t : ℂ) ^ (2 * n)) * g.val.val (u : G)
  rw [h.1]
  simp only [hf, hg, μ, Representation.trivial_apply]
  exact intervalIntegral.integral_mul_const _ _

end Langlands.RealCoveringGroups
