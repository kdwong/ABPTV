import LanglandsLean.RepresentationTheory.RealCoveringGroups.AmbientRootNormalization
import LanglandsLean.RepresentationTheory.RealCoveringGroups.RootHomomorphismIntegration
import LanglandsLean.RepresentationTheory.RealCoveringGroups.LieGroupExponential
import LieGroups.HomomorphismLieAlgebra
import Mathlib.Tactic

/-!
# Signed conjugation of the original linear compact root rotation

Differentiate centralization of the original torus to obtain pointwise
fixing of the original Cartan. The original adjoint image of the same
normalized root homomorphism has the same root and Cartan involution.
Original ambient generator uniqueness and exponential naturality give
the actual signed rotation identity in the original linear group.

Home node: `unitary_shimura.linear_pseudospherical_criteria`.
-/

noncomputable section

open LieAlgebra LieModule
open scoped ContDiff Manifold

namespace Langlands.RealCoveringGroups

local instance originalRootFiniteDimensional
    {E H G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [Group G] [TopologicalSpace G] [ChartedSpace H G] :
    FiniteDimensional ℝ (GroupLieAlgebra I G) := by
  change FiniteDimensional ℝ E
  infer_instance

local instance originalSignedRootRegularity :
    ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 4200000 in
/-- An original compact element centralizing the original torus
preserves or reverses the projection of the normalized root rotation.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem original_compact_rootRotation_signed_projected_conjugation
    {EG HG ET HT EK HK G T K : Type*}
    [NormedAddCommGroup EG] [NormedSpace ℝ EG] [CompleteSpace EG]
    [FiniteDimensional ℝ EG] [TopologicalSpace HG]
    (IG : ModelWithCorners ℝ EG HG)
    [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G]
    [BoundarylessManifold IG G] [T2Space G]
    [NormedAddCommGroup ET] [NormedSpace ℝ ET] [TopologicalSpace HT]
    (IT : ModelWithCorners ℝ ET HT)
    [Group T] [TopologicalSpace T] [ChartedSpace HT T] [LieGroup IT ∞ T]
    [NormedAddCommGroup EK] [NormedSpace ℝ EK] [TopologicalSpace HK]
    (IK : ModelWithCorners ℝ EK HK)
    [Group K] [TopologicalSpace K] [ChartedSpace HK K] [LieGroup IK ∞ K]
    [CompactSpace K]
    [HasCentralRadical ℝ (GroupLieAlgebra IG G)]
    (a : LieSubalgebra ℝ (GroupLieAlgebra IG G)) [a.IsCartanSubalgebra]
    [IsTriangularizable ℝ a (GroupLieAlgebra IG G)]
    (i : K →* G)
    (j : T →* G) (hj : ContMDiff IT IG ∞ j)
    (hja : (LieGroups.homLieDifferential (I := IT) (J := IG) j).toLinearMap.range =
      a.toSubmodule)
    (θ : MulAut G) (hθ : ContMDiff IG IG ∞ θ)
    (hθi : ContMDiff IG IG ∞ θ.symm)
    (ha : ∀ X : a, mulAutDifferential θ hθ hθi (X : GroupLieAlgebra IG G) =
      -(X : GroupLieAlgebra IG G))
    (α : a.root) (φ : SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ GroupLieAlgebra IG G)
    (hφ : IsNormalizedRootHom (IG := IG) (IC := IK) a i θ hθ hθi α φ)
    (r : ℝ → K) (hr : IsNormalizedRootRotation (IG := IG) (IK := IK) i φ r)
    (m : K) (hmθ : θ (i m) = i m) (hmT : ∀ x : T, Commute (i m) (j x)) :
    (∀ t : ℝ, i (r t) * i m = i m * i (r t)) ∨
      (∀ t : ℝ, i (r t) * i m = i m * i (r (-t))) := by
  let x := i m
  let A := LieGroups.lieAdjointEquiv (I := IG) x
  let c := (MulAut.conj x).toMonoidHom
  have hc : ContMDiff IG IG ∞ c := LieGroups.contMDiff_conjugation x
  have hcj : c.comp j = j := by
    ext u
    change x * j u * x⁻¹ = j u
    rw [(hmT u).eq, mul_assoc, mul_inv_cancel, mul_one]
  have hfix (H : a) : A (H : GroupLieAlgebra IG G) = (H : GroupLieAlgebra IG G) := by
    obtain ⟨Y, hY⟩ := (show (H : GroupLieAlgebra IG G) ∈
      (LieGroups.homLieDifferential (I := IT) (J := IG) j).toLinearMap.range by
        rw [hja]
        exact H.property)
    have hdiff := LieGroups.homLieDifferential_comp j c hj hc
    rw [hcj] at hdiff
    rw [← hY]
    exact (congrArg (fun d ↦ d Y) hdiff).symm
  have hθc : θ.toMonoidHom.comp c = c.comp θ.toMonoidHom := by
    ext u
    change θ (x * u * x⁻¹) = x * θ u * x⁻¹
    change θ x = x at hmθ
    simp only [map_mul, map_inv, hmθ]
  have hcomm (X : GroupLieAlgebra IG G) :
      mulAutDifferential θ hθ hθi (A X) =
        A (mulAutDifferential θ hθ hθi X) := by
    have hdiff := congrArg (LieGroups.homLieDifferential (I := IG) (J := IG)) hθc
    rw [LieGroups.homLieDifferential_comp c θ.toMonoidHom hc hθ,
      LieGroups.homLieDifferential_comp θ.toMonoidHom c hθ hc] at hdiff
    exact congrArg (fun d ↦ d X) hdiff
  let ψ := A.toLieHom.comp φ
  have hψ : ψ ≠ 0 := by
    intro hz
    apply hφ.2.1
    apply DFunLike.ext
    intro X
    apply A.injective
    exact (DFunLike.congr_fun hz X).trans A.map_zero.symm
  have heψ : ψ sl2E ∈ weightSpace (GroupLieAlgebra IG G) (α.1 : a → ℝ) := by
    apply (mem_weightSpace (M := GroupLieAlgebra IG G) _ _).mpr
    intro H
    change ⁅(H : GroupLieAlgebra IG G), A (φ sl2E)⁆ = α.1 H • A (φ sl2E)
    calc
      _ = A ⁅(H : GroupLieAlgebra IG G), φ sl2E⁆ := by
        rw [A.map_lie, hfix H]
      _ = A (α.1 H • φ sl2E) :=
        congrArg A ((mem_weightSpace (M := GroupLieAlgebra IG G) _ _).mp
          hφ.2.2.2.1 H)
      _ = _ := A.map_smul _ _
  have hτψ (X : SpecialLinear.sl (Fin 2) ℝ) :
      ψ (sl2NegativeTranspose X) = mulAutDifferential θ hθ hθi (ψ X) := by
    change A (φ (sl2NegativeTranspose X)) = mulAutDifferential θ hθ hθi (A (φ X))
    rw [hφ.2.2.2.2.2, hcomm]
  have hgen : A (normalizedRootGenerator φ) = normalizedRootGenerator φ ∨
      A (normalizedRootGenerator φ) = -normalizedRootGenerator φ :=
    ambient_cartan_root_generator_eq_or_eq_neg a (mulAutDifferential θ hθ hθi)
      ha α φ ψ hφ.2.1 hψ hφ.2.2.2.1 heψ hφ.2.2.2.2.2 hτψ
  have hbase (t : ℝ) : i (r t) = lieGroupExp (I := IG) (t • normalizedRootGenerator φ) := by
    exact (oneParameter_eq_lieGroupExp (hφ.1.comp hr.1)
      (by change i (r 0) = 1; rw [hr.2.1, map_one])
      (fun s t ↦ by
        change i (r (s + t)) = i (r s) * i (r t)
        rw [hr.2.2.1, map_mul]) t).trans
        (congrArg (fun X ↦ lieGroupExp (I := IG) (t • X)) hr.2.2.2)
  have hconj (t : ℝ) : x * i (r t) * x⁻¹ =
      lieGroupExp (I := IG) (t • A (normalizedRootGenerator φ)) := by
    rw [hbase]
    exact (lieGroupExp_naturality (MulAut.conj x).toMonoidHom hc
      (t • normalizedRootGenerator φ)).trans
        (congrArg (lieGroupExp (I := IG)) (A.map_smul t (normalizedRootGenerator φ)))
  rcases hgen with hplus | hminus
  · left
    intro t
    have h : x * i (r t) * x⁻¹ = i (r t) := by rw [hconj, hplus, ← hbase]
    exact ((mul_inv_eq_iff_eq_mul).mp h).symm
  · right
    intro t
    have h : x * i (r (-t)) * x⁻¹ = i (r t) := by
      rw [hconj, hminus]
      simpa only [neg_smul, smul_neg, neg_neg] using (hbase t).symm
    exact ((mul_inv_eq_iff_eq_mul).mp h).symm

set_option backward.isDefEq.respectTransparency false in
/-- An original compact element centralizing the original split Cartan
preserves or reverses the original normalized root rotation.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem original_compact_rootRotation_signed_conjugation
    {EG HG ET HT EK HK G T K : Type*}
    [NormedAddCommGroup EG] [NormedSpace ℝ EG] [CompleteSpace EG]
    [FiniteDimensional ℝ EG] [TopologicalSpace HG]
    (IG : ModelWithCorners ℝ EG HG)
    [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G]
    [BoundarylessManifold IG G] [T2Space G]
    [NormedAddCommGroup ET] [NormedSpace ℝ ET] [TopologicalSpace HT]
    (IT : ModelWithCorners ℝ ET HT)
    [Group T] [TopologicalSpace T] [ChartedSpace HT T] [LieGroup IT ∞ T]
    [NormedAddCommGroup EK] [NormedSpace ℝ EK] [TopologicalSpace HK]
    (IK : ModelWithCorners ℝ EK HK)
    [Group K] [TopologicalSpace K] [ChartedSpace HK K] [LieGroup IK ∞ K]
    [CompactSpace K]
    [HasCentralRadical ℝ (GroupLieAlgebra IG G)]
    (a : LieSubalgebra ℝ (GroupLieAlgebra IG G)) [a.IsCartanSubalgebra]
    [IsTriangularizable ℝ a (GroupLieAlgebra IG G)]
    (i : K →* G) (hi : Function.Injective i)
    (j : T →* G) (hj : ContMDiff IT IG ∞ j)
    (hja : (LieGroups.homLieDifferential (I := IT) (J := IG) j).toLinearMap.range =
      a.toSubmodule)
    (θ : MulAut G) (hθ : ContMDiff IG IG ∞ θ)
    (hθi : ContMDiff IG IG ∞ θ.symm)
    (ha : ∀ X : a, mulAutDifferential θ hθ hθi (X : GroupLieAlgebra IG G) =
      -(X : GroupLieAlgebra IG G))
    (α : a.root) (φ : SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ GroupLieAlgebra IG G)
    (hφ : IsNormalizedRootHom (IG := IG) (IC := IK) a i θ hθ hθi α φ)
    (r : ℝ → K) (hr : IsNormalizedRootRotation (IG := IG) (IK := IK) i φ r)
    (m : K) (hmθ : θ (i m) = i m) (hmT : ∀ x : T, Commute (i m) (j x)) :
    (∀ t : ℝ, r t * m = m * r t) ∨
      (∀ t : ℝ, r t * m = m * r (-t)) := by
  have h := original_compact_rootRotation_signed_projected_conjugation IG IT IK a i
    j hj hja θ hθ hθi ha α φ hφ r hr m hmθ hmT
  rcases h with h | h
  · exact Or.inl fun t ↦ hi (by simpa only [map_mul] using h t)
  · exact Or.inr fun t ↦ hi (by simpa only [map_mul] using h t)

end Langlands.RealCoveringGroups
