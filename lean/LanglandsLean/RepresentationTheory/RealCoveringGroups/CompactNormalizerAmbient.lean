import LanglandsLean.RepresentationTheory.RealCoveringGroups.FundamentalCartanNormalizer
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactCartanPullback
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CoveredFixedCartan

/-!
# Ambient Cartan preservation by the original compact normalizer

Home node: unitary_shimura.compact_normalizer_ambient_cartan.
The original compact projection differential intertwines the actual
adjoint actions. Its proved fixed range identifies the compact part
of the ambient Cartan with the image of its original inverse image.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false

open LieAlgebra LieModule
open scoped Manifold ContDiff TensorProduct

namespace Langlands.RealCoveringGroups

/-- Invariance of the complexification of a real Lie subalgebra implies
invariance of the original real Lie subalgebra under the original automorphism.

Blueprint: unitary_shimura.compact_normalizer_ambient_cartan
-/
theorem map_real_eq_of_complexified_map_eq
    {U : Type*} [LieRing U] [LieAlgebra ℝ U] [FiniteDimensional ℝ U]
    (a : LieSubalgebra ℝ U) (c : U ≃ₗ⁅ℝ⁆ U)
    (hmap : (complexifiedLieSubalgebra a).map (complexificationLieEquiv c).toLieHom =
      complexifiedLieSubalgebra a) : a.map c.toLieHom = a := by
  have hle : a.map c.toLieHom ≤ a := by
    rintro _ ⟨x, hx, rfl⟩
    have hxC : (1 : ℂ) ⊗ₜ[ℝ] x ∈ complexifiedLieSubalgebra a := by
      apply (mem_complexifiedLieSubalgebra_iff a _).mpr
      simpa only [complexificationPart_tmul, show Complex.reLm 1 = (1 : ℝ) from rfl,
        show Complex.imLm 1 = (0 : ℝ) from rfl, one_smul, zero_smul] using
          (show x ∈ a ∧ (0 : U) ∈ a from ⟨hx, a.zero_mem⟩)
    have hy : complexificationLieEquiv c ((1 : ℂ) ⊗ₜ[ℝ] x) ∈
        complexifiedLieSubalgebra a := hmap ▸
      (show complexificationLieEquiv c ((1 : ℂ) ⊗ₜ[ℝ] x) ∈
        (complexifiedLieSubalgebra a).map (complexificationLieEquiv c).toLieHom from
          ⟨_, hxC, rfl⟩)
    rw [complexificationLieEquiv_tmul] at hy
    have h := ((mem_complexifiedLieSubalgebra_iff a _).mp hy).1
    change c x ∈ a
    simpa only [complexificationPart_tmul, show Complex.reLm 1 = (1 : ℝ) from rfl,
      one_smul] using h
  apply LieSubalgebra.toSubmodule_injective
  change a.toSubmodule.map c.toLinearMap = a.toSubmodule
  exact Submodule.eq_of_le_of_finrank_le hle
    (LinearEquiv.finrank_map_eq c.toLinearEquiv a.toSubmodule).ge

local instance compactNormalizerAmbientRegularity : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

variable {EG HG G E EK HK : Type*}
  [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG]
  [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG} [IG.Boundaryless]
  [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G] [T2Space G]
  [Group E] [TopologicalSpace E] [T2Space E]
  [NormedAddCommGroup EK] [NormedSpace ℝ EK] [FiniteDimensional ℝ EK]
  [TopologicalSpace HK] {IK : ModelWithCorners ℝ EK HK} [IK.Boundaryless]

local instance compactNormalizerAmbientCompleteSource : CompleteSpace EK :=
  FiniteDimensional.complete ℝ EK
local instance compactNormalizerAmbientCompleteTarget : CompleteSpace EG :=
  FiniteDimensional.complete ℝ EG
local instance compactNormalizerAmbientTargetFinite :
    FiniteDimensional ℝ (GroupLieAlgebra IG G) := by
  change FiniteDimensional ℝ EG
  infer_instance

/-- Normalization of the original inverse-image compact Cartan implies
normalization of the ambient fundamental Cartan by the original projection.
Its actual complex adjoint action commutes with the Cartan involution.

Blueprint: unitary_shimura.compact_normalizer_ambient_cartan
-/
theorem ambientCartan_preserved_of_preimage_compactCartan_normalizes
    [LieAlgebra.IsSemisimple ℝ (GroupLieAlgebra IG G)]
    (θ : MulAut G) (C : RealCoveringGroup.AlgebraicDoubleCover G E)
    [ChartedSpace HK (C.preimage (cartanFixedSubgroup θ))]
    [LieGroup IK ∞ (C.preimage (cartanFixedSubgroup θ))]
    (hθ : ContMDiff IG IG ∞ θ) (hθi : ContMDiff IG IG ∞ θ.symm)
    (hCartan : IsCartanInvolution (mulAutDifferential θ hθ hθi))
    (hp : IsCoveringMap (C.proj : E → G))
    (hi : ContMDiff IK IG ∞ (C.proj.comp (C.preimage (cartanFixedSubgroup θ)).subtype))
    (b : LieSubalgebra ℝ (GroupLieAlgebra IG G)) [b.IsCartanSubalgebra]
    (hcent : ∀ x : fixedLieSubalgebra (mulAutDifferential θ hθ hθi),
      (∀ y ∈ b ⊓ fixedLieSubalgebra (mulAutDifferential θ hθ hθi),
        ⁅(x : GroupLieAlgebra IG G), y⁆ = 0) ↔ (x : GroupLieAlgebra IG G) ∈ b)
    (k : C.preimage (cartanFixedSubgroup θ)) :
    let f := C.proj.comp (C.preimage (cartanFixedSubgroup θ)).subtype
    let d := LieGroups.homLieHom f hi
    let a := b.comap d
    let c := LieGroups.lieAdjointEquiv (I := IG) (f k)
    let cC := complexificationLieEquiv c
    let θC := complexificationLieEquiv (mulAutDifferential θ hθ hθi)
    (complexifiedLieSubalgebra a).map
      (complexificationLieEquiv (LieGroups.lieAdjointEquiv (I := IK) k)).toLieHom =
        complexifiedLieSubalgebra a →
    b.map c.toLieHom = b ∧
      (complexifiedLieSubalgebra b).map cC.toLieHom = complexifiedLieSubalgebra b ∧
      ∀ z, θC (cC z) = cC (θC z) := by
  intro f d a c cC θC hmap
  let U := GroupLieAlgebra IK (C.preimage (cartanFixedSubgroup θ))
  let : FiniteDimensional ℝ U := inferInstanceAs (FiniteDimensional ℝ EK)
  let s := LieGroups.lieAdjointEquiv (I := IK) k
  let ϑ := mulAutDifferential θ hθ hθi
  let t := b ⊓ fixedLieSubalgebra ϑ
  have hr : LinearMap.range d.toLinearMap = (fixedLieSubalgebra ϑ).toSubmodule :=
    range_mfderiv_preimage_cartanFixedSubgroup θ C hθ hθi hp hi
  have hfixed (x : U) : d x ∈ fixedLieSubalgebra ϑ := by
    change d x ∈ (fixedLieSubalgebra ϑ).toSubmodule
    rw [← hr]
    exact ⟨x, rfl⟩
  have hsa : a.map s.toLieHom = a := map_real_eq_of_complexified_map_eq a s hmap
  have ht : t.map c.toLieHom ≤ t := by
    rintro _ ⟨y, hy, rfl⟩
    have hyr : y ∈ LinearMap.range d.toLinearMap := by rw [hr]; exact hy.2
    obtain ⟨x, hx⟩ := hyr
    change d x = y at hx
    have hxa : x ∈ a := by change d x ∈ b; rw [hx]; exact hy.1
    have hxs : s x ∈ a := hsa ▸ (show s x ∈ a.map s.toLieHom from ⟨x, hxa, rfl⟩)
    have he : d (s x) = c y := by
      have h := LieGroups.homLieDifferential_adjoint f hi k x
      change d (s x) = c (d x) at h
      rwa [hx] at h
    change c y ∈ b ∧ c y ∈ fixedLieSubalgebra ϑ
    constructor
    · change d (s x) ∈ b at hxs
      simpa only [he] using hxs
    · simpa only [he] using hfixed (s x)
  have htmap : t.map c.toLieHom = t := by
    apply LieSubalgebra.toSubmodule_injective
    change t.toSubmodule.map c.toLinearMap = t.toSubmodule
    exact Submodule.eq_of_le_of_finrank_le ht
      (LinearEquiv.finrank_map_eq c.toLinearEquiv t.toSubmodule).ge
  have hb : b.map c.toLieHom = b :=
    map_fundamentalCartan_eq_of_map_fixedPart_eq ϑ hCartan b hcent c htmap
  refine ⟨hb, ?_, ?_⟩
  · rw [← complexifiedLieSubalgebra_map_lieEquiv b c, hb]
  · have hk : θ (f k) = f k := (mem_cartanFixedSubgroup θ (f k)).mp k.property
    have hc (x : GroupLieAlgebra IG G) : ϑ (c x) = c (ϑ x) := by
      have h := LieGroups.homLieDifferential_adjoint θ.toMonoidHom hθ (f k) x
      change ϑ (c x) = LieGroups.lieAdjoint (I := IG) (θ (f k)) (ϑ x) at h
      rw [hk] at h
      exact h
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul z x =>
      change complexificationLieEquiv ϑ (complexificationLieEquiv c (z ⊗ₜ[ℝ] x)) =
        complexificationLieEquiv c (complexificationLieEquiv ϑ (z ⊗ₜ[ℝ] x))
      simp only [complexificationLieEquiv_tmul, hc]
    | add z w hz hw => simp only [map_add, hz, hw]

end Langlands.RealCoveringGroups
