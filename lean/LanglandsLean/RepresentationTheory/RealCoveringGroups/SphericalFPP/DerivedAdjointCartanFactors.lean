import LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.ComplexifiedDerivedAdjoint
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalSimpleRootParameterCoordinates
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalCartanRootKernelRotation
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalRankOneAdjointRotation
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SphericalFPP.OriginalDerivedCartanOrbit
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SphericalFPP.OriginalMultiplicityIntegral
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SphericalFPP.OriginalCartanIntegral
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SphericalFPP.FiniteCartanReflectionFactors
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SphericalFPP.OriginalCartanCoordinates

/-! # The derived adjoint representation on the Cartan -/

noncomputable section

open LieAlgebra LieModule Representation Langlands.RootData Module Matrix
open scoped ContDiff Manifold TensorProduct

namespace Langlands.RealCoveringGroups

set_option quotPrecheck false

local instance : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

variable {EG HG EK HK G R : Type*}
  [NormedAddCommGroup EG] [NormedSpace ℝ EG] [CompleteSpace EG]
  [FiniteDimensional ℝ EG] [TopologicalSpace HG]
  (IG : ModelWithCorners ℝ EG HG)
  [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G]
  [BoundarylessManifold IG G] [T2Space G]
  [NormedAddCommGroup EK] [NormedSpace ℝ EK] [TopologicalSpace HK]
  (K : Subgroup G) (IK : ModelWithCorners ℝ EK HK)
  [ChartedSpace HK K] [LieGroup IK ∞ K] [CompactSpace K]
  [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]
  (R₀ : G →* Rˣ) (hR : ContMDiff IG 𝓘(ℝ, R) ∞ R₀) (hRi : Function.Injective R₀)
  [HasCentralRadical ℝ (GroupLieAlgebra IG G)]
  (a : LieSubalgebra ℝ (GroupLieAlgebra IG G))
  [a.IsCartanSubalgebra] [IsTriangularizable ℝ a (GroupLieAlgebra IG G)]

local instance originalDerivedCartanRankOneTangentFinite :
    FiniteDimensional ℝ (GroupLieAlgebra IG G) :=
  inferInstanceAs (FiniteDimensional ℝ EG)

local notation "D" => derivedSeries ℝ (GroupLieAlgebra IG G) 1
local notation "aD" => a.comap (D).incl
local notation "ρ" => complexifiedDerivedAdjoint (I := IG) K.subtype

local instance : (aD).IsCartanSubalgebra := isCartanSubalgebra_comap_derivedSeries a
local instance : IsTriangularizable ℝ aD D := isTriangularizable_comap_ideal a D
local instance : IsKilling ℝ D := isKilling_derivedSeries
local notation "hD" => complexifiedLieSubalgebra aD
local instance : (hD).IsCartanSubalgebra := isCartanSubalgebra_complexifiedLieSubalgebra aD
local instance : IsKilling ℂ (ℂ ⊗[ℝ] D) := isKilling_complexification

include hR hRi

section RankOne

variable
    (θ : MulAut G) (hs : ContMDiff IG IG ∞ θ) (hsi : ContMDiff IG IG ∞ θ.symm)
    (ha : ∀ X : a, mulAutDifferential θ hs hsi (X : GroupLieAlgebra IG G) =
      -(X : GroupLieAlgebra IG G))
    (α : a.root) (β : (a.comap (derivedSeries ℝ (GroupLieAlgebra IG G) 1).incl).root)
    (hβ : ∀ X : a.comap (derivedSeries ℝ (GroupLieAlgebra IG G) 1).incl,
      β.1 X = α.1 ⟨X.1.1, X.2⟩)
    (φ : SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ GroupLieAlgebra IG G)
    (hφ : IsNormalizedRootHom (IC := IK) a K.subtype θ hs hsi α φ)
    (r : ℝ → K) (hr : IsNormalizedRootRotation (IG := IG) (IK := IK) K.subtype φ r)
    (Φ : RealCoveringGroup.RealSL 2 →* G)
    (hΦ : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) IG ∞ Φ)
    (hdΦ : ∀ X : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ × ℝ) (RealCoveringGroup.RealSL 2),
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) IG Φ 1 X = φ (sl2TangentLieEquiv X))
    (S : Subgroup G)
    (Q : ℂ → Module.End ℂ
      (Representation.IntertwiningMap ((complexifiedDerivedAdjoint (I := IG) K.subtype).comp
        (S.subgroupOf K).subtype)
        (Representation.trivial ℂ (S.subgroupOf K) ℂ)))
    (hQ : IsNormalizedRankOneMultiplicityFamily (S.subgroupOf K) r
      (complexifiedDerivedAdjoint (I := IG) K.subtype)
      (Representation.trivial ℂ K ℂ) 0 Q)

include ha hβ hφ hr hΦ hdΦ hQ

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2300000 in
/-- On an actual real derived Cartan vector, the original normalized
rank-one family gives its canonical reflection factor. -/
theorem original_derived_cartan_rankOne
    (H : aD)
    (f g : CompactMultiplicity S K (Representation.trivial ℂ ↥(S ⊓ K) ℂ) ρ)
    (hf : ∀ X, f X = killingForm ℂ (ℂ ⊗[ℝ] D) ((1 : ℂ) ⊗ₜ[ℝ] (H : D)) X)
    (hg : ∀ X, g X = killingForm ℂ (ℂ ⊗[ℝ] D)
      ((1 : ℂ) ⊗ₜ[ℝ] (((IsKilling.rootSystem aD).coreflection β) H : D)) X) :
    let e := compactMultiplicitySubgroupOfEquiv S K ρ
    ∀ (s : ℝ), 0 < s → e.symm (Q (s : ℂ) (e f)) =
      (1 + (s : ℂ))⁻¹ • (f + (s : ℂ) • g) := by
  intro e
  let c : ℝ := α.1 ⟨H.1.1, H.2⟩ / 2
  let H₀ : D := (H : D) - c • sl2HomDerived φ sl2H
  let H₁ : D := c • sl2HomDerived φ sl2H
  let Y : D := c • (sl2HomDerived φ sl2E + sl2HomDerived φ sl2F)
  have hdiag : sl2HomDerived φ sl2H = (IsKilling.coroot β.1 : D) :=
    Subtype.ext (ambientRootHom_H_eq_derived_coroot a (mulAutDifferential θ hs hsi) ha
      α β hβ φ hφ.2.1 hφ.2.2.2.1 hφ.2.2.2.2.2)
  have href : H₀ - H₁ = (((IsKilling.rootSystem aD).coreflection β) H : D) := by
    dsimp only [H₀, H₁]
    rw [hdiag]
    change (H : D) - c • (IsKilling.coroot β.1 : D) - c • (IsKilling.coroot β.1 : D) =
      (H : D) - β.1 H • (IsKilling.coroot β.1 : D)
    rw [hβ]
    dsimp only [c]
    module
  have horbit (t : ℝ) :
      derivedLieEquiv (LieGroups.lieAdjointEquiv (I := IG) (K.subtype (r (-t)))) (H₀ + H₁) =
        H₀ + Real.cos (2 * t) • H₁ + Real.sin (2 * t) • Y := by
    have htwo : α.1 ⟨φ sl2H, hφ.2.2.1⟩ = 2 :=
      original_normalized_root_cartan_pairing_two a (mulAutDifferential θ hs hsi) ha α φ
        hφ.2.1 hφ.2.2.1 hφ.2.2.2.1 hφ.2.2.2.2.2
    let Ha : a := ⟨H.1.1, H.2⟩
    let H₀a : a := Ha - c • (⟨φ sl2H, hφ.2.2.1⟩ : a)
    have hkernel : α.1 H₀a = 0 := by
      change (α.1 : a →ₗ[ℝ] ℝ)
        (Ha - c • (⟨φ sl2H, hφ.2.2.1⟩ : a)) = 0
      rw [map_sub, map_smul]
      simp only [Weight.toLinear_apply, smul_eq_mul]
      rw [htwo]
      dsimp only [c, Ha]
      ring
    have hfix := projected_rootRotation_fixes_cartan_root_kernel IG IK K.subtype hφ.1 R₀ hR hRi
      a (mulAutDifferential θ hs hsi) ha (α.1 : a →ₗ[ℝ] ℝ) φ
      hφ.2.2.2.1 hφ.2.2.2.2.2 r hr H₀a hkernel (-t)
    have hfix₀ : LieGroups.lieAdjoint (I := IG) (K.subtype (r (-t))) (H₀ : GroupLieAlgebra IG G) =
        (H₀ : GroupLieAlgebra IG G) := hfix
    have hcor : LieGroups.lieAdjoint (I := IG) (K.subtype (r (-t))) (φ sl2H) =
        Real.cos (2 * t) • φ sl2H + Real.sin (2 * t) • (φ sl2E + φ sl2F) := by
      have h := (original_rootRotation_lieAdjoint_cartan_and_upper IG IK K.subtype hφ.1 φ r hr
        Φ hΦ hdΦ (-t)).1
      rw [show 2 * -t = -(2 * t) by ring, Real.cos_neg, Real.sin_neg,
        normalizedRootGenerator_eq] at h
      rw [h]
      module
    apply Subtype.ext
    change LieGroups.lieAdjoint (I := IG) (K.subtype (r (-t)))
      ((H₀ : GroupLieAlgebra IG G) + c • φ sl2H) =
      (H₀ : GroupLieAlgebra IG G) + Real.cos (2 * t) • (c • φ sl2H) +
        Real.sin (2 * t) • (c • (φ sl2E + φ sl2F))
    rw [map_add, map_smul, hfix₀, hcor]
    module
  have hcomplex (t : ℝ) : ρ (r (-t)) ((1 : ℂ) ⊗ₜ[ℝ] H₀ + (1 : ℂ) ⊗ₜ[ℝ] H₁) =
      (1 : ℂ) ⊗ₜ[ℝ] H₀ + (Real.cos (2 * t) : ℂ) • ((1 : ℂ) ⊗ₜ[ℝ] H₁) +
        (Real.sin (2 * t) : ℂ) • ((1 : ℂ) ⊗ₜ[ℝ] Y) := by
    rw [← TensorProduct.tmul_add, complexifiedDerivedAdjoint_tmul, horbit]
    simp only [TensorProduct.tmul_add, TensorProduct.tmul_smul]
    rw [← IsScalarTower.algebraMap_smul ℂ (Real.cos (2 * t)),
      ← IsScalarTower.algebraMap_smul ℂ (Real.sin (2 * t))]
    rfl
  have hsum : (1 : ℂ) ⊗ₜ[ℝ] H₀ + (1 : ℂ) ⊗ₜ[ℝ] H₁ =
      (1 : ℂ) ⊗ₜ[ℝ] (H : D) := by rw [← TensorProduct.tmul_add, show H₀ + H₁ = (H : D) from sub_add_cancel _ _]
  have hdiff : (1 : ℂ) ⊗ₜ[ℝ] H₀ - (1 : ℂ) ⊗ₜ[ℝ] H₁ =
      (1 : ℂ) ⊗ₜ[ℝ] (((IsKilling.rootSystem aD).coreflection β) H : D) := by
    rw [← TensorProduct.tmul_sub, href]
  have hfe : ∀ X, e f X = killingForm ℂ (ℂ ⊗[ℝ] D)
      ((1 : ℂ) ⊗ₜ[ℝ] H₀ + (1 : ℂ) ⊗ₜ[ℝ] H₁) X := by
    intro X
    rw [hsum]
    exact hf X
  have hge : ∀ X, e g X = killingForm ℂ (ℂ ⊗[ℝ] D)
      ((1 : ℂ) ⊗ₜ[ℝ] H₀ - (1 : ℂ) ⊗ₜ[ℝ] H₁) X := by
    intro X
    rw [hdiff]
    exact hg X
  intro s hs₀
  have h := original_cartan_rankOne_factor_of_rotation_integral ρ
    (complexifiedDerivedAdjoint_map_lie K.subtype) (S.subgroupOf K) r hr.2.1 hr.2.2.1 Q hQ
    ((1 : ℂ) ⊗ₜ[ℝ] H₀) ((1 : ℂ) ⊗ₜ[ℝ] H₁) ((1 : ℂ) ⊗ₜ[ℝ] Y)
    hcomplex (e f) (e g) hfe hge hs₀
  apply IntertwiningMap.ext
  apply LinearMap.ext
  intro X
  exact congrArg (fun l ↦ l X) h

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2300000 in
/-- The original normalized integral acts on the entire complexified
derived Cartan by its canonical normalized reflection. The real comparison
is supplied by the actual root rotation and then extended complex linearly. -/
theorem original_derived_cartan_rankOne_on_complex_cartan
    (γ : (hD).root)
    (hval : ∀ (X : aD) (Z : hD), (Z : ℂ ⊗[ℝ] D) = 1 ⊗ₜ[ℝ] (X : D) →
      γ.1 Z = (β.1 X : ℂ))
    (hcoroot : ((IsKilling.coroot γ.1 : hD) : ℂ ⊗[ℝ] D) =
      (1 : ℂ) ⊗ₜ[ℝ] ((IsKilling.coroot β.1 : aD) : D))
    (J : hD →ₗ[ℂ] CompactMultiplicity S K (Representation.trivial ℂ ↥(S ⊓ K) ℂ) ρ)
    (hJ : ∀ Z X, J Z X = killingForm ℂ (ℂ ⊗[ℝ] D) (Z : ℂ ⊗[ℝ] D) X)
    {s : ℝ} (hs₀ : 0 < s) :
    let e := compactMultiplicitySubgroupOfEquiv S K ρ
    ∀ Z, e.symm (Q (s : ℂ) (e (J Z))) =
      J (normalizedWeylFactor ((IsKilling.rootSystem hD).coreflection γ).toLinearMap
        (s : ℂ) Z) := by
  intro e
  apply cartan_operator_factor_of_real_cartan aD J (e.symm.conj (Q (s : ℂ)))
    ((IsKilling.rootSystem hD).coreflection γ).toLinearMap (s : ℂ)
  intro H hH
  let HC : hD := ⟨(1 : ℂ) ⊗ₜ[ℝ] (H : D), hH⟩
  let RC := (IsKilling.rootSystem hD).coreflection γ
  have href := complexifiedCartan_coreflection_one_tmul aD β γ hval hcoroot H hH
  have hf := hJ HC
  have hg : ∀ X, J (RC HC) X = killingForm ℂ (ℂ ⊗[ℝ] D)
      ((1 : ℂ) ⊗ₜ[ℝ] (((IsKilling.rootSystem aD).coreflection β) H : D)) X := by
    intro X
    rw [hJ]
    change killingForm ℂ (ℂ ⊗[ℝ] D)
      (((IsKilling.rootSystem hD).coreflection γ) ⟨_, hH⟩ : ℂ ⊗[ℝ] D) X = _
    rw [href]
  have hreal := (original_derived_cartan_rankOne
    (IG := IG) (K := K) (IK := IK) (R₀ := R₀) (hR := hR) (hRi := hRi) (a := a)
    θ hs hsi ha α β hβ φ hφ r hr Φ hΦ hdΦ S Q hQ H (J HC) (J (RC HC)) hf hg) s hs₀
  change e.symm (Q (s : ℂ) (e (J HC))) =
    J (normalizedWeylFactor RC.toLinearMap (s : ℂ) HC)
  calc
    _ = (1 + (s : ℂ))⁻¹ • (J HC + (s : ℂ) • J (RC HC)) := hreal
    _ = _ := by simp [normalizedWeylFactor]

end RankOne

local notation "CM[" B "]" => CompactMultiplicity B K (Representation.trivial ℂ ↥(B ⊓ K) ℂ) ρ

set_option backward.isDefEq.respectTransparency false in
set_option cleanup.letToHave false in
set_option maxHeartbeats 600000 in
/-- The Cartan embedding places each original rank-one integral in its
normalized reflection coordinates on the complexified derived Cartan. -/
theorem exists_derived_adjoint_cartan_factors
    {Index : Type*} (B : Subgroup G)
    (hfix : ∀ m : ↥(B ⊓ K), ∀ Z : hD,
      ρ (Subgroup.inclusion (inf_le_right : B ⊓ K ≤ K) m) (Z : ℂ ⊗[ℝ] D) =
        (Z : ℂ ⊗[ℝ] D))
    (c : InnerProductSpace.Core ℂ CM[B])
    (θ : MulAut G) (hs : ContMDiff IG IG ∞ θ) (hsi : ContMDiff IG IG ∞ θ.symm)
    (ha : ∀ X : a, mulAutDifferential θ hs hsi (X : GroupLieAlgebra IG G) =
      -(X : GroupLieAlgebra IG G))
    (α : Index → a.root) (β : Index → (aD).root)
    (hβ : ∀ i (X : aD), (β i).1 X = (α i).1 ⟨X.1.1, X.2⟩)
    (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ GroupLieAlgebra IG G)
    (hφ : ∀ k, IsNormalizedRootHom (IC := IK) a K.subtype θ hs hsi k (φ k))
    (r : a.root → ℝ → K)
    (hr : ∀ k, IsNormalizedRootRotation (IG := IG) (IK := IK) K.subtype (φ k) (r k))
    (Φ : a.root → RealCoveringGroup.RealSL 2 →* G)
    (hΦ : ∀ k, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) IG ∞ (Φ k))
    (hdΦ : ∀ k (X : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ × ℝ) (RealCoveringGroup.RealSL 2)),
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) IG (Φ k) 1 X = φ k (sl2TangentLieEquiv X))
    (Q : Index → ℂ → Module.End ℂ
      (Representation.IntertwiningMap ((ρ).comp (B.subgroupOf K).subtype)
        (Representation.trivial ℂ (B.subgroupOf K) ℂ)))
    (hQ : ∀ i, IsNormalizedRankOneMultiplicityFamily (B.subgroupOf K) (r (α i)) ρ
      (Representation.trivial ℂ K ℂ) 0 (Q i))
    (P : RootPairing (aD).root ℝ (Dual ℝ aD) aD)
    (hP : P = IsKilling.rootSystem aD) :
    let e := compactMultiplicitySubgroupOfEquiv B K ρ
    HasFiniteCartanReflectionFactors P c β (fun i z ↦ e.symm.conj (Q i z)) := by
  classical
  subst P
  intro e
  have coordinates := exists_original_cartan_coordinates (G := G) (L := D) B K aD ρ
    (complexifiedDerivedAdjoint_map_lie (I := IG) K.subtype) hfix c
  obtain ⟨f, C, o, σ, j, J, hvalue, hcoroot, _, hC, hJ, hJi, hji, hw, hmetric, hnorm⟩ :=
    coordinates
  refine ⟨Module.finrank ℂ hD, σ, j, J, hJi, hji, hw, hmetric, ?_⟩
  intro i s hs₀ x
  let γ := f (β i)
  have hγval := hvalue (β i)
  have hγcoroot := hcoroot (β i)
  have hv := original_derived_cartan_rankOne_on_complex_cartan
    (IG := IG) (K := K) (IK := IK) (a := a) (R₀ := R₀) (hR := hR) (hRi := hRi)
    θ hs hsi ha (α i) (β i) (hβ i) (φ (α i)) (hφ (α i)) (r (α i)) (hr (α i))
    (Φ (α i)) (hΦ (α i)) (hdΦ (α i)) B (Q i) (hQ i)
    γ hγval hγcoroot C hC hs₀ (o x)
  have hf := hnorm (β i) (s : ℂ) x
  rw [LinearMap.toMatrix'_mulVec] at hf
  exact (congrArg (e.symm.conj (Q i (s : ℂ))) (LinearMap.congr_fun hJ x)).trans
    (hv.trans hf.symm)

end Langlands.RealCoveringGroups
