import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeCCoordinateReflections
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeCPrescribedWeylReflection
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeCMetaplecticPetiteTable
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeCPrescribedRootRotations
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeCCompactRootDeterminant
import LanglandsLean.RepresentationTheory.RealCoveringGroups.EndpointPeriods
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeCDiagonalRecovery
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeCOriginalGraphCartan

/-! # The genuine petite table for the original metaplectic group -/

noncomputable section

namespace Langlands.RealCoveringGroups

section

open Matrix LieAlgebra LieModule Module RootPairing
open scoped Matrix Matrix.Norms.Operator Manifold ContDiff

variable {EG HG G EK HK K : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  [CompleteSpace EG] [FiniteDimensional ℝ EG] [TopologicalSpace HG]
  {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G]
  [BoundarylessManifold IG G] [T2Space G]
  [NormedAddCommGroup EK] [NormedSpace ℝ EK] [TopologicalSpace HK]
  {IK : ModelWithCorners ℝ EK HK}
  [Group K] [TopologicalSpace K] [ChartedSpace HK K] [LieGroup IK ∞ K] [CompactSpace K]

local notation "𝔤" => GroupLieAlgebra IG G

attribute [local instance] finiteDimensionalGroupLieAlgebra

variable {n : ℕ}
local notation "J" => Fin (n + 1)
local notation "R" => Matrix (J ⊕ J) (J ⊕ J) ℝ
local notation "Sp" => (Matrix.symplecticGroup J ℝ : Type _)
local notation "𝔰𝔭" => LieAlgebra.Symplectic.sp J ℝ
local notation "KC" => symplecticOrthogonalSubgroup J
local notation "A" => symplecticDiagonalMatrixSubgroup J
local notation "N" => (KC ⊓ Subgroup.normalizer (A : Set Sp) : Subgroup Sp)
local notation "W" => ↥N ⧸ Subgroup.subgroupOf A N
local notation "iN" => Subgroup.inclusion (inf_le_left : N ≤ KC)

attribute [local instance] LieRing.ofAssociativeRing

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- The type C identification for the prescribed quarter turns also
identifies the simple reflections of the coordinate base. -/
theorem exists_typeC_based_weyl_of_prescribedQuarter
    (b : K →* G) (d : 𝔤 ≃ₗ⁅ℝ⁆ 𝔰𝔭)
    (a : LieSubalgebra ℝ 𝔤) [a.IsCartanSubalgebra] [IsKilling ℝ 𝔤]
    [IsTriangularizable ℝ a 𝔤]
    (hdiag : ∀ X : 𝔤, X ∈ a ↔ (d X : R).IsDiag)
    (θ : MulAut G) (hθ : ContMDiff IG IG ∞ θ) (hθi : ContMDiff IG IG ∞ θ.symm)
    (hneg : ∀ H : a, mulAutDifferential θ hθ hθi (H : 𝔤) = -(H : 𝔤))
    (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ 𝔤)
    (hφ : ∀ α, IsNormalizedRootHom (IG := IG) (IC := IK) a b θ hθ hθi α (φ α))
    (η : a.root → ℝ → KC) (hη : ∀ α t,
      (η α t).val.val = NormedSpace.exp (t • (d (normalizedRootGenerator (φ α)) : R))) :
    let Q := IsKilling.rootSystem a
    ∃ (Δ : Q.Base) (s : Δ.support ≃ J) (q : SignedPermutation J ≃* Q.weylGroup) (v : a.root → N),
      IsEmpty Q.EmbeddedG2 ∧
      (∀ i j, Δ.cartanMatrix i j = CartanMatrix.C (n + 1) (s i) (s j)) ∧
      (∀ i : Δ.support, q (typeBStandardSimpleReflection n (s i)) = weylGroup.ofIdx Q i) ∧
      (∀ α, iN (v α) = η α (Real.pi / 2)) ∧
      (∀ α, q (typeCCompactWeylEquiv (QuotientGroup.mk (v α))) = weylGroup.ofIdx Q α) := by
  let Q := IsKilling.rootSystem a
  obtain ⟨hG₂, Δ, s, hcart, hcoord⟩ := exists_based_typeC_coordinates_of_symplecticLieEquiv a d hdiag
  obtain ⟨u, hroots, v, hu, hv, hw⟩ :=
    exists_typeC_prescribedQuarter_weylEquiv_of_matrix_exponential b d a hdiag θ hθ hθi hneg φ hφ η hη
  let q := signedPermutationWeylEquiv_of_rootSetC Q u hroots
  have hroot (i : Δ.support) : Q.root i =
      if ((s i : J) : ℕ) + 1 < n + 1 then u (s i) - u (Order.succ (s i))
      else u (s i) + u (s i) := by
    apply LinearMap.ext
    intro X
    split_ifs with hi
    · simpa only [Q, if_pos hi, LinearMap.sub_apply, hu, IsKilling.rootSystem_root_apply,
        Weight.toLinear_apply] using hcoord i X
    · simpa only [Q, if_neg hi, LinearMap.add_apply, hu, IsKilling.rootSystem_root_apply,
        Weight.toLinear_apply] using hcoord i X
  exact ⟨Δ, s, q, v, hG₂, hcart,
    typeC_signedCoordinates_preserve_simple_reflections Q u hroots Δ s hroot, hv, hw⟩

end

section

open RootPairing Representation RealCoveringGroup Matrix
open scoped ContDiff Manifold MonoidAlgebra TensorProduct Matrix.Norms.Operator

variable {n : ℕ} {E V H : Type*} [Group E] [TopologicalSpace E] [T2Space E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] [FiniteDimensional ℝ V]
  [TopologicalSpace H] {I : ModelWithCorners ℝ V H} [I.Boundaryless]

local notation "J" => Fin (n + 1)
local notation "A" => symplecticDiagonalMatrixSubgroup J
local notation "K" => symplecticOrthogonalSubgroup J
variable (D : AlgebraicDoubleCover (Matrix.symplecticGroup (Fin (n + 1)) ℝ) E)
local notation "Kc" => Subgroup.comap D.proj K

variable [ChartedSpace H ↥(Subgroup.comap D.proj (symplecticOrthogonalSubgroup (Fin (n + 1))))]
  [LieGroup I ∞ ↥(Subgroup.comap D.proj (symplecticOrthogonalSubgroup (Fin (n + 1))))]
  [CompactSpace ↥(Subgroup.comap D.proj (symplecticOrthogonalSubgroup (Fin (n + 1))))]
  {R : Type*}

private local instance (X : Type*) [AddCommGroup X] [Module ℂ X] : Module ℝ X :=
  Module.restrictScalars ℝ ℂ X
private local instance (X : Type*) [AddCommGroup X] [Module ℂ X] : IsScalarTower ℝ ℂ X :=
  IsScalarTower.restrictScalars ℝ ℂ X

/-- A determinant half-character has level at most one half along a
family of lifts of normalized symplectic root rotations. -/
theorem typeC_halfDeterminant_pseudospherical_level
    {HK : Type*} [TopologicalSpace HK] {V₀ : Type*}
    [NormedAddCommGroup V₀] [NormedSpace ℝ V₀]
    {I₀ : ModelWithCorners ℝ V₀ HK}
    [ChartedSpace HK K] [LieGroup I₀ ∞ K]
    (p : Kc →* K) (hp : ContMDiff I I₀ ∞ p)
    (κ : Kc →* ℂˣ) (hκ : Continuous κ) (ε : Bool)
    (hsq : ∀ g, (κ g : ℂ) ^ 2 =
      if ε then (symplecticCompactDeterminant J (p g) : ℂ)
      else ((symplecticCompactDeterminant J (p g) : ℂ))⁻¹)
    (γ : R → ℝ → Kc) (hγ : ∀ r, ContMDiff 𝓘(ℝ, ℝ) I ∞ (γ r))
    (h₀ : ∀ r, γ r 0 = 1)
    (a : R → ℤ) (ha : ∀ r, a r = 0 ∨ a r = 1 ∨ a r = -1)
    (hdet : ∀ r t, (symplecticCompactDeterminant J (p (γ r t)) : ℂ) =
      Complex.exp (-(a r : ℂ) * Complex.I * (t : ℂ)))
    (hsm : IsSmoothFiniteRepresentation (I := I) inferInstance
      (scalarCharacterTwist κ (Representation.trivial ℂ Kc ℂ))) :
    HasRepresentationLevelAtMost inferInstance _ hsm
      (fun r ↦ rootCompactGenerator (γ r) (h₀ r)) (1 / 2) := by
  have h := (hasRepresentationLevelAtMost_halfDeterminant_iff p hp
    (inferInstance : Module.Finite ℂ ℂ) (Representation.trivial ℂ K ℂ)
    (trivialComplexRepresentation_smooth (I := I₀)) κ hκ hsm γ hγ h₀ a hdet ε hsq (1 / 2))
  apply h.mpr
  refine ⟨by positivity, fun r z hz ↦ ?_⟩
  have hz' := (trivialComplexRepresentation_level_zero (I := I₀)
    (fun r ↦ rootCompactGenerator (I := I₀) (p ∘ γ r) (by simp [h₀ r]))).2 r z hz
  have hz0 : z = 0 := norm_eq_zero.mp (le_antisymm hz' (norm_nonneg _))
  rcases ha r with hr | hr | hr <;> cases ε <;> simp [hz0, hr, norm_div]

end

section

open Matrix LieAlgebra LieModule Module RootPairing
open scoped Matrix Matrix.Norms.Operator Manifold ContDiff

variable {EG HG G EK HK K : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  [CompleteSpace EG] [FiniteDimensional ℝ EG] [TopologicalSpace HG]
  {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G]
  [BoundarylessManifold IG G] [T2Space G]
  [NormedAddCommGroup EK] [NormedSpace ℝ EK] [TopologicalSpace HK]
  {IK : ModelWithCorners ℝ EK HK}
  [Group K] [TopologicalSpace K] [ChartedSpace HK K] [LieGroup IK ∞ K] [CompactSpace K]

local notation "𝔤" => GroupLieAlgebra IG G

attribute [local instance] finiteDimensionalGroupLieAlgebra

variable {n : ℕ}
local notation "J" => Fin (n + 1)
local notation "R" => Matrix (J ⊕ J) (J ⊕ J) ℝ
local notation "Sp" => (Matrix.symplecticGroup J ℝ : Type _)
local notation "𝔰𝔭" => LieAlgebra.Symplectic.sp J ℝ
local notation "KC" => symplecticOrthogonalSubgroup J
attribute [local instance] LieRing.ofAssociativeRing

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1300000 in
/-- In the stated symplectic coordinates the compact determinant has
rotation exponent zero or one of the two signs. -/
theorem exists_typeC_rotation_determinantWeights_of_coordinates
    (b : K →* G) (d : 𝔤 ≃ₗ⁅ℝ⁆ 𝔰𝔭)
    (a : LieSubalgebra ℝ 𝔤) [a.IsCartanSubalgebra] [IsKilling ℝ 𝔤]
    [IsTriangularizable ℝ a 𝔤]
    (hdiag : ∀ X ∈ a, (d X : R).IsDiag)
    (θ : MulAut G) (hθ : ContMDiff IG IG ∞ θ) (hθi : ContMDiff IG IG ∞ θ.symm)
    (hneg : ∀ H : a, mulAutDifferential θ hθ hθi (H : 𝔤) = -(H : 𝔤))
    (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ 𝔤)
    (hφ : ∀ α, IsNormalizedRootHom (IG := IG) (IC := IK) a b θ hθ hθi α (φ α))
    (η : a.root → ℝ → KC) (hη : ∀ α t,
      (η α t).val.val = NormedSpace.exp (t • (d (normalizedRootGenerator (φ α)) : R))) :
    ∃ w : a.root → ℤ, (∀ α, w α = 0 ∨ w α = 1 ∨ w α = -1) ∧
      ∀ α t, (symplecticCompactDeterminant J (η α t) : ℂ) =
        Complex.exp (-(w α : ℂ) * Complex.I * (t : ℂ)) := by
  classical
  choose l r k hlr hk hJ using fun α ↦
    typeCNormalizedRootGenerator_eq_root_pair b d a hdiag θ hθ hθi hneg α (φ α) (hφ α)
  have hroot (α : a.root) (t : ℝ) : (η α t).val.val = NormedSpace.exp (t •
      (k α • symplecticMatrixRootVector (l α) (r α) -
        (k α)⁻¹ • symplecticMatrixRootVector (r α) (l α))) := by
    rw [hη, hJ]
  choose w hw hdet using fun α ↦ symplecticCompactDeterminant_of_normalizedRootRotation
    (l α) (r α) (hlr α) (η α) (k α) (hk α) (hroot α)
  refine ⟨w, ?_, hdet⟩
  intro α
  by_cases h : (l α).elim id id = (r α).elim id id
  · exact Or.inr (by simpa only [if_pos h] using hw α)
  · exact Or.inl (by simpa only [if_neg h] using hw α)

end

open _root_.AlgebraicGeometry CategoryTheory Scheme Opposite LieAlgebra LieModule Matrix RealCoveringGroup RootPairing
open Langlands.AlgebraicGeometry Langlands.ReductiveGroups Langlands.Tori
open scoped CategoryTheory.MonObj ContDiff Manifold TensorProduct Matrix.Norms.Operator

set_option quotPrecheck false

open scoped RealGroupPoints
attribute [local instance] originalCompactComponentsAlgClosure LieRing.ofAssociativeRing

local notation "R" => CommRingCat.of ℝ
local notation "S" => specOver ℝ ℝ
local notation "Model" Y:arg => (Fin (realPointsDimension (Over.left (Grp.X Y))) → ℝ)
local notation "Chart" Y:arg => 𝓘(ℝ, Model Y)

variable (G : Grp (Over (Spec R))) [IsAffine G.X.left] [Smooth G.X.hom]
  [GeometricallyConnected (G.X.left ↘ Spec R)]

local notation "Tangent" => GroupLieAlgebra (Chart G) (S ⟶ G.X)

attribute [local instance] finiteDimensionalGroupLieAlgebra

variable {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  [T2Space E] [ConnectedSpace E]
  (C : AlgebraicDoubleCover (S ⟶ G.X) E)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 12000000 in
set_option synthInstance.maxHeartbeats 250000 in
/-- Lemma 12.5 for the connected double cover of the real symplectic group,
using the split Cartan and compact root rotations attached to the prescribed
Borel. The resulting matrix coordinates preserve the original compact
subgroup, finite Cartan, and normalizer quotient.

This strengthened comparison retains the based Weyl isomorphism.
-/
theorem exists_original_typeC_metaplecticPetiteTable_and_basedWeyl_recovered
    (hp : IsCoveringMap (C.proj : E → (S ⟶ G.X))) : ∀
    (hG : IsSplitSimplyConnectedAlmostSimpleRealGroup G.X.left)
    (ϑ : G ⟶ G) (hϑ : ϑ ≫ ϑ = 𝟙 G)
    (θ : MulAut (S ⟶ G.X)) (hθ : ∀ x, θ x = x ≫ ϑ.hom.hom)
    (hc : @IsCompact (points ℝ G.X.left ℂ) (complexPointsTopology G.X.left)
      {z | z ≫ ϑ.hom.hom = points.map ℝ G.X.left Complex.conjAe.toAlgHom z})
    (B₀ : Subobject G) (hB : IsGeometricBorelSubgroup ℝ ℂ G B₀)
    (n : ℕ) (eSp : (S ⟶ G.X) ≃ₜ* Matrix.symplecticGroup (Fin (n + 1)) ℝ),
    let J := Fin (n + 1)
    let B := subgroupSchemePoints G B₀ S
    let A₀ := borelThetaIntersection θ B
    let K₀ := cartanFixedSubgroup θ
    let M₀ := compactCartanIntersection θ B
    let A := symplecticDiagonalMatrixSubgroup J
    let K := symplecticOrthogonalSubgroup J
    ∃ (eG : (S ⟶ G.X) ≃ₜ* Matrix.symplecticGroup J ℝ),
      (∀ x, x ∈ A₀ ↔ eG x ∈ A) ∧ (∀ x, x ∈ K₀ ↔ eG x ∈ K) ∧
      let D := symplecticCoverOfEquiv C eG.toMulEquiv
      ∃ (nA nK : ℕ) (cA : ChartedSpace (Fin nA → ℝ) A₀)
        (cK : ChartedSpace (Fin nK → ℝ) (C.preimage K₀)),
        let := cA
        let := cK
        let IA := 𝓘(ℝ, Fin nA → ℝ)
        let IK := 𝓘(ℝ, Fin nK → ℝ)
        ∃ (hLA : LieGroup IA ∞ A₀) (hLK : LieGroup IK ∞ (C.preimage K₀))
          (hcomp : CompactSpace (C.preimage K₀)),
          let := hLA
          let := hLK
          let := hcomp
          ∃ (a : LieSubalgebra ℝ Tangent) (ha : a.IsCartanSubalgebra)
            (hs : ContMDiff (Chart G) (Chart G) ∞ θ)
            (hi : ContMDiff (Chart G) (Chart G) ∞ θ.symm),
            let := ha
            ∃ (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ Tangent)
              (rot : a.root → ℝ → C.preimage K₀)
              (hR : IsNormalizedRootFamily (IG := Chart G) (IK := IK) (IA := IA)
                C B K₀ M₀ θ hs hi a φ rot),
              ∃ (mK : ℕ) (c' : ChartedSpace (Fin mK → ℝ) ↥(Subgroup.comap D.proj K)),
                let := c'
                let IC := 𝓘(ℝ, Fin mK → ℝ)
                ∃ (hL' : LieGroup IC ∞ ↥(Subgroup.comap D.proj K)),
                  let := hL'
                  ∃ (ek : ↥(C.preimage K₀) ≃* ↥(Subgroup.comap D.proj K))
                    (eℂ : (ℂ ⊗[ℝ] GroupLieAlgebra IC ↥(Subgroup.comap D.proj K)) ≃ₗ⁅ℂ⁆ Matrix J J ℂ)
                    (χ : Bool → (Subgroup.comap D.proj K →* ℂˣ)),
                    (∀ u : C.preimage K₀, (ek u : E) = u.val) ∧
                    ContMDiff IK IC ∞ ek ∧ ContMDiff IC IK ∞ ek.symm ∧
                    (∀ ε, Continuous (χ ε) ∧ χ ε (preimageCover D K).z = -1) ∧
                    (∀ ε u, (χ ε u : ℂ) ^ 2 =
                      if ε then (symplecticCompactDeterminant J ((D.proj.subgroupComap K) u) : ℂ)
                      else ((symplecticCompactDeterminant J ((D.proj.subgroupComap K) u) : ℂ))⁻¹) ∧
                    (∀ X : a, mulAutDifferential θ hs hi (X : Tangent) = -(X : Tangent)) ∧
                    (∀ α, rot α (4 * Real.pi) = 1) ∧
                    Finite (C.preimage M₀) ∧
                    (∀ ε,
                      let τ := scalarCharacterTwist (χ ε)
                        (Representation.trivial ℂ (D.preimage K) ℂ)
                      ∃ hτ : IsSmoothFiniteRepresentation (I := IC) inferInstance τ,
                        HasRepresentationLevelAtMost _ τ hτ
                          (fun α ↦ rootCompactGenerator (fun t ↦ ek (rot α t))
                            (by rw [(hR.2.2.2.2.2 α).2.1.2.1, map_one])) (1 / 2)) ∧
                    (∃ j : C.preimage M₀ →* D.preimage K,
                      (∀ u : C.preimage M₀, (j u : E) = u.val) ∧
                      Function.Injective (fun ε ↦ (χ ε).comp j) ∧
                      ∀ σ : FDRep ℂ (C.preimage M₀),
                        (preimageCover C M₀).IsGenuine σ.ρ ∧ IsPseudosphericalMType hR σ.ρ ↔
                          Representation.IsIrreducible σ.ρ ∧
                            ∃ ε, ∀ u v, σ.ρ u v = (χ ε (j u) : ℂ) • v) ∧
                    IsTypeCMetaplecticPetiteTable D
                      (fun α ↦ rootCompactGenerator (fun t ↦ ek (rot α t))
                        (by rw [(hR.2.2.2.2.2 α).2.1.2.1, map_one])) eℂ χ ∧
                    ∃ hSimple : LieAlgebra.IsSimple ℝ Tangent,
                      letI := hSimple
                      letI : IsKilling ℝ Tangent := inferInstance
                      letI : IsTriangularizable ℝ a Tangent := hR.2.2.2.2.1
                      let Q := IsKilling.rootSystem a
                      let N := K ⊓ Subgroup.normalizer (A : Set (Matrix.symplecticGroup J ℝ))
                      ∃ (Δ : Q.Base) (s : Δ.support ≃ J) (q : SignedPermutation J ≃* Q.weylGroup)
                        (v : a.root → N),
                        IsEmpty Q.EmbeddedG2 ∧
                        (∀ i j, Δ.cartanMatrix i j = CartanMatrix.C (n + 1) (s i) (s j)) ∧
                        (∀ i : Δ.support, q (typeBStandardSimpleReflection n (s i)) =
                          RootPairing.weylGroup.ofIdx Q i) ∧
                        (∀ α, (v α : Matrix.symplecticGroup J ℝ) = D.proj (ek (rot α (Real.pi / 2)))) ∧
                        (∀ α, q (typeCCompactWeylEquiv (QuotientGroup.mk (v α))) =
                          RootPairing.weylGroup.ofIdx Q α) := by
  classical
  intro hG ϑ hϑ θ hθ hc B₀ hB n eSp J B A₀ K₀ M₀ A K
  let : GeometricallyConnected G.X.hom := ‹GeometricallyConnected (G.X.left ↘ Spec R)›
  obtain ⟨eG, hA, hK, nA, nK, cA, cK, H⟩ :=
    exists_original_typeC_metaplecticPetiteTable G C hp hG ϑ hϑ θ hθ hc B₀ hB n eSp
  let D := symplecticCoverOfEquiv C eG.toMulEquiv
  letI := cA
  letI := cK
  obtain ⟨hLA, hLK, hcomp, a, ha, hs, hi, H⟩ := H
  letI := hLA
  letI := hLK
  letI := hcomp
  letI := ha
  obtain ⟨φ, rot, hR, mK, cD, hLD, ek, eℂ, χ, hek, hsm, hsmi, hχ, hsq, hcartan, hTable⟩ := H
  letI : ChartedSpace (Fin mK → ℝ) ↥(Subgroup.comap D.proj K) := cD
  letI : LieGroup 𝓘(ℝ, Fin mK → ℝ) ∞ ↥(Subgroup.comap D.proj K) := hLD
  letI : ChartedSpace (Fin mK → ℝ) ↥(D.preimage K) := cD
  letI : LieGroup 𝓘(ℝ, Fin mK → ℝ) ∞ ↥(D.preimage K) := hLD
  letI := hR.2.2.2.2.1
  have hkEq : C.preimage K₀ = D.preimage K := Subgroup.ext fun u ↦ hK (C.proj u)
  letI : CompactSpace ↥(Subgroup.comap C.proj K₀) := hcomp
  let hCompD : CompactSpace ↥(D.preimage K) := hkEq ▸ hcomp
  letI : CompactSpace ↥(Subgroup.comap D.proj K) := hCompD
  letI : CompactSpace ↥(D.preimage K) := hCompD
  letI : CompactSpace K₀ := (preimageCover C K₀).surjective.compactSpace
    (preimage_proj_isCoveringMap C K₀ hp).continuous
  let : IsTopologicalGroup (S ⟶ G.X) := topologicalGroup_of_lieGroup (Chart G) ∞
  let : Smooth (G.X.left ↘ Spec R) := ‹Smooth G.X.hom›
  have hGobj : Grp.mk (G.X.left.asOver (Spec R)) = G := rfl
  have hsimple : IsGeometricallyAlmostSimple ℝ ℂ G := hGobj ▸ hG.isGeometricallyAlmostSimple
  have hsplit : HasSplitMaximalTorus ℝ ℂ G := hGobj ▸ hG.hasSplitMaximalTorus
  let hSimple := isSimple_realLie_of_geometricallyAlmostSimple_of_compactRealForm G hsimple ϑ hϑ θ hθ hc
  letI := hSimple
  let : HasCentralRadical ℝ Tangent :=
    hasCentralRadical_of_radical_le ℝ _ (by rw [radical_eq_bot]; exact bot_le)
  obtain ⟨P, hP, hT, hPB, hstable⟩ :=
    exists_original_compatible_splitMaximalTorus G hsimple hsplit B₀ hB ϑ hϑ θ hθ hc
  have hA₀ := borelThetaIntersection_geometricBorel_eq_stable_splitTorus
    G P B₀ hP hT hB hPB ϑ hϑ θ hθ hc hstable
  let IA := 𝓘(ℝ, Fin nA → ℝ)
  let IK := 𝓘(ℝ, Fin nK → ℝ)
  let IC := 𝓘(ℝ, Fin mK → ℝ)
  have hCartanLie := hR.2.2.2.1
  have hneg (X : a) : mulAutDifferential θ hs hi (X : Tangent) = -(X : Tangent) := by
    obtain ⟨Y, hY⟩ := (subgroupLieAlgebraEquiv A₀ hCartanLie).surjective X
    have hY' : mfderiv IA (Chart G) A₀.subtype (1 : A₀) Y = (X : Tangent) := by
      rw [← subgroupLieAlgebraEquiv_apply A₀ hCartanLie, hY]
    rw [← hY']
    exact mfderiv_neg_on_borelThetaIntersection G P hP.1 hT ϑ hϑ θ hθ B hA₀ hc
      hCartanLie.1 hs Y
  obtain ⟨d, _, _, _, _, hExp⟩ := exists_symplecticLieEquiv_of_continuous_group_iso (Chart G) eG
  have hdiag := typeC_diagonalLieCartan_of_groupComparison A₀ a hCartanLie eG hA d hExp
  let p := D.proj.subgroupComap K
  let b := C.proj.comp (C.preimage K₀).subtype
  have hb : ContMDiff IK (Chart G) ∞ b :=
    TauCeti.Lie.contMDiff_of_continuous_monoidHom _ (hp.continuous.comp continuous_subtype_val)
  let compactRotation : a.root → ℝ → D.preimage K := fun α t ↦ ek (rot α t)
  let linearRotation : a.root → ℝ → K := fun α t ↦ p (compactRotation α t)
  have hRα (α : a.root) := (hR.2.2.2.2.2 α).2.1
  have hφ (α : a.root) := (hR.2.2.2.2.2 α).1
  have hη (α : a.root) (t : ℝ) : (linearRotation α t).val.val =
      NormedSpace.exp (t • (d (normalizedRootGenerator (φ α)) : Matrix (J ⊕ J) (J ⊕ J) ℝ)) := by
    have h := typeCPrescribedRootRotation_matrix_exponential b hb eG.toMulEquiv d hExp (φ α)
      (rot α) (hRα α) t
    change ((eG (C.proj (ek (rot α t) : E))) : Matrix (J ⊕ J) (J ⊕ J) ℝ) = _
    rw [hek]
    exact h
  let : Finite M₀ := (compactCartanIntersection_finite_and_sq_eq_one G P hP.1 hT θ B hA₀).1
  have hsqM := (compactCartanIntersection_finite_and_sq_eq_one G P hP.1 hT θ B hA₀).2
  have hperiod (α : a.root) : rot α (4 * Real.pi) = 1 := by
    let D₀ := preimageCover C K₀
    have hm : C.proj (rot α Real.pi : E) ∈ M₀ := (hR.2.2.2.2.2 α).2.2
    have hsqK : D₀.proj (rot α Real.pi) ^ 2 = 1 := by
      apply Subtype.ext
      change (C.proj (rot α Real.pi : E)) ^ 2 = 1
      exact congrArg (fun u : M₀ ↦ u.val) (hsqM ⟨C.proj (rot α Real.pi : E), hm⟩)
    exact (AlgebraicDoubleCover.rotation_two_and_four_pi D₀ (rot α) (hRα α).2.2.1 hsqK).2
  obtain ⟨Δ, s, q, v, hG₂, hC, hq, hv, hw⟩ :=
    exists_typeC_based_weyl_of_prescribedQuarter b d a hdiag θ hs hi hneg φ hφ linearRotation hη
  refine ⟨eG, hA, hK, nA, nK, cA, cK, ?_⟩
  refine ⟨hLA, hLK, hcomp, a, ha, hs, hi, φ, rot, hR, ?_⟩
  refine ⟨mK, cD, hLD, ek, eℂ, χ, ?_⟩
  refine ⟨hek, hsm, hsmi, hχ, hsq, hneg, hperiod, finite_preimage_of_finite C M₀,
    ?_, hcartan, hTable, hSimple, Δ, s, q, v, hG₂, hC, hq, (fun α ↦ congrArg Subtype.val (hv α)), hw⟩
  intro ε
  obtain ⟨m, cK', hLK'⟩ := exists_symplecticOrthogonalSubgroup_lieStructure (n + 1)
  letI := cK'
  letI := hLK'
  let IL := 𝓘(ℝ, Fin m → ℝ)
  let : IsTopologicalGroup (D.preimage K) := topologicalGroup_of_lieGroup IC ∞
  have hpK : ContMDiff IC IL ∞ p :=
    TauCeti.Lie.contMDiff_of_continuous_monoidHom _
      ((eG.continuous.comp (hp.continuous.comp continuous_subtype_val)).subtype_mk _)
  have hγ (α : a.root) : ContMDiff 𝓘(ℝ, ℝ) IC ∞ (compactRotation α) := hsm.comp (hRα α).1
  have h₀ (α : a.root) : compactRotation α 0 = 1 := by
    change ek (rot α 0) = 1
    rw [(hRα α).2.1, map_one]
  obtain ⟨w, hw', hdet⟩ := exists_typeC_rotation_determinantWeights_of_coordinates
    b d a (fun H hH ↦ (hdiag H).mp hH) θ hs hi hneg φ hφ linearRotation hη
  have hχs : ContMDiff IC 𝓘(ℝ, ℂ) ∞ (fun u ↦ (χ ε u : ℂ)) :=
    Units.contMDiff_val.comp (TauCeti.Lie.contMDiff_of_continuous_monoidHom (χ ε) (hχ ε).1)
  let hτ := isSmoothFiniteRepresentation_scalarCharacterTwist (χ ε) hχs
    (inferInstance : Module.Finite ℂ ℂ) (Representation.trivial ℂ (D.preimage K) ℂ)
    (trivialComplexRepresentation_smooth (I := IC))
  exact ⟨hτ, typeC_halfDeterminant_pseudospherical_level D p hpK
     (χ ε) (hχ ε).1 ε (hsq ε) compactRotation hγ h₀ w hw' hdet hτ⟩

end Langlands.RealCoveringGroups
