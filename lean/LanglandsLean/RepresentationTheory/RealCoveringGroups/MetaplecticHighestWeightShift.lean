import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeCCompactRootDeterminant
import LanglandsLean.RepresentationTheory.RealCoveringGroups.DifferentiatedFiniteRepresentation
import LanglandsLean.RepresentationTheory.RealCoveringGroups.LieGroupExponential
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ComplexCartanRootSpaces

/-!
Home node: unitary_shimura.metaplectic_determinant_twists.

# Highest weights under a determinant half-character
-/

noncomputable section

open Matrix Module
open scoped ContDiff Manifold TensorProduct

namespace Langlands.RealCoveringGroups

set_option quotPrecheck false

attribute [local instance] LieRing.ofAssociativeRing

variable {EU HU U V : Type*} [NormedAddCommGroup EU] [NormedSpace ℝ EU]
  [CompleteSpace EU] [FiniteDimensional ℝ EU] [TopologicalSpace HU]
  {IU : ModelWithCorners ℝ EU HU} [IU.Boundaryless] [Group U] [TopologicalSpace U]
  [ChartedSpace HU U] [LieGroup IU ∞ U] [T2Space U]
  [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]

local instance metaplecticHighestWeightCoverRegularity : LieGroup IU (minSmoothness ℝ 3) U :=
  LieGroup.of_le (n := ∞) (by rw [minSmoothness_of_isRCLikeNormedField]; exact ENat.LEInfty.out)

set_option backward.isDefEq.respectTransparency false in
private theorem complexified_differential_twist_eq_add_scalar
    (χ : U →* ℂˣ) (hχ : ContMDiff IU 𝓘(ℝ, ℂ) ∞ (fun u ↦ (χ u : ℂ)))
    (hV : Module.Finite ℂ V) (ρ : Representation ℂ U V)
    (hρ : IsSmoothFiniteRepresentation (I := IU) hV ρ)
    (hμ : IsSmoothFiniteRepresentation (I := IU) hV (scalarCharacterTwist χ ρ))
    (X : ℂ ⊗[ℝ] GroupLieAlgebra IU U) :
    ∃ b : ℂ, complexifiedFiniteRepresentationLieHom hV (scalarCharacterTwist χ ρ) hμ X =
      complexifiedFiniteRepresentationLieHom hV ρ hρ X + b • (1 : Module.End ℂ V) := by
  let D := complexifiedFiniteRepresentationLieHom hV ρ hρ
  let F := complexifiedFiniteRepresentationLieHom hV (scalarCharacterTwist χ ρ) hμ
  change ∃ b : ℂ, F X = D X + b • (1 : Module.End ℂ V)
  induction X using TensorProduct.induction_on with
  | zero => exact ⟨0, by simp⟩
  | tmul a X =>
    let γ (t : ℝ) := lieGroupExp (I := IU) (t • X)
    have hs : ContMDiff 𝓘(ℝ, ℝ) IU ∞ γ := contMDiff_lieGroupExp_smul X
    have h₀ : γ 0 = 1 := by simp [γ, lieGroupExp_zero]
    have hγ : rootCompactGenerator γ h₀ = X := by
      rw [rootCompactGenerator_eq_mfderiv]
      exact mfderiv_lieGroupExp_smul_zero X
    let b := deriv (fun t ↦ (χ (γ t) : ℂ)) 0
    have hb : HasDerivAt (fun t ↦ (χ (γ t) : ℂ)) b 0 :=
      (((hχ.comp hs).mdifferentiableAt (by simp)).differentiableAt).hasDerivAt
    refine ⟨a * b, LinearMap.ext fun v ↦ ?_⟩
    have he := imaginaryFiniteRepresentationDifferential_scalarCharacterTwist_apply χ hV ρ
      hρ hμ γ hs h₀ b hb v
    rw [hγ, imaginaryFiniteRepresentationDifferential_apply,
      imaginaryFiniteRepresentationDifferential_apply, ← smul_smul, ← smul_add] at he
    have he' := smul_right_injective V Complex.I_ne_zero he
    simp only [D, F, complexifiedFiniteRepresentationLieHom_apply,
      complexifiedFiniteRepresentationDifferential_tmul, LinearMap.add_apply,
      LinearMap.smul_apply, Module.End.one_apply, finiteRepresentationDifferential_apply,
      he', smul_add, smul_smul]
  | add X Y hX hY =>
    obtain ⟨x, hx⟩ := hX
    obtain ⟨y, hy⟩ := hY
    refine ⟨x + y, ?_⟩
    rw [map_add, map_add, hx, hy, add_smul]
    abel

set_option backward.isDefEq.respectTransparency false in
private theorem twist_differentials_agree_on_brackets
    (χ : U →* ℂˣ) (hχ : ContMDiff IU 𝓘(ℝ, ℂ) ∞ (fun u ↦ (χ u : ℂ)))
    (hV : Module.Finite ℂ V) (ρ : Representation ℂ U V)
    (hρ : IsSmoothFiniteRepresentation (I := IU) hV ρ)
    (hμ : IsSmoothFiniteRepresentation (I := IU) hV (scalarCharacterTwist χ ρ))
    (X Y : ℂ ⊗[ℝ] GroupLieAlgebra IU U) :
    complexifiedFiniteRepresentationLieHom hV (scalarCharacterTwist χ ρ) hμ ⁅X, Y⁆ =
      complexifiedFiniteRepresentationLieHom hV ρ hρ ⁅X, Y⁆ := by
  obtain ⟨x, hx⟩ := complexified_differential_twist_eq_add_scalar χ hχ hV ρ hρ hμ X
  obtain ⟨y, hy⟩ := complexified_differential_twist_eq_add_scalar χ hχ hV ρ hρ hμ Y
  rw [LieHom.map_lie, LieHom.map_lie, hx, hy]
  simp only [add_lie, lie_add, smul_lie, lie_smul]
  simp [LieRing.of_associative_ring_bracket]

section PhaseWeights

variable {J : Type} {E H : Type*} [Fintype J] [DecidableEq J] [LinearOrder J]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [ChartedSpace H ↥(symplecticOrthogonalSubgroup J)]
  [LieGroup I ∞ ↥(symplecticOrthogonalSubgroup J)]

local notation "K" => ↥(symplecticOrthogonalSubgroup J)
local notation "𝔨" => GroupLieAlgebra I K
local notation "𝔲" => GroupLieAlgebra IU U
local notation "L" => Matrix J J ℂ
local notation "β" => (typeCCompactCoordinatePhase (ι := J))
local notation "Z" => (fun i : J ↦ rootCompactGenerator (I := I) (β i)
  (typeCCompactCoordinatePhase_zero i))

local instance metaplecticHighestWeightBaseRegularity : LieGroup I (minSmoothness ℝ 3) K :=
  LieGroup.of_le (n := ∞) (by rw [minSmoothness_of_isRCLikeNormedField]; exact ENat.LEInfty.out)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 4000000 in
/-- The same highest-weight vector for the linear compact representation
has every diagonal weight translated by the signed half-integer on the
cover. The matrix units above the diagonal still annihilate the vector.

Blueprint: unitary_shimura.metaplectic_determinant_twists
-/
theorem metaplectic_highestWeight_of_halfDeterminant
    (p : U →* K) (hp : ContMDiff IU I ∞ p)
    (d : 𝔲 ≃ₗ⁅ℝ⁆ 𝔨)
    (hd : ∀ X, d X = LieGroups.homLieDifferential (I := IU) (J := I) p X)
    (e : (ℂ ⊗[ℝ] 𝔨) ≃ₗ⁅ℂ⁆ L)
    (he : ∀ i, e (Complex.I ⊗ₜ[ℝ] Z i) = Matrix.single i i 1)
    (χ : U →* ℂˣ) (hχ : Continuous χ)
    (hsχ : ContMDiff IU 𝓘(ℝ, ℂ) ∞ (fun u ↦ (χ u : ℂ)))
    (positive : Bool) (hsq : ∀ u, (χ u : ℂ) ^ 2 =
      if positive then (symplecticCompactDeterminant J (p u) : ℂ)
      else ((symplecticCompactDeterminant J (p u) : ℂ))⁻¹)
    (γ : J → ℝ → U) (hγ : ∀ i, ContMDiff 𝓘(ℝ, ℝ) IU ∞ (γ i))
    (h₀ : ∀ i, γ i 0 = 1) (hproj : ∀ i, p ∘ γ i = β i)
    (hV : Module.Finite ℂ V) (τ : Representation ℂ K V)
    (hτ : IsSmoothFiniteRepresentation (I := I) hV τ)
    (hμ : IsSmoothFiniteRepresentation (I := IU) hV (scalarCharacterTwist χ (τ.comp p)))
    (m : J → ℤ) (v : V) :
    let f := (complexifiedFiniteRepresentationLieHom hV τ hτ).comp e.symm.toLieHom
    let e' := (complexificationLieEquiv d).trans e
    let g := (complexifiedFiniteRepresentationLieHom hV (scalarCharacterTwist χ (τ.comp p)) hμ).comp
      e'.symm.toLieHom
    (∀ i, f (Matrix.single i i 1) v = (m i : ℂ) • v) →
    (∀ i j : J, i < j → f (Matrix.single i j 1) v = 0) →
    (∀ i, g (Matrix.single i i 1) v = ((m i : ℂ) + (if positive then 1 else -1) / 2) • v) ∧
    (∀ i j : J, i < j → g (Matrix.single i j 1) v = 0) := by
  classical
  intro f e' g hfD hfU
  let hτp := hτ.comp p hp
  let f' := (complexifiedFiniteRepresentationLieHom hV (τ.comp p) hτp).comp e'.symm.toLieHom
  have hcompare : f' = f := by
    apply LieHom.ext
    intro A
    let X := e'.symm A
    have heq : e.symm A = complexificationLieEquiv d X := by
      apply e.injective
      change e (e.symm A) = e' (e'.symm A)
      rw [e.apply_symm_apply, e'.apply_symm_apply]
    change complexifiedFiniteRepresentationLieHom hV (τ.comp p) hτp X =
      complexifiedFiniteRepresentationLieHom hV τ hτ (e.symm A)
    rw [heq]
    induction X using TensorProduct.induction_on with
    | zero => simp
    | tmul a Y =>
      simp only [complexificationLieEquiv_tmul, complexifiedFiniteRepresentationLieHom_apply,
        complexifiedFiniteRepresentationDifferential_tmul, hd]
      rw [finiteRepresentationDifferential_comp_hom I IU hV τ hτ p hp Y]
    | add X Y hX hY => simp only [map_add, hX, hY]
  constructor
  · intro i
    let Y := rootCompactGenerator (I := IU) (γ i) (h₀ i)
    have hY : d Y = Z i := by
      rw [hd, ← rootCompactGenerator_comp_monoidHom p hp (γ i) (hγ i) (h₀ i)]
      simp only [rootCompactGenerator_eq_mfderiv, hproj]
    have hA : e'.symm (Matrix.single i i 1) = Complex.I ⊗ₜ[ℝ] Y := by
      apply e'.injective
      change e' (e'.symm (Matrix.single i i 1)) = e' (Complex.I ⊗ₜ[ℝ] Y)
      rw [e'.apply_symm_apply]
      change _ = e (complexificationLieEquiv d (Complex.I ⊗ₜ[ℝ] Y))
      rw [complexificationLieEquiv_tmul, hY, he]
    let a : ℂ := if positive then 1 else -1
    have hdet (t : ℝ) : (symplecticCompactDeterminant J ((p ∘ γ i) t) : ℂ) =
        Complex.exp (-(1 : ℂ) * Complex.I * (t : ℂ)) := by
      rw [hproj i]
      simpa only [neg_mul, one_mul] using symplecticCompactDeterminant_coordinatePhase (J := J) i t
    have hder : HasDerivAt (fun t ↦ (χ (γ i t) : ℂ)) (-a * Complex.I / 2) 0 := by
      simpa only [Int.cast_one, a] using hasDerivAt_halfDeterminant_of_rootRotation
        (fun t ↦ χ (γ i t)) (hχ.comp (hγ i).continuous) (by simp [h₀])
        (p ∘ γ i) 1 (by simpa only [Int.cast_one] using hdet) positive (fun t ↦ hsq _)
    have hshift : Complex.I * (-a * Complex.I / 2) = a / 2 := by
      calc
        _ = (-a * (Complex.I * Complex.I)) / 2 := by ring
        _ = _ := by rw [Complex.I_mul_I]; ring
    have h := imaginaryFiniteRepresentationDifferential_scalarCharacterTwist_apply χ hV
      (τ.comp p) hτp hμ (γ i) (hγ i) (h₀ i) _ hder v
    have heq : g (Matrix.single i i 1) v = f' (Matrix.single i i 1) v + (a / 2) • v := by
      change complexifiedFiniteRepresentationLieHom hV (scalarCharacterTwist χ (τ.comp p)) hμ
        (e'.symm (Matrix.single i i 1)) v =
        complexifiedFiniteRepresentationLieHom hV (τ.comp p) hτp
          (e'.symm (Matrix.single i i 1)) v + (a / 2) • v
      rw [hA, complexifiedFiniteRepresentationLieHom_apply, complexifiedFiniteRepresentationLieHom_apply,
        complexifiedFiniteRepresentationDifferential_tmul, complexifiedFiniteRepresentationDifferential_tmul]
      exact (by rwa [hshift] at h)
    rw [heq, hcompare, hfD, ← add_smul]
  · intro i j hij
    have hbr : ⁅Matrix.single i i (1 : ℂ), Matrix.single i j (1 : ℂ)⁆ = Matrix.single i j 1 := by
      rw [LieRing.of_associative_ring_bracket]
      rw [Matrix.single_mul_single_same, Matrix.single_mul_single_of_ne _ _ _ _ (Ne.symm hij.ne) 1,
        one_mul, sub_zero]
    have h := twist_differentials_agree_on_brackets χ hsχ hV (τ.comp p) hτp hμ
      (e'.symm (Matrix.single i i 1)) (e'.symm (Matrix.single i j 1))
    rw [← e'.symm.map_lie, hbr] at h
    change g (Matrix.single i j 1) = f' (Matrix.single i j 1) at h
    rw [h, hcompare, hfU _ _ hij]

end PhaseWeights

end Langlands.RealCoveringGroups
