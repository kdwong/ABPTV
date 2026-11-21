import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeCMetaplecticPetiteTable
import LanglandsLean.RepresentationTheory.RealCoveringGroups.MetaplecticHighestWeightShift

/-!
Home node: unitary_shimura.metaplectic_determinant_twists.

# The metaplectic petite classification in compact highest weights
-/

noncomputable section

open Matrix RealCoveringGroup
open scoped ContDiff Manifold Matrix.Norms.Operator MonoidAlgebra TensorProduct

namespace Langlands.RealCoveringGroups

set_option quotPrecheck false
attribute [local instance] LieRing.ofAssociativeRing

variable {n : ℕ} {E V H : Type*} [Group E] [TopologicalSpace E] [T2Space E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] [FiniteDimensional ℝ V]
  [TopologicalSpace H] {I : ModelWithCorners ℝ V H} [I.Boundaryless]

local notation "Idx" => Fin (n + 1)
local notation "Sp" => Matrix.symplecticGroup Idx ℝ
local notation "A" => symplecticDiagonalMatrixSubgroup Idx
local notation "K" => symplecticOrthogonalSubgroup Idx
local notation "L" => Matrix Idx Idx ℂ

variable (D : AlgebraicDoubleCover (Matrix.symplecticGroup (Fin (n + 1)) ℝ) E)
  [ChartedSpace H ↥((symplecticOrthogonalSubgroup (Fin (n + 1))).comap D.proj)]
  [LieGroup I ∞ ↥((symplecticOrthogonalSubgroup (Fin (n + 1))).comap D.proj)]

local notation "K̃" => Subgroup.comap D.proj K
local notation "Ã" => Subgroup.comap D.proj A
local notation "M̃" => (Ã ⊓ K̃)
local notation "jM" => (Subgroup.inclusion (inf_le_right : M̃ ≤ K̃))
local notation "𝔨̃" => GroupLieAlgebra I K̃
local notation "w" => (typeCCompactWeylEquiv (ι := Idx)).toMonoidHom
local notation "qW" => (normalizerQuotientComapEquiv D.proj D.surjective A K).toMonoidHom
local notation "triv" => (Representation.trivial ℂ ↥K̃ ℂ)
local notation "F[" χ "," ρ "]" => compactMultiplicityRepresentation (μ := ρ)
  (show (scalarCharacterTwist χ triv).comp jM =
    scalarCharacterTwist ((χ).comp jM) (Representation.trivial ℂ ↥M̃ ℂ) from rfl)

local instance metaplecticTableCoverRegularity : LieGroup I (minSmoothness ℝ 3) ↥K̃ :=
  LieGroup.of_le (n := ∞) (by rw [minSmoothness_of_isRCLikeNormedField]; exact ENat.LEInfty.out)

local instance metaplecticTableRestrictScalars (W : Type*) [AddCommGroup W] [Module ℂ W] : Module ℝ W :=
  Module.restrictScalars ℝ ℂ W

local instance metaplecticTableScalarTower (W : Type*) [AddCommGroup W] [Module ℂ W] : IsScalarTower ℝ ℂ W :=
  IsScalarTower.restrictScalars ℝ ℂ W

/-- The highest weight on the cover is evaluated in the complexified
compact Lie algebra with its chosen diagonal and upper triangular matrices.

Blueprint: unitary_shimura.metaplectic_determinant_twists
-/
def HasTypeCMetaplecticHighestWeight
    (e : (ℂ ⊗[ℝ] 𝔨̃) ≃ₗ⁅ℂ⁆ L)
    (μ : FDRep ℂ K̃) (hμ : IsSmoothFiniteRepresentation (I := I) inferInstance μ.ρ)
    (weight : Idx → ℂ) : Prop :=
  let f := (complexifiedFiniteRepresentationLieHom inferInstance μ.ρ hμ).comp e.symm.toLieHom
  ∃ v : μ, v ≠ 0 ∧
    (∀ i, f (Matrix.single i i 1) v = weight i • v) ∧
    (∀ i j, i < j → f (Matrix.single i j 1) v = 0)

/-- The genuine petite table for a specified normalized family.
The two signs give the signed subset and two-row families. The zero-degree
two-row module agrees with the zero-degree signed subset module. The
Weyl actions are on the entire multiplicities on the covering quotient.

Blueprint: unitary_shimura.metaplectic_determinant_twists
-/
def IsTypeCMetaplecticPetiteTable {R : Type*} (Y : R → 𝔨̃)
    (e : (ℂ ⊗[ℝ] 𝔨̃) ≃ₗ⁅ℂ⁆ L) (χ : Bool → (K̃ →* ℂˣ)) : Prop :=
  ∀ ε,
    let χε := χ ε
    let weight (m : Idx → ℤ) (i : Idx) := (m i : ℂ) + (if ε then 1 else -1) / 2
    let row (m : Idx → ℤ) (μ : FDRep ℂ K̃) :=
      (∃ k, k ≤ n + 1 ∧ m = symplecticEvenHighestWeight (!ε) k ∧
        Nonempty ((F[χε, μ.ρ]).Equiv
          ((signedSubsetRepresentation (ι := Idx) k).comp ((w).comp qW)))) ∨
      (∃ k, 2 * (k + 1) ≤ n + 1 ∧ m = symplecticBalancedHighestWeight (k + 1) ∧
        Nonempty ((F[χε, μ.ρ]).Equiv
          ((twoRowDeletionKernel (ι := Idx) k).toRepresentation.comp
            (SemidirectProduct.rightHom.comp ((w).comp qW)))))
    let eligible (μ : FDRep ℂ K̃) (hμ : IsSmoothFiniteRepresentation (I := I) inferInstance μ.ρ) :=
      Representation.IsIrreducible μ.ρ ∧ (preimageCover D K).IsGenuine μ.ρ ∧
        HasRepresentationLevelAtMost inferInstance μ.ρ hμ Y 2
    let occurs (μ : FDRep ℂ K̃) :=
      Nontrivial (CompactMultiplicity Ã K̃
        (scalarCharacterTwist (χε.comp jM) (Representation.trivial ℂ ↥M̃ ℂ)) μ.ρ)
    (∀ (μ : FDRep ℂ K̃) (hμ : IsSmoothFiniteRepresentation (I := I) inferInstance μ.ρ),
      eligible μ hμ → occurs μ →
      ∃ m, HasTypeCMetaplecticHighestWeight D e μ hμ (weight m) ∧ row m μ) ∧
    ∀ m : Idx → ℤ,
      ((∃ k, k ≤ n + 1 ∧ m = symplecticEvenHighestWeight (!ε) k) ∨
       (∃ k, 2 * (k + 1) ≤ n + 1 ∧ m = symplecticBalancedHighestWeight (k + 1))) →
      ∃ (μ : FDRep ℂ K̃) (hμ : IsSmoothFiniteRepresentation (I := I) inferInstance μ.ρ),
        eligible μ hμ ∧ occurs μ ∧ HasTypeCMetaplecticHighestWeight D e μ hμ (weight m) ∧ row m μ

private theorem nontrivial_of_equiv_pullback_irreducible
    {P Q U W : Type*} [Group P] [Group Q] [AddCommGroup U] [Module ℂ U]
    [AddCommGroup W] [Module ℂ W] {ρ : Representation ℂ P U} {σ : Representation ℂ Q W}
    [Representation.IsIrreducible σ] {q : P →* Q} (f : ρ.Equiv (σ.comp q)) :
    Nontrivial U := by
  let : Nontrivial W := IsSimpleModule.nontrivial (MonoidAlgebra ℂ Q) σ.asModule
  exact f.symm.injective.nontrivial

section Proof

variable {W H₀ R : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ W H₀} [I₀.Boundaryless]
  [ChartedSpace H₀ ↥(symplecticOrthogonalSubgroup (Fin (n + 1)))]
  [LieGroup I₀ ∞ ↥(symplecticOrthogonalSubgroup (Fin (n + 1)))]
  [CompactSpace ↥(symplecticOrthogonalSubgroup (Fin (n + 1)))]
  [T2Space ↥(symplecticOrthogonalSubgroup (Fin (n + 1)))]
  [ConnectedSpace ↥(symplecticOrthogonalSubgroup (Fin (n + 1)))]

local notation "𝔨" => GroupLieAlgebra I₀ K
local notation "p" => (D.proj.subgroupComap K)
local notation "β" => (typeCCompactCoordinatePhase (ι := Idx))
local notation "Z" => (fun i : Idx ↦ rootCompactGenerator (I := I₀) (β i)
  (typeCCompactCoordinatePhase_zero i))
local notation "root" => (symplecticMatrixRootVector (ι := Idx))

local instance metaplecticTableBaseRegularity : LieGroup I₀ (minSmoothness ℝ 3) ↥K :=
  LieGroup.of_le (n := ∞) (by rw [minSmoothness_of_isRCLikeNormedField]; exact ENat.LEInfty.out)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 5500000 in
/-- The level comparison and the spherical multiplicity table give
exhaustion and existence on the cover, in actual half-integral highest
weights for both signs.

Blueprint: unitary_shimura.metaplectic_determinant_twists
-/
theorem typeCMetaplecticPetiteTable_of_coordinates
    (hp : IsLocalDiffeomorph I I₀ ∞ p)
    (d : 𝔨̃ ≃ₗ⁅ℝ⁆ 𝔨)
    (hd : ∀ X, d X = LieGroups.homLieDifferential (I := I) (J := I₀) p X)
    (χ : Bool → (K̃ →* ℂˣ)) (hχ : ∀ ε, Continuous (χ ε))
    (hχz : ∀ ε, χ ε (preimageCover D K).z = -1)
    (hsq : ∀ ε u, (χ ε u : ℂ) ^ 2 =
      if ε then (symplecticCompactDeterminant Idx (p u) : ℂ)
      else ((symplecticCompactDeterminant Idx (p u) : ℂ))⁻¹)
    (γ : R → ℝ → K̃) (hγ : ∀ j, ContMDiff 𝓘(ℝ, ℝ) I ∞ (γ j))
    (h₀ : ∀ j, γ j 0 = 1) (hadd : ∀ j s t, γ j (s + t) = γ j s * γ j t)
    (hper : ∀ j, p (γ j (2 * Real.pi)) = 1)
    (l r : R → Idx ⊕ Idx) (hlr : ∀ j, l j ≠ r j) (c : R → ℝ) (hc : ∀ j, c j ≠ 0)
    (hexp : ∀ j t, (p (γ j t)).val.val = NormedSpace.exp (t •
      (c j • root (l j) (r j) - (c j)⁻¹ • root (r j) (l j))))
    (hphase : ∀ i : Idx, ∃ j, p ∘ γ j = β i ∨ p ∘ γ j = fun t ↦ β i (-t))
    (hs : ∀ i, ContMDiff 𝓘(ℝ, ℝ) I₀ ∞ (β i))
    (b : Idx → ℝ → K̃) (hb : ∀ i, ContMDiff 𝓘(ℝ, ℝ) I ∞ (b i))
    (hb₀ : ∀ i, b i 0 = 1) (hbp : ∀ i, p ∘ b i = β i)
    (e : (ℂ ⊗[ℝ] 𝔨) ≃ₗ⁅ℂ⁆ L)
    (he : ∀ i, e (Complex.I ⊗ₜ[ℝ] Z i) = Matrix.single i i 1)
    (hEntry : ∀ x y, ContMDiff I₀ 𝓘(ℝ, ℝ) ∞ (fun g : K ↦ g.val.val x y))
    (α : ∀ i j : Idx, i ≠ j → ℝ → K)
    (hsα : ∀ i j hij, ContMDiff 𝓘(ℝ, ℝ) I₀ ∞ (α i j hij))
    (h0α : ∀ i j hij, α i j hij 0 = 1)
    (hα : ∀ i j hij t, (α i j hij t).val =
      symplecticBlockInclusion (symplecticPairEquiv i j hij) (symplecticPlaneRotation t))
    (hshort : ∀ i j hij, ∃ a, p ∘ γ a = α i j hij ∨ p ∘ γ a = fun t ↦ α i j hij (-t)) :
    IsTypeCMetaplecticPetiteTable D (fun j ↦ rootCompactGenerator (I := I) (γ j) (h₀ j))
      ((complexificationLieEquiv d).trans e) χ := by
  classical
  let : IsTopologicalGroup K̃ := topologicalGroup_of_lieGroup I ∞
  intro ε
  dsimp only
  have hχs : ContMDiff I 𝓘(ℝ, ℂ) ∞ (fun u ↦ (χ ε u : ℂ)) :=
    Units.contMDiff_val.comp (TauCeti.Lie.contMDiff_of_continuous_monoidHom (χ ε) (hχ ε))
  have hw {μ : FDRep ℂ K̃} (hμ : IsSmoothFiniteRepresentation (I := I) inferInstance μ.ρ)
      (τ : Representation ℂ K μ) (hτ : IsSmoothFiniteRepresentation (I := I₀) inferInstance τ)
      (hEq : μ.ρ = scalarCharacterTwist (χ ε) (τ.comp p))
      (m : Idx → ℤ) (hm : HasSymplecticCompactHighestWeight e (FDRep.of τ) hτ m) :
      HasTypeCMetaplecticHighestWeight D ((complexificationLieEquiv d).trans e) μ hμ
        (fun i ↦ (m i : ℂ) + (if ε then 1 else -1) / 2) := by
    obtain ⟨v, hv, hvD, hvU⟩ := hm
    let hμ' : IsSmoothFiniteRepresentation (I := I) inferInstance
        (scalarCharacterTwist (χ ε) (τ.comp p)) := hEq ▸ hμ
    have ht := metaplectic_highestWeight_of_halfDeterminant p hp.contMDiff d hd e he (χ ε) (hχ ε)
      hχs ε (hsq ε) b hb hb₀ hbp inferInstance τ hτ hμ' m v hvD hvU
    have hDifferential {ρ σ : Representation ℂ K̃ μ} (h : ρ = σ)
        (hρ : IsSmoothFiniteRepresentation (I := I) inferInstance ρ)
        (hσ : IsSmoothFiniteRepresentation (I := I) inferInstance σ) :
        complexifiedFiniteRepresentationLieHom inferInstance ρ hρ =
          complexifiedFiniteRepresentationLieHom inferInstance σ hσ := by
      subst σ
      rfl
    unfold HasTypeCMetaplecticHighestWeight
    rw [hDifferential hEq hμ hμ']
    exact ⟨v, hv, ht.1, ht.2⟩
  constructor
  · rintro μ hμ ⟨hirr, hgen, hpet⟩ hocc
    let := hirr
    obtain ⟨τ, hτ, m, _, hEq, hm, hrow⟩ := typeC_genuinePetite_multiplicity_table D
      hp (χ ε) (hχ ε) (hχz ε) ε (hsq ε) γ hγ h₀ hadd hper l r hlr c hc hexp hphase hs e he
      hEntry α hsα h0α hα hshort μ hμ hgen hpet hocc
    exact ⟨m, hw (μ := μ) hμ τ hτ hEq m hm, hrow⟩
  · intro m hm
    obtain ⟨τ, hτ, hμ, hi, hg, hpet, hτm, hrow⟩ :=
      exists_typeC_genuinePetite_of_shifted_highestWeight D hp (χ ε) (hχ ε) (hχz ε) ε (hsq ε)
        γ hγ h₀ hadd hper l r hlr c hc hexp hphase hs e he hEntry m hm
    let μ := FDRep.of (scalarCharacterTwist (χ ε) (τ.ρ.comp p))
    have hμ' : IsSmoothFiniteRepresentation (I := I) inferInstance μ.ρ := hμ
    have hocc : Nontrivial (CompactMultiplicity Ã K̃
        (scalarCharacterTwist ((χ ε).comp jM) (Representation.trivial ℂ ↥M̃ ℂ)) μ.ρ) := by
      rcases hrow with ⟨k, hk, _, ⟨f⟩⟩ | ⟨k, hk, _, ⟨f⟩⟩
      · let := signedSubsetRepresentation_irreducible (ι := Idx) k (by simpa using hk)
        exact nontrivial_of_equiv_pullback_irreducible (σ := signedSubsetRepresentation (ι := Idx) k)
          (q := (w).comp qW) f
      · let := twoRowDeletionKernel_irreducible (ι := Idx) (k := k) (by simpa using hk)
        exact nontrivial_of_equiv_pullback_irreducible
          (σ := (twoRowDeletionKernel (ι := Idx) k).toRepresentation)
          (q := SemidirectProduct.rightHom.comp ((w).comp qW)) f
    have hweight := hw (μ := μ) hμ' τ.ρ hτ rfl m hτm
    exact ⟨μ, hμ', ⟨hi, hg, hpet⟩, hocc, hweight, hrow⟩

end Proof

end Langlands.RealCoveringGroups

