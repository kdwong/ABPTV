import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeCSymplecticPetiteTable

/-! # The metaplectic compact table from determinant twists

Home node: `unitary_shimura.metaplectic_determinant_twists`.
-/

noncomputable section

open Matrix Module Set Representation
open scoped BigOperators TensorProduct Manifold ContDiff MonoidAlgebra Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5500000
set_option quotPrecheck false

attribute [local instance] canonicalComplexRealModule canonicalComplexScalarTower
attribute [local instance] LieRing.ofAssociativeRing


attribute [local instance] symplecticExteriorTensorModule symplecticExteriorTensorAddCommGroup

section MetaplecticTable

open RealCoveringGroup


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

/-- The highest weight on the cover is evaluated in the complexified
compact Lie algebra with its chosen diagonal and upper triangular matrices.

Blueprint: unitary_shimura.metaplectic_determinant_twists
-/
abbrev HasTypeCMetaplecticHighestWeight (e : (ℂ ⊗[ℝ] 𝔨̃) ≃ₗ⁅ℂ⁆ L)
    (μ : FDRep ℂ K̃) (hμ : IsSmoothFiniteRepresentation (I := I) inferInstance μ.ρ)
    (weight : Idx → ℂ) : Prop :=
  HasDifferentialHighestWeight inferInstance μ.ρ hμ (fun i ↦ e.symm (Matrix.single i i 1))
    (fun i j ↦ e.symm (Matrix.single i j 1)) (· < ·) weight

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
      (∃ k, k ≤ n + 1 ∧ m = symplecticEvenHighestWeight (!ε) k ∧ Nonempty ((F[χε, μ.ρ]).Equiv
          ((signedSubsetRepresentation (ι := Idx) k).comp ((w).comp qW)))) ∨
      (∃ k, 2 * (k + 1) ≤ n + 1 ∧ m = symplecticBalancedHighestWeight (k + 1) ∧
        Nonempty ((F[χε, μ.ρ]).Equiv ((twoRowDeletionKernel (ι := Idx) k).toRepresentation.comp
            (SemidirectProduct.rightHom.comp ((w).comp qW)))))
    let eligible (μ : FDRep ℂ K̃) (hμ : IsSmoothFiniteRepresentation (I := I) inferInstance μ.ρ) :=
      Representation.IsIrreducible μ.ρ ∧ (preimageCover D K).IsGenuine μ.ρ ∧
        HasRepresentationLevelAtMost inferInstance μ.ρ hμ Y 2
    let occurs (μ : FDRep ℂ K̃) := Nontrivial (CompactMultiplicity Ã K̃
        (scalarCharacterTwist (χε.comp jM) (Representation.trivial ℂ ↥M̃ ℂ)) μ.ρ)
    (∀ (μ : FDRep ℂ K̃) (hμ : IsSmoothFiniteRepresentation (I := I) inferInstance μ.ρ),
      eligible μ hμ → occurs μ →
      ∃ m, HasTypeCMetaplecticHighestWeight D e μ hμ (weight m) ∧ row m μ) ∧
    ∀ m : Idx → ℤ, ((∃ k, k ≤ n + 1 ∧ m = symplecticEvenHighestWeight (!ε) k) ∨
       (∃ k, 2 * (k + 1) ≤ n + 1 ∧ m = symplecticBalancedHighestWeight (k + 1))) →
      ∃ (μ : FDRep ℂ K̃) (hμ : IsSmoothFiniteRepresentation (I := I) inferInstance μ.ρ),
        eligible μ hμ ∧ occurs μ ∧ HasTypeCMetaplecticHighestWeight D e μ hμ (weight m) ∧ row m μ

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

/-- Character twisting and descent preserve the canonical full normalizer multiplicity. -/
private def typeCCharacterTwistMultiplicityEquiv
    {F : Type*} [AddCommGroup F] [Module ℂ F]
    (χ : K̃ →* ℂˣ) (τ : Representation ℂ K F) :
    (F[χ, scalarCharacterTwist χ (τ.comp p)]).Equiv
      ((compactMultiplicityRepresentation (μ := τ)
        (trivial_comp_cartan_inclusion A K)).comp qW) := by
  let Nbase : Subgroup Sp := K ⊓ Subgroup.normalizer (A : Set Sp)
  let Ncover : Subgroup E := K̃ ⊓ Subgroup.normalizer (Ã : Set E)
  have hn : Ncover = Nbase.comap D.proj := by
    change K̃ ⊓ Subgroup.normalizer (Ã : Set E) =
      (K ⊓ Subgroup.normalizer (A : Set Sp)).comap D.proj
    rw [← Subgroup.comap_normalizer_eq_of_surjective A D.surjective, Subgroup.comap_inf]
  let q : ↥Ncover →* ↥Nbase :=
    (D.proj.comp Ncover.subtype).codRestrict Nbase (fun x ↦ hn.le x.property)
  let f := sphericalCompactMultiplicityEquiv_of_surjectiveCartan Ã K̃ A K p
    (D.proj.subgroupComap (A ⊓ K))
    (D.proj.subgroupComap_surjective_of_surjective (A ⊓ K) D.surjective)
    (fun _ ↦ rfl) q qW (fun _ ↦ rfl) (fun _ ↦ rfl) τ
  exact (compactMultiplicityRepresentationEquivCharacterTwist Ã K̃ χ
    (μ := τ.comp p) (trivial_comp_cartan_inclusion Ã K̃) rfl).symm.trans f

/-- The level comparison and the spherical multiplicity table give
exhaustion and existence on the cover, in actual half-integral highest
weights for both signs.

Blueprint: unitary_shimura.metaplectic_determinant_twists
-/
theorem typeCMetaplecticPetiteTable_of_coordinates (hp : IsLocalDiffeomorph I I₀ ∞ p)
    (d : 𝔨̃ ≃ₗ⁅ℝ⁆ 𝔨)
    (hd : ∀ X, d X = LieGroups.homLieDifferential (I := I) (J := I₀) p X)
    (χ : Bool → (K̃ →* ℂˣ)) (hχ : ∀ ε, Continuous (χ ε))
    (hχz : ∀ ε, χ ε (preimageCover D K).z = -1)
    (hsq : ∀ ε u, (χ ε u : ℂ) ^ 2 = if ε then (symplecticCompactDeterminant Idx (p u) : ℂ)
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
  intro ε; dsimp only
  have hχs : ContMDiff I 𝓘(ℝ, ℂ) ∞ (fun u ↦ (χ ε u : ℂ)) :=
    Units.contMDiff_val.comp (TauCeti.Lie.contMDiff_of_continuous_monoidHom (χ ε) (hχ ε))
  let η (j : R) := p ∘ γ j
  have hsη (j : R) : ContMDiff 𝓘(ℝ, ℝ) I₀ ∞ (η j) := hp.contMDiff.comp (hγ j)
  have h0η (j : R) : η j 0 = 1 := by simp [η, h₀]
  let X (j : R) := rootCompactGenerator (I := I₀) (η j) (h0η j)
  choose a ha hdet using fun j ↦ symplecticCompactDeterminant_of_normalizedRootRotation
    (l j) (r j) (hlr j) (η j) (c j) (hc j) (hexp j)
  have hsmall (j : R) : a j = 0 ∨ a j = 1 ∨ a j = -1 := by
    have h := ha j
    split_ifs at h <;> tauto
  let Y (j : R) := rootCompactGenerator (I := I) (γ j) (h₀ j)
  let B (i : Idx) := rootCompactGenerator (I := I) (b i) (hb₀ i)
  have hsign (j : R) (i : Idx)
      (h : (∀ t, η j t = β i t) ∨ ∀ t, η j t = β i (-t)) :
      Y j = B i ∨ Y j = -B i := by
    have h' := rootCompactGenerator_eq_or_neg_of_eq_or_reverse (η j) (β i)
      (h0η j) (typeCCompactCoordinatePhase_zero i) (hs i) h
    have hY : d (Y j) = rootCompactGenerator (I := I₀) (η j) (h0η j) := by
      rw [hd]
      exact (rootCompactGenerator_comp_monoidHom p hp.contMDiff (γ j) (hγ j) (h₀ j)).symm
    have hB : d (B i) = rootCompactGenerator (I := I₀) (β i)
        (typeCCompactCoordinatePhase_zero i) := by
      rw [hd]
      change LieGroups.homLieDifferential (I := I) (J := I₀) p
        (rootCompactGenerator (I := I) (b i) (hb₀ i)) = _
      rw [← rootCompactGenerator_comp_monoidHom p hp.contMDiff (b i) (hb i) (hb₀ i)]
      congr 1
      exact hbp i
    rcases h' with h | h
    · exact Or.inl (d.injective (hY.trans (h.trans hB.symm)))
    · right
      apply d.injective
      rw [map_neg]
      change d (Y j) = -d (B i)
      rw [hY, hB]
      exact h
  have hdetB (i : Idx) (t : ℝ) : (symplecticCompactDeterminant Idx (p (b i t)) : ℂ) =
      Complex.exp (-((1 : ℤ) : ℂ) * Complex.I * (t : ℂ)) := by
    rw [show p (b i t) = β i t from congrFun (hbp i) t]
    simpa only [Int.cast_one, neg_one_mul] using symplecticCompactDeterminant_coordinatePhase i t
  have hcompare {F : Type} [AddCommGroup F] [Module ℂ F]
      (hF : Module.Finite ℂ F) (τ : Representation ℂ K F)
      (hτ : IsSmoothFiniteRepresentation (I := I₀) hF τ)
      (hμ : IsSmoothFiniteRepresentation (I := I) hF (scalarCharacterTwist (χ ε) (τ.comp p))) :
      HasRepresentationLevelAtMost hF (scalarCharacterTwist (χ ε) (τ.comp p)) hμ
        (fun j ↦ rootCompactGenerator (I := I) (γ j) (h₀ j)) 2 ↔
      HasRepresentationLevelAtMost hF τ hτ X 2 ∧
        ∀ i z, (imaginaryFiniteRepresentationDifferential hF τ hτ (Z i)).HasEigenvalue z →
          ‖z + (if ε then 1 else -1) / 2‖ ≤ 2 := by
    let μ := scalarCharacterTwist (χ ε) (τ.comp p)
    let D := imaginaryFiniteRepresentationDifferential hF τ hτ
    have hβiff : HasRepresentationLevelAtMost hF μ hμ B 2 ↔
        0 ≤ (2 : ℝ) ∧ ∀ i z, (D (Z i)).HasEigenvalue z →
          ‖z + (if ε then 1 else -1) / 2‖ ≤ 2 := by
      simpa only [hbp, Int.cast_one] using (hasRepresentationLevelAtMost_halfDeterminant_iff
        p hp.contMDiff hF τ hτ (χ ε) (hχ ε) hμ b hb hb₀ (fun _ : Idx ↦ 1) hdetB ε (hsq ε) 2)
    have hiff := hasRepresentationLevelAtMost_halfDeterminant_iff p hp.contMDiff
      hF τ hτ (χ ε) (hχ ε) hμ γ hγ h₀ a hdet ε (hsq ε) 2
    have hOne (j : R) := hasRepresentationLevelAtMost_halfDeterminant_iff p hp.contMDiff
      hF τ hτ (χ ε) (hχ ε) hμ (fun _ : Unit ↦ γ j) (fun _ ↦ hγ j) (fun _ ↦ h₀ j)
      (fun _ ↦ a j) (fun _ ↦ hdet j) ε (hsq ε) 2
    constructor
    · intro hpet
      refine ⟨hasRepresentationLevelTwo_of_halfDeterminant_twist p hp.contMDiff
        hF τ hτ (χ ε) (hχ ε) hμ γ hγ h₀ hadd hper a hsmall hdet ε (hsq ε) hpet, ?_⟩
      refine (hβiff.mp ?_).2
      refine ⟨hpet.1, fun i z hz ↦ ?_⟩
      obtain ⟨j, hj⟩ := hphase i
      exact representationLevel_bound_of_generator_sign hF μ hμ Y 2 hpet (B i)
        ⟨j, hsign j i (hj.imp (fun h t ↦ congrFun h t) (fun h t ↦ congrFun h t))⟩ z hz
    · rintro ⟨hl, hphaseBound⟩
      have hBμ := hβiff.mpr ⟨hl.1, hphaseBound⟩
      apply hiff.mpr
      refine ⟨hl.1, fun j z hz ↦ ?_⟩
      by_cases h : (l j).elim id id = (r j).elim id id
      · have hσ := hsign j _ (typeC_normalizedLongRootRotation_eq_phase
          (l j) (r j) (hlr j) h (p ∘ γ j) (c j) (hc j) (hexp j))
        have hj : HasRepresentationLevelAtMost hF μ hμ (fun _ : Unit ↦ Y j) 2 :=
          ⟨hl.1, fun _ u hu ↦ representationLevel_bound_of_generator_sign hF μ hμ B 2 hBμ
            (Y j) ⟨_, hσ.imp Eq.symm (fun he ↦ by
              simpa only [neg_neg] using (congrArg Neg.neg he).symm)⟩ u hu⟩
        exact ((hOne j).mp hj).2 () z hz
      · have hzero : a j = 0 := by simpa only [if_neg h] using ha j
        cases ε <;> simpa [hzero] using hl.2 j z hz
  have hw {μ : FDRep ℂ K̃} (hμ : IsSmoothFiniteRepresentation (I := I) inferInstance μ.ρ)
      (τ : Representation ℂ K μ) (hτ : IsSmoothFiniteRepresentation (I := I₀) inferInstance τ)
      (hEq : μ.ρ = scalarCharacterTwist (χ ε) (τ.comp p))
      (m : Idx → ℤ) (hm : HasSymplecticCompactHighestWeight e (FDRep.of τ) hτ m) :
      HasTypeCMetaplecticHighestWeight D ((complexificationLieEquiv d).trans e) μ hμ
        (fun i ↦ (m i : ℂ) + (if ε then 1 else -1) / 2) := by
    obtain ⟨v, hv, hvD, hvU⟩ := hm
    let hμ' : IsSmoothFiniteRepresentation (I := I) inferInstance
        (scalarCharacterTwist (χ ε) (τ.comp p)) := by
      simpa only [← hEq] using hμ
    have ht := metaplectic_highestWeight_of_halfDeterminant p hp.contMDiff d hd e he (χ ε) (hχ ε)
      hχs ε (hsq ε) b hb hb₀ hbp inferInstance τ hτ hμ' m v hvD hvU
    unfold HasTypeCMetaplecticHighestWeight
    refine ⟨v, hv, ?_, ?_⟩
    · simpa only [LieHom.comp_apply, LieEquiv.coe_toLieHom,
        complexifiedFiniteRepresentationLieHom_apply, ← hEq] using ht.1
    · simpa only [LieHom.comp_apply, LieEquiv.coe_toLieHom,
        complexifiedFiniteRepresentationLieHom_apply, ← hEq] using ht.2
  constructor
  · rintro μ hμ ⟨hirr, hgen, hpet⟩ hocc
    let := hirr
    have hχis : ContMDiff I 𝓘(ℝ, ℂ) ∞ (fun u ↦ ((((χ ε)⁻¹) u : ℂˣ) : ℂ)) :=
      Units.contMDiff_val.comp (TauCeti.Lie.contMDiff_of_continuous_monoidHom
        ((χ ε)⁻¹) (continuous_inv.comp (hχ ε)))
    let μ' := scalarCharacterTwist (χ ε)⁻¹ μ.ρ
    letI : Representation.IsIrreducible μ' :=
      scalarCharacterTwist_irreducible (χ ε)⁻¹ μ.ρ hirr
    let z₀ : K̃ := ⟨D.z, by change D.proj D.z ∈ K; rw [D.proj_z]; exact (K).one_mem⟩
    have hgen₀ (v : μ) : μ.ρ z₀ v = -v := hgen v
    have hχ₀ : χ ε z₀ = -1 := hχz ε
    have hfix (z : (p).ker) (v : μ) : μ' z.val v = v := by
      rcases ((preimageCover D K).kernel_iff z.val).mp z.property with hz | hz
      · rw [hz, map_one, Module.End.one_apply]
      · change (↑((χ ε z.val)⁻¹) : ℂ) • μ.ρ z.val v = v
        have hz₀ : z.val = z₀ := hz
        rw [hz₀, hχ₀, hgen₀]
        simp only [inv_neg, inv_one, Units.val_neg, Units.val_one, neg_one_smul, neg_neg]
    obtain ⟨τ, hτirr, hdescent⟩ := exists_irreducible_descend_of_ker_fixed p
      (preimageCover D K).surjective μ' hfix
    let := hτirr
    have hτeq : μ.ρ = scalarCharacterTwist (χ ε) (τ.comp p) := by
      rw [hdescent]
      have hinv : ((χ ε)⁻¹)⁻¹ = χ ε := by
        apply MonoidHom.ext
        intro u
        change ((χ ε u)⁻¹)⁻¹ = χ ε u
        exact inv_inv (χ ε u)
      have hcancel := scalarCharacterTwist_inv_cancel (χ ε)⁻¹ μ.ρ
      rw [hinv] at hcancel
      exact hcancel.symm
    let g : (F[χ ε, μ.ρ]).Equiv
        ((compactMultiplicityRepresentation (μ := τ)
          (trivial_comp_cartan_inclusion A K)).comp qW) := by
      rw [hτeq]
      exact typeCCharacterTwistMultiplicityEquiv D (χ ε) τ
    let hf := isSmoothFiniteRepresentation_scalarCharacterTwist ((χ ε)⁻¹) hχis inferInstance μ.ρ hμ
    have hEq : scalarCharacterTwist (χ ε)⁻¹ μ.ρ = τ.comp p := hdescent.symm
    have hτp : IsSmoothFiniteRepresentation (I := I) inferInstance (τ.comp p) := by
      simpa only [← hEq] using hf
    obtain ⟨hτ, _⟩ := exists_smooth_descend_level_iff_of_localDiffeomorph p
      (preimageCover D K).surjective hp inferInstance τ hτp Y 2
    let hμ' : IsSmoothFiniteRepresentation (I := I) inferInstance (scalarCharacterTwist (χ ε) (τ.comp p)) :=
      by simpa only [← hτeq] using hμ
    have hpet' : HasRepresentationLevelAtMost inferInstance (scalarCharacterTwist (χ ε) (τ.comp p)) hμ' Y 2 :=
      by simpa only [← hτeq, Y] using hpet
    have hlevel := ((hcompare inferInstance τ hτ hμ').mp hpet').1
    let Δ := imaginaryFiniteRepresentationDifferential inferInstance τ hτ
    have hcurve (b : ℝ → K) (hb : ContMDiff 𝓘(ℝ, ℝ) I₀ ∞ b) (h0 : b 0 = 1)
        (h : ∃ j, η j = b ∨ η j = fun t ↦ b (-t)) :
        ∀ z, (Δ (rootCompactGenerator b h0)).HasEigenvalue z → ‖z‖ ≤ 2 := by
      refine representationLevel_bound_of_generator_sign inferInstance τ hτ _ 2 hlevel _ ?_
      obtain ⟨j, hj⟩ := h
      exact ⟨j, rootCompactGenerator_eq_or_neg_of_eq_or_reverse (η j) b (h0η j) h0 hb
        (hj.imp (fun h t ↦ congrFun h t) (fun h t ↦ congrFun h t))⟩
    let := hocc
    have hfτ : Nontrivial (CompactMultiplicity A K (Representation.trivial ℂ ↥(A ⊓ K) ℂ) τ) :=
      g.symm.toLinearEquiv.toEquiv.nontrivial
    let τo : FDRep ℂ K := FDRep.of τ
    let : Representation.IsIrreducible τo.ρ := hτirr
    obtain ⟨m, hrel, hm⟩ := exists_symplecticRelevantWeight_of_spherical_phase_bounds τo hτ e he hs
      (fun i ↦ hcurve (β i) (hs i) (typeCCompactCoordinatePhase_zero i) (hphase i))
      α hsα h0α hα (fun i j hij ↦ hcurve (α i j hij) (hsα i j hij) (h0α i j hij) (hshort i j hij))
      hfτ
    obtain ⟨v, hv, hvD, hvU⟩ := hm
    have hwindow (i : Idx) : |2 * m i + (if ε then 1 else -1)| ≤ 4 := by
      apply (norm_shifted_intCast_le_two_iff ε (m i)).mp
      apply ((hcompare inferInstance τ hτ hμ').mp hpet').2 i (m i : ℂ)
      exact Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.mpr
        ((typeC_matrixDifferential_diagonal inferInstance τ hτ e he i v).symm.trans (hvD i)), hv⟩
    have hm' : HasSymplecticCompactHighestWeight e (FDRep.of τ) hτ m := ⟨v, hv, hvD, hvU⟩
    refine ⟨m, hw (μ := μ) hμ τ hτ hτeq m hm', ?_⟩
    have Hsigned (k : ℕ) (hk : k ≤ n + 1)
        (hweight : HasSymplecticCompactHighestWeight e τo hτ
          (symplecticEvenHighestWeight (!ε) k)) :=
      typeC_sphericalMultiplicity_equiv_of_highestWeight_table e τo hτ hweight
        ((exists_symplecticEven_petite_with_signedSubset_phaseBounds e he hEntry hs
          η hsη h0η l r hlr c hc hexp (!ε) k hk).toTableEntry)
    have hrows :
        (∃ k, k ≤ n + 1 ∧ m = symplecticEvenHighestWeight (!ε) k) ∨
        (∃ k, 2 * k ≤ n + 1 ∧ m = symplecticBalancedHighestWeight k) := by
      rcases hrel with ⟨s, k, hk, rfl⟩ | hb
      · by_cases hz : k = 0
        · subst k
          refine Or.inl ⟨0, Nat.zero_le _, ?_⟩
          funext i
          cases s <;> cases ε <;>
            simp [symplecticEvenHighestWeight, i.isLt.not_ge]
        · have hk0 : 0 < k := Nat.pos_of_ne_zero hz
          have hl : n + 1 - k < n + 1 := by omega
          cases ε <;> cases s
          · have hf := abs_le.mp (hwindow (⟨n + 1 - k, hl⟩ : Idx))
            simp [symplecticEvenHighestWeight] at hf
          · exact Or.inl ⟨k, hk, rfl⟩
          · exact Or.inl ⟨k, hk, rfl⟩
          · have hf := abs_le.mp (hwindow (0 : Idx))
            simp [symplecticEvenHighestWeight, hk0] at hf
      · exact Or.inr hb
    rcases hrows with ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩
    · obtain ⟨f⟩ := Hsigned k hk hm'
      exact Or.inl ⟨k, hk, rfl, ⟨g.trans (compactEquiv_comp f qW)⟩⟩
    · cases k with
      | zero =>
        have hzero : symplecticBalancedHighestWeight (n := n + 1) 0 =
            symplecticEvenHighestWeight (!ε) 0 := by
          funext i
          cases ε <;>
            simp [symplecticEvenHighestWeight, symplecticBalancedHighestWeight, i.isLt.not_ge]
        obtain ⟨f⟩ := Hsigned 0 (Nat.zero_le _) (hzero ▸ hm')
        exact Or.inl ⟨0, Nat.zero_le _, hzero, ⟨g.trans (compactEquiv_comp f qW)⟩⟩
      | succ k =>
        obtain ⟨f⟩ := typeC_sphericalMultiplicity_equiv_of_highestWeight_table e τo hτ hm'
          ((exists_symplecticBalanced_petite_with_twoRow_phaseBounds e he hEntry hs
            η hsη h0η l r hlr c hc hexp k hk).toTableEntry)
        exact Or.inr ⟨k, hk, rfl, ⟨g.trans (compactEquiv_comp f qW)⟩⟩
  · intro m hm
    rcases hm with ⟨k, hk, heq⟩ | ⟨k, hk, heq⟩
    case' inl =>
      obtain ⟨τ, hτ, hτi, hweight, hcompact, ⟨f⟩, hPhase⟩ :=
        exists_symplecticEven_petite_with_signedSubset_phaseBounds
          e he hEntry hs η hsη h0η l r hlr c hc hexp (!ε) k hk
    case' inr =>
      obtain ⟨τ, hτ, hτi, hweight, hcompact, ⟨f⟩, hPhase⟩ :=
        exists_symplecticBalanced_petite_with_twoRow_phaseBounds
          e he hEntry hs η hsη h0η l r hlr c hc hexp k hk
    all_goals
      have hτm : HasSymplecticCompactHighestWeight e τ hτ m := heq.symm ▸ hweight
      have hl := (hasCompactTypeLevelAtMost_mk X 2 τ hτ hτi).mp hcompact.1
      let := hτi
      let μ := scalarCharacterTwist (χ ε) (τ.ρ.comp p)
      have hμ : IsSmoothFiniteRepresentation (I := I) inferInstance μ :=
        isSmoothFiniteRepresentation_scalarCharacterTwist (χ ε) hχs inferInstance _ (hτ.comp p hp.contMDiff)
      have hμi : Representation.IsIrreducible μ :=
        scalarCharacterTwist_irreducible (χ ε) (τ.ρ.comp p)
          ((irreducible_comp_surjective_iff p (preimageCover D K).surjective τ.ρ).mpr hτi)
      have hμg : (preimageCover D K).IsGenuine μ := by
        intro v
        change ((χ ε) (preimageCover D K).z : ℂ) •
          τ.ρ ((preimageCover D K).proj (preimageCover D K).z) v = -v
        rw [(hχz ε), (preimageCover D K).proj_z, map_one]; simp
      have hphaseBound (i : Idx) (z : ℂ)
          (hz : (imaginaryFiniteRepresentationDifferential inferInstance τ.ρ hτ (Z i)).HasEigenvalue z) :
          ‖z + (if ε then 1 else -1) / 2‖ ≤ 2 := by
        have heq : ((complexifiedFiniteRepresentationLieHom inferInstance τ.ρ hτ).comp
            e.symm.toLieHom) (Matrix.single i i 1) =
            imaginaryFiniteRepresentationDifferential inferInstance τ.ρ hτ (Z i) := by
          ext x; exact typeC_matrixDifferential_diagonal inferInstance τ.ρ hτ e he i x
        obtain ⟨a, hlo, hhi, rfl⟩ := hPhase i z (heq.symm ▸ hz)
        apply (norm_shifted_intCast_le_two_iff ε a).mpr
        cases ε <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hlo hhi ⊢ <;>
          rw [abs_le] <;> constructor <;> omega
      have hpet : HasRepresentationLevelAtMost inferInstance μ hμ
          (fun j ↦ rootCompactGenerator (I := I) (γ j) (h₀ j)) 2 :=
        (hcompare inferInstance τ.ρ hτ hμ).mpr ⟨hl, hphaseBound⟩
      let g := typeCCharacterTwistMultiplicityEquiv D (χ ε) τ.ρ
      let μo := FDRep.of μ
      let f' := g.trans (compactEquiv_comp f qW)
      have hocc : Nontrivial (CompactMultiplicity Ã K̃
          (scalarCharacterTwist ((χ ε).comp jM) (Representation.trivial ℂ ↥M̃ ℂ)) μo.ρ) := by
        letI : Finite ↥(A ⊓ K) := finite_typeCCompactCartanIntersection
        letI : Representation.IsIrreducible (Representation.trivial ℂ ↥(A ⊓ K) ℂ) :=
          trivialComplexRepresentation_irreducible
        letI : Nontrivial (CompactMultiplicity A K
            (Representation.trivial ℂ ↥(A ⊓ K) ℂ) τ.ρ) :=
          (nontrivial_compactMultiplicity_iff_contains A K).mpr
            ((compactTypeMk_mem_petiteCompactTypes_iff A K X _ τ hτ hτi).mp hcompact).2
        exact g.toLinearEquiv.toEquiv.nontrivial
      refine ⟨μo, hμ, ⟨hμi, hμg, hpet⟩, hocc,
        hw (μ := μo) hμ τ.ρ hτ rfl m hτm, ?_⟩
    case inl => exact Or.inl ⟨k, hk, heq, ⟨f'⟩⟩
    case inr => exact Or.inr ⟨k, hk, heq, ⟨f'⟩⟩

end Proof

end MetaplecticTable

end Langlands.RealCoveringGroups
