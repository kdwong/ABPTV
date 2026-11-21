import LanglandsLean.RepresentationTheory.RealCoveringGroups.MetaplecticPetiteWeights
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeCMetaplecticLevel
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SphericalCentralQuotient
import TauCeti.Geometry.Lie.AutomaticSmoothness

/-!
Home node: unitary_shimura.metaplectic_determinant_twists.

# The petite metaplectic table
-/

noncomputable section

open Matrix Module RealCoveringGroup
open scoped ContDiff Manifold Matrix.Norms.Operator TensorProduct IsMulCommutative

namespace Langlands.RealCoveringGroups

set_option quotPrecheck false
attribute [local instance] LieRing.ofAssociativeRing

variable {n : ℕ} {EU HU U E H R : Type*} [Group U]
  [TopologicalSpace U] [T2Space U] [NormedAddCommGroup EU] [NormedSpace ℝ EU]
  [FiniteDimensional ℝ EU] [CompleteSpace EU] [TopologicalSpace HU]
  {IU : ModelWithCorners ℝ EU HU}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [ChartedSpace H ↥(symplecticOrthogonalSubgroup (Fin (n + 1)))]
  [LieGroup I ∞ ↥(symplecticOrthogonalSubgroup (Fin (n + 1)))]
  [CompactSpace ↥(symplecticOrthogonalSubgroup (Fin (n + 1)))]
  [T2Space ↥(symplecticOrthogonalSubgroup (Fin (n + 1)))]
  [ConnectedSpace ↥(symplecticOrthogonalSubgroup (Fin (n + 1)))]

local notation "J" => Fin (n + 1)
local notation "Sp" => symplecticGroup J ℝ
local notation "K" => symplecticOrthogonalSubgroup J
local notation "A" => symplecticDiagonalMatrixSubgroup J
local notation "β" => (typeCCompactCoordinatePhase (ι := J))
local notation "Z" => (fun i : J ↦ rootCompactGenerator (I := I) (β i)
  (typeCCompactCoordinatePhase_zero i))
local notation "L" => Matrix J J ℂ
local notation "root" => (symplecticMatrixRootVector (ι := J))

variable (C : AlgebraicDoubleCover (symplecticGroup (Fin (n + 1)) ℝ) U)
local notation "K̃" => Subgroup.comap C.proj K
local notation "Ã" => Subgroup.comap C.proj A
local notation "M̃" => (Ã ⊓ K̃)
local notation "jM" => (Subgroup.inclusion (inf_le_right : M̃ ≤ K̃))
local notation "pK" => (C.proj.subgroupComap K)
local notation "w" => (typeCCompactWeylEquiv (ι := J)).toMonoidHom
local notation "T[" k "]" => (signedSubsetRepresentation (ι := J) k).comp w
local notation "T₂[" k "]" => (twoRowDeletionKernel (ι := J) k).toRepresentation.comp
  (SemidirectProduct.rightHom.comp w)
local notation "q" => (normalizerQuotientComapEquiv C.proj C.surjective A K).toMonoidHom
local notation "triv" => (Representation.trivial ℂ ↥K̃ ℂ)
local notation "F[" χ "," ρ "]" => compactMultiplicityRepresentation (μ := ρ)
  (show (scalarCharacterTwist χ triv).comp jM =
    scalarCharacterTwist ((χ).comp jM)
      (Representation.trivial ℂ ↥M̃ ℂ) from rfl)

variable [IU.Boundaryless]
  [ChartedSpace HU ↥((symplecticOrthogonalSubgroup (Fin (n + 1))).comap C.proj)]
  [LieGroup IU ∞ ↥((symplecticOrthogonalSubgroup (Fin (n + 1))).comap C.proj)]

private local instance : LieGroup I (minSmoothness ℝ 3) ↥K :=
  LieGroup.of_le (n := ∞) (by rw [minSmoothness_of_isRCLikeNormedField]; exact ENat.LEInfty.out)

private local instance (V : Type*) [AddCommGroup V] [Module ℂ V] : Module ℝ V :=
  Module.restrictScalars ℝ ℂ V
private local instance (V : Type*) [AddCommGroup V] [Module ℂ V] : IsScalarTower ℝ ℂ V :=
  IsScalarTower.restrictScalars ℝ ℂ V

private theorem compactProjection_surjective : Function.Surjective pK := by
  intro k
  obtain ⟨u, hu⟩ := C.surjective k.val
  exact ⟨⟨u, show C.proj u ∈ K by simpa only [hu] using k.property⟩, Subtype.ext hu⟩

private def pullbackRepresentationEquiv {P Q V₁ V₂ : Type*} [Group P] [Group Q]
    [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
    {ρ : Representation ℂ Q V₁} {σ : Representation ℂ Q V₂}
    (f : ρ.Equiv σ) (r : P →* Q) : Representation.Equiv (ρ.comp r) (σ.comp r) :=
  Representation.Equiv.mk (ρ := ρ.comp r) (σ := σ.comp r) f.toLinearEquiv
    (fun x ↦ f.isIntertwining' (r x))

private theorem level_iff_of_representation_eq (V : Type*) [AddCommGroup V] [Module ℂ V]
    {ρ σ : Representation ℂ K̃ V} (h : ρ = σ) (hV : Module.Finite ℂ V)
    (hρ : IsSmoothFiniteRepresentation (I := IU) hV ρ)
    (hσ : IsSmoothFiniteRepresentation (I := IU) hV σ)
    (Y : R → GroupLieAlgebra IU K̃) :
    HasRepresentationLevelAtMost hV ρ hρ Y 2 ↔ HasRepresentationLevelAtMost hV σ hσ Y 2 := by
  subst σ
  rfl

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3900000 in
/-- Every genuine petite compact representation containing the specified
determinant half-character of the finite Cartan lies in one of the signed
subset or two-row families. The Weyl representation is the entire
multiplicity on the literal covering normalizer quotient.

Blueprint: unitary_shimura.metaplectic_determinant_twists
-/
theorem typeC_genuinePetite_multiplicity_table
    (hp : IsLocalDiffeomorph IU I ∞ pK)
    (χ : K̃ →* ℂˣ) (hχ : Continuous χ)
    (hχz : χ (preimageCover C K).z = -1)
    (positive : Bool) (hsq : ∀ u, (χ u : ℂ) ^ 2 =
      if positive then (symplecticCompactDeterminant J (pK u) : ℂ)
      else ((symplecticCompactDeterminant J (pK u) : ℂ))⁻¹)
    (γ : R → ℝ → K̃) (hγ : ∀ j, ContMDiff 𝓘(ℝ, ℝ) IU ∞ (γ j))
    (h₀ : ∀ j, γ j 0 = 1) (hadd : ∀ j s t, γ j (s + t) = γ j s * γ j t)
    (hper : ∀ j, pK (γ j (2 * Real.pi)) = 1)
    (l r : R → J ⊕ J) (hlr : ∀ j, l j ≠ r j) (c : R → ℝ) (hc : ∀ j, c j ≠ 0)
    (hexp : ∀ j t, (pK (γ j t)).val.val = NormedSpace.exp (t •
      (c j • root (l j) (r j) - (c j)⁻¹ • root (r j) (l j))))
    (hphase : ∀ i : J, ∃ j, pK ∘ γ j = β i ∨ pK ∘ γ j = fun t ↦ β i (-t))
    (hs : ∀ i, ContMDiff 𝓘(ℝ, ℝ) I ∞ (β i))
    (e : (ℂ ⊗[ℝ] GroupLieAlgebra I K) ≃ₗ⁅ℂ⁆ L)
    (he : ∀ i, e (Complex.I ⊗ₜ[ℝ] Z i) = Matrix.single i i 1)
    (hEntry : ∀ x y, ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun g : K ↦ g.val.val x y))
    (α : ∀ i j : J, i ≠ j → ℝ → K)
    (hsα : ∀ i j hij, ContMDiff 𝓘(ℝ, ℝ) I ∞ (α i j hij))
    (h0α : ∀ i j hij, α i j hij 0 = 1)
    (hα : ∀ i j hij t, (α i j hij t).val =
      symplecticBlockInclusion (symplecticPairEquiv i j hij) (symplecticPlaneRotation t))
    (hshort : ∀ i j hij, ∃ a, pK ∘ γ a = α i j hij ∨ pK ∘ γ a = fun t ↦ α i j hij (-t))
    (μ : FDRep ℂ K̃) [Representation.IsIrreducible μ.ρ]
    (hμ : IsSmoothFiniteRepresentation (I := IU) inferInstance μ.ρ)
    (hgen : (preimageCover C K).IsGenuine μ.ρ)
    (hpet : HasRepresentationLevelAtMost inferInstance μ.ρ hμ
      (fun j ↦ rootCompactGenerator (I := IU) (γ j) (h₀ j)) 2)
    (hocc : Nontrivial (CompactMultiplicity Ã K̃
      (scalarCharacterTwist ((χ).comp jM)
        (Representation.trivial ℂ ↥M̃ ℂ)) μ.ρ)) :
    ∃ (τ : Representation ℂ K μ) (hτ : IsSmoothFiniteRepresentation (I := I) inferInstance τ)
      (m : J → ℤ),
      Representation.IsIrreducible τ ∧ μ.ρ = scalarCharacterTwist χ (τ.comp pK) ∧
      HasSymplecticCompactHighestWeight e (FDRep.of τ) hτ m ∧
      ((∃ k, k ≤ n + 1 ∧ m = symplecticEvenHighestWeight (!positive) k ∧
        Nonempty ((F[χ, μ.ρ]).Equiv ((T[k]).comp q))) ∨
       (∃ k, 2 * (k + 1) ≤ n + 1 ∧ m = symplecticBalancedHighestWeight (k + 1) ∧
        Nonempty ((F[χ, μ.ρ]).Equiv ((T₂[k]).comp q)))) := by
  classical
  let : IsTopologicalGroup K̃ := topologicalGroup_of_lieGroup IU ∞
  have hχis : ContMDiff IU 𝓘(ℝ, ℂ) ∞ (fun u ↦ (((χ⁻¹) u : ℂˣ) : ℂ)) :=
    Units.contMDiff_val.comp (TauCeti.Lie.contMDiff_of_continuous_monoidHom
      (χ⁻¹) (continuous_inv.comp hχ))
  have hcentral : C.proj.ker ≤ Subgroup.center U := by
    intro u hu
    rcases (C.kernel_iff u).mp hu with rfl | rfl
    · exact Subgroup.one_mem _
    · exact Subgroup.mem_center_iff.mpr (fun x ↦ (C.z_central x).symm)
  obtain ⟨τ, hτirr, hτeq, ⟨g⟩⟩ := exists_covering_characterTwist_descend_with_weylMultiplicity
    C.proj C.surjective A K hcentral χ μ.ρ
    (compactCover_kernel_action_eq_genuine_character C K μ.ρ hgen χ hχz)
  let := hτirr
  let hf := isSmoothFiniteRepresentation_scalarCharacterTwist (χ⁻¹) hχis inferInstance μ.ρ hμ
  have hEq : scalarCharacterTwist χ⁻¹ μ.ρ = τ.comp pK := by
    rw [hτeq]
    ext u v
    change ((((χ u)⁻¹ : ℂˣ) : ℂ) • ((χ u : ℂ) • τ (pK u) v)) = _
    rw [smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]
    rfl
  have hτp : IsSmoothFiniteRepresentation (I := IU) inferInstance (τ.comp pK) := hEq ▸ hf
  let Y := fun j ↦ rootCompactGenerator (I := IU) (γ j) (h₀ j)
  obtain ⟨hτ, _⟩ := exists_smooth_descend_level_iff_of_localDiffeomorph pK
    (compactProjection_surjective C) hp inferInstance τ hτp Y 2
  let hμ' : IsSmoothFiniteRepresentation (I := IU) inferInstance (scalarCharacterTwist χ (τ.comp pK)) :=
    hτeq ▸ hμ
  have hpet' : HasRepresentationLevelAtMost inferInstance (scalarCharacterTwist χ (τ.comp pK)) hμ' Y 2 :=
    (level_iff_of_representation_eq C μ hτeq inferInstance hμ hμ' Y).mp hpet
  let η (j : R) := pK ∘ γ j
  have hsη (j : R) : ContMDiff 𝓘(ℝ, ℝ) I ∞ (η j) := hp.contMDiff.comp (hγ j)
  have h0η (j : R) : η j 0 = 1 := by simp [η, h₀]
  choose a ha hdet using fun j ↦ symplecticCompactDeterminant_of_normalizedRootRotation
    (l j) (r j) (hlr j) (η j) (c j) (hc j) (hexp j)
  have hsmall (j : R) : a j = 0 ∨ a j = 1 ∨ a j = -1 := by
    specialize ha j
    split_ifs at ha with h
    · exact Or.inr ha
    · exact Or.inl ha
  have hlevel := hasRepresentationLevelTwo_of_halfDeterminant_twist pK hp.contMDiff
    inferInstance τ hτ χ hχ hμ' γ hγ h₀ hadd hper a hsmall hdet positive hsq hpet'
  let D := imaginaryFiniteRepresentationDifferential inferInstance τ hτ
  have hcurve (b : ℝ → K) (hb : ContMDiff 𝓘(ℝ, ℝ) I ∞ b) (h0 : b 0 = 1)
      (h : ∃ j, η j = b ∨ η j = fun t ↦ b (-t)) :
      ∀ z, (D (rootCompactGenerator b h0)).HasEigenvalue z → ‖z‖ ≤ 2 := by
    rintro z hz
    obtain ⟨j, hj | hj⟩ := h
    · apply hlevel.2 j z
      change (D (rootCompactGenerator (η j) (h0η j))).HasEigenvalue z
      simpa only [rootCompactGenerator_eq_mfderiv, hj] using hz
    · have hX : rootCompactGenerator (I := I) (η j) (h0η j) = -rootCompactGenerator b h0 := by
        rw [← rootCompactGenerator_reverse b hb h0]
        simp only [rootCompactGenerator_eq_mfderiv, hj]
      have heig : (D (rootCompactGenerator (η j) (h0η j))).HasEigenvalue (-z) := by
        rw [hX]
        dsimp only [D]
        rw [imaginaryFiniteRepresentationDifferential_neg]
        exact Module.End.hasEigenvalue_neg_iff.mpr (by simpa only [neg_neg] using hz)
      simpa only [norm_neg] using hlevel.2 j (-z) heig
  let := hocc
  have hfτ : Nontrivial (CompactMultiplicity A K
      (Representation.trivial ℂ ↥(A ⊓ K) ℂ) τ) := by
    obtain ⟨x, y, hxy⟩ := exists_pair_ne (CompactMultiplicity Ã K̃
      (scalarCharacterTwist (χ.comp jM) (Representation.trivial ℂ ↥M̃ ℂ)) μ.ρ)
    exact ⟨⟨g x, g y, fun heq ↦ hxy (g.injective heq)⟩⟩
  let τo : FDRep ℂ K := FDRep.of τ
  let : Representation.IsIrreducible τo.ρ := hτirr
  obtain ⟨m, hrel, hm⟩ := exists_symplecticRelevantWeight_of_spherical_phase_bounds
    τo hτ e he hs
    (fun i ↦ hcurve (β i) (hs i) (typeCCompactCoordinatePhase_zero i) (hphase i))
    α hsα h0α hα (fun i j hij ↦ hcurve (α i j hij) (hsα i j hij) (h0α i j hij) (hshort i j hij))
    hfτ
  obtain ⟨v, hv, hvD, hvU⟩ := hm
  have hwindow := ((typeC_halfDeterminant_petite_iff pK hp.contMDiff inferInstance τ hτ χ hχ
    positive hsq hμ' γ hγ h₀ hadd hper l r hlr c hc hexp hphase hs e he m v hv hvD hvU).mp hpet').2
  have hm' : HasSymplecticCompactHighestWeight e (FDRep.of τ) hτ m := ⟨v, hv, hvD, hvU⟩
  refine ⟨τ, hτ, m, hτirr, hτeq, hm', ?_⟩
  rcases symplectic_multiplicity_of_metaplectic_highestWeight e he hEntry hs
    η hsη h0η l r hlr c hc hexp τo hτ positive m hm' hrel hwindow with
    ⟨k, hk, heq, ⟨f⟩⟩ | ⟨k, hk, heq, ⟨f⟩⟩
  · exact Or.inl ⟨k, hk, heq, ⟨g.trans (pullbackRepresentationEquiv f q)⟩⟩
  · exact Or.inr ⟨k, hk, heq, ⟨g.trans (pullbackRepresentationEquiv f q)⟩⟩


private theorem isIrreducible_twist_comp_of_surjective
    {K₀ U₀ V : Type*} [Group K₀] [Group U₀] [AddCommGroup V] [Module ℂ V]
    (p : U₀ →* K₀) (hp : Function.Surjective p)
    (χ : U₀ →* ℂˣ) (τ : Representation ℂ K₀ V) [Representation.IsIrreducible τ] :
    Representation.IsIrreducible (scalarCharacterTwist χ (τ.comp p)) := by
  let e : Subrepresentation (scalarCharacterTwist χ (τ.comp p)) ≃o Subrepresentation τ :=
    { toFun := fun S ↦
        ⟨S.toSubmodule, fun k v hv ↦ by
          obtain ⟨u, rfl⟩ := hp k
          have h := S.toSubmodule.smul_mem (((χ u)⁻¹ : ℂˣ) : ℂ)
            (S.apply_mem_toSubmodule u hv)
          change (((χ u)⁻¹ : ℂˣ) : ℂ) • ((χ u : ℂ) • τ (p u) v) ∈ S.toSubmodule at h
          rwa [smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul] at h⟩
      invFun := fun S ↦ ⟨S.toSubmodule, fun u _ hv ↦
        S.toSubmodule.smul_mem (χ u : ℂ) (S.apply_mem_toSubmodule (p u) hv)⟩
      left_inv := fun _ ↦ Subrepresentation.toSubmodule_injective rfl
      right_inv := fun _ ↦ Subrepresentation.toSubmodule_injective rfl
      map_rel_iff' := Iff.rfl }
  exact e.isSimpleOrder_iff.mpr inferInstance

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3200000 in
/-- Every weight in the signed subset and two-row part of the table is
realized by a genuine petite determinant twist, with the full Weyl
multiplicity specified by the corresponding linear representation.

Blueprint: unitary_shimura.metaplectic_determinant_twists
-/
theorem exists_typeC_genuinePetite_of_shifted_highestWeight
    (hp : IsLocalDiffeomorph IU I ∞ pK)
    (χ : K̃ →* ℂˣ) (hχ : Continuous χ)
    (hχz : χ (preimageCover C K).z = -1)
    (positive : Bool) (hsq : ∀ u, (χ u : ℂ) ^ 2 =
      if positive then (symplecticCompactDeterminant J (pK u) : ℂ)
      else ((symplecticCompactDeterminant J (pK u) : ℂ))⁻¹)
    (γ : R → ℝ → K̃) (hγ : ∀ j, ContMDiff 𝓘(ℝ, ℝ) IU ∞ (γ j))
    (h₀ : ∀ j, γ j 0 = 1) (hadd : ∀ j s t, γ j (s + t) = γ j s * γ j t)
    (hper : ∀ j, pK (γ j (2 * Real.pi)) = 1)
    (l r : R → J ⊕ J) (hlr : ∀ j, l j ≠ r j) (c : R → ℝ) (hc : ∀ j, c j ≠ 0)
    (hexp : ∀ j t, (pK (γ j t)).val.val = NormedSpace.exp (t •
      (c j • root (l j) (r j) - (c j)⁻¹ • root (r j) (l j))))
    (hphase : ∀ i : J, ∃ j, pK ∘ γ j = β i ∨ pK ∘ γ j = fun t ↦ β i (-t))
    (hs : ∀ i, ContMDiff 𝓘(ℝ, ℝ) I ∞ (β i))
    (e : (ℂ ⊗[ℝ] GroupLieAlgebra I K) ≃ₗ⁅ℂ⁆ L)
    (he : ∀ i, e (Complex.I ⊗ₜ[ℝ] Z i) = Matrix.single i i 1)
    (hEntry : ∀ x y, ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun g : K ↦ g.val.val x y))
    (m : J → ℤ)
    (hm : (∃ k, k ≤ n + 1 ∧ m = symplecticEvenHighestWeight (!positive) k) ∨
      (∃ k, 2 * (k + 1) ≤ n + 1 ∧ m = symplecticBalancedHighestWeight (k + 1))) :
    ∃ (τ : FDRep ℂ K) (hτ : IsSmoothFiniteRepresentation (I := I) inferInstance τ.ρ),
      let μ := scalarCharacterTwist χ (τ.ρ.comp pK)
      ∃ hμ : IsSmoothFiniteRepresentation (I := IU) inferInstance μ,
        Representation.IsIrreducible μ ∧ (preimageCover C K).IsGenuine μ ∧
        HasRepresentationLevelAtMost inferInstance μ hμ
          (fun j ↦ rootCompactGenerator (I := IU) (γ j) (h₀ j)) 2 ∧
        HasSymplecticCompactHighestWeight e τ hτ m ∧
        ((∃ k, k ≤ n + 1 ∧ m = symplecticEvenHighestWeight (!positive) k ∧
            Nonempty ((F[χ, μ]).Equiv ((T[k]).comp q))) ∨
         (∃ k, 2 * (k + 1) ≤ n + 1 ∧ m = symplecticBalancedHighestWeight (k + 1) ∧
            Nonempty ((F[χ, μ]).Equiv ((T₂[k]).comp q)))) := by
  classical
  let : IsTopologicalGroup K̃ := topologicalGroup_of_lieGroup IU ∞
  have hχs : ContMDiff IU 𝓘(ℝ, ℂ) ∞ (fun u ↦ (χ u : ℂ)) :=
    Units.contMDiff_val.comp (TauCeti.Lie.contMDiff_of_continuous_monoidHom χ hχ)
  let η (j : R) := pK ∘ γ j
  have hsη (j : R) : ContMDiff 𝓘(ℝ, ℝ) I ∞ (η j) := hp.contMDiff.comp (hγ j)
  have h0η (j : R) : η j 0 = 1 := by simp [η, h₀]
  let X (j : R) := rootCompactGenerator (I := I) (η j) (h0η j)
  have hrow : ∃ (τ : FDRep ℂ K) (hτ : IsSmoothFiniteRepresentation (I := I) inferInstance τ.ρ),
      Representation.IsIrreducible τ.ρ ∧ HasSymplecticCompactHighestWeight e τ hτ m ∧
      HasRepresentationLevelAtMost inferInstance τ.ρ hτ X 2 := by
    rcases hm with ⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩
    · obtain ⟨τ, hτ, hi, hm, hl, _⟩ := exists_symplecticEven_petite_with_signedSubset
        e he hEntry hs η hsη h0η l r hlr c hc hexp (!positive) k hk
      exact ⟨τ, hτ, hi, hm, (hasCompactTypeLevelAtMost_mk X 2 τ hτ hi).mp hl.1⟩
    · obtain ⟨τ, hτ, hi, hm, hl, _⟩ := exists_symplecticBalanced_petite_with_twoRow
        e he hEntry hs η hsη h0η l r hlr c hc hexp k hk
      exact ⟨τ, hτ, hi, hm, (hasCompactTypeLevelAtMost_mk X 2 τ hτ hi).mp hl.1⟩
  have hm' : IsSymplecticRelevantWeight m ∧
      ∀ i, |2 * m i + (if positive then 1 else -1)| ≤ 4 :=
    (symplecticRelevantWeight_metaplectic_window_iff positive m).mpr
      (hm.imp id (fun ⟨k, hk, h⟩ ↦ ⟨k + 1, hk, h⟩))
  obtain ⟨τ, hτ, hτi, hτm, hl⟩ := hrow
  let := hτi
  let μ := scalarCharacterTwist χ (τ.ρ.comp pK)
  have hμ : IsSmoothFiniteRepresentation (I := IU) inferInstance μ :=
    isSmoothFiniteRepresentation_scalarCharacterTwist χ hχs inferInstance _ (hτ.comp pK hp.contMDiff)
  have hμi : Representation.IsIrreducible μ :=
    isIrreducible_twist_comp_of_surjective pK (compactProjection_surjective C) χ τ.ρ
  have hμg : (preimageCover C K).IsGenuine μ := by
    intro v
    change (χ (preimageCover C K).z : ℂ) • τ.ρ ((preimageCover C K).proj (preimageCover C K).z) v =
      -v
    rw [hχz, (preimageCover C K).proj_z, map_one]
    simp
  obtain ⟨v, hv, hvD, hvU⟩ := hτm
  have hpet : HasRepresentationLevelAtMost inferInstance μ hμ
      (fun j ↦ rootCompactGenerator (I := IU) (γ j) (h₀ j)) 2 :=
    (typeC_halfDeterminant_petite_iff pK hp.contMDiff inferInstance τ.ρ hτ χ hχ
      positive hsq hμ γ hγ h₀ hadd hper l r hlr c hc hexp hphase hs e he m v hv hvD hvU).mpr
      ⟨hl, hm'.2⟩
  let := hμi
  have hcentral : C.proj.ker ≤ Subgroup.center U := by
    intro u hu
    rcases (C.kernel_iff u).mp hu with rfl | rfl
    · exact Subgroup.one_mem _
    · exact Subgroup.mem_center_iff.mpr (fun x ↦ (C.z_central x).symm)
  obtain ⟨τ', _, hτ', ⟨g⟩⟩ := exists_covering_characterTwist_descend_with_weylMultiplicity
    C.proj C.surjective A K hcentral χ μ
    (compactCover_kernel_action_eq_genuine_character C K μ hμg χ hχz)
  have hsame : τ' = τ.ρ := by
    ext k x
    obtain ⟨u, rfl⟩ := compactProjection_surjective C k
    have h := congrArg (fun σ : Representation ℂ K̃ τ ↦ σ u x) hτ'
    change (χ u : ℂ) • τ.ρ (pK u) x = (χ u : ℂ) • τ' (pK u) x at h
    exact (smul_right_injective τ (Units.ne_zero (χ u)) h).symm
  subst τ'
  refine ⟨τ, hτ, hμ, hμi, hμg, hpet, ⟨v, hv, hvD, hvU⟩, ?_⟩
  rcases symplectic_multiplicity_of_metaplectic_highestWeight e he hEntry hs
    η hsη h0η l r hlr c hc hexp τ hτ positive m ⟨v, hv, hvD, hvU⟩ hm'.1 hm'.2 with
    ⟨k, hk, heq, ⟨f⟩⟩ | ⟨k, hk, heq, ⟨f⟩⟩
  · exact Or.inl ⟨k, hk, heq, ⟨g.trans (pullbackRepresentationEquiv f q)⟩⟩
  · exact Or.inr ⟨k, hk, heq, ⟨g.trans (pullbackRepresentationEquiv f q)⟩⟩

end Langlands.RealCoveringGroups
