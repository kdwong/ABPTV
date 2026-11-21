import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeACompactCayleyAtlas
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeACayleyRotations
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeACompactPlaneSpectrum
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeACompactConnected
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAPairedPlaneMultiplicity
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAHighestWeightPairing
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactRotationLevelRestriction
import LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizerCorrespondence

/-! # Spherical irreducibility of a level-two orthogonal factor -/

noncomputable section

open Matrix Representation
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

attribute [local instance] LieRing.ofAssociativeRing
open scoped SpecialOrthogonalCayley

variable {J β X : Type*} [Fintype J] [DecidableEq J] [LinearOrder J]
  [Fintype β] [DecidableEq β]
  [AddCommGroup X] [Module ℂ X] [Module ℝ X] [IsScalarTower ℝ ℂ X]

local notation "SO" => (Matrix.specialOrthogonalGroup J ℝ : Type _)
local notation "A" => specialLinearDiagonalCartan J
local notation "K" => specialLinearOrthogonalSubgroup J
local notation "S" => LieSubalgebra.toSubmodule (LieAlgebra.Orthogonal.so J ℝ)
local notation "Iₛ" => 𝓘(ℝ, ↥S)
local notation "N" => (K ⊓ Subgroup.normalizer (A : Set (Matrix.SpecialLinearGroup J ℝ)))
set_option quotPrecheck false in
local notation "M" => (A).subgroupOf N
local notation "rN" => (typeACompactNormalizerToOrthogonal (ι := J))
local notation "eK" => (specialOrthogonalEquivSpecialLinearOrthogonalSubgroup (ι := J))
set_option quotPrecheck false in
local notation "sph[" ρ "]" =>
  normalizerMultiplicityRepresentation M (MonoidHom.comp ρ rN) (Representation.trivial ℂ ↥N ℂ)
set_option quotPrecheck false in
local notation "deleteType[" k "]" => (twoRowDeletionKernel (ι := J) k).toRepresentation.comp
  (typeACompactWeylEquiv (ι := J)).toMonoidHom

local instance cayleySphericalRegularity : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

set_option backward.isDefEq.respectTransparency false in
omit [LinearOrder J] in
private theorem exists_typeACompactCayleyLieEquiv_so :
    let := typeACompactCayleyChartedSpace (J := J)
    let := typeACompactCayleyLieGroup (J := J)
    ∃ D : GroupLieAlgebra Iₛ ↥K ≃ₗ⁅ℝ⁆ LieAlgebra.Orthogonal.so J ℝ,
      ∀ (η : ℝ → K) (_ : ContMDiff 𝓘(ℝ, ℝ) Iₛ ∞ η) (h₀ : η 0 = 1) a b,
        HasDerivAt (fun t ↦ (η t).val.val a b)
          ((D (rootCompactGenerator η h₀) : Matrix J J ℝ) a b) 0 := by
  let := typeACompactCayleyChartedSpace (J := J)
  let := typeACompactCayleyLieGroup (J := J)
  let : CompleteSpace ↥S := FiniteDimensional.complete ℝ _
  have hto := contMDiff_typeACompactCayley_to_specialOrthogonal (J := J)
  have hfrom := contMDiff_specialOrthogonal_to_typeACompactCayley (J := J)
  obtain ⟨D, hD⟩ := exists_specialOrthogonalCayleyLieEquiv_so (J := J)
  let F := LieGroups.equivLieEquiv (eK).symm hto hfrom
  refine ⟨F.trans D, fun η hs h₀ a b ↦ ?_⟩
  let γ := (eK).symm ∘ η
  have hγ₀ : γ 0 = 1 := by
    change (eK).symm (η 0) = 1
    rw [h₀, map_one]
  have hc := mfderiv_comp (I := 𝓘(ℝ, ℝ)) (I' := Iₛ) (I'' := Iₛ) (0 : ℝ)
    (hto.mdifferentiableAt (by simp)) (hs.mdifferentiableAt (by simp))
  rw [h₀] at hc
  have hZ : F (rootCompactGenerator η h₀) = mfderiv 𝓘(ℝ, ℝ) Iₛ γ 0 (1 : ℝ) := by
    rw [rootCompactGenerator_eq_mfderiv]
    exact (DFunLike.congr_fun hc (1 : ℝ)).symm
  have hd : HasDerivAt (fun t ↦ (γ t).val) ((F.trans D) (rootCompactGenerator η h₀)).val 0 := by
    change HasDerivAt _ (D (F (rootCompactGenerator η h₀))).val 0
    rw [hD, hZ]
    exact hasDerivAt_specialOrthogonalCayley_curve γ (hto.comp hs) hγ₀
  let L : Matrix J J ℝ →L[ℝ] ℝ := (Matrix.entryLinearMap ℝ ℝ a b).toContinuousLinearMap
  have heq : (fun t ↦ (γ t).val a b) = fun t ↦ (η t).val.val a b :=
    funext fun t ↦ congrArg (fun x : K ↦ x.val.val a b) ((eK).apply_symm_apply (η t))
  rw [← heq]
  exact L.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hd

/-- An equivalence to a representation with trivial action gives trivial action.

Blueprint: unitary_shimura.type_a_spherical_petite_realization
-/
theorem representation_eq_one_of_equiv {H V W : Type*} [Monoid H]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {r : Representation ℂ H V} {s : Representation ℂ H W}
    (e : Representation.Equiv r s) (hs : s = 1) : r = 1 := by
  apply MonoidHom.ext
  intro g
  apply LinearMap.ext
  intro v
  let f := e.toIntertwiningMap
  have hf : Function.Injective f := e.injective
  apply hf
  simpa only [MonoidHom.one_apply, Module.End.one_apply, hs] using
    f.isIntertwining r s g v

variable [Nonempty J]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- If a smooth irreducible special orthogonal representation has level at most
two on one coordinate plane, its nonzero type A spherical multiplicity is
irreducible and is either trivial or a two-row deletion representation.

Blueprint: unitary_shimura.type_a_spherical_petite_realization
-/
theorem typeAOrthogonalSphericalMultiplicity_classEquiv_of_reference_bound
    (f : Fin 2 ⊕ β ≃ J) (hX : Module.Finite ℂ X)
    (ρ : Representation ℂ SO X) [Representation.IsIrreducible ρ]
    (hs : IsSmoothFiniteRepresentation (I := Iₛ) hX ρ)
    [Nontrivial (NormalizerMultiplicity M (ρ.comp rN) (Representation.trivial ℂ ↥N ℂ))]
    (hl : ∀ z, (imaginaryFiniteRepresentationDifferential hX ρ hs
      (rootCompactGenerator (I := Iₛ) (typeACompactPlaneRotation f)
        (typeACompactPlaneRotation_zero f))).HasEigenvalue z → ‖z‖ ≤ 2) :
    Representation.IsIrreducible sph[ρ] ∧ (sph[ρ] = 1 ∨
      ∃ k, 2 * (k + 1) ≤ Fintype.card J ∧
        Nonempty (Representation.Equiv sph[ρ] deleteType[k])) := by
  let := typeACompactCayleyChartedSpace (J := J)
  let := typeACompactCayleyLieGroup (J := J)
  let := compactSpace_typeACompactCayley (J := J)
  let := pathConnectedSpace_specialLinearOrthogonalSubgroup (J := J)
  let ρ' := ρ.comp (eK).symm.toMonoidHom
  have hto := contMDiff_typeACompactCayley_to_specialOrthogonal (J := J)
  have hfrom := contMDiff_specialOrthogonal_to_typeACompactCayley (J := J)
  let hs' := hs.comp (eK).symm.toMonoidHom hto
  let : Representation.IsIrreducible ρ' :=
    (irreducible_comp_surjective_iff (eK).symm.toMonoidHom (eK).symm.surjective ρ).mpr inferInstance
  let S' := compactMultiplicityRepresentation (μ := ρ') (trivial_comp_cartan_inclusion A K)
  let E : Representation.Equiv sph[ρ] S' :=
    compactMultiplicityRepresentationEquivNormalizer (μ := ρ')
      (trivial_comp_cartan_inclusion A K)
  let : Nontrivial (CompactMultiplicity A K (Representation.trivial ℂ ↥(A ⊓ K) ℂ) ρ') :=
    E.toLinearEquiv.symm.toEquiv.nontrivial
  have hEntry (a b : J) : ContMDiff Iₛ 𝓘(ℝ, ℝ) ∞ (fun g : K ↦ g.val.val a b) := by
    apply ((contMDiff_specialOrthogonalCayley_entry a b).comp hto).congr
    intro g
    exact congrArg (fun x : K ↦ x.val.val a b) ((eK).apply_symm_apply g).symm
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero (α := J))
  let g : Fin (n + 1) ≃ J := (Fintype.equivFinOfCardEq hn).symm
  obtain ⟨opp, ho, p, h, F, b, _, _, hh, hinj, hpos, hsurj, _, hF, hb, heig⟩ :=
    exists_typeA_consecutivePairing_height_comparison (n := n)
  let P := Fin ((n + 1) / 2)
  let op := g ∘ opp ∘ g.symm
  let p' := p.trans g.toEmbedding
  let h' := h ∘ g.symm
  have ho' : Function.Involutive op := fun x ↦ by
    simp only [op, Function.comp_apply, Equiv.symm_apply_apply, ho _, Equiv.apply_symm_apply]
  obtain ⟨G, c, hG, hc, heig'⟩ := exists_orthogonalPairedPlanes_reindex g opp ho p F hF b hb heig
  have hh' (x : J) : h' (op x) = -h' x := by
    simp only [h', op, Function.comp_apply, Equiv.symm_apply_apply, hh]
  have hpos' (i : P) : 0 < h' (p' i) := by
    change 0 < h (g.symm (g (p i)))
    rw [Equiv.symm_apply_apply]
    exact hpos i
  have hsurj' (x : J) (hx : 0 < h' x) : ∃ i, p' i = x := by
    obtain ⟨i, hi⟩ := hsurj (g.symm x) hx
    exact ⟨i, (congrArg g hi).trans (g.apply_symm_apply x)⟩
  have hne (i : P) : op (p' i) ≠ p' i := by
    intro hi
    have hp := hh' (p' i)
    rw [hi] at hp
    linarith [hpos' i]
  choose f' hl' hr' using fun i : P ↦ exists_typeA_planeIndexEquiv (op (p' i)) (p' i) (hne i)
  let γ (i : P) (t : ℝ) := eK (typeACompactPlaneRotation (f' i) t)
  have hγ (i : P) : ContMDiff 𝓘(ℝ, ℝ) Iₛ ∞ (γ i) :=
    hfrom.comp (contMDiff_typeACompactPlaneRotation_cayley (f' i))
  have h₀ (i : P) : γ i 0 = 1 := by simp [γ]
  have hbound (i : P) : ∀ z, (imaginaryFiniteRepresentationDifferential hX ρ' hs'
      (rootCompactGenerator (I := Iₛ) (γ i) (h₀ i))).HasEigenvalue z → ‖z‖ ≤ 2 := by
    let η := typeACompactPlaneRotation (f' i)
    have hη := contMDiff_typeACompactPlaneRotation_cayley (f' i)
    have hη₀ := typeACompactPlaneRotation_zero (f' i)
    have hd := imaginaryFiniteRepresentationDifferential_comp_eq_of_curves
      hX ρ hs (eK).symm.toMonoidHom hto η (γ i) hη (hγ i) hη₀ (h₀ i)
      (fun t ↦ (eK).symm_apply_apply (η t))
    change imaginaryFiniteRepresentationDifferential hX ρ' hs' _ = _ at hd
    rw [hd]
    obtain ⟨g, u, hu, he⟩ := exists_typeACompactPlaneRotation_conjugate f (f' i)
    exact rotationSpectralNormBound_of_conjugate_time_sign hX ρ hs
      (typeACompactPlaneRotation f) η (contMDiff_typeACompactPlaneRotation_cayley f)
      hη (typeACompactPlaneRotation_zero f) hη₀ g u hu he 2 hl
  obtain ⟨D, hD⟩ := exists_typeACompactCayleyLieEquiv_so (J := J)
  obtain ⟨hI, hclass⟩ := typeA_sphericalMultiplicity_classEquiv_of_pairedPlaneRotations
    op ho' p' h' hh' (hinj.comp g.symm.injective) hpos' hsurj' hEntry D hD G hG c hc heig'
    f' hl' hr' γ hγ h₀ (fun _ _ ↦ rfl) hX ρ' hs' hbound
  let : Representation.IsIrreducible S' := hI
  refine ⟨irreducible_of_representationEquiv E, ?_⟩
  rcases hclass with htriv | ⟨k, hk, ⟨F⟩⟩
  · exact Or.inl (representation_eq_one_of_equiv E htriv)
  · exact Or.inr ⟨k, hk, ⟨E.trans F⟩⟩

/-- A smooth irreducible special orthogonal representation with nonzero type A
spherical multiplicity has irreducible multiplicity if the level on one
coordinate plane is at most two.

Blueprint: unitary_shimura.type_a_spherical_petite_realization
-/
theorem typeAOrthogonalSphericalMultiplicity_irreducible_of_reference_bound
    (f : Fin 2 ⊕ β ≃ J) (hX : Module.Finite ℂ X)
    (ρ : Representation ℂ SO X) [Representation.IsIrreducible ρ]
    (hs : IsSmoothFiniteRepresentation (I := Iₛ) hX ρ)
    [Nontrivial (NormalizerMultiplicity M (ρ.comp rN) (Representation.trivial ℂ ↥N ℂ))]
    (hl : ∀ z, (imaginaryFiniteRepresentationDifferential hX ρ hs
      (rootCompactGenerator (I := Iₛ) (typeACompactPlaneRotation f)
        (typeACompactPlaneRotation_zero f))).HasEigenvalue z → ‖z‖ ≤ 2) :
    Representation.IsIrreducible sph[ρ] :=
  (typeAOrthogonalSphericalMultiplicity_classEquiv_of_reference_bound f hX ρ hs hl).1

end Langlands.RealCoveringGroups
