import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBRightCompactWeylNecessity
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBRightCompactConverseIntegration
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PetiteCartanConstituents
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PetiteClassEquivalence
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PetiteRestrictionIntertwining
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAGenuinePetiteWeylClasses

/-!
# Classification on the actual right compact cover

Plane level below always means the spectral bound on every actual lifted
coordinate-plane tangent, with the canonical covering Lie group structure.
The two-row restriction below is an equivalence on the full actual finite
monomial normalizer. Thus it retains the Cartan denominator and its actual
quotient action. Existence, exhaustion, and the equivalence criterion are
proved for every right dimension n+1 with n >= 1, including dimension two.

This is a full unverified draft. Its dependencies on the right root data,
necessity, converse Lie action, and integration are also unverified drafts.
-/

noncomputable section

open LieAlgebra Matrix Module RealCoveringGroup Representation
open Langlands.ClassicalAndExceptionalGroups
open scoped ContDiff Manifold TensorProduct MonoidAlgebra Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

set_option quotPrecheck false
set_option Elab.async false
set_option autoImplicit false
attribute [local instance] LieRing.ofAssociativeRing
open scoped SpecialOrthogonalCayley

private def rightClassification_restrictEquiv
    {G H V W : Type*} [Group G] [Group H]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ G V} {σ : Representation ℂ G W}
    (e : Representation.Equiv ρ σ) (j : H →* G) :
    Representation.Equiv (ρ.comp j) (σ.comp j) :=
  Representation.Equiv.mk e.toLinearEquiv
    (fun h ↦ e.toIntertwiningMap.isIntertwining' (j h))

/-- Complete reducibility gives an irreducible quotient, with its actual
surjective equivariant map, rather than a separately assumed occurrence. -/
private theorem rightClassification_exists_irreducible_fdRep_quotient_small
    {G : Type*} {V : Type} [Group G] [Finite G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [Nontrivial V]
    (ρ : Representation ℂ G V) :
    ∃ (δ : FDRep ℂ G) (f : IntertwiningMap ρ δ.ρ),
      IsIrreducible δ.ρ ∧ Function.Surjective f ∧ f ≠ 0 := by
  classical
  obtain ⟨δ, i, hi, hinj⟩ := exists_irreducible_fdRep_intertwiner_of_finite ρ
  letI : IsIrreducible δ.ρ := hi
  let i₀ := IntertwiningMap.equivLinearMapAsModule δ.ρ ρ i
  have hi₀ : Function.Injective i₀ := hinj
  obtain ⟨f₀, hf₀⟩ := MonoidAlgebra.exists_leftInverse_of_injective i₀
    (LinearMap.ker_eq_bot.mpr hi₀)
  let f := (IntertwiningMap.equivLinearMapAsModule ρ δ.ρ).symm f₀
  have hfi (x : δ) : f (i x) = x := DFunLike.congr_fun hf₀ x
  have hsurj : Function.Surjective f := fun x ↦ ⟨i x, hfi x⟩
  letI : Nontrivial (Representation.asModule δ.ρ) :=
    IsSimpleModule.nontrivial ℂ[G] (Representation.asModule δ.ρ)
  letI : Nontrivial δ := (Representation.asModuleEquiv δ.ρ).symm.toEquiv.nontrivial
  have hf : f ≠ 0 := by
    intro h
    obtain ⟨x, hx⟩ := exists_ne (0 : δ)
    have hx' := hfi x
    rw [h] at hx'
    exact hx hx'.symm
  exact ⟨δ, f, hi, hsurj, hf⟩

/-- Every nonzero finite-dimensional complex representation of a finite
group has an irreducible finite-dimensional quotient. The original
carrier may lie in any universe; coordinates are used only in the proof. -/
theorem exists_irreducible_fdRep_quotient_of_finite
    {G V : Type*} [Group G] [Finite G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [Nontrivial V]
    (ρ : Representation ℂ G V) :
    ∃ (δ : FDRep ℂ G) (f : IntertwiningMap ρ δ.ρ),
      IsIrreducible δ.ρ ∧ Function.Surjective f ∧ f ≠ 0 := by
  classical
  let V₀ := Fin (finrank ℂ V) → ℂ
  let e : V ≃ₗ[ℂ] V₀ := (Module.finBasis ℂ V).equivFun
  letI : Nontrivial V₀ := e.symm.toEquiv.nontrivial
  let ρ₀ : Representation ℂ G V₀ := (e.conjAlgEquiv ℂ).toMonoidHom.comp ρ
  let t : Representation.Equiv ρ ρ₀ := Representation.Equiv.mk e (fun g ↦ by
    apply LinearMap.ext
    intro v
    change e (ρ g v) = e (ρ g (e.symm (e v)))
    rw [e.symm_apply_apply])
  obtain ⟨δ, f₀, hi, hsurj₀, hf₀⟩ :=
    rightClassification_exists_irreducible_fdRep_quotient_small ρ₀
  let f : IntertwiningMap ρ δ.ρ := f₀.comp t.toIntertwiningMap
  have hsurj : Function.Surjective f := hsurj₀.comp e.surjective
  have hf : f ≠ 0 := by
    intro h
    apply hf₀
    apply DFunLike.ext
    intro v₀
    obtain ⟨v, rfl⟩ := e.surjective v₀
    exact congrArg (fun a : IntertwiningMap ρ δ.ρ ↦ a v) h
  exact ⟨δ, f, hi, hsurj, hf⟩

/-- The two-row representations in the permitted range are irreducible. -/
theorem typeBRightTwoRow_irreducible (n k : ℕ) (hk : k ≤ (n + 1) / 2) :
    IsIrreducible (typeATwoRowFDRep n k).ρ := by
  cases k with
  | zero => exact trivialComplexRepresentation_irreducible
  | succ k =>
    apply twoRowDeletionKernel_irreducible
    rw [Fintype.card_fin]
    omega

variable {n : ℕ} {R V W F F' : Type*}
  [Group R] [TopologicalSpace R] [IsTopologicalGroup R] [T2Space R]
  [ConnectedSpace R]
  [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]
  [FiniteDimensional ℂ V]
  [AddCommGroup W] [Module ℂ W] [Module ℝ W] [IsScalarTower ℝ ℂ W]
  [FiniteDimensional ℂ W]
  [AddCommGroup F] [Module ℂ F] [Module ℝ F] [IsScalarTower ℝ ℂ F]
  [FiniteDimensional ℂ F]
  [AddCommGroup F'] [Module ℂ F'] [Module ℝ F'] [IsScalarTower ℝ ℂ F']
  [FiniteDimensional ℂ F']

local notation "J" => Fin (n + 1)
local notation "U" => (Fin 2 ⊕ Fin (Fintype.card J - 2)) ≃ J
local notation "S" => LieSubalgebra.toSubmodule (LieAlgebra.Orthogonal.so J ℝ)
local notation "Iᵣ" => 𝓘(ℝ, ↥S)
local notation "Dₛ" => (diagonalSignsToSpecialOrthogonal (ι := J)).range

variable (C : AlgebraicDoubleCover (Matrix.specialOrthogonalGroup (Fin (n + 1)) ℝ) R)
  (hp : IsCoveringMap (C.proj : R → Matrix.specialOrthogonalGroup (Fin (n + 1)) ℝ))

local notation "N" => typeBRightCompactNormalizer C
local notation "D" => (typeBRightCompactNormalizerPermutation C).ker
local notation "w" => typeBRightCompactWeylEquiv C
local notation "Γ" => C.preimage Dₛ

/-- The spectral plane-level condition on the given actual right cover,
including smoothness of the given representation on its given carrier. -/
def HasTypeBRightCompactPlaneLevel (ρ : Representation ℂ R V) (c : ℝ) : Prop :=
  letI := typeACoveredCompactChartedSpace C hp
  letI := typeACoveredCompactLieGroup C hp
  ∃ hρ : IsSmoothFiniteRepresentation (I := Iᵣ) inferInstance ρ,
    HasRepresentationLevelAtMost (I := Iᵣ) inferInstance ρ hρ
      (fun e : U ↦ rootCompactGenerator (I := Iᵣ)
        (typeACoveredCompactPlaneRotation C hp e)
        (typeACoveredCompactPlaneRotation_zero C hp e)) c

/-- A genuine irreducible smooth representation on the actual right cover
whose spectral level on every coordinate plane is at most three halves. -/
def IsTypeBRightCompactPetite (ρ : Representation ℂ R V) : Prop :=
  C.IsGenuine ρ ∧ IsIrreducible ρ ∧ HasTypeBRightCompactPlaneLevel C hp ρ (3 / 2)

/-- The actual normalizer restriction prescribed by an extending Cartan
representation and a two-row representation of the coordinate permutations. -/
def HasTypeBRightCompactTwoRowRestriction (μ₀ : Representation ℂ R F)
    (k : ℕ) (ρ : Representation ℂ R V) : Prop :=
  Nonempty (Representation.Equiv
    (normalizerTensorRepresentation D (μ₀.comp (N).subtype)
      ((typeATwoRowFDRep n k).ρ.comp (w).toMonoidHom))
    (ρ.comp (N).subtype))

theorem HasTypeBRightCompactPlaneLevel.mono
    {ρ : Representation ℂ R V} {c d : ℝ}
    (h : HasTypeBRightCompactPlaneLevel C hp ρ c) (hcd : c ≤ d) :
    HasTypeBRightCompactPlaneLevel C hp ρ d := by
  letI := typeACoveredCompactChartedSpace C hp
  letI := typeACoveredCompactLieGroup C hp
  obtain ⟨hρ, hlevel⟩ := h
  exact ⟨hρ, hlevel.mono hcd⟩

private theorem rightClassification_irreducible_denominator
    (μ₀ : Representation ℂ R F) [IsIrreducible (μ₀.comp (Γ).subtype)] :
    IsIrreducible ((μ₀.comp (N).subtype).comp (D).subtype) := by
  let c := typeBRightCompactNormalizerCartanEquiv C
  have h : (μ₀.comp (N).subtype).comp (D).subtype =
      (μ₀.comp (Γ).subtype).comp c.toMonoidHom := rfl
  rw [h]
  exact (irreducible_comp_surjective_iff c.toMonoidHom c.surjective _).mpr inferInstance

variable [TopologicalSpace (CliffordAlgebra
    (QuadraticMap.weightedSumSquares ℝ (fun _ : Fin (n + 1) ↦ (-1 : ℝ))))]
  [IsModuleTopology ℝ (CliffordAlgebra
    (QuadraticMap.weightedSumSquares ℝ (fun _ : Fin (n + 1) ↦ (-1 : ℝ))))]
  (E : R ≃ₜ* spinGroup
    (QuadraticMap.weightedSumSquares ℝ (fun _ : Fin (n + 1) ↦ (-1 : ℝ))))
  (hz : (E C.z : CliffordAlgebra
    (QuadraticMap.weightedSumSquares ℝ (fun _ : Fin (n + 1) ↦ (-1 : ℝ)))) = -1)
  (hx : ∀ r, (C.proj r).val = LinearMap.toMatrixAlgEquiv'
    (spinVectorAction (QuadraticMap.weightedSumSquares ℝ
      (fun _ : Fin (n + 1) ↦ (-1 : ℝ))) (E r) : Module.End ℝ (Fin (n + 1) → ℝ)))

local instance rightClassificationRegularity : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

include hz hx in
set_option backward.isDefEq.respectTransparency false in
/-- Every equivalence on the actual right normalizer extends to the whole
right compact cover for genuine smooth representations of level at most two. -/
theorem typeBRightCompact_equiv_iff_normalizer
    (ρ : Representation ℂ R V) (σ : Representation ℂ R W)
    (hgρ : C.IsGenuine ρ) (hgσ : C.IsGenuine σ)
    (hρlevel : HasTypeBRightCompactPlaneLevel C hp ρ 2)
    (hσlevel : HasTypeBRightCompactPlaneLevel C hp σ 2) :
    Nonempty (Representation.Equiv ρ σ) ↔
      Nonempty (Representation.Equiv (ρ.comp (N).subtype) (σ.comp (N).subtype)) := by
  classical
  letI := typeACoveredCompactChartedSpace C hp
  letI := typeACoveredCompactLieGroup C hp
  constructor
  · rintro ⟨e⟩
    exact ⟨rightClassification_restrictEquiv e (N).subtype⟩
  · rintro ⟨e⟩
    obtain ⟨hρ, hρbound⟩ := hρlevel
    obtain ⟨hσ, hσbound⟩ := hσlevel
    have hρz (u : U) : ρ (typeACoveredCompactPlaneRotation C hp u (2 * Real.pi)) = -1 := by
      rw [typeBCoveredCompactPlaneRotation_two_pi_eq_z C hp E hz hx u]
      exact LinearMap.ext hgρ
    have hσz (u : U) : σ (typeACoveredCompactPlaneRotation C hp u (2 * Real.pi)) = -1 := by
      rw [typeBCoveredCompactPlaneRotation_two_pi_eq_z C hp E hz hx u]
      exact LinearMap.ext hgσ
    have hq (u : U) (v : V) :
        e (ρ (typeACoveredCompactPlaneRotation C hp u (Real.pi / 2)) v) =
          σ (typeACoveredCompactPlaneRotation C hp u (Real.pi / 2)) (e v) := by
      obtain ⟨q, hq, _⟩ := typeBRightCompactQuarter_rotation_data C hp u
      rw [← hq]
      exact e.toIntertwiningMap.isIntertwining _ _ q v
    have H := intertwines_of_genuine_petite_quarter_rotations
      inferInstance inferInstance ρ σ hρ hσ
      (fun u : U ↦ typeACoveredCompactPlaneRotation C hp u)
      (fun u ↦ contMDiff_typeACoveredCompactPlaneRotation C hp u)
      (typeACoveredCompactPlaneRotation_zero C hp)
      (typeACoveredCompactPlaneRotation_add C hp)
      (typeACoveredCompactPlaneRotation_four_pi C hp) hρz hσz
      hρbound.2 hσbound.2 (closure_typeBCoveredCompactPlaneRotations_eq_top C hp)
      e.toLinearEquiv.toLinearMap hq
    exact ⟨Representation.Equiv.mk e.toLinearEquiv (fun g ↦ LinearMap.ext (H g))⟩

/-- Half-level equivalences on the actual Cartan extend to the whole
compact cover, on their original carriers. -/
theorem typeBRightCompact_halfLevel_equiv_of_cartan
    (μ₀ : Representation ℂ R F) (ν₀ : Representation ℂ R F')
    (hμ : HasTypeBRightCompactPlaneLevel C hp μ₀ (1 / 2))
    (hν : HasTypeBRightCompactPlaneLevel C hp ν₀ (1 / 2))
    (e : Representation.Equiv (μ₀.comp (Γ).subtype) (ν₀.comp (Γ).subtype)) :
    Nonempty (Representation.Equiv μ₀ ν₀) := by
  letI := typeACoveredCompactChartedSpace C hp
  letI := typeACoveredCompactLieGroup C hp
  obtain ⟨hμ, hμbound⟩ := hμ
  obtain ⟨hν, hνbound⟩ := hν
  have H := intertwines_typeBCompact_of_half_level_cartan C hp inferInstance inferInstance
    μ₀ ν₀ hμ hν hμbound hνbound e.toLinearEquiv.toLinearMap
    (fun m v ↦ e.toIntertwiningMap.isIntertwining _ _ m v)
  exact ⟨Representation.Equiv.mk e.toLinearEquiv (fun g ↦ LinearMap.ext (H g))⟩

include hz hx in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2800000 in
/-- Every permitted degree occurs over every actual irreducible genuine
half-level Cartan extension, including the circle case n=1. -/
theorem exists_typeBRightCompactTwoRow_petite
    (hn : 1 ≤ n) (μ₀ : Representation ℂ R F)
    [IsIrreducible (μ₀.comp (Γ).subtype)]
    (hg₀ : C.IsGenuine μ₀)
    (hhalf : HasTypeBRightCompactPlaneLevel C hp μ₀ (1 / 2))
    (k : ℕ) (hk : k ≤ (n + 1) / 2) :
    let T := typeATwoRowFDRep n k ⊗[ℂ] F
    letI : Module ℝ T := Module.restrictScalars ℝ ℂ _
    letI : IsScalarTower ℝ ℂ T := IsScalarTower.restrictScalars ℝ ℂ _
    ∃ μ : Representation ℂ R T, IsTypeBRightCompactPetite C hp μ ∧
      HasTypeBRightCompactTwoRowRestriction C μ₀ k μ := by
  classical
  letI := typeACoveredCompactChartedSpace C hp
  letI := typeACoveredCompactLieGroup C hp
  let δ := μ₀.comp (Γ).subtype
  have hgδ : (preimageCover C Dₛ).IsGenuine δ := hg₀
  obtain ⟨Φ, ν₀, hνΦ, hνδ, hgν, hiν, hν, hνhalf⟩ :=
    exists_typeB_right_inducing_spin_extension C hp E hz hx δ inferInstance hgδ
  obtain ⟨hμ₀, hμhalf⟩ := hhalf
  have hνμ : ν₀ = μ₀ := eq_typeBCompact_of_half_level_cartan C hp inferInstance ν₀ μ₀
    hν hμ₀ hνhalf hμhalf hνδ
  have hΦ : evenCliffordCompactRepresentation (-1) E Φ = μ₀ := hνΦ.symm.trans hνμ
  let T := typeATwoRowFDRep n k ⊗[ℂ] F
  letI : Module ℝ T := Module.restrictScalars ℝ ℂ _
  letI : IsScalarTower ℝ ℂ T := IsScalarTower.restrictScalars ℝ ℂ _
  obtain ⟨μ, hμ, hgμ, hμN, hμlevel, _⟩ :=
    exists_typeBRightCompactConverse_twoRow_representation C hp E hz hx Φ hn k
  let σ := (typeATwoRowFDRep n k).ρ.comp (w).toMonoidHom
  have hτ : normalizerTensorRepresentation D (μ₀.comp (N).subtype) σ =
      μ.comp (N).subtype := by
    rw [hμN, ← hΦ]
    apply DFunLike.ext
    intro g
    apply TensorProduct.ext'
    intro v f
    rfl
  letI : Finite N := finite_typeBRightCompactNormalizer C
  letI : Finite D := inferInstance
  letI : IsIrreducible (typeATwoRowFDRep n k).ρ := typeBRightTwoRow_irreducible n k hk
  letI : IsIrreducible σ :=
    (irreducible_comp_surjective_iff (w).toMonoidHom (w).surjective _).mpr inferInstance
  letI : IsIrreducible ((μ₀.comp (N).subtype).comp (D).subtype) :=
    rightClassification_irreducible_denominator C μ₀
  letI : IsIrreducible (μ.comp (N).subtype) :=
    hτ ▸ normalizerTensorRepresentation_irreducible D (μ₀.comp (N).subtype) σ
  have hiμ : IsIrreducible μ := isIrreducible_of_restriction μ (N).subtype
  refine ⟨μ, ⟨hgμ, hiμ, hμ, hμlevel⟩, ?_⟩
  exact ⟨Representation.Equiv.mk (LinearEquiv.refl ℂ T) (fun g ↦ by rw [← hτ]; rfl)⟩

section Exhaustion

variable {A : Type*} [LieRing A] [LieAlgebra ℝ A]
  [FiniteDimensional ℝ A] [IsKilling ℝ A]
  (Dₐ : A ≃ₗ⁅ℝ⁆ LieAlgebra.SpecialLinear.sl (Fin (n + 1)) ℝ)

include Dₐ hz hx in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2800000 in
/-- Exhaustion with a specified nonzero genuine Cartan quotient. The
two-row restriction uses the actual quotient of the actual normalizer. -/
theorem exists_typeBRightCompactTwoRow_of_cartan_quotient
    (hn : 1 ≤ n) (ρ : Representation ℂ R V)
    (hρ : IsTypeBRightCompactPetite C hp ρ)
    (δ : Representation ℂ Γ F) [IsIrreducible δ]
    (hgδ : (preimageCover C Dₛ).IsGenuine δ)
    (f : IntertwiningMap (ρ.comp (Γ).subtype) δ) (hf : f ≠ 0) :
    ∃ μ₀ : Representation ℂ R F,
      μ₀.comp (Γ).subtype = δ ∧ C.IsGenuine μ₀ ∧ IsIrreducible μ₀ ∧
      HasTypeBRightCompactPlaneLevel C hp μ₀ (1 / 2) ∧
      ∃ k : ℕ, k ≤ (n + 1) / 2 ∧ HasTypeBRightCompactTwoRowRestriction C μ₀ k ρ := by
  classical
  letI := typeACoveredCompactChartedSpace C hp
  letI := typeACoveredCompactLieGroup C hp
  letI : IsIrreducible ρ := hρ.2.1
  obtain ⟨hsρ, hlevel⟩ := hρ.2.2
  have hlevel₂ := hlevel.mono (show (3 / 2 : ℝ) ≤ 2 by norm_num)
  obtain ⟨μ₀, hs₀, hres, hg₀, hi₀, hhalf, hiσ, hiso, ⟨t⟩, hdual⟩ :=
    exists_typeBRightCompactNormalizer_tensor_of_inducing_occurrence C hp E hz hx
      ρ hρ.1 δ hgδ f hf hsρ hlevel₂
  let σ := normalizerMultiplicityRepresentation D (μ₀.comp (N).subtype) (ρ.comp (N).subtype)
  letI : IsIrreducible σ := hiσ
  letI : Nontrivial δ.asModule := IsSimpleModule.nontrivial ℂ[Γ] δ.asModule
  letI : Nontrivial F := δ.asModuleEquiv.symm.toEquiv.nontrivial
  obtain ⟨k, hk, ⟨a⟩⟩ := exists_typeBRightCompactTensor_twoRow_factor
    (C := C) (hp := hp) (Dₐ := Dₐ) (E := E) (hz := hz) (hx := hx)
    hn ρ hρ.1 μ₀ hg₀ σ hsρ hs₀ hlevel₂ hhalf t
  let aQ : Representation.Equiv σ ((typeATwoRowFDRep n k).ρ.comp (w).toMonoidHom) :=
    Representation.Equiv.mk a.toLinearEquiv (fun q ↦ by
      have h := a.toIntertwiningMap.isIntertwining' ((w) q)
      simpa only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
        MulEquiv.symm_apply_apply] using h)
  let b := normalizerTensorEquiv D (μ₀.comp (N).subtype) aQ
  exact ⟨μ₀, hres, hg₀, hi₀, ⟨hs₀, hhalf⟩, k, hk, ⟨b.symm.trans t⟩⟩

include Dₐ hz hx in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2800000 in
/-- Every genuine irreducible right compact representation of plane level
at most three halves has a genuine irreducible Cartan constituent and a
two-row parameter. No inducing occurrence is assumed. -/
theorem exists_typeBRightCompactTwoRow_of_petite
    (hn : 1 ≤ n) (ρ : Representation ℂ R V)
    (hρ : IsTypeBRightCompactPetite C hp ρ) :
    ∃ δ : FDRep ℂ Γ, IsIrreducible δ.ρ ∧ (preimageCover C Dₛ).IsGenuine δ.ρ ∧
      letI : Module ℝ δ := Module.restrictScalars ℝ ℂ _
      letI : IsScalarTower ℝ ℂ δ := IsScalarTower.restrictScalars ℝ ℂ _
      ∃ μ₀ : Representation ℂ R δ,
        μ₀.comp (Γ).subtype = δ.ρ ∧ C.IsGenuine μ₀ ∧ IsIrreducible μ₀ ∧
        HasTypeBRightCompactPlaneLevel C hp μ₀ (1 / 2) ∧
        ∃ k : ℕ, k ≤ (n + 1) / 2 ∧ HasTypeBRightCompactTwoRowRestriction C μ₀ k ρ := by
  classical
  letI : Finite Γ := finite_typeBRightCompactCartan C
  letI : IsIrreducible ρ := hρ.2.1
  letI : Nontrivial ρ.asModule := IsSimpleModule.nontrivial ℂ[R] ρ.asModule
  letI : Nontrivial V := ρ.asModuleEquiv.symm.toEquiv.nontrivial
  obtain ⟨δ, f, hiδ, hsurj, hf⟩ :=
    exists_irreducible_fdRep_quotient_of_finite (ρ.comp (Γ).subtype)
  letI : IsIrreducible δ.ρ := hiδ
  letI : Module ℝ δ := Module.restrictScalars ℝ ℂ _
  letI : IsScalarTower ℝ ℂ δ := IsScalarTower.restrictScalars ℝ ℂ _
  have hgδ : (preimageCover C Dₛ).IsGenuine δ.ρ := by
    intro x
    obtain ⟨v, rfl⟩ := hsurj x
    have h := f.isIntertwining (ρ.comp (Γ).subtype) δ.ρ (preimageCover C Dₛ).z v
    change f (ρ C.z v) = δ.ρ (preimageCover C Dₛ).z (f v) at h
    rw [hρ.1 v, map_neg] at h
    exact h.symm
  refine ⟨δ, hiδ, hgδ, ?_⟩
  exact exists_typeBRightCompactTwoRow_of_cartan_quotient
    C hp E hz hx Dₐ hn ρ hρ δ.ρ hgδ f hf

end Exhaustion

include hz hx in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2800000 in
/-- Two right compact petite representations with prescribed two-row
restrictions are equivalent exactly when their actual Cartan constituents
are equivalent and their permitted two-row degrees are equal. -/
theorem typeBRightCompactTwoRow_equiv_iff
    (μ₀ : Representation ℂ R F) (ν₀ : Representation ℂ R F')
    [IsIrreducible (μ₀.comp (Γ).subtype)]
    [IsIrreducible (ν₀.comp (Γ).subtype)]
    (hμ₀ : HasTypeBRightCompactPlaneLevel C hp μ₀ (1 / 2))
    (hν₀ : HasTypeBRightCompactPlaneLevel C hp ν₀ (1 / 2))
    {k l : ℕ} (hk : k ≤ (n + 1) / 2) (hl : l ≤ (n + 1) / 2)
    (ρ : Representation ℂ R V) (τ : Representation ℂ R W)
    (hρ : IsTypeBRightCompactPetite C hp ρ) (hτ : IsTypeBRightCompactPetite C hp τ)
    (a : HasTypeBRightCompactTwoRowRestriction C μ₀ k ρ)
    (b : HasTypeBRightCompactTwoRowRestriction C ν₀ l τ) :
    Nonempty (Representation.Equiv ρ τ) ↔
      Nonempty (Representation.Equiv (μ₀.comp (Γ).subtype) (ν₀.comp (Γ).subtype)) ∧ k = l := by
  classical
  letI : Finite N := finite_typeBRightCompactNormalizer C
  letI : Finite D := inferInstance
  letI : IsIrreducible ((μ₀.comp (N).subtype).comp (D).subtype) :=
    rightClassification_irreducible_denominator C μ₀
  letI : IsIrreducible ((ν₀.comp (N).subtype).comp (D).subtype) :=
    rightClassification_irreducible_denominator C ν₀
  let σk := (typeATwoRowFDRep n k).ρ.comp (w).toMonoidHom
  let σl := (typeATwoRowFDRep n l).ρ.comp (w).toMonoidHom
  obtain ⟨a⟩ := a
  obtain ⟨b⟩ := b
  constructor
  · rintro ⟨e⟩
    let eN := rightClassification_restrictEquiv e (N).subtype
    let t := a.trans (eN.trans b.symm)
    letI : IsIrreducible (typeATwoRowFDRep n l).ρ := typeBRightTwoRow_irreducible n l hl
    letI : Nontrivial (Representation.asModule (typeATwoRowFDRep n l).ρ) :=
      IsSimpleModule.nontrivial ℂ[Equiv.Perm J]
        (Representation.asModule (typeATwoRowFDRep n l).ρ)
    letI : Nontrivial (typeATwoRowFDRep n l) :=
      (Representation.asModuleEquiv (typeATwoRowFDRep n l).ρ).symm.toEquiv.nontrivial
    obtain ⟨d⟩ := nonempty_cartanEquiv_of_normalizerTensor_equiv D
      (μ₀.comp (N).subtype) (ν₀.comp (N).subtype) σk σl t
    let c := typeBRightCompactNormalizerCartanEquiv C
    have hδ : Nonempty (Representation.Equiv (μ₀.comp (Γ).subtype)
        (ν₀.comp (Γ).subtype)) :=
      (nonempty_representationEquiv_comp_mulEquiv_iff c
        (μ₀.comp (Γ).subtype) (ν₀.comp (Γ).subtype)).mp ⟨d⟩
    obtain ⟨e₀⟩ := typeBRightCompact_halfLevel_equiv_of_cartan C hp μ₀ ν₀ hμ₀ hν₀ hδ.some
    obtain ⟨s⟩ := nonempty_normalizerTensor_equiv_of_cartanEquiv D
      (rightClassification_restrictEquiv e₀ (N).subtype) σk
    obtain ⟨eQ⟩ := (normalizerTensor_equiv_iff D (ν₀.comp (N).subtype) σk σl).mp
      ⟨s.symm.trans t⟩
    obtain ⟨eS⟩ := (nonempty_representationEquiv_comp_mulEquiv_iff (w)
      (typeATwoRowFDRep n k).ρ (typeATwoRowFDRep n l).ρ).mp ⟨eQ⟩
    exact ⟨hδ, typeATwoRowFDRep_degree_eq_of_equiv (typeAConsecutivePlaneEmbedding n) hk hl eS⟩
  · rintro ⟨⟨eδ⟩, hkl⟩
    subst l
    obtain ⟨e₀⟩ := typeBRightCompact_halfLevel_equiv_of_cartan C hp μ₀ ν₀ hμ₀ hν₀ eδ
    obtain ⟨s⟩ := nonempty_normalizerTensor_equiv_of_cartanEquiv D
      (rightClassification_restrictEquiv e₀ (N).subtype) σk
    have eN : Nonempty (Representation.Equiv (ρ.comp (N).subtype) (τ.comp (N).subtype)) :=
      ⟨a.symm.trans (s.trans b)⟩
    exact (typeBRightCompact_equiv_iff_normalizer C hp E hz hx ρ τ hρ.1 hτ.1
      (HasTypeBRightCompactPlaneLevel.mono C hp hρ.2.2 (by norm_num))
      (HasTypeBRightCompactPlaneLevel.mono C hp hτ.2.2 (by norm_num))).mpr eN

include hz hx in
set_option backward.isDefEq.respectTransparency false in
/-- A fixed actual inducing extension and a fixed permitted degree determine
a unique compact equivalence class. -/
theorem typeBRightCompactTwoRow_unique
    (μ₀ : Representation ℂ R F) [IsIrreducible (μ₀.comp (Γ).subtype)]
    (hμ₀ : HasTypeBRightCompactPlaneLevel C hp μ₀ (1 / 2))
    {k : ℕ} (hk : k ≤ (n + 1) / 2)
    (ρ : Representation ℂ R V) (τ : Representation ℂ R W)
    (hρ : IsTypeBRightCompactPetite C hp ρ) (hτ : IsTypeBRightCompactPetite C hp τ)
    (a : HasTypeBRightCompactTwoRowRestriction C μ₀ k ρ)
    (b : HasTypeBRightCompactTwoRowRestriction C μ₀ k τ) :
    Nonempty (Representation.Equiv ρ τ) := by
  exact (typeBRightCompactTwoRow_equiv_iff C hp E hz hx μ₀ μ₀ hμ₀ hμ₀ hk hk
    ρ τ hρ hτ a b).mpr ⟨⟨Representation.Equiv.refl _⟩, rfl⟩

include hz hx in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2800000 in
/-- Every genuine irreducible representation of the actual Cartan admits
all permitted two-row compact extensions. The extending Cartan factor has
plane level one half and is an actual extension on the original carrier. -/
theorem exists_typeBRightCompactTwoRow_family
    (hn : 1 ≤ n) (δ : Representation ℂ Γ F) [IsIrreducible δ]
    (hgδ : (preimageCover C Dₛ).IsGenuine δ) :
    ∃ μ₀ : Representation ℂ R F,
      μ₀.comp (Γ).subtype = δ ∧ C.IsGenuine μ₀ ∧ IsIrreducible μ₀ ∧
      HasTypeBRightCompactPlaneLevel C hp μ₀ (1 / 2) ∧
      ∀ k : ℕ, k ≤ (n + 1) / 2 →
        let T := typeATwoRowFDRep n k ⊗[ℂ] F
        letI : Module ℝ T := Module.restrictScalars ℝ ℂ _
        letI : IsScalarTower ℝ ℂ T := IsScalarTower.restrictScalars ℝ ℂ _
        ∃ μ : Representation ℂ R T, IsTypeBRightCompactPetite C hp μ ∧
          HasTypeBRightCompactTwoRowRestriction C μ₀ k μ := by
  letI := typeACoveredCompactChartedSpace C hp
  letI := typeACoveredCompactLieGroup C hp
  obtain ⟨Φ, μ₀, hΦ, hres, hg₀, hi₀, hs₀, hhalf⟩ :=
    exists_typeB_right_inducing_spin_extension C hp E hz hx δ inferInstance hgδ
  have hlevel : HasTypeBRightCompactPlaneLevel C hp μ₀ (1 / 2) := ⟨hs₀, hhalf⟩
  letI : IsIrreducible (μ₀.comp (Γ).subtype) := hres.symm ▸ inferInstance
  exact ⟨μ₀, hres, hg₀, hi₀, hlevel,
    fun k hk ↦ exists_typeBRightCompactTwoRow_petite C hp E hz hx hn μ₀ hg₀ hlevel k hk⟩

section CompleteExhaustion

include hz hx in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2800000 in
/-- Full single-factor exhaustion by compact two-row representatives on
their actual tensor carriers, with equivalence for the whole compact cover.
Together with `typeBRightCompactTwoRow_equiv_iff` this gives precisely the
Cartan constituent and the permitted degree as the classification parameters. -/
theorem exists_typeBRightCompactTwoRow_equiv_of_petite
    (hn : 1 ≤ n) (ρ : Representation ℂ R V)
    (hρ : IsTypeBRightCompactPetite C hp ρ) :
    ∃ δ : FDRep ℂ Γ, IsIrreducible δ.ρ ∧ (preimageCover C Dₛ).IsGenuine δ.ρ ∧
      letI : Module ℝ δ := Module.restrictScalars ℝ ℂ _
      letI : IsScalarTower ℝ ℂ δ := IsScalarTower.restrictScalars ℝ ℂ _
      ∃ μ₀ : Representation ℂ R δ,
        μ₀.comp (Γ).subtype = δ.ρ ∧ C.IsGenuine μ₀ ∧ IsIrreducible μ₀ ∧
        HasTypeBRightCompactPlaneLevel C hp μ₀ (1 / 2) ∧
        ∃ k : ℕ, k ≤ (n + 1) / 2 ∧
          let T := typeATwoRowFDRep n k ⊗[ℂ] δ
          letI : Module ℝ T := Module.restrictScalars ℝ ℂ _
          letI : IsScalarTower ℝ ℂ T := IsScalarTower.restrictScalars ℝ ℂ _
          ∃ μ : Representation ℂ R T, IsTypeBRightCompactPetite C hp μ ∧
            HasTypeBRightCompactTwoRowRestriction C μ₀ k μ ∧
            Nonempty (Representation.Equiv μ ρ) := by
  classical
  letI : IsKilling ℝ (LieAlgebra.SpecialLinear.sl J ℝ) := isKilling_typeASpecialLinear
  let Dₐ : LieAlgebra.SpecialLinear.sl J ℝ ≃ₗ⁅ℝ⁆ LieAlgebra.SpecialLinear.sl J ℝ := LieEquiv.refl
  obtain ⟨δ, hiδ, hgδ, μ₀, hres, hg₀, hi₀, hhalf, k, hk, a⟩ :=
    exists_typeBRightCompactTwoRow_of_petite C hp E hz hx Dₐ hn ρ hρ
  letI : Module ℝ δ := Module.restrictScalars ℝ ℂ _
  letI : IsScalarTower ℝ ℂ δ := IsScalarTower.restrictScalars ℝ ℂ _
  letI : IsIrreducible δ.ρ := hiδ
  letI : IsIrreducible (μ₀.comp (Γ).subtype) := hres.symm ▸ hiδ
  let T := typeATwoRowFDRep n k ⊗[ℂ] δ
  letI : Module ℝ T := Module.restrictScalars ℝ ℂ _
  letI : IsScalarTower ℝ ℂ T := IsScalarTower.restrictScalars ℝ ℂ _
  obtain ⟨μ, hμ, b⟩ := exists_typeBRightCompactTwoRow_petite C hp E hz hx hn μ₀ hg₀ hhalf k hk
  have he := typeBRightCompactTwoRow_unique C hp E hz hx μ₀ hhalf hk μ ρ hμ hρ b a
  exact ⟨δ, hiδ, hgδ, μ₀, hres, hg₀, hi₀, hhalf, k, hk, μ, hμ, b, he⟩

end CompleteExhaustion

end Langlands.RealCoveringGroups
