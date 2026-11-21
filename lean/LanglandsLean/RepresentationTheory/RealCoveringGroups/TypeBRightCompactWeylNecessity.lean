import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBRightCompactRootRotationData
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBRightCompactNormalizerTensor
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactRotationPetiteNecessity
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAGenuinePetiteTensorTransport

/-!
# Two-row necessity for the actual right compact normalizer

Let $\mu_0$ be a genuine half-level representation of the actual right
compact double cover. If a genuine representation of level at most two
restricts to the tensor of $\mu_0$ with an irreducible representation of
the normalizer quotient, the quotient factor is a two-row representation
of the coordinate permutation group. The tensor equivalence is used to
transport the given compact representation to its actual tensor space.

The final theorem applies this conclusion to a nonzero contravariant
inducing occurrence. It identifies both directions of the multiplicity
space with the same two-row representation, using self-duality.
-/

noncomputable section

open LieAlgebra LieModule Matrix Module RealCoveringGroup Representation RootPairing
open Langlands.ClassicalAndExceptionalGroups
open scoped ContDiff Manifold TensorProduct MonoidAlgebra Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

set_option quotPrecheck false
set_option Elab.async false
set_option autoImplicit false
attribute [local instance] LieRing.ofAssociativeRing
open scoped SpecialOrthogonalCayley

private def rightTwoRowNecessity_dualEquiv
    {G A B : Type*} [Group G] [AddCommGroup A] [Module ℂ A]
    [AddCommGroup B] [Module ℂ B]
    {σ : Representation ℂ G A} {τ : Representation ℂ G B}
    (e : Representation.Equiv σ τ) : Representation.Equiv σ.dual τ.dual :=
  Representation.Equiv.mk e.symm.toLinearEquiv.dualMap (fun g ↦ by
    apply LinearMap.ext
    intro φ
    apply LinearMap.ext
    intro b
    change φ (σ g⁻¹ (e.symm b)) = φ (e.symm (τ g⁻¹ b))
    exact congrArg φ (e.symm.toIntertwiningMap.isIntertwining _ _ g⁻¹ b).symm)

variable {n : ℕ} {R A V F X : Type*}
  [Group R] [TopologicalSpace R] [IsTopologicalGroup R] [T2Space R]
  [LieRing A] [LieAlgebra ℝ A] [FiniteDimensional ℝ A] [IsKilling ℝ A]
  [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]
  [FiniteDimensional ℂ V]
  [AddCommGroup F] [Module ℂ F] [Module ℝ F] [IsScalarTower ℝ ℂ F]
  [FiniteDimensional ℂ F]
  [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]

local notation "J" => Fin (n + 1)
local notation "U" => (Fin 2 ⊕ Fin (Fintype.card J - 2)) ≃ J
local notation "S" => LieSubalgebra.toSubmodule (LieAlgebra.Orthogonal.so J ℝ)
local notation "Iᵣ" => 𝓘(ℝ, ↥S)
local notation "Dₛ" => (diagonalSignsToSpecialOrthogonal (ι := J)).range

variable (C : AlgebraicDoubleCover (Matrix.specialOrthogonalGroup (Fin (n + 1)) ℝ) R)
  (hp : IsCoveringMap (C.proj : R → Matrix.specialOrthogonalGroup (Fin (n + 1)) ℝ))
  (Dₐ : A ≃ₗ⁅ℝ⁆ LieAlgebra.SpecialLinear.sl (Fin (n + 1)) ℝ)

local notation "Nᵣ" => typeBRightCompactNormalizer C
local notation "Dᵣ" => (typeBRightCompactNormalizerPermutation C).ker
local notation "wᵣ" => typeBRightCompactWeylEquiv C
local notation "Γ" => C.preimage Dₛ
local notation "a" => typeADiagonalCartanIn Dₐ
local notation "P" => IsKilling.rootSystem a

private local instance : (typeADiagonalCartanIn Dₐ).IsCartanSubalgebra :=
  typeADiagonalCartanIn_isCartan Dₐ

private local instance : IsTriangularizable ℝ (typeADiagonalCartanIn Dₐ) A := by
  letI : IsKilling ℝ (LieAlgebra.SpecialLinear.sl J ℝ) := isKilling_typeASpecialLinear
  letI : (typeADiagonalLieCartan («J» := J)).IsCartanSubalgebra := typeADiagonalLieCartan_isCartan
  letI : IsTriangularizable ℝ (typeADiagonalLieCartan («J» := J))
      (LieAlgebra.SpecialLinear.sl J ℝ) := isTriangularizable_typeADiagonalLieCartan
  exact isTriangularizable_comap_lieEquiv Dₐ typeADiagonalLieCartan

local instance rightWeylNecessityRegularity : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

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

include Dₐ hz hx in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2500000 in
/-- An irreducible actual right-normalizer quotient factor of a genuine
compact tensor of level at most two is a two-row coordinate permutation
representation. The extending inducing representation has level one half. -/
theorem exists_typeBRightCompactTensor_twoRow_factor
    (hn : 1 ≤ n) [Nontrivial F]
    (ρ : Representation ℂ R V) (hgρ : C.IsGenuine ρ)
    (μ₀ : Representation ℂ R F) (hg₀ : C.IsGenuine μ₀)
    (σ : Representation ℂ (Nᵣ ⧸ Dᵣ) X) [IsIrreducible σ] :
    letI := typeACoveredCompactChartedSpace C hp
    letI := typeACoveredCompactLieGroup C hp
    ∀ (hρ : IsSmoothFiniteRepresentation (I := Iᵣ) inferInstance ρ)
      (hμ₀ : IsSmoothFiniteRepresentation (I := Iᵣ) inferInstance μ₀),
      HasRepresentationLevelAtMost (I := Iᵣ) inferInstance ρ hρ
        (fun e : U ↦ rootCompactGenerator (I := Iᵣ)
          (typeACoveredCompactPlaneRotation C hp e)
          (typeACoveredCompactPlaneRotation_zero C hp e)) 2 →
      HasRepresentationLevelAtMost (I := Iᵣ) inferInstance μ₀ hμ₀
        (fun e : U ↦ rootCompactGenerator (I := Iᵣ)
          (typeACoveredCompactPlaneRotation C hp e)
          (typeACoveredCompactPlaneRotation_zero C hp e)) (1 / 2) →
      Representation.Equiv (normalizerTensorRepresentation Dᵣ (μ₀.comp (Nᵣ).subtype) σ)
        (ρ.comp (Nᵣ).subtype) →
      ∃ k : ℕ, k ≤ (n + 1) / 2 ∧ Nonempty (Representation.Equiv
        (σ.comp (wᵣ).symm.toMonoidHom) (typeATwoRowFDRep n k).ρ) := by
  classical
  letI := typeACoveredCompactChartedSpace C hp
  letI := typeACoveredCompactLieGroup C hp
  intro hρ hμ₀ hlevel hhalf T
  letI : Module ℝ (X ⊗[ℂ] F) := Module.restrictScalars ℝ ℂ _
  letI : IsScalarTower ℝ ℂ (X ⊗[ℂ] F) := IsScalarTower.restrictScalars ℝ ℂ _
  obtain ⟨ν, hν, ev, hνN⟩ := exists_smooth_compact_extension_of_normalizerEquiv
    (Nᵣ).subtype inferInstance (inferInstance : Module.Finite ℂ (X ⊗[ℂ] F))
    ρ hρ (normalizerTensorRepresentation Dᵣ (μ₀.comp (Nᵣ).subtype) σ) T
  let Z (e : U) := rootCompactGenerator (I := Iᵣ)
    (typeACoveredCompactPlaneRotation C hp e) (typeACoveredCompactPlaneRotation_zero C hp e)
  have hlevelν : HasRepresentationLevelAtMost (I := Iᵣ) inferInstance ν hν Z 2 :=
    (hasRepresentationLevelAtMost_iff_of_equiv _ _ _ _ hν hρ ev Z 2).mpr hlevel
  obtain ⟨e, b, s, u, q, he, hsurj, hCartan, hU, hW, hq, hw, hγ, h0,
      hadd, hperiod, htwo, hanti, hdouble⟩ :=
    exists_typeBRightCompactRoot_rotation_data (C := C) (hp := hp) (D := Dₐ)
      (E := E) (hz := hz) (hx := hx) hn μ₀ hg₀
  let w := (wᵣ).trans u
  let σP : Representation ℂ (P).weylGroup X := σ.comp w.symm.toMonoidHom
  letI : IsIrreducible σP :=
    (irreducible_comp_surjective_iff w.symm.toMonoidHom w.symm.surjective σ).mpr inferInstance
  have hpull : σP.comp w.toMonoidHom = σ := by
    apply DFunLike.ext
    intro g
    change σ (w.symm (w g)) = σ g
    rw [w.symm_apply_apply]
  have hres : ν.comp (Nᵣ).subtype = normalizerTensorRepresentation Dᵣ
      (μ₀.comp (Nᵣ).subtype) (σP.comp w.toMonoidHom) := by
    rw [hpull]
    exact hνN
  have hgν (α : (a).root) :
      ν (typeACoveredCompactPlaneRotation C hp (e α) (2 * Real.pi)) = -1 := by
    rw [htwo α]
    apply LinearMap.ext
    intro x
    apply ev.injective
    change ev (ν C.z x) = ev (-x)
    exact (ev.toIntertwiningMap.isIntertwining _ _ C.z x).trans
      ((hgρ (ev x)).trans (ev.toLinearEquiv.map_neg x).symm)
  have hgμ₀ (α : (a).root) :
      μ₀ (typeACoveredCompactPlaneRotation C hp (e α) (2 * Real.pi)) = -1 := by
    rw [htwo α]
    exact LinearMap.ext hg₀
  letI : (P).IsIrreducible := typeA_rootSystem_isIrreducible b s hCartan hn
  let α₀ : (a).root := (s.symm ⟨0, hn⟩).val
  letI : Nonempty (a).root := ⟨α₀⟩
  have hType : TauCeti.HasCartanType P b (.A n) := ⟨s, hCartan⟩
  let form := (P).posRootForm ℤ
  have hlen (α β : (a).root) : form.rootLength α = form.rootLength β :=
    Langlands.RootData.rootLength_eq_of_hasCartanType_isSimplyLaced
      P b hType (by trivial) form α β
  have hlenB (α β : (a).root) :
      form.form ((P).root α) ((P).root α) = form.form ((P).root β) ((P).root β) := by
    rw [← form.algebraMap_rootLength, ← form.algebraMap_rootLength, hlen α β]
  have hlevel₀ : HasRepresentationLevelAtMost (I := Iᵣ) inferInstance μ₀ hμ₀
      (fun α : (a).root ↦ rootCompactGenerator (I := Iᵣ)
        (typeACoveredCompactPlaneRotation C hp (e α)) (h0 α)) (1 / 2) :=
    ⟨hhalf.1, fun α ↦ hhalf.2 (e α)⟩
  have hlevel' : HasRepresentationLevelAtMost (I := Iᵣ) inferInstance ν hν
      (fun α : (a).root ↦ rootCompactGenerator (I := Iᵣ)
        (typeACoveredCompactPlaneRotation C hp (e α)) (h0 α)) 2 :=
    ⟨hlevelν.1, fun α ↦ hlevelν.2 (e α)⟩
  have hpetite : IsPetiteWeylRepresentation P b σP :=
    isPetiteWeylRepresentation_of_compact_rotation_relations P form.toInvariantForm hlenB b
      (fun α ↦ typeACoveredCompactPlaneRotation C hp (e α)) hγ h0 hadd hperiod
      Dᵣ (Nᵣ).subtype q hq w hw σP μ₀ hμ₀ ν hν hres hgμ₀ hgν
      hlevel₀ hlevel' hanti hdouble
  have heq : σP.comp u.toMonoidHom = σ.comp (wᵣ).symm.toMonoidHom := by
    apply DFunLike.ext
    intro g
    change σ ((wᵣ).symm (u.symm (u g))) = σ ((wᵣ).symm g)
    rw [u.symm_apply_apply]
  rcases petiteWeylRepresentation_typeA_of_weylEquiv s hCartan u hU hpetite with
    htrivial | ⟨k, hk, htwoRow⟩
  · refine ⟨0, Nat.zero_le _, ?_⟩
    change Nonempty (Representation.Equiv (σ.comp (wᵣ).symm.toMonoidHom)
      (Representation.trivial ℂ (Equiv.Perm J) ℂ))
    rw [← heq]
    exact htrivial
  · refine ⟨k + 1, by omega, ?_⟩
    change Nonempty (Representation.Equiv (σ.comp (wᵣ).symm.toMonoidHom)
      (twoRowDeletionKernel (ι := J) k).toRepresentation)
    rw [← heq]
    exact htwoRow

include Dₐ hz hx in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2500000 in
/-- Every nonzero genuine contravariant inducing occurrence in an actual
irreducible right compact petite representation has the same two-row
coordinate permutation factor as its covariant multiplicity. Both quotient
actions are those of the actual right monomial normalizer. -/
theorem exists_typeBRightCompact_inducing_twoRow_multiplicities
    [ConnectedSpace R] (hn : 1 ≤ n)
    (ρ : Representation ℂ R V) [IsIrreducible ρ] (hgρ : C.IsGenuine ρ)
    (δ : Representation ℂ Γ F) [IsIrreducible δ]
    (hgδ : (preimageCover C Dₛ).IsGenuine δ)
    (f : IntertwiningMap (ρ.comp (Γ).subtype) δ) (hf : f ≠ 0) :
    letI := typeACoveredCompactChartedSpace C hp
    letI := typeACoveredCompactLieGroup C hp
    ∀ (hρ : IsSmoothFiniteRepresentation (I := Iᵣ) inferInstance ρ),
      HasRepresentationLevelAtMost (I := Iᵣ) inferInstance ρ hρ
        (fun e : U ↦ rootCompactGenerator (I := Iᵣ)
          (typeACoveredCompactPlaneRotation C hp e)
          (typeACoveredCompactPlaneRotation_zero C hp e)) 2 →
      ∃ (μ₀ : Representation ℂ R F)
        (hμ₀ : IsSmoothFiniteRepresentation (I := Iᵣ) inferInstance μ₀),
        μ₀.comp (Γ).subtype = δ ∧ C.IsGenuine μ₀ ∧ IsIrreducible μ₀ ∧
        HasRepresentationLevelAtMost (I := Iᵣ) inferInstance μ₀ hμ₀
          (fun e : U ↦ rootCompactGenerator (I := Iᵣ)
            (typeACoveredCompactPlaneRotation C hp e)
            (typeACoveredCompactPlaneRotation_zero C hp e)) (1 / 2) ∧
        ∃ k : ℕ, k ≤ (n + 1) / 2 ∧
          Nonempty (Representation.Equiv
            ((normalizerMultiplicityRepresentation Dᵣ
              (μ₀.comp (Nᵣ).subtype) (ρ.comp (Nᵣ).subtype)).comp (wᵣ).symm.toMonoidHom)
            (typeATwoRowFDRep n k).ρ) ∧
          Nonempty (Representation.Equiv
            ((normalizerMultiplicityRepresentation Dᵣ
              (ρ.comp (Nᵣ).subtype) (μ₀.comp (Nᵣ).subtype)).comp (wᵣ).symm.toMonoidHom)
            (typeATwoRowFDRep n k).ρ) := by
  classical
  letI := typeACoveredCompactChartedSpace C hp
  letI := typeACoveredCompactLieGroup C hp
  intro hρ hlevel
  obtain ⟨μ₀, hμ₀, hres, hg₀, hi₀, hhalf, hiσ, _, ⟨T⟩, ⟨Q⟩⟩ :=
    exists_typeBRightCompactNormalizer_tensor_of_inducing_occurrence
      C hp E hz hx ρ hgρ δ hgδ f hf hρ hlevel
  let μN := μ₀.comp (Nᵣ).subtype
  let ρN := ρ.comp (Nᵣ).subtype
  let σ := normalizerMultiplicityRepresentation Dᵣ μN ρN
  let τ := normalizerMultiplicityRepresentation Dᵣ ρN μN
  letI : IsIrreducible μ₀ := hi₀
  letI : IsIrreducible σ := hiσ
  letI : Nontrivial (Representation.asModule μ₀) :=
    IsSimpleModule.nontrivial ℂ[R] (Representation.asModule μ₀)
  letI : Nontrivial F := (Representation.asModuleEquiv μ₀).symm.toEquiv.nontrivial
  obtain ⟨k, hk, ⟨eCov⟩⟩ := exists_typeBRightCompactTensor_twoRow_factor
    (C := C) (hp := hp) (Dₐ := Dₐ) (E := E) (hz := hz) (hx := hx)
    hn ρ hgρ μ₀ hg₀ σ hρ hμ₀ hlevel hhalf T
  let σS := σ.comp (wᵣ).symm.toMonoidHom
  let eQ : Representation.Equiv (τ.comp (wᵣ).symm.toMonoidHom) (Representation.dual σS) :=
    Representation.Equiv.mk Q.toLinearEquiv (fun g ↦ by
      have h := Q.toIntertwiningMap.isIntertwining' ((wᵣ).symm g)
      simpa only [σS, Representation.dual_apply, MonoidHom.comp_apply,
        MulEquiv.coe_toMonoidHom, map_inv] using h)
  let eDual := rightTwoRowNecessity_dualEquiv eCov
  let eContra := eQ.trans (eDual.trans (typeATwoRowFDRep_selfDual n k).symm)
  exact ⟨μ₀, hμ₀, hres, hg₀, hi₀, hhalf, k, hk, ⟨eCov⟩, ⟨eContra⟩⟩

end Langlands.RealCoveringGroups
