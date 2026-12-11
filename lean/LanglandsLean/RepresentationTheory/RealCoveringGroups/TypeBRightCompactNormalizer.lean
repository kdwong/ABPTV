import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeACompactCayleyPlaneRotations
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBGenuinePlanePeriod
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBCoveredPlaneGeneration
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalTypeANormalizerProjection
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBRightSpinCliffordExtension
import LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizerMultiplicityDuality
/-! The actual right compact monomial normalizer and its permutation quotient. -/
noncomputable section
open Matrix Module Representation RealCoveringGroup
open Langlands.ClassicalAndExceptionalGroups
open scoped ContDiff Manifold MonoidAlgebra TensorProduct Matrix.Norms.Operator
attribute [local instance] LieRing.ofAssociativeRing
namespace Langlands.RealCoveringGroups
open scoped SpecialOrthogonalCayley
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
set_option quotPrecheck false
set_option Elab.async false
set_option autoImplicit false
variable {n : ℕ} {R : Type*} [Group R]
local notation "J" => Fin (n + 1)
local notation "SL" => Matrix.SpecialLinearGroup J ℝ
local notation "Aₘ" => specialLinearDiagonalCartan J
local notation "Kₘ" => specialLinearOrthogonalSubgroup J
local notation "Nₐ" => (Kₘ ⊓ Subgroup.normalizer (Aₘ : Set SL) : Subgroup SL)
local notation "Dₛ" => (diagonalSignsToSpecialOrthogonal (ι := J)).range
variable (C : AlgebraicDoubleCover (Matrix.specialOrthogonalGroup ((Fin (n + 1))) ℝ) R)
/-- The actual right monomial normalizer is the inverse image of the
matrix special linear compact normalizer under the orthogonal projection. -/
def typeBRightCompactNormalizer : Subgroup R :=
  (Nₐ).comap ((specialOrthogonalToSpecialLinear J).comp C.proj)
local notation "Nᵣ" => typeBRightCompactNormalizer C
local notation "Γ" => C.preimage Dₛ
/-- Projection of the right compact monomial normalizer to its actual matrix normalizer. -/
def typeBRightCompactMatrixNormalizerProjection : Nᵣ →* Nₐ :=
  ((specialOrthogonalToSpecialLinear J).comp C.proj).subgroupComap Nₐ
local notation "pₘ" => typeBRightCompactMatrixNormalizerProjection C
/-- Every monomial compact matrix lifts to the actual right normalizer. -/
theorem typeBRightCompactMatrixNormalizerProjection_surjective : Function.Surjective pₘ := by
  intro g; obtain ⟨r, hr⟩ := C.surjective (typeACompactNormalizerToOrthogonal g)
  have hmat : specialOrthogonalToSpecialLinear J (C.proj r) = g.val := by
    apply Subtype.ext; change (C.proj r).val = g.val.val
    rw [hr, typeACompactNormalizerToOrthogonal_matrix]
  let x : Nᵣ := ⟨r, by
    change specialOrthogonalToSpecialLinear J (C.proj r) ∈ Nₐ; rw [hmat]; exact g.property⟩
  exact ⟨x, Subtype.ext hmat⟩
/-- The coordinate permutation of the actual right monomial normalizer. -/
def typeBRightCompactNormalizerPermutation : Nᵣ →* Equiv.Perm J :=
  (typeACompactNormalizerPermutation (ι := J)).comp pₘ
local notation "permR" => typeBRightCompactNormalizerPermutation C
/-- Every coordinate permutation occurs in the actual right normalizer. -/
theorem typeBRightCompactNormalizerPermutation_surjective : Function.Surjective permR :=
  typeACompactNormalizerPermutation_surjective.comp
    (typeBRightCompactMatrixNormalizerProjection_surjective C)
/-- The full actual covering Cartan lies in the right monomial normalizer. -/
theorem typeBRightCompactCartan_le_normalizer : Γ ≤ Nᵣ := by
  intro r hr
  have hA : specialOrthogonalToSpecialLinear J (C.proj r) ∈ Aₘ := by
    change C.proj r ∈ (Aₘ).comap (specialOrthogonalToSpecialLinear J)
    rw [typeA_diagonalCartan_comap_specialOrthogonal]; exact hr
  exact ⟨⟨C.proj r, rfl⟩, (Aₘ).le_normalizer hA⟩
/-- The kernel is exactly the determinant-one diagonal-sign Cartan
inside the actual right normalizer. -/
theorem typeBRightCompactNormalizerPermutation_ker : (permR).ker = (Γ).subgroupOf Nᵣ := by
  ext r; change typeACompactNormalizerPermutation (pₘ r) = 1 ↔ C.proj r.val ∈ Dₛ
  rw [← MonoidHom.mem_ker, typeACompactNormalizerPermutation_ker]
  change specialOrthogonalToSpecialLinear J (C.proj r.val) ∈ Aₘ ↔ C.proj r.val ∈ Dₛ
  change C.proj r.val ∈ (Aₘ).comap (specialOrthogonalToSpecialLinear J) ↔ _
  rw [typeA_diagonalCartan_comap_specialOrthogonal]
/-- The right monomial quotient is the permutation group on the actual coordinate set. -/
def typeBRightCompactWeylEquiv : Nᵣ ⧸ (permR).ker ≃* Equiv.Perm J :=
  QuotientGroup.quotientKerEquivOfSurjective permR (typeBRightCompactNormalizerPermutation_surjective C)

@[simp] theorem typeBRightCompactWeylEquiv_mk (g : Nᵣ) :
    typeBRightCompactWeylEquiv C (QuotientGroup.mk g) = permR g := rfl
/-- The matrix compact monomial normalizer is finite, since its elements
are determined by a permutation and a finite collection of signs. -/
theorem finite_typeBRight_matrixMonomialNormalizer : Finite Nₐ := by
  classical
  let d (g : Nₐ) : J → ℤˣ := Classical.choose (typeACompactNormalizerPermutation_entries g)
  let parameters (g : Nₐ) := (typeACompactNormalizerPermutation g, d g)
  apply Finite.of_injective parameters; intro g h hgh; have hperm := congrArg Prod.fst hgh
  have hsign := congrArg Prod.snd hgh
  change typeACompactNormalizerPermutation g = typeACompactNormalizerPermutation h at hperm
  change d g = d h at hsign; apply Subtype.ext; apply Subtype.ext; ext i j
  have hg := Classical.choose_spec (typeACompactNormalizerPermutation_entries g) i j
  have hh := Classical.choose_spec (typeACompactNormalizerPermutation_entries h) i j
  change g.val.val i j = if i = typeACompactNormalizerPermutation g j then
    ((d g j : ℤ) : ℝ) else 0 at hg
  rw [hperm, hsign] at hg; exact hg.trans hh.symm
/-- The actual right monomial normalizer is finite; the matrix projection
has finite target and kernel contained in the original double-cover kernel. -/
theorem finite_typeBRightCompactNormalizer : Finite Nᵣ := by
  letI : Finite Nₐ := finite_typeBRight_matrixMonomialNormalizer (n := n)
  letI : Finite C.proj.ker := proj_ker_finite C
  let f : (pₘ).ker → C.proj.ker := fun x ↦ ⟨x.val.val, by
    have hx : pₘ x.val = 1 := x.property
    have hmat := congrArg (fun g : Nₐ ↦ g.val.val) hx
    change (C.proj x.val.val).val = 1 at hmat; exact Subtype.ext hmat⟩
  letI : Finite (pₘ).ker := Finite.of_injective f (by
    intro x y h
    exact Subtype.ext (Subtype.ext (congrArg (fun z : C.proj.ker ↦ z.val) h)))
  exact (MonoidHom.finite_iff_finite_ker_range pₘ).mpr ⟨inferInstance, inferInstance⟩
/-- The actual right covering Cartan is finite. -/
theorem finite_typeBRightCompactCartan : Finite Γ := by
  letI : Finite Nᵣ := finite_typeBRightCompactNormalizer C
  exact Finite.of_injective (Subgroup.inclusion (typeBRightCompactCartan_le_normalizer C))
    (fun x y h ↦ Subtype.ext (congrArg (fun z : Nᵣ ↦ (z : R)) h))
section QuarterRotations
variable [TopologicalSpace R] [IsTopologicalGroup R]
  (hp : IsCoveringMap (C.proj : R → Matrix.specialOrthogonalGroup ((Fin (n + 1))) ℝ))
local notation "U" => (Fin 2 ⊕ Fin (Fintype.card J - 2)) ≃ J
/-- Every actual lifted coordinate quarter rotation belongs to the right
monomial normalizer and its permutation is the corresponding transposition. -/
theorem typeBRightCompactQuarter_rotation_data (e : U) :
    ∃ q : Nᵣ, q.val = typeACoveredCompactPlaneRotation C hp e (Real.pi / 2) ∧
      permR q = Equiv.swap (e (.inl 0)) (e (.inl 1)) := by
  let f := specialOrthogonalEquivSpecialLinearOrthogonalSubgroup (ι := J)
  obtain ⟨g, hg, hperm⟩ := exists_typeACompactNormalizer_signedQuarter e
    (f ∘ typeACompactPlaneRotation e) (Or.inl rfl)
  change g.val = specialOrthogonalToSpecialLinear J
    (typeACompactPlaneRotation e (Real.pi / 2)) at hg
  let r := typeACoveredCompactPlaneRotation C hp e (Real.pi / 2)
  have hr : specialOrthogonalToSpecialLinear J (C.proj r) = g.val := by
    rw [show C.proj r = typeACompactPlaneRotation e (Real.pi / 2) from
      typeACoveredCompactPlaneRotation_proj C hp e (Real.pi / 2)]
    exact hg.symm
  let q : Nᵣ := ⟨r, by
    change specialOrthogonalToSpecialLinear J (C.proj r) ∈ Nₐ; rw [hr]; exact g.property⟩
  have hpq : pₘ q = g := Subtype.ext hr
  refine ⟨q, rfl, ?_⟩
  change typeACompactNormalizerPermutation (pₘ q) = _; rw [hpq, hperm]
end QuarterRotations
section ProductProjection
variable {L : Type*} [Group L]
local notation "T" => Unit ⊕ J
local notation "emb" => (Function.Embedding.inr : J ↪ T)
local notation "Nₘ" => orthogonalProductSplitNormalizer emb
local notation "s" => orthogonalProductSplitWeylAction emb
variable (pL : L →* Matrix.specialOrthogonalGroup ((Unit ⊕ (Fin (n + 1)))) ℝ)
local notation "wᵣ" => typeBRightCompactNormalizerPermutation C
local notation "Dᵣ" => (wᵣ).ker
local notation "N" => (Nₘ).comap (pL.prodMap C.proj)
local notation "m" => (pL.prodMap C.proj).subgroupComap Nₘ
/-- The signed Weyl action of the actual compact product normalizer. -/
def typeBRightCompactProductWeylAction : N →* SignedPermutation J := (s).comp m
local notation "w" => typeBRightCompactProductWeylAction C pL
local notation "D" => (w).ker
/-- The right compact factor of the full type B normalizer belongs to
the actual right monomial normalizer. -/
def typeBRightCompactNormalizerProjection : N →* Nᵣ := by
  let p := (MonoidHom.snd L R).comp (N).subtype
  refine p.codRestrict Nᵣ (fun g ↦ ?_)
  change specialOrthogonalToSpecialLinear J (C.proj g.val.2) ∈
    specialLinearOrthogonalSubgroup J ⊓ Subgroup.normalizer (specialLinearDiagonalCartan J)
  exact (orthogonalProductTypeANormalizerProjection emb (m g)).property
local notation "p" => typeBRightCompactNormalizerProjection C pL
/-- The right permutation is the unsigned part of the full signed type B action. -/
theorem typeBRightCompactNormalizerProjection_permutation (g : N) : wᵣ (p g) = (w g).right := by
  change typeACompactNormalizerPermutation (typeBRightCompactMatrixNormalizerProjection C (p g)) = _
  have he : typeBRightCompactMatrixNormalizerProjection C (p g) =
      orthogonalProductTypeANormalizerProjection emb (m g) := Subtype.ext rfl
  rw [he]; exact orthogonalProductTypeANormalizerProjection_permutation emb (m g)
/-- Every right monomial element lifts to a matched full compact
normalizer element with trivial Weyl sign component. -/
theorem exists_typeBRightCompactNormalizerProjection_lift (hL : Function.Surjective pL) (r : Nᵣ) :
    ∃ g : N, p g = r ∧ w g = ⟨1, wᵣ r⟩ := by
  let q := typeBRightCompactMatrixNormalizerProjection C r
  obtain ⟨a, ha, hw⟩ := exists_orthogonalProductTypeANormalizerProjection_lift
    (Equiv.sumComm J Unit) q
  change orthogonalProductTypeANormalizerProjection emb a = q at ha
  change s a = ⟨1, typeACompactNormalizerPermutation q⟩ at hw
  have hR : C.proj r.val = a.val.2 := by
    apply Subtype.ext
    have h := congrArg (fun g ↦ g.val.val) ha
    change a.val.2.val = (C.proj r.val).val at h; exact h.symm
  obtain ⟨x, hx⟩ := hL a.val.1
  let g : N := ⟨(x, r.val), by change (pL x, C.proj r.val) ∈ Nₘ; rw [hx, hR]; exact a.property⟩
  have hm : m g = a := Subtype.ext (Prod.ext hx hR)
  refine ⟨g, Subtype.ext rfl, ?_⟩
  change s (m g) = ⟨1, wᵣ r⟩; rw [hm, hw]
  rfl
/-- The actual full type B Cartan maps onto the actual right covering Cartan kernel. -/
theorem typeBRightCompactNormalizerProjection_map_cartan
    (hL : Function.Surjective pL) : (D).map p = Dᵣ := by
  apply le_antisymm
  · rintro _ ⟨g, hg, rfl⟩; change wᵣ (p g) = 1
    rw [typeBRightCompactNormalizerProjection_permutation,
      show w g = 1 from hg]
    rfl
  · intro r hr; obtain ⟨g, hgr, hw⟩ := exists_typeBRightCompactNormalizerProjection_lift C pL hL r
    refine Subgroup.mem_map.mpr ⟨g, ?_, hgr⟩
    change w g = 1; rw [hw, show wᵣ r = 1 from hr]
    rfl
/-- The full contravariant right-factor multiplicity inflates through
the unsigned permutation quotient of the full type B Weyl action. -/
def typeBRightCompactSingleFactorMultiplicityEquiv (hL : Function.Surjective pL)
    {F V X : Type*} [AddCommGroup F] [Module ℂ F]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup X] [Module ℂ X]
    (μ : Representation ℂ R V) (μ₀ : Representation ℂ R F) (σ : Representation ℂ (Equiv.Perm J) X)
    (e : Representation.Equiv (normalizerMultiplicityRepresentation Dᵣ
        (μ.comp (Nᵣ).subtype) (μ₀.comp (Nᵣ).subtype))
      (σ.comp (typeBRightCompactWeylEquiv C).toMonoidHom)) :
    Representation.Equiv (normalizerMultiplicityRepresentation D
        (μ.comp ((MonoidHom.snd L R).comp (N).subtype))
        (μ₀.comp ((MonoidHom.snd L R).comp (N).subtype)))
      (σ.comp (SemidirectProduct.rightHom.comp (QuotientGroup.kerLift w))) := by
  have hm := typeBRightCompactNormalizerProjection_map_cartan C pL hL
  let q := QuotientGroup.map D Dᵣ p ((Subgroup.map_le_iff_le_comap).mp hm.le)
  let a := μ.comp (Nᵣ).subtype; let b := μ₀.comp (Nᵣ).subtype
  let F := normalizerMultiplicityEquiv_comp_of_map_eq D Dᵣ p hm a b
  refine F.symm.trans (Representation.Equiv.mk e.toLinearEquiv (fun x ↦ ?_))
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  change e.toLinearMap.comp (normalizerMultiplicityRepresentation Dᵣ a b
    (QuotientGroup.mk (p g))) = (σ (w g).right).comp e.toLinearMap
  rw [← typeBRightCompactNormalizerProjection_permutation C pL g]
  exact e.isIntertwining' (q (QuotientGroup.mk g))
end ProductProjection
section TensorMultiplicity
variable {V F : Type*}
local notation "N" => Nᵣ
local notation "D" => (typeBRightCompactNormalizerPermutation C).ker
/-- For a finite group over the complex numbers, a nonzero map to an irreducible representation
gives an injective intertwiner in the other direction, by Maschke's theorem. -/
theorem exists_injective_intertwiner_of_nonzero_irreducible_quotient
    {H V F : Type*} [Group H] [Finite H] [AddCommGroup V] [Module ℂ V] [AddCommGroup F] [Module ℂ F]
    (τ : Representation ℂ H V) (δ : Representation ℂ H F) [IsIrreducible δ]
    (f : IntertwiningMap τ δ) (hf : f ≠ 0) :
    ∃ g : IntertwiningMap δ τ, Function.Injective g := by
  have hs := (IsIrreducible.surjective_or_eq_zero f).resolve_right hf
  let A := IntertwiningMap.equivLinearMapAsModule τ δ f
  letI : Module.Projective ℂ[H] (Representation.asModule δ) :=
    Module.projective_of_isSemisimpleRing _ _
  obtain ⟨b, hb⟩ := A.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hs)
  let g := (IntertwiningMap.equivLinearMapAsModule δ τ).symm b
  have hfg (v : F) : f (g v) = v := DFunLike.congr_fun hb v
  refine ⟨g, fun x y h ↦ ?_⟩
  exact (hfg x).symm.trans ((congrArg f h).trans (hfg y))
/-- The actual Cartan denominator of the right monomial normalizer is
the original inverse image of the determinant-one diagonal signs. -/
def typeBRightCompactNormalizerCartanEquiv : D ≃* Γ :=
  (MulEquiv.subgroupCongr (typeBRightCompactNormalizerPermutation_ker C)).trans
    (Subgroup.subgroupOfEquivOfLe (typeBRightCompactCartan_le_normalizer C))

@[simp] theorem typeBRightCompactNormalizerCartanEquiv_val (d : D) :
    (typeBRightCompactNormalizerCartanEquiv C d : R) = d.val.val := rfl
variable [TopologicalSpace R] [IsTopologicalGroup R] [T2Space R] [ConnectedSpace R] [AddCommGroup V]
  [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]
local notation "U" => (Fin 2 ⊕ Fin (Fintype.card J - 2)) ≃ J
local notation "S" => LieSubalgebra.toSubmodule (LieAlgebra.Orthogonal.so J ℝ)
local notation "Iᵣ" => 𝓘(ℝ, ↥S)
variable [TopologicalSpace (CliffordAlgebra (QuadraticMap.weightedSumSquares ℝ (fun _ : (Fin (n +
  1)) ↦ (-1 : ℝ))))] [IsModuleTopology ℝ (CliffordAlgebra (QuadraticMap.weightedSumSquares ℝ (fun _
  : (Fin (n + 1)) ↦ (-1 : ℝ))))] (hp : IsCoveringMap (C.proj : R → Matrix.specialOrthogonalGroup
  ((Fin (n + 1))) ℝ)) (E : R ≃ₜ* spinGroup (QuadraticMap.weightedSumSquares ℝ (fun _ : (Fin (n + 1))
  ↦ (-1 : ℝ)))) (hz : (E C.z : CliffordAlgebra (QuadraticMap.weightedSumSquares ℝ (fun _ : (Fin (n +
  1)) ↦ (-1 : ℝ)))) = -1) (hx : ∀ r, (C.proj r).val = LinearMap.toMatrixAlgEquiv' (spinVectorAction
  (QuadraticMap.weightedSumSquares ℝ (fun _ : (Fin (n + 1)) ↦ (-1 : ℝ))) (E r) : Module.End ℝ ((Fin
  (n + 1)) → ℝ)))
local instance rightTensorRegularity : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]; exact ENat.LEInfty.out⟩
include hz hx in
/-- Restriction to the actual finite right monomial normalizer preserves irreducibility for every
genuine smooth irreducible compact representation whose coordinate-plane level is at most two. -/
theorem isIrreducible_typeBRightCompactNormalizer_of_petite
    (hV : Module.Finite ℂ V) (ρ : Representation ℂ R V) [IsIrreducible ρ]
    (hg : C.IsGenuine ρ) :
    letI := typeACoveredCompactChartedSpace C hp; letI := typeACoveredCompactLieGroup C hp
    ∀ (hρ : IsSmoothFiniteRepresentation (I := Iᵣ) hV ρ),
      HasRepresentationLevelAtMost (I := Iᵣ) hV ρ hρ (fun e : U ↦ rootCompactGenerator (I := Iᵣ)
          (typeACoveredCompactPlaneRotation C hp e)
          (typeACoveredCompactPlaneRotation_zero C hp e)) 2 →
      IsIrreducible (ρ.comp (typeBRightCompactNormalizer C).subtype) := by
  letI := typeACoveredCompactChartedSpace C hp; letI := typeACoveredCompactLieGroup C hp
  intro hρ hlevel
  apply isIrreducible_comp_of_genuine_petite_quarter_rotations hV ρ hρ
    (fun e : U ↦ typeACoveredCompactPlaneRotation C hp e)
    (fun e ↦ contMDiff_typeACoveredCompactPlaneRotation C hp e)
    (typeACoveredCompactPlaneRotation_zero C hp)
    (typeACoveredCompactPlaneRotation_add C hp)
    (typeACoveredCompactPlaneRotation_four_pi C hp)
    (fun e ↦ genuine_typeBCoveredCompactPlaneRotation_two_pi C hp E hz hx ρ hg e)
    hlevel.2 (closure_typeBCoveredCompactPlaneRotations_eq_top C hp)
    (typeBRightCompactNormalizer C).subtype
  intro e; obtain ⟨q, hq, _⟩ := typeBRightCompactQuarter_rotation_data C hp e; exact ⟨q, hq⟩
variable [FiniteDimensional ℂ V] [AddCommGroup F] [Module ℂ F] [Module ℝ F]
  [IsScalarTower ℝ ℂ F] [FiniteDimensional ℂ F]
include hz hx in
/-- A genuine right compact petite type containing the genuine inducing type has an irreducible
quotient multiplicity factor on the actual right normalizer. Its restriction is the evaluation
tensor product with the constructed half-level compact extension. The original contravariant
multiplicity is the dual of this quotient factor. -/
theorem exists_typeBRightCompactNormalizer_tensor_of_inducing_occurrence
    (ρ : Representation ℂ R V) [IsIrreducible ρ] (hgρ : C.IsGenuine ρ)
    (δ : Representation ℂ Γ F) [IsIrreducible δ] (hgδ : (preimageCover C Dₛ).IsGenuine δ)
    (f : IntertwiningMap (ρ.comp (Γ).subtype) δ) (hf : f ≠ 0) :
    letI := typeACoveredCompactChartedSpace C hp; letI := typeACoveredCompactLieGroup C hp
    ∀ (hρ : IsSmoothFiniteRepresentation (I := Iᵣ) inferInstance ρ),
      HasRepresentationLevelAtMost (I := Iᵣ) inferInstance ρ hρ
        (fun e : U ↦ rootCompactGenerator (I := Iᵣ) (typeACoveredCompactPlaneRotation C hp e)
          (typeACoveredCompactPlaneRotation_zero C hp e)) 2 →
      ∃ (μ₀ : Representation ℂ R F) (hμ₀ : IsSmoothFiniteRepresentation (I := Iᵣ) inferInstance μ₀),
        μ₀.comp (Γ).subtype = δ ∧ C.IsGenuine μ₀ ∧ IsIrreducible μ₀ ∧
        HasRepresentationLevelAtMost (I := Iᵣ) inferInstance μ₀ hμ₀
          (fun e : U ↦ rootCompactGenerator (I := Iᵣ) (typeACoveredCompactPlaneRotation C hp e)
            (typeACoveredCompactPlaneRotation_zero C hp e)) (1 / 2) ∧
        let ρN := ρ.comp (N).subtype; let μN := μ₀.comp (N).subtype
        let σ := normalizerMultiplicityRepresentation D μN ρN
        IsIrreducible σ ∧
        IsIsotypicOfType ℂ[D] (Representation.asModule (ρN.comp (D).subtype))
          (Representation.asModule (μN.comp (D).subtype)) ∧
        Nonempty (Representation.Equiv (normalizerTensorRepresentation D μN σ) ρN) ∧
        Nonempty (Representation.Equiv (normalizerMultiplicityRepresentation D ρN μN) σ.dual) := by
  letI := typeACoveredCompactChartedSpace C hp; letI := typeACoveredCompactLieGroup C hp
  intro hρ hlevel; letI : Finite Γ := finite_typeBRightCompactCartan C
  letI : Finite N := finite_typeBRightCompactNormalizer C; letI : Finite D := inferInstance
  obtain ⟨_, μ₀, _, hres, hg₀, hi₀, hμ₀, hhalf⟩ :=
    exists_typeB_right_inducing_spin_extension C hp E hz hx δ inferInstance hgδ
  let ρN := ρ.comp (N).subtype; let μN := μ₀.comp (N).subtype
  let eΓ := typeBRightCompactNormalizerCartanEquiv C
  have hμD : μN.comp (D).subtype = δ.comp eΓ.toMonoidHom := by
    apply DFunLike.ext; intro d; change μ₀ d.val.val = δ (eΓ d)
    rw [← typeBRightCompactNormalizerCartanEquiv_val C d]; exact DFunLike.congr_fun hres (eΓ d)
  letI : IsIrreducible (δ.comp eΓ.toMonoidHom) :=
    (irreducible_comp_surjective_iff eΓ.toMonoidHom eΓ.surjective δ).mpr inferInstance
  letI : IsIrreducible (μN.comp (D).subtype) := hμD.symm ▸ inferInstance
  letI : IsIrreducible ρN :=
    isIrreducible_typeBRightCompactNormalizer_of_petite C hp E hz hx inferInstance ρ hgρ hρ hlevel
  obtain ⟨g, hginj⟩ := exists_injective_intertwiner_of_nonzero_irreducible_quotient
    (ρ.comp (Γ).subtype) δ f hf
  let gD : IntertwiningMap (μN.comp (D).subtype) (ρN.comp (D).subtype) :=
    { toLinearMap := g.toLinearMap
      isIntertwining' d := by
        have h := g.isIntertwining' (eΓ d); have h₀ := DFunLike.congr_fun hres (eΓ d)
        change g.toLinearMap.comp (δ (eΓ d)) = (ρ (eΓ d : R)).comp g.toLinearMap at h
        change μ₀ (eΓ d : R) = δ (eΓ d) at h₀; rw [← h₀] at h
        change g.toLinearMap.comp (μ₀ d.val.val) = (ρ d.val.val).comp g.toLinearMap
        simpa only [eΓ, typeBRightCompactNormalizerCartanEquiv_val] using h }
  have hgD : Function.Injective gD := fun x y h ↦ hginj h
  let σ := normalizerMultiplicityRepresentation D μN ρN
  have hiσ : IsIrreducible σ := normalizerMultiplicity_irreducible_of_contains D μN ρN gD hgD
  have hiso := normalizerRestriction_isIsotypic_of_contains D μN ρN gD hgD
  let T := normalizerMultiplicityEvaluationEquiv_of_finite D μN ρN gD hgD
  let Q := normalizerMultiplicityDualEquiv D μN ρN
  exact ⟨μ₀, hμ₀, hres, hg₀, hi₀, hhalf, hiσ, hiso, ⟨T⟩, ⟨Q⟩⟩
end TensorMultiplicity
end Langlands.RealCoveringGroups
