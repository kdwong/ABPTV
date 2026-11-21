import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeCExteriorTensorWeyl
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ExteriorTensorRotationLevel
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SphericalPetiteRealization

/-! # Realization of the signed subset Weyl classes in type C -/

noncomputable section

open Matrix Module Representation Set
open scoped BigOperators ContDiff Manifold TensorProduct

namespace Langlands.RealCoveringGroups

variable {ι : Type} {α E H : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}

local notation "Sp" => (Matrix.symplecticGroup ι ℝ : Type _)
local notation "A" => symplecticDiagonalMatrixSubgroup ι
local notation "KC" => symplecticOrthogonalSubgroup ι
local notation "W[" k "]" => (⋀[ℂ]^k (ι → ℂ))
local notation "V[" k "]" => (W[k] ⊗[ℂ] W[k])

variable [TopologicalSpace ↥(symplecticOrthogonalSubgroup ι)]
  [ChartedSpace H ↥(symplecticOrthogonalSubgroup ι)]
  [LieGroup I ∞ ↥(symplecticOrthogonalSubgroup ι)]
  [CompactSpace ↥(symplecticOrthogonalSubgroup ι)] [T2Space ↥(symplecticOrthogonalSubgroup ι)]

local instance typeCTensorModule (k : ℕ) : Module ℂ V[k] := TensorProduct.instModule
local instance typeCTensorAddCommGroup (k : ℕ) : AddCommGroup V[k] :=
  Module.addCommMonoidToAddCommGroup ℂ
local instance typeCTensorRealModule (k : ℕ) : Module ℝ V[k] :=
  Module.restrictScalars ℝ ℂ V[k]
local instance typeCTensorScalarTower (k : ℕ) : IsScalarTower ℝ ℂ V[k] :=
  IsScalarTower.restrictScalars ℝ ℂ V[k]

set_option quotPrecheck false in
local notation "T[" k "]" => (signedSubsetRepresentation (ι := ι) k).comp
  (typeCCompactWeylEquiv (ι := ι)).toMonoidHom

omit [LinearOrder ι] [TopologicalSpace ↥KC] [CompactSpace ↥KC] [T2Space ↥KC] in
/-- The defining action of the compact symplectic coordinate rotation has
weight one on the selected line and weight zero on every other line.

Blueprint: unitary_shimura.type_c_spherical_petite_realization
-/
theorem typeCCoordinateRotation_weights (p : ι) (t : ℝ) (i : ι) :
    let a : ι → ℝ := Pi.single p t
    let g : KC := ⟨symplecticCoordinateRotations (Multiplicative.ofAdd a),
      symplecticCoordinateRotations_mem_orthogonal a⟩
    (symplecticOrthogonalComplexMatrix g).toLin' (Pi.basisFun ℂ ι i) =
      Complex.exp ((((if i = p then (1 : ℤ) else 0) : ℤ) : ℂ) *
        Complex.I * (t : ℂ)) • Pi.basisFun ℂ ι i := by
  intro a g
  change (symplecticOrthogonalComplexMatrix ⟨_, symplecticCoordinateRotations_mem_orthogonal a⟩).toLin'
    (Pi.basisFun ℂ ι i) = _
  rw [symplecticOrthogonalComplexMatrix_coordinateRotations]
  funext j
  rw [Matrix.diagonal_toLin']
  have h (j : ι) : (Real.cos (a j) : ℂ) + Complex.I * (Real.sin (a j) : ℂ) =
      Complex.exp ((a j : ℂ) * Complex.I) := by
    rw [Complex.exp_mul_I]
    simp [mul_comm]
  rw [Pi.smul_apply, smul_eq_mul]
  change ((Real.cos (a j) : ℂ) + Complex.I * (Real.sin (a j) : ℂ)) *
    Pi.basisFun ℂ ι i j = _
  rw [h j]
  by_cases hij : j = i
  · subst j
    by_cases hip : i = p <;> simp [a, hip, Pi.basisFun_apply, mul_comm]
  · simp [Pi.basisFun_apply, hij]

set_option maxHeartbeats 1400000 in
set_option backward.isDefEq.respectTransparency false in
/-- The signed subset Weyl class is realized by a petite compact type
when the prescribed smooth compact rotations have the indicated exterior
weights and the coordinate matrix entries are smooth.

Blueprint: unitary_shimura.type_c_spherical_petite_realization
-/
theorem signedSubsetWeylType_mem_typeCSphericalPetiteWeylConstituents
    (k : ℕ) (hk : k ≤ Fintype.card ι)
    (hEntry : ∀ i j, ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun g : KC ↦ g.val.val i j))
    (γ : α → ℝ → KC) (hs : ∀ a, ContMDiff 𝓘(ℝ, ℝ) I ∞ (γ a))
    (h0 : ∀ a, γ a 0 = 1)
    (hweight : ∀ a, ∃ (e : Basis ι ℂ (ι → ℂ)) (m : ι → ℤ),
      (∀ t i, (symplecticOrthogonalComplexMatrix (γ a t)).toLin' (e i) =
        Complex.exp ((m i : ℂ) * Complex.I * (t : ℂ)) • e i) ∧
      ∀ S : powersetCard ι k,
        let w := ∑ i, m (powersetCard.ofFinEmbEquiv.symm S i)
        (-1 : ℤ) ≤ w ∧ w ≤ 1) :
    ∃ hT : IsIrreducible T[k], weylTypeMk A KC (FDRep.of T[k]) hT ∈
      petiteWeylConstituents A KC (fun a ↦ rootCompactGenerator (I := I) (γ a) (h0 a))
        (Representation.trivial ℂ ↥(A ⊓ KC) ℂ) (trivial_comp_cartan_inclusion A KC) := by
  let : Finite ↥(A ⊓ KC) := finite_typeCCompactCartanIntersection
  let r := symplecticOrthogonalComplexMatrix (ι := ι)
  let q := typeCCompactWeylEquiv (ι := ι)
  have hT : IsIrreducible T[k] := (irreducible_comp_surjective_iff q.toMonoidHom q.surjective _).mpr
    (signedSubsetRepresentation_irreducible k hk)
  refine ⟨hT, ?_⟩
  let hV : Module.Finite ℂ V[k] := Module.Finite.of_basis
    (Basis.tensorProduct ((Pi.basisFun ℂ ι).exteriorPower k) ((Pi.basisFun ℂ ι).exteriorPower k))
  have hC (i j : ι) : ContMDiff I 𝓘(ℝ, ℂ) ∞ (fun g : KC ↦ r g i j) := by
    let : ContMDiffMul 𝓘(ℝ, ℂ) ∞ ℂ := ⟨by
      rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
      exact contDiff_mul.contMDiff⟩
    simp_rw [r, symplecticOrthogonalComplexMatrix_entry]
    exact (Complex.ofRealCLM.contMDiff.comp (hEntry (Sum.inl i) (Sum.inl j))).add
      (contMDiff_const.mul (Complex.ofRealCLM.contMDiff.comp (hEntry (Sum.inr i) (Sum.inl j))))
  have hsm := isSmoothFiniteRepresentation_matrixExteriorTensor (I := I) r k hV hC
  have hlevel := hasRepresentationLevelAtMost_matrixExteriorTensor_of_weights (I := I)
    r k hV hsm γ hs h0 hweight
  have hEq : matrixExteriorTensorRepresentation r k =
      symplecticCompactExteriorTensorRepresentation (ι := ι) k := by
    ext g : 1
    rfl
  have hsm' : IsSmoothFiniteRepresentation (I := I) hV
      (symplecticCompactExteriorTensorRepresentation (ι := ι) k) := hEq ▸ hsm
  have hlevel' : HasRepresentationLevelAtMost hV _ hsm'
      (fun a ↦ rootCompactGenerator (I := I) (γ a) (h0 a)) 2 := by
    cases hEq
    exact hlevel
  exact weylTypeMk_mem_sphericalPetiteWeylConstituents_of_level A KC
    (symplecticCompactExteriorTensorRepresentation (ι := ι) k) hV hsm' _ hlevel' _ hT
    (typeCCompactExteriorTensorSphericalEquiv (ι := ι) k)

end Langlands.RealCoveringGroups
