import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeCCompactPhaseDimension
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeCMixedExteriorHighestWeight
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeCTwoRowPetiteRealization

/-! # Spherical multiplicities at total phase weight zero in type C -/

noncomputable section

open Matrix Module Representation Set
open scoped Manifold ContDiff TensorProduct MonoidAlgebra

namespace Langlands.RealCoveringGroups

attribute [local instance] LieRing.ofAssociativeRing

variable {n : ℕ} {E H V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace ↥(symplecticOrthogonalSubgroup (Fin n))]
  [ChartedSpace H ↥(symplecticOrthogonalSubgroup (Fin n))]
  [LieGroup I ∞ ↥(symplecticOrthogonalSubgroup (Fin n))]
  [T2Space ↥(symplecticOrthogonalSubgroup (Fin n))]
  [ConnectedSpace ↥(symplecticOrthogonalSubgroup (Fin n))]
  [CompactSpace ↥(symplecticOrthogonalSubgroup (Fin n))]
  [IsTopologicalGroup ↥(symplecticOrthogonalSubgroup (Fin n))]
  [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]

local notation "J" => Fin n
local notation "KC" => symplecticOrthogonalSubgroup (Fin n)
local notation "AC" => symplecticDiagonalMatrixSubgroup (Fin n)
local notation "𝔨" => GroupLieAlgebra I KC
local notation "L" => Matrix (Fin n) (Fin n) ℂ
local notation "β" => (typeCCompactCoordinatePhase (ι := Fin n))
local notation "Z" => (fun i : Fin n ↦ rootCompactGenerator (I := I) (β i)
  (typeCCompactCoordinatePhase_zero i))

local instance : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

local instance : LieGroup I (minSmoothness ℝ 3) ↥(symplecticOrthogonalSubgroup (Fin n)) :=
  LieGroup.of_le (n := ∞) ENat.LEInfty.out

local notation "U[" j "]" => (⋀[ℂ]^j (J → ℂ))
local notation "V[" j "]" => (U[j] ⊗[ℂ] U[j])
local notation "r[" j "]" => symplecticCompactMixedExteriorTensorRepresentation (ι := J) j
local notation "F[" r "]" => compactMultiplicityRepresentation (μ := r)
  (trivial_comp_cartan_inclusion AC KC)
local notation "M" => (AC ⊓ KC)
local notation "N" => (KC ⊓ Subgroup.normalizer (AC : Set (Matrix.symplecticGroup J ℝ)))
set_option quotPrecheck false in
local notation "B" => (AC).subgroupOf N

local instance zeroPhaseTensorModule (j : ℕ) : Module ℂ V[j] := TensorProduct.instModule
local instance zeroPhaseTensorGroup (j : ℕ) : AddCommGroup V[j] := Module.addCommMonoidToAddCommGroup ℂ
local instance zeroPhaseTensorRealModule (j : ℕ) : Module ℝ V[j] := Module.restrictScalars ℝ ℂ V[j]
local instance zeroPhaseTensorTower (j : ℕ) : IsScalarTower ℝ ℂ V[j] := IsScalarTower.restrictScalars ℝ ℂ V[j]

set_option backward.isDefEq.respectTransparency false in
omit [TopologicalSpace ↥KC] [T2Space ↥KC] [ConnectedSpace ↥KC] [CompactSpace ↥KC]
  [IsTopologicalGroup ↥KC] in
private theorem nontrivial_typeC_sphericalMultiplicity_of_fixed
    {X : Type*} [AddCommGroup X] [Module ℂ X] (σ : Representation ℂ KC X)
    (x : X) (hx : x ≠ 0)
    (hfix : ∀ g : ↥M, σ (Subgroup.inclusion (inf_le_right : M ≤ KC) g) x = x) :
    Nontrivial (CompactMultiplicity AC KC (Representation.trivial ℂ ↥M ℂ) σ) := by
  let : Finite ↥M := finite_typeCCompactCartanIntersection
  let e := (normalizerCartanIntersectionEquiv AC KC).trans (MulEquiv.subgroupCongr (inf_comm KC AC))
  let : Finite ↥B := Finite.of_equiv ↥M e.symm.toEquiv
  let : Fintype ↥B := Fintype.ofFinite _
  let : Invertible (Fintype.card ↥B : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  let P := Representation.invariants ((compactNormalizerTypeRestriction AC KC σ).comp (B).subtype)
  have hm : x ∈ P := by
    rw [show P = _ from typeC_normalizer_invariants_eq_cartan_invariants σ]
    exact hfix
  let : Nontrivial P := ⟨⟨⟨x,hm⟩, 0, fun h ↦ hx (congrArg Subtype.val h)⟩⟩
  let : Nontrivial (Module.Dual ℂ P) := inferInstance
  let f := sphericalCompactMultiplicityEquivDualInvariants AC KC σ
  obtain ⟨a, ha⟩ := exists_ne (0 : Module.Dual ℂ P)
  exact ⟨⟨f.symm a, f.symm 0, fun h ↦ ha (f.symm.injective h)⟩⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 6500000 in
/-- A smooth irreducible compact type with a nonzero zero-phase vector
has irreducible spherical multiplicity under the coordinate level bounds.

Blueprint: unitary_shimura.type_c_phase_highest_weights
-/
theorem typeC_sphericalMultiplicity_irreducible_of_zero_phaseWeight
    (hEntry : ∀ p q, ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun g : KC ↦ g.val.val p q))
    (hV : Module.Finite ℂ V) (ρ : Representation ℂ KC V) [Representation.IsIrreducible ρ]
    (hρ : IsSmoothFiniteRepresentation (I := I) hV ρ)
    (e : (ℂ ⊗[ℝ] 𝔨) ≃ₗ⁅ℂ⁆ L)
    (he : ∀ i, e (Complex.I ⊗ₜ[ℝ] Z i) = Matrix.single i i 1)
    (hs : ∀ i, ContMDiff 𝓘(ℝ, ℝ) I ∞ (β i))
    (hl : ∀ i z, (imaginaryFiniteRepresentationDifferential hV ρ hρ (Z i)).HasEigenvalue z → ‖z‖ ≤ 2)
    (α : ∀ i j : J, i ≠ j → ℝ → KC)
    (hsα : ∀ i j hij, ContMDiff 𝓘(ℝ, ℝ) I ∞ (α i j hij))
    (h0α : ∀ i j hij, α i j hij 0 = 1)
    (hα : ∀ i j hij t, (α i j hij t).val =
      symplecticBlockInclusion (symplecticPairEquiv i j hij) (symplecticPlaneRotation t))
    (hlα : ∀ i j hij z, (imaginaryFiniteRepresentationDifferential hV ρ hρ
      (rootCompactGenerator (α i j hij) (h0α i j hij))).HasEigenvalue z → ‖z‖ ≤ 2)
    (u : V) (hu : u ≠ 0)
    (huweight : ∀ i, finiteRepresentationDifferential hV ρ hρ (Z i) u = 0) :
    Representation.IsIrreducible F[ρ] := by
  let := hV
  obtain ⟨m,v,hv,hD,hU,hdom,hm,hcount⟩ :=
    typeC_exists_compactHighestWeightVector_of_zero_phaseWeight hV ρ hρ e he hs hl α hsα h0α hα hlα
      u hu huweight
  let P := Finset.univ.filter fun p ↦ m p = 1
  let S := Finset.univ.filter fun p ↦ m p = -1
  have hPS : Disjoint P S := Finset.disjoint_left.mpr (fun i hp hn ↦ by
    have h := (Finset.mem_filter.mp hp).2
    have h' := (Finset.mem_filter.mp hn).2
    omega)
  cases hP : P.card with
  | zero =>
    have hS : S.card = 0 := hcount.symm.trans hP
    have hm0 (i : J) : m i = 0 := by
      have hp : i ∉ P := by simp [Finset.card_eq_zero.mp hP]
      have hn : i ∉ S := by simp [Finset.card_eq_zero.mp hS]
      simp only [P, S, Finset.mem_filter, Finset.mem_univ, true_and] at hp hn
      rcases hm i with h | h | h
      · exact False.elim (hn h)
      · exact h
      · exact False.elim (hp h)
    have hfixed := typeC_compact_fixed_of_highestWeight_zero hV ρ hρ e v hv
      (fun i ↦ by simpa [hm0 i] using hD i) hU
    exact typeC_sphericalMultiplicity_irreducible_of_compactFixed hV ρ hρ hs hl α hsα h0α hα hlα
      v hv hfixed
  | succ k =>
    have hS : S.card = k+1 := hcount.symm.trans hP
    have hk : 2 * (k+1) ≤ Fintype.card J := by
      have hh := Finset.card_le_univ (P ∪ S)
      rw [Finset.card_union_of_disjoint hPS, hP, hS] at hh
      omega
    let hT : Module.Finite ℂ V[k+1] := inferInstance
    let hσ := isSmoothFiniteRepresentation_typeC_mixedExteriorTensor (I := I) (k+1) hT hEntry
    let d := (complexifiedFiniteRepresentationLieHom hT r[k+1] hσ).comp e.symm.toLieHom
    have hd (i : J) (z : V[k+1]) :
        d (Matrix.single i i 1) z = Complex.I • finiteRepresentationDifferential hT r[k+1] hσ (Z i) z := by
      change complexifiedFiniteRepresentationLieHom hT r[k+1] hσ (e.symm (Matrix.single i i 1)) z = _
      rw [← he i, e.symm_apply_apply]
      rfl
    obtain ⟨w,hw,hwker,hwD,hwU,hwline⟩ :=
      exists_typeC_mixedExterior_highestWeight_line (k := k) hT hσ hs d hd m hm hdom hP hS
    have hconvert (z : V[k+1]) (i : J) :
        d (Matrix.single i i 1) z = (m i : ℂ) • z ↔
          finiteRepresentationDifferential hT r[k+1] hσ (Z i) z = (-Complex.I * (m i : ℂ)) • z := by
      rw [hd]
      constructor
      · intro hh
        have h' := congrArg (fun y : V[k+1] ↦ -Complex.I • y) hh
        simpa only [smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul] using h'
      · intro hh
        rw [hh, smul_smul, ← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul]
    obtain ⟨Y,hYsimple,hwY,hYspan⟩ := exists_typeC_irreducible_mixedExteriorSubmodule_of_phaseLine
      (k+1) hT hσ m w hw (fun i ↦ (hconvert w i).mp (hwD i))
      (fun z hz ↦ hwline z (fun i ↦ (hconvert z i).mpr (hz i)))
    let τ : Representation ℂ KC (RestrictScalars ℂ ℂ[↥KC] Y) :=
      Representation.ofModule (k := ℂ) (G := ↥KC) (↥Y)
    let : Representation.IsIrreducible (G := ↥KC) (k := ℂ)
        (V := RestrictScalars ℂ ℂ[↥KC] ↥Y) τ :=
      (isSimpleModule_iff_irreducible_ofModule (k := ℂ) (G := ↥KC) (↥Y)).mp hYsimple
    let eY : τ.asModule ≃ₗ[ℂ[↥KC]] ↥Y :=
      { τ.asModuleEquiv.toAddEquiv.trans (RestrictScalars.addEquiv ℂ ℂ[↥KC] ↥Y) with
        map_smul' := Representation.smul_ofModule_asModule ↥Y }
    let jY : τ.IntertwiningMap r[k+1] :=
      (IntertwiningMap.equivLinearMapAsModule τ r[k+1]).symm (Y.subtype.comp eY.toLinearMap)
    let JY := jY.toLinearMap
    have hJY (z : RestrictScalars ℂ ℂ[↥KC] Y) :
        JY z = r[k+1].asModuleEquiv (eY z : r[k+1].asModule) := rfl
    have hj : Function.Injective JY := fun x y h ↦
      eY.injective (Y.subtype_injective (r[k+1].asModuleEquiv.injective (by rwa [hJY, hJY] at h)))
    have hjg (g : KC) (z : RestrictScalars ℂ ℂ[↥KC] Y) : JY (τ g z) = r[k+1] g (JY z) := by
      exact LinearMap.congr_fun (jY.isIntertwining' g) z
    let : Module ℝ (RestrictScalars ℂ ℂ[↥KC] Y) := Module.restrictScalars ℝ ℂ _
    let : IsScalarTower ℝ ℂ (RestrictScalars ℂ ℂ[↥KC] Y) := IsScalarTower.restrictScalars ℝ ℂ _
    let hY : Module.Finite ℂ (RestrictScalars ℂ ℂ[↥KC] Y) := Module.Finite.of_injective JY hj
    let hτ := isSmoothFiniteRepresentation_of_injective_intertwining (I := I)
      (W := RestrictScalars ℂ ℂ[↥KC] ↥Y) hT hY r[k+1] τ hσ JY hj hjg
    let y : RestrictScalars ℂ ℂ[↥KC] Y := eY.symm ⟨r[k+1].asModuleEquiv.symm w, hwY⟩
    have hjy : JY y = w := by
      rw [hJY, show eY y = _ from eY.apply_symm_apply _]
      exact r[k+1].asModuleEquiv.apply_symm_apply w
    have hy : y ≠ 0 := fun h ↦ hw (by rw [← hjy, h, map_zero])
    let dY := complexifiedFiniteRepresentationLieHom (I := I) (K := ↥KC)
      (V := RestrictScalars ℂ ℂ[↥KC] ↥Y) hY τ hτ
    let D := dY.comp e.symm.toLieHom
    have hnat (X : ℂ ⊗[ℝ] 𝔨) (z : RestrictScalars ℂ ℂ[↥KC] Y) :
        JY (dY X z) = complexifiedFiniteRepresentationLieHom hT r[k+1] hσ X (JY z) := by
      induction X using TensorProduct.induction_on with
      | zero => simp
      | tmul c X =>
        simp only [dY, complexifiedFiniteRepresentationLieHom_apply, complexifiedFiniteRepresentationDifferential_tmul,
          LinearMap.smul_apply, map_smul]
        rw [finiteRepresentationDifferential_natural_of_intertwining (I := I)
          (W := RestrictScalars ℂ ℂ[↥KC] ↥Y) hT hY r[k+1] τ hσ hτ JY hjg]
      | add X X' h h' =>
        simp only [map_add, LinearMap.add_apply, h, h']
    have hyD (i : J) : D (Matrix.single i i 1) y = (m i : ℂ) • y := by
      apply hj
      rw [map_smul, show JY (D (Matrix.single i i 1) y) = d (Matrix.single i i 1) (JY y)
        from hnat _ _, hjy, hwD]
    have hyU (i j : J) (hij : i < j) : D (Matrix.single i j 1) y = 0 := by
      apply hj
      rw [map_zero, show JY (D (Matrix.single i j 1) y) = d (Matrix.single i j 1) (JY y)
        from hnat _ _, hjy, hwU i j hij]
    have hEq : ∃ f : ρ.Equiv τ, f v = y := by
      apply exists_typeC_compactRepresentationEquiv_of_same_highestWeight
        (I := I) (W := RestrictScalars ℂ ℂ[↥KC] ↥Y) hV hY ρ τ hρ hτ e m v y hv hy
      · exact hD
      · exact hyD
      · exact hU
      · exact hyU
    obtain ⟨f, _⟩ := hEq
    let T := typeC_mixedExteriorTensorContraction (ι := J) k
    let R := T.ker.toRepresentation
    have hJker (z : RestrictScalars ℂ ℂ[↥KC] Y) : JY z ∈ T.ker := by
      have hle : ℂ[↥KC] ∙ r[k+1].asModuleEquiv.symm w ≤ T.ker.asSubmodule :=
        Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hwker)
      rw [hJY]
      exact hle (hYspan (eY z).property)
    let j : τ.IntertwiningMap R :=
      ⟨JY.codRestrict T.ker.toSubmodule hJker, fun g ↦ LinearMap.ext fun z ↦ Subtype.ext (hjg g z)⟩
    let i := j.comp f.toIntertwiningMap
    have hi : Function.Injective i := by
      intro x x' h
      apply f.injective
      apply hj
      exact congrArg (fun z : T.ker.toSubmodule ↦ z.val) h
    let hR : Module.Finite ℂ T.ker.toSubmodule := inferInstance
    let : Module ℝ T.ker.toSubmodule := Module.restrictScalars ℝ ℂ _
    let : IsScalarTower ℝ ℂ T.ker.toSubmodule := IsScalarTower.restrictScalars ℝ ℂ _
    let hRsm := isSmoothFiniteRepresentation_of_injective_intertwining hT hR r[k+1] R hσ
      T.ker.toSubmodule.subtype T.ker.toSubmodule.subtype_injective (fun _ _ ↦ rfl)
    let : IsSemisimpleRepresentation R := isSemisimpleRepresentation_of_smoothFinite hR R hRsm
    let : IsIrreducible F[R] := typeCCompactMixedContractionKernelSpherical_irreducible k hk
    have hzero := typeC_spherical_fixed_eq_zeroPhaseWeight_of_nonzero_zeroPhaseWeight
      hV ρ hρ hs hl α hsα h0α hα hlα ⟨u,hu,huweight⟩
    dsimp only at hzero
    have huM : u ∈ Representation.invariants
        (ρ.comp (Subgroup.inclusion (inf_le_right : M ≤ KC))) := by
      rw [hzero]
      exact (Submodule.mem_iInf _).mpr (fun i ↦ Module.End.mem_eigenspace_iff.mpr
        (by simpa using huweight i))
    let : Nontrivial (CompactMultiplicity AC KC (Representation.trivial ℂ ↥M ℂ) ρ) :=
      nontrivial_typeC_sphericalMultiplicity_of_fixed ρ u hu huM
    obtain ⟨E⟩ := exists_sphericalMultiplicity_equiv_of_injective_intertwiner AC KC i hi
    apply (Representation.irreducible_iff_isSimpleModule_asModule F[ρ]).mpr
    let fW := LinearEquiv.ofBijective
      (IntertwiningMap.equivLinearMapAsModule F[ρ] F[R] E.symm.toIntertwiningMap) E.symm.bijective
    exact IsSimpleModule.congr fW

end Langlands.RealCoveringGroups
