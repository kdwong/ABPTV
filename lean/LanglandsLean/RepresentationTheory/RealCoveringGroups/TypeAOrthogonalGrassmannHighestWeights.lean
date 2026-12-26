import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAOrthogonalBlockExponential
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalCompactHighestWeight
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeACayleyRotations
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAOrthogonalBlockSubgroup
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalExteriorHighestWeights

/-! # Necessary highest weights for orthogonal block invariance -/

noncomputable section

open Matrix Module

namespace Langlands.RealCoveringGroups

section

open scoped ContDiff Manifold Matrix Matrix.Norms.Operator TensorProduct Topology

attribute [local instance] LieRing.ofAssociativeRing
open scoped SpecialOrthogonalCayley
set_option quotPrecheck false

variable {J : Type*} [Fintype J] [DecidableEq J]

local notation "M" => Matrix J J ℝ
local notation "SO" => ↥(Matrix.specialOrthogonalGroup J ℝ)
local notation "K" => typeAGeneralLinearOrthogonalSubgroup J
local notation "S" => LieSubalgebra.toSubmodule (LieAlgebra.Orthogonal.so J ℝ)
local notation "Iₛ" => 𝓘(ℝ, ↥S)
local notation "𝔨" => GroupLieAlgebra Iₛ SO
local notation "ιₛ" => ((GeneralLinearGroup.det.comp (K).subtype).ker.subtype.comp
  (typeASpecialOrthogonalToDeterminantKernel (J := J)))
local notation "L[" opp "]" => skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix opp)


set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1200000 in
/-- Evaluation of a block-invariant functional at a highest-weight vector
is injective for the compatible paired realization of the compact type.

Blueprint: unitary_shimura.type_a_orthogonal_block_exponential
-/
theorem exists_typeABlockInvariantLinearMap_eq_of_highestVector
    {V : Type*} [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]
    (hV : Module.Finite ℂ V) (ρ : Representation ℂ SO V) [Representation.IsIrreducible ρ]
    (hρ : IsSmoothFiniteRepresentation (I := Iₛ) hV ρ)
    (A : Finset J) (opp : J → J) (h : J → ℝ)
    (F : LieAlgebra.Orthogonal.so J ℂ ≃ₗ⁅ℂ⁆ L[opp])
    (C : LieSubalgebra ℂ L[opp])
    (hC : ∀ Y : LieAlgebra.Orthogonal.so J ℂ,
      Commute (Y : Matrix J J ℂ) (Matrix.diagonal fun i ↦ if i ∈ A then (1 : ℂ) else -1) ↔
        F Y ∈ C)
    (hs : C.toSubmodule ⊔ (orthogonalPairingBorel opp h).toSubmodule = ⊤) :
    ∃ φ : (ℂ ⊗[ℝ] 𝔨) ≃ₗ⁅ℂ⁆ LieAlgebra.Orthogonal.so J ℂ,
      (∀ (z : ℂ) (X : 𝔨) (i j : J), (φ (z ⊗ₜ[ℝ] X) : Matrix J J ℂ) i j =
        z * (((2 : ℝ) • ((show ↥S from X) : M)) i j : ℝ)) ∧
      let d := (complexifiedFiniteRepresentationLieHom hV ρ hρ).comp (φ.trans F).symm.toLieHom
      ∀ v : V, v ≠ 0 →
        (∀ Y ∈ orthogonalPairingBorel opp h, ∃ z : ℂ, d Y v = z • v) →
        ∀ f g : V →ₗ[ℂ] ℂ,
          (∀ k : SO, ιₛ k ∈ typeAOrthogonalBlockSubgroup A → ∀ w : V, f (ρ k w) = f w) →
          (∀ k : SO, ιₛ k ∈ typeAOrthogonalBlockSubgroup A → ∀ w : V, g (ρ k w) = g w) →
            f v = g v → f = g := by
  obtain ⟨φ, hφ, hkill⟩ := exists_typeABlockInvariantLinearMap_annihilates_complex_differential hV ρ hρ A
  refine ⟨φ, hφ, ?_⟩
  intro d v hv hb f g hf hg he
  let : LieRingModule L[opp] V := LieRingModule.compLieHom V d
  let : LieModule ℂ L[opp] V := LieModule.compLieHom V d
  let : PathConnectedSpace SO := pathConnectedSpace_standardSpecialOrthogonal (J := J)
  let : ConnectedSpace SO := PathConnectedSpace.connectedSpace
  let : LieModule.IsIrreducible ℂ L[opp] V :=
    isIrreducible_orthogonal_differential hV ρ hρ (φ.trans F)
  have hzero (l : V →ₗ[ℂ] ℂ)
      (hl : ∀ k : SO, ιₛ k ∈ typeAOrthogonalBlockSubgroup A → ∀ w : V, l (ρ k w) = l w)
      (X : L[opp]) (hX : X ∈ C) (w : V) : l ⁅X, w⁆ = 0 := by
    have hx : F (F.symm X) ∈ C := (F.apply_symm_apply X).symm ▸ hX
    change l (complexifiedFiniteRepresentationDifferential hV ρ hρ (φ.symm (F.symm X)) w) = 0
    exact hkill l hl (F.symm X) ((hC _).mpr hx) w
  exact annihilatingLinearMap_eq_of_complementary_eigenvector C (orthogonalPairingBorel opp h)
    hs v hv hb f g (hzero f hf) (hzero g hg) he

end

section

open scoped ContDiff Manifold Matrix Matrix.Norms.Operator

attribute [local instance] LieRing.ofAssociativeRing
open scoped SpecialOrthogonalCayley
set_option quotPrecheck false

variable {J β : Type*} [Fintype J] [DecidableEq J] [Fintype β] [DecidableEq β]

local notation "M" => Matrix J J ℝ
local notation "SO" => ↥(Matrix.specialOrthogonalGroup J ℝ)
local notation "K" => typeAGeneralLinearOrthogonalSubgroup J
local notation "S" => LieSubalgebra.toSubmodule (LieAlgebra.Orthogonal.so J ℝ)
local notation "Iₛ" => 𝓘(ℝ, ↥S)
local notation "ιₛ" => ((GeneralLinearGroup.det.comp (K).subtype).ker.subtype.comp
  (typeASpecialOrthogonalToDeterminantKernel (J := J)))

set_option backward.isDefEq.respectTransparency false in
private theorem planeRotation_mem_block_of_entries (A : Finset J) (e : Fin 2 ⊕ β ≃ J) (t : ℝ)
    (h : ∀ i j : Fin 2, ¬ (e (.inl i) ∈ A ↔ e (.inl j) ∈ A) → (sl2Rotation t).val i j = 0) :
    ιₛ (typeACompactPlaneRotation e t) ∈ typeAOrthogonalBlockSubgroup A := by
  apply (mem_typeAOrthogonalBlockSubgroup_iff _ _).mpr
  intro x y hxy
  obtain ⟨x, rfl⟩ := e.surjective x
  obtain ⟨y, rfl⟩ := e.surjective y
  change (typeACompactPlaneRotation e t).val (e x) (e y) = 0
  rw [typeACompactPlaneRotation_matrix, submatrix_apply, e.symm_apply_apply, e.symm_apply_apply]
  rcases x with i | i <;> rcases y with j | j
  · exact h i j hxy
  · rfl
  · rfl
  · exact Matrix.one_apply_ne (fun he ↦ hxy (by rw [he]))

/-- Every standard coordinate-plane half turn belongs to the actual
orthogonal block subgroup.

Blueprint: unitary_shimura.type_a_orthogonal_block_rotation_weights
-/
theorem typeACompactPlaneHalfTurn_mem_block (A : Finset J) (e : Fin 2 ⊕ β ≃ J) :
    ιₛ (typeACompactPlaneRotation e Real.pi) ∈ typeAOrthogonalBlockSubgroup A := by
  apply planeRotation_mem_block_of_entries
  intro i j hij
  have he : i ≠ j := fun he ↦ hij (by rw [he])
  rw [sl2Rotation_pi]
  change -(1 : Matrix (Fin 2) (Fin 2) ℝ) i j = 0
  rw [Matrix.one_apply_ne he, neg_zero]

/-- A standard plane rotation belongs to the block subgroup whenever
its two directions occupy the same block.

Blueprint: unitary_shimura.type_a_orthogonal_block_rotation_weights
-/
theorem typeACompactPlaneRotation_mem_block_of_same_block
    (A : Finset J) (e : Fin 2 ⊕ β ≃ J)
    (he : e (.inl 0) ∈ A ↔ e (.inl 1) ∈ A) (t : ℝ) :
    ιₛ (typeACompactPlaneRotation e t) ∈ typeAOrthogonalBlockSubgroup A := by
  apply planeRotation_mem_block_of_entries
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact (hij Iff.rfl).elim
  · exact (hij he).elim
  · exact (hij he.symm).elim
  · exact (hij Iff.rfl).elim

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
/-- A nonzero evaluation of a block-invariant functional forces the
imaginary rotation weight to be even. On a plane lying wholly in one
coordinate block the weight vanishes.

Blueprint: unitary_shimura.type_a_orthogonal_block_rotation_weights
-/
theorem typeABlockInvariant_planeWeight
    {V : Type*} [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]
    (hV : Module.Finite ℂ V) (ρ : Representation ℂ SO V)
    (hρ : IsSmoothFiniteRepresentation (I := Iₛ) hV ρ)
    (A : Finset J) (l : V →ₗ[ℂ] ℂ)
    (hl : ∀ k : SO, ιₛ k ∈ typeAOrthogonalBlockSubgroup A → ∀ v : V, l (ρ k v) = l v)
    (e : Fin 2 ⊕ β ≃ J) (v : V) (hv : l v ≠ 0) (z : ℂ)
    (hz : imaginaryFiniteRepresentationDifferential hV ρ hρ
      (rootCompactGenerator (I := Iₛ) (typeACompactPlaneRotation e)
        (typeACompactPlaneRotation_zero e)) v = z • v) :
    (∃ m : ℤ, z = 2 * (m : ℂ)) ∧ ((e (.inl 0) ∈ A ↔ e (.inl 1) ∈ A) → z = 0) := by
  let γ := typeACompactPlaneRotation e
  let Z := rootCompactGenerator (I := Iₛ) γ (typeACompactPlaneRotation_zero e)
  change Complex.I • finiteOrbitDerivative hV ρ v Z = z • v at hz
  have hvZ : finiteOrbitDerivative hV ρ v Z = (-Complex.I * z) • v := by
    calc
      _ = (-Complex.I) • (Complex.I • finiteOrbitDerivative hV ρ v Z) := by simp [smul_smul]
      _ = (-Complex.I) • (z • v) := congrArg (fun w : V ↦ (-Complex.I) • w) hz
      _ = _ := by rw [smul_smul]
  have hγ (t : ℝ) : ρ (γ t) v = Complex.exp (-Complex.I * z * (t : ℂ)) • v :=
    oneParameter_apply_of_eigenvector hV ρ hρ γ (contMDiff_typeACompactPlaneRotation_cayley e)
      (typeACompactPlaneRotation_zero e) (typeACompactPlaneRotation_add e) v _ hvZ t
  have hχ (t : ℝ) (ht : ιₛ (γ t) ∈ typeAOrthogonalBlockSubgroup A) :
      Complex.exp (-Complex.I * z * (t : ℂ)) = 1 := by
    have he := hl (γ t) ht v
    rw [hγ, map_smul, smul_eq_mul] at he
    exact mul_right_cancel₀ hv (he.trans (one_mul _).symm)
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp (hχ Real.pi (typeACompactPlaneHalfTurn_mem_block A e))
  have heven : z = 2 * ((-n : ℤ) : ℂ) := by
    apply mul_left_cancel₀ (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero)
      (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    calc
      (-Complex.I * (Real.pi : ℂ)) * z = -Complex.I * z * (Real.pi : ℂ) := by ring
      _ = (n : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := hn
      _ = (-Complex.I * (Real.pi : ℂ)) * (2 * ((-n : ℤ) : ℂ)) := by push_cast; ring
  refine ⟨⟨-n, heven⟩, fun he ↦ ?_⟩
  by_contra hz₀
  have hn₀ : ((-n : ℤ) : ℂ) ≠ 0 := fun h ↦ hz₀ (by rw [heven, h, mul_zero])
  have hnc : (n : ℂ) ≠ 0 := by simpa only [Int.cast_neg, neg_ne_zero] using hn₀
  let t := Real.pi / (2 * ((-n : ℤ) : ℝ))
  have ht := hχ t (typeACompactPlaneRotation_mem_block_of_same_block A e he t)
  have hphase : -Complex.I * z * (t : ℂ) = -((Real.pi : ℂ) * Complex.I) := by
    rw [heven]
    dsimp only [t]
    push_cast
    field_simp [hnc]
  rw [hphase, Complex.exp_neg, Complex.exp_pi_mul_I] at ht
  norm_num at ht

end

open scoped ContDiff Manifold Matrix Matrix.Norms.Operator MonoidAlgebra TensorProduct Topology

attribute [local instance] LieRing.ofAssociativeRing
open scoped SpecialOrthogonalCayley
set_option quotPrecheck false

variable {J β κ : Type*} [Fintype J] [DecidableEq J] [Fintype β] [DecidableEq β]
  [Fintype κ] [Preorder κ]

local notation "M" => Matrix J J ℝ
local notation "SO" => ↥(Matrix.specialOrthogonalGroup J ℝ)
local notation "K" => typeAGeneralLinearOrthogonalSubgroup J
local notation "S" => LieSubalgebra.toSubmodule (LieAlgebra.Orthogonal.so J ℝ)
local notation "Iₛ" => 𝓘(ℝ, ↥S)
local notation "𝔨" => GroupLieAlgebra Iₛ SO
local notation "ιₛ" => ((GeneralLinearGroup.det.comp (K).subtype).ker.subtype.comp
  (typeASpecialOrthogonalToDeterminantKernel (J := J)))
local notation "L[" opp "]" => skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix opp)


section

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]
  (hV : Module.Finite ℂ V) (ρ : Representation ℂ ↥(Matrix.specialOrthogonalGroup J ℝ) V) [Representation.IsIrreducible ρ]
  (hρ : IsSmoothFiniteRepresentation (I := 𝓘(ℝ, ↥(LieSubalgebra.toSubmodule (LieAlgebra.Orthogonal.so J ℝ)))) hV ρ)
  (A : Finset J) (opp : J → J) (ho : Function.Involutive opp) (h : J → ℝ)
  (hh : ∀ x, h (opp x) = -h x) (hinj : Function.Injective h)
  (p : κ ↪ J) (hp : ∀ i, 0 < h (p i)) (hp' : ∀ x, 0 < h x → ∃ i, p i = x)
  (hdec : StrictAnti (h ∘ p))
  (F : LieAlgebra.Orthogonal.so J ℂ ≃ₗ⁅ℂ⁆ L[opp]) (C : LieSubalgebra ℂ L[opp])
  (hC : ∀ Y : LieAlgebra.Orthogonal.so J ℂ,
    Commute (Y : Matrix J J ℂ) (Matrix.diagonal fun i ↦ if i ∈ A then (1 : ℂ) else -1) ↔ F Y ∈ C)
  (hs : C.toSubmodule ⊔ (orthogonalPairingBorel opp h).toSubmodule = ⊤)
  (e : κ → (Fin 2 ⊕ β) ≃ J)
  (hF : ∀ i, (F.symm (orthogonalPairingRootVector opp ho (p i) (p i)) : Matrix J J ℂ) =
    Complex.I • (Matrix.single (e i (.inl 0)) (e i (.inl 1)) 1 -
      Matrix.single (e i (.inl 1)) (e i (.inl 0)) 1))
  (l : V →ₗ[ℂ] ℂ) (hl₀ : l ≠ 0)

include hρ hh hinj hp hp' hdec hC hs hF hl₀

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1800000 in
/-- The paired highest weight can be computed in the literal matrix
complexification of the special orthogonal tangent algebra.
-/
theorem exists_typeABlockInvariant_pairedHighestWeight_with_matrix
    (hl : ∀ k : SO, ιₛ k ∈ typeAOrthogonalBlockSubgroup A → ∀ v : V, l (ρ k v) = l v) :
    ∃ φ : (ℂ ⊗[ℝ] 𝔨) ≃ₗ⁅ℂ⁆ LieAlgebra.Orthogonal.so J ℂ,
      (∀ i, (φ.trans F) (Complex.I ⊗ₜ[ℝ] rootCompactGenerator (I := Iₛ)
        (typeACompactPlaneRotation (e i)) (typeACompactPlaneRotation_zero (e i))) =
          orthogonalPairingRootVector opp ho (p i) (p i)) ∧
      (∀ (z : ℂ) (X : 𝔨) (a b : J), (φ (z ⊗ₜ[ℝ] X) : Matrix J J ℂ) a b =
        z * (((2 : ℝ) • ((show ↥S from X) : M)) a b : ℝ)) ∧
      let d := (complexifiedFiniteRepresentationLieHom hV ρ hρ).comp (φ.trans F).symm.toLieHom
      ∃ (v : V) (m : κ → ℤ), l v ≠ 0 ∧
        (∀ i, d (orthogonalPairingRootVector opp ho (p i) (p i)) v = (m i : ℂ) • v) ∧
        (∀ i j, h j < h i → d (orthogonalPairingRootVector opp ho i j) v = 0) ∧
        (∀ i, Even (m i)) ∧
        (∀ i, (e i (.inl 0) ∈ A ↔ e i (.inl 1) ∈ A) → m i = 0) ∧
        (∀ i j, i < j → |m j| ≤ m i) ∧ (∀ x, opp x = x → ∀ i, 0 ≤ m i) ∧
        ∀ l' : V →ₗ[ℂ] ℂ,
          (∀ k : SO, ιₛ k ∈ typeAOrthogonalBlockSubgroup A → ∀ w : V, l' (ρ k w) = l' w) →
          l' v = 0 → l' = 0 := by
  classical
  let := hV
  let : Nontrivial V := IsSimpleModule.nontrivial ℂ[SO] ρ.asModule
  obtain ⟨φ, hφ, heval⟩ := exists_typeABlockInvariantLinearMap_eq_of_highestVector
    hV ρ hρ A opp h F C hC hs
  let R (i : κ) := orthogonalPairingRootVector opp ho (p i) (p i)
  let Z (i : κ) := rootCompactGenerator (I := Iₛ) (typeACompactPlaneRotation (e i))
    (typeACompactPlaneRotation_zero (e i))
  obtain ⟨d₀, hd₀⟩ := exists_specialOrthogonalCayleyLieEquiv_so (J := J)
  have hrot (i : κ) : (φ.trans F) (Complex.I ⊗ₜ[ℝ] Z i) = R i := by
    change F (φ (Complex.I ⊗ₜ[ℝ] Z i)) = R i
    apply F.symm.injective
    change F.symm (F (φ (Complex.I ⊗ₜ[ℝ] Z i))) = F.symm (R i)
    rw [F.symm_apply_apply]
    apply Subtype.ext
    change (φ (Complex.I ⊗ₜ[ℝ] Z i) : Matrix J J ℂ) =
      (F.symm (orthogonalPairingRootVector opp ho (p i) (p i)) : Matrix J J ℂ)
    rw [hF i]
    have hm := specialOrthogonalCayleyLieEquiv_so_plane d₀ hd₀ (e i)
    change (d₀ (Z i) : M) = _ at hm
    ext a b
    rw [hφ, ← hd₀, hm]
    simp [Matrix.single_apply]
    split_ifs <;> norm_num
  refine ⟨φ, hrot, hφ, ?_⟩
  intro d
  let D (i : κ) := finiteRepresentationDifferential hV ρ hρ (Z i)
  have hI (i : κ) : d (R i) = Complex.I • D i := by
    change complexifiedFiniteRepresentationLieHom hV ρ hρ ((φ.trans F).symm (R i)) = _
    rw [← hrot i, LieEquiv.symm_apply_apply, complexifiedFiniteRepresentationLieHom_apply,
      complexifiedFiniteRepresentationDifferential_tmul]
  have hc (i j : κ) : Commute (D i) (D j) := by
    have hR : ⁅R i, R j⁆ = 0 := by
      apply Subtype.ext
      change (R i : Matrix J J ℂ) * R j - (R j : Matrix J J ℂ) * R i = 0
      dsimp only [R]
      rw [orthogonalPairingRootVector_eq_diagonal, orthogonalPairingRootVector_eq_diagonal]
      exact sub_eq_zero.mpr (Matrix.commute_diagonal _ _).eq
    have hbr := d.map_lie (R i) (R j)
    rw [hR, map_zero, Ring.lie_def] at hbr
    have he : Commute (d (R i)) (d (R j)) := sub_eq_zero.mp hbr.symm
    rw [hI i, hI j, Commute.smul_left_iff₀ Complex.I_ne_zero, Commute.smul_right_iff₀ Complex.I_ne_zero] at he
    exact he
  have hreal : (⨆ m : κ → ℤ, ⨅ i, (D i).eigenspace (-Complex.I * (m i : ℂ))) = ⊤ :=
    periodic_iSup_jointIntegerWeights_eq_top hV ρ hρ (fun i ↦ typeACompactPlaneRotation (e i))
      (fun i ↦ contMDiff_typeACompactPlaneRotation_cayley (e i))
      (fun i ↦ typeACompactPlaneRotation_zero (e i)) (fun i ↦ typeACompactPlaneRotation_add (e i))
      (fun i ↦ typeACompactPlaneRotation_two_pi (e i)) hc
  let : LieRingModule L[opp] V := LieRingModule.compLieHom V d
  let : LieModule ℂ L[opp] V := LieModule.compLieHom V d
  have hspan : (⨆ m : κ → ℤ, ⨅ i,
      (LieModule.toEnd ℂ L[opp] V (R i)).eigenspace (m i : ℂ)) = ⊤ := by
    apply top_unique
    rw [← hreal]
    apply iSup_mono
    intro m
    apply iInf_mono
    intro i v hv
    rw [Module.End.mem_eigenspace_iff] at hv ⊢
    change d (R i) v = (m i : ℂ) • v
    rw [hI, LinearMap.smul_apply, hv, smul_smul, ← mul_assoc, mul_neg,
      Complex.I_mul_I, neg_neg, one_mul]
  have hneq (i j : κ) : p i ≠ opp (p j) := by
    intro he
    have hx := hp i
    rw [he, hh] at hx
    exact (not_lt_of_ge (neg_nonpos.mpr (hp j).le)) hx
  have hcover (x : J) : (∃ i, p i = x) ∨ (∃ i, opp (p i) = x) ∨ opp x = x := by
    rcases lt_trichotomy 0 (h x) with hx | hx | hx
    · exact Or.inl (hp' x hx)
    · exact Or.inr (Or.inr (hinj (by rw [hh, ← hx, neg_zero])))
    · have hpos : 0 < h (opp x) := by rw [hh]; exact neg_pos.mpr hx
      obtain ⟨i, hi⟩ := hp' (opp x) hpos
      exact Or.inr (Or.inl ⟨i, (congrArg opp hi).trans (ho x)⟩)
  let H := orthogonalPairingDiagonal opp ho (fun i ↦ (h i : ℂ)) (by
    intro i
    rw [hh, Complex.ofReal_neg])
  have hH : H = ∑ i, (h (p i) : ℂ) • R i :=
    orthogonalPairingDiagonal_eq_sum_coordinates (opp := opp) ho p hneq hcover _ _
  obtain ⟨m, z, v, hv, hRv, hHv, hmax⟩ := exists_maximal_real_jointEigenvector_of_iSup_eq_top
    H R (fun i ↦ (h (p i) : ℂ)) hH (fun (m : κ → ℤ) i ↦ (m i : ℂ)) hspan
  have hdiag (a : J → ℂ) (ha : ∀ i, a (opp i) = -a i) : ∃ c : ℂ,
      ⁅orthogonalPairingDiagonal opp ho a ha, v⁆ = c • v := by
    refine ⟨∑ i, a (p i) * (m i : ℂ), ?_⟩
    rw [orthogonalPairingDiagonal_eq_sum_coordinates (opp := opp) ho p hneq hcover a ha]
    exact lie_eq_sum_smul_of_jointEigenvector R (a ∘ p) _ v hRv
  have hb := orthogonalPairingBorel_eigenvector_of_maximal ho h hh hinj z v hdiag hHv hmax
  have hlv : l v ≠ 0 := fun h₀ ↦ hl₀ (heval v hv hb l 0 hl (by simp) (by simpa using h₀))
  have hweights (i : κ) : (∃ a : ℤ, (m i : ℂ) = 2 * (a : ℂ)) ∧
      ((e i (.inl 0) ∈ A ↔ e i (.inl 1) ∈ A) → (m i : ℂ) = 0) := by
    apply typeABlockInvariant_planeWeight hV ρ hρ A l hl (e i) v hlv (m i : ℂ)
    have he : d (R i) v = (m i : ℂ) • v := hRv i
    rwa [hI] at he
  obtain ⟨hdom, hodd⟩ := orthogonalPairing_dominance_of_maximal opp ho p h hh hp hdec m v hv z
    hRv hHv hmax
  refine ⟨v, m, hlv, hRv, ?_, ?_, fun i hi ↦ Int.cast_eq_zero.mp ((hweights i).2 hi), hdom, hodd, ?_⟩
  · exact fun i j hij ↦ orthogonalPairingRootVector_lie_eq_zero_of_maximal ho h hh z v hHv hmax i j hij
  · intro i
    obtain ⟨a, ha⟩ := (hweights i).1
    refine ⟨a, ?_⟩
    rw [two_mul] at ha
    exact_mod_cast ha
  · intro l' hl' hl'v
    exact heval v hv hb l' 0 hl' (by simp) (by simpa using hl'v)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1800000 in
/-- A nonzero block-invariant functional on an irreducible special
orthogonal type gives a dominant even integral highest weight supported
on the planes split by the coordinate blocks.

Blueprint: unitary_shimura.type_a_orthogonal_grassmann_highest_weights
-/
theorem exists_typeABlockInvariant_pairedHighestWeight
    (hl : ∀ k : SO, ιₛ k ∈ typeAOrthogonalBlockSubgroup A → ∀ v : V, l (ρ k v) = l v) :
    ∃ φ : (ℂ ⊗[ℝ] 𝔨) ≃ₗ⁅ℂ⁆ LieAlgebra.Orthogonal.so J ℂ,
      (∀ i, (φ.trans F) (Complex.I ⊗ₜ[ℝ] rootCompactGenerator (I := Iₛ)
        (typeACompactPlaneRotation (e i)) (typeACompactPlaneRotation_zero (e i))) =
          orthogonalPairingRootVector opp ho (p i) (p i)) ∧
      let d := (complexifiedFiniteRepresentationLieHom hV ρ hρ).comp (φ.trans F).symm.toLieHom
      ∃ (v : V) (m : κ → ℤ), l v ≠ 0 ∧
        (∀ i, d (orthogonalPairingRootVector opp ho (p i) (p i)) v = (m i : ℂ) • v) ∧
        (∀ i j, h j < h i → d (orthogonalPairingRootVector opp ho i j) v = 0) ∧
        (∀ i, Even (m i)) ∧
        (∀ i, (e i (.inl 0) ∈ A ↔ e i (.inl 1) ∈ A) → m i = 0) ∧
        (∀ i j, i < j → |m j| ≤ m i) ∧ (∀ x, opp x = x → ∀ i, 0 ≤ m i) := by
  obtain ⟨φ, hrot, _, v, m, hv, hweight, hpos, heven, hzero, hdom, hodd, _⟩ :=
    exists_typeABlockInvariant_pairedHighestWeight_with_matrix
    hV ρ hρ A opp ho h hh hinj p hp hp' hdec F C hC hs e hF l hl₀ hl
  exact ⟨φ, hrot, v, m, hv, hweight, hpos, heven, hzero, hdom, hodd⟩

end

end Langlands.RealCoveringGroups
