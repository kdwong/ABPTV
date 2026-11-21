import LanglandsLean.RepresentationTheory.RealCoveringGroups.SphericalCentralQuotient
import LanglandsLean.RepresentationTheory.RealCoveringGroups.DoubleCoverDifference
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalProductCartanKernel
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ExteriorTensorCompactOrbit
import LanglandsLean.RepresentationTheory.RealCoveringGroups.DoubleCoverPullback
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-! The split compact Cartan and its genuine pseudospherical representations
in the product of the two definite groups of type B. -/

noncomputable section

open Matrix RealCoveringGroup Representation
open scoped MonoidAlgebra

namespace Langlands.RealCoveringGroups

open DoubleCoverDifference

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

variable {J L R : Type*} [Fintype J] [LinearOrder J] [Group L] [Group R]

local notation "T" => (Unit ⊕ J)
local notation "SO[" I "]" => Matrix.specialOrthogonalGroup I ℝ
local notation "a" => (Function.Embedding.inr : J ↪ (Unit ⊕ J))
local notation "Nₘ" => orthogonalProductSplitNormalizer a
local notation "Dₘ" => (diagonalSignsToSpecialOrthogonal (ι := J)).range

/-- The block extension fixes the unpaired positive coordinate. -/
def specialOrthogonalFixExtraLine : SO[J] →* SO[T] where
  toFun x := by
    refine ⟨Matrix.fromBlocks (1 : Matrix Unit Unit ℝ) 0 0 x.val, ?_⟩
    obtain ⟨ho, hd⟩ := Matrix.mem_specialOrthogonalGroup_iff.mp x.property
    refine Matrix.mem_specialOrthogonalGroup_iff.mpr ⟨?_, ?_⟩
    · apply (Matrix.mem_orthogonalGroup_iff T ℝ).mpr
      rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply]
      simp [Matrix.mul_zero, Matrix.zero_mul, (Matrix.mem_orthogonalGroup_iff J ℝ).mp ho,
        Matrix.fromBlocks_one]
    · rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, hd, one_mul]
  map_one' := Subtype.ext Matrix.fromBlocks_one
  map_mul' x y := by
    apply Subtype.ext
    change Matrix.fromBlocks (1 : Matrix Unit Unit ℝ) 0 0 (x.val * y.val) =
      Matrix.fromBlocks 1 0 0 x.val * Matrix.fromBlocks 1 0 0 y.val
    rw [Matrix.fromBlocks_multiply]
    simp

variable (CL : AlgebraicDoubleCover (Matrix.specialOrthogonalGroup (Unit ⊕ J) ℝ) L)
  (CR : AlgebraicDoubleCover (Matrix.specialOrthogonalGroup J ℝ) R)

local notation "π" => CL.proj.prodMap CR.proj
local notation "N" => (Nₘ).comap π
local notation "b" => (specialOrthogonalFixExtraLine.comp (Dₘ).subtype)
local notation "ΓL" => doubleCoverPullbackSubgroup CL b
local notation "ΓR" => CR.preimage Dₘ
local notation "Aₗ" => doubleCoverPullback CL b
local notation "Aᵣ" => preimageCover CR Dₘ
local notation "P" => fiberProduct Aₗ Aᵣ

/-- The signed Weyl action on the inverse image of the matrix normalizer. -/
def typeBSpinProductWeylAction : N →* SignedPermutation J :=
  (orthogonalProductSplitWeylAction a).comp ((π).subgroupComap Nₘ)

local notation "w" => typeBSpinProductWeylAction CL CR
local notation "D" => (w).ker

private theorem typeBSpinProduct_mem_cartan (g : N) :
    g ∈ D ↔ CL.proj g.val.1 = specialOrthogonalFixExtraLine (CR.proj g.val.2) ∧
      CR.proj g.val.2 ∈ Dₘ := by
  let x := (π).subgroupComap Nₘ g
  change x ∈ (orthogonalProductSplitWeylAction a).ker ↔ _
  constructor
  · intro hx
    have hL : CL.proj g.val.1 = specialOrthogonalFixExtraLine (CR.proj g.val.2) :=
      Subtype.ext (typeB_splitWeylAction_kernel_block x hx)
    refine ⟨hL, (mem_diagonalSignsToSpecialOrthogonal_range_iff _).mpr ?_⟩
    obtain ⟨c, _, _, hR⟩ := (orthogonalProductBlockMatrix_mem_splitCartanMatrices_iff a x.val).mp
      ((typeB_splitWeylAction_mem_ker_iff_cartan x).mp hx)
    change (CR.proj g.val.2).val = Matrix.diagonal c at hR
    intro d _ _
    change (CR.proj g.val.2).val * Matrix.diagonal d =
      Matrix.diagonal d * (CR.proj g.val.2).val
    rw [hR, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1
    funext j
    exact mul_comm (c j) (d j)
  · rintro ⟨hL, ⟨d, hd⟩⟩
    apply (typeB_splitWeylAction_mem_ker_iff_cartan x).mpr
    let c (j : J) : ℝ := ((d.val j : ℤ) : ℝ)
    have hR : (CR.proj g.val.2).val = Matrix.diagonal c := (congrArg Subtype.val hd).symm
    apply (orthogonalProductBlockMatrix_mem_splitCartanMatrices_iff a x.val).mpr
    refine ⟨c, fun j ↦ ?_, ?_, hR⟩
    · rcases Int.units_eq_one_or (d.val j) with h | h <;> norm_num [c, h]
    · change (CL.proj g.val.1).val = _
      rw [hL]
      change Matrix.fromBlocks (1 : Matrix Unit Unit ℝ) 0 0 (CR.proj g.val.2).val = _
      rw [hR, ← Matrix.diagonal_one, Matrix.fromBlocks_diagonal]
      congr 1
      funext i
      cases i with
      | inl u =>
        symm
        apply Function.extend_apply'
        rintro ⟨j, hj⟩
        exact Sum.inr_ne_inl hj
      | inr j =>
        exact ((a).injective.extend_apply c (fun _ ↦ 1) j).symm

private theorem typeBSpinProduct_signs_mem_normalizer (x : ΓL) (y : ΓR)
    (h : (Aₗ).proj x = (Aᵣ).proj y) : (x.val.2, y.val) ∈ N := by
  obtain ⟨d, hd⟩ := y.property
  have he : CL.proj x.val.2 = specialOrthogonalFixExtraLine (CR.proj y.val) :=
    x.property.symm.trans (congrArg b h)
  have hR : (CR.proj y.val).val = Matrix.diagonal (fun j ↦ ((d.val j : ℤ) : ℝ)) :=
    (congrArg Subtype.val hd).symm
  apply (orthogonalProduct_mem_splitNormalizer_iff a _).mpr
  refine ⟨1, d.val, d.val, ?_, ?_⟩
  · intro i j
    change (CL.proj x.val.2).val i (.inr j) =
      if i = Sum.inr j then ((d.val j : ℤ) : ℝ) else 0
    rw [he]
    change (Matrix.fromBlocks (1 : Matrix Unit Unit ℝ) 0 0 (CR.proj y.val).val) i (.inr j) = _
    rw [hR]
    cases i with
    | inl i => simp
    | inr i =>
      by_cases h' : i = j <;> simp [Matrix.fromBlocks_apply₂₂, Matrix.diagonal_apply, h']
  · intro i j
    change (CR.proj y.val).val i j = if i = j then ((d.val j : ℤ) : ℝ) else 0
    rw [hR]
    by_cases h' : i = j <;> simp [Matrix.diagonal_apply, h']

/-- The kernel of the signed Weyl action is the fibre product of the
two covering Cartans over the same diagonal sign group. -/
def typeBSpinProductCartanEquiv : D ≃* P where
  toFun g := by
    have h := (typeBSpinProduct_mem_cartan CL CR g.val).mp g.property
    let y : ΓR := ⟨g.val.val.2, h.2⟩
    let x : ΓL := ⟨((Aᵣ).proj y, g.val.val.1), h.1.symm⟩
    exact ⟨(x, y), rfl⟩
  invFun u := by
    let g : N := ⟨(u.val.1.val.2, u.val.2.val),
      typeBSpinProduct_signs_mem_normalizer CL CR _ _ u.property⟩
    have hL : CL.proj u.val.1.val.2 = specialOrthogonalFixExtraLine (CR.proj u.val.2.val) :=
      u.val.1.property.symm.trans (congrArg b u.property)
    exact ⟨g, (typeBSpinProduct_mem_cartan CL CR g).mpr ⟨hL, u.val.2.property⟩⟩
  left_inv g := Subtype.ext (Subtype.ext rfl)
  right_inv u := by
    apply Subtype.ext
    apply Prod.ext
    · apply Subtype.ext
      exact Prod.ext u.property.symm rfl
    · exact Subtype.ext rfl
  map_mul' x y := by
    apply Subtype.ext
    apply Prod.ext
    · apply Subtype.ext
      apply Prod.ext
      · apply Subtype.ext
        change CR.proj (x.val.val.2 * y.val.val.2) = CR.proj x.val.val.2 * CR.proj y.val.val.2
        exact map_mul CR.proj _ _
      · rfl
    · exact Subtype.ext rfl

/-- The right projection of the covering Cartan. -/
def typeBSpinCartanRight : P →* ΓR := (MonoidHom.snd ΓL ΓR).comp (P).subtype

/-- The short endpoint in the covering Cartan. -/
def typeBSpinCartanShort : P :=
  ⟨((Aₗ).z, 1), by
    change (Aₗ).proj (Aₗ).z = (Aᵣ).proj 1
    rw [(Aₗ).proj_z, map_one]⟩

/-- The nonidentity scalar of the original double cover. -/
def typeBSpinCartanDiagonal : P :=
  ⟨((Aₗ).z, (Aᵣ).z), by
    change (Aₗ).proj (Aₗ).z = (Aᵣ).proj (Aᵣ).z
    rw [(Aₗ).proj_z, (Aᵣ).proj_z]⟩

local notation "q" => typeBSpinCartanRight CL CR
local notation "s" => typeBSpinCartanShort CL CR
local notation "d" => typeBSpinCartanDiagonal CL CR

theorem typeBSpinCartanRight_surjective : Function.Surjective q := by
  intro y
  obtain ⟨x, hx⟩ := (Aₗ).surjective ((Aᵣ).proj y)
  exact ⟨⟨(x, y), hx⟩, rfl⟩

theorem typeBSpinCartanRight_kernel_iff (x : P) : q x = 1 ↔ x = 1 ∨ x = s := by
  constructor
  · intro hx
    have hy : x.val.2 = 1 := hx
    have he : (Aₗ).proj x.val.1 = (Aᵣ).proj x.val.2 := x.property
    rw [hy, map_one] at he
    rcases ((Aₗ).kernel_iff _).mp he with hz | hz
    · exact Or.inl (Subtype.ext (Prod.ext hz hy))
    · exact Or.inr (Subtype.ext (Prod.ext hz hy))
  · rintro (rfl | rfl) <;> rfl

private theorem typeBSpinCartanShort_central : s ∈ Subgroup.center P :=
  Subgroup.mem_center_iff.mpr fun x ↦ Subtype.ext
    (Prod.ext ((Aₗ).z_central x.val.1).symm ((mul_one _).trans (one_mul _).symm))

section Representation

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

private theorem eq_zero_of_eq_neg {v : V} (H : v = -v) : v = 0 := by
  have htwo : (2 : ℂ) • v = 0 := by
    rw [two_smul]
    exact (congrArg (fun u : V ↦ u + v) H).trans (neg_add_cancel v)
  exact (smul_eq_zero.mp htwo).resolve_left (by norm_num)

private theorem end_eq_one_of_square_one_no_neg_one {U : Module.End ℂ V}
    (hU : U * U = 1) (h : ¬ U.HasEigenvalue (-1)) : U = 1 := by
  apply LinearMap.ext
  intro v
  apply sub_eq_zero.mp
  by_contra hn
  apply h
  apply Module.End.hasEigenvalue_of_hasEigenvector (x := U v - v)
  refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, hn⟩
  rw [map_sub, ← Module.End.mul_apply, hU, Module.End.one_apply, neg_one_smul, neg_sub]

private theorem not_hasEigenvalue_neg_one_of_square_neg_one {U : Module.End ℂ V}
    (hU : U * U = -1) : ¬ U.HasEigenvalue (-1) := by
  intro h
  obtain ⟨v, hv, hv₀⟩ := h.exists_hasEigenvector
  have hneg : U v = -v := by simpa using Module.End.mem_eigenspace_iff.mp hv
  have H : v = -v := by
    calc
      v = -(U v) := by rw [hneg, neg_neg]
      _ = U (U v) := by conv_rhs => rw [hneg, map_neg]
      _ = -v := by rw [← Module.End.mul_apply, hU]; rfl
  exact hv₀ (eq_zero_of_eq_neg H)

set_option maxHeartbeats 2600000 in
/-- If the prescribed short endpoint occurs and each remaining endpoint
has square equal to the diagonal scalar, the genuine pseudospherical
Cartan types are exactly the pullbacks of the genuine right types. -/
theorem typeBSpinCartan_pseudospherical_iff {I : Type*} (x : I → P)
    (hshort : ∃ i, x i = s)
    (hend : ∀ i, x i = s ∨ x i * x i = d)
    (δ : Representation ℂ P V) (hi : IsIrreducible δ)
    (hg : δ d = -1) :
    (∀ i, ¬ Module.End.HasEigenvalue (δ (x i)) (-1 : ℂ)) ↔
    ∃ σ : Representation ℂ ΓR V, IsIrreducible σ ∧ (Aᵣ).IsGenuine σ ∧
      σ.comp q = δ := by
  constructor
  · intro hp
    obtain ⟨i, hi'⟩ := hshort
    have hsq : s * s = 1 := Subtype.ext (Prod.ext (Aₗ).z_mul_z (one_mul _))
    have hδsq : δ s * δ s = 1 := by rw [← map_mul, hsq, map_one]
    have hδs := end_eq_one_of_square_one_no_neg_one hδsq (hi' ▸ hp i)
    letI := hi
    letI : Nontrivial (Representation.asModule δ) := IsSimpleModule.nontrivial ℂ[P] _
    letI : Nontrivial V := (Representation.asModuleEquiv δ).symm.toEquiv.nontrivial
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    have hcentral : (q).ker ≤ Subgroup.center P := by
      intro g h
      rcases (typeBSpinCartanRight_kernel_iff CL CR g).mp h with rfl | rfl
      · exact (Subgroup.center P).one_mem
      · exact typeBSpinCartanShort_central CL CR
    have hfix (g : (q).ker) : δ g.val v = v := by
      rcases (typeBSpinCartanRight_kernel_iff CL CR g.val).mp g.property with h | h
      · rw [h, map_one, Module.End.one_apply]
      · rw [h, hδs, Module.End.one_apply]
    obtain ⟨σ, hσ, he⟩ := exists_irreducible_descend_of_central_ker_fixed q
      (typeBSpinCartanRight_surjective CL CR) hcentral δ v hv hfix
    refine ⟨σ, hσ, ?_, he⟩
    intro u
    change (σ.comp q) d u = -u
    rw [he, hg]
    rfl
  · rintro ⟨σ, _, _, he⟩ i
    rcases hend i with h | h
    · have hδ : δ (x i) = 1 := by
        rw [h, ← he]
        exact map_one σ
      intro hneg
      obtain ⟨v, hv, hv₀⟩ := hneg.exists_hasEigenvector
      rw [hδ] at hv
      have H : v = -v := by simpa using Module.End.mem_eigenspace_iff.mp hv
      exact hv₀ (eq_zero_of_eq_neg H)
    · apply not_hasEigenvalue_neg_one_of_square_neg_one
      rw [← map_mul, h, hg]

end Representation

end Langlands.RealCoveringGroups
