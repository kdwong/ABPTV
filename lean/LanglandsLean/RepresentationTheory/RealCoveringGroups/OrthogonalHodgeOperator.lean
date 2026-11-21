import LanglandsLean.RepresentationTheory.RealCoveringGroups.ExteriorTensorOrbitDeletion
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
import Mathlib.LinearAlgebra.Dual.Basis

/-! # The complex-linear Hodge operator

Home node: unitary_shimura.orthogonal_hodge_operator.
-/

noncomputable section

open Matrix Module Set

namespace Langlands.RealCoveringGroups

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder ι]

local notation "K" => (Matrix.specialOrthogonalGroup ι ℝ : Type _)
local notation "U" => (ι → ℂ)
local notation "W[" j "]" => (⋀[ℂ]^j U)
local notation "E" => (ExteriorAlgebra ℂ U)
local notation "c" => (Pi.basisFun ℂ ι)
local notation "e[" j "]" => (Basis.exteriorPower j (Pi.basisFun ℂ ι))
local notation "b" => (Basis.ExteriorAlgebra (Pi.basisFun ℂ ι))
local notation "π[" j "]" => (compactExteriorPowerRepresentation (ι := ι) j)

private def orthogonalCoordinateAction (g : K) : U →ₗ[ℂ] U :=
  (g.val.map (algebraMap ℝ ℂ)).toLin'

local notation "A(" g ")" => orthogonalCoordinateAction g

def wedgeTopCoordinate (j : ℕ) : W[j] →ₗ[ℂ] Module.Dual ℂ W[j] :=
  LinearMap.mk₂ ℂ (fun x y : W[j] ↦ (b).coord Finset.univ ((x : E) * (y : E)))
    (fun _ _ _ ↦ by simp [add_mul])
    (fun _ _ _ ↦ by simp)
    (fun _ _ _ ↦ by simp [mul_add])
    (fun _ _ _ ↦ by simp)

/-- The Hodge operator defined by exterior multiplication and the standard ordered volume,
using the complex bilinear extension of the real coordinate inner product.

Blueprint: unitary_shimura.orthogonal_hodge_operator
-/
def orthogonalHodgeOperator (j : ℕ) : W[j] →ₗ[ℂ] W[j] :=
  e[j].equivFun.symm.toLinearMap.comp
    (LinearMap.pi fun S ↦ (wedgeTopCoordinate j).flip (e[j] S))

omit [DecidableEq ι] in
private theorem hodge_coordinate {j : ℕ} (x : W[j]) (S : powersetCard ι j) :
    e[j].repr (orthogonalHodgeOperator j x) S = wedgeTopCoordinate j x (e[j] S) := by
  change e[j].equivFun (e[j].equivFun.symm (fun T ↦
    wedgeTopCoordinate j x (e[j] T))) S = _
  rw [LinearEquiv.apply_symm_apply]

private def coordinateDotToDual : U →ₗ[ℂ] Module.Dual ℂ U :=
  LinearMap.mk₂ ℂ (fun x y ↦ x ⬝ᵥ y)
    (fun _ _ _ ↦ add_dotProduct ..) (fun _ _ _ ↦ smul_dotProduct ..)
    (fun _ _ _ ↦ dotProduct_add ..) (fun _ _ _ ↦ dotProduct_smul ..)

def exteriorDot (j : ℕ) : W[j] →ₗ[ℂ] Module.Dual ℂ W[j] :=
  (exteriorPower.pairingDual ℂ U j).comp (exteriorPower.map j coordinateDotToDual)

omit [DecidableEq ι] [LinearOrder ι] in
theorem exteriorDot_wedge {j : ℕ} (v w : Fin j → U) :
    exteriorDot j (exteriorPower.ιMulti ℂ j v) (exteriorPower.ιMulti ℂ j w) =
      (Matrix.of fun s t ↦ v t ⬝ᵥ w s).det := by
  simp only [exteriorDot, LinearMap.comp_apply, exteriorPower.map_apply_ιMulti,
    exteriorPower.pairingDual_ιMulti_ιMulti, Function.comp_apply]
  rfl

private theorem exteriorDot_basis {j : ℕ} (S : powersetCard ι j) (x : W[j]) :
    exteriorDot j (e[j] S) x = e[j].repr x S := by
  change exteriorDot j (e[j] S) x = e[j].coord S x
  apply LinearMap.congr_fun _ x
  apply exteriorPower.linearMap_ext
  apply AlternatingMap.ext
  intro w
  change exteriorDot j (e[j] S) (exteriorPower.ιMulti ℂ j w) =
    (e[j]).coord S (exteriorPower.ιMulti ℂ j w)
  rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family,
    exteriorDot_wedge, Basis.coord_apply, exteriorPower.basis_repr_apply,
    exteriorPower.ιMultiDual_apply_ιMulti]
  congr 1
  ext i l
  simp [Pi.basisFun_apply, Basis.coord_apply, Pi.basisFun_repr]

omit [LinearOrder ι] in
private theorem exteriorDot_invariant {j : ℕ} (g : K) (x y : W[j]) :
    exteriorDot j (π[j] g x) (π[j] g y) = exteriorDot j x y := by
  have h : ((LinearMap.dualMap (π[j] g)).comp (exteriorDot j)).comp (π[j] g) =
      exteriorDot j := by
    apply exteriorPower.linearMap_ext
    apply AlternatingMap.ext
    intro v
    apply exteriorPower.linearMap_ext
    apply AlternatingMap.ext
    intro w
    change exteriorDot j (exteriorPower.map j (A(g)) (exteriorPower.ιMulti ℂ j v))
      (exteriorPower.map j (A(g)) (exteriorPower.ιMulti ℂ j w)) =
      exteriorDot j (exteriorPower.ιMulti ℂ j v) (exteriorPower.ιMulti ℂ j w)
    simp only [exteriorPower.map_apply_ιMulti, exteriorDot_wedge, Function.comp_apply]
    congr 1
    ext i l
    exact specialOrthogonal_preserves_complex_dotProduct g (v l) (w i)
  exact LinearMap.congr_fun (LinearMap.congr_fun h x) y

/-- The complex bilinear coordinate form identifies an exterior power
of the orthogonal representation with its contragredient. -/
def compactExteriorPowerEquivDual (j : ℕ) : (π[j]).Equiv (π[j]).dual := by
  let D := (e[j]).toDualEquiv
  have hD : D.toLinearMap = exteriorDot (ι := ι) j := by
    apply (e[j]).ext
    intro S
    apply LinearMap.ext
    intro x
    change (e[j]).toDualEquiv (e[j] S) x = exteriorDot j (e[j] S) x
    rw [Basis.toDualEquiv_apply, Basis.toDual_apply_right, exteriorDot_basis]
  refine Representation.Equiv.mk D ?_
  intro g
  apply LinearMap.ext
  intro x
  apply LinearMap.ext
  intro y
  change D.toLinearMap (π[j] g x) y = D.toLinearMap x (π[j] g⁻¹ y)
  rw [hD]
  have hg : π[j] g (π[j] g⁻¹ y) = y := by
    change (π[j] g * π[j] g⁻¹) y = y
    rw [← map_mul, mul_inv_cancel, map_one]
    rfl
  calc
    _ = exteriorDot j (π[j] g x) (π[j] g (π[j] g⁻¹ y)) :=
      congrArg (exteriorDot j (π[j] g x)) hg.symm
    _ = exteriorDot j x (π[j] g⁻¹ y) := exteriorDot_invariant g x _

omit [DecidableEq ι] in
private theorem wedgeTopCoordinate_wedge {j : ℕ} (h : j + j = Fintype.card ι)
    (v w : Fin j → U) :
    let s : powersetCard ι (j + j) := powersetCard.ofCard h.symm
    let a := powersetCard.ofFinEmbEquiv.symm s
    wedgeTopCoordinate j (exteriorPower.ιMulti ℂ j v) (exteriorPower.ιMulti ℂ j w) =
      (Matrix.of fun i l ↦ (Fin.append v w) i (a l)).det := by
  intro s a
  change (b).coord Finset.univ
    (ExteriorAlgebra.ιMulti ℂ j v * ExteriorAlgebra.ιMulti ℂ j w) = _
  rw [ExteriorAlgebra.ιMulti_mul_ιMulti]
  have hcoord : ((b).coord Finset.univ).comp (W[j+j]).subtype = (e[j+j]).coord s := by
    apply (e[j+j]).ext
    intro T
    have hT : T = s := by
      apply Subtype.ext
      exact Finset.eq_univ_of_card T.val (T.property.trans h)
    subst T
    change (b).coord Finset.univ (e[j+j] s : E) = (e[j+j]).coord s (e[j+j] s)
    have hb : (e[j+j] s : E) = (b) Finset.univ :=
      (ExteriorAlgebra.basis_eq_coe_basis c s).symm
    rw [hb]
    simp [Basis.coord_apply]
  change (((b).coord Finset.univ).comp (W[j+j]).subtype)
    (exteriorPower.ιMulti ℂ (j + j) (Fin.append v w)) = _
  rw [hcoord, Basis.coord_apply, exteriorPower.basis_repr_apply,
    exteriorPower.ιMultiDual_apply_ιMulti]
  rfl

private theorem wedgeTopCoordinate_invariant {j : ℕ} (h : j + j = Fintype.card ι)
    (g : K) (x y : W[j]) :
    wedgeTopCoordinate j (π[j] g x) (π[j] g y) = wedgeTopCoordinate j x y := by
  let B := wedgeTopCoordinate (ι := ι) j
  have hB : ((LinearMap.dualMap (π[j] g)).comp B).comp (π[j] g) = B := by
    apply exteriorPower.linearMap_ext
    apply AlternatingMap.ext
    intro v
    apply exteriorPower.linearMap_ext
    apply AlternatingMap.ext
    intro w
    change wedgeTopCoordinate j (exteriorPower.map j (A(g)) (exteriorPower.ιMulti ℂ j v))
      (exteriorPower.map j (A(g)) (exteriorPower.ιMulti ℂ j w)) =
      wedgeTopCoordinate j (exteriorPower.ιMulti ℂ j v) (exteriorPower.ιMulti ℂ j w)
    simp only [exteriorPower.map_apply_ιMulti, wedgeTopCoordinate_wedge h]
    let s : powersetCard ι (j + j) := powersetCard.ofCard h.symm
    let a := powersetCard.ofFinEmbEquiv.symm s
    let α : Fin (j + j) ≃ ι := Equiv.ofBijective a
      ((Fintype.bijective_iff_injective_and_card a).mpr ⟨a.injective, by simpa using h⟩)
    let M := g.val.map (algebraMap ℝ ℂ)
    have he : (Matrix.of fun i l ↦
        (Fin.append (A(g) ∘ v) (A(g) ∘ w)) i (α l)) =
        (Matrix.of fun i l ↦ (Fin.append v w) i (α l)) * (M.submatrix α α)ᵀ := by
      ext i l
      have hApp : Fin.append (A(g) ∘ v) (A(g) ∘ w) i = A(g) (Fin.append v w i) := by
        exact Fin.addCases (fun u ↦ by rw [Fin.append_left, Fin.append_left]; rfl)
          (fun u ↦ by rw [Fin.append_right, Fin.append_right]; rfl) i
      rw [Matrix.of_apply, hApp, orthogonalCoordinateAction, Matrix.toLin'_apply,
        Matrix.mulVec, dotProduct, Matrix.mul_apply,
        ← Equiv.sum_comp α (fun k ↦ M (α l) k * (Fin.append v w) i k)]
      apply Finset.sum_congr rfl
      intro k _
      exact mul_comm _ _
    change (Matrix.of fun i l ↦ Fin.append (A(g) ∘ v) (A(g) ∘ w) i (α l)).det = _
    rw [he, Matrix.det_mul, Matrix.det_transpose, Matrix.det_submatrix_equiv_self]
    have hM : M.det = 1 := by
      change ((algebraMap ℝ ℂ).mapMatrix g.val).det = 1
      rw [← RingHom.map_det, (Matrix.mem_specialOrthogonalGroup_iff.mp g.property).2, map_one]
    rw [hM, mul_one]
    rfl
  exact LinearMap.congr_fun (LinearMap.congr_fun hB x) y

theorem exteriorDot_hodge {j : ℕ} (x y : W[j]) :
    exteriorDot j y (orthogonalHodgeOperator j x) = wedgeTopCoordinate j x y := by
  have he : (exteriorDot j).flip (orthogonalHodgeOperator j x) = wedgeTopCoordinate j x := by
    apply (e[j]).ext
    intro S
    change exteriorDot j (e[j] S) (orthogonalHodgeOperator j x) = _
    rw [exteriorDot_basis, hodge_coordinate]
  exact LinearMap.congr_fun he y

/-- The Hodge operator commutes with the special orthogonal action in middle degree.

Blueprint: unitary_shimura.orthogonal_hodge_operator
-/
theorem orthogonalHodgeOperator_intertwines {j : ℕ} (h : j + j = Fintype.card ι)
    (g : K) (x : W[j]) :
    orthogonalHodgeOperator j (π[j] g x) = π[j] g (orthogonalHodgeOperator j x) := by
  apply (e[j]).repr.injective
  ext S
  let y := π[j] g⁻¹ (e[j] S)
  have hy : π[j] g y = e[j] S := by
    change (π[j] g * π[j] g⁻¹) (e[j] S) = _
    rw [← map_mul, mul_inv_cancel, map_one]
    rfl
  rw [← exteriorDot_basis, ← exteriorDot_basis, ← hy, exteriorDot_hodge,
    wedgeTopCoordinate_invariant h, exteriorDot_invariant, exteriorDot_hodge]


/-- The sign of the ordered complementary exterior product in the standard volume.

Blueprint: unitary_shimura.orthogonal_hodge_operator
-/
def orthogonalHodgeSign {j : ℕ} (h : j + j = Fintype.card ι)
    (S : powersetCard ι j) : ℂ :=
  wedgeTopCoordinate j (e[j] S) (e[j] (powersetCard.compl h S))

omit [DecidableEq ι] in
private theorem wedgeTopCoordinate_basis {j : ℕ} (S T : powersetCard ι j) :
    wedgeTopCoordinate j (e[j] S) (e[j] T) =
      (b).coord Finset.univ ((b) S.val * (b) T.val) := by
  change (b).coord Finset.univ ((e[j] S : E) * (e[j] T : E)) = _
  rw [← ExteriorAlgebra.basis_eq_coe_basis, ← ExteriorAlgebra.basis_eq_coe_basis]

/-- The coordinate Hodge sign is the sign of the permutation that
orders a subset and its complement in the full ordered basis. -/
theorem orthogonalHodgeSign_eq_permOfDisjoint {j : ℕ} (h : j + j = Fintype.card ι)
    (S : powersetCard ι j) : orthogonalHodgeSign h S =
      (((powersetCard.permOfDisjoint
        (show Disjoint S.val (powersetCard.compl h S).val from disjoint_compl_right)).sign : ℤ) : ℂ) := by
  let T := powersetCard.compl h S
  have hd : Disjoint S.val T.val := disjoint_compl_right
  have hu : (powersetCard.disjUnion hd).val = Finset.univ := by
    ext i
    simp [T]
  rw [orthogonalHodgeSign, wedgeTopCoordinate_basis, ExteriorAlgebra.basis_mul_of_disjoint c S T hd,
    hu]
  rcases Int.units_eq_one_or (powersetCard.permOfDisjoint hd).sign with hsign | hsign <;>
    simp [hsign, Basis.coord_apply, T]

/-- The Hodge sign of a coordinate exterior product is $1$ or $-1$.

Blueprint: unitary_shimura.orthogonal_hodge_operator
-/
theorem orthogonalHodgeSign_eq_one_or_neg_one {j : ℕ} (h : j + j = Fintype.card ι)
    (S : powersetCard ι j) :
    orthogonalHodgeSign h S = 1 ∨ orthogonalHodgeSign h S = -1 := by
  let T := powersetCard.compl h S
  have hd : Disjoint S.val T.val := disjoint_compl_right
  have hu : (powersetCard.disjUnion hd).val = Finset.univ := by
    ext i
    simp [T]
  rw [orthogonalHodgeSign, wedgeTopCoordinate_basis, ExteriorAlgebra.basis_mul_of_disjoint c S T hd,
    hu]
  rcases Int.units_eq_one_or (powersetCard.permOfDisjoint hd).sign with hsign | hsign
  · left
    simp [hsign, Basis.coord_apply]
  · right
    simp [hsign, Basis.coord_apply]

/-- The image of a coordinate exterior product under the Hodge operator is the signed
coordinate exterior product of the complementary subset.

Blueprint: unitary_shimura.orthogonal_hodge_operator
-/
theorem orthogonalHodgeOperator_basis {j : ℕ} (h : j + j = Fintype.card ι)
    (S : powersetCard ι j) :
    orthogonalHodgeOperator j (e[j] S) =
      orthogonalHodgeSign h S • e[j] (powersetCard.compl h S) := by
  apply (e[j]).repr.injective
  ext T
  rw [hodge_coordinate, map_smul, Finsupp.smul_apply, Basis.repr_self]
  by_cases he : powersetCard.compl h S = T
  · subst T
    simp [orthogonalHodgeSign]
  · have hd : ¬Disjoint S.val T.val := by
      intro hd
      apply he
      apply Subtype.ext
      apply Eq.symm
      apply Finset.eq_of_subset_of_card_le (Finset.subset_compl_iff_disjoint_left.mpr hd)
      exact le_of_eq ((powersetCard.card_eq (powersetCard.compl h S)).trans
        (powersetCard.card_eq T).symm)
    rw [Finsupp.single_eq_of_ne (Ne.symm he), smul_zero, wedgeTopCoordinate_basis,
      ExteriorAlgebra.basis_mul_of_not_disjoint c S T hd, map_zero]

private theorem sign_finAddFlip (j : ℕ) :
    Equiv.Perm.sign (finAddFlip (m := j) (n := j)) = (-1 : ℤˣ) ^ j := by
  let σ := finAddFlip (m := j) (n := j)
  have hσ : σ ^ 2 = 1 := by
    apply Equiv.ext
    intro i
    rw [pow_two, Equiv.Perm.mul_apply, Equiv.Perm.one_apply]
    exact Fin.addCases
      (fun u ↦ by simp only [σ, finAddFlip_apply_castAdd, finAddFlip_apply_natAdd])
      (fun u ↦ by simp only [σ, finAddFlip_apply_castAdd, finAddFlip_apply_natAdd]) i
  have hn (i : Fin (j + j)) : σ i ≠ i := by
    apply Fin.addCases (motive := fun i ↦ σ i ≠ i) _ _ i
    · intro u he
      have h := congrArg Fin.val he
      simp only [σ, finAddFlip_apply_castAdd, Fin.val_natAdd,
        Fin.val_castAdd] at h
      omega
    · intro u he
      have h := congrArg Fin.val he
      simp only [σ, finAddFlip_apply_natAdd, Fin.val_natAdd,
        Fin.val_castAdd] at h
      omega
  let : IsEmpty (Function.fixedPoints σ) :=
    ⟨fun z ↦ hn z.val z.property⟩
  rw [Equiv.Perm.sign_of_pow_two_eq_one hσ,
    Fintype.card_of_isEmpty (α := ↥(Function.fixedPoints σ)), Nat.sub_zero,
    Fintype.card_fin, show (j + j) / 2 = j by omega]

omit [DecidableEq ι] in
private theorem wedgeTopCoordinate_swap_wedge {j : ℕ} (h : j + j = Fintype.card ι)
    (v w : Fin j → U) :
    wedgeTopCoordinate j (exteriorPower.ιMulti ℂ j w) (exteriorPower.ιMulti ℂ j v) =
      (-1 : ℂ)^j * wedgeTopCoordinate j (exteriorPower.ιMulti ℂ j v)
        (exteriorPower.ιMulti ℂ j w) := by
  simp only [wedgeTopCoordinate_wedge h]
  let s : powersetCard ι (j + j) := powersetCard.ofCard h.symm
  let a := powersetCard.ofFinEmbEquiv.symm s
  let σ := finAddFlip (m := j) (n := j)
  let M : Matrix (Fin (j + j)) (Fin (j + j)) ℂ :=
    Matrix.of fun i l ↦ (Fin.append v w) i (a l)
  have he : (Matrix.of fun i l ↦ (Fin.append w v) i (a l)) = M.submatrix σ id := by
    ext i l
    have hi : Fin.append w v i = Fin.append v w (σ i) :=
      Fin.addCases (fun u ↦ by simp only [σ, finAddFlip_apply_castAdd, Fin.append_left, Fin.append_right])
        (fun u ↦ by simp only [σ, finAddFlip_apply_natAdd, Fin.append_left, Fin.append_right]) i
    exact congrFun hi (a l)
  rw [he, Matrix.det_permute, sign_finAddFlip]
  norm_num
  rfl

/-- The square of the middle-degree Hodge operator is $(-1)^j$.

Blueprint: unitary_shimura.orthogonal_hodge_operator
-/
theorem orthogonalHodgeOperator_sq {j : ℕ} (h : j + j = Fintype.card ι) (x : W[j]) :
    orthogonalHodgeOperator j (orthogonalHodgeOperator j x) =
      (-1 : ℂ)^j • x := by
  have he : (orthogonalHodgeOperator j).comp (orthogonalHodgeOperator j) =
      (-1 : ℂ)^j • (LinearMap.id : W[j] →ₗ[ℂ] W[j]) := by
    apply (e[j]).ext
    intro S
    let C := powersetCard.compl h
    have hc : C (C S) = S := by
      apply Subtype.ext
      exact compl_compl S.val
    have hs : orthogonalHodgeSign h (C S) = (-1 : ℂ)^j * orthogonalHodgeSign h S := by
      unfold orthogonalHodgeSign
      change wedgeTopCoordinate j (e[j] (C S)) (e[j] (C (C S))) =
        (-1 : ℂ)^j * wedgeTopCoordinate j (e[j] S) (e[j] (C S))
      rw [hc]
      simp only [exteriorPower.basis_apply, exteriorPower.ιMulti_family]
      apply wedgeTopCoordinate_swap_wedge h
    change orthogonalHodgeOperator j (orthogonalHodgeOperator j (e[j] S)) =
      (-1 : ℂ)^j • e[j] S
    rw [orthogonalHodgeOperator_basis h S, map_smul, orthogonalHodgeOperator_basis h (C S),
      smul_smul, show powersetCard.compl h (C S) = S from hc, hs]
    congr 1
    rcases orthogonalHodgeSign_eq_one_or_neg_one h S with ho | ho <;> rw [ho] <;> ring
  exact LinearMap.congr_fun he x

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 900000 in
/-- An irreducible representation embedded in the middle exterior
power admits an injective intertwiner whose image lies in a single
Hodge eigenspace.

Blueprint: unitary_shimura.orthogonal_hodge_operator
-/
theorem exists_orthogonalHodgeEigenIntertwiningMap {X : Type*} [AddCommGroup X] [Module ℂ X]
    {j : ℕ} (h : j + j = Fintype.card ι) (ρ : Representation ℂ K X)
    [Representation.IsIrreducible ρ] (f : ρ.IntertwiningMap π[j]) (hf : Function.Injective f) :
    ∃ a : ℂ, a ≠ 0 ∧ a * a = (-1 : ℂ)^j ∧
      ∃ F : ρ.IntertwiningMap π[j], Function.Injective F ∧
        ∀ v, orthogonalHodgeOperator j (F v) = a • F v := by
  let : AddCommGroup W[j] := Module.addCommMonoidToAddCommGroup ℂ
  let T := orthogonalHodgeOperator (ι := ι) j
  let H : π[j].IntertwiningMap π[j] :=
    ⟨T, fun g ↦ LinearMap.ext (orthogonalHodgeOperator_intertwines h g)⟩
  let a : ℂ := Complex.I ^ j
  have ha : a ≠ 0 := pow_ne_zero _ Complex.I_ne_zero
  have haSq : a * a = (-1 : ℂ)^j := by
    change Complex.I ^ j * Complex.I ^ j = (-1 : ℂ)^j
    rw [← mul_pow, Complex.I_mul_I]
  let P (z : ℂ) := z • f + H.comp f
  have hP (z : ℂ) (hc : z * z = (-1 : ℂ)^j) (v : X) : T (P z v) = z • P z v := by
    change T (z • f v + T (f v)) = z • (z • f v + T (f v))
    rw [map_add, map_smul, orthogonalHodgeOperator_sq h, smul_add, smul_smul, hc, add_comm]
  by_cases hp : P a = 0
  · have hm : P (-a) ≠ 0 := by
      intro he
      let : Nontrivial (Representation.asModule ρ) :=
        IsSimpleModule.nontrivial (MonoidAlgebra ℂ K) _
      let : Nontrivial X := (Representation.asModuleEquiv ρ).symm.toEquiv.nontrivial
      obtain ⟨v, hv⟩ := exists_ne (0 : X)
      have hfv : f v ≠ 0 := fun hz ↦ hv (hf (hz.trans (map_zero f).symm))
      have hpv : a • f v + T (f v) = 0 :=
        congrArg (fun F : ρ.IntertwiningMap π[j] ↦ F v) hp
      have hev : (-a) • f v + T (f v) = 0 :=
        congrArg (fun F : ρ.IntertwiningMap π[j] ↦ F v) he
      have hz : (a - -a) • f v = 0 := by
        rw [sub_smul, sub_eq_zero]
        exact add_right_cancel (hpv.trans hev.symm)
      have hs : a - -a ≠ 0 := by
        rw [sub_neg_eq_add, ← two_mul]
        exact mul_ne_zero (by norm_num) ha
      exact hfv ((smul_eq_zero.mp hz).resolve_left hs)
    have hneg : (-a) * (-a) = (-1 : ℂ)^j := (neg_mul_neg a a).trans haSq
    exact ⟨-a, neg_ne_zero.mpr ha, hneg, P (-a),
      (Representation.IsIrreducible.injective_or_eq_zero _).resolve_right hm, hP _ hneg⟩
  · exact ⟨a, ha, haSq, P a,
      (Representation.IsIrreducible.injective_or_eq_zero _).resolve_right hp, hP _ haSq⟩

end Langlands.RealCoveringGroups
