import LanglandsLean.RepresentationTheory.RealCoveringGroups.SymplecticCoordinateRotations
import TauCeti.LinearAlgebra.BilinearForm.SymplecticBasis
import Mathlib.LinearAlgebra.Eigenspace.Pi
import Mathlib.LinearAlgebra.Eigenspace.Semisimple
import Mathlib.FieldTheory.Separable
import Mathlib.Topology.Algebra.ContinuousMonoidHom

/-!
# Symplectic conjugacy into the sign Cartan

A subgroup of exponent two in the real symplectic matrix group has a
symplectic basis of joint eigenvectors in the defining representation.
-/

open Matrix Module.End

namespace Langlands.RealCoveringGroups

local notation "Vec" n:arg => (Fin n ⊕ Fin n → ℝ)
local notation "Mat" n:arg => Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ

private theorem symplectic_form_toMatrix_basisFun (n : ℕ) :
    (Matrix.toBilin' (Matrix.J (Fin n) ℝ)).toMatrix (Pi.basisFun ℝ (Fin n ⊕ Fin n)) =
      Matrix.J (Fin n) ℝ := by
  rw [LinearMap.BilinForm.toMatrix_basisFun]
  exact Matrix.toBilin'.symm_apply_apply _

private theorem symplectic_preserves_form {n : ℕ} (g : symplecticGroup (Fin n) ℝ)
    (v w : Vec n) :
    Matrix.toBilin' (Matrix.J (Fin n) ℝ) ((g : Mat n) *ᵥ v) ((g : Mat n) *ᵥ w) =
      Matrix.toBilin' (Matrix.J (Fin n) ℝ) v w := by
  let b := Pi.basisFun ℝ (Fin n ⊕ Fin n)
  let B : LinearMap.BilinForm ℝ (Vec n) := Matrix.toBilin' (Matrix.J (Fin n) ℝ)
  let F := Matrix.toLin' (g : Mat n)
  have hm : LinearMap.toMatrix b b F = (g : Mat n) := LinearMap.toMatrix'_toLin' _
  have h : B.comp F F = B := by
    apply (Matrix.toBilin b).symm.injective
    change (B.comp F F).toMatrix b = B.toMatrix b
    rw [LinearMap.BilinForm.toMatrix_comp b b, symplectic_form_toMatrix_basisFun, hm]
    exact SymplecticGroup.mem_iff'.mp g.property
  exact congrArg (fun A : LinearMap.BilinForm ℝ (Vec n) ↦ A v w) h

private theorem exists_symplectic_conjugating_matrix_of_grading {n : ℕ} {κ ι : Type*}
    (A : κ → Mat n) (W : ι → Submodule ℝ (Vec n))
    (σ : ι → ι) (hσ : Function.Involutive σ) (hW : ⨆ i, W i = ⊤)
    (horth : ∀ i j, j ≠ σ i → ∀ v ∈ W i, ∀ w ∈ W j,
      Matrix.toBilin' (Matrix.J (Fin n) ℝ) v w = 0)
    (heigen : ∀ i v, v ∈ W i → ∀ k, ∃ lam : ℝ, A k *ᵥ v = lam • v) :
    ∃ g : symplecticGroup (Fin n) ℝ, ∀ k,
      (((g⁻¹ : symplecticGroup (Fin n) ℝ) : Mat n) * A k * (g : Mat n)).IsDiag := by
  classical
  let b₀ := Pi.basisFun ℝ (Fin n ⊕ Fin n)
  let J₀ := Matrix.J (Fin n) ℝ
  let B : LinearMap.BilinForm ℝ (Vec n) := Matrix.toBilin' J₀
  have hAlt : B.IsAlt := by
    intro v
    have h := Matrix.dotProduct_transpose_mulVec J₀ v v
    change v ⬝ᵥ (Matrix.J (Fin n) ℝ)ᵀ *ᵥ v = v ⬝ᵥ J₀ *ᵥ v at h
    rw [Matrix.J_transpose, neg_mulVec, dotProduct_neg] at h
    change Matrix.toBilin' J₀ v v = 0
    rw [Matrix.toBilin'_apply']
    linarith
  have hnd : B.Nondegenerate :=
    Matrix.nondegenerate_toBilin'_iff.mpr
      (Matrix.nondegenerate_iff_det_ne_zero.mpr (Matrix.isUnit_det_J _ _).ne_zero)
  have hstd : B.toMatrix b₀ = J₀ := symplectic_form_toMatrix_basisFun n
  obtain ⟨m, b, hb, hbW⟩ := hAlt.exists_basis_toMatrix_eq_J_of_iSup_eq_top hnd hσ hW horth
  have hn : m = n := by
    have h := Module.finrank_eq_card_basis b
    rw [Module.finrank_fintype_fun_eq_card] at h
    simp only [Fintype.card_sum, Fintype.card_fin] at h
    omega
  subst m
  let g : symplecticGroup (Fin n) ℝ := ⟨b₀.toMatrix b, by
    apply SymplecticGroup.mem_iff'.mpr
    change (b₀.toMatrix b)ᵀ * J₀ * b₀.toMatrix b = J₀
    rw [← hstd, LinearMap.BilinForm.toMatrix_mul_basis_toMatrix, hb, hstd]⟩
  have hg : ((g⁻¹ : symplecticGroup (Fin n) ℝ) : Mat n) = b.toMatrix b₀ := by
    calc
      _ = ((g⁻¹ : symplecticGroup (Fin n) ℝ) : Mat n) * 1 := (mul_one _).symm
      _ = _ * (b₀.toMatrix b * b.toMatrix b₀) := by rw [Module.Basis.toMatrix_mul_toMatrix_flip]
      _ = _ := by
        rw [← mul_assoc]
        have h := congrArg (fun s : symplecticGroup (Fin n) ℝ ↦ (s : Mat n)) (inv_mul_cancel g)
        change ((g⁻¹ : symplecticGroup (Fin n) ℝ) : Mat n) * b₀.toMatrix b = 1 at h
        rw [h, one_mul]
  refine ⟨g, fun k ↦ ?_⟩
  let F := Matrix.toLin' (A k)
  have hF : LinearMap.toMatrix b₀ b₀ F = A k := LinearMap.toMatrix'_toLin' _
  have hd : ((g⁻¹ : symplecticGroup (Fin n) ℝ) : Mat n) * A k * (g : Mat n) =
      LinearMap.toMatrix b b F := by
    change ((g⁻¹ : symplecticGroup (Fin n) ℝ) : Mat n) * A k * b₀.toMatrix b = _
    rw [hg, ← hF, basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix]
  rw [hd]
  intro i j hij
  obtain ⟨a, ha⟩ := hbW j
  obtain ⟨lam, hlam⟩ := heigen a (b j) ha k
  change F (b j) = lam • b j at hlam
  rw [LinearMap.toMatrix_apply, hlam, map_smul, Module.Basis.repr_self]
  simp [hij]

private theorem iSup_maxGenEigenspace_eq_top_of_involution
    {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (f : Module.End ℝ V) (hsq : f ^ 2 = 1) :
    (⨆ μ : ℝ, f.maxGenEigenspace μ) = ⊤ := by
  have hf (v : V) : f (f v) = v := by
    have h := congrArg (fun L : Module.End ℝ V ↦ L v) hsq
    simpa only [pow_two, Module.End.mul_apply, Module.End.one_apply] using h
  apply top_unique
  intro v _
  have hp : v + f v ∈ f.eigenspace 1 := by
    apply mem_eigenspace_iff.mpr
    rw [map_add, hf, one_smul, add_comm]
  have hm : v - f v ∈ f.eigenspace (-1) := by
    apply mem_eigenspace_iff.mpr
    rw [map_sub, hf, neg_one_smul, neg_sub]
  let U : Submodule ℝ V := ⨆ μ : ℝ, f.maxGenEigenspace μ
  have hle (μ : ℝ) : f.eigenspace μ ≤ U :=
    (f.genEigenspace μ |>.mono (show (1 : ℕ∞) ≤ ⊤ from le_top)).trans
      (le_iSup (fun a : ℝ ↦ f.maxGenEigenspace a) μ)
  have hv := U.smul_mem ((2 : ℝ)⁻¹) (U.add_mem (hle 1 hp) (hle (-1) hm))
  have hsum : (v + f v) + (v - f v) = (2 : ℝ) • v := by
    rw [two_smul]
    abel
  rw [hsum, smul_smul, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_smul] at hv
  exact hv

/-- A subgroup of the real symplectic group in which every element squares to
one is symplectically conjugate into the standard diagonal sign subgroup.

Blueprint: unitary_shimura.symplectic_compact_cartan
-/
theorem exists_conj_mem_symplecticCorootSigns_of_sq_eq_one {n : ℕ}
    (H : Subgroup (symplecticGroup (Fin n) ℝ)) (hsq : ∀ x : H, x ^ 2 = 1) :
    ∃ g : symplecticGroup (Fin n) ℝ, ∀ x : H,
      g⁻¹ * (x : symplecticGroup (Fin n) ℝ) * g ∈
        (symplecticCorootSigns (ι := Fin n)).range := by
  classical
  let B : LinearMap.BilinForm ℝ (Vec n) := Matrix.toBilin' (Matrix.J (Fin n) ℝ)
  let ρ : H →* Module.End ℝ (Vec n) :=
    Matrix.toLinAlgEquiv'.toMonoidHom.comp
      ((symplecticGroup (Fin n) ℝ).subtype.comp H.subtype)
  have hρ (x : H) : ρ x ^ 2 = 1 := by rw [← map_pow, hsq, map_one]
  have hinv (x : H) : x⁻¹ = x :=
    inv_eq_of_mul_eq_one_right (by simpa only [pow_two] using hsq x)
  have hcomm (x y : H) : Commute x y := by
    change x * y = y * x
    rw [← hinv (x * y), _root_.mul_inv_rev, hinv y, hinv x]
  have hss (x : H) : (ρ x).IsSemisimple := by
    apply isSemisimple_of_squarefree_aeval_eq_zero
      (p := Polynomial.X ^ 2 - Polynomial.C (1 : ℝ))
    · exact (Polynomial.separable_X_pow_sub_C 1 (by norm_num) one_ne_zero).squarefree
    · simp [hρ]
  let W (χ : H → ℝ) : Submodule ℝ (Vec n) := ⨅ x, (ρ x).eigenspace (χ x)
  have hW : ⨆ χ, W χ = ⊤ := by
    have h := iSup_iInf_maxGenEigenspace_eq_top_of_forall_mapsTo ρ
      (fun x y a ↦ mapsTo_maxGenEigenspace_of_comm ((hcomm y x).map ρ) a)
      (fun x ↦ iSup_maxGenEigenspace_eq_top_of_involution (ρ x) (hρ x))
    have he (x : H) (a : ℝ) : (ρ x).maxGenEigenspace a = (ρ x).eigenspace a :=
      (hss x).isFinitelySemisimple.maxGenEigenspace_eq_eigenspace a
    simpa only [W, he] using h
  have hpres (x : H) (v w : Vec n) : B (ρ x v) (ρ x w) = B v w :=
    symplectic_preserves_form (x : symplecticGroup (Fin n) ℝ) v w
  have heigen {χ : H → ℝ} {v : Vec n} (hv : v ∈ W χ) (x : H) :
      ρ x v = χ x • v := by
    have hle : W χ ≤ (ρ x).eigenspace (χ x) := iInf_le (fun y : H ↦ (ρ y).eigenspace (χ y)) x
    exact mem_eigenspace_iff.mp (hle hv)
  have horth : ∀ χ ψ : H → ℝ, ψ ≠ χ →
      ∀ v ∈ W χ, ∀ w ∈ W ψ, B v w = 0 := by
    intro χ ψ hne v hv w hw
    obtain ⟨x, hx⟩ := Function.ne_iff.mp hne
    have hs : ρ x (ρ x w) = w := by
      simpa only [pow_two, Module.End.mul_apply, Module.End.one_apply] using
        congrArg (fun f : Module.End ℝ (Vec n) ↦ f w) (hρ x)
    have h := hpres x v (ρ x w)
    rw [hs, heigen hv x, heigen hw x, map_smul, LinearMap.smul_apply, map_smul,
      smul_eq_mul, smul_eq_mul] at h
    by_contra hz
    exact hx (mul_right_cancel₀ hz h).symm
  obtain ⟨g, hg⟩ := exists_symplectic_conjugating_matrix_of_grading
    (fun x : H ↦ ((x : symplecticGroup (Fin n) ℝ) : Mat n)) W id
    (fun _ ↦ rfl) hW horth (fun χ _ hv x ↦ ⟨χ x, heigen hv x⟩)
  refine ⟨g, fun x ↦ ?_⟩
  let d := g⁻¹ * (x : symplecticGroup (Fin n) ℝ) * g
  have hdiag : (d : Mat n).IsDiag := hg x
  have hdsq : d * d = 1 := by
    let y : symplecticGroup (Fin n) ℝ := x
    have hx : y * y = 1 := by
      change H.subtype x * H.subtype x = 1
      rw [← pow_two, ← map_pow, hsq, map_one]
    calc
      d * d = g⁻¹ * (y * y) * g := by
        change (g⁻¹ * y * g) * (g⁻¹ * y * g) = _
        group
      _ = 1 := by rw [hx, mul_one, inv_mul_cancel]
  apply (mem_range_symplecticCorootSigns_iff d).mpr
  refine ⟨hdiag, ?_⟩
  rw [show (d : Mat n)ᵀ = (d : Mat n) by
    conv_lhs => rw [← hdiag.diagonal_diag, Matrix.diagonal_transpose, hdiag.diagonal_diag]]
  exact congrArg (fun s : symplecticGroup (Fin n) ℝ ↦ (s : Mat n)) hdsq

/-- A real-diagonalizable symplectic matrix has a symplectic eigenbasis.

Blueprint: unitary_shimura.symplectic_compact_cartan
-/
theorem exists_conj_isDiag_symplectic_of_iSup_eigenspace_eq_top {n : ℕ}
    (s : symplecticGroup (Fin n) ℝ)
    (hspan : (⨆ a : ℝ, eigenspace (Matrix.toLin' (s : Mat n)) a) = ⊤) :
    ∃ g : symplecticGroup (Fin n) ℝ,
      ((g⁻¹ * s * g : symplecticGroup (Fin n) ℝ) : Mat n).IsDiag := by
  let B : LinearMap.BilinForm ℝ (Vec n) := Matrix.toBilin' (Matrix.J (Fin n) ℝ)
  let F : Module.End ℝ (Vec n) := Matrix.toLin' (s : Mat n)
  let W := F.eigenspace
  have horth (lam μ : ℝ) (hne : μ ≠ lam⁻¹) (v : Vec n) (hv : v ∈ W lam)
      (w : Vec n) (hw : w ∈ W μ) : B v w = 0 := by
    have hv' := mem_eigenspace_iff.mp hv
    have hw' := mem_eigenspace_iff.mp hw
    have h : B (F v) (F w) = B v w := symplectic_preserves_form s v w
    rw [hv', hw', map_smul B, LinearMap.smul_apply, map_smul, smul_eq_mul, smul_eq_mul] at h
    by_contra hz
    have he : (lam * μ) * B v w = 1 * B v w := by
      rw [mul_assoc, one_mul]
      exact h
    exact hne (inv_eq_of_mul_eq_one_right (mul_right_cancel₀ hz he)).symm
  obtain ⟨g, hg⟩ := exists_symplectic_conjugating_matrix_of_grading
    (fun _ : Unit ↦ (s : Mat n)) W Inv.inv inv_inv hspan horth
    (fun lam _ hv _ ↦ ⟨lam, mem_eigenspace_iff.mp hv⟩)
  exact ⟨g, hg ()⟩

private theorem exists_symplectic_injective_diagonal (n : ℕ) :
    ∃ t : symplecticGroup (Fin n) ℝ,
      (t : Mat n).IsDiag ∧ Function.Injective (Matrix.diag (t : Mat n)) := by
  let a (i : Fin n) : ℝ := (i.val : ℝ) + 2
  have ha (i : Fin n) : 1 < a i := by
    have hi : 0 ≤ (i.val : ℝ) := Nat.cast_nonneg _
    dsimp [a]
    linarith
  have hai : Function.Injective a := by
    intro i j hij
    apply Fin.ext
    have he : (i.val : ℝ) = j.val := add_right_cancel hij
    exact_mod_cast he
  let t : symplecticGroup (Fin n) ℝ :=
    ⟨fromBlocks (diagonal a) 0 0 (diagonal fun i ↦ (a i)⁻¹), by
      rw [SymplecticGroup.fromBlocks_mem_iff]
      simp only [diagonal_transpose, transpose_zero, mul_zero, zero_mul, sub_zero,
        true_and, diagonal_mul_diagonal, ← diagonal_one]
      congr 1
      funext i
      exact mul_inv_cancel₀ (zero_lt_one.trans (ha i)).ne'⟩
  refine ⟨t, (isDiag_diagonal _).fromBlocks (isDiag_diagonal _), ?_⟩
  have hleft (i : Fin n) : diag (t : Mat n) (Sum.inl i) = a i := by
    simp [t, Matrix.diag, fromBlocks_apply₁₁]
  have hright (i : Fin n) : diag (t : Mat n) (Sum.inr i) = (a i)⁻¹ := by
    simp [t, Matrix.diag, fromBlocks_apply₂₂]
  intro i j he
  cases i with
  | inl i =>
    cases j with
    | inl j =>
      rw [hleft, hleft] at he
      exact congrArg Sum.inl (hai he)
    | inr j =>
      rw [hleft, hright] at he
      exact False.elim ((not_lt_of_gt (ha i)) (he ▸ inv_lt_one_of_one_lt₀ (ha j)))
  | inr i =>
    cases j with
    | inl j =>
      rw [hright, hleft] at he
      exact False.elim ((not_lt_of_gt (ha j)) (he.symm ▸ inv_lt_one_of_one_lt₀ (ha i)))
    | inr j =>
      rw [hright, hright] at he
      exact congrArg Sum.inr (hai (inv_injective he))

/-- The abelian centralizer of a real-diagonalizable symplectic element is
conjugate to the full diagonal symplectic subgroup.

Blueprint: unitary_shimura.symplectic_compact_cartan
-/
theorem exists_equiv_symplectic_diagonal_of_abelian_centralizer {n : ℕ}
    {G : Type*} [Group G] [TopologicalSpace G]
    (e : G ≃ₜ* symplecticGroup (Fin n) ℝ) (z : G)
    (hab : ∀ x y : G, Commute x z → Commute y z → Commute x y)
    (hspan : (⨆ a : ℝ, eigenspace (Matrix.toLin' (e z : Mat n)) a) = ⊤) :
    ∃ e' : G ≃ₜ* symplecticGroup (Fin n) ℝ, ∀ x : G,
      Commute x z ↔ (e' x : Mat n).IsDiag := by
  let Sp := symplecticGroup (Fin n) ℝ
  obtain ⟨g, hg⟩ := exists_conj_isDiag_symplectic_of_iSup_eigenspace_eq_top (e z) hspan
  let a : Sp ≃ₜ* Sp :=
    { toMulEquiv := MulAut.conj g⁻¹
      continuous_toFun := by
        change Continuous (fun x : Sp ↦ g⁻¹ * x * (g⁻¹)⁻¹)
        fun_prop
      continuous_invFun := by
        change Continuous (fun x : Sp ↦ (g⁻¹)⁻¹ * x * g⁻¹)
        fun_prop }
  let e' := e.trans a
  have hz : (e' z : Mat n).IsDiag := by
    change (((g⁻¹ * e z * (g⁻¹)⁻¹ : Sp) : Mat n)).IsDiag
    rwa [inv_inv]
  have hback (x : G) (hx : (e' x : Mat n).IsDiag) : Commute x z := by
    apply e'.injective
    rw [map_mul, map_mul]
    apply Subtype.ext
    change (e' x : Mat n) * (e' z : Mat n) = (e' z : Mat n) * (e' x : Mat n)
    rw [← hx.diagonal_diag, ← hz.diagonal_diag]
    exact (commute_diagonal _ _).eq
  obtain ⟨t, ht, hti⟩ := exists_symplectic_injective_diagonal n
  let y := e'.symm t
  have hy : e' y = t := e'.apply_symm_apply _
  have hyz : Commute y z := hback y (by rw [hy]; exact ht)
  refine ⟨e', fun x ↦ ⟨?_, hback x⟩⟩
  intro hx i j hij
  have hxy : Commute (e' x) t := by
    rw [← hy]
    exact (hab x y hx hyz).map e'
  have he := congrArg (fun m : Sp ↦ (m : Mat n) i j) hxy.eq
  change ((e' x : Mat n) * (t : Mat n)) i j = ((t : Mat n) * (e' x : Mat n)) i j at he
  rw [← ht.diagonal_diag, mul_diagonal, diagonal_mul] at he
  have hzero : (diag (t : Mat n) j - diag (t : Mat n) i) * (e' x : Mat n) i j = 0 := by
    rw [sub_mul, mul_comm (diag (t : Mat n) j), he, sub_self]
  exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr (fun h ↦ hij (hti h.symm)))

/-- The elements of square one in the diagonal symplectic subgroup are
the standard diagonal signs.

Blueprint: unitary_shimura.symplectic_compact_cartan
-/
theorem mem_range_symplecticCorootSigns_iff_isDiag_and_sq_eq_one {n : ℕ}
    (g : symplecticGroup (Fin n) ℝ) :
    g ∈ (symplecticCorootSigns (ι := Fin n)).range ↔
      (g : Mat n).IsDiag ∧ g ^ 2 = 1 := by
  rw [mem_range_symplecticCorootSigns_iff]
  refine and_congr_right fun h ↦ ?_
  have ht : (g : Mat n)ᵀ = (g : Mat n) := by
    conv_lhs => rw [← h.diagonal_diag, diagonal_transpose, h.diagonal_diag]
  rw [ht, pow_two]
  constructor
  · intro he
    apply Subtype.ext
    change (g : Mat n) * (g : Mat n) = 1
    exact he
  · intro he
    exact congrArg (fun x : symplecticGroup (Fin n) ℝ ↦ (x : Mat n)) he

/-- The sign Cartan has two independent choices in each symplectic pair.

Blueprint: unitary_shimura.symplectic_compact_cartan
-/
theorem natCard_symplecticCorootSigns {ι : Type*} [Fintype ι] [DecidableEq ι] :
    Nat.card (symplecticCorootSigns (ι := ι)).range = 2 ^ Fintype.card ι := by
  let q : Multiplicative (ι → ℤ) →* Multiplicative (ι → ZMod 2) :=
    (AddMonoidHom.pi fun i ↦
      (Int.castAddHom (ZMod 2)).comp (Pi.evalAddMonoidHom (fun _ : ι ↦ ℤ) i)).toMultiplicative
  have hq (x : ι → ℤ) : (q (Multiplicative.ofAdd x)).toAdd = fun i ↦ (x i : ZMod 2) := rfl
  have hsurj : Function.Surjective q := by
    intro a
    choose x hx using fun i ↦ ZMod.intCast_surjective (a.toAdd i)
    refine ⟨Multiplicative.ofAdd x, ?_⟩
    apply Multiplicative.toAdd.injective
    exact (hq x).trans (funext hx)
  have hker : (symplecticCorootSigns (ι := ι)).ker = q.ker := by
    ext x
    change symplecticCorootSigns (Multiplicative.ofAdd x.toAdd) = 1 ↔ q x = 1
    rw [symplecticCorootSigns_eq_one_iff]
    change (∀ i, Even (x.toAdd i)) ↔ (fun i ↦ (x.toAdd i : ZMod 2)) = 0
    rw [funext_iff]
    apply forall_congr'
    intro i
    change Even (x.toAdd i) ↔ (x.toAdd i : ZMod 2) = 0
    exact even_iff_two_dvd.trans (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).symm
  rw [← Nat.card_congr (QuotientGroup.quotientKerEquivRange
    (symplecticCorootSigns (ι := ι))).toEquiv, hker,
    Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective q hsurj).toEquiv]
  change Nat.card (ι → ZMod 2) = 2 ^ Fintype.card ι
  rw [Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card]

/-- An exponent-two subgroup of maximal order is conjugate onto the
standard sign Cartan.

Blueprint: unitary_shimura.symplectic_compact_cartan
-/
theorem exists_map_eq_symplecticCorootSigns_of_sq_eq_one_of_natCard {n : ℕ}
    (H : Subgroup (symplecticGroup (Fin n) ℝ)) (hsq : ∀ x : H, x ^ 2 = 1)
    (hcard : Nat.card H = 2 ^ n) :
    ∃ g : symplecticGroup (Fin n) ℝ,
      H.map (MulAut.conj g⁻¹).toMonoidHom = (symplecticCorootSigns (ι := Fin n)).range := by
  obtain ⟨g, hg⟩ := exists_conj_mem_symplecticCorootSigns_of_sq_eq_one H hsq
  let f := MulAut.conj g⁻¹
  let D := (symplecticCorootSigns (ι := Fin n)).range
  have hD : Nat.card D = 2 ^ n := by simpa only [Fintype.card_fin] using
    (natCard_symplecticCorootSigns (ι := Fin n))
  let : Finite D := Nat.finite_of_card_ne_zero (hD ▸ pow_ne_zero _ (by decide : 2 ≠ 0))
  refine ⟨g, Subgroup.eq_of_le_of_card_ge ?_ ?_⟩
  · change H.map f.toMonoidHom ≤ D
    rintro _ ⟨x, hx, rfl⟩
    change g⁻¹ * x * (g⁻¹)⁻¹ ∈ D
    rw [inv_inv]
    exact hg ⟨x, hx⟩
  · change Nat.card D ≤ Nat.card (H.map f.toMonoidHom)
    have he : Nat.card H = Nat.card (H.map f.toMonoidHom) :=
      Nat.card_congr (f.subgroupMap H).toEquiv
    rw [hD, ← he, hcard]

private theorem sq_eq_one_map {G G' : Type*} [Group G] [Group G']
    (f : G →* G') (H : Subgroup G) (hsq : ∀ x : H, x ^ 2 = 1) :
    ∀ x : H.map f, x ^ 2 = 1 := by
  intro x
  obtain ⟨y, hy, he⟩ := x.property
  have hy₂ : y ^ 2 = 1 := congrArg (fun u : H ↦ (u : G)) (hsq ⟨y, hy⟩)
  apply Subtype.ext
  change (x : G') ^ 2 = 1
  rw [← he, ← map_pow, hy₂, map_one]

/-- After composing a symplectic family isomorphism with inner conjugation,
a subgroup of exponent two and order `2 ^ n` is the inverse image of the
standard sign Cartan.

Blueprint: unitary_shimura.symplectic_compact_cartan
-/
theorem exists_eq_comap_symplecticCorootSigns_of_sq_eq_one_of_natCard {n : ℕ}
    {G : Type*} [Group G] [TopologicalSpace G]
    (e : G ≃ₜ* symplecticGroup (Fin n) ℝ)
    (H : Subgroup G) (hsq : ∀ x : H, x ^ 2 = 1) (hcard : Nat.card H = 2 ^ n) :
    ∃ e' : G ≃ₜ* symplecticGroup (Fin n) ℝ,
      H = (symplecticCorootSigns (ι := Fin n)).range.comap e'.toMulEquiv.toMonoidHom := by
  let Sp := symplecticGroup (Fin n) ℝ
  let HSp := H.map e.toMulEquiv.toMonoidHom
  have hcardSp : Nat.card HSp = 2 ^ n :=
    (Nat.card_congr (e.toMulEquiv.subgroupMap H).toEquiv).symm.trans hcard
  obtain ⟨g, hg⟩ := exists_map_eq_symplecticCorootSigns_of_sq_eq_one_of_natCard
    HSp (sq_eq_one_map e.toMulEquiv.toMonoidHom H hsq) hcardSp
  let a : Sp ≃ₜ* Sp :=
    { toMulEquiv := MulAut.conj g⁻¹
      continuous_toFun := by
        change Continuous (fun x : Sp ↦ g⁻¹ * x * (g⁻¹)⁻¹)
        fun_prop
      continuous_invFun := by
        change Continuous (fun x : Sp ↦ (g⁻¹)⁻¹ * x * g⁻¹)
        fun_prop }
  let e' := e.trans a
  have he' : H.map e'.toMulEquiv.toMonoidHom = (symplecticCorootSigns (ι := Fin n)).range := by
    change H.map ((MulAut.conj g⁻¹).toMonoidHom.comp e.toMulEquiv.toMonoidHom) = _
    rwa [← Subgroup.map_map]
  refine ⟨e', ?_⟩
  rw [← he', Subgroup.comap_map_eq_self_of_injective e'.injective]

/-- If the square-one elements of the centralizer of a real-diagonalizable
symplectic element form a subgroup, that subgroup is the full sign Cartan
after a suitable symplectic conjugation.

Blueprint: unitary_shimura.symplectic_compact_cartan
-/
theorem exists_eq_comap_symplecticCorootSigns_of_centralizer {n : ℕ}
    {G : Type*} [Group G] [TopologicalSpace G]
    (e : G ≃ₜ* symplecticGroup (Fin n) ℝ) (M : Subgroup G) (z : G)
    (hM : ∀ x : G, x ∈ M ↔ Commute x z ∧ x ^ 2 = 1)
    (hspan : (⨆ a : ℝ, eigenspace (Matrix.toLin' (e z : Mat n)) a) = ⊤) :
    ∃ e' : G ≃ₜ* symplecticGroup (Fin n) ℝ,
      M = (symplecticCorootSigns (ι := Fin n)).range.comap e'.toMulEquiv.toMonoidHom := by
  let Sp := symplecticGroup (Fin n) ℝ
  let D := (symplecticCorootSigns (ι := Fin n)).range
  have hD : Nat.card D = 2 ^ n := by
    simpa only [Fintype.card_fin] using natCard_symplecticCorootSigns (ι := Fin n)
  let : Finite D := Nat.finite_of_card_ne_zero (hD ▸ pow_ne_zero _ (by decide : 2 ≠ 0))
  have hsq (x : M) : x ^ 2 = 1 := Subtype.ext ((hM x).mp x.property).2
  let H := M.map e.toMulEquiv.toMonoidHom
  obtain ⟨k, hk⟩ := exists_conj_mem_symplecticCorootSigns_of_sq_eq_one
    H (sq_eq_one_map e.toMulEquiv.toMonoidHom M hsq)
  let toSigns (x : M) : D :=
    ⟨k⁻¹ * e (x : G) * k, hk ⟨e (x : G), ⟨(x : G), x.property, rfl⟩⟩⟩
  have hi : Function.Injective toSigns := by
    intro x y hxy
    apply Subtype.ext
    apply e.injective
    apply (MulAut.conj k⁻¹).injective
    simp only [MulAut.conj_apply, inv_inv]
    exact congrArg (fun u : D ↦ (u : Sp)) hxy
  let : Finite M := Finite.of_injective toSigns hi
  have hle : Nat.card M ≤ Nat.card D := Nat.card_le_card_of_injective toSigns hi
  obtain ⟨g, hg⟩ := exists_conj_isDiag_symplectic_of_iSup_eigenspace_eq_top (e z) hspan
  let j : Sp →* G := e.symm.toMulEquiv.toMonoidHom.comp (MulAut.conj g).toMonoidHom
  have hz : j (g⁻¹ * e z * g) = z := by
    change e.symm (g * (g⁻¹ * e z * g) * g⁻¹) = z
    rw [show g * (g⁻¹ * e z * g) * g⁻¹ = e z by group]
    exact e.symm_apply_apply z
  have hj (x : D) : j x ∈ M := by
    obtain ⟨hx, hxorth⟩ := (mem_range_symplecticCorootSigns_iff (x : Sp)).mp x.property
    have hcomm : Commute (x : Sp) (g⁻¹ * e z * g) := by
      apply Subtype.ext
      change ((x : Sp) : Mat n) * ((g⁻¹ * e z * g : Sp) : Mat n) =
        ((g⁻¹ * e z * g : Sp) : Mat n) * ((x : Sp) : Mat n)
      rw [← hx.diagonal_diag, ← hg.diagonal_diag, diagonal_mul_diagonal, diagonal_mul_diagonal]
      exact congrArg diagonal (mul_comm _ _)
    have hxt : ((x : Sp) : Mat n)ᵀ = ((x : Sp) : Mat n) := by
      conv_lhs => rw [← hx.diagonal_diag, diagonal_transpose, hx.diagonal_diag]
    have hxsq : (x : Sp) ^ 2 = 1 := by
      rw [pow_two]
      apply Subtype.ext
      change ((x : Sp) : Mat n) * ((x : Sp) : Mat n) = 1
      rwa [hxt] at hxorth
    refine (hM _).mpr ⟨?_, ?_⟩
    · simpa only [hz] using hcomm.map j
    · rw [← map_pow, hxsq, map_one]
  let fromSigns (x : D) : M := ⟨j x, hj x⟩
  have hfrom : Function.Injective fromSigns := by
    intro x y hxy
    apply Subtype.ext
    apply (e.symm.injective.comp (MulAut.conj g).injective)
    exact congrArg (fun t : M ↦ (t : G)) hxy
  have hge : Nat.card D ≤ Nat.card M := Nat.card_le_card_of_injective fromSigns hfrom
  exact exists_eq_comap_symplecticCorootSigns_of_sq_eq_one_of_natCard
    e M hsq ((le_antisymm hle hge).trans hD)

/-- The inverse image of a subgroup of exponent two in the symplectic
group is abelian in any central double covering.

Blueprint: unitary_shimura.symplectic_coordinate_rotations
-/
theorem commute_preimage_symplectic_of_sq_eq_one {n : ℕ}
    {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [T2Space E]
    (C : RealCoveringGroup.AlgebraicDoubleCover (symplecticGroup (Fin n) ℝ) E)
    (hp : IsCoveringMap (C.proj : E → symplecticGroup (Fin n) ℝ))
    (H : Subgroup (symplecticGroup (Fin n) ℝ)) (hsq : ∀ x : H, x ^ 2 = 1)
    (x y : C.preimage H) : Commute x y := by
  obtain ⟨g, hg⟩ := exists_conj_mem_symplecticCorootSigns_of_sq_eq_one H hsq
  obtain ⟨k, hk⟩ := C.surjective g
  let D := (symplecticCorootSigns (ι := Fin n)).range
  have h (u : C.preimage H) : k⁻¹ * (u : E) * k ∈ C.preimage D := by
    change C.proj (k⁻¹ * (u : E) * k) ∈ D
    rw [map_mul, map_mul, map_inv, hk]
    exact hg ⟨C.proj (u : E), u.property⟩
  let u : C.preimage D := ⟨k⁻¹ * (x : E) * k, h x⟩
  let v : C.preimage D := ⟨k⁻¹ * (y : E) * k, h y⟩
  have huv := (commute_preimage_symplecticCorootSigns C hp u v).map (C.preimage D).subtype
  change Commute (k⁻¹ * (x : E) * k) (k⁻¹ * (y : E) * k) at huv
  apply Subtype.ext
  change (x : E) * (y : E) = (y : E) * (x : E)
  apply (MulAut.conj k⁻¹).injective
  rw [map_mul, map_mul]
  simpa only [MulAut.conj_apply, inv_inv] using huv.eq

/-- For a subgroup of exponent two in a group isomorphic to a real symplectic
group, the center of its covering preimage projects onto the whole subgroup.

Blueprint: unitary_shimura.symplectic_coordinate_rotations
-/
theorem map_center_preimage_eq_of_symplectic_sq_eq_one {n : ℕ}
    {G E : Type*} [Group G] [TopologicalSpace G]
    [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [T2Space E]
    (e : G ≃ₜ* symplecticGroup (Fin n) ℝ)
    (C : RealCoveringGroup.AlgebraicDoubleCover G E)
    (hp : IsCoveringMap (C.proj : E → G))
    (H : Subgroup G) (hsq : ∀ x : H, x ^ 2 = 1) :
    (Subgroup.center (C.preimage H)).map (C.proj.comp (C.preimage H).subtype) = H := by
  let CSp : RealCoveringGroup.AlgebraicDoubleCover (symplecticGroup (Fin n) ℝ) E :=
    { proj := e.toMulEquiv.toMonoidHom.comp C.proj
      z := C.z
      z_ne_one := C.z_ne_one
      z_mul_z := C.z_mul_z
      z_central := C.z_central
      surjective := e.surjective.comp C.surjective
      kernel_iff := fun t ↦ by
        change e (C.proj t) = 1 ↔ _
        rw [← map_one e, e.injective.eq_iff, C.kernel_iff] }
  have hpSp : IsCoveringMap (CSp.proj : E → symplecticGroup (Fin n) ℝ) :=
    hp.homeomorph_comp e.toHomeomorph
  let HSp := H.map e.toMulEquiv.toMonoidHom
  have hs : ∀ x : HSp, x ^ 2 = 1 := sq_eq_one_map e.toMulEquiv.toMonoidHom H hsq
  have hc (u v : C.preimage H) : Commute u v := by
    let a : CSp.preimage HSp := ⟨(u : E), ⟨C.proj u, u.property, rfl⟩⟩
    let b : CSp.preimage HSp := ⟨(v : E), ⟨C.proj v, v.property, rfl⟩⟩
    have hab := commute_preimage_symplectic_of_sq_eq_one CSp hpSp HSp hs a b
    exact Subtype.ext (congrArg (fun t : CSp.preimage HSp ↦ (t : E)) hab.eq)
  apply le_antisymm
  · rintro _ ⟨x, _, rfl⟩
    exact x.property
  · intro x hx
    obtain ⟨y, hy⟩ := C.surjective x
    let u : C.preimage H := ⟨y, by
      change C.proj y ∈ H
      rwa [hy]⟩
    exact ⟨u, Subgroup.mem_center_iff.mpr fun v ↦ (hc v u).eq, hy⟩

end Langlands.RealCoveringGroups
