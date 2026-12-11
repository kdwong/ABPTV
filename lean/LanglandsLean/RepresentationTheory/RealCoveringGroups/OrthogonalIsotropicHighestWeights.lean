import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalIsotropicRootSpaces
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # Highest-weight comparison in paired orthogonal coordinates -/

noncomputable section

open Matrix Module

namespace Langlands.RealCoveringGroups

variable {J : Type*} [Fintype J] [DecidableEq J]

local notation "M" => Matrix J J ℂ
local notation "L[" opp "]" => skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix opp)

variable {opp : J → J} {V W : Type*} [AddCommGroup V] [Module ℂ V]
  [LieRingModule L[opp] V] [lieV : LieModule ℂ L[opp] V]
  [AddCommGroup W] [Module ℂ W] [LieRingModule L[opp] W] [LieModule ℂ L[opp] W]

include lieV in
/-- A nonzero vector in a finite-dimensional module can be chosen to have
maximal real part of its eigenvalue under the given Lie algebra element.

Blueprint: unitary_shimura.orthogonal_isotropic_root_spaces
-/
theorem exists_maximal_real_eigenvector_of_lie
    [FiniteDimensional ℂ V] [Nontrivial V] (H : L[opp]) :
    ∃ (z : ℂ) (v : V), v ≠ 0 ∧ ⁅H, v⁆ = z • v ∧
      ∀ (z' : ℂ) (v' : V), v' ≠ 0 → ⁅H, v'⁆ = z' • v' → z'.re ≤ z.re := by
  classical
  let T := LieModule.toEnd ℂ L[opp] V H
  obtain ⟨z₀, hz₀⟩ := T.exists_eigenvalue
  obtain ⟨z, hz, hmax⟩ :=
    Set.exists_max_image {μ | T.HasEigenvalue μ} Complex.re T.finite_hasEigenvalue ⟨z₀, hz₀⟩
  obtain ⟨v, hv⟩ := (show T.HasEigenvalue z from hz).exists_hasEigenvector
  refine ⟨z, v, hv.2, hv.apply_eq_smul, ?_⟩
  intro a w hw hHw
  exact hmax a (Module.End.hasEigenvalue_of_hasEigenvector
    ⟨Module.End.mem_eigenspace_iff.mpr hHw, hw⟩)

/-- Positive adjoint eigenspaces annihilate a vector whose eigenvalue
has maximal real part.

Blueprint: unitary_shimura.orthogonal_isotropic_root_spaces
-/
theorem lie_eq_zero_of_positive_eigenspace_of_maximal
    (H : L[opp]) (z : ℂ) (v : V) (hv : ⁅H, v⁆ = z • v)
    (hmax : ∀ (z' : ℂ) (v' : V), v' ≠ 0 → ⁅H, v'⁆ = z' • v' → z'.re ≤ z.re)
    {α : ℂ} (hα : 0 < α.re) (X : L[opp])
    (hX : X ∈ (LieModule.toEnd ℂ L[opp] L[opp] H).eigenspace α) :
    ⁅X, v⁆ = 0 := by
  by_contra hn
  have he : ⁅H, X⁆ = α • X := Module.End.mem_eigenspace_iff.mp hX
  have hbr : ⁅H, ⁅X, v⁆⁆ = (z + α) • ⁅X, v⁆ := by
    rw [leibniz_lie, he, hv, smul_lie, lie_smul, add_smul, add_comm]
  have h := hmax (z + α) _ hn hbr
  rw [Complex.add_re] at h
  linarith

private theorem lie_eq_zero_of_mem_positive_iSup
    (H : L[opp]) (v : V) {S : Type*} (α : S → ℂ)
    (hv : ∀ s (X : L[opp]), X ∈ (LieModule.toEnd ℂ L[opp] L[opp] H).eigenspace (α s) →
      ⁅X, v⁆ = 0)
    (X : L[opp]) (hX : X ∈ ⨆ s, (LieModule.toEnd ℂ L[opp] L[opp] H).eigenspace (α s)) :
    ⁅X, v⁆ = 0 := by
  let f : L[opp] →ₗ[ℂ] V :=
    { toFun := fun Y ↦ ⁅Y, v⁆
      map_add' := fun Y Z ↦ add_lie Y Z v
      map_smul' := fun c Y ↦ smul_lie c Y v }
  have hi : (⨆ s, (LieModule.toEnd ℂ L[opp] L[opp] H).eigenspace (α s)) ≤ f.ker :=
    iSup_le fun s Y hY ↦ LinearMap.mem_ker.mpr (hv s Y hY)
  exact LinearMap.mem_ker.mp (hi hX)

/-- For the paired orthogonal algebra, two irreducible modules with
nonzero vectors of the same diagonal character killed by the positive
adjoint spaces are isomorphic, with those vectors corresponding.

Blueprint: unitary_shimura.orthogonal_isotropic_root_spaces
-/
theorem exists_orthogonalLieModuleEquiv_of_same_highestWeight
    [LieModule.IsIrreducible ℂ L[opp] V] [LieModule.IsIrreducible ℂ L[opp] W]
    (hopp : Function.Involutive opp)
    (h : J → ℝ) (hh : ∀ i, h (opp i) = -h i) (hi : Function.Injective h)
    (v : V) (w : W) (hv : v ≠ 0) (hw : w ≠ 0)
    (hd : ∀ (a : J → ℂ) (ha : ∀ i, a (opp i) = -a i), ∃ c : ℂ,
      ⁅orthogonalPairingDiagonal opp hopp a ha, v⁆ = c • v ∧
      ⁅orthogonalPairingDiagonal opp hopp a ha, w⁆ = c • w)
    (hp :
      let H := orthogonalPairingDiagonal opp hopp (fun i ↦ (h i : ℂ)) (by
        intro i
        rw [hh, Complex.ofReal_neg])
      ∀ (α : ℂ), 0 < α.re → ∀ X ∈ (LieModule.toEnd ℂ L[opp] L[opp] H).eigenspace α,
        ⁅X, v⁆ = 0 ∧ ⁅X, w⁆ = 0) :
    ∃ e : V ≃ₗ⁅ℂ,L[opp]⁆ W, e v = w := by
  let H := orthogonalPairingDiagonal opp hopp (fun i ↦ (h i : ℂ)) (by
    intro i
    rw [hh, Complex.ofReal_neg])
  let α (p : {p : J × J // h p.1 < h p.2}) : ℂ := (h p.val.2 : ℂ) - (h p.val.1 : ℂ)
  have hα (p : {p : J × J // h p.1 < h p.2}) : 0 < (α p).re := by
    simpa only [α, Complex.sub_re, Complex.ofReal_re] using sub_pos.mpr p.property
  have hn := orthogonalPairingNegative_le_iSup_eigenspace (hopp := hopp) opp h hh
  obtain ⟨z, hzv, hzw⟩ := hd (fun i ↦ (h i : ℂ)) (by intro i; rw [hh, Complex.ofReal_neg])
  refine exists_lieModuleEquiv_of_same_highestWeight
    (orthogonalPairingNegative opp h) (orthogonalPairingBorel opp h)
    (orthogonalPairingNegative_sup_borel opp h hh) H α hα
    (by simpa only [α, neg_sub] using hn) z v w hv hw hzv hzw ?_
  intro Y hY
  let a (i : J) := (Y : M) i i
  have ha (i : J) : a (opp i) = -a i :=
    (mem_orthogonalPairingLieAlgebra_iff opp hopp _).mp Y.property i i
  let D := orthogonalPairingDiagonal opp hopp a ha
  let β (p : {p : J × J // h p.2 < h p.1}) : ℂ := (h p.val.1 : ℂ) - (h p.val.2 : ℂ)
  have hb (p : {p : J × J // h p.2 < h p.1}) : 0 < (β p).re := by
    simpa only [β, Complex.sub_re, Complex.ofReal_re] using sub_pos.mpr p.property
  have hpos : Y - D ∈ ⨆ p, (LieModule.toEnd ℂ L[opp] L[opp] H).eigenspace (β p) :=
    orthogonalPairingBorel_sub_diagonal_le_iSup_eigenspace (hopp := hopp) opp h hh hi hY
  have hv' : ⁅Y - D, v⁆ = 0 :=
    lie_eq_zero_of_mem_positive_iSup H v β (fun p X hX ↦ (hp (β p) (hb p) X hX).1) _ hpos
  have hw' : ⁅Y - D, w⁆ = 0 :=
    lie_eq_zero_of_mem_positive_iSup H w β (fun p X hX ↦ (hp (β p) (hb p) X hX).2) _ hpos
  obtain ⟨c, hcv, hcw⟩ := hd a ha
  exact ⟨c, by rwa [sub_lie, sub_eq_zero, hcv] at hv',
    by rwa [sub_lie, sub_eq_zero, hcw] at hw'⟩



/-- A common eigenvector for a family of diagonal directions is an
eigenvector for every linear combination of those directions.

Blueprint: unitary_shimura.orthogonal_isotropic_root_spaces
-/
theorem lie_eq_sum_smul_of_jointEigenvector
    {κ : Type*} [Fintype κ] (D : κ → L[opp]) (c μ : κ → ℂ) (v : V)
    (hv : ∀ i, ⁅D i, v⁆ = μ i • v) :
    ⁅∑ i, c i • D i, v⁆ = (∑ i, c i * μ i) • v := by
  rw [sum_lie, Finset.sum_smul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_lie, hv, smul_smul]

/-- Simultaneous eigenspaces for a finite family of diagonal directions
contain a vector of maximal eigenvalue real part for any linear
combination of those directions, provided that the joint spaces span.

Blueprint: unitary_shimura.orthogonal_isotropic_root_spaces
-/
theorem exists_maximal_real_jointEigenvector_of_iSup_eq_top
    {κ S : Type*} [Fintype κ] [FiniteDimensional ℂ V] [Nontrivial V]
    (H : L[opp]) (D : κ → L[opp]) (c : κ → ℂ)
    (hH : H = ∑ i, c i • D i)
    (μ : S → κ → ℂ)
    (hspan : (⨆ s, ⨅ i, (LieModule.toEnd ℂ L[opp] V (D i)).eigenspace (μ s i)) = ⊤) :
    ∃ (s : S) (z : ℂ) (v : V),
      v ≠ 0 ∧ (∀ i, ⁅D i, v⁆ = μ s i • v) ∧ ⁅H, v⁆ = z • v ∧
      ∀ (a : ℂ) (w : V), w ≠ 0 → ⁅H, w⁆ = a • w → a.re ≤ z.re := by
  classical
  let T := LieModule.toEnd ℂ L[opp] V H
  let Q (s : S) := ⨅ i, (LieModule.toEnd ℂ L[opp] V (D i)).eigenspace (μ s i)
  let ζ (s : S) := ∑ i, c i * μ s i
  have hact (s : S) (v : V) (hv : v ∈ Q s) (i : κ) : ⁅D i, v⁆ = μ s i • v :=
    Module.End.mem_eigenspace_iff.mp ((Submodule.mem_iInf _).mp hv i)
  have he (s : S) : Q s ≤ T.eigenspace (ζ s) := by
    intro v hv
    apply Module.End.mem_eigenspace_iff.mpr
    change ⁅H, v⁆ = ζ s • v
    rw [hH]
    exact lie_eq_sum_smul_of_jointEigenvector D c (μ s) v (hact s v hv)
  obtain ⟨z, v, hv, hvH, hmax⟩ := exists_maximal_real_eigenvector_of_lie (V := V) H
  have hz : ∃ s, ζ s = z ∧ Q s ≠ ⊥ := by
    by_contra! hn
    let U := ⨆ a : {a : ℂ // a ≠ z}, T.eigenspace a.val
    have hQU (s : S) : Q s ≤ U := by
      by_cases hs : ζ s = z
      · rw [hn s hs]
        exact bot_le
      · exact (he s).trans (le_iSup (fun a : {a : ℂ // a ≠ z} ↦ T.eigenspace a.val) ⟨ζ s, hs⟩)
    have hU : U = ⊤ := by
      apply top_unique
      rw [← show (⨆ s, Q s) = ⊤ from hspan]
      exact iSup_le hQU
    have hdis : Disjoint (T.eigenspace z) U := by
      simpa only [U, iSup_subtype] using (T.eigenspaces_iSupIndep z)
    apply hv
    exact Submodule.disjoint_def.mp hdis v (Module.End.mem_eigenspace_iff.mpr hvH)
      (by rw [hU]; exact Submodule.mem_top)
  obtain ⟨s, hs, hs'⟩ := hz
  obtain ⟨w, hw, hw₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hs'
  have hwH : ⁅H, w⁆ = z • w := by
    rw [← hs]
    exact Module.End.mem_eigenspace_iff.mp (he s hw)
  exact ⟨s, z, w, hw₀, hact s w hw, hwH, hmax⟩


/-- A vector with maximal eigenvalue real part for a real diagonal is
annihilated by each paired matrix unit of positive weight.

Blueprint: unitary_shimura.orthogonal_isotropic_root_spaces
-/
theorem orthogonalPairingRootVector_lie_eq_zero_of_maximal
    (hopp : Function.Involutive opp)
    (h : J → ℝ) (hh : ∀ i, h (opp i) = -h i) (z : ℂ) (v : V)
    (hv : ⁅orthogonalPairingDiagonal opp hopp (fun i ↦ (h i : ℂ))
      (by intro i; rw [hh, Complex.ofReal_neg]), v⁆ = z • v)
    (hmax : ∀ (a : ℂ) (w : V), w ≠ 0 →
      ⁅orthogonalPairingDiagonal opp hopp (fun i ↦ (h i : ℂ))
        (by intro i; rw [hh, Complex.ofReal_neg]), w⁆ = a • w → a.re ≤ z.re)
    (i j : J) (hij : h j < h i) :
    ⁅orthogonalPairingRootVector opp hopp i j, v⁆ = 0 := by
  let H := orthogonalPairingDiagonal opp hopp (fun i ↦ (h i : ℂ)) (by
    intro i
    rw [hh, Complex.ofReal_neg])
  have hpos : 0 < ((h i : ℂ) - (h j : ℂ)).re := by
    simpa only [Complex.sub_re, Complex.ofReal_re] using sub_pos.mpr hij
  refine lie_eq_zero_of_positive_eigenspace_of_maximal H z v hv hmax hpos _ ?_
  exact Module.End.mem_eigenspace_iff.mpr
    (lie_orthogonalPairingDiagonal_rootVector opp hopp _ _ i j)

/-- A maximal joint diagonal eigenvector spans a line under the paired
orthogonal Borel subalgebra.

Blueprint: unitary_shimura.orthogonal_isotropic_root_spaces
-/
theorem orthogonalPairingBorel_eigenvector_of_maximal
    (hopp : Function.Involutive opp) (h : J → ℝ) (hh : ∀ i, h (opp i) = -h i)
    (hi : Function.Injective h) (z : ℂ) (v : V)
    (hdiag : ∀ (a : J → ℂ) (ha : ∀ i, a (opp i) = -a i), ∃ c : ℂ,
      ⁅orthogonalPairingDiagonal opp hopp a ha, v⁆ = c • v) :
    let H := orthogonalPairingDiagonal opp hopp (fun i ↦ (h i : ℂ)) (by
      intro i
      rw [hh, Complex.ofReal_neg])
    ⁅H, v⁆ = z • v →
      (∀ (a : ℂ) (w : V), w ≠ 0 → ⁅H, w⁆ = a • w → a.re ≤ z.re) →
      ∀ Y ∈ orthogonalPairingBorel opp h, ∃ c : ℂ, ⁅Y, v⁆ = c • v := by
  intro H hv hmax Y hY
  let a (i : J) := (Y : M) i i
  have ha (i : J) : a (opp i) = -a i :=
    (mem_orthogonalPairingLieAlgebra_iff opp hopp _).mp Y.property i i
  let D := orthogonalPairingDiagonal opp hopp a ha
  let β (p : {p : J × J // h p.2 < h p.1}) : ℂ := (h p.val.1 : ℂ) - (h p.val.2 : ℂ)
  have hb (p : {p : J × J // h p.2 < h p.1}) : 0 < (β p).re := by
    simpa only [β, Complex.sub_re, Complex.ofReal_re] using sub_pos.mpr p.property
  have hpos : Y - D ∈ ⨆ p, (LieModule.toEnd ℂ L[opp] L[opp] H).eigenspace (β p) :=
    orthogonalPairingBorel_sub_diagonal_le_iSup_eigenspace (hopp := hopp) opp h hh hi hY
  have he : ⁅Y - D, v⁆ = 0 := lie_eq_zero_of_mem_positive_iSup H v β
    (fun p X hX ↦ lie_eq_zero_of_positive_eigenspace_of_maximal H z v hv hmax (hb p) X hX) _ hpos
  obtain ⟨c, hc⟩ := hdiag a ha
  exact ⟨c, by rwa [sub_lie, sub_eq_zero, hc] at he⟩

/-- The grading eigenvalue of a paired highest-weight vector has maximal
real part and its eigenspace is the highest-weight line.

Blueprint: unitary_shimura.paired_highest_weight_grading_line
-/
theorem orthogonalPairing_grading_maximality_and_line
    [LieModule.IsIrreducible ℂ L[opp] V]
    (hopp : Function.Involutive opp) (h : J → ℝ) (hh : ∀ i, h (opp i) = -h i)
    (hi : Function.Injective h) (z : ℂ) (v : V) (hv : v ≠ 0)
    (hd : ∀ (a : J → ℂ) (ha : ∀ i, a (opp i) = -a i), ∃ c : ℂ,
      ⁅orthogonalPairingDiagonal opp hopp a ha, v⁆ = c • v)
    (hp : ∀ i j, h j < h i → ⁅orthogonalPairingRootVector opp hopp i j, v⁆ = 0) :
    let H := orthogonalPairingDiagonal opp hopp (fun i ↦ (h i : ℂ)) (by
      intro i
      rw [hh, Complex.ofReal_neg])
    ⁅H, v⁆ = z • v →
      (∀ (t : ℂ) (w : V), w ≠ 0 → ⁅H, w⁆ = t • w → t.re ≤ z.re) ∧
        (LieModule.toEnd ℂ L[opp] V H).eigenspace z = ℂ ∙ v := by
  intro H hHv
  let α (p : {p : J × J // h p.1 < h p.2}) : ℂ := (h p.val.2 : ℂ) - (h p.val.1 : ℂ)
  have hα (p : {p : J × J // h p.1 < h p.2}) : 0 < (α p).re := by
    simpa only [α, Complex.sub_re, Complex.ofReal_re] using sub_pos.mpr p.property
  have hn := orthogonalPairingNegative_le_iSup_eigenspace (hopp := hopp) opp h hh
  have hb : ∀ Y ∈ orthogonalPairingBorel opp h, ∃ c : ℂ, ⁅Y, v⁆ = c • v := by
    intro Y hY
    let a (i : J) := (Y : M) i i
    have ha (i : J) : a (opp i) = -a i :=
      (mem_orthogonalPairingLieAlgebra_iff opp hopp _).mp Y.property i i
    let D := orthogonalPairingDiagonal opp hopp a ha
    let β (p : {p : J × J // h p.2 < h p.1}) : ℂ := (h p.val.1 : ℂ) - (h p.val.2 : ℂ)
    have hβ (p : {p : J × J // h p.2 < h p.1}) : 0 < (β p).re := by
      simpa only [β, Complex.sub_re, Complex.ofReal_re] using sub_pos.mpr p.property
    have hpos : Y - D ∈ ⨆ p, (LieModule.toEnd ℂ L[opp] L[opp] H).eigenspace (β p) :=
      orthogonalPairingBorel_sub_diagonal_le_iSup_eigenspace (hopp := hopp) opp h hh hi hY
    let A : L[opp] →ₗ[ℂ] V :=
      { toFun := fun X ↦ ⁅X, v⁆
        map_add' := fun X Z ↦ add_lie X Z v
        map_smul' := fun c X ↦ smul_lie c X v }
    have he : ⁅Y - D, v⁆ = 0 := lie_eq_zero_of_mem_positive_iSup H v β (fun p X hX ↦
      LinearMap.mem_ker.mp (orthogonalPairing_positive_eigenspace_le_ker opp hopp h hh A hp
        (β p) (hβ p) hX)) _ hpos
    obtain ⟨c, hc⟩ := hd a ha
    exact ⟨c, by rwa [sub_lie, sub_eq_zero, hc] at he⟩
  have hsum := orthogonalPairingNegative_sup_borel opp h hh
  have hneg : (orthogonalPairingNegative opp h).toSubmodule ≤
      ⨆ p, (LieModule.toEnd ℂ L[opp] L[opp] H).eigenspace (-α p) := by
    simpa only [α, neg_sub] using hn
  exact ⟨realPart_le_of_negative_generation _ _ hsum H α hα hneg z v hv hHv hb,
    eigenspace_eq_span_singleton_of_negative_generation _ _ hsum H α hα hneg z v hv hHv hb⟩

end Langlands.RealCoveringGroups
