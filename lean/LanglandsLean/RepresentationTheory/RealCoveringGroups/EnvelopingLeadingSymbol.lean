import LanglandsLean.RepresentationTheory.RealCoveringGroups.EnvelopingSymmetrization
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SymmetricPowerPairing
import Mathlib.LinearAlgebra.Multilinear.Basis
import TauCeti.Algebra.Lie.UniversalEnveloping.PBW.Basis

/-! # The leading symbol of enveloping symmetrization -/

noncomputable section

open TauCeti.UniversalEnvelopingAlgebra
open scoped TensorProduct

namespace Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] [Module.Finite ℂ g]

set_option quotPrecheck false in
local notation "U" => UniversalEnvelopingAlgebra ℂ g
local notation "ι" => UniversalEnvelopingAlgebra.ι ℂ

set_option backward.isDefEq.respectTransparency false in
private theorem exists_pbw_degree_evaluation (n : ℕ) (ell : g →ₗ[ℂ] ℂ) :
    ∃ q : U →ₗ[ℂ] ℂ,
      pbwFiltrationPrevious ℂ g n ≤ LinearMap.ker q ∧
      ∀ v : Fin n → g, q (((List.ofFn v).map ⇑ι).prod) = ∏ i, ell (v i) := by
  classical
  let b := Module.finBasis ℂ g
  let q : U →ₗ[ℂ] ℂ := b.pbwBasis.constr ℂ fun m ↦
    if m.degree = n then (m.toMultiset.map (ell ∘ b)).prod else 0
  have hlow : pbwFiltrationPrevious ℂ g n ≤ LinearMap.ker q := by
    cases n with
    | zero => rw [pbwFiltrationPrevious_zero]; exact bot_le
    | succ r =>
      rw [pbwFiltrationPrevious_succ, ← b.span_image_pbwBasis_eq_pbwFiltration]
      apply Submodule.span_le.mpr
      rintro _ ⟨m, hm, rfl⟩
      have hn : m.degree ≠ r + 1 := Nat.ne_of_lt (Nat.lt_succ_of_le hm)
      apply LinearMap.mem_ker.mpr
      rw [show q (b.pbwBasis m) = _ from Module.Basis.constr_basis _ _ _ _, if_neg hn]
  refine ⟨q, hlow, ?_⟩
  let W : MultilinearMap ℂ (fun _ : Fin n ↦ g) U :=
    (MultilinearMap.mkPiAlgebraFin ℂ n U).compLinearMap (fun _ ↦
      (ι : g →ₗ⁅ℂ⁆ U).toLinearMap)
  let P : MultilinearMap ℂ (fun _ : Fin n ↦ g) ℂ :=
    (MultilinearMap.mkPiAlgebra ℂ (Fin n) ℂ).compLinearMap (fun _ ↦ ell)
  have hW (v : Fin n → g) : W v = ((List.ofFn v).map ⇑ι).prod := by
    simp [W, MultilinearMap.mkPiAlgebraFin_apply, List.map_ofFn, Function.comp_def]
  have hP (v : Fin n → g) : P v = ∏ i, ell (v i) := rfl
  have he : q.compMultilinearMap W = P := by
    apply Module.Basis.ext_multilinear (fun _ ↦ b)
    intro v
    change q (W (b ∘ v)) = P (b ∘ v)
    let m := Multiset.toFinsupp (List.ofFn v : Multiset (Fin (Module.finrank ℂ g)))
    let l := m.toMultiset.sort (· ≤ ·)
    have hm : m.toMultiset = (List.ofFn v : Multiset (Fin (Module.finrank ℂ g))) :=
      Multiset.toFinsupp_toMultiset _
    have hd : m.degree = n := by
      rw [← Finsupp.card_toMultiset_eq_degree, hm, Multiset.coe_card, List.length_ofFn]
    have hp : (List.ofFn v).Perm l := by
      exact Multiset.coe_eq_coe.mp (hm.symm.trans (Multiset.sort_eq _ _).symm)
    have hc := prod_map_ι_sub_prod_map_ι_mem_pbwFiltrationPrevious_of_perm ℂ g (hp.map b)
    have hb : b.pbwBasis m = ((l.map (⇑ι ∘ ⇑b)).prod) := by
      rw [b.pbwBasis_apply, pbwMonomial_def, List.map_map]
    have hdiff : W (b ∘ v) - b.pbwBasis m ∈ pbwFiltrationPrevious ℂ g n := by
      simpa only [hW, hb, List.map_map, List.map_ofFn, List.length_map, List.length_ofFn]
        using hc
    have hval : q (W (b ∘ v)) = q (b.pbwBasis m) := by
      simpa only [LinearMap.mem_ker, map_sub, sub_eq_zero] using hlow hdiff
    rw [hval, hP, show q (b.pbwBasis m) = _ from Module.Basis.constr_basis _ _ _ _, if_pos hd]
    rw [hm, Multiset.map_coe, Multiset.prod_coe, List.map_ofFn, List.prod_ofFn]
    rfl
  intro v
  have h := DFunLike.congr_fun he v
  change q (W v) = P v at h
  rwa [hW, hP] at h

set_option backward.isDefEq.respectTransparency false in
/-- If symmetrization of a homogeneous tensor has lower PBW degree, the
tensor is zero. -/
theorem symmetricPower_eq_zero_of_symmetrization_mem_previous (n : ℕ)
    (S : Sym[ℂ]^n g →ₗ[ℂ] U)
    (hS : ∀ v : Fin n → g, S (SymmetricPower.tprod ℂ v) - ((List.ofFn v).map ⇑ι).prod ∈
      pbwFiltrationPrevious ℂ g n)
    (x : Sym[ℂ]^n g) (hx : S x ∈ pbwFiltrationPrevious ℂ g n) : x = 0 := by
  obtain ⟨A, hA, hsep⟩ := exists_symmetricPower_diagonal_evaluation (V := g) n
  apply hsep (⊤ : Submodule ℤ (Module.Dual ℂ g)) (Module.finBasis ℂ (Module.Dual ℂ g))
     (fun _ ↦ Submodule.mem_top) x
  intro ell _
  obtain ⟨q, hlow, hq⟩ := exists_pbw_degree_evaluation n ell
  have he : q.comp S = A ell := by
    apply LinearMap.ext_on_range (SymmetricPower.span_tprod_eq_top ℂ (Fin n) g)
    intro v
    change q (S (SymmetricPower.tprod ℂ v)) = A ell (SymmetricPower.tprod ℂ v)
    have hv := hlow (hS v)
    simpa only [LinearMap.mem_ker, map_sub, sub_eq_zero, hA, hq] using hv
  rw [← he]
  exact hlow hx

omit [Module.Finite ℂ g] in
/-- Commutation with a Lie generator preserves the preceding PBW step. -/
theorem lie_ι_mem_pbwFiltrationPrevious (n : ℕ) (X : g) {u : U}
    (hu : u ∈ pbwFiltrationPrevious ℂ g n) : ⁅(ι X : U), u⁆ ∈ pbwFiltrationPrevious ℂ g n := by
  cases n with
  | zero =>
    simp only [pbwFiltrationPrevious_zero, Submodule.mem_bot] at hu ⊢
    rw [hu, lie_zero]
  | succ n =>
    simp only [pbwFiltrationPrevious_succ] at hu ⊢
    have hprod (l : List g) : ⁅(ι X : U), (l.map ⇑ι).prod⁆ ∈
        pbwFiltration ℂ g l.length := by
      induction l with
      | nil => simp [LieRing.of_associative_ring_bracket]
      | cons Y l ih =>
        have hmul (v w : U) : ⁅(ι X : U), v * w⁆ = ⁅ι X, v⁆ * w + v * ⁅ι X, w⁆ := by
          simp only [LieRing.of_associative_ring_bracket]
          noncomm_ring
        rw [List.map_cons, List.prod_cons, List.length_cons, hmul, ← LieHom.map_lie]
        exact (pbwFiltration ℂ g _).add_mem
          (by simpa only [add_comm 1] using
            (mul_mem_pbwFiltration ℂ g (ι_mem_pbwFiltration_one ℂ g ⁅X, Y⁆)
              (prod_map_ι_mem_pbwFiltration ℂ g le_rfl)))
          (by simpa only [add_comm 1] using
            (mul_mem_pbwFiltration ℂ g (ι_mem_pbwFiltration_one ℂ g Y) ih))
    let D : U →ₗ[ℂ] U := LieAlgebra.ad ℂ U (ι X)
    have hD : pbwFiltration ℂ g n ≤ (pbwFiltration ℂ g n).comap D :=
      (pbwFiltration_le_iff ℂ g).mpr fun l hl ↦ pbwFiltration_mono ℂ g hl (hprod l)
    exact hD hu

end Langlands.RealCoveringGroups

#print axioms Langlands.RealCoveringGroups.symmetricPower_eq_zero_of_symmetrization_mem_previous
