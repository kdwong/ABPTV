import Mathlib.LinearAlgebra.TensorPower.Symmetric
import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.NoncommRing
import TauCeti.Algebra.Lie.UniversalEnveloping.PBW.LeadingTerm


/-!
# Symmetrization of homogeneous symmetric tensors

The permutation average gives a linear map to the universal enveloping
algebra with the prescribed leading Poincaré–Birkhoff–Witt term.
It intertwines the adjoint derivations and takes their common kernel
to the centre.

Home node: `unitary_shimura.infinitesimal_character`.
-/

noncomputable section

open scoped TensorProduct
open TauCeti.UniversalEnvelopingAlgebra

namespace Langlands.RealCoveringGroups

/-- A symmetric multilinear map has a unique linear factorization through
the symmetric tensor power.

Blueprint: unitary_shimura.distinguished_factor
-/
theorem existsUnique_symmetricPower_lift
    {I : Type} {M V : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup V] [Module ℂ V]
    (f : MultilinearMap ℂ (fun _ : I ↦ M) V)
    (hf : ∀ (e : Equiv.Perm I) (v : I → M), f (v ∘ e) = f v) :
    ∃! L : Sym[ℂ] I M →ₗ[ℂ] V, ∀ v, L (SymmetricPower.tprod ℂ v) = f v := by
  let L := PiTensorProduct.lift f
  let C := addConGen (SymmetricPower.Rel ℂ I M)
  have hC : C ≤ AddCon.ker L.toAddMonoidHom := by
    apply AddCon.addConGen_le.mpr
    intro x y hxy
    cases hxy with
    | perm e v =>
        change L (PiTensorProduct.tprod ℂ v) =
          L (PiTensorProduct.tprod ℂ (v ∘ e))
        simpa only [L, PiTensorProduct.lift.tprod] using (hf e v).symm
  let T : Sym[ℂ] I M →ₗ[ℂ] V :=
    { __ := C.lift L.toAddMonoidHom hC
      map_smul' := by
        intro r y
        obtain ⟨x, rfl⟩ := LinearMap.range_eq_top.mp (SymmetricPower.range_mk ℂ I M) y
        rw [← (SymmetricPower.mk ℂ I M).map_smul]
        exact L.map_smul r x }
  have hT (v : I → M) : T (SymmetricPower.tprod ℂ v) = f v :=
    PiTensorProduct.lift.tprod v
  refine ⟨T, hT, ?_⟩
  intro T' hT'
  apply LinearMap.ext_on_range (SymmetricPower.span_tprod_eq_top ℂ I M)
  intro v
  rw [hT', hT]

attribute [local instance 100] LieRing.ofAssociativeRing

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g]

local notation "U" => UniversalEnvelopingAlgebra ℂ g
local notation "ι" => UniversalEnvelopingAlgebra.ι ℂ

/-- Symmetrization of a homogeneous symmetric tensor gives an enveloping
element of the indicated filtration degree with the prescribed leading term. -/
theorem exists_enveloping_symmetrization (n : ℕ) :
    let word (v : Fin n → g) := ((List.ofFn v).map ⇑ι).prod
    ∃ S : Sym[ℂ]^n g →ₗ[ℂ] U,
      (∀ v : Fin n → g, S (SymmetricPower.tprod ℂ v) =
        (n.factorial : ℂ)⁻¹ • ∑ e : Equiv.Perm (Fin n), word (v ∘ e)) ∧
      (∀ x, S x ∈ pbwFiltration ℂ g n) ∧
      ∀ v : Fin n → g,
        S (SymmetricPower.tprod ℂ v) - word v ∈ pbwFiltrationPrevious ℂ g n := by
  classical
  intro word
  let W : MultilinearMap ℂ (fun _ : Fin n ↦ g) U :=
    (MultilinearMap.mkPiAlgebraFin ℂ n U).compLinearMap (fun _ ↦ (ι : g →ₗ⁅ℂ⁆ U).toLinearMap)
  have hW (v : Fin n → g) : W v = word v := by
    simp [W, word, MultilinearMap.mkPiAlgebraFin_apply, List.map_ofFn, Function.comp_def]
  let c : ℂ := (n.factorial : ℂ)⁻¹
  let A : MultilinearMap ℂ (fun _ : Fin n ↦ g) U :=
    c • ∑ e : Equiv.Perm (Fin n), W.domDomCongr e
  have hA (v : Fin n → g) : A v = c • ∑ e : Equiv.Perm (Fin n), word (v ∘ e) := by
    simp only [A, smul_apply, sum_apply,
      MultilinearMap.domDomCongr_apply, Function.comp_def, hW]
  have hperm (e : Equiv.Perm (Fin n)) (v : Fin n → g) : A (v ∘ e) = A v := by
    rw [hA, hA]
    congr 1
    apply Fintype.sum_equiv (Equiv.mulLeft e)
    intro p
    rfl
  obtain ⟨S, hS, _⟩ := existsUnique_symmetricPower_lift A hperm
  have hS' (v : Fin n → g) : S (SymmetricPower.tprod ℂ v) =
      c • ∑ e : Equiv.Perm (Fin n), word (v ∘ e) := (hS v).trans (hA v)
  have hword (v : Fin n → g) : word v ∈ pbwFiltration ℂ g n :=
    prod_map_ι_mem_pbwFiltration ℂ g (by simp)
  have hlow (v : Fin n → g) :
      S (SymmetricPower.tprod ℂ v) - word v ∈ pbwFiltrationPrevious ℂ g n := by
    have hdiff (e : Equiv.Perm (Fin n)) :
        word (v ∘ e) - word v ∈ pbwFiltrationPrevious ℂ g n := by
      simpa only [word, List.length_ofFn] using
        prod_map_ι_sub_prod_map_ι_mem_pbwFiltrationPrevious_of_perm ℂ g (e.ofFn_comp_perm v)
    have hc : c * (Fintype.card (Equiv.Perm (Fin n)) : ℂ) = 1 := by
      rw [Fintype.card_perm, Fintype.card_fin]
      exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))
    have hsum := (pbwFiltrationPrevious ℂ g n).smul_mem c
      ((pbwFiltrationPrevious ℂ g n).sum_mem (t := Finset.univ) (fun e _ ↦ hdiff e))
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, smul_sub,
      ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, hc, one_smul] at hsum
    rwa [hS']
  refine ⟨S, hS', ?_, hlow⟩
  have hspan : (⊤ : Submodule ℂ (Sym[ℂ]^n g)) ≤ (pbwFiltration ℂ g n).comap S := by
    rw [← SymmetricPower.span_tprod_eq_top ℂ (Fin n) g]
    apply Submodule.span_le.mpr
    rintro _ ⟨v, rfl⟩
    change S (SymmetricPower.tprod ℂ v) ∈ pbwFiltration ℂ g n
    have h := (pbwFiltration ℂ g n).add_mem (pbwFiltrationPrevious_le ℂ g n (hlow v)) (hword v)
    simpa only [sub_add_cancel] using h
  exact fun x ↦ hspan (Submodule.mem_top (x := x))


private theorem update_comp_perm {I : Type*} [DecidableEq I] {M : Type*}
    (v : I → M) (e : Equiv.Perm I) (i : I) (y : M) :
    Function.update (v ∘ e) i y = Function.update v (e i) y ∘ e := by
  funext j
  by_cases h : j = i
  · subst j
    simp
  · simp [Function.update_of_ne h, Function.update_of_ne (e.injective.ne h)]

/-- Apply an endomorphism in each factor in turn and sum the resulting
symmetric tensors. -/
theorem exists_symmetricPower_factor_sum {M : Type*} [AddCommGroup M] [Module ℂ M]
    (d : M →ₗ[ℂ] M) (n : ℕ) :
    ∃ D : Sym[ℂ]^n M →ₗ[ℂ] Sym[ℂ]^n M, ∀ v : Fin n → M,
      D (SymmetricPower.tprod ℂ v) =
        ∑ i : Fin n, SymmetricPower.tprod ℂ (Function.update v i (d (v i))) := by
  classical
  let A : MultilinearMap ℂ (fun _ : Fin n ↦ M) (Sym[ℂ]^n M) :=
    ∑ i : Fin n, (SymmetricPower.tprod ℂ).compLinearMap
      (fun j ↦ if j = i then d else LinearMap.id)
  have hA (v : Fin n → M) : A v =
      ∑ i : Fin n, SymmetricPower.tprod ℂ (Function.update v i (d (v i))) := by
    simp only [A, sum_apply, MultilinearMap.compLinearMap_apply]
    apply Finset.sum_congr rfl
    intro i _
    congr 1
    funext j
    by_cases h : j = i
    · subst j
      simp
    · simp [h]
  have hperm (e : Equiv.Perm (Fin n)) (v : Fin n → M) : A (v ∘ e) = A v := by
    rw [hA, hA]
    apply Fintype.sum_equiv e
    intro i
    rw [Function.comp_apply, update_comp_perm]
    exact SymmetricPower.tprod_equiv e _
  obtain ⟨D, hD, _⟩ := existsUnique_symmetricPower_lift A hperm
  exact ⟨D, fun v ↦ (hD v).trans (hA v)⟩

private theorem lie_enveloping_word (X : g) (n : ℕ) (v : Fin n → g) :
    ⁅(ι X : U), ((List.ofFn v).map ⇑ι).prod⁆ =
      ∑ i : Fin n, ((List.ofFn (Function.update v i ⁅X, v i⁆)).map ⇑ι).prod := by
  induction n with
  | zero => simp [LieRing.of_associative_ring_bracket]
  | succ n ih =>
      have hmul (a b : U) : ⁅(ι X : U), a * b⁆ = ⁅ι X, a⁆ * b + a * ⁅ι X, b⁆ := by
        simp only [LieRing.of_associative_ring_bracket]
        noncomm_ring
      have hzero : (fun j : Fin n ↦ Function.update v 0 ⁅X, v 0⁆ j.succ) = (fun j ↦ v j.succ) := by
        funext j
        simp
      have hhead (i : Fin n) : Function.update v i.succ ⁅X, v i.succ⁆ 0 = v 0 :=
        Function.update_of_ne (Fin.succ_ne_zero i).symm _ _
      have htail (i : Fin n) : (fun j : Fin n ↦ Function.update v i.succ ⁅X, v i.succ⁆ j.succ) =
          Function.update (fun j : Fin n ↦ v j.succ) i ⁅X, v i.succ⁆ := by
        funext j
        by_cases h : j = i
        · subst j
          simp
        · simp [Function.update_of_ne h, Function.update_of_ne (Fin.succ_injective n |>.ne h)]
      simp only [List.ofFn_succ, List.map_cons, List.prod_cons, Fin.sum_univ_succ, hmul,
        ← LieHom.map_lie, Function.update_self, hzero, hhead, htail]
      rw [ih (fun j : Fin n ↦ v j.succ), Finset.mul_sum]

/-- Symmetrization intertwines the adjoint action on a symmetric power and
the commutator action on the enveloping algebra. -/
theorem enveloping_symmetrization_comp_ad (n : ℕ) (X : g)
    (S : Sym[ℂ]^n g →ₗ[ℂ] U) (D : Sym[ℂ]^n g →ₗ[ℂ] Sym[ℂ]^n g)
    (hS : ∀ v : Fin n → g, S (SymmetricPower.tprod ℂ v) =
      (n.factorial : ℂ)⁻¹ • ∑ e : Equiv.Perm (Fin n), ((List.ofFn (v ∘ e)).map ⇑ι).prod)
    (hD : ∀ v : Fin n → g, D (SymmetricPower.tprod ℂ v) =
      ∑ i : Fin n, SymmetricPower.tprod ℂ (Function.update v i ⁅X, v i⁆)) :
    (LieAlgebra.ad ℂ U (ι X)).comp S = S.comp D := by
  apply LinearMap.ext_on_range (SymmetricPower.span_tprod_eq_top ℂ (Fin n) g)
  intro v
  simp only [LinearMap.comp_apply, hS, hD, map_sum, map_smul, LieAlgebra.ad_apply,
    lie_enveloping_word]
  rw [← Finset.smul_sum]
  conv_rhs => rw [Finset.sum_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro e _
  apply Fintype.sum_equiv e
  intro i
  rw [Function.comp_apply, update_comp_perm]

/-- A homogeneous symmetric tensor annihilated by the adjoint action
symmetrizes to a central enveloping element. -/
theorem enveloping_symmetrization_mem_center (n : ℕ) (x : Sym[ℂ]^n g)
    (S : Sym[ℂ]^n g →ₗ[ℂ] U)
    (hS : ∀ v : Fin n → g, S (SymmetricPower.tprod ℂ v) =
      (n.factorial : ℂ)⁻¹ • ∑ e : Equiv.Perm (Fin n), ((List.ofFn (v ∘ e)).map ⇑ι).prod)
    (hx : ∀ X : g, ∃ D : Sym[ℂ]^n g →ₗ[ℂ] Sym[ℂ]^n g,
      (∀ v : Fin n → g, D (SymmetricPower.tprod ℂ v) =
        ∑ i : Fin n, SymmetricPower.tprod ℂ (Function.update v i ⁅X, v i⁆)) ∧ D x = 0) :
    S x ∈ Subalgebra.center ℂ U := by
  rw [mem_center_iff_forall_lie_ι]
  intro X
  obtain ⟨D, hD, hDx⟩ := hx X
  have h := LinearMap.congr_fun (enveloping_symmetrization_comp_ad n X S D hS hD) x
  simp only [LinearMap.comp_apply, LieAlgebra.ad_apply, hDx, map_zero] at h
  rw [← lie_skew, h, neg_zero]


/-- A linear map induces the usual map on each homogeneous symmetric power. -/
theorem existsUnique_symmetricPower_map
    {M N : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
    (f : M →ₗ[ℂ] N) (n : ℕ) :
    ∃! F : Sym[ℂ]^n M →ₗ[ℂ] Sym[ℂ]^n N, ∀ v : Fin n → M,
      F (SymmetricPower.tprod ℂ v) = SymmetricPower.tprod ℂ (f ∘ v) := by
  let A : MultilinearMap ℂ (fun _ : Fin n ↦ M) (Sym[ℂ]^n N) :=
    (SymmetricPower.tprod ℂ).compLinearMap (fun _ ↦ f)
  have hA (e : Equiv.Perm (Fin n)) (v : Fin n → M) : A (v ∘ e) = A v := by
    exact SymmetricPower.tprod_equiv e (f ∘ v)
  exact existsUnique_symmetricPower_lift A hA

/-- The comparison of leading Cartan terms on words extends to the whole
homogeneous symmetric power. -/
theorem enveloping_symmetrization_cartan_projection_sub_mem_previous
    {h : Type*} [LieRing h] [LieAlgebra ℂ h]
    (n : ℕ) (q : U →ₗ[ℂ] UniversalEnvelopingAlgebra ℂ h) (π : g →ₗ[ℂ] h)
    (S : Sym[ℂ]^n g →ₗ[ℂ] U) (T : Sym[ℂ]^n h →ₗ[ℂ] UniversalEnvelopingAlgebra ℂ h)
    (F : Sym[ℂ]^n g →ₗ[ℂ] Sym[ℂ]^n h)
    (hF : ∀ v : Fin n → g, F (SymmetricPower.tprod ℂ v) = SymmetricPower.tprod ℂ (π ∘ v))
    (hq : pbwFiltrationPrevious ℂ g n ≤ (pbwFiltrationPrevious ℂ h n).comap q)
    (hlead : ∀ v : Fin n → g,
      q (((List.ofFn v).map ⇑ι).prod) - ((List.ofFn v).map fun X ↦ ι (π X)).prod ∈
        pbwFiltrationPrevious ℂ h n)
    (hS : ∀ v : Fin n → g,
      S (SymmetricPower.tprod ℂ v) - ((List.ofFn v).map ⇑ι).prod ∈
        pbwFiltrationPrevious ℂ g n)
    (hT : ∀ v : Fin n → h,
      T (SymmetricPower.tprod ℂ v) - ((List.ofFn v).map ⇑ι).prod ∈
        pbwFiltrationPrevious ℂ h n) :
    ∀ a, q (S a) - T (F a) ∈ pbwFiltrationPrevious ℂ h n := by
  let D := q.comp S - T.comp F
  have hspan : (⊤ : Submodule ℂ (Sym[ℂ]^n g)) ≤
      (pbwFiltrationPrevious ℂ h n).comap D := by
    rw [← SymmetricPower.span_tprod_eq_top ℂ (Fin n) g]
    apply Submodule.span_le.mpr
    rintro _ ⟨v, rfl⟩
    change q (S (SymmetricPower.tprod ℂ v)) - T (F (SymmetricPower.tprod ℂ v)) ∈
      pbwFiltrationPrevious ℂ h n
    rw [hF]
    let x := ((List.ofFn v).map ⇑ι).prod
    let y := ((List.ofFn v).map fun X ↦ ι (π X)).prod
    have h₁ : q (S (SymmetricPower.tprod ℂ v)) - q x ∈ pbwFiltrationPrevious ℂ h n := by
      have hm := hq (hS v)
      change q (S (SymmetricPower.tprod ℂ v) - x) ∈ pbwFiltrationPrevious ℂ h n at hm
      rwa [map_sub] at hm
    have h₂ : q x - y ∈ pbwFiltrationPrevious ℂ h n := hlead v
    have h₃ : T (SymmetricPower.tprod ℂ (π ∘ v)) - y ∈ pbwFiltrationPrevious ℂ h n := by
      simpa only [y, List.map_ofFn, Function.comp_def] using hT (π ∘ v)
    have hm := (pbwFiltrationPrevious ℂ h n).sub_mem
      ((pbwFiltrationPrevious ℂ h n).add_mem h₁ h₂) h₃
    convert hm using 1
    abel
  exact fun a ↦ hspan (Submodule.mem_top (x := a))


/-- Every class in a PBW filtration step modulo the preceding step has
a homogeneous symmetric tensor representative under symmetrization. -/
theorem exists_enveloping_symmetrization_eq_mod_previous
    (n : ℕ) (S : Sym[ℂ]^n g →ₗ[ℂ] U)
    (hS : ∀ v : Fin n → g,
      S (SymmetricPower.tprod ℂ v) - ((List.ofFn v).map ⇑ι).prod ∈
        pbwFiltrationPrevious ℂ g n)
    (u : U) (hu : u ∈ pbwFiltration ℂ g n) :
    ∃ a, u - S a ∈ pbwFiltrationPrevious ℂ g n := by
  have hspan : pbwFiltration ℂ g n ≤ LinearMap.range S ⊔ pbwFiltrationPrevious ℂ g n := by
    apply (pbwFiltration_le_iff ℂ g).mpr
    intro l hl
    by_cases he : l.length = n
    · subst n
      let v : Fin l.length → g := fun i ↦ l[i.val]
      have hv : S (SymmetricPower.tprod ℂ v) - (l.map ⇑ι).prod ∈
          pbwFiltrationPrevious ℂ g l.length := by
        simpa only [v, List.ofFn_getElem] using hS v
      apply Submodule.mem_sup.mpr
      refine ⟨S (SymmetricPower.tprod ℂ v), ⟨_, rfl⟩,
        (l.map ⇑ι).prod - S (SymmetricPower.tprod ℂ v), ?_, ?_⟩
      · simpa only [neg_sub] using (pbwFiltrationPrevious ℂ g l.length).neg_mem hv
      · abel
    · apply Submodule.mem_sup_right
      cases n with
      | zero => exact (he (Nat.le_zero.mp hl)).elim
      | succ n =>
          rw [pbwFiltrationPrevious_succ]
          exact prod_map_ι_mem_pbwFiltration ℂ g (Nat.le_of_lt_succ (lt_of_le_of_ne hl he))
  obtain ⟨s, ⟨a, rfl⟩, y, hy, he⟩ := Submodule.mem_sup.mp (hspan hu)
  refine ⟨a, ?_⟩
  rw [← he, add_comm, add_sub_cancel_right]
  exact hy

end Langlands.RealCoveringGroups

