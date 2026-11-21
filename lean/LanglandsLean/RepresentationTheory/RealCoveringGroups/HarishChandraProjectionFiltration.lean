import LanglandsLean.RepresentationTheory.RealCoveringGroups.OneSidedHarishChandraProjection
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.VecNotation
import TauCeti.Algebra.Lie.UniversalEnveloping.PBW.LeadingTerm


/-!
# The filtration of the opposite Harish–Chandra projection

The triangular enveloping projection preserves the Poincaré–Birkhoff–Witt
filtration. On leading terms it applies the linear Cartan projection in
each factor. Its restriction to the centre is the one-sided opposite
Harish–Chandra projection.

Home node: `unitary_shimura.infinitesimal_character`.
-/

noncomputable section

open LieAlgebra LieModule TauCeti.UniversalEnvelopingAlgebra

namespace Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g]
local notation "U" => UniversalEnvelopingAlgebra ℂ
local notation "ι" => UniversalEnvelopingAlgebra.ι ℂ

/-- The triangular Cartan projection preserves PBW degree and on leading
terms applies the linear Cartan projection to each factor. -/
theorem triangular_enveloping_projection_filtration
    (p h n : LieSubalgebra ℂ g)
    (q : U g →ₗ[ℂ] U h) (π : g →ₗ[ℂ] h)
    (hdec : ∀ x : g, ∃ (a : p) (b : h) (c : n), x = (a : g) + (b : g) + (c : g))
    (hq : ∀ u, q (TauCeti.UniversalEnvelopingAlgebra.map ℂ h.incl u) = u)
    (hqP : ∀ (X : p) v, q (ι (X : g) * v) = 0)
    (hqN : ∀ (X : n) v, q (v * ι (X : g)) = 0)
    (hπP : ∀ X : p, π (X : g) = 0) (hπH : ∀ X : h, π (X : g) = X)
    (hπN : ∀ X : n, π (X : g) = 0) (k : ℕ) :
    pbwFiltration ℂ g k ≤ (pbwFiltration ℂ h k).comap q ∧
      ∀ v : Fin k → g,
        q (((List.ofFn v).map ⇑ι).prod) -
          ((List.ofFn v).map fun X ↦ ι (π X)).prod ∈ pbwFiltrationPrevious ℂ h k := by
  classical
  induction k using Nat.strong_induction_on with
  | h k ih =>
    have hlower : pbwFiltrationPrevious ℂ g k ≤ (pbwFiltrationPrevious ℂ h k).comap q := by
      cases k with
      | zero => simp
      | succ k => simpa only [pbwFiltrationPrevious_succ] using (ih k (Nat.lt_succ_self k)).1
    let W : MultilinearMap ℂ (fun _ : Fin k ↦ g) (U g) :=
      (MultilinearMap.mkPiAlgebraFin ℂ k (U g)).compLinearMap
        (fun _ ↦ (ι : g →ₗ⁅ℂ⁆ U g).toLinearMap)
    let C : MultilinearMap ℂ (fun _ : Fin k ↦ g) (U h) :=
      (MultilinearMap.mkPiAlgebraFin ℂ k (U h)).compLinearMap
        (fun _ ↦ (ι : h →ₗ⁅ℂ⁆ U h).toLinearMap.comp π)
    let D := q.compMultilinearMap W - C
    have hW (v : Fin k → g) : W v = ((List.ofFn v).map ⇑ι).prod := by
      simp [W, MultilinearMap.mkPiAlgebraFin_apply, List.map_ofFn, Function.comp_def]
    have hC (v : Fin k → g) : C v = ((List.ofFn v).map fun X ↦ ι (π X)).prod := by
      simp [C, MultilinearMap.mkPiAlgebraFin_apply, List.map_ofFn, Function.comp_def]
    have hD (v : Fin k → g) : D v = q (((List.ofFn v).map ⇑ι).prod) - C v := by
      simp [D, hW]
    have hsplit (v : Fin k → g) (hv : ∀ i, v i ∈ p ∨ v i ∈ h ∨ v i ∈ n) :
        D v ∈ pbwFiltrationPrevious ℂ h k := by
      have hbad (i : Fin k) (hi : π (v i) = 0) (l : List g)
          (hp : (List.ofFn v).Perm l) (hz : q ((l.map ⇑ι).prod) = 0) :
          D v ∈ pbwFiltrationPrevious ℂ h k := by
        have hCv : C v = 0 := (MultilinearMap.mkPiAlgebraFin ℂ k (U h)).map_coord_zero i
          (show ι (π (v i)) = 0 by rw [hi, map_zero])
        have he := prod_map_ι_sub_prod_map_ι_mem_pbwFiltrationPrevious_of_perm ℂ g hp
        rw [List.length_ofFn] at he
        have he' := hlower he
        change q (((List.ofFn v).map ⇑ι).prod - (l.map ⇑ι).prod) ∈
          pbwFiltrationPrevious ℂ h k at he'
        simpa only [map_sub, hz, hD, hCv] using he'
      by_cases hp : ∃ i, v i ∈ p
      · obtain ⟨i, hi⟩ := hp
        have hm : v i ∈ List.ofFn v := List.mem_ofFn.mpr ⟨i, rfl⟩
        refine hbad i (hπP ⟨v i, hi⟩) _ (List.perm_cons_erase hm) ?_
        simpa only [List.map_cons, List.prod_cons] using
          hqP ⟨v i, hi⟩ ((((List.ofFn v).erase (v i)).map ⇑ι).prod)
      by_cases hn : ∃ i, v i ∈ n
      · obtain ⟨i, hi⟩ := hn
        have hm : v i ∈ List.ofFn v := List.mem_ofFn.mpr ⟨i, rfl⟩
        have he : (List.ofFn v).Perm ((List.ofFn v).erase (v i) ++ [v i]) :=
          (List.perm_cons_erase hm).trans
            (List.perm_append_comm (l₁ := [v i]) (l₂ := (List.ofFn v).erase (v i)))
        refine hbad i (hπN ⟨v i, hi⟩) _ he ?_
        simpa only [List.map_append, List.prod_append, List.map_cons, List.map_nil,
          List.prod_cons, List.prod_nil, mul_one] using
          hqN ⟨v i, hi⟩ ((((List.ofFn v).erase (v i)).map ⇑ι).prod)
      have hc (i : Fin k) : v i ∈ h :=
        (hv i).resolve_left (fun hi ↦ hp ⟨i, hi⟩) |>.resolve_right (fun hi ↦ hn ⟨i, hi⟩)
      have hm : TauCeti.UniversalEnvelopingAlgebra.map ℂ h.incl (C v) =
          ((List.ofFn v).map ⇑ι).prod := by
        rw [hC, map_list_prod, List.map_map]
        congr 1
        apply List.map_congr_left
        intro X hX
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hX
        rw [Function.comp_apply, TauCeti.UniversalEnvelopingAlgebra.map_ι]
        exact congrArg (fun y : h ↦ ι (y : g)) (hπH ⟨v i, hc i⟩)
      rw [hD, ← hm, hq, sub_self]
      exact Submodule.zero_mem _
    have hword (v : Fin k → g) : D v ∈ pbwFiltrationPrevious ℂ h k := by
      choose a b c hv using fun i : Fin k ↦ hdec (v i)
      let V (i : Fin k) : Fin 3 → g := ![(a i : g), (b i : g), (c i : g)]
      have hv' : (fun i ↦ ∑ j : Fin 3, V i j) = v := by
        funext i
        rw [hv i]
        simp [V, Fin.sum_univ_succ, add_assoc]
      rw [← hv', D.map_sum]
      apply Submodule.sum_mem
      intro j _
      apply hsplit
      intro i
      have hm (t : Fin 3) : V i t ∈ p ∨ V i t ∈ h ∨ V i t ∈ n := by
        fin_cases t <;> simp [V]
      exact hm (j i)
    have hlead (v : Fin k → g) : q (((List.ofFn v).map ⇑ι).prod) -
        ((List.ofFn v).map fun X ↦ ι (π X)).prod ∈ pbwFiltrationPrevious ℂ h k := by
      simpa only [hD, hC] using hword v
    refine ⟨(pbwFiltration_le_iff ℂ g).mpr ?_, hlead⟩
    intro l hl
    let v : Fin l.length → g := fun i ↦ l[i.val]
    by_cases he : l.length = k
    · subst k
      have hc : ((List.ofFn v).map fun X ↦ ι (π X)).prod ∈ pbwFiltration ℂ h l.length := by
        simpa only [List.map_ofFn, Function.comp_def] using
          (prod_map_ι_mem_pbwFiltration ℂ h (l := List.ofFn (π ∘ v)) (by simp))
      have hm := (pbwFiltration ℂ h l.length).add_mem
        (pbwFiltrationPrevious_le ℂ h l.length (hlead v)) hc
      change q ((l.map ⇑ι).prod) ∈ pbwFiltration ℂ h l.length
      simpa only [sub_add_cancel, v, List.ofFn_getElem] using hm
    · have hu := (ih l.length (lt_of_le_of_ne hl he)).1
        (prod_map_ι_mem_pbwFiltration ℂ g (l := l) le_rfl)
      exact pbwFiltration_mono ℂ h hl hu


/-- The actual opposite Harish–Chandra projection is the restriction of
a filtered linear projection with the prescribed leading Cartan term. -/
theorem opposite_harishChandra_projection_filtration
    [FiniteDimensional ℂ g] [IsKilling ℂ g]
    (h : LieSubalgebra ℂ g) [h.IsCartanSubalgebra] (H : h)
    (hreg : ∀ α : h.root, (α.1 H).re ≠ 0)
    (pHC : Subalgebra.center ℂ (U g) →ₐ[ℂ] U h)
    (hpHC : ∀ z : Subalgebra.center ℂ (U g),
      (z : U g) - TauCeti.UniversalEnvelopingAlgebra.map ℂ h.incl (pHC z) ∈
        Submodule.span ℂ {u : U g | ∃ (X : positiveRootSubalgebra h H) (v : U g),
          u = ι (X : g) * v}) :
    let p := positiveRootSubalgebra h H
    let n := positiveRootSubalgebra h (-H)
    ∃ (π : g →ₗ[ℂ] h) (q : U g →ₗ[ℂ] U h),
      (∀ X : p, π (X : g) = 0) ∧ (∀ X : h, π (X : g) = X) ∧ (∀ X : n, π (X : g) = 0) ∧
      (∀ z : Subalgebra.center ℂ (U g), q z = pHC z) ∧
      ∀ k : ℕ, pbwFiltration ℂ g k ≤ (pbwFiltration ℂ h k).comap q ∧
        ∀ v : Fin k → g,
          q (((List.ofFn v).map ⇑ι).prod) -
            ((List.ofFn v).map fun X ↦ ι (π X)).prod ∈ pbwFiltrationPrevious ℂ h k := by
  intro p n
  have hreg' : ∀ a : Module.Dual ℂ h, rootSpace h (a : h → ℂ) ≠ ⊥ →
      (a H).re = 0 → a = 0 := by
    intro a ha he
    by_contra hanz
    let α : Weight ℂ h g := ⟨a, ha⟩
    have hα : α.IsNonZero := fun hz ↦ hanz (DFunLike.coe_injective hz)
    let β : h.root := ⟨α, by simpa [LieSubalgebra.root] using hα⟩
    exact (hreg β) he
  have htri : IsCompl p.toSubmodule (h.toSubmodule ⊔ n.toSubmodule) :=
    isCompl_positive_cartan_sup_negative_rootSubalgebra h H hreg'
  have hhn : Disjoint h.toSubmodule n.toSubmodule :=
    disjoint_cartan_positive_rootSubalgebra h (-H)
  have hnormal : ∀ (Y : h) (X : n), ⁅(Y : g), (X : g)⁆ ∈ n := by
    intro Y X
    let S := ⨆ a : Module.Dual ℂ h, ⨆ (_ : 0 < (a (-H)).re), rootSpace h (a : h → ℂ)
    change ⁅Y, (X : g)⁆ ∈ S
    exact S.lie_mem X.property
  have hdec (x : g) : ∃ (a : p) (b : h) (c : n), x = (a : g) + (b : g) + (c : g) := by
    have hx : x ∈ p.toSubmodule ⊔ (h.toSubmodule ⊔ n.toSubmodule) :=
      htri.sup_eq_top.symm ▸ Submodule.mem_top
    obtain ⟨a, ha, y, hy, rfl⟩ := Submodule.mem_sup.mp hx
    obtain ⟨b, hb, c, hc, rfl⟩ := Submodule.mem_sup.mp hy
    exact ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩, (add_assoc a b c).symm⟩
  have hd : Disjoint h.toSubmodule (p.toSubmodule ⊔ n.toSubmodule) := by
    apply Submodule.disjoint_def.mpr
    intro x hx hy
    obtain ⟨a, ha, c, hc, hac⟩ := Submodule.mem_sup.mp hy
    have ha' : a ∈ h.toSubmodule ⊔ n.toSubmodule := by
      rw [← add_sub_cancel_right a c, hac]
      exact (h.toSubmodule ⊔ n.toSubmodule).sub_mem
        (Submodule.mem_sup_left hx) (Submodule.mem_sup_right hc)
    have ha0 := Submodule.disjoint_def.mp htri.disjoint a ha ha'
    have hcx : c = x := by simpa only [ha0, zero_add] using hac
    exact Submodule.disjoint_def.mp hhn x hx (hcx ▸ hc)
  have hs : h.toSubmodule ⊔ (p.toSubmodule ⊔ n.toSubmodule) = ⊤ := by
    rw [← sup_assoc, sup_comm h.toSubmodule p.toSubmodule, sup_assoc, htri.sup_eq_top]
  have hcompl : IsCompl h.toSubmodule (p.toSubmodule ⊔ n.toSubmodule) :=
    ⟨hd, codisjoint_iff.mpr hs⟩
  let π : g →ₗ[ℂ] h := h.toSubmodule.projectionOnto (p.toSubmodule ⊔ n.toSubmodule) hcompl
  have hπP (X : p) : π (X : g) = 0 :=
    Submodule.projectionOnto_apply_of_mem_right hcompl (Submodule.mem_sup_left X.property)
  have hπH (X : h) : π (X : g) = X := Submodule.projectionOnto_apply_left hcompl X
  have hπN (X : n) : π (X : g) = 0 :=
    Submodule.projectionOnto_apply_of_mem_right hcompl (Submodule.mem_sup_right X.property)
  obtain ⟨q, hq, hqP, hqN⟩ := exists_triangular_enveloping_projection p h n htri hhn hnormal
  refine ⟨π, q, hπP, hπH, hπN, ?_, fun k ↦
    triangular_enveloping_projection_filtration p h n q π hdec hq hqP hqN hπP hπH hπN k⟩
  intro z
  have hker : Submodule.span ℂ {u : U g | ∃ (X : p) (v : U g), u = ι (X : g) * v} ≤
      LinearMap.ker q := by
    apply Submodule.span_le.mpr
    rintro _ ⟨X, v, rfl⟩
    exact LinearMap.mem_ker.mpr (hqP X v)
  have hz := LinearMap.mem_ker.mp (hker (hpHC z))
  rw [map_sub, hq, sub_eq_zero] at hz
  exact hz

end Langlands.RealCoveringGroups
