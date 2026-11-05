import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Topology.CWComplex.Classical.Finite
import Mathlib.Topology.Homotopy.Lifting

/-! # Sections of coverings over CW complexes -/

noncomputable section

open Metric Set Topology

namespace Langlands.RealCoveringGroups

set_option quotPrecheck false

variable {X E : Type*} [TopologicalSpace X] [T2Space X] [TopologicalSpace E]
  [CWComplex (univ : Set X)] {p : E → X}

local notation "CX" => (univ : Set X)
local notation "S" n:arg => (CWComplex.skeletonLT CX (n : ℕ∞) : Set X)
local notation "D" n:arg => ↥(closedBall (0 : Fin n → ℝ) 1)
local notation "F" n:arg => ↥(sphere (0 : Fin n → ℝ) 1)

private theorem lift_characteristic_disk (hp : IsCoveringMap p)
    {n : ℕ} (hn : 2 ≤ n) (i : RelCWComplex.cell CX n)
    (s : X → E) (hs : ContinuousOn s (S n)) (hs' : EqOn (p ∘ s) id (S n)) :
    let c := RelCWComplex.map n i
    ∃ g : C(D n, E), (∀ u : D n, p (g u) = c u.val) ∧
      ∀ u : F n, g ⟨u.val, sphere_subset_closedBall u.property⟩ = s (c u.val) := by
  let c := RelCWComplex.map n i
  let cD : C(D n, X) := ⟨fun u ↦ c u.val, (RelCWComplex.continuousOn n i).domRestrict⟩
  have hbd : MapsTo c (sphere (0 : Fin n → ℝ) 1) (S n) :=
    fun u hu ↦ CWComplex.cellFrontier_subset_skeletonLT n i ⟨u, hu, rfl⟩
  have hrank : 1 < Module.rank ℝ (Fin n → ℝ) := by
    rw [rank_fin_fun]
    exact_mod_cast (show 1 < n by omega)
  have hconn : IsPathConnected (sphere (0 : Fin n → ℝ) 1) :=
    isPathConnected_sphere hrank _ zero_le_one
  obtain ⟨v, hv⟩ := hconn.nonempty
  let vD : D n := ⟨v, sphere_subset_closedBall hv⟩
  let : ContractibleSpace (D n) := (convex_closedBall (0 : Fin n → ℝ) 1).contractibleSpace
    ⟨vD.val, vD.property⟩
  let : LocallyPathConnectedSpace (D n) :=
    (convex_closedBall (0 : Fin n → ℝ) 1).locallyPathConnectedSpace
  obtain ⟨g, ⟨hg₀, hg⟩, _⟩ := hp.existsUnique_continuousMap_lifts cD vD (s (c v)) (hs' (hbd hv))
  have hg' (u : D n) : p (g u) = c u.val := congrFun hg u
  let inc : F n → D n := fun u ↦ ⟨u.val, sphere_subset_closedBall u.property⟩
  have hinc : Continuous inc := continuous_subtype_val.subtype_mk _
  have hsc : Continuous (fun u : F n ↦ s (c u.val)) :=
    (hs.comp ((RelCWComplex.continuousOn n i).mono sphere_subset_closedBall) hbd).domRestrict
  let : PreconnectedSpace (F n) :=
    isPreconnected_iff_preconnectedSpace.mp hconn.isConnected.isPreconnected
  have heq : g ∘ inc = fun u : F n ↦ s (c u.val) := by
    apply hp.eq_of_comp_eq (g.continuous.comp hinc) hsc _ ⟨v, hv⟩ hg₀
    funext u
    exact (hg' (inc u)).trans (hs' (hbd u.property)).symm
  exact ⟨g, hg', congrFun heq⟩

private theorem extend_section_across_cells {n : ℕ} (s : X → E)
    (hs : ContinuousOn s (S n)) (hs' : EqOn (p ∘ s) id (S n))
    (hlifts : ∀ i : RelCWComplex.cell CX n, let c := RelCWComplex.map n i
      ∃ g : C(D n, E), (∀ u : D n, p (g u) = c u.val) ∧
        ∀ u : F n, g ⟨u.val, sphere_subset_closedBall u.property⟩ = s (c u.val)) :
    ∃ t : X → E, ContinuousOn t (S (n + 1)) ∧ EqOn (p ∘ t) id (S (n + 1)) := by
  classical
  choose g hg hbd using hlifts
  let c := fun i : RelCWComplex.cell CX n ↦ RelCWComplex.map n i
  have hinv (i : RelCWComplex.cell CX n) {x : X} (hx : x ∈ CWComplex.openCell n i) :
      (c i).symm x ∈ closedBall (0 : Fin n → ℝ) 1 := by
    obtain ⟨u, hu, rfl⟩ := hx
    rw [(c i).left_inv (by simpa only [c, RelCWComplex.source_eq] using hu)]
    exact ball_subset_closedBall hu
  let t (x : X) : E :=
    if x ∈ S n then s x
    else if h : ∃ i : RelCWComplex.cell CX n, x ∈ CWComplex.openCell n i then
      g h.choose ⟨(c h.choose).symm x, hinv h.choose h.choose_spec⟩
    else s x
  have ht : EqOn t s (S n) := fun _ hx ↦ if_pos hx
  have hdisc (i : RelCWComplex.cell CX n) (u : D n) : t (c i u.val) = g i u := by
    have hu : u.val ∈ ball (0 : Fin n → ℝ) 1 ∪ sphere 0 1 := by
      rw [ball_union_sphere]
      exact u.property
    rcases hu with hball | hsphere
    · have hi : c i u.val ∈ CWComplex.openCell n i := ⟨u.val, hball, rfl⟩
      have hnot : c i u.val ∉ S n := fun hz ↦
        Set.disjoint_left.mp (CWComplex.disjoint_skeletonLT_openCell (j := i) le_rfl) hz hi
      let h : ∃ j : RelCWComplex.cell CX n, c i u.val ∈ CWComplex.openCell n j := ⟨i, hi⟩
      have hj : h.choose = i := by
        by_contra hne
        have hsig : (⟨n, h.choose⟩ : Σ j : ℕ, RelCWComplex.cell CX j) ≠ ⟨n, i⟩ := by
          simpa using hne
        exact Set.disjoint_left.mp (CWComplex.disjoint_openCell_of_ne hsig) h.choose_spec hi
      have harg : (c i).symm (c i u.val) = u.val :=
        (c i).left_inv (by simpa only [c, RelCWComplex.source_eq] using hball)
      simp only [t, if_neg hnot, dif_pos h, hj]
      exact congrArg (g i) (Subtype.ext harg)
    · have hi : c i u.val ∈ S n :=
        CWComplex.cellFrontier_subset_skeletonLT n i ⟨u.val, hsphere, rfl⟩
      exact (ht hi).trans (hbd i ⟨u.val, hsphere⟩).symm
  have hsucc : S (n + 1) = S n ∪ ⋃ i : RelCWComplex.cell CX n, CWComplex.closedCell n i := by
    simpa only [ENat.natCast_add, ENat.natCast_one] using
      (CWComplex.skeletonLT_union_iUnion_closedCell_eq_skeletonLT_succ (C := CX) n).symm
  have hle : S n ⊆ S (n + 1) := by rw [hsucc]; exact subset_union_left
  refine ⟨t, ?_, ?_⟩
  · apply continuousOn_iff_isClosed.mpr
    intro V hV
    refine ⟨S (n + 1) ∩ t ⁻¹' V, ?_, by ext x; simp only [mem_inter_iff]; tauto⟩
    apply CWComplex.isClosed_of_disjoint_openCell_or_isClosed_inter_closedCell (C := CX) (subset_univ _)
    intro m _ i
    rcases lt_trichotomy m n with hm | hm | hm
    · right
      have hi : CWComplex.closedCell m i ⊆ S n :=
        (CWComplex.closedCell_subset_skeletonLT m i).trans
          (CWComplex.skeletonLT_mono (by exact_mod_cast Nat.succ_le_of_lt hm))
      have hc : ContinuousOn t (CWComplex.closedCell m i) :=
        (hs.mono hi).congr (fun _ hx ↦ ht (hi hx))
      rw [inter_comm _ (CWComplex.closedCell m i), ← inter_assoc, inter_eq_left.mpr (hi.trans hle)]
      exact hc.preimage_isClosed_of_isClosed CWComplex.isClosed_closedCell hV
    · subst m
      right
      let cD : C(D n, X) := ⟨fun u ↦ c i u.val, (RelCWComplex.continuousOn n i).domRestrict⟩
      let : CompactSpace (D n) := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
      have hEq : (S (n + 1) ∩ t ⁻¹' V) ∩ CWComplex.closedCell n i = cD '' ((g i) ⁻¹' V) := by
        ext x
        constructor
        · rintro ⟨⟨_, hx⟩, u, hu, rfl⟩
          refine ⟨⟨u, hu⟩, ?_, rfl⟩
          change g i ⟨u, hu⟩ ∈ V
          rw [← hdisc i ⟨u, hu⟩]
          exact hx
        · rintro ⟨u, hu, rfl⟩
          have hx : cD u ∈ CWComplex.closedCell n i := ⟨u.val, u.property, rfl⟩
          refine ⟨⟨?_, ?_⟩, hx⟩
          · rw [hsucc]
            exact Or.inr (mem_iUnion.mpr ⟨i, hx⟩)
          · change t (c i u.val) ∈ V
            rw [hdisc i u]
            exact hu
      rw [hEq]
      exact ((hV.preimage (g i).continuous).isCompact.image cD.continuous).isClosed
    · left
      refine (CWComplex.disjoint_skeletonLT_openCell (j := i) ?_).mono_left inter_subset_left
      exact_mod_cast Nat.succ_le_of_lt hm
  · intro x hx
    rw [hsucc] at hx
    rcases hx with hx | hx
    · change p (t x) = x
      rw [ht hx]
      exact hs' hx
    · obtain ⟨i, u, hu, rfl⟩ := mem_iUnion.mp hx
      change p (t (c i u)) = c i u
      rw [hdisc i ⟨u, hu⟩]
      exact hg i ⟨u, hu⟩

/-- A section of a covering over the one-skeleton of a finite-dimensional
Hausdorff CW complex extends to a section over the entire complex.

Blueprint: unitary_shimura.root_endpoint_and_weyl_comparisons
-/
theorem exists_covering_section_of_oneSkeleton
    [CWComplex.FiniteDimensional CX] (hp : IsCoveringMap p)
    (s : X → E) (hs : ContinuousOn s (S (2 : ℕ))) (hs' : EqOn (p ∘ s) id (S (2 : ℕ))) :
    ∃ t : C(X, E), Function.RightInverse t p := by
  have hex (k : ℕ) : ∃ t : X → E, ContinuousOn t (S (2 + k)) ∧ EqOn (p ∘ t) id (S (2 + k)) := by
    induction k with
    | zero => exact ⟨s, hs, hs'⟩
    | succ k ih =>
      obtain ⟨t, ht, ht'⟩ := ih
      exact extend_section_across_cells t ht ht'
        (fun i ↦ lift_characteristic_disk hp (n := 2 + k) (by omega) i t ht ht')
  have hfinite : ∀ᶠ n in Filter.atTop, IsEmpty (RelCWComplex.cell CX n) :=
    RelCWComplex.FiniteDimensional.eventually_isEmpty_cell (C := CX)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hfinite
  let m := max N 2
  have hm : m = 2 + (m - 2) := by dsimp [m]; omega
  have hfull : S m = univ := by
    apply subset_antisymm (subset_univ _)
    calc
      univ = ⋃ (j : ℕ) (i : RelCWComplex.cell CX j), CWComplex.closedCell j i :=
        (CWComplex.union (C := CX)).symm
      _ ⊆ S m := iUnion_subset fun j ↦ iUnion_subset fun i ↦ ?_
    by_cases hj : j < m
    · exact (CWComplex.closedCell_subset_skeletonLT j i).trans
        (CWComplex.skeletonLT_mono (by exact_mod_cast Nat.succ_le_of_lt hj))
    · exact ((hN j ((le_max_left N 2).trans (le_of_not_gt hj))).false i).elim
  obtain ⟨t, ht, ht'⟩ := hex (m - 2)
  have hcast : (2 : ℕ∞) + (↑(m - 2) : ℕ∞) = (m : ℕ∞) := by exact_mod_cast hm.symm
  rw [hcast, hfull] at ht ht'
  exact ⟨⟨t, continuousOn_univ.mp ht⟩, fun x ↦ ht' (mem_univ x)⟩

/-- A connected covering of a finite-dimensional Hausdorff CW complex is
bijective if it has a continuous section over the one-skeleton.

Blueprint: unitary_shimura.root_endpoint_and_weyl_comparisons
-/
theorem bijective_of_covering_section_oneSkeleton
    [CWComplex.FiniteDimensional CX] [ConnectedSpace E] (hp : IsCoveringMap p)
    (s : X → E) (hs : ContinuousOn s (S (2 : ℕ))) (hs' : EqOn (p ∘ s) id (S (2 : ℕ))) :
    Function.Bijective p := by
  obtain ⟨t, ht⟩ := exists_covering_section_of_oneSkeleton hp s hs hs'
  obtain ⟨e⟩ := ConnectedSpace.toNonempty (α := E)
  have htp : t ∘ p = id := hp.eq_of_comp_eq (t.continuous.comp hp.continuous) continuous_id
    (funext fun e' ↦ ht (p e')) (t (p e)) (congrArg t (ht (p e)))
  exact ⟨Function.LeftInverse.injective (congrFun htp), ht.surjective⟩

/-- Suppose a connected covering lies over a finite-dimensional Hausdorff CW
complex with one vertex. If the characteristic map of every one-cell lifts
with both boundary values at the same specified point over the vertex, then
the covering is bijective.

Blueprint: unitary_shimura.root_endpoint_and_weyl_comparisons
-/
theorem bijective_of_CW_oneCell_lifts
    [CWComplex.FiniteDimensional CX] [ConnectedSpace E] (hp : IsCoveringMap p)
    (x₀ : X) (e₀ : E) (he : p e₀ = x₀) (h₀ : S (1 : ℕ) = {x₀})
    (hlifts : ∀ i : RelCWComplex.cell CX 1, let c := RelCWComplex.map 1 i
      ∃ g : C(D 1, E), (∀ u : D 1, p (g u) = c u.val) ∧
        ∀ u : F 1, g ⟨u.val, sphere_subset_closedBall u.property⟩ = e₀) :
    Function.Bijective p := by
  have hs : EqOn (p ∘ fun _ : X ↦ e₀) id (S (1 : ℕ)) := by
    rw [h₀]
    rintro _ rfl
    exact he
  obtain ⟨s, hs, hs'⟩ := extend_section_across_cells (fun _ : X ↦ e₀)
    (n := 1) continuousOn_const hs hlifts
  exact bijective_of_covering_section_oneSkeleton hp s hs hs'

end Langlands.RealCoveringGroups
