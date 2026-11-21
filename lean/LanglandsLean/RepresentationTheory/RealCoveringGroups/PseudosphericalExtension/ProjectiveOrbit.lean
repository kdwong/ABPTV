import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Algebra.MulAction
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.Lie.LieTheorem
import Mathlib.Algebra.Lie.Quotient
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Closed projective orbits of solvable groups

## Knowledge base

The geometric prerequisites of Proposition 5.2.
-/

section

open Set Filter Metric
open scoped Topology

namespace Langlands.RealCoveringGroups

/-- Let a linear vector field admit, at every point of a closed set,
a differentiable curve in the set with the prescribed tangent. Every
integral curve starting in the set stays there for nonnegative time.
The distance to the set satisfies the right-slope Grönwall inequality. -/
theorem mem_closed_of_hasDerivAt_linear_of_tangent_curves
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    {S : Set E} (hS : IsClosed S) (hne : S.Nonempty) (A : E →L[ℝ] E)
    (htan : ∀ y ∈ S, ∃ c : ℝ → E, c 0 = y ∧ (∀ t, c t ∈ S) ∧ HasDerivAt c (A y) 0)
    {f : ℝ → E} (hf : ∀ t, HasDerivAt f (A (f t)) t) (h0 : f 0 ∈ S)
    (t : ℝ) (ht : 0 ≤ t) :
    f t ∈ S := by
  let d (s : ℝ) := infDist (f s) S
  have hdc : Continuous d := (continuous_infDist_pt S).comp
    (continuous_iff_continuousAt.mpr fun s ↦ (hf s).continuousAt)
  have h0d : d 0 ≤ 0 := (infDist_zero_of_mem h0).le
  have hslope (x : ℝ) (r : ℝ) (hr : ‖A‖ * d x < r) :
      ∃ᶠ z in 𝓝[>] x, (z - x)⁻¹ * (d z - d x) < r := by
    obtain ⟨y, hy, hdy⟩ := hS.exists_infDist_eq_dist hne (f x)
    obtain ⟨c, hc, hcS, hcd⟩ := htan y hy
    let g (z : ℝ) := f z - c (z - x)
    have hg : HasDerivAt g (A (f x - y)) x := by
      have hc' : HasDerivAt (fun z ↦ c (z - x)) (A y) x := by
        simpa only [Function.comp_def, id_eq, one_smul] using
          hcd.scomp_of_eq x ((hasDerivAt_id x).sub_const x) (sub_self x).symm
      change HasDerivAt (f - fun z ↦ c (z - x)) (A (f x - y)) x
      rw [map_sub]
      exact (hf x).sub hc'
    have hgx : ‖g x‖ = d x := by
      change ‖f x - c (x - x)‖ = infDist (f x) S
      rw [sub_self, hc, hdy, dist_eq_norm]
    have hgz (z : ℝ) : d z ≤ ‖g z‖ := by
      change infDist (f z) S ≤ ‖f z - c (z - x)‖
      rw [← dist_eq_norm]
      exact infDist_le_dist_of_mem (hcS (z - x))
    have hnorm : ‖A (f x - y)‖ < r := by
      apply lt_of_le_of_lt (A.le_opNorm _) _
      change ‖A‖ * ‖f x - y‖ < r
      rw [← dist_eq_norm, ← hdy]
      exact hr
    have hfreq := hg.hasDerivWithinAt.liminf_right_slope_norm_le hnorm
    have hevent : ∀ᶠ z in 𝓝[>] x, z ∈ Ioi x := self_mem_nhdsWithin
    refine hfreq.mp (hevent.mono ?_)
    intro z hz hz'
    apply lt_of_le_of_lt ?_ hz'
    rw [hgx]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_right (hgz z) _)
      (inv_nonneg.mpr (sub_nonneg.mpr hz.le))
  have hbound := le_gronwallBound_of_liminf_deriv_right_le
    (f' := fun x ↦ ‖A‖ * d x) (a := 0) (b := t) (K := ‖A‖) (ε := 0)
    hdc.continuousOn (fun x _ r hr ↦ hslope x r hr) h0d
    (fun x _ ↦ by rw [add_zero])
  have hz := hbound t ⟨ht, le_rfl⟩
  rw [gronwallBound_ε0_δ0] at hz
  exact (hS.mem_iff_infDist_zero hne).mpr (le_antisymm hz infDist_nonneg)

end Langlands.RealCoveringGroups

end


section

open Set Filter Metric
open scoped Pointwise Topology

namespace Langlands.RealCoveringGroups

/-- The complex scalar multiples of a compact set of representatives
on a sphere of positive radius form a closed subset of the ambient
vector space. -/
theorem isClosed_univ_smul_of_isCompact_of_norm_eq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {S : Set E} (hS : IsCompact S) {r : ℝ} (hr : 0 < r)
    (hnorm : ∀ y ∈ S, ‖y‖ = r) :
    IsClosed ((Set.univ : Set ℂ) • S) := by
  apply isOpen_compl_iff.mp
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  let B := closedBall (0 : ℂ) ((‖x‖ + 1) / r)
  let C := B • S
  have hC : IsClosed C := ((isCompact_closedBall _ _).smul_set hS).isClosed
  have hxC : x ∈ Cᶜ := by
    intro h
    obtain ⟨c, _, y, hy, he⟩ := Set.mem_smul.mp h
    exact hx (Set.mem_smul.mpr ⟨c, Set.mem_univ c, y, hy, he⟩)
  apply Filter.mem_of_superset
    (inter_mem (ball_mem_nhds x zero_lt_one) (hC.isOpen_compl.mem_nhds hxC))
  intro z hz hzS
  obtain ⟨c, _, y, hy, rfl⟩ := Set.mem_smul.mp hzS
  apply hz.2
  refine Set.mem_smul.mpr ⟨c, ?_, y, hy, rfl⟩
  change dist c 0 ≤ (‖x‖ + 1) / r
  rw [dist_zero_right, le_div_iff₀ hr, ← hnorm y hy, ← norm_smul]
  have hdist : ‖c • y - x‖ < 1 := by
    have hh : dist (c • y) x < 1 := hz.1
    rwa [dist_eq_norm] at hh
  calc
    ‖c • y‖ = ‖x + (c • y - x)‖ := by rw [add_comm x, sub_add_cancel]
    _ ≤ ‖x‖ + ‖c • y - x‖ := norm_add_le _ _
    _ ≤ ‖x‖ + 1 := by linarith

end Langlands.RealCoveringGroups

end


section

open Set
open scoped Pointwise

namespace Langlands.RealCoveringGroups

/-- The complex lines represented by a compact set on a positive sphere
are preserved by the linear exponential flow if the vector field is
tangent along the representatives to curves among those lines. -/
theorem exp_apply_mem_univ_smul_of_tangent_curves
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [ProperSpace E]
    {S : Set E} (hS : IsCompact S) (hne : S.Nonempty) {r : ℝ} (hr : 0 < r)
    (hnorm : ∀ x ∈ S, ‖x‖ = r) (A : E →L[ℂ] E)
    (htan : ∀ x ∈ S, ∃ c : ℝ → E, c 0 = x ∧
      (∀ t, c t ∈ (Set.univ : Set ℂ) • S) ∧ HasDerivAt c (A x) 0)
    (x : E) (hx : x ∈ (Set.univ : Set ℂ) • S) (t : ℝ) (ht : 0 ≤ t) :
    NormedSpace.exp (t • A.restrictScalars ℝ) x ∈ (Set.univ : Set ℂ) • S := by
  let C := (Set.univ : Set ℂ) • S
  let T := A.restrictScalars ℝ
  have hC : IsClosed C := isClosed_univ_smul_of_isCompact_of_norm_eq hS hr hnorm
  have hneC : C.Nonempty := by
    obtain ⟨v, hv⟩ := hne
    exact ⟨v, Set.mem_smul.mpr ⟨1, Set.mem_univ 1, v, hv, one_smul _ _⟩⟩
  have htanC (v : E) (hv : v ∈ C) : ∃ c : ℝ → E, c 0 = v ∧
      (∀ s, c s ∈ C) ∧ HasDerivAt c (T v) 0 := by
    obtain ⟨z, _, w, hw, rfl⟩ := Set.mem_smul.mp hv
    obtain ⟨c, hc, hcC, hd⟩ := htan w hw
    refine ⟨fun s ↦ z • c s, congrArg (fun v : E ↦ z • v) hc, fun s ↦ ?_, ?_⟩
    · obtain ⟨u, _, q, hq, hu⟩ := Set.mem_smul.mp (hcC s)
      exact Set.mem_smul.mpr ⟨z * u, Set.mem_univ _, q, hq, by rw [mul_smul, hu]⟩
    · change HasDerivAt (fun s ↦ z • c s) (A (z • w)) 0
      rw [map_smul]
      exact hd.const_smul z
  let f (s : ℝ) := NormedSpace.exp (s • T) x
  have hf (s : ℝ) : HasDerivAt f (T (f s)) s := by
    have hd := (hasDerivAt_exp_smul_const' T s).clm_apply (hasDerivAt_const s x)
    simpa only [f, mul_apply_eq_comp, map_zero, add_zero] using hd
  have h0 : f 0 = x := by
    simp [f]
  exact mem_closed_of_hasDerivAt_linear_of_tangent_curves hC hneC T htanC hf (h0.symm ▸ hx) t ht

end Langlands.RealCoveringGroups

end


section

noncomputable section

open Set
open scoped Pointwise

namespace Langlands.RealCoveringGroups

private theorem operatorExp_restrictScalars
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (A : E →L[ℂ] E) :
    (NormedSpace.exp A).restrictScalars ℝ = NormedSpace.exp (A.restrictScalars ℝ) := by
  let R : (E →L[ℂ] E) →+* (E →L[ℝ] E) :=
    { toFun := fun f ↦ f.restrictScalars ℝ
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  have hR : Continuous R := (ContinuousLinearMap.restrictScalarsL ℂ E E ℝ ℝ).continuous
  exact NormedSpace.map_exp_of_mem_ball (𝕂 := ℝ) R hR A
    ((NormedSpace.expSeries_radius_eq_top ℝ (E →L[ℂ] E)).symm ▸ edist_lt_top _ _)

/-- A tangent curve for every representative implies that the operator
exponential preserves the represented complex lines. -/
theorem exp_apply_eq_nonzero_smul_of_tangent_curves
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [ProperSpace E]
    {S : Set E} (hS : IsCompact S) (hne : S.Nonempty) {r : ℝ} (hr : 0 < r)
    (hnorm : ∀ x ∈ S, ‖x‖ = r) (A : E →L[ℂ] E)
    (htan : ∀ x ∈ S, ∃ c : ℝ → E, c 0 = x ∧
      (∀ t, c t ∈ (Set.univ : Set ℂ) • S) ∧ HasDerivAt c (A x) 0)
    (x : E) (hx : x ∈ S) :
    ∃ y ∈ S, ∃ a : ℂ, a ≠ 0 ∧ NormedSpace.exp A x = a • y := by
  have hxC : x ∈ (Set.univ : Set ℂ) • S :=
    Set.mem_smul.mpr ⟨1, Set.mem_univ _, x, hx, one_smul _ _⟩
  have hm := exp_apply_mem_univ_smul_of_tangent_curves hS hne hr hnorm A htan x hxC 1 (by norm_num)
  rw [one_smul, ← operatorExp_restrictScalars] at hm
  obtain ⟨a, _, y, hy, h⟩ := Set.mem_smul.mp hm
  change a • y = NormedSpace.exp A x at h
  have ha : a ≠ 0 := by
    intro ha
    have hx0 : x ≠ 0 := norm_pos_iff.mp (hnorm x hx ▸ hr)
    have he := NormedSpace.isUnit_exp_of_mem_ball
      (x := A) (𝕂 := ℂ)
      ((NormedSpace.expSeries_radius_eq_top ℂ (E →L[ℂ] E)).symm ▸ edist_lt_top _ _)
    obtain ⟨u, hu⟩ := he
    apply hx0
    have h' : (↑u : E →L[ℂ] E) x = 0 := by
      simpa only [hu, ha, zero_smul] using h.symm
    have hh := congrArg (fun y ↦ (↑u⁻¹ : E →L[ℂ] E) y) h'
    change ((↑u⁻¹ : E →L[ℂ] E) * ↑u) x = _ at hh
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one, one_apply_eq_self, map_zero] at hh
    exact hh
  exact ⟨y, hy, a, ha, h.symm⟩


end Langlands.RealCoveringGroups

end
end


section

open Set Bornology

namespace Langlands

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- An entire vector-valued function whose lines meet a compact set in an affine
chart has constant projective image. -/
theorem eq_smul_of_differentiable_compact_projectiveRange
    (l : V →L[ℂ] ℂ) {s : Set V} (hs : IsCompact s) (hl : ∀ x ∈ s, l x ≠ 0)
    {f : ℂ → V} (hf : Differentiable ℂ f)
    (h : ∀ z, ∃ v ∈ s, ∃ a : ℂ, a ≠ 0 ∧ f z = a • v) :
    ∀ z, f z = (l (f z) * (l (f 0))⁻¹) • f 0 := by
  let g (v : V) : V := (l v)⁻¹ • v
  have hg : ContinuousOn g s :=
    (l.continuous.continuousOn.inv₀ hl).smul continuous_id.continuousOn
  have hlf (z : ℂ) : l (f z) ≠ 0 := by
    obtain ⟨v, hv, a, ha, hfv⟩ := h z
    rw [hfv, map_smul, smul_eq_mul]
    exact mul_ne_zero ha (hl v hv)
  have hdf : Differentiable ℂ (g ∘ f) :=
    ((l.differentiable.comp hf).inv hlf).smul hf
  have hrange : range (g ∘ f) ⊆ g '' s := by
    rintro _ ⟨z, rfl⟩
    obtain ⟨v, hv, a, ha, hfv⟩ := h z
    refine ⟨v, hv, ?_⟩
    change (l v)⁻¹ • v = (l (f z))⁻¹ • f z
    rw [hfv, map_smul, smul_eq_mul, smul_smul]
    have hscalar : (a * l v)⁻¹ * a = (l v)⁻¹ := by
      field_simp [ha, hl v hv]
    rw [hscalar]
  intro z
  have heq : g (f z) = g (f 0) :=
    hdf.apply_eq_apply_of_bounded ((hs.image_of_continuousOn hg).isBounded.subset hrange) z 0
  calc
    f z = l (f z) • g (f z) := by simp [g, smul_smul, hlf z]
    _ = (l (f z) * (l (f 0))⁻¹) • f 0 := by rw [heq, smul_smul]

/-- A compact set of nonzero representatives for lines, invariant projectively
under entire curves of endomorphisms preserving a complete flag, contains
a representative of a line fixed by all the curves. The flag is given by
closed subspaces with successive quotients cut out by the indicated linear forms. -/
theorem exists_fixed_line_of_compact_projectiveRange
    {s : Set V} (hs : IsCompact s) (hne : s.Nonempty) (hzero : (0 : V) ∉ s)
    (F : ℕ → Submodule ℂ V) (hclosed : ∀ n, IsClosed (F n : Set V))
    (hbot : F 0 = ⊥) (hcover : ∃ n, F n = ⊤)
    (l : ℕ → V →L[ℂ] ℂ) (hflag : ∀ n v, v ∈ F n ↔ v ∈ F (n + 1) ∧ l n v = 0)
    {I : Type*} (A : I → ℂ → V →ₗ[ℂ] V)
    (hA0 : ∀ i v, A i 0 v = v)
    (hAd : ∀ i v, Differentiable ℂ (fun z ↦ A i z v))
    (hAF : ∀ i z n v, v ∈ F n → A i z v ∈ F n)
    (hAs : ∀ i z v, v ∈ s → ∃ w ∈ s, ∃ a : ℂ, a ≠ 0 ∧ A i z v = a • w) :
    ∃ v ∈ s, ∀ i z, ∃ a : ℂ, a ≠ 0 ∧ A i z v = a • v := by
  classical
  have hex : ∃ n, (s ∩ (F n : Set V)).Nonempty := by
    obtain ⟨n, hn⟩ := hcover
    exact ⟨n, by simpa [hn] using hne⟩
  have hvmin := Nat.find_spec hex
  obtain ⟨v, hvs, hvF⟩ := hvmin
  cases hn : Nat.find hex with
  | zero =>
    have : v = 0 := by simpa [hn, hbot] using hvF
    exact (hzero (this ▸ hvs)).elim
  | succ n =>
    rw [hn] at hvF
    have hl (w : V) (hw : w ∈ s ∩ (F (n + 1) : Set V)) : l n w ≠ 0 := by
      intro hz
      have hmin : ¬ (s ∩ (F n : Set V)).Nonempty :=
        Nat.find_min hex (by rw [hn]; exact Nat.lt_succ_self n)
      exact hmin ⟨w, hw.1, (hflag n w).mpr ⟨hw.2, hz⟩⟩
    refine ⟨v, hvs, fun i z ↦ ?_⟩
    have hh (t : ℂ) :
        ∃ w ∈ s ∩ (F (n + 1) : Set V), ∃ a : ℂ, a ≠ 0 ∧ A i t v = a • w := by
      obtain ⟨w, hw, a, ha, haw⟩ := hAs i t v hvs
      have hAv := hAF i t (n + 1) v hvF
      rw [haw] at hAv
      have hwF : w ∈ F (n + 1) := by
        simpa [smul_smul, inv_mul_cancel₀ ha] using (F (n + 1)).smul_mem a⁻¹ hAv
      exact ⟨w, ⟨hw, hwF⟩, a, ha, haw⟩
    obtain ⟨w, hw, a, ha, haw⟩ := hh z
    have hval : l n (A i z v) ≠ 0 := by
      rw [haw, map_smul, smul_eq_mul]
      exact mul_ne_zero ha (hl w hw)
    have hz := eq_smul_of_differentiable_compact_projectiveRange (l n)
      (hs.inter_right (hclosed (n + 1))) hl (hAd i v) hh z
    rw [hA0] at hz
    exact ⟨_, mul_ne_zero hval (inv_ne_zero (hl v ⟨hvs, hvF⟩)), hz⟩


end Langlands

noncomputable section

namespace Langlands

open LieAlgebra LieModule

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L] [IsSolvable L]

/-- An invariant flag for a finite-dimensional module of a solvable complex
Lie algebra. The successive quotients are cut out by linear forms. -/
theorem exists_invariant_flag_of_solvable (n : ℕ) :
    ∀ (V : Type*) [AddCommGroup V] [Module ℂ V] [LieRingModule L V] [LieModule ℂ L V]
      [FiniteDimensional ℂ V], Module.finrank ℂ V = n →
      ∃ (F : ℕ → LieSubmodule ℂ L V) (l : ℕ → Module.Dual ℂ V),
        F 0 = ⊥ ∧ F n = ⊤ ∧ ∀ i x, x ∈ F i ↔ x ∈ F (i + 1) ∧ l i x = 0 := by
  classical
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V _ _ _ _ _ hdim
    cases n with
    | zero =>
      let : Subsingleton V := Module.finrank_zero_iff.mp hdim
      refine ⟨fun _ ↦ ⊥, fun _ ↦ 0, rfl, ?_, by simp⟩
      ext x
      rw [Subsingleton.elim x 0]
      simp
    | succ n =>
      let : Nontrivial V := Module.nontrivial_of_finrank_pos (by rw [hdim]; omega)
      obtain ⟨χ, hχ⟩ := exists_nontrivial_weightSpace_of_isSolvable (k := ℂ) (L := L) (V := V)
      let : Nontrivial (weightSpace V χ) := hχ
      obtain ⟨x, hx⟩ := exists_ne (0 : weightSpace V χ)
      let x₀ : V := x
      have hx₀ : x₀ ≠ 0 := fun hz ↦ hx (Subtype.ext hz)
      have hχx : ∀ X : L, ⁅X, x₀⁆ = χ X • x₀ :=
        (mem_weightSpace χ x₀).mp x.property
      let E : LieSubmodule ℂ L V :=
        { Submodule.span ℂ {x₀} with
          lie_mem := by
            intro X y hy
            obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
            rw [lie_smul, hχx X, smul_smul]
            exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _) }
      let π := LieSubmodule.Quotient.mk' E
      have hdimE : Module.finrank ℂ E = 1 := finrank_span_singleton hx₀
      have hdimQ : Module.finrank ℂ (V ⧸ E) = n := by
        have h := E.toSubmodule.finrank_quotient_add_finrank
        change Module.finrank ℂ (V ⧸ E) + Module.finrank ℂ E = Module.finrank ℂ V at h
        omega
      obtain ⟨F, l, hFbot, hFtop, hFl⟩ := ih n (Nat.lt_succ_self n) (V ⧸ E) hdimQ
      obtain ⟨l₀, hl₀⟩ := Module.Projective.exists_dual_eq_one ℂ hx₀
      let F' : ℕ → LieSubmodule ℂ L V
        | 0 => ⊥
        | i + 1 => (F i).comap π
      let l' : ℕ → Module.Dual ℂ V
        | 0 => l₀
        | i + 1 => (l i).comp π.toLinearMap
      refine ⟨F', l', rfl, ?_, ?_⟩
      · change (F n).comap π = ⊤
        rw [hFtop]
        ext y
        simp
      · intro i y
        cases i with
        | zero =>
          change y ∈ (⊥ : LieSubmodule ℂ L V) ↔ y ∈ (F 0).comap π ∧ l₀ y = 0
          rw [hFbot]
          change y = 0 ↔ π y = 0 ∧ l₀ y = 0
          rw [LieSubmodule.Quotient.mk_eq_zero]
          constructor
          · rintro rfl
            exact ⟨E.zero_mem, map_zero _⟩
          · rintro ⟨hy, hly⟩
            obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
            rw [map_smul, hl₀, smul_eq_mul, mul_one] at hly
            rw [hly, zero_smul]
        | succ i =>
          change π y ∈ F i ↔ π y ∈ F (i + 1) ∧ l i (π y) = 0
          exact hFl i (π y)


end Langlands
noncomputable section

open Set LieAlgebra LieModule

namespace Langlands

section

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]

private local instance : CompleteSpace V := FiniteDimensional.complete ℂ V

private theorem complex_operatorExp_mem_of_invariant (S : Submodule ℂ V)
    (D : V →L[ℂ] V) (hD : ∀ w ∈ S, D w ∈ S) (w : V) (hw : w ∈ S) :
    NormedSpace.exp D w ∈ S := by
  have hp (n : ℕ) : (D ^ n) w ∈ S := by
    induction n with
    | zero => simpa only [pow_zero, one_apply_eq_self] using hw
    | succ n ih =>
      rw [pow_succ']
      exact hD _ ih
  let eval : (V →L[ℂ] V) →L[ℂ] V := ContinuousLinearMap.apply ℂ V w
  rw [NormedSpace.exp_eq_tsum ℂ]
  change eval (∑' n : ℕ, (n.factorial : ℂ)⁻¹ • D ^ n) ∈ S
  rw [eval.map_tsum (NormedSpace.expSeries_summable' (𝕂 := ℂ) D)]
  exact tsum_mem S.closed_of_finiteDimensional fun n ↦ S.smul_mem _ (hp n)

/-- A compact set of representatives of projective lines that is preserved
projectively by the exponentials of a solvable complex Lie algebra contains
a representative of an invariant line. -/
theorem exists_invariant_line_of_solvable_compact_projectiveRange
    {L : Type*} [LieRing L] [LieAlgebra ℂ L] [IsSolvable L]
    [LieRingModule L V] [LieModule ℂ L V]
    {s : Set V} (hs : IsCompact s) (hne : s.Nonempty) (hzero : (0 : V) ∉ s)
    (hinv : ∀ (X : L) (z : ℂ) (v : V), v ∈ s → ∃ w ∈ s, ∃ a : ℂ, a ≠ 0 ∧
      NormedSpace.exp
        (z • LinearMap.toContinuousLinearMap (LieModule.toEnd ℂ L V X)) v = a • w) :
    ∃ v ∈ s, ∀ X : L, ⁅X, v⁆ ∈ Submodule.span ℂ {v} := by
  obtain ⟨F, l, hFbot, hFtop, hFl⟩ :=
    exists_invariant_flag_of_solvable (L := L) (Module.finrank ℂ V) V rfl
  let d (X : L) : V →L[ℂ] V := LinearMap.toContinuousLinearMap (LieModule.toEnd ℂ L V X)
  let A (X : L) (z : ℂ) : V →ₗ[ℂ] V := (NormedSpace.exp (z • d X)).toLinearMap
  have hA0 (X : L) (w : V) : A X 0 w = w := by
    change NormedSpace.exp (0 • d X) w = w
    rw [zero_smul, NormedSpace.exp_zero, one_apply_eq_self]
  have hAd (X : L) (w : V) (z : ℂ) :
      HasDerivAt (fun t ↦ A X t w) ((NormedSpace.exp (z • d X) * d X) w) z :=
    (hasDerivAt_exp_smul_const (d X) z).clm_apply (hasDerivAt_const z w)
      |>.congr_deriv (by simp)
  have hAF (X : L) (z : ℂ) (n : ℕ) (w : V) (hw : w ∈ F n) :
      A X z w ∈ (F n).toSubmodule := by
    apply complex_operatorExp_mem_of_invariant _ _ _ w hw
    intro y hy
    exact (F n).smul_mem z ((F n).lie_mem (x := X) hy)
  obtain ⟨v, hv, hfixed⟩ := exists_fixed_line_of_compact_projectiveRange hs hne hzero
    (fun n ↦ (F n).toSubmodule) (fun n ↦ (F n).toSubmodule.closed_of_finiteDimensional)
    (by rw [hFbot]; rfl) ⟨_, by rw [hFtop]; rfl⟩
    (fun n ↦ (l n).toContinuousLinearMap) hFl A hA0
    (fun X w z ↦ (hAd X w z).differentiableAt) hAF hinv
  refine ⟨v, hv, fun X ↦ ?_⟩
  let S := Submodule.span ℂ {v}
  have hm (z : ℂ) : A X z v ∈ S := by
    obtain ⟨a, _, ha⟩ := hfixed X z
    exact Submodule.mem_span_singleton.mpr ⟨a, ha.symm⟩
  have hder : HasDerivAt (fun z ↦ A X z v) ⁅X, v⁆ 0 := by
    simpa [d] using hAd X v 0
  exact S.closed_of_finiteDimensional.mem_of_tendsto hder.tendsto_slope
    (Filter.Eventually.of_forall fun t ↦
      S.smul_mem ((t - 0)⁻¹) (S.sub_mem (hm t) (hm 0)))

end


end Langlands

end
end
end

