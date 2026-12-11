import Mathlib.Algebra.Lie.Semisimple.Defs
import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.Lie.Weights.Basic
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.Tactic.Module

/-!
# Negative generation from an eigenvector for a complementary subalgebra

Home node: unitary_shimura.highest_weight_lowering.
The usual Cartan-weight and positive-annihilation conditions make the
positive Borel preserve a highest-weight vector's line. This file proves
that the negative subalgebra generates the whole irreducible module.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Langlands.RealCoveringGroups

variable {L V : Type*} [LieRing L] [LieAlgebra ℂ L]
  [AddCommGroup V] [Module ℂ V] [LieRingModule L V] [LieModule ℂ L V]

/-- The span under the complementary subalgebra is stable under the whole
Lie algebra if the other subalgebra preserves the generating line. -/
private theorem fullLieSpan_le_lowerSpan
    (n b : LieSubalgebra ℂ L) (hspan : n.toSubmodule ⊔ b.toSubmodule = ⊤)
    (v : V) (hbv : ∀ Y ∈ b, ∃ c : ℂ, ⁅Y, v⁆ = c • v) :
    (LieSubmodule.lieSpan ℂ L ({v} : Set V)).toSubmodule ≤
      (LieSubmodule.lieSpan ℂ n ({v} : Set V)).toSubmodule := by
  let W := LieSubmodule.lieSpan ℂ n ({v} : Set V)
  have hvW : v ∈ W := LieSubmodule.subset_lieSpan (Set.mem_singleton v)
  have hbW (w : V) (hw : w ∈ W) : ∀ Y ∈ b, ⁅Y, w⁆ ∈ W := by
    induction hw using LieSubmodule.lieSpan_induction with
    | mem w hw =>
      obtain rfl := Set.mem_singleton_iff.mp hw
      intro Y hY
      obtain ⟨c, hc⟩ := hbv Y hY
      rw [hc]
      exact W.smul_mem c hvW
    | zero =>
      intro Y _
      rw [lie_zero]
      exact W.zero_mem
    | add x y hx hy ihx ihy =>
      intro Y hY
      rw [lie_add]
      exact W.add_mem (ihx Y hY) (ihy Y hY)
    | smul c x hx ih =>
      intro Y hY
      rw [lie_smul]
      exact W.smul_mem c (ih Y hY)
    | lie X w hw ih =>
      intro Y hY
      have hbr : ⁅Y, (X : L)⁆ ∈ n.toSubmodule ⊔ b.toSubmodule := by
        rw [hspan]
        exact Submodule.mem_top
      obtain ⟨A, hA, B, hB, hAB⟩ := Submodule.mem_sup.mp hbr
      change ⁅Y, ⁅(X : L), w⁆⁆ ∈ W
      rw [leibniz_lie, ← hAB, add_lie]
      exact W.add_mem
        (W.add_mem (W.lie_mem (x := (⟨A, hA⟩ : n)) hw) (ih B hB))
        (W.lie_mem (x := X) (ih Y hY))
  let N : LieSubmodule ℂ L V :=
    { W.toSubmodule with
      lie_mem := by
        intro X w hw
        have hX : X ∈ n.toSubmodule ⊔ b.toSubmodule := by
          rw [hspan]
          exact Submodule.mem_top
        obtain ⟨A, hA, B, hB, hAB⟩ := Submodule.mem_sup.mp hX
        rw [← hAB, add_lie]
        exact W.add_mem (W.lie_mem (x := (⟨A, hA⟩ : n)) hw) (hbW w hw B hB) }
  exact show LieSubmodule.lieSpan ℂ L ({v} : Set V) ≤ N from
    LieSubmodule.lieSpan_le.mpr (Set.singleton_subset_iff.mpr hvW)

/-- In an irreducible Lie module, a nonzero eigenvector for one subalgebra
generates the entire module under a complementary subalgebra.

Blueprint: unitary_shimura.highest_weight_lowering
-/
theorem lieSpan_eq_top_of_complementary_eigenvector
    [LieModule.IsIrreducible ℂ L V]
    (n b : LieSubalgebra ℂ L) (hspan : n.toSubmodule ⊔ b.toSubmodule = ⊤)
    (v : V) (hv : v ≠ 0)
    (hbv : ∀ Y ∈ b, ∃ c : ℂ, ⁅Y, v⁆ = c • v) :
    (LieSubmodule.lieSpan ℂ n ({v} : Set V)).toSubmodule = ⊤ := by
  let N := LieSubmodule.lieSpan ℂ L ({v} : Set V)
  have htop : N = ⊤ := (eq_bot_or_eq_top N).resolve_left (by
    simpa [N, LieSubmodule.lieSpan_eq_bot_iff] using hv)
  apply top_unique
  rw [← LieSubmodule.top_toSubmodule (R := ℂ) (L := L), ← htop]
  exact fullLieSpan_le_lowerSpan n b hspan v hbv

/-- A functional annihilating the complementary Lie algebra action is
determined by its value on the generating eigenvector.

Blueprint: unitary_shimura.highest_weight_lowering
-/
theorem annihilatingLinearMap_eq_of_complementary_eigenvector
    [LieModule.IsIrreducible ℂ L V]
    (n b : LieSubalgebra ℂ L) (hspan : n.toSubmodule ⊔ b.toSubmodule = ⊤)
    (v : V) (hv : v ≠ 0) (hbv : ∀ Y ∈ b, ∃ c : ℂ, ⁅Y, v⁆ = c • v)
    (f g : V →ₗ[ℂ] ℂ) (hf : ∀ X ∈ n, ∀ w : V, f ⁅X, w⁆ = 0)
    (hg : ∀ X ∈ n, ∀ w : V, g ⁅X, w⁆ = 0) (he : f v = g v) : f = g := by
  let P : LieSubmodule ℂ n V :=
    { (f - g).ker with
      lie_mem := by
        intro X w _
        change f ⁅(X : L), w⁆ - g ⁅(X : L), w⁆ = 0
        rw [hf X X.property, hg X X.property, sub_zero] }
  have hvP : v ∈ P := sub_eq_zero.mpr he
  have hle : (LieSubmodule.lieSpan ℂ n ({v} : Set V)).toSubmodule ≤ (f - g).ker :=
    LieSubmodule.lieSpan_le.mpr (Set.singleton_subset_iff.mpr hvP)
  rw [lieSpan_eq_top_of_complementary_eigenvector n b hspan v hv hbv] at hle
  exact sub_eq_zero.mp (LinearMap.ker_eq_top.mp (top_unique hle))

private theorem lie_mem_weightSpace_sub
    (h : LieSubalgebra ℂ L) (α ξ : Module.Dual ℂ h) (X : L) (w : V)
    (hX : X ∈ LieModule.weightSpace L (fun H : h ↦ -(α H)))
    (hw : w ∈ LieModule.weightSpace V (ξ : h → ℂ)) :
    ⁅X, w⁆ ∈ LieModule.weightSpace V ((ξ - α : Module.Dual ℂ h) : h → ℂ) := by
  apply (LieModule.mem_weightSpace _ _).mpr
  intro H
  have hXH := (LieModule.mem_weightSpace _ _).mp hX H
  have hwH := (LieModule.mem_weightSpace _ _).mp hw H
  change ⁅(H : L), X⁆ = -(α H) • X at hXH
  change ⁅(H : L), w⁆ = ξ H • w at hwH
  change ⁅(H : L), ⁅X, w⁆⁆ = (ξ H - α H) • ⁅X, w⁆
  rw [leibniz_lie, hXH, hwH, smul_lie, lie_smul]
  module

/-- The span under negative weight operators lies in the sum of the
generating line and the eigenspaces with smaller real eigenvalue. -/
private theorem lowerSpan_le_span_sup
    (n : LieSubalgebra ℂ L) (H : L) {J : Type*} (α : J → ℂ) (hpos : ∀ j, 0 < (α j).re)
    (hn : n.toSubmodule ≤ ⨆ j, (LieModule.toEnd ℂ L L H).eigenspace (-α j))
    (z : ℂ) (v : V) (hHv : ⁅H, v⁆ = z • v) :
    (LieSubmodule.lieSpan ℂ n ({v} : Set V)).toSubmodule ≤
      (ℂ ∙ v) ⊔ ⨆ t ∈ {t : ℂ | t.re < z.re}, (LieModule.toEnd ℂ L V H).eigenspace t := by
  let T := LieModule.toEnd ℂ L V H
  let P := ℂ ∙ v
  let Q := ⨆ t ∈ {t : ℂ | t.re < z.re}, T.eigenspace t
  let S := P ⊔ Q
  have hvP : v ∈ P := Submodule.mem_span_singleton_self v
  have hp : P ≤ T.eigenspace z := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
    (Module.End.mem_eigenspace_iff.mpr hHv))
  have hbr (j : J) (X : L) (hX : X ∈ (LieModule.toEnd ℂ L L H).eigenspace (-α j))
      (t : ℂ) (w : V) (hw : w ∈ T.eigenspace t) : ⁅X, w⁆ ∈ T.eigenspace (t - α j) := by
    have hx := Module.End.mem_eigenspace_iff.mp hX
    have hy := Module.End.mem_eigenspace_iff.mp hw
    change ⁅H, X⁆ = (-α j) • X at hx
    change ⁅H, w⁆ = t • w at hy
    apply Module.End.mem_eigenspace_iff.mpr
    change ⁅H, ⁅X, w⁆⁆ = (t - α j) • ⁅X, w⁆
    rw [leibniz_lie, hx, hy, smul_lie, lie_smul]
    module
  have hdown (j : J) (X : L) (hX : X ∈ (LieModule.toEnd ℂ L L H).eigenspace (-α j))
      (t : ℂ) (ht : t.re ≤ z.re) : T.eigenspace t ≤ Q.comap (LieModule.toEnd ℂ L V X) := by
    intro w hw
    have hlt : (t - α j).re < z.re := by rw [Complex.sub_re]; linarith [hpos j]
    exact Submodule.mem_iSup_of_mem (t - α j)
      (Submodule.mem_iSup_of_mem hlt (hbr j X hX t w hw))
  have hS (X : L) (hX : X ∈ n) : S ≤ S.comap (LieModule.toEnd ℂ L V X) := by
    let A : Submodule ℂ L :=
      { carrier := {Y | S ≤ S.comap (LieModule.toEnd ℂ L V Y)}
        zero_mem' := by
          intro w _
          simpa only [Submodule.mem_comap, LieModule.toEnd_apply_apply, zero_lie] using S.zero_mem
        add_mem' := by
          intro Y Z hY hZ w hw
          rw [Submodule.mem_comap, LieModule.toEnd_apply_apply, add_lie]
          exact S.add_mem (hY hw) (hZ hw)
        smul_mem' := by
          intro c Y hY w hw
          rw [Submodule.mem_comap, LieModule.toEnd_apply_apply, smul_lie]
          exact S.smul_mem c (hY hw) }
    have hnA : n.toSubmodule ≤ A := hn.trans (iSup_le fun j Y hY ↦ by
      change S ≤ S.comap (LieModule.toEnd ℂ L V Y)
      apply sup_le
      · exact hp.trans ((hdown j Y hY z le_rfl).trans (Submodule.comap_mono le_sup_right))
      · exact iSup_le (fun t ↦ iSup_le fun ht ↦
          (hdown j Y hY t (le_of_lt ht)).trans (Submodule.comap_mono le_sup_right)))
    exact hnA hX
  let S' : LieSubmodule ℂ n V := { S with lie_mem := fun {X w} hw ↦ hS X X.property hw }
  exact show LieSubmodule.lieSpan ℂ n ({v} : Set V) ≤ S' from
      LieSubmodule.lieSpan_le.mpr (Set.singleton_subset_iff.mpr
        (show v ∈ S from (le_sup_left : P ≤ P ⊔ Q) hvP))

/-- In the cyclic submodule generated by a highest-weight vector, the
eigenspace at its eigenvalue for a grading element is the generating line.

Blueprint: unitary_shimura.highest_weight_lowering
-/
theorem eigenspace_inf_lieSpan_eq_span_singleton_of_negative_generation
    (n b : LieSubalgebra ℂ L) (hspan : n.toSubmodule ⊔ b.toSubmodule = ⊤)
    (H : L) {J : Type*} (α : J → ℂ) (hpos : ∀ j, 0 < (α j).re)
    (hn : n.toSubmodule ≤ ⨆ j, (LieModule.toEnd ℂ L L H).eigenspace (-α j))
    (z : ℂ) (v : V) (hHv : ⁅H, v⁆ = z • v)
    (hbv : ∀ Y ∈ b, ∃ c : ℂ, ⁅Y, v⁆ = c • v) :
    (LieModule.toEnd ℂ L V H).eigenspace z ⊓
      (LieSubmodule.lieSpan ℂ L ({v} : Set V)).toSubmodule = ℂ ∙ v := by
  let T := LieModule.toEnd ℂ L V H
  let P := ℂ ∙ v
  let Q := ⨆ t ∈ {t : ℂ | t.re < z.re}, T.eigenspace t
  have hp : P ≤ T.eigenspace z := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
    (Module.End.mem_eigenspace_iff.mpr hHv))
  have hple : P ≤ (LieSubmodule.lieSpan ℂ L ({v} : Set V)).toSubmodule :=
    Submodule.span_le.mpr (fun _ h ↦ LieSubmodule.subset_lieSpan h)
  have hS : (LieSubmodule.lieSpan ℂ L ({v} : Set V)).toSubmodule ≤ P ⊔ Q :=
    (fullLieSpan_le_lowerSpan n b hspan v hbv).trans (lowerSpan_le_span_sup n H α hpos hn z v hHv)
  have hd : Disjoint (T.eigenspace z) Q := T.eigenspaces_iSupIndep.disjoint_biSup (by simp)
  apply le_antisymm ?_ (le_inf hp hple)
  rintro w hw
  obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp (hS hw.2)
  have hey : y ∈ T.eigenspace z := by simpa using (T.eigenspace z).sub_mem hw.1 (hp hx)
  have hy0 : y = 0 := Submodule.disjoint_def.mp hd y hey hy
  simpa only [hy0, add_zero] using hx

/-- For a grading element in a triangular decomposition, the eigenspace of
a vector generating the module under the negative subalgebra is its line,
provided that every negative direction strictly decreases the real part of
the eigenvalue.

Blueprint: unitary_shimura.highest_weight_lowering
-/
theorem eigenspace_eq_span_singleton_of_negative_generation
    [LieModule.IsIrreducible ℂ L V]
    (n b : LieSubalgebra ℂ L) (hspan : n.toSubmodule ⊔ b.toSubmodule = ⊤)
    (H : L) {J : Type*} (α : J → ℂ) (hpos : ∀ j, 0 < (α j).re)
    (hn : n.toSubmodule ≤ ⨆ j, (LieModule.toEnd ℂ L L H).eigenspace (-α j))
    (z : ℂ) (v : V) (hv : v ≠ 0) (hHv : ⁅H, v⁆ = z • v)
    (hbv : ∀ Y ∈ b, ∃ c : ℂ, ⁅Y, v⁆ = c • v) :
    (LieModule.toEnd ℂ L V H).eigenspace z = ℂ ∙ v := by
  let N := LieSubmodule.lieSpan ℂ L ({v} : Set V)
  have htop : N = ⊤ := (eq_bot_or_eq_top N).resolve_left (by
    simpa [N, LieSubmodule.lieSpan_eq_bot_iff] using hv)
  have h := eigenspace_inf_lieSpan_eq_span_singleton_of_negative_generation n b hspan
    H α hpos hn z v hHv hbv
  simpa only [show LieSubmodule.lieSpan ℂ L ({v} : Set V) = ⊤ from htop,
    LieSubmodule.top_toSubmodule, inf_top_eq] using h

/-- A generating Borel eigenvector has maximal real part of its grading eigenvalue
when every lowering weight has nonnegative real part. -/
theorem realPart_le_of_nonnegative_lowering_weights
    [LieModule.IsIrreducible ℂ L V]
    (n b : LieSubalgebra ℂ L) (hspan : n.toSubmodule ⊔ b.toSubmodule = ⊤)
    (H : L) {J : Type*} (α : J → ℂ) (hα : ∀ j, 0 ≤ (α j).re)
    (hn : n.toSubmodule ≤ ⨆ j, (LieModule.toEnd ℂ L L H).eigenspace (-α j))
    (z : ℂ) (v : V) (hv : v ≠ 0) (hHv : ⁅H, v⁆ = z • v)
    (hbv : ∀ Y ∈ b, ∃ c : ℂ, ⁅Y, v⁆ = c • v)
    (u : ℂ) (w : V) (hw : w ≠ 0) (hHw : ⁅H, w⁆ = u • w) : u.re ≤ z.re := by
  let T := LieModule.toEnd ℂ L V H
  let S := ⨆ t ∈ {t : ℂ | t.re ≤ z.re}, T.eigenspace t
  have hvS : v ∈ S := Submodule.mem_iSup_of_mem z
    (Submodule.mem_iSup_of_mem (by simp only [Set.mem_setOf_eq, le_refl])
      (Module.End.mem_eigenspace_iff.mpr hHv))
  let A : Submodule ℂ L :=
    { carrier := {Y | ∀ x ∈ S, ⁅Y, x⁆ ∈ S}
      zero_mem' := by intro x _; simpa only [zero_lie] using S.zero_mem
      add_mem' := by intro Y Z hY hZ x hx; rw [add_lie]; exact S.add_mem (hY x hx) (hZ x hx)
      smul_mem' := by intro c Y hY x hx; rw [smul_lie]; exact S.smul_mem c (hY x hx) }
  have hA : n.toSubmodule ≤ A := hn.trans (iSup_le fun j Y hY ↦ by
    suffices S ≤ S.comap (LieModule.toEnd ℂ L V Y) from fun x hx ↦ this hx
    apply iSup_le; intro t; apply iSup_le; intro ht x hx
    have hY' := Module.End.mem_eigenspace_iff.mp hY
    have hx' := Module.End.mem_eigenspace_iff.mp hx
    change ⁅H, Y⁆ = (-α j) • Y at hY'
    change ⁅H, x⁆ = t • x at hx'
    have hle : (t - α j).re ≤ z.re := by
      change t.re ≤ z.re at ht; rw [Complex.sub_re]; linarith [hα j]
    refine Submodule.mem_iSup_of_mem (t - α j)
      (Submodule.mem_iSup_of_mem hle (Module.End.mem_eigenspace_iff.mpr ?_))
    change ⁅H, ⁅Y, x⁆⁆ = (t - α j) • ⁅Y, x⁆
    rw [leibniz_lie, hY', hx', smul_lie, lie_smul]; module)
  let S' : LieSubmodule ℂ n V := { S with lie_mem := fun {Y x} hx ↦ hA Y.property x hx }
  have hle : (LieSubmodule.lieSpan ℂ n ({v} : Set V)).toSubmodule ≤ S :=
    LieSubmodule.lieSpan_le.mpr (Set.singleton_subset_iff.mpr (show v ∈ S' from hvS))
  rw [lieSpan_eq_top_of_complementary_eigenvector n b hspan v hv hbv] at hle
  by_contra hbad
  have hd : Disjoint (T.eigenspace u) S := T.eigenspaces_iSupIndep.disjoint_biSup hbad
  exact hw (Submodule.disjoint_def.mp hd w (Module.End.mem_eigenspace_iff.mpr hHw)
    (hle Submodule.mem_top))

/-- The eigenvalue of a generating Borel line has maximal real part for
the grading element when all negative directions lower its eigenvalues.

Blueprint: unitary_shimura.graded_highest_weight_maximality
-/
theorem realPart_le_of_negative_generation
    [LieModule.IsIrreducible ℂ L V]
    (n b : LieSubalgebra ℂ L) (hspan : n.toSubmodule ⊔ b.toSubmodule = ⊤)
    (H : L) {J : Type*} (α : J → ℂ) (hpos : ∀ j, 0 < (α j).re)
    (hn : n.toSubmodule ≤ ⨆ j, (LieModule.toEnd ℂ L L H).eigenspace (-α j))
    (z : ℂ) (v : V) (hv : v ≠ 0) (hHv : ⁅H, v⁆ = z • v)
    (hbv : ∀ Y ∈ b, ∃ c : ℂ, ⁅Y, v⁆ = c • v)
    (u : ℂ) (w : V) (hw : w ≠ 0) (hHw : ⁅H, w⁆ = u • w) : u.re ≤ z.re :=
  realPart_le_of_nonnegative_lowering_weights n b hspan H α (fun j ↦ (hpos j).le)
    hn z v hv hHv hbv u w hw hHw

section HighestWeightComparison

variable {W : Type*} [AddCommGroup W] [Module ℂ W]
  [LieRingModule L W] [LieModule ℂ L W]

local instance : LieRingModule L (V × W) where
  bracket X x := (⁅X, x.1⁆, ⁅X, x.2⁆)
  add_lie X Y x := Prod.ext (add_lie X Y x.1) (add_lie X Y x.2)
  lie_add X x y := Prod.ext (lie_add X x.1 y.1) (lie_add X x.2 y.2)
  leibniz_lie X Y x := Prod.ext (leibniz_lie X Y x.1) (leibniz_lie X Y x.2)

local instance : LieModule ℂ L (V × W) where
  smul_lie c X x := Prod.ext (smul_lie c X x.1) (smul_lie c X x.2)
  lie_smul c X x := Prod.ext (lie_smul c X x.1) (lie_smul c X x.2)

omit [LieAlgebra ℂ L] [LieModule ℂ L V] in
private theorem surjective_lieModuleHom_of_nonzero [LieModule.IsIrreducible ℂ L V]
    {U : Type*} [AddCommGroup U] [Module ℂ U] [LieRingModule L U]
    (f : U →ₗ⁅ℂ,L⁆ V) (u : U) (hu : f u ≠ 0) : Function.Surjective f := by
  apply (LieModuleHom.range_eq_top f).mp
  refine (eq_bot_or_eq_top f.range).resolve_left fun h ↦ hu ?_
  have hm := (LieModuleHom.mem_range f (f u)).mpr ⟨u, rfl⟩
  rwa [h, LieSubmodule.mem_bot] at hm

/-- Irreducible Lie modules with highest-weight vectors of the same weight
are isomorphic by a map sending one specified vector to the other.

Blueprint: unitary_shimura.highest_weight_lowering
-/
theorem exists_lieModuleEquiv_of_same_highestWeight
    [LieModule.IsIrreducible ℂ L V] [LieModule.IsIrreducible ℂ L W]
    (n b : LieSubalgebra ℂ L) (hspan : n.toSubmodule ⊔ b.toSubmodule = ⊤)
    (H : L) {J : Type*} (α : J → ℂ) (hpos : ∀ j, 0 < (α j).re)
    (hn : n.toSubmodule ≤ ⨆ j, (LieModule.toEnd ℂ L L H).eigenspace (-α j))
    (z : ℂ) (v : V) (w : W) (hv : v ≠ 0) (hw : w ≠ 0)
    (hHv : ⁅H, v⁆ = z • v) (hHw : ⁅H, w⁆ = z • w)
    (hb : ∀ Y ∈ b, ∃ c : ℂ, ⁅Y, v⁆ = c • v ∧ ⁅Y, w⁆ = c • w) :
    ∃ e : V ≃ₗ⁅ℂ,L⁆ W, e v = w := by
  let N := LieSubmodule.lieSpan ℂ L ({(v,w)} : Set (V × W))
  let x : N := ⟨(v,w), LieSubmodule.subset_lieSpan (Set.mem_singleton _)⟩
  let p : N →ₗ⁅ℂ,L⁆ V :=
    { toLinearMap := (LinearMap.fst ℂ V W).comp N.toSubmodule.subtype
      map_lie' := fun {_ _} ↦ rfl }
  let q : N →ₗ⁅ℂ,L⁆ W :=
    { toLinearMap := (LinearMap.snd ℂ V W).comp N.toSubmodule.subtype
      map_lie' := fun {_ _} ↦ rfl }
  have hp := surjective_lieModuleHom_of_nonzero p x hv
  have hq := surjective_lieModuleHom_of_nonzero q x hw
  have hline := eigenspace_inf_lieSpan_eq_span_singleton_of_negative_generation n b hspan H α hpos hn
    z (v,w) (Prod.ext hHv hHw) (fun Y hY ↦ by
      obtain ⟨c, hv', hw'⟩ := hb Y hY
      exact ⟨c, Prod.ext hv' hw'⟩)
  have hpair (u : N) (hu : ⁅H, (u : V × W)⁆ = z • (u : V × W)) :
      ∃ c : ℂ, c • (v,w) = (u : V × W) := by
    apply Submodule.mem_span_singleton.mp
    rw [← hline]
    exact ⟨Module.End.mem_eigenspace_iff.mpr hu, u.property⟩
  have hpinj : Function.Injective p := by
    apply (LieModuleHom.ker_eq_bot p).mp
    by_contra hker
    obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (p := p.ker.toSubmodule) (fun h ↦ hker (LieSubmodule.toSubmodule_injective h))
    have hp0 : p u = 0 := LieModuleHom.mem_ker.mp hu
    have hq0 : q u ≠ 0 := by
      intro h
      exact hu0 (Subtype.ext (Prod.ext hp0 h))
    obtain ⟨y, hy⟩ := surjective_lieModuleHom_of_nonzero (q.comp p.ker.incl) ⟨u, hu⟩ hq0 w
    have hy1 : p y.val = 0 := LieModuleHom.mem_ker.mp y.property
    have hy2 : q y.val = w := hy
    have hy' : (y.val : V × W) = (0, w) := Prod.ext hy1 hy2
    obtain ⟨c, hc⟩ := hpair y.val (by
      rw [hy']
      exact Prod.ext (by change ⁅H, (0 : V)⁆ = z • (0 : V); simp) hHw)
    rw [hy'] at hc
    have hc0 := (smul_eq_zero.mp (congrArg Prod.fst hc : c • v = 0)).resolve_right hv
    exact hw (by simpa [hc0] using (congrArg Prod.snd hc : c • w = w).symm)
  let ep : N ≃ₗ⁅ℂ,L⁆ V :=
    { p, LinearEquiv.ofBijective p.toLinearMap ⟨hpinj, hp⟩ with }
  letI : LieModule.IsIrreducible ℂ L N :=
    (LieSubmodule.orderIsoMapComap ep).isSimpleOrder
  have hqinj : Function.Injective q := (LieModuleHom.ker_eq_bot q).mp
    ((eq_bot_or_eq_top q.ker).resolve_right fun h ↦ hw (by
      have hx : x ∈ q.ker := h.symm ▸ LieSubmodule.mem_top x
      exact LieModuleHom.mem_ker.mp hx))
  let eq : N ≃ₗ⁅ℂ,L⁆ W :=
    { q, LinearEquiv.ofBijective q.toLinearMap ⟨hqinj, hq⟩ with }
  refine ⟨ep.symm.trans eq, ?_⟩
  change eq (ep.symm (ep x)) = w
  rw [ep.symm_apply_apply]
  rfl

end HighestWeightComparison

/-- The ordinary weights of an irreducible module generated from a Cartan
weight vector by negative weight operators lie below its weight in the
additive monoid generated by the corresponding positive weights.

Blueprint: unitary_shimura.highest_weight_lowering
-/
theorem highestWeight_sub_weight_mem_closure_of_negative_generation
    [LieModule.IsIrreducible ℂ L V]
    (h n b : LieSubalgebra ℂ L) [LieRing.IsNilpotent h]
    (hspan : n.toSubmodule ⊔ b.toSubmodule = ⊤)
    {J : Type*} (α : J → Module.Dual ℂ h)
    (hn : n.toSubmodule ≤
      ⨆ j, (LieModule.weightSpace L (fun H : h ↦ -(α j H))).toSubmodule)
    (highest : Module.Dual ℂ h) (v : V) (hv : v ≠ 0)
    (hvWeight : v ∈ LieModule.weightSpace V (highest : h → ℂ))
    (hbv : ∀ Y ∈ b, ∃ c : ℂ, ⁅Y, v⁆ = c • v)
    (ξ : Module.Dual ℂ h) (hξ : LieModule.weightSpace V (ξ : h → ℂ) ≠ ⊥) :
    highest - ξ ∈ AddSubmonoid.closure (Set.range α) := by
  let C := AddSubmonoid.closure (Set.range α)
  let S : Submodule ℂ V :=
    ⨆ c : C, (LieModule.weightSpace V ((highest - (c : Module.Dual ℂ h)) : h → ℂ)).toSubmodule
  have hstep (j : J) (X : L)
      (hX : X ∈ LieModule.weightSpace L (fun H : h ↦ -(α j H))) :
      ∀ w ∈ S, ⁅X, w⁆ ∈ S := by
    have hs : S ≤ S.comap (LieModule.toEnd ℂ L V X) := by
      apply iSup_le
      intro c w hw
      change ⁅X, w⁆ ∈ S
      have hc : (c : Module.Dual ℂ h) + α j ∈ C :=
        C.add_mem c.property (AddSubmonoid.subset_closure ⟨j, rfl⟩)
      let c' : C := ⟨(c : Module.Dual ℂ h) + α j, hc⟩
      apply (le_iSup (fun d : C ↦
        (LieModule.weightSpace V ((highest - (d : Module.Dual ℂ h)) : h → ℂ)).toSubmodule) c')
      have hm := lie_mem_weightSpace_sub h (α j)
        (highest - (c : Module.Dual ℂ h)) X w hX hw
      apply (LieModule.mem_weightSpace _ _).mpr
      intro H
      change ⁅(H : L), ⁅X, w⁆⁆ = (highest H - ((c : Module.Dual ℂ h) H + α j H)) • ⁅X, w⁆
      have hH := (LieModule.mem_weightSpace _ _).mp hm H
      change ⁅(H : L), ⁅X, w⁆⁆ =
        ((highest - (c : Module.Dual ℂ h) - α j) H) • ⁅X, w⁆ at hH
      simpa only [LinearMap.sub_apply, sub_add_eq_sub_sub] using hH
    exact fun w hw ↦ hs hw
  let P : Submodule ℂ L :=
    { carrier := {X | ∀ w ∈ S, ⁅X, w⁆ ∈ S}
      zero_mem' := by intro w _; simpa only [zero_lie] using S.zero_mem
      add_mem' := by
        intro X Y hX hY w hw
        rw [add_lie]
        exact S.add_mem (hX w hw) (hY w hw)
      smul_mem' := by
        intro c X hX w hw
        rw [smul_lie]
        exact S.smul_mem c (hX w hw) }
  have hnP : n.toSubmodule ≤ P :=
    hn.trans (iSup_le fun j X hX ↦ hstep j X hX)
  let N : LieSubmodule ℂ n V :=
    { S with lie_mem := fun {X w} hw ↦ hnP X.property w hw }
  have hvN : v ∈ N := by
    apply (le_iSup (fun c : C ↦
      (LieModule.weightSpace V ((highest - (c : Module.Dual ℂ h)) : h → ℂ)).toSubmodule) 0)
    apply (LieModule.mem_weightSpace _ _).mpr
    intro H
    change ⁅H, v⁆ = (highest H - (((0 : C) : Module.Dual ℂ h) H)) • v
    have hzero : (((0 : C) : Module.Dual ℂ h) H) = 0 := rfl
    rw [hzero, sub_zero]
    exact (LieModule.mem_weightSpace _ _).mp hvWeight H
  have hle : (LieSubmodule.lieSpan ℂ n ({v} : Set V)).toSubmodule ≤ S := by
    change LieSubmodule.lieSpan ℂ n ({v} : Set V) ≤ N
    exact LieSubmodule.lieSpan_le.mpr (Set.singleton_subset_iff.mpr hvN)
  have hS : S = ⊤ := by
    apply top_unique
    simpa only [lieSpan_eq_top_of_complementary_eigenvector n b hspan v hv hbv] using hle
  by_contra hbad
  let B : Set (Module.Dual ℂ h) := {χ | highest - χ ∈ C}
  have hi : iSupIndep (fun χ : Module.Dual ℂ h ↦
      LieModule.genWeightSpace V (χ : h → ℂ)) :=
    (LieModule.iSupIndep_genWeightSpace ℂ h V).comp DFunLike.coe_injective
  have hd := hi.disjoint_biSup (show ξ ∉ B from hbad)
  have hSG : S ≤ (⨆ χ ∈ B, LieModule.genWeightSpace V (χ : h → ℂ)).toSubmodule := by
    apply iSup_le
    intro c
    have hc : highest - (highest - (c : Module.Dual ℂ h)) ∈ C := by
      simpa only [sub_sub_cancel] using c.property
    have hcB : highest - (c : Module.Dual ℂ h) ∈ B := hc
    exact (LieModule.weightSpace_le_genWeightSpace V
      ((highest - (c : Module.Dual ℂ h)) : h → ℂ)).trans
      (le_iSup_of_le (highest - (c : Module.Dual ℂ h)) (le_iSup_of_le hcB le_rfl))
  have hd' : Disjoint (LieModule.weightSpace V (ξ : h → ℂ)).toSubmodule S :=
    (LieSubmodule.disjoint_toSubmodule.mpr hd).mono
      (LieModule.weightSpace_le_genWeightSpace V (ξ : h → ℂ)) hSG
  have hz : LieModule.weightSpace V (ξ : h → ℂ) = ⊥ := by
    apply LieSubmodule.toSubmodule_injective
    simpa only [hS, disjoint_top, LieSubmodule.bot_toSubmodule] using hd'
  exact hξ hz

/-- The usual Cartan-weight and positive-annihilation conditions imply
the weight subtraction property, using negative weight operators and
the triangular sum of the original Lie subalgebras.

Blueprint: unitary_shimura.highest_weight_lowering
-/
theorem highestWeight_sub_weight_mem_closure_of_annihilated_positive
    [LieModule.IsIrreducible ℂ L V]
    (h n p b : LieSubalgebra ℂ L) [LieRing.IsNilpotent h]
    (hspan : n.toSubmodule ⊔ b.toSubmodule = ⊤)
    (hb : b.toSubmodule = h.toSubmodule ⊔ p.toSubmodule)
    {J : Type*} (α : J → Module.Dual ℂ h)
    (hn : n.toSubmodule ≤
      ⨆ j, (LieModule.weightSpace L (fun H : h ↦ -(α j H))).toSubmodule)
    (highest : Module.Dual ℂ h) (v : V) (hv : v ≠ 0)
    (hvWeight : v ∈ LieModule.weightSpace V (highest : h → ℂ))
    (hpv : ∀ X ∈ p, ⁅X, v⁆ = 0)
    (ξ : Module.Dual ℂ h) (hξ : LieModule.weightSpace V (ξ : h → ℂ) ≠ ⊥) :
    highest - ξ ∈ AddSubmonoid.closure (Set.range α) := by
  apply highestWeight_sub_weight_mem_closure_of_negative_generation
    h n b hspan α hn highest v hv hvWeight _ ξ hξ
  intro Y hY
  have hm : Y ∈ h.toSubmodule ⊔ p.toSubmodule := hb ▸ hY
  obtain ⟨H, hH, X, hX, hHX⟩ := Submodule.mem_sup.mp hm
  refine ⟨highest ⟨H, hH⟩, ?_⟩
  rw [← hHX, add_lie, hpv X hX, add_zero]
  exact (LieModule.mem_weightSpace _ _).mp hvWeight ⟨H, hH⟩

end Langlands.RealCoveringGroups
