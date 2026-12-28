import LanglandsLean.RepresentationTheory.HarishChandra.HighestWeights.VermaHighestQuotient
import LanglandsLean.RepresentationTheory.HarishChandra.HighestWeights.FiniteVermaQuotient
import LanglandsLean.RepresentationTheory.HarishChandra.HighestWeights.VermaSingularVectors

/-!
# The dominant Verma quotient

The quotient by the simple-root lowering powers of the inducing
vector is finite-dimensional and retains its highest vector.
-/

noncomputable section

open LieAlgebra LieModule

namespace Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g]

section SimpleRoots

variable [Module.Finite ℂ g] [IsKilling ℂ g]

local notation "U" => UniversalEnvelopingAlgebra ℂ g
local notation "ι" => UniversalEnvelopingAlgebra.ι ℂ

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1250000 in
private theorem exists_simpleRoot_singular_family_of_borel_lines
    {V : Type*} [AddCommGroup V] [Module ℂ V] [Module U V] [IsScalarTower ℂ U V]
    [SMulCommClass U ℂ V]
    (h : LieSubalgebra ℂ g) [h.IsCartanSubalgebra] (H : h)
    (hreg : ∀ α : h.root, (α.1 H).re ≠ 0) (χ : Module.Dual ℂ h)
    {S : Type*} (simple : S → h.root)
    (hspos : ∀ s, 0 < ((simple s).1 H).re)
    (hsimple : ∀ (s : S) (β γ : h.root), 0 < (β.1 H).re → 0 < (γ.1 H).re →
      ((simple s).1 : Module.Dual ℂ h) ≠ (β.1 : Module.Dual ℂ h) + (γ.1 : Module.Dual ℂ h))
    (m : S → ℕ) (hm : ∀ s, χ (IsKilling.coroot (simple s).1) = (m s : ℂ))
    (v : V) (hHv : ∀ Y : h, ι (Y : g) • v = χ Y • v) :
    let b := nonnegativeRootSubalgebra h H
    let p := positiveRootSubalgebra h H
    let n := positiveRootSubalgebra h (-H)
    let ξ (s : S) := χ - ((m s : ℂ) + 1) • ((simple s).1 : Module.Dual ℂ h)
    (∀ X : p, ι (X : g) • v = 0) →
    ∃ F : S → n,
        (∀ s, F s ≠ 0 ∧ (F s : g) ∈ rootSpace h (-((simple s).1 : h → ℂ))) ∧
        (∀ s, (ξ s H).re < (χ H).re) ∧
        let w (s : S) := (ι (F s : g)) ^ (m s + 1) • v
        (∀ s, ι (H : g) • w s = ξ s H • w s) ∧
          ∀ s (X : b), ∃ c : ℂ, ι (X : g) • w s = c • w s := by
  classical
  intro b p n ξ hPv
  have hSing (s : S) : ∃ F : n, (F ≠ 0 ∧ (F : g) ∈ rootSpace h (-((simple s).1 : h → ℂ))) ∧
      let w : V := (ι (F : g)) ^ (m s + 1) • v
      (∀ X : p, ι (X : g) • w = 0) ∧ ∀ Y : h, ι (Y : g) • w = ξ s Y • w := by
    obtain ⟨F, hF, hFr, hP, hH⟩ :=
      exists_simpleRoot_singular_weight (V := V) h H hreg (simple s) (hspos s) (hsimple s) χ (m s) (hm s) v hHv hPv
    exact ⟨F, ⟨hF, hFr⟩, hP, hH⟩
  choose F hF hFP hFH using hSing
  let w (s : S) : V := (ι (F s : g)) ^ (m s + 1) • v
  have hreg' (a : Module.Dual ℂ h) (ha : rootSpace h (a : h → ℂ) ≠ ⊥)
      (he : (a H).re = 0) : a = 0 := by
    by_contra hn
    let β : Weight ℂ h g := ⟨a, ha⟩
    have hβ : β.IsNonZero := fun hz ↦ hn (DFunLike.coe_injective hz)
    let γ : h.root := ⟨β, by simpa [LieSubalgebra.root] using hβ⟩
    exact hreg γ he
  have hsum : b.toSubmodule = h.toSubmodule ⊔ p.toSubmodule :=
    nonnegative_rootSubalgebra_eq_cartan_sup_positive h H hreg'
  have hwB (s : S) (X : b) : ∃ c : ℂ, ι (X : g) • w s = c • w s := by
    have hx : (X : g) ∈ h.toSubmodule ⊔ p.toSubmodule := hsum ▸ X.property
    obtain ⟨Y, hY, A, hA, he⟩ := Submodule.mem_sup.mp hx
    let Yh : h := ⟨Y, hY⟩
    let Ap : p := ⟨A, hA⟩
    refine ⟨ξ s Yh, ?_⟩
    rw [← he, map_add, add_smul, hFH s Yh, hFP s Ap, add_zero]
  have hξ (s : S) : (ξ s H).re < (χ H).re := by
    change (χ H - ((m s : ℂ) + 1) * (simple s).1 H).re < (χ H).re
    rw [Complex.sub_re]
    apply sub_lt_self
    have hp' : 0 < ((simple s).1 H).re := hspos s
    have hreal : ((((m s : ℂ) + 1) * (simple s).1 H).re) = ((m s : ℝ) + 1) * ((simple s).1 H).re := by
      simp [Complex.mul_re, Complex.add_re, Complex.add_im]
    rw [hreal]
    exact mul_pos (by positivity) hp'
  exact ⟨F, hF, hξ, fun s ↦ hFH s H, hwB⟩

set_option backward.isDefEq.respectTransparency false in
omit [Module.Finite ℂ g] [IsKilling ℂ g] in
private theorem inducing_line_positive_root_action
    (b p : LieSubalgebra ℂ g) (hp : p ≤ b)
    (d : b →ₗ⁅ℂ⁆ Module.End ℂ ℂ)
    (hdp : ∀ X : p, d (p.inclusion hp X) 1 = 0) (X : p) :
    ι (X : g) • compactLieInducedGenerator b d 1 = 0 := by
  have he := compactLieInducedGenerator_intertwines b d (p.inclusion hp X) 1
  rw [hdp X, map_zero] at he
  exact he

set_option backward.isDefEq.respectTransparency false in
omit [Module.Finite ℂ g] [IsKilling ℂ g] in
private theorem inducing_line_cartan_weight
    (h b : LieSubalgebra ℂ g) (hb : h ≤ b)
    (d : b →ₗ⁅ℂ⁆ Module.End ℂ ℂ) (χ : Module.Dual ℂ h)
    (hχ : ∀ Y : h, d (h.inclusion hb Y) 1 = χ Y) (Y : h) :
    ι (Y : g) • compactLieInducedGenerator b d 1 = χ Y • compactLieInducedGenerator b d 1 := by
  have he := compactLieInducedGenerator_intertwines b d (h.inclusion hb Y) 1
  rw [hχ Y] at he
  change ι (Y : g) • compactLieInducedGenerator b d 1 =
    compactLieInducedGenerator b d (χ Y) at he
  rw [he]
  simpa only [smul_eq_mul, mul_one] using (compactLieInducedGenerator b d).map_smul (χ Y) 1

set_option backward.isDefEq.respectTransparency false in
private theorem simpleRoot_singular_family_on_inducing_line
    (h : LieSubalgebra ℂ g) [h.IsCartanSubalgebra] (H : h)
    (hreg : ∀ a : h.root, (a.1 H).re ≠ 0) (χ : Module.Dual ℂ h)
    {S : Type*} (simple : S → h.root)
    (hspos : ∀ s, 0 < ((simple s).1 H).re)
    (hsimple : ∀ (s : S) (β γ : h.root), 0 < (β.1 H).re → 0 < (γ.1 H).re →
      ((simple s).1 : Module.Dual ℂ h) ≠ (β.1 : Module.Dual ℂ h) + (γ.1 : Module.Dual ℂ h))
    (m : S → ℕ) (hm : ∀ s, χ (IsKilling.coroot (simple s).1) = (m s : ℂ))
    (hb : h ≤ nonnegativeRootSubalgebra h H)
    (hp : positiveRootSubalgebra h H ≤ nonnegativeRootSubalgebra h H)
    (d : nonnegativeRootSubalgebra h H →ₗ⁅ℂ⁆ Module.End ℂ ℂ)
    (hχ : ∀ Y : h, d (h.inclusion hb Y) 1 = χ Y)
    (hdp : ∀ X : positiveRootSubalgebra h H,
      d ((positiveRootSubalgebra h H).inclusion hp X) 1 = 0) :
    let b := nonnegativeRootSubalgebra h H
    let n := positiveRootSubalgebra h (-H)
    let v := compactLieInducedGenerator b d 1
    let ξ (s : S) := χ - ((m s : ℂ) + 1) • ((simple s).1 : Module.Dual ℂ h)
    ∃ F : S → n,
      (∀ s, F s ≠ 0 ∧ (F s : g) ∈ rootSpace h (-((simple s).1 : h → ℂ))) ∧
      (∀ s, (ξ s H).re < (χ H).re) ∧
      let w (s : S) := (ι (F s : g)) ^ (m s + 1) • v
      (∀ s, ι (H : g) • w s = ξ s H • w s) ∧
        ∀ s (X : b), ∃ c : ℂ, ι (X : g) • w s = c • w s := by
  dsimp only
  exact exists_simpleRoot_singular_family_of_borel_lines
    (V := compactLieInducedModule (nonnegativeRootSubalgebra h H) d)
    h H hreg χ simple hspos hsimple m hm (compactLieInducedGenerator _ d 1)
    (inducing_line_cartan_weight h _ hb d χ hχ)
    (inducing_line_positive_root_action _ _ hp d hdp)

set_option backward.isDefEq.respectTransparency false in
private theorem inducing_vector_survives_borel_lines
    (h b : LieSubalgebra ℂ g) [h.IsCartanSubalgebra] (H : h) (hb : h ≤ b)
    (hc : IsCompl (positiveRootSubalgebra h (-H)).toSubmodule b.toSubmodule)
    (d : b →ₗ⁅ℂ⁆ Module.End ℂ ℂ) (χ : Module.Dual ℂ h)
    (hχ : ∀ Y : h, d (h.inclusion hb Y) 1 = χ Y)
    {S : Type*} (w : S → compactLieInducedModule b d) (ξ : S → ℂ)
    (hξ : ∀ s, (ξ s).re < (χ H).re)
    (hwH : ∀ s, ι (H : g) • w s = ξ s • w s)
    (hwB : ∀ s (X : b), ∃ c : ℂ, ι (X : g) • w s = c • w s) :
    let N := Submodule.span U (Set.range w)
    N.mkQ (compactLieInducedGenerator b d 1) ≠ 0 := by
  dsimp only
  obtain ⟨r, bp, weights, hweightsH, hweights⟩ := exists_negativeRootSubalgebra_weight_basis h H
  let bb := Module.finBasis ℂ b
  obtain ⟨l, hl⟩ := exists_highest_coordinate_on_lieInduced_quotient_of_borel_lines h b hb d χ hχ _
    hc bp bb weights hweights H (fun i ↦ (hweightsH i).le) w ξ hwH hwB hξ
  intro he
  rw [he, map_zero] at hl
  exact zero_ne_one hl

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1100000 in
private theorem exists_verma_quotient_highest_vector_for_simple_roots
    (h : LieSubalgebra ℂ g) [h.IsCartanSubalgebra] (H : h)
    (hreg : ∀ α : h.root, (α.1 H).re ≠ 0) (χ : Module.Dual ℂ h)
    {S : Type*} (simple : S → h.root)
    (hspos : ∀ s, ((simple s).1 H).re > 0)
    (hsimple : ∀ (s : S) (β γ : h.root), 0 < (β.1 H).re → 0 < (γ.1 H).re →
      ((simple s).1 : Module.Dual ℂ h) ≠ (β.1 : Module.Dual ℂ h) + (γ.1 : Module.Dual ℂ h))
    (m : S → ℕ) (hm : ∀ s, χ (IsKilling.coroot (simple s).1) = (m s : ℂ)) :
    let b := nonnegativeRootSubalgebra h H
    let p := positiveRootSubalgebra h H
    let n := positiveRootSubalgebra h (-H)
    ∀ (hb : h ≤ b) (hp : p ≤ b) (d : b →ₗ⁅ℂ⁆ Module.End ℂ ℂ),
      (∀ Y : h, d (h.inclusion hb Y) 1 = χ Y) →
      (∀ X : p, d (p.inclusion hp X) 1 = 0) →
    ∃ F : S → n, (∀ s, F s ≠ 0 ∧ (F s : g) ∈ rootSpace h (-((simple s).1 : h → ℂ))) ∧
        let v := compactLieInducedGenerator b d 1
        let w (s : S) := (ι (F s : g)) ^ (m s + 1) • v
        let N := Submodule.span U (Set.range w)
        N.mkQ v ≠ 0 := by
  dsimp only
  intro hb hp d hχ hdp
  have hc := isCompl_positive_nonpositive_rootSubalgebra h (-H)
  obtain ⟨F, hF, hξ, hwH, hwB⟩ :=
    simpleRoot_singular_family_on_inducing_line h H hreg χ simple hspos hsimple m hm hb hp d hχ hdp
  exact ⟨F, hF, inducing_vector_survives_borel_lines h _ H hb (by simpa only [neg_neg] using hc)
    d χ hχ _ _ hξ hwH hwB⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- A dominant integral inducing weight gives a nonzero finite
Verma quotient by its simple-root lowering-power relations.

Blueprint: unitary_shimura.infinitesimal_character
-/
theorem exists_nonzero_finite_verma_quotient_of_dominant_weight
    (h : LieSubalgebra ℂ g) [h.IsCartanSubalgebra] (H : h)
    (hreg : ∀ a : h.root, (a.1 H).re ≠ 0)
    (base : (IsKilling.rootSystem h).Base)
    (hbase : ∀ a : h.root, base.IsPos a ↔ 0 < (a.1 H).re)
    (χ : Module.Dual ℂ h)
    (m : base.support → ℕ) (hm : ∀ i : base.support, χ (IsKilling.coroot i.1.1) = (m i : ℂ)) :
    let b := nonnegativeRootSubalgebra h H
    let p := positiveRootSubalgebra h H
    let n := positiveRootSubalgebra h (-H)
    ∃ (hb : h ≤ b) (hp : p ≤ b) (d : b →ₗ⁅ℂ⁆ Module.End ℂ ℂ) (F : base.support → n),
      (∀ Y : h, d (h.inclusion hb Y) 1 = χ Y) ∧
      (∀ X : p, d (p.inclusion hp X) 1 = 0) ∧
      (∀ i, F i ≠ 0 ∧ (F i : g) ∈ rootSpace h (-(i.1.1 : h → ℂ))) ∧
      let v := compactLieInducedGenerator b d 1
      let w (i : base.support) := (ι (F i : g)) ^ (m i + 1) • v
      let N := Submodule.span U (Set.range w)
      N.mkQ v ≠ 0 ∧ Module.Finite ℂ (compactLieInducedModule b d ⧸ N) := by
  classical
  intro b p n
  have hspos (i : base.support) : 0 < (i.1.1 H).re :=
    (hbase i.1).mp (base.isPos_of_mem_support i.property)
  have hsimple (i : base.support) (β γ : h.root) (hβ : 0 < (β.1 H).re)
      (hγ : 0 < (γ.1 H).re) :
      (i.1.1 : Module.Dual ℂ h) ≠ (β.1 : Module.Dual ℂ h) + (γ.1 : Module.Dual ℂ h) := by
    intro he
    have h := base.height_add he
    rw [base.height_one_of_mem_support i.property] at h
    have hpβ : 0 < base.height β := (hbase β).mpr hβ
    have hpγ : 0 < base.height γ := (hbase γ).mpr hγ
    omega
  obtain ⟨hc, hb, hp, d, hχ₀, hp₀⟩ := exists_nonnegativeRootSubalgebra_inducing_action h H hreg χ
  have hχ (Y : h) : d (h.inclusion hb Y) 1 = χ Y := by
    simpa only [smul_eq_mul, mul_one] using hχ₀ Y (1 : ℂ)
  have hdp (X : p) : d (p.inclusion hp X) 1 = 0 := hp₀ X 1
  obtain ⟨F, hF, hsurv⟩ := exists_verma_quotient_highest_vector_for_simple_roots h H hreg
    χ Subtype.val hspos hsimple m hm hb hp d hχ hdp
  let v := compactLieInducedGenerator b d 1
  let w (i : base.support) := (ι (F i : g)) ^ (m i + 1) • v
  let N := Submodule.span U (Set.range w)
  have hc : IsCompl n.toSubmodule b.toSubmodule := by
    simpa only [neg_neg] using isCompl_positive_nonpositive_rootSubalgebra h (-H)
  have hN (i : base.support) : ∃ (X : g) (j : ℕ),
      X ≠ 0 ∧ X ∈ rootSpace h (-(i.1.1 : h → ℂ)) ∧ (ι X : U) ^ j • v ∈ N :=
    ⟨F i, m i + 1, fun he ↦ (hF i).1 (Subtype.ext he), (hF i).2,
      Submodule.subset_span ⟨i, rfl⟩⟩
  exact ⟨hb, hp, d, F, hχ, hdp, hF, hsurv,
    moduleFinite_lieInduced_quotient_of_simple_root_powers h b H hreg base hspos hb hp hc d χ hχ hdp N hN⟩

end SimpleRoots

end Langlands.RealCoveringGroups
