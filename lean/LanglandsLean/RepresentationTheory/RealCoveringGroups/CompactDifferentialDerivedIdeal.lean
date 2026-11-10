import LanglandsLean.RepresentationTheory.RealCoveringGroups.ReductiveRootNormalization
import LanglandsLean.RepresentationTheory.RealCoveringGroups.AmbientRootNormalization
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CartanDecomposition
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ComplexCartanRootSpaces
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SimultaneousCayleyCartan
import Mathlib.Tactic.Module

/-!
# The original compact differential and the actual derived inclusion

Home node: unitary_shimura.compact_differential_derived_ideal.
The differential is restricted only in its codomain. Its values, Cartan
inverse image, and complexification retain their original formulas.
Draft: verification is deferred until the final proof sources are ready.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false

open LieAlgebra LieModule Langlands.RootData
open scoped TensorProduct

namespace Langlands.RealCoveringGroups

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
  [HasCentralRadical ℝ L]

/-- The center hypothesis follows from the original negated split Cartan.

Blueprint: unitary_shimura.compact_differential_derived_ideal
-/
theorem neg_on_center_of_neg_on_cartan (θ : L ≃ₗ⁅ℝ⁆ L)
    (a : LieSubalgebra ℝ L) [a.IsCartanSubalgebra]
    (ha : ∀ X : a, θ (X : L) = -(X : L)) :
    ∀ Z ∈ center ℝ L, θ Z = -Z := by
  intro Z hZ
  exact ha ⟨Z, center_le_of_isCartanSubalgebra a hZ⟩

/-- The fixed algebra lies in the actual derived ideal when the original
involution acts by minus one on the center.

Blueprint: unitary_shimura.compact_differential_derived_ideal
-/
theorem fixedLieSubalgebra_le_derivedSeries_of_neg_on_center
    (θ : L ≃ₗ⁅ℝ⁆ L) (hZ : ∀ Z ∈ center ℝ L, θ Z = -Z) :
    (fixedLieSubalgebra θ).toSubmodule ≤ (derivedSeries ℝ L 1).toSubmodule := by
  intro X hX
  let D := derivedSeries ℝ L 1
  have htop : X ∈ (center ℝ L).toSubmodule ⊔ D.toSubmodule := by
    rw [center_sup_derived_toSubmodule]
    exact Submodule.mem_top
  obtain ⟨Z, hZmem, Y, hY, hsum⟩ := Submodule.mem_sup.mp htop
  have hθY : θ Y ∈ D := (LieIdeal.derivedSeries_map_le (f := θ.toLieHom) 1)
    (LieIdeal.mem_map hY)
  have hfixed := (mem_fixedLieSubalgebra θ X).mp hX
  have htwice : (2 : ℝ) • X = Y + θ Y := by
    have he := congrArg θ hsum
    rw [map_add, hZ Z hZmem, hfixed] at he
    calc
      (2 : ℝ) • X = X + X := two_smul ℝ X
      _ = (Z + Y) + (-Z + θ Y) := congrArg₂ (· + ·) hsum.symm he.symm
      _ = Y + θ Y := by abel
  have hm : (2 : ℝ) • X ∈ D := htwice ▸ D.add_mem hY hθY
  have hm' := D.smul_mem (2⁻¹ : ℝ) hm
  simpa only [smul_smul, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_smul] using hm'

/-- The same actual differential factors uniquely through the actual
derived ideal, preserving its fixed range and every Cartan inverse image.

Blueprint: unitary_shimura.compact_differential_derived_ideal
-/
theorem exists_compact_differential_derived
    {U : Type*} [LieRing U] [LieAlgebra ℝ U]
    (θ : L ≃ₗ⁅ℝ⁆ L) (hZ : ∀ Z ∈ center ℝ L, θ Z = -Z)
    (d : U →ₗ⁅ℝ⁆ L) (hd : Function.Injective d)
    (hr : LinearMap.range d.toLinearMap = (fixedLieSubalgebra θ).toSubmodule) :
    ∃ d' : U →ₗ⁅ℝ⁆ derivedSeries ℝ L 1,
      (∀ X, (d' X : L) = d X) ∧ Function.Injective d' ∧
      LinearMap.range d'.toLinearMap =
        (fixedLieSubalgebra (derivedLieEquiv θ)).toSubmodule ∧
      (∀ b : LieSubalgebra ℝ L,
        b.comap d = (b.comap (derivedSeries ℝ L 1).incl).comap d') ∧
      (∀ e : U →ₗ⁅ℝ⁆ derivedSeries ℝ L 1,
        (∀ X, (e X : L) = d X) → e = d') ∧
      ∀ X : ℂ ⊗[ℝ] U,
        (derivedSeries ℝ L 1).incl.toLinearMap.baseChange ℂ
          (d'.toLinearMap.baseChange ℂ X) = d.toLinearMap.baseChange ℂ X := by
  let D := derivedSeries ℝ L 1
  have hfixed (X : U) : d X ∈ fixedLieSubalgebra θ := by
    change d X ∈ (fixedLieSubalgebra θ).toSubmodule
    rw [← hr]
    exact ⟨X, rfl⟩
  have hderived (X : U) : d X ∈ D :=
    fixedLieSubalgebra_le_derivedSeries_of_neg_on_center θ hZ (hfixed X)
  let d' : U →ₗ⁅ℝ⁆ D :=
    { toFun := fun X ↦ ⟨d X, hderived X⟩
      map_add' := fun X Y ↦ Subtype.ext (d.map_add X Y)
      map_smul' := fun c X ↦ Subtype.ext (d.map_smul c X)
      map_lie' := fun {X Y} ↦ Subtype.ext (d.map_lie X Y) }
  refine ⟨d', fun _ ↦ rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro X Y he
    exact hd (congrArg Subtype.val he)
  · ext Y
    constructor
    · rintro ⟨X, rfl⟩
      apply (mem_fixedLieSubalgebra (derivedLieEquiv θ) (d' X)).mpr
      exact Subtype.ext ((mem_fixedLieSubalgebra θ (d X)).mp (hfixed X))
    · intro hY
      have hY' : (Y : L) ∈ (fixedLieSubalgebra θ).toSubmodule := by
        apply (mem_fixedLieSubalgebra θ (Y : L)).mpr
        exact congrArg Subtype.val
          ((mem_fixedLieSubalgebra (derivedLieEquiv θ) Y).mp hY)
      rw [← hr] at hY'
      obtain ⟨X, hX⟩ := hY'
      exact ⟨X, Subtype.ext hX⟩
  · intro b
    rfl
  · intro e he
    apply LieHom.ext
    intro X
    exact Subtype.ext (he X)
  · intro X
    induction X using TensorProduct.induction_on with
    | zero => simp
    | tmul c X => rfl
    | add X Y hX hY => simp only [map_add, hX, hY]

/-- The self-centralizing fixed-part condition passes to the actual
derived Cartan, without replacing the original fixed algebra.

Blueprint: unitary_shimura.compact_differential_derived_ideal
-/
theorem fixedPart_centralizes_iff_mem_derivedCartan
    (θ : L ≃ₗ⁅ℝ⁆ L) (hZ : ∀ Z ∈ center ℝ L, θ Z = -Z)
    (b : LieSubalgebra ℝ L)
    (hcent : ∀ x : fixedLieSubalgebra θ,
      (∀ y ∈ b ⊓ fixedLieSubalgebra θ, ⁅(x : L), y⁆ = 0) ↔ (x : L) ∈ b) :
    let D := derivedSeries ℝ L 1
    let b' := b.comap D.incl
    ∀ x : fixedLieSubalgebra (derivedLieEquiv θ),
      (∀ y ∈ b' ⊓ fixedLieSubalgebra (derivedLieEquiv θ),
        ⁅(x : D), y⁆ = 0) ↔ (x : D) ∈ b' := by
  intro D b' x
  have hxfixed : ((x : D) : L) ∈ fixedLieSubalgebra θ := by
    apply (mem_fixedLieSubalgebra θ _).mpr
    exact congrArg Subtype.val
      ((mem_fixedLieSubalgebra (derivedLieEquiv θ) (x : D)).mp x.property)
  let x₀ : fixedLieSubalgebra θ := ⟨((x : D) : L), hxfixed⟩
  constructor
  · intro hx
    apply (hcent x₀).mp
    intro y hy
    have hyd : y ∈ D :=
      fixedLieSubalgebra_le_derivedSeries_of_neg_on_center θ hZ hy.2
    let y' : D := ⟨y, hyd⟩
    have hyfixed : y' ∈ fixedLieSubalgebra (derivedLieEquiv θ) := by
      apply (mem_fixedLieSubalgebra (derivedLieEquiv θ) y').mpr
      exact Subtype.ext ((mem_fixedLieSubalgebra θ y).mp hy.2)
    have he := hx y' ⟨hy.1, hyfixed⟩
    exact congrArg Subtype.val he
  · intro hx y hy
    apply Subtype.ext
    apply (hcent x₀).mpr hx
    refine ⟨hy.1, ?_⟩
    apply (mem_fixedLieSubalgebra θ (y : L)).mpr
    exact congrArg Subtype.val
      ((mem_fixedLieSubalgebra (derivedLieEquiv θ) y).mp hy.2)

/-- The original ambient Killing form is negative on the original
fixed algebra, although it may be degenerate on the split center.

Blueprint: unitary_shimura.compact_differential_derived_ideal
-/
theorem killingForm_neg_on_fixed_of_reductive
    (θ : L ≃ₗ⁅ℝ⁆ L) (hZ : ∀ Z ∈ center ℝ L, θ Z = -Z)
    (hθ : IsCartanInvolution (derivedLieEquiv θ))
    (X : L) (hX : X ∈ fixedLieSubalgebra θ) (hne : X ≠ 0) :
    killingForm ℝ L X X < 0 := by
  let D := derivedSeries ℝ L 1
  let : IsKilling ℝ D := isKilling_derivedSeries
  let x : D := ⟨X, fixedLieSubalgebra_le_derivedSeries_of_neg_on_center θ hZ hX⟩
  have hx : x ∈ fixedLieSubalgebra (derivedLieEquiv θ) := by
    apply (mem_fixedLieSubalgebra (derivedLieEquiv θ) x).mpr
    exact Subtype.ext ((mem_fixedLieSubalgebra θ X).mp hX)
  have hxne : x ≠ 0 := fun hz ↦ hne (congrArg Subtype.val hz)
  have h := hθ.killingForm_neg hx hxne
  rw [LieIdeal.killingForm_eq] at h
  exact h

/-- The whole original reductive Cartan is the centralizer of its
maximal compact part. Central directions are retained in this equality.

Blueprint: unitary_shimura.compact_differential_derived_ideal
-/
theorem centralizes_fixedPart_iff_mem_of_reductive_selfCentralizing_fixedPart
    (θ : L ≃ₗ⁅ℝ⁆ L) (hZ : ∀ Z ∈ center ℝ L, θ Z = -Z)
    (hθ : IsCartanInvolution (derivedLieEquiv θ))
    (b : LieSubalgebra ℝ L) [b.IsCartanSubalgebra]
    (hcent : ∀ x : fixedLieSubalgebra θ,
      (∀ y ∈ b ⊓ fixedLieSubalgebra θ, ⁅(x : L), y⁆ = 0) ↔ (x : L) ∈ b)
    (X : L) :
    (∀ Y ∈ b ⊓ fixedLieSubalgebra θ, ⁅X, Y⁆ = 0) ↔ X ∈ b := by
  let D := derivedSeries ℝ L 1
  let : IsKilling ℝ D := isKilling_derivedSeries
  let b' := b.comap D.incl
  let : b'.IsCartanSubalgebra := isCartanSubalgebra_comap_derivedSeries b
  have hc := centralizes_fixedPart_iff_mem_of_selfCentralizing_fixedPart
    (derivedLieEquiv θ) hθ b'
      (fixedPart_centralizes_iff_mem_derivedCartan θ hZ b hcent)
  have hzlie (Z : L) (hZ : Z ∈ center ℝ L) (Y : L) : ⁅Z, Y⁆ = 0 := by
    rw [← lie_skew, (mem_maxTrivSubmodule ℝ L L Z).mp hZ Y, neg_zero]
  constructor
  · intro hX
    have hm : X ∈ (center ℝ L).toSubmodule ⊔ D.toSubmodule := by
      rw [center_sup_derived_toSubmodule]
      exact Submodule.mem_top
    obtain ⟨Z, hZmem, Y, hY, hXY⟩ := Submodule.mem_sup.mp hm
    let y : D := ⟨Y, hY⟩
    have hy : y ∈ b' := by
      apply (hc y).mp
      intro W hW
      have hWfixed : (W : L) ∈ fixedLieSubalgebra θ := by
        apply (mem_fixedLieSubalgebra θ (W : L)).mpr
        exact congrArg Subtype.val
          ((mem_fixedLieSubalgebra (derivedLieEquiv θ) W).mp hW.2)
      have hh := hX (W : L) ⟨hW.1, hWfixed⟩
      rw [← hXY, add_lie, hzlie Z hZmem, zero_add] at hh
      exact Subtype.ext hh
    rw [← hXY]
    exact b.add_mem (center_le_of_isCartanSubalgebra b hZmem) hy
  · intro hX Y hY
    obtain ⟨Z, hZmem, W, hW, hXW⟩ :=
      exists_mem_center_add_mem_cartan_comap b D center_sup_derived_toSubmodule ⟨X, hX⟩
    let y : D := ⟨Y, fixedLieSubalgebra_le_derivedSeries_of_neg_on_center θ hZ hY.2⟩
    have hWy : ⁅W, y⁆ = 0 := congrArg (fun z : b' ↦ (z : D))
      (trivial_lie_zero b' b' (⟨W, hW⟩ : b') (⟨y, hY.1⟩ : b'))
    change X = Z + (W : L) at hXW
    rw [hXW, add_lie, hzlie Z hZmem, zero_add]
    exact congrArg Subtype.val hWy

end Langlands.RealCoveringGroups
