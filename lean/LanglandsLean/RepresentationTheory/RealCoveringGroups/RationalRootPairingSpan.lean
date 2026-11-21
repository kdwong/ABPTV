import LanglandsLean.RepresentationTheory.RealCoveringGroups.RationalRootPairingRestriction

/-! # Integral coroot spans and irreducibility under rational restriction

The nested rational-span carrier is compared to the original integral span by its
actual inclusion. This does not assert saturation in any algebraic cocharacter lattice.
-/

noncomputable section
namespace Langlands.RealCoveringGroups
open Set Submodule LinearMap
variable {I X Y : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
    (Q : RootPairing I ℝ X Y) [Q.IsRootSystem] [Q.IsCrystallographic]
local instance rationalSpanModuleX : Module ℚ X := Module.compHom X (algebraMap ℚ ℝ)
local instance rationalSpanModuleY : Module ℚ Y := Module.compHom Y (algebraMap ℚ ℝ)

local instance rationalSpanTowerX : IsScalarTower ℚ ℝ X :=
  IsScalarTower.of_algebraMap_smul (fun _ _ ↦ rfl)
local instance rationalSpanTowerY : IsScalarTower ℚ ℝ Y :=
  IsScalarTower.of_algebraMap_smul (fun _ _ ↦ rfl)

/-- Rational restriction does not change the integral coroot lattice; the
comparison is the actual nested-subtype inclusion. -/
theorem exists_rational_corootSpan_equiv :
    ∃ e : Q.restrictScalarsRat.corootSpan ℤ ≃ₗ[ℤ] Q.corootSpan ℤ,
      ∀ x, (e x : Y) = ((x : Submodule.span ℚ (Set.range Q.coroot)) : Y) := by
  let f : Submodule.span ℚ (Set.range Q.coroot) →ₗ[ℤ] Y :=
    (Submodule.span ℚ (Set.range Q.coroot)).subtype.restrictScalars ℤ
  let g := f.domRestrict (Q.restrictScalarsRat.corootSpan ℤ)
  have hg : Function.Injective g := by
    intro x y h
    exact Subtype.ext (Subtype.ext h)
  have hr : g.range = Q.corootSpan ℤ := by
    rw [LinearMap.range_domRestrict]
    change (Submodule.span ℤ (Set.range Q.restrictScalarsRat.coroot)).map f =
      Submodule.span ℤ (Set.range Q.coroot)
    rw [Submodule.map_span]
    congr 1
    ext y
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      exact ⟨i, rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨_, ⟨i, rfl⟩, rfl⟩
  let e := (LinearEquiv.ofInjective g hg).trans (LinearEquiv.ofEq _ _ hr)
  exact ⟨e, fun _ ↦ rfl⟩

/-- Irreducibility survives rational restriction; invariant subspaces are
controlled by the same orthogonality relations among roots. -/
theorem rationalRootPairing_isIrreducible [Q.IsIrreducible] [Nonempty I] :
    Q.restrictScalarsRat.IsIrreducible := by
  let P := Q.restrictScalarsRat
  let : Nontrivial (Submodule.span ℚ (Set.range Q.root)) := P.nontrivial
  apply RootPairing.IsIrreducible.mk' P
  intro q hq hne
  apply P.eq_top_of_mem_invtSubmodule_of_forall_eq_univ q hne hq
  intro Φ hΦ hroots hker
  have hzero (i j : I) (hi : i ∈ Φ) (hj : j ∉ Φ) : Q.pairing i j = 0 := by
    have hz : P.pairing i j = 0 := hker j hj (hroots ⟨i, hi, rfl⟩)
    have hc := Q.restrictScalars_pairing ℚ i j
    rw [show Q.restrictScalarsRat.pairing i j = 0 from hz, map_zero] at hc
    exact hc.symm
  have hspan : Submodule.span ℝ (Q.root '' Φ) = ⊤ := by
    apply Q.span_root_image_eq_top_of_forall_orthogonal Φ hΦ
    intro j hj i hi
    have hj' : j ∉ Φ := fun h ↦ hj (Submodule.subset_span ⟨j, h, rfl⟩)
    exact ⟨(Q.pairing_eq_zero_iff').mp (hzero i j hi hj'), hzero i j hi hj'⟩
  apply Set.eq_univ_of_forall
  intro j
  by_contra hj
  have hle : Submodule.span ℝ (Q.root '' Φ) ≤ LinearMap.ker (Q.coroot' j) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, hi, rfl⟩
    exact hzero i j hi hj
  have hz : Q.pairing j j = 0 := hle (hspan ▸ Submodule.mem_top)
  simp at hz

end Langlands.RealCoveringGroups



