import LanglandsLean.RepresentationTheory.RealCoveringGroups.RealPointsLieStructure
import LanglandsLean.AlgebraicGroups.ReductiveGroups.GeometricSubgroups
import LanglandsLean.AlgebraicGroups.ReductiveGroups.SplitMaximalTorus
import LanglandsLean.RepresentationTheory.RealCoveringGroups.Notation
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalRealLieSimplicity
import LanglandsLean.RepresentationTheory.RealCoveringGroups.GeometricBorelClosedness
import LanglandsLean.RepresentationTheory.RealCoveringGroups.UnipotentMatrixRepresentation
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SplitTorusMatrix
import LanglandsLean.RepresentationTheory.RealCoveringGroups.AlgebraicTorusRestriction
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Mul
import LanglandsLean.AlgebraicGroups.ReductiveGroups.GeometricBorelAutomorphism

/-!
# A stable split maximal torus in the original Borel

This statement records the exact remaining existence obligation for the full
original Section 5 extension theorem. The torus is constructed inside the given
Borel; its existence is not assumed in that original theorem.

Home node: `unitary_shimura.borel_cartan_comparison`.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme Opposite TauCeti
open LieAlgebra LieModule
open Langlands.AlgebraicGeometry Langlands.ReductiveGroups Langlands.Tori
open scoped CategoryTheory.MonObj ContDiff Manifold Matrix Matrix.Norms.Operator BigOperators

namespace Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing

attribute [local instance] originalRealLieSimplicityOver originalRealLieSimplicityGrpObj
  originalRealLieSimplicityTopology originalRealLieSimplicitySmooth
  originalRealLieSimplicityCharts originalRealLieSimplicityLieGroup originalRealLieSimplicityT2
  originalRealLieSimplicityRegularity originalRealLieSimplicityFinite
  originalRealLieSimplicityAlgClosure

attribute [local instance] matrixRepresentationPointTopology matrixRepresentationPointT2
  matrixRepresentationPointChart matrixRepresentationPointLieGroup matrixRepresentationComplete

local notation "RR" => CommRingCat.of ℝ
local notation "S" => Spec RR
local notation "pt" => specOver ℝ ℝ
local notation "Model" G:arg => (Fin (realPointsDimension (Over.left (Grp.X G))) → ℝ)
local notation "Chart" G:arg => 𝓘(ℝ, Model G)
local notation "Tangent" G:arg => GroupLieAlgebra (Chart G) (pt ⟶ Grp.X G)

set_option backward.isDefEq.respectTransparency false in
/-- The derivative of an actual unit-valued curve at the identity changes
sign under inversion. This is the Banach-algebra inverse derivative, not an
assumed Lie-group commutator comparison. -/
private theorem hasDerivAt_coe_units_inv_at_one
    {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
    (c : ℝ → Aˣ) (h0 : c 0 = 1) {X : A}
    (hc : HasDerivAt (fun t ↦ (c t : A)) X 0) :
    HasDerivAt (fun t ↦ (↑((c t)⁻¹) : A)) (-X : A) 0 := by
  have h := (hasFDerivAt_ringInverse (𝕜 := ℝ) (1 : Aˣ)).comp_hasDerivAt_of_eq
    (0 : ℝ) hc (by simp [h0])
  simpa [Function.comp_def, Ring.inverse_unit, ContinuousLinearMap.mulLeftRight_apply]
    using h

set_option backward.isDefEq.respectTransparency false in
/-- A finite-dimensional linear subspace contains every derivative of a
curve that takes values in it. Closedness is needed only for this linear
subspace, never for the possibly nonclosed group commutator subgroup. -/
private theorem mem_submodule_of_hasDerivAt
    {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    (P : Submodule ℝ A) [FiniteDimensional ℝ P]
    {c : ℝ → A} {X : A} (hc : HasDerivAt c X 0) (hP : ∀ t, c t ∈ P) : X ∈ P := by
  apply P.closed_of_finiteDimensional.mem_of_tendsto hc.tendsto_slope
  exact Filter.Eventually.of_forall fun t ↦
    P.smul_mem ((t - 0)⁻¹) (P.sub_mem (hP t) (hP 0))

open scoped commutatorElement in
set_option backward.isDefEq.respectTransparency false in
/-- Differentiating actual group commutator curves twice places the matrix
Lie bracket in the span of velocities of the actual commutator subgroup.
There is no assumed smooth structure on that subgroup. -/
private theorem lie_mem_span_commutator_velocities
    {A G : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
    [FiniteDimensional ℝ A] [Group G] (f : G →* Aˣ) (H : Subgroup G) {X Y : A}
    (hX : ∃ c : ℝ → G, c 0 = 1 ∧ (∀ t, c t ∈ H) ∧
      HasDerivAt (fun t ↦ (f (c t) : A)) X 0)
    (hY : ∃ c : ℝ → G, c 0 = 1 ∧ (∀ t, c t ∈ H) ∧
      HasDerivAt (fun t ↦ (f (c t) : A)) Y 0) :
    ⁅X, Y⁆ ∈ Submodule.span ℝ {Z : A | ∃ c : ℝ → G,
      c 0 = 1 ∧ (∀ t, c t ∈ ⁅H, H⁆) ∧
        HasDerivAt (fun t ↦ (f (c t) : A)) Z 0} := by
  let P := Submodule.span ℝ {Z : A | ∃ c : ℝ → G,
    c 0 = 1 ∧ (∀ t, c t ∈ ⁅H, H⁆) ∧
      HasDerivAt (fun t ↦ (f (c t) : A)) Z 0}
  obtain ⟨c, hc0, hcH, hc⟩ := hX
  obtain ⟨d, hd0, hdH, hd⟩ := hY
  have hdi := hasDerivAt_coe_units_inv_at_one (fun t ↦ f (d t))
    (by simp [hd0]) hd
  have hconj (a : G) (ha : a ∈ H) :
      (f a : A) * Y * (↑((f a)⁻¹) : A) - Y ∈ P := by
    let q (t : ℝ) := a * d t * a⁻¹ * (d t)⁻¹
    apply Submodule.subset_span
    refine ⟨q, by simp [q, hd0], ?_, ?_⟩
    · intro t
      simpa only [q, commutatorElement_def] using
        Subgroup.commutator_mem_commutator ha (hdH t)
    · have he := (((hd.const_mul (f a : A)).mul_const (↑((f a)⁻¹) : A)).mul hdi)
      have ha1 : (f a : A) * (↑((f a)⁻¹) : A) = 1 := Units.mul_inv _
      simp only [q, map_mul, map_inv, Units.val_mul]
      convert he using 1 <;> first | rfl | simp [hd0, ha1, sub_eq_add_neg]
  have hci := hasDerivAt_coe_units_inv_at_one (fun t ↦ f (c t))
    (by simp [hc0]) hc
  have he := (((hc.mul_const Y).mul hci).sub_const Y)
  have hbracket : HasDerivAt
      (fun t ↦ (f (c t) : A) * Y * (↑((f (c t))⁻¹) : A) - Y) ⁅X, Y⁆ 0 := by
    simpa [hc0, Ring.lie_def, sub_eq_add_neg] using he
  exact mem_submodule_of_hasDerivAt P hbracket (fun t ↦ hconj (c t) (hcH t))

open scoped commutatorElement in
set_option backward.isDefEq.respectTransparency false in
/-- The preceding commutator calculation extends to the spans of the
actual velocities by bilinearity of the original matrix Lie bracket. -/
private theorem lie_mem_span_commutator_of_mem_span_velocities
    {A G : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
    [FiniteDimensional ℝ A] [Group G] (f : G →* Aˣ) (H : Subgroup G) {X Y : A}
    (hX : X ∈ Submodule.span ℝ {Z : A | ∃ c : ℝ → G,
      c 0 = 1 ∧ (∀ t, c t ∈ H) ∧ HasDerivAt (fun t ↦ (f (c t) : A)) Z 0})
    (hY : Y ∈ Submodule.span ℝ {Z : A | ∃ c : ℝ → G,
      c 0 = 1 ∧ (∀ t, c t ∈ H) ∧ HasDerivAt (fun t ↦ (f (c t) : A)) Z 0}) :
    ⁅X, Y⁆ ∈ Submodule.span ℝ {Z : A | ∃ c : ℝ → G,
      c 0 = 1 ∧ (∀ t, c t ∈ ⁅H, H⁆) ∧
        HasDerivAt (fun t ↦ (f (c t) : A)) Z 0} := by
  induction hX, hY using Submodule.span_induction₂ with
  | mem_mem X Y hX hY => exact lie_mem_span_commutator_velocities f H hX hY
  | zero_left Y hY => simp
  | zero_right X hX => simp
  | add_left X Y Z hX hY hZ hXZ hYZ =>
    rw [add_lie]
    exact Submodule.add_mem _ hXZ hYZ
  | add_right X Y Z hX hY hZ hXY hXZ =>
    rw [lie_add]
    exact Submodule.add_mem _ hXY hXZ
  | smul_left r X Y hX hY hXY =>
    rw [smul_lie]
    exact Submodule.smul_mem _ r hXY
  | smul_right r X Y hX hY hXY =>
    rw [lie_smul]
    exact Submodule.smul_mem _ r hXY

set_option backward.isDefEq.respectTransparency false in
/-- A faithful Lie representation by actual velocities in a solvable unit
group is solvable. The induction compares the original Lie derived series
with spans of velocities in the original group derived series. -/
private theorem isSolvable_of_faithful_matrix_velocities
    {A G L : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
    [FiniteDimensional ℝ A] [Group G] [Group.IsSolvable G]
    [LieRing L] [LieAlgebra ℝ L]
    (f : G →* Aˣ) (ρ : L →ₗ⁅ℝ⁆ A) (hρ : Function.Injective ρ)
    (hcurve : ∀ X : L, ∃ c : ℝ → G, c 0 = 1 ∧
      HasDerivAt (fun t ↦ (f (c t) : A)) (ρ X) 0) : IsSolvable L := by
  let V (k : ℕ) : Submodule ℝ A := Submodule.span ℝ {Z : A | ∃ c : ℝ → G,
    c 0 = 1 ∧ (∀ t, c t ∈ _root_.derivedSeries G k) ∧
      HasDerivAt (fun t ↦ (f (c t) : A)) Z 0}
  have hderived (k : ℕ) :
      (LieAlgebra.derivedSeries ℝ L k).toSubmodule ≤ (V k).comap ρ.toLinearMap := by
    induction k with
    | zero =>
      intro X _
      obtain ⟨c, hc0, hc⟩ := hcurve X
      exact Submodule.subset_span ⟨c, hc0, fun t ↦ Subgroup.mem_top _, hc⟩
    | succ k ih =>
      rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
        LieSubmodule.lieIdeal_oper_eq_linear_span, Submodule.span_le]
      rintro _ ⟨X, Y, rfl⟩
      change ρ ⁅(X : L), (Y : L)⁆ ∈ V (k + 1)
      rw [ρ.map_lie]
      have hX : ρ (X : L) ∈ V k := ih X.property
      have hY : ρ (Y : L) ∈ V k := ih Y.property
      simpa only [V, _root_.derivedSeries_succ] using
        lie_mem_span_commutator_of_mem_span_velocities f (_root_.derivedSeries G k) hX hY
  obtain ⟨k, hk⟩ := Group.IsSolvable.solvable (G := G)
  have hV : V k = ⊥ := by
    apply le_antisymm ?_ bot_le
    apply Submodule.span_le.mpr
    rintro Z ⟨c, hc0, hcH, hc⟩
    have he : (fun t ↦ (f (c t) : A)) = fun _ ↦ (1 : A) := by
      funext t
      have hct : c t = 1 := Subgroup.mem_bot.mp (hk ▸ hcH t)
      simp [hct]
    rw [he] at hc
    change Z ∈ (⊥ : Submodule ℝ A)
    exact (Submodule.mem_bot (R := ℝ)).mpr (hc.unique (hasDerivAt_const (0 : ℝ) (1 : A)))
  apply (LieAlgebra.isSolvable_iff ℝ L).mpr
  refine ⟨k, le_antisymm ?_ bot_le⟩
  intro X hX
  apply (LieSubmodule.mem_bot X).mpr
  apply hρ
  rw [map_zero]
  have hmem : ρ X ∈ V k := hderived k hX
  simpa only [hV, Submodule.mem_bot] using hmem

set_option backward.isDefEq.respectTransparency false in
/-- A solvable finite-dimensional real Lie group has solvable actual Lie
algebra whenever an actual faithful smooth matrix representation is given.
Its exponential curves discharge the velocity hypothesis of the proved
derived-series bridge. -/
private theorem isSolvable_realLie_of_solvable_faithful_matrix
    {E H G A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H}
    [Group G] [TopologicalSpace G] [ChartedSpace H G] [LieGroup I ∞ G]
    [BoundarylessManifold I G] [T2Space G] [Group.IsSolvable G]
    [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A] [FiniteDimensional ℝ A]
    (f : G →* Aˣ) (hf : ContMDiff I 𝓘(ℝ, A) ∞ f) (hfi : Function.Injective f) :
    IsSolvable (GroupLieAlgebra I G) := by
  let e := LieGroups.unitsLieAlgebraEquiv (A := A)
  let ρ := e.toLieHom.comp (LieGroups.homLieHom f hf)
  have : Finite f.ker := by
    rw [f.ker_eq_bot_iff.mpr hfi]
    infer_instance
  have hρ : Function.Injective ρ :=
    e.injective.comp (injective_mfderiv_of_finite_ker f hf)
  apply isSolvable_of_faithful_matrix_velocities f ρ hρ
  intro X
  refine ⟨fun t ↦ lieGroupExp (I := I) (t • X), by simp [lieGroupExp_zero], ?_⟩
  have he (t : ℝ) : (f (lieGroupExp (I := I) (t • X)) : A) =
      NormedSpace.exp (t • ρ X) := by
    rw [lieGroupExp_naturality f hf, units_val_lieGroupExp]
    change NormedSpace.exp (ρ (t • X)) = _
    rw [map_smul]
  simp_rw [he]
  simpa using hasDerivAt_exp_smul_const (ρ X) (0 : ℝ)

set_option backward.isDefEq.respectTransparency false in
/-- The real Lie algebra of the actual smooth geometric Borel is solvable.
The geometric point-group definition first gives solvability of its real
points. Its algebraic closed immersion supplies a faithful smooth matrix
representation, to which the proved commutator-curve bridge applies. -/
theorem isSolvable_realLie_of_geometricBorel
    (G : Grp (Over S)) [IsAffine G.X.left]
    (B : Subobject G) (hB : IsGeometricBorelSubgroup ℝ ℂ G B) :
    letI : IsClosedImmersion B.arrow.hom.hom.left :=
      isClosedSubgroupScheme_of_geometricBorel G B hB
    letI : IsAffine (B : Grp (Over S)).X.left :=
      isAffine_of_isAffineHom B.arrow.hom.hom.left
    letI : Smooth (B : Grp (Over S)).X.hom :=
      (smooth_geometricallyConnected_of_geometricBorel G B hB).1
    IsSolvable (Tangent (B : Grp (Over S))) := by
  let C := (B : Grp (Over S))
  have : IsClosedImmersion B.arrow.hom.hom.left :=
    isClosedSubgroupScheme_of_geometricBorel G B hB
  have : IsAffine C.X.left := isAffine_of_isAffineHom B.arrow.hom.hom.left
  have : Smooth C.X.hom := (smooth_geometricallyConnected_of_geometricBorel G B hB).1
  let : IsAlgebraicGroup C.X.left S := {
    toIsAffineGroupScheme := { toGrpObj := C.grp, toIsAffineHom := inferInstance }
    toLocallyOfFiniteType := inferInstance }
  have : Group.IsSolvable (pt ⟶ C.X) := isSolvable_realPoints_of_geometricBorel G B hB
  obtain ⟨n, f, hf⟩ := exists_closedImmersion_generalLinear (k := ℝ) C.X.left
  have : IsClosedImmersion f.hom.hom.left := hf
  let R := generalLinearRealPointHom C.X.left n f
  have hs : ContMDiff (Chart C) 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ) ∞ R :=
    TauCeti.Lie.contMDiff_of_continuous_monoidHom R
      (continuous_generalLinearRealPointHom C.X.left n f)
  exact isSolvable_realLie_of_solvable_faithful_matrix R hs
    (injective_generalLinearRealPointHom C.X.left n f)

set_option backward.isDefEq.respectTransparency false in
/-- A solvable Lie subalgebra meets its Cartan transform in an abelian
subalgebra. The faithful negative-transpose realization supplies positivity;
involution stability alone would not imply the conclusion. -/
theorem isLieAbelian_inf_comap_of_negativeTranspose
    {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
    (τ : L ≃ₗ⁅ℝ⁆ L) (hτ : Function.Involutive τ)
    {n : ℕ} (ρ : L →ₗ⁅ℝ⁆ Matrix (Fin n) (Fin n) ℝ)
    (hρ : Function.Injective ρ) (hρτ : ∀ X, ρ (τ X) = -(ρ X)ᵀ)
    (b : LieSubalgebra ℝ L) [IsSolvable b] :
    IsLieAbelian ↥(b ⊓ b.comap τ.toLieHom) := by
  let a : LieSubalgebra ℝ L := b ⊓ b.comap τ.toLieHom
  have hstable (X : L) (hX : X ∈ a) : τ X ∈ a := by
    change X ∈ b ∧ τ X ∈ b at hX
    change τ X ∈ b ∧ τ (τ X) ∈ b
    exact ⟨hX.2, by simpa only [hτ X] using hX.1⟩
  have hmap : a.map τ.toLieHom = a := by
    ext X
    rw [LieSubalgebra.mem_map]
    constructor
    · rintro ⟨Y, hY, rfl⟩
      exact hstable Y hY
    · intro hX
      exact ⟨τ X, hstable X hX, hτ X⟩
  let e : a ≃ₗ⁅ℝ⁆ a := τ.ofSubalgebras a a hmap
  let r : a →ₗ⁅ℝ⁆ Matrix (Fin n) (Fin n) ℝ := ρ.comp a.incl
  have hr : Function.Injective r := hρ.comp Subtype.val_injective
  have hre (X : a) : r (e X) = -(r X)ᵀ := by
    change ρ (τ (X : L)) = -(ρ (X : L))ᵀ
    exact hρτ X
  have hpos := posDef_derived_cartanForm_of_faithful_matrix e r hr hre
  have : HasCentralRadical ℝ a := hasCentralRadical_of_posDef_derived_cartanForm e hpos
  have hi : Function.Injective (LieSubalgebra.inclusion
      (show a ≤ b from inf_le_left)) := LieSubalgebra.inclusion_injective _
  have : IsSolvable a := hi.lieAlgebra_isSolvable
  apply (isLieAbelian_iff_center_eq_top ℝ a).mpr
  rw [← radical_eq_center, radical_eq_top_of_isSolvable]

set_option backward.isDefEq.respectTransparency false in
/-- Every matrix in the solvable Cartan intersection commutes with its
transpose. This retains the original faithful representation, rather than
replacing the intersection by a diagonal matrix model. -/
private theorem commute_transpose_of_mem_solvable_cartan_intersection
    {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
    (τ : L ≃ₗ⁅ℝ⁆ L) (hτ : Function.Involutive τ)
    {n : ℕ} (ρ : L →ₗ⁅ℝ⁆ Matrix (Fin n) (Fin n) ℝ)
    (hρ : Function.Injective ρ) (hρτ : ∀ X, ρ (τ X) = -(ρ X)ᵀ)
    (b : LieSubalgebra ℝ L) [IsSolvable b]
    (X : L) (hX : X ∈ b ⊓ b.comap τ.toLieHom) :
    Commute (ρ X) (ρ X)ᵀ := by
  let a : LieSubalgebra ℝ L := b ⊓ b.comap τ.toLieHom
  have : IsLieAbelian a :=
    isLieAbelian_inf_comap_of_negativeTranspose τ hτ ρ hρ hρτ b
  let x : a := ⟨X, hX⟩
  have hτX : τ X ∈ a := by
    change X ∈ b ∧ τ X ∈ b at hX
    change τ X ∈ b ∧ τ (τ X) ∈ b
    exact ⟨hX.2, by simpa only [hτ X] using hX.1⟩
  let y : a := ⟨τ X, hτX⟩
  have hcenter : LieAlgebra.center ℝ a = ⊤ :=
    (isLieAbelian_iff_center_eq_top ℝ a).mp inferInstance
  have hy : y ∈ LieAlgebra.center ℝ a := by
    rw [hcenter]
    exact LieSubmodule.mem_top y
  have hxy : ⁅X, τ X⁆ = 0 :=
    congrArg (fun Z : a ↦ (Z : L)) ((mem_maxTrivSubmodule ℝ a a y).mp hy x)
  have hmat : ⁅ρ X, ρ (τ X)⁆ = 0 := by
    rw [← ρ.map_lie, hxy, map_zero]
  rw [hρτ, lie_neg, neg_eq_zero] at hmat
  exact commute_iff_lie_eq.mpr hmat

set_option backward.isDefEq.respectTransparency false in
/-- The faithful image of a solvable Cartan-intersection element has no
nonzero nilpotent direction. A commuting-transpose nilpotent matrix has
nilpotent Gram matrix, whose trace is a vanishing sum of real squares. -/
private theorem eq_zero_of_nilpotent_mem_solvable_cartan_intersection
    {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
    (τ : L ≃ₗ⁅ℝ⁆ L) (hτ : Function.Involutive τ)
    {n : ℕ} (ρ : L →ₗ⁅ℝ⁆ Matrix (Fin n) (Fin n) ℝ)
    (hρ : Function.Injective ρ) (hρτ : ∀ X, ρ (τ X) = -(ρ X)ᵀ)
    (b : LieSubalgebra ℝ L) [IsSolvable b]
    (X : L) (hX : X ∈ b ⊓ b.comap τ.toLieHom)
    (hnil : IsNilpotent (ρ X)) : X = 0 := by
  have hcomm := commute_transpose_of_mem_solvable_cartan_intersection
    τ hτ ρ hρ hρτ b X hX
  have hgram : IsNilpotent (ρ X * (ρ X)ᵀ) := by
    obtain ⟨k, hk⟩ := hnil
    exact ⟨k, by rw [hcomm.mul_pow, hk, zero_mul]⟩
  have htrace : (ρ X * (ρ X)ᵀ).trace = 0 :=
    isNilpotent_iff_eq_zero.mp (Matrix.isNilpotent_trace_of_isNilpotent hgram)
  apply hρ
  rw [map_zero]
  ext i j
  have hsum : (∑ k, ∑ l, ρ X k l * ρ X k l) = 0 := by
    simpa only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
      using htrace
  have hi := (Finset.sum_eq_zero_iff_of_nonneg
    (fun k _ ↦ Finset.sum_nonneg fun l _ ↦ mul_self_nonneg (ρ X k l))).mp
    hsum i (Finset.mem_univ i)
  exact mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
    (fun l _ ↦ mul_self_nonneg (ρ X i l))).mp hi j (Finset.mem_univ j))

set_option backward.isDefEq.respectTransparency false in
/-- The Cartan-positive realization can be retained as an actual algebraic
closed immersion. Conjugation by the real point corresponding to the
Gram-basis change algebraizes the existing inverse-transpose realization. -/
theorem exists_algebraic_cartanMatrix_closedImmersion
    (G : Grp (Over S)) [IsAffine G.X.left] [Smooth G.X.hom]
    [GeometricallyConnected G.X.hom]
    (ϑ : G ⟶ G) (hϑ : ϑ ≫ ϑ = 𝟙 G)
    (θ : MulAut (pt ⟶ G.X)) (hreal : ∀ x, θ x = x ≫ ϑ.hom.hom)
    (hc : @IsCompact (points ℝ G.X.left ℂ) (complexPointsTopology G.X.left)
      {z | z ≫ ϑ.hom.hom = points.map ℝ G.X.left Complex.conjAe.toAlgHom z}) :
    ∃ (n : ℕ) (f : G ⟶ GeneralLinear.groupScheme ℝ n),
      IsClosedImmersion f.hom.hom.left ∧
        ∀ x : pt ⟶ G.X,
          (generalLinearRealPointHom G.X.left n f (θ x) : Matrix (Fin n) (Fin n) ℝ) =
            (↑((generalLinearRealPointHom G.X.left n f x)⁻¹) :
              Matrix (Fin n) (Fin n) ℝ)ᵀ := by
  let : IsAlgebraicGroup G.X.left S := {
    toIsAffineGroupScheme := { toGrpObj := G.grp, toIsAffineHom := inferInstance }
    toLocallyOfFiniteType := inferInstance }
  have : GeometricallyConnected (G.X.left ↘ S) := ‹GeometricallyConnected G.X.hom›
  obtain ⟨n, f, Q, hf, _, _, hQθ⟩ :=
    exists_faithful_cartanMatrix_of_compact_realForm_of_separates G.X.left ϑ hc
      (compactRealForm_separates_of_complexification_isDomain G.X.left ϑ hϑ
        (isDomain_complexification_of_geometricallyConnected G.X.left))
  let M := Matrix (Fin n) (Fin n) ℝ
  let L := GeneralLinear.groupScheme ℝ n
  let q : (pt ⟶ L.X) ≃* Mˣ := GeneralLinear.schemePointsMulEquiv n ℝ
  let p : points ℝ L.X.left ℝ := q.symm Q
  let e : L ≅ L := conjugationIsoByRealPoint L.X.left p
  let j : G ⟶ L := f ≫ e.hom
  have : IsClosedImmersion f.hom.hom.left := hf
  have : IsIso e.hom.hom.hom.left := inferInstanceAs
    (IsIso (((Grp.forget (Over S)) ⋙ Over.forget S).map e.hom))
  have hj : IsClosedImmersion j.hom.hom.left := by
    change IsClosedImmersion (f.hom.hom.left ≫ e.hom.hom.hom.left)
    infer_instance
  have hpoints (x : pt ⟶ G.X) :
      generalLinearRealPointHom G.X.left n j x =
        MulAut.conj Q (generalLinearRealPointHom G.X.left n f x) := by
    have hp : q p = Q := q.apply_symm_apply Q
    change q (x ≫ j.hom.hom) = Q * q (x ≫ f.hom.hom) * Q⁻¹
    calc
      _ = q ((x ≫ f.hom.hom) ≫ conjugationByRealPoint L.X.left p) :=
        congrArg q (Category.assoc _ _ _).symm
      _ = q (MulAut.conj p (x ≫ f.hom.hom)) :=
        congrArg q (realPoint_comp_conjugationByRealPoint L.X.left p _)
      _ = _ := by simp only [MulAut.conj_apply, map_mul, map_inv, hp]
  refine ⟨n, j, hj, ?_⟩
  intro x
  simpa only [hpoints, hreal, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom] using hQθ x

set_option backward.isDefEq.respectTransparency false in
/-- In the actual algebraic representation of a smooth unipotent group,
the matrix of its genuine Lie differential is nilpotent. The bridge is
the existing equality with evaluation on the actual dual-number tangent. -/
private theorem isNilpotent_matrix_differential_of_unipotent
    (U : Scheme) [U.Over S] [IsAlgebraicGroup U S] [IsAffine U] [Smooth (U ↘ S)]
    (hU : IsUnipotentAlgebraicGroup ℝ U) {n : ℕ}
    (f : Grp.mk (U.asOver S) ⟶ GeneralLinear.groupScheme ℝ n)
    (hf : ContMDiff 𝓘(ℝ, Fin (realPointsDimension U) → ℝ)
      𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ) ∞ (generalLinearRealPointHom U n f))
    (Y : GroupLieAlgebra 𝓘(ℝ, Fin (realPointsDimension U) → ℝ) (points ℝ U ℝ)) :
    IsNilpotent (LieGroups.unitsLieAlgebraEquiv (A := Matrix (Fin n) (Fin n) ℝ)
      (LieGroups.homLieHom (generalLinearRealPointHom U n f) hf Y)) := by
  rw [generalLinear_differential_eq_dualNumber_snd U f hf Y]
  exact isNilpotent_generalLinear_dualNumber_matrix_snd_of_unipotent U hU f
    (realPointTangent U (1 : points ℝ U ℝ) Y).val

set_option backward.isDefEq.respectTransparency false in
/-- Compactness of the original twisted real form supplies the faithful
negative-transpose differential used in the solvable-intersection lemma.
The Cartan differential acts on the actual original point-group Lie algebra. -/
theorem exists_cartanDifferential_solvable_intersection_isLieAbelian
    (G : Grp (Over S)) [IsAffine G.X.left] [Smooth G.X.hom]
    [GeometricallyConnected G.X.hom]
    (ϑ : G ⟶ G) (hϑ : ϑ ≫ ϑ = 𝟙 G)
    (θ : MulAut (pt ⟶ G.X)) (hreal : ∀ x, θ x = x ≫ ϑ.hom.hom)
    (hc : @IsCompact (points ℝ G.X.left ℂ) (complexPointsTopology G.X.left)
      {z | z ≫ ϑ.hom.hom = points.map ℝ G.X.left Complex.conjAe.toAlgHom z}) :
    ∃ (hs : ContMDiff (Chart G) (Chart G) ∞ θ)
      (hi : ContMDiff (Chart G) (Chart G) ∞ θ.symm),
      ∀ (b : LieSubalgebra ℝ (Tangent G)) [IsSolvable b],
        IsLieAbelian ↥(b ⊓ b.comap (mulAutDifferential θ hs hi).toLieHom) := by
  obtain ⟨n, f, hf, hRθ⟩ :=
    exists_algebraic_cartanMatrix_closedImmersion G ϑ hϑ θ hreal hc
  have : IsClosedImmersion f.hom.hom.left := hf
  let R := generalLinearRealPointHom G.X.left n f
  have hRi : Function.Injective R := injective_generalLinearRealPointHom G.X.left n f
  have hR : ContMDiff (Chart G) 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ) ∞ R :=
    TauCeti.Lie.contMDiff_of_continuous_monoidHom R
      (continuous_generalLinearRealPointHom G.X.left n f)
  have hs : ContMDiff (Chart G) (Chart G) ∞ θ := by
    let i := ϑ.hom.hom.left
    have : i.IsOver S := ⟨Over.w ϑ.hom.hom⟩
    have : IsMonHom (i.asOver S) := by
      change IsMonHom ϑ.hom.hom
      infer_instance
    rw [show (θ : (pt ⟶ G.X) → (pt ⟶ G.X)) = realPointsMap i from funext hreal]
    exact contMDiff_realPointsMap G.X.left i
  have hinvol : Function.Involutive θ := by
    intro x
    rw [hreal, hreal, Category.assoc, ← Grp.comp_hom_hom, hϑ,
      Grp.id_hom_hom, Category.comp_id]
  have hsymm (x : pt ⟶ G.X) : θ.symm x = θ x := by
    apply θ.injective
    rw [θ.apply_symm_apply, hinvol]
  have hi : ContMDiff (Chart G) (Chart G) ∞ θ.symm := by
    rw [show (θ.symm : (pt ⟶ G.X) → (pt ⟶ G.X)) = θ from funext hsymm]
    exact hs
  let M := Matrix (Fin n) (Fin n) ℝ
  have : CompleteSpace M := FiniteDimensional.complete ℝ M
  let e := LieGroups.unitsLieAlgebraEquiv (A := M)
  let ρ := e.toLieHom.comp (LieGroups.homLieHom R hR)
  have : Finite R.ker := by
    rw [R.ker_eq_bot_iff.mpr hRi]
    infer_instance
  have hρ : Function.Injective ρ :=
    e.injective.comp (injective_mfderiv_of_finite_ker
      (I := Chart G) (J := 𝓘(ℝ, M)) R hR)
  have hρτ (X : Tangent G) :
      ρ (mulAutDifferential θ hs hi X) = -(ρ X)ᵀ :=
    matrixLieDifferential_neg_transpose θ hs R hR hRθ X
  have hτ : Function.Involutive (mulAutDifferential θ hs hi) :=
    mfderiv_one_involutive θ hs hinvol
  refine ⟨hs, hi, ?_⟩
  intro b _
  exact isLieAbelian_inf_comap_of_negativeTranspose
    (mulAutDifferential θ hs hi) hτ ρ hρ hρτ b

set_option backward.isDefEq.respectTransparency false in
theorem isClosedSubgroupScheme_pullback
    (G : Grp (Over S)) (P : Subobject G) (f : G ⟶ G)
    (hP : IsClosedSubgroupScheme G P) :
    IsClosedSubgroupScheme G ((Subobject.pullback f).obj P) := by
  let F := Grp.forget (Over S) ⋙ Over.forget S
  exact MorphismProperty.of_isPullback (P := @IsClosedImmersion)
    (F.map_isPullback (Subobject.isPullback f P)) hP

set_option backward.isDefEq.respectTransparency false in
theorem isClosedSubgroupScheme_inf
    (G : Grp (Over S)) (P Q : Subobject G)
    (hP : IsClosedSubgroupScheme G P) (hQ : IsClosedSubgroupScheme G Q) :
    IsClosedSubgroupScheme G (P ⊓ Q) := by
  let F := Grp.forget (Over S) ⋙ Over.forget S
  have H := F.map_isPullback (Subobject.inf_isPullback P Q)
  have : IsClosedImmersion
      (Subobject.ofLE (P ⊓ Q) P inf_le_left).hom.hom.left :=
    MorphismProperty.of_isPullback (P := @IsClosedImmersion) H.flip hQ
  have : IsClosedImmersion P.arrow.hom.hom.left := hP
  have hι := congrArg
    (fun f : ((P ⊓ Q : Subobject G) : Grp (Over S)) ⟶ G ↦ f.hom.hom.left)
    (Subobject.ofLE_arrow (show P ⊓ Q ≤ P from inf_le_left))
  simp only [Grp.comp_hom_hom, Over.comp_left] at hι
  unfold IsClosedSubgroupScheme
  rw [← hι]
  infer_instance

set_option backward.isDefEq.respectTransparency false in
private theorem mem_subgroupSchemePoints_inf_iff
    (G : Grp (Over S)) (P Q : Subobject G) (U : Over S) (x : U ⟶ G.X) :
    x ∈ subgroupSchemePoints G (P ⊓ Q) U ↔
      x ∈ subgroupSchemePoints G P U ∧ x ∈ subgroupSchemePoints G Q U := by
  constructor
  · intro hx
    exact ⟨subgroupSchemePoints_mono G inf_le_left U hx,
      subgroupSchemePoints_mono G inf_le_right U hx⟩
  · rintro ⟨hxP, hxQ⟩
    obtain ⟨p, hp⟩ := (mem_subgroupSchemePoints_iff G P U x).mp hxP
    obtain ⟨q, hq⟩ := (mem_subgroupSchemePoints_iff G Q U x).mp hxQ
    let H := (Grp.forget (Over S)).map_isPullback (Subobject.inf_isPullback P Q)
    have hpq : p ≫ P.arrow.hom.hom = q ≫ Q.arrow.hom.hom := hp.trans hq.symm
    apply (mem_subgroupSchemePoints_iff G (P ⊓ Q) U x).mpr
    refine ⟨H.lift p q hpq, ?_⟩
    have hι := congrArg
      (fun f : ((P ⊓ Q : Subobject G) : Grp (Over S)) ⟶ G ↦ f.hom.hom)
      (Subobject.ofLE_arrow (show P ⊓ Q ≤ P from inf_le_left))
    simp only [Grp.comp_hom_hom] at hι
    rw [← hι, ← Category.assoc]
    exact (congrArg (fun k ↦ k ≫ P.arrow.hom.hom) (H.lift_fst p q hpq)).trans hp

set_option backward.isDefEq.respectTransparency false in
private theorem mem_subgroupSchemePoints_pullback_iff
    (G : Grp (Over S)) (P : Subobject G) (f : G ⟶ G) (U : Over S)
    (x : U ⟶ G.X) :
    x ∈ subgroupSchemePoints G ((Subobject.pullback f).obj P) U ↔
      x ≫ f.hom.hom ∈ subgroupSchemePoints G P U := by
  constructor
  · intro hx
    obtain ⟨p, rfl⟩ :=
      (mem_subgroupSchemePoints_iff G ((Subobject.pullback f).obj P) U x).mp hx
    apply (mem_subgroupSchemePoints_iff G P U _).mpr
    refine ⟨p ≫ (Subobject.pullbackπ f P).hom.hom, ?_⟩
    have h := congrArg
      (fun k : (((Subobject.pullback f).obj P : Subobject G) : Grp (Over S)) ⟶ G ↦
        k.hom.hom) (Subobject.isPullback f P).w
    simpa only [Grp.comp_hom_hom, Category.assoc] using congrArg (fun k ↦ p ≫ k) h
  · intro hx
    obtain ⟨p, hp⟩ := (mem_subgroupSchemePoints_iff G P U _).mp hx
    let H := (Grp.forget (Over S)).map_isPullback (Subobject.isPullback f P)
    apply (mem_subgroupSchemePoints_iff G ((Subobject.pullback f).obj P) U x).mpr
    exact ⟨H.lift p x hp, H.lift_snd p x hp⟩

/-- If a real matrix commutes with its transpose and has a real eigenbasis,
then the matrix equals its transpose. -/
private theorem transpose_eq_of_commute_transpose_of_eigenbasis
    {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : Commute A Aᵀ)
    (b : Module.Basis (Fin n) ℝ (Fin n → ℝ)) (w : Fin n → ℝ)
    (hb : ∀ i, A *ᵥ b i = w i • b i) :
    Aᵀ = A := by
  apply (Matrix.toLin' : Matrix (Fin n) (Fin n) ℝ ≃ₗ[ℝ] _).injective
  apply b.ext
  intro i
  simp only [Matrix.toLin'_apply, hb]
  let C := A - w i • (1 : Matrix (Fin n) (Fin n) ℝ)
  have hC : Cᵀ = Aᵀ - w i • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    rw [show C = A - w i • (1 : Matrix (Fin n) (Fin n) ℝ) from rfl,
      Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one]
  have hcomm : Commute C Cᵀ := by
    rw [hC]
    exact (hA.sub_right ((Commute.one_right A).smul_right (w i))).sub_left
      (((Commute.one_left (Aᵀ)).sub_right ((Commute.one_left _).smul_right (w i))).smul_left
        (w i))
  have hCv : C *ᵥ b i = 0 := by
    simp [C, Matrix.sub_mulVec, Matrix.smul_mulVec, hb]
  have hz : (Cᵀ *ᵥ b i) ⬝ᵥ (Cᵀ *ᵥ b i) = 0 := by
    calc
      _ = b i ⬝ᵥ (C *ᵥ (Cᵀ *ᵥ b i)) :=
        Matrix.dotProduct_transpose_mulVec C (Cᵀ *ᵥ b i) (b i)
      _ = b i ⬝ᵥ (Cᵀ *ᵥ (C *ᵥ b i)) := by
        simp only [Matrix.mulVec_mulVec, hcomm.eq]
      _ = _ := by simp only [hCv, Matrix.mulVec_zero, dotProduct_zero]
  have he := dotProduct_self_eq_zero.mp hz
  rw [hC, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at he
  exact sub_eq_zero.mp he


set_option backward.isDefEq.respectTransparency false in
/-- The matrix differential of an algebraic representation of a real split
torus admits a real eigenbasis. The eigenlines are the original algebraic
weight lines of the representation. -/
theorem exists_real_eigenbasis_of_splitTorus_matrix_differential
    (A : Grp (Over S)) [IsAffine A.X.left] [Smooth A.X.hom]
    (hA : IsSplitTorus ℝ A) {n : ℕ} (f : A ⟶ GeneralLinear.groupScheme ℝ n)
    (hf : ContMDiff (Chart A) 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ) ∞
      (generalLinearRealPointHom A.X.left n f))
    (v : Tangent A) :
    let M := Matrix (Fin n) (Fin n) ℝ
    let d := (LieGroups.unitsLieAlgebraEquiv (A := M)).toLieHom.comp
      (LieGroups.homLieHom (generalLinearRealPointHom A.X.left n f) hf)
    ∃ (b : Module.Basis (Fin n) ℝ (Fin n → ℝ)) (w : Fin n → ℝ),
      ∀ i, d v *ᵥ b i = w i • b i := by
  let M := Matrix (Fin n) (Fin n) ℝ
  let r := generalLinearRealPointHom A.X.left n f
  let d := (LieGroups.unitsLieAlgebraEquiv (A := M)).toLieHom.comp
    (LieGroups.homLieHom r hf)
  obtain ⟨b, χ, hb⟩ := exists_splitTorus_matrix_weight_basis hA f
  have hexp (t : ℝ) :
      (r (lieGroupExp (I := Chart A) (t • v)) : M) = NormedSpace.exp (t • d v) := by
    rw [lieGroupExp_naturality r hf, units_val_lieGroupExp]
    change NormedSpace.exp (d (t • v)) = _
    rw [map_smul]
  have heig (i : Fin n) : ∃ a : ℝ, d v *ᵥ b i = a • b i := by
    let F : M →ₗ[ℝ] (Fin n → ℝ) :=
      (LinearMap.applyₗ (R := ℝ) (b i)).comp Matrix.toLin'.toLinearMap
    let L := F.toContinuousLinearMap
    have hderiv : HasDerivAt (fun t : ℝ ↦ NormedSpace.exp (t • d v)) (d v) 0 := by
      simpa using hasDerivAt_exp_smul_const (d v) (0 : ℝ)
    have hd : HasDerivAt (fun t : ℝ ↦ NormedSpace.exp (t • d v) *ᵥ b i)
        (d v *ᵥ b i) 0 := by
      exact L.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hderiv
    have hmem : d v *ᵥ b i ∈ ℝ ∙ b i := by
      apply mem_submodule_of_hasDerivAt (ℝ ∙ b i) hd
      intro t
      rw [← hexp t]
      let p : pt ⟶ A.X := lieGroupExp (I := Chart A) (t • v)
      change (GeneralLinear.schemePointsMulEquiv n ℝ (p ≫ f.hom.hom) : M) *ᵥ b i ∈ _
      rw [hb p i]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self (b i))
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
    exact ⟨c, hc.symm⟩
  choose w hw using heig
  exact ⟨b, w, hw⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2000000 in
/-- A Cartan involution negates any central tangent vector in the
differential image of a split torus. -/
theorem cartanDifferential_eq_neg_of_mem_center_of_splitTorus
    (G A : Grp (Over S)) [IsAffine G.X.left] [Smooth G.X.hom]
    [GeometricallyConnected G.X.hom] [IsAffine A.X.left] [Smooth A.X.hom]
    (hA : IsSplitTorus ℝ A) (i : A ⟶ G)
    (ϑ : G ⟶ G) (hϑ : ϑ ≫ ϑ = 𝟙 G)
    (θ : MulAut (pt ⟶ G.X)) (hreal : ∀ x, θ x = x ≫ ϑ.hom.hom)
    (hc : @IsCompact (points ℝ G.X.left ℂ) (complexPointsTopology G.X.left)
      {z | z ≫ ϑ.hom.hom = points.map ℝ G.X.left Complex.conjAe.toAlgHom z})
    (hs : ContMDiff (Chart G) (Chart G) ∞ θ)
    (hi : ContMDiff (Chart G) (Chart G) ∞ θ.symm) :
    let j : (pt ⟶ A.X) →* (pt ⟶ G.X) := ((yonedaGrp.map i).app (op pt)).hom
    ∀ (hj : ContMDiff (Chart A) (Chart G) ∞ j) (v : Tangent A),
      LieGroups.homLieHom j hj v ∈ center ℝ (Tangent G) →
      mulAutDifferential θ hs hi (LieGroups.homLieHom j hj v) =
        -LieGroups.homLieHom j hj v := by
  intro j hj v hv
  obtain ⟨n, f, hf, hRθ⟩ := exists_algebraic_cartanMatrix_closedImmersion G ϑ hϑ θ hreal hc
  let M := Matrix (Fin n) (Fin n) ℝ
  let : IsClosedImmersion f.hom.hom.left := hf
  let : CompleteSpace M := FiniteDimensional.complete ℝ M
  let R := generalLinearRealPointHom G.X.left n f
  have hRi := injective_generalLinearRealPointHom G.X.left n f
  have hR : ContMDiff (Chart G) 𝓘(ℝ, M) ∞ R :=
    TauCeti.Lie.contMDiff_of_continuous_monoidHom R
      (continuous_generalLinearRealPointHom G.X.left n f)
  let e := LieGroups.unitsLieAlgebraEquiv (A := M)
  let ρ := e.toLieHom.comp (LieGroups.homLieHom R hR)
  have : Finite R.ker := by rw [R.ker_eq_bot_iff.mpr hRi]; infer_instance
  have hρ : Function.Injective ρ := e.injective.comp (injective_mfderiv_of_finite_ker R hR)
  let τ := mulAutDifferential θ hs hi
  let X := LieGroups.homLieHom j hj v
  have hρτ : ρ (τ X) = -(ρ X)ᵀ :=
    matrixLieDifferential_neg_transpose θ hs R hR hRθ X
  have hbr : ⁅τ X, X⁆ = 0 := (mem_maxTrivSubmodule ℝ (Tangent G) (Tangent G) X).mp hv (τ X)
  have hbr' : ⁅X, τ X⁆ = 0 := by rw [← lie_skew X (τ X), hbr, neg_zero]
  have hcomm : Commute (ρ X) (ρ X)ᵀ := by
    apply commute_iff_lie_eq.mpr
    have he : (ρ X)ᵀ = -ρ (τ X) := by rw [hρτ, neg_neg]
    rw [he, lie_neg, ← ρ.map_lie, hbr', map_zero, neg_zero]
  let r := generalLinearRealPointHom A.X.left n (i ≫ f)
  have hr : ContMDiff (Chart A) 𝓘(ℝ, M) ∞ r :=
    TauCeti.Lie.contMDiff_of_continuous_monoidHom r
      (continuous_generalLinearRealPointHom A.X.left n (i ≫ f))
  have hcomp : R.comp j = r := by
    apply MonoidHom.ext
    intro p
    change GeneralLinear.schemePointsMulEquiv n ℝ ((p ≫ i.hom.hom) ≫ f.hom.hom) =
      GeneralLinear.schemePointsMulEquiv n ℝ (p ≫ (i ≫ f).hom.hom)
    rw [Grp.comp_hom_hom, Category.assoc]
  obtain ⟨b, w, hb⟩ := exists_real_eigenbasis_of_splitTorus_matrix_differential A hA (i ≫ f) hr v
  have hd := LieGroups.homLieDifferential_comp (I := Chart A) (J := Chart G)
    (L := 𝓘(ℝ, M)) j R hj hR
  rw [hcomp] at hd
  have he : ρ X = e (LieGroups.homLieHom r hr v) :=
    (congrArg (fun d ↦ e (d v)) hd).symm
  have hsym := transpose_eq_of_commute_transpose_of_eigenbasis _ hcomm b w
    (fun m ↦ by rw [he]; exact hb m)
  apply hρ
  change ρ (τ X) = ρ (-X)
  rw [hρτ, hsym, map_neg]

set_option backward.isDefEq.respectTransparency false in
/-- Exponentiation carries the intersection of the Borel tangent image and its
Cartan transform into the actual scheme intersection on real points. This
requires no smoothness assumption on the scheme intersection. -/
theorem lieGroupExp_mem_borel_intersection_of_mem_differential_inf
    (G : Grp (Over S)) [IsAffine G.X.left] [Smooth G.X.hom]
    (B : Subobject G) [IsAffine (B : Grp (Over S)).X.left]
    [Smooth (B : Grp (Over S)).X.hom]
    (ϑ : G ⟶ G) (θ : MulAut (pt ⟶ G.X)) (hreal : ∀ x, θ x = x ≫ ϑ.hom.hom)
    (hs : ContMDiff (Chart G) (Chart G) ∞ θ)
    (hi : ContMDiff (Chart G) (Chart G) ∞ θ.symm)
    (hj : ContMDiff (Chart (B : Grp (Over S))) (Chart G) ∞
      (show (pt ⟶ (B : Grp (Over S)).X) →* (pt ⟶ G.X) from
        ((yonedaGrp.map B.arrow).app (op pt)).hom))
    (X : Tangent G)
    (hX :
      let j : (pt ⟶ (B : Grp (Over S)).X) →* (pt ⟶ G.X) :=
        ((yonedaGrp.map B.arrow).app (op pt)).hom
      let b := (LieGroups.homLieHom j hj).range
      X ∈ b ⊓ b.comap (mulAutDifferential θ hs hi).toLieHom) (t : ℝ) :
    lieGroupExp (I := Chart G) (t • X) ∈
      subgroupSchemePoints G (B ⊓ (Subobject.pullback ϑ).obj B) pt := by
  let C := (B : Grp (Over S))
  let j : (pt ⟶ C.X) →* (pt ⟶ G.X) := ((yonedaGrp.map B.arrow).app (op pt)).hom
  let dj := LieGroups.homLieHom j hj
  let τ := mulAutDifferential θ hs hi
  change X ∈ dj.range ⊓ dj.range.comap τ.toLieHom at hX
  have hline (Y : Tangent G) (hY : Y ∈ dj.range) :
      lieGroupExp (I := Chart G) (t • Y) ∈ subgroupSchemePoints G B pt := by
    obtain ⟨Z, hZ⟩ := hY
    change dj Z = Y at hZ
    refine (mem_subgroupSchemePoints_iff G B pt _).mpr
      ⟨lieGroupExp (I := Chart C) (t • Z), ?_⟩
    change j (lieGroupExp (I := Chart C) (t • Z)) = _
    rw [lieGroupExp_naturality j hj]
    change lieGroupExp (I := Chart G) (dj (t • Z)) = _
    rw [map_smul, hZ]
  apply (mem_subgroupSchemePoints_inf_iff G B ((Subobject.pullback ϑ).obj B) pt _).mpr
  refine ⟨hline X hX.1, ?_⟩
  apply (mem_subgroupSchemePoints_pullback_iff G B ϑ pt _).mpr
  rw [← hreal]
  change θ.toMonoidHom (lieGroupExp (I := Chart G) (t • X)) ∈ _
  rw [lieGroupExp_naturality θ.toMonoidHom hs]
  change lieGroupExp (I := Chart G) (τ (t • X)) ∈ _
  rw [map_smul]
  exact hline (τ X) hX.2

set_option backward.isDefEq.respectTransparency false in
theorem contMDiff_borelGroupHom_realPoints {A G : Grp (Over S)}
    [IsAffine A.X.left] [Smooth A.X.hom] [IsAffine G.X.left] [Smooth G.X.hom]
    (f : A ⟶ G) :
    ContMDiff (Chart A) (Chart G) ∞
      (show (pt ⟶ A.X) →* (pt ⟶ G.X) from ((yonedaGrp.map f).app (op pt)).hom) := by
  let k := f.hom.hom.left
  let : k.IsOver S := ⟨Over.w f.hom.hom⟩
  let : IsMonHom (k.asOver S) := by
    change IsMonHom f.hom.hom
    infer_instance
  exact contMDiff_realPointsMap A.X.left k

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 5000000 in
/-- A split torus contained in both the geometric Borel and its Cartan
transform is stable under the original involution. The matrix differential
on the torus is normal by abelianness of the Lie intersection and symmetric
by real diagonalizability. -/
theorem stable_splitTorus_of_le_geometricBorel_and_pullback
    (G : Grp (Over S)) [IsAffine G.X.left] [Smooth G.X.hom]
    [GeometricallyConnected G.X.hom]
    (B : Subobject G) (hB : IsGeometricBorelSubgroup ℝ ℂ G B)
    (ϑ : G ⟶ G) (hϑ : ϑ ≫ ϑ = 𝟙 G)
    (θ : MulAut (pt ⟶ G.X)) (hreal : ∀ x, θ x = x ≫ ϑ.hom.hom)
    (hc : @IsCompact (points ℝ G.X.left ℂ) (complexPointsTopology G.X.left)
      {z | z ≫ ϑ.hom.hom = points.map ℝ G.X.left Complex.conjAe.toAlgHom z})
    (T : Subobject G) (hT : IsClosedSubgroupScheme G T)
    (hSplit : IsSplitTorus ℝ (T : Grp (Over S)))
    (hTB : T ≤ B) (hTθB : T ≤ (Subobject.pullback ϑ).obj B) :
    ∀ x ∈ subgroupSchemePoints G T pt, θ x ∈ subgroupSchemePoints G T pt := by
  let A := (T : Grp (Over S))
  let C := (B : Grp (Over S))
  let : IsClosedImmersion T.arrow.hom.hom.left := hT
  let : IsClosedImmersion B.arrow.hom.hom.left :=
    isClosedSubgroupScheme_of_geometricBorel G B hB
  let : IsAffine A.X.left := isAffine_of_isAffineHom T.arrow.hom.hom.left
  let : IsAffine C.X.left := isAffine_of_isAffineHom B.arrow.hom.hom.left
  let : Smooth A.X.hom := hSplit.smooth
  let : Smooth C.X.hom := (smooth_geometricallyConnected_of_geometricBorel G B hB).1
  let : Smooth (A.X.left ↘ S) := hSplit.smooth
  let : Smooth (G.X.left ↘ S) := ‹Smooth G.X.hom›
  let : IsSolvable (Tangent C) := isSolvable_realLie_of_geometricBorel G B hB
  obtain ⟨hs, hi, _⟩ :=
    exists_cartanDifferential_solvable_intersection_isLieAbelian G ϑ hϑ θ hreal hc
  let τ := mulAutDifferential θ hs hi
  have hθinv : Function.Involutive θ := by
    intro x
    rw [hreal, hreal, Category.assoc, ← Grp.comp_hom_hom, hϑ,
      Grp.id_hom_hom, Category.comp_id]
  have hτ : Function.Involutive τ := mfderiv_one_involutive θ hs hθinv
  let u : A ⟶ C := Subobject.ofLE T B hTB
  let v : A ⟶ C :=
    Subobject.ofLE T ((Subobject.pullback ϑ).obj B) hTθB ≫ Subobject.pullbackπ ϑ B
  have hu : u ≫ B.arrow = T.arrow := Subobject.ofLE_arrow hTB
  have hv : v ≫ B.arrow = T.arrow ≫ ϑ := by
    dsimp only [v]
    rw [Category.assoc, (Subobject.isPullback ϑ B).w, ← Category.assoc, Subobject.ofLE_arrow]
  let jT : (pt ⟶ A.X) →* (pt ⟶ G.X) := ((yonedaGrp.map T.arrow).app (op pt)).hom
  let jB : (pt ⟶ C.X) →* (pt ⟶ G.X) := ((yonedaGrp.map B.arrow).app (op pt)).hom
  let ju : (pt ⟶ A.X) →* (pt ⟶ C.X) := ((yonedaGrp.map u).app (op pt)).hom
  let jv : (pt ⟶ A.X) →* (pt ⟶ C.X) := ((yonedaGrp.map v).app (op pt)).hom
  have hjT : ContMDiff (Chart A) (Chart G) ∞ jT := contMDiff_borelGroupHom_realPoints T.arrow
  have hjB : ContMDiff (Chart C) (Chart G) ∞ jB := contMDiff_borelGroupHom_realPoints B.arrow
  have hju : ContMDiff (Chart A) (Chart C) ∞ ju := contMDiff_borelGroupHom_realPoints u
  have hjv : ContMDiff (Chart A) (Chart C) ∞ jv := contMDiff_borelGroupHom_realPoints v
  have hjBu : jB.comp ju = jT := by
    apply MonoidHom.ext
    intro p
    change (p ≫ u.hom.hom) ≫ B.arrow.hom.hom = p ≫ T.arrow.hom.hom
    rw [Category.assoc, ← Grp.comp_hom_hom, hu]
  have hjBv : jB.comp jv = θ.toMonoidHom.comp jT := by
    apply MonoidHom.ext
    intro p
    change (p ≫ v.hom.hom) ≫ B.arrow.hom.hom = θ (p ≫ T.arrow.hom.hom)
    rw [hreal, Category.assoc, ← Grp.comp_hom_hom, hv, Grp.comp_hom_hom, Category.assoc]
  let dT := LieGroups.homLieHom jT hjT
  let dB := LieGroups.homLieHom jB hjB
  let b := dB.range
  have hb : IsSolvable b := inferInstance
  have hTimage (Y : Tangent A) : dT Y ∈ b ⊓ b.comap τ.toLieHom := by
    have h₁ := LieGroups.homLieDifferential_comp
      (I := Chart A) (J := Chart C) (L := Chart G) ju jB hju hjB
    rw [hjBu] at h₁
    have h₂ := LieGroups.homLieDifferential_comp
      (I := Chart A) (J := Chart C) (L := Chart G) jv jB hjv hjB
    rw [hjBv] at h₂
    have h₃ := LieGroups.homLieDifferential_comp
      (I := Chart A) (J := Chart G) (L := Chart G) jT θ.toMonoidHom hjT hs
    exact ⟨⟨LieGroups.homLieHom ju hju Y,
        (congrArg (fun D : Model A →L[ℝ] Model G ↦ D Y) h₁).symm⟩,
      ⟨LieGroups.homLieHom jv hjv Y,
        (congrArg (fun D : Model A →L[ℝ] Model G ↦ D Y) (h₃.symm.trans h₂)).symm⟩⟩
  obtain ⟨n, f, hf, hRθ⟩ := exists_algebraic_cartanMatrix_closedImmersion G ϑ hϑ θ hreal hc
  let M := Matrix (Fin n) (Fin n) ℝ
  let : IsClosedImmersion f.hom.hom.left := hf
  let : CompleteSpace M := FiniteDimensional.complete ℝ M
  let R := generalLinearRealPointHom G.X.left n f
  have hRi := injective_generalLinearRealPointHom G.X.left n f
  have hR : ContMDiff (Chart G) 𝓘(ℝ, M) ∞ R :=
    TauCeti.Lie.contMDiff_of_continuous_monoidHom R
      (continuous_generalLinearRealPointHom G.X.left n f)
  let e := LieGroups.unitsLieAlgebraEquiv (A := M)
  let ρ := e.toLieHom.comp (LieGroups.homLieHom R hR)
  have : Finite R.ker := by rw [R.ker_eq_bot_iff.mpr hRi]; infer_instance
  have hρ : Function.Injective ρ := e.injective.comp (injective_mfderiv_of_finite_ker R hR)
  have hρτ (X : Tangent G) : ρ (τ X) = -(ρ X)ᵀ :=
    matrixLieDifferential_neg_transpose θ hs R hR hRθ X
  let r := generalLinearRealPointHom A.X.left n (T.arrow ≫ f)
  have hr : ContMDiff (Chart A) 𝓘(ℝ, M) ∞ r :=
    TauCeti.Lie.contMDiff_of_continuous_monoidHom r
      (continuous_generalLinearRealPointHom A.X.left n (T.arrow ≫ f))
  have hRT : R.comp jT = r := by
    apply MonoidHom.ext
    intro p
    change GeneralLinear.schemePointsMulEquiv n ℝ ((p ≫ T.arrow.hom.hom) ≫ f.hom.hom) =
      GeneralLinear.schemePointsMulEquiv n ℝ (p ≫ (T.arrow ≫ f).hom.hom)
    rw [Grp.comp_hom_hom, Category.assoc]
  have hneg (Y : Tangent A) : τ (dT Y) = -(dT Y) := by
    have hnormal := commute_transpose_of_mem_solvable_cartan_intersection
      τ hτ ρ hρ hρτ b (dT Y) (hTimage Y)
    obtain ⟨c, w, hcw⟩ :=
      exists_real_eigenbasis_of_splitTorus_matrix_differential A hSplit (T.arrow ≫ f) hr Y
    have hd := LieGroups.homLieDifferential_comp
      (I := Chart A) (J := Chart G) (L := 𝓘(ℝ, M)) jT R hjT hR
    rw [hRT] at hd
    have he : ρ (dT Y) = e (LieGroups.homLieHom r hr Y) :=
      (congrArg (fun D : Model A →L[ℝ] M ↦ e (D Y)) hd).symm
    have hcw' (i : Fin n) : ρ (dT Y) *ᵥ c i = w i • c i := by
      rw [he]
      exact hcw i
    have hsym := transpose_eq_of_commute_transpose_of_eigenbasis _ hnormal c w hcw'
    apply hρ
    rw [hρτ, hsym, map_neg]
  obtain ⟨s, hrestr⟩ := exists_torus_restriction_of_tangent_range hSplit T.arrow ϑ (by
    dsimp only
    intro Y
    refine ⟨-Y, ?_⟩
    let k : (pt ⟶ G.X) →* (pt ⟶ G.X) := ((yonedaGrp.map ϑ).app (op pt)).hom
    have hk : (k : (pt ⟶ G.X) → (pt ⟶ G.X)) = θ := funext fun x ↦ (hreal x).symm
    change mfderiv (Chart G) (Chart G) k (1 : pt ⟶ G.X) (dT Y) = dT (-Y)
    rw [hk, map_neg]
    exact hneg Y)
  intro x hx
  obtain ⟨p, rfl⟩ := (mem_subgroupSchemePoints_iff G T pt _).mp hx
  apply (mem_subgroupSchemePoints_iff G T pt _).mpr
  refine ⟨p ≫ s.hom.hom, ?_⟩
  rw [Category.assoc, ← Grp.comp_hom_hom, hrestr, Grp.comp_hom_hom, ← Category.assoc, ← hreal]

set_option backward.isDefEq.respectTransparency false in
/-- If the real points of a closed split torus in a Borel are stable under
the involution, the torus also lies in the algebraic inverse image of the
Borel. -/
theorem le_borel_pullback_of_stable_splitTorus
    (G : Grp (Over S)) [IsAffine G.X.left]
    (B T : Subobject G) (hT : IsSplitTorus ℝ (T : Grp (Over S)))
    (hTB : T ≤ B) (hBclosed : IsClosedSubgroupScheme G B)
    (ϑ : G ⟶ G) (θ : MulAut (pt ⟶ G.X))
    (hreal : ∀ x, θ x = x ≫ ϑ.hom.hom)
    (hstable : ∀ x ∈ subgroupSchemePoints G T pt, θ x ∈ subgroupSchemePoints G T pt) :
    T ≤ (Subobject.pullback ϑ).obj B := by
  let : IsClosedImmersion B.arrow.hom.hom.left := hBclosed
  have hp (p : pt ⟶ (T : Grp (Over S)).X) :
      ∃ q : pt ⟶ (B : Grp (Over S)).X,
        q ≫ B.arrow.hom.hom = (p ^ 2) ≫ (T.arrow ≫ ϑ).hom.hom := by
    have hx := (mem_subgroupSchemePoints_iff G T pt _).mpr ⟨p ^ 2, rfl⟩
    obtain ⟨q, hq⟩ := (mem_subgroupSchemePoints_iff G T pt _).mp (hstable _ hx)
    refine ⟨q ≫ (Subobject.ofLE T B hTB).hom.hom, ?_⟩
    rw [Category.assoc, ← Grp.comp_hom_hom, Subobject.ofLE_arrow, hq, hreal,
      Grp.comp_hom_hom, Category.assoc]
  obtain ⟨g, hg⟩ := exists_groupHom_factor_of_comp_squareRealPoints
    (T : Grp (Over S)) hT B.arrow (T.arrow ≫ ϑ) hp
  let h := Subobject.isPullback ϑ B
  exact Subobject.le_of_comm (h.lift g T.arrow hg) (h.lift_snd _ _ _)

/-- Existence of a stable split maximal torus in the Borel is equivalent to
existence of a split maximal torus common to the Borel and its inverse image
under the Cartan involution. -/
theorem exists_stable_splitMaximalTorus_iff_common
    (G : Grp (Over S)) [IsAffine G.X.left] [Smooth G.X.hom]
    [GeometricallyConnected G.X.hom]
    (B : Subobject G) (hB : IsGeometricBorelSubgroup ℝ ℂ G B)
    (ϑ : G ⟶ G) (hϑ : ϑ ≫ ϑ = 𝟙 G)
    (θ : MulAut (pt ⟶ G.X)) (hreal : ∀ x, θ x = x ≫ ϑ.hom.hom)
    (hc : @IsCompact (points ℝ G.X.left ℂ) (complexPointsTopology G.X.left)
      {z | z ≫ ϑ.hom.hom = points.map ℝ G.X.left Complex.conjAe.toAlgHom z}) :
    (∃ T : Subobject G, IsGeometricMaximalTorus ℝ ℂ G T ∧
      IsSplitTorus ℝ (T : Grp (Over S)) ∧ T ≤ B ∧
      ∀ x ∈ subgroupSchemePoints G T pt, θ x ∈ subgroupSchemePoints G T pt) ↔
    (∃ T : Subobject G, IsGeometricMaximalTorus ℝ ℂ G T ∧
      IsSplitTorus ℝ (T : Grp (Over S)) ∧ T ≤ B ∧ T ≤ (Subobject.pullback ϑ).obj B) := by
  constructor
  · rintro ⟨T, hT, hSplit, hTB, hs⟩
    exact ⟨T, hT, hSplit, hTB, le_borel_pullback_of_stable_splitTorus G B T hSplit hTB
      (isClosedSubgroupScheme_of_geometricBorel G B hB) ϑ θ hreal hs⟩
  · rintro ⟨T, hT, hSplit, hTB, hTθB⟩
    exact ⟨T, hT, hSplit, hTB,
      stable_splitTorus_of_le_geometricBorel_and_pullback G B hB ϑ hϑ θ hreal hc T hT.1
        hSplit hTB hTθB⟩

end Langlands.RealCoveringGroups
