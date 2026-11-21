import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAOrthogonalGrassmannEmbedding
import LanglandsLean.RepresentationTheory.RealCoveringGroups.MultiplicityFreeQuotient

/-! # Irreducible constituents of the successive real Grassmannian quotients -/

noncomputable section

open Matrix Representation
open scoped ContDiff Manifold Matrix.Norms.Operator MonoidAlgebra

namespace Langlands.RealCoveringGroups

open scoped SpecialOrthogonalCayley
attribute [local instance] LieRing.ofAssociativeRing
set_option quotPrecheck false

local notation "K[" U "]" => typeAGeneralLinearOrthogonalSubgroup U
local notation "SO[" U "]" => ↥(Matrix.specialOrthogonalGroup U ℝ)
local notation "Iₛ[" U "]" => 𝓘(ℝ, ↥(LieSubalgebra.toSubmodule (LieAlgebra.Orthogonal.so U ℝ)))
local notation "N[" U "]" => (GeneralLinearGroup.det.comp (K[U]).subtype).ker
local notation "ιₛ[" U "]" => (N[U].subtype.comp (typeASpecialOrthogonalToDeterminantKernel (J := U)))
local notation "B[" A "]" => typeAOrthogonalBlockSubgroup A
local notation "P[" A "]" => coind (B[A]).subtype (Representation.trivial ℂ (B[A]) ℂ)
local notation "Z[" A "," b "]" => typeAOrthogonalGrassmannCompactFiniteFunctions A b
local notation "T₀[" r "]" => (Fin r ⊕ Fin r)
local notation "T₁[" r "]" => (Unit ⊕ (Fin r ⊕ Fin r))

set_option backward.isDefEq.respectTransparency false in
/-- The quotient of one smooth compact-finite Grassmannian representation
by the range of an intertwiner from another.

Blueprint: unitary_shimura.type_a_grassmann_successive_quotient
-/
abbrev typeAOrthogonalGrassmannQuotient {J : Type*} [Fintype J] [DecidableEq J]
    (A A' : Finset J) (b : J)
    (e : (Z[A,b]).toRepresentation.IntertwiningMap (Z[A',b]).toRepresentation) :=
  let Y := Z[A',b]
  let : AddCommGroup (coindV (B[A']).subtype (Representation.trivial ℂ (B[A']) ℂ)) :=
    Submodule.addCommGroup (R := ℂ) (M := K[J] → ℂ) _
  let : AddCommGroup Y.toSubmodule := Submodule.addCommGroup (R := ℂ) Y.toSubmodule
  subrepresentationQuotient (k := ℂ) (G := K[J]) (V := Y.toSubmodule) (ρ := Y.toRepresentation) e.range

set_option backward.isDefEq.respectTransparency false in
/-- A compact-finite Grassmannian occurrence is exactly a nonzero
intertwiner into the original quotient functions with smooth compact-finite image.

Blueprint: unitary_shimura.type_a_grassmann_successive_quotient
-/
theorem exists_injective_typeAOrthogonalGrassmannCompactFinite_iff
    {J V : Type*} [Fintype J] [DecidableEq J] [AddCommGroup V] [Module ℂ V]
    (A : Finset J) (b : J) (τ : Representation ℂ K[J] V) [Representation.IsIrreducible τ] :
    let := typeAOrthogonalChartedSpace b
    (∃ f : τ.IntertwiningMap (Z[A,b]).toRepresentation, Function.Injective f) ↔
      ∃ f : τ.IntertwiningMap P[A], f ≠ 0 ∧
        ∀ v, ContMDiff Iₛ[J] 𝓘(ℝ, ℂ) ∞ (f v).val ∧ f v ∈ kFiniteVectors P[A] := by
  intro atlas
  let := atlas
  let Z := Z[A,b]
  constructor
  · rintro ⟨f, hf⟩
    let i : Z.toRepresentation.IntertwiningMap P[A] := ⟨Z.toSubmodule.subtype, fun _ ↦ by ext; rfl⟩
    let g := i.comp f
    have hg : Function.Injective g := Subtype.val_injective.comp hf
    let : Nontrivial τ.asModule := IsSimpleModule.nontrivial ℂ[K[J]] τ.asModule
    let : Nontrivial V := τ.asModuleEquiv.symm.toEquiv.nontrivial
    refine ⟨g, fun h ↦ (LinearMap.ne_zero_of_injective (f := g.toLinearMap) hg) (by rw [h]; rfl), ?_⟩
    intro v
    exact (mem_typeAOrthogonalGrassmannCompactFiniteFunctions_iff A b (g v)).mp (f v).property
  · rintro ⟨f, hf, hmem⟩
    have hf' := (IsIrreducible.injective_or_eq_zero f).resolve_right hf
    refine ⟨⟨f.toLinearMap.codRestrict Z.toSubmodule (fun v ↦ ?_),
      fun k ↦ LinearMap.ext fun v ↦ Subtype.ext (f.isIntertwining _ _ k v)⟩,
      fun _ _ h ↦ hf' (congrArg Subtype.val h)⟩
    exact (mem_typeAOrthogonalGrassmannCompactFiniteFunctions_iff A b (f v)).mpr (hmem v)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2400000 in
private theorem grassmannCompactFinite_scalar_of_multiplicity
    {J V : Type*} [Fintype J] [DecidableEq J] [AddCommGroup V] [Module ℂ V]
    [Module ℝ V] [IsScalarTower ℝ ℂ V]
    (A' : Finset J) (b : J) (τ : Representation ℂ K[J] V) [Representation.IsIrreducible τ]
    (hprop : ∀ (hV : Module.Finite ℂ V), IsSmoothFiniteRepresentation (I := Iₛ[J]) hV (τ.comp ιₛ[J]) →
      ∀ f : τ.IntertwiningMap P[A'], f ≠ 0 → ∀ g : τ.IntertwiningMap P[A'], ∃ c : ℂ, g = c • f)
    (f : τ.IntertwiningMap (Z[A',b]).toRepresentation) (hf : Function.Injective f)
    (g : τ.IntertwiningMap (Z[A',b]).toRepresentation) : ∃ c : ℂ, g = c • f := by
  let := typeAOrthogonalChartedSpace b
  let Y := Z[A',b]
  let : AddCommGroup (coindV (B[A']).subtype (Representation.trivial ℂ (B[A']) ℂ)) :=
    Submodule.addCommGroup (R := ℂ) (M := K[J] → ℂ) _
  let : AddCommGroup Y.toSubmodule := Submodule.addCommGroup (R := ℂ) Y.toSubmodule
  obtain ⟨hV, hs⟩ := finite_smooth_of_typeAOrthogonalGrassmannCompactFiniteFunctions A' b τ f hf
  have hτ : IsSmoothFiniteRepresentation (I := Iₛ[J]) hV (τ.comp ιₛ[J]) :=
    hs.comp (ιₛ[J]) (contMDiff_typeASpecialOrthogonal_inclusion b)
  let i : Y.toRepresentation.IntertwiningMap P[A'] := ⟨Y.toSubmodule.subtype, fun _ ↦ by ext; rfl⟩
  let f₀ := i.comp f
  let : Nontrivial τ.asModule := IsSimpleModule.nontrivial ℂ[K[J]] τ.asModule
  let : Nontrivial V := τ.asModuleEquiv.symm.toEquiv.nontrivial
  have hf₀ : f₀ ≠ 0 := fun h ↦
    (LinearMap.ne_zero_of_injective (f := f₀.toLinearMap) (Subtype.val_injective.comp hf)) (by rw [h]; rfl)
  obtain ⟨c, hc⟩ := hprop hV hτ f₀ hf₀ (i.comp g)
  refine ⟨c, DFunLike.ext _ _ fun v ↦ Subtype.ext ?_⟩
  exact DFunLike.congr_fun hc v

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2600000 in
private theorem grassmannSuccessiveQuotient_iff_of_multiplicity
    {J V : Type*} [Fintype J] [DecidableEq J] [AddCommGroup V] [Module ℂ V]
    [Module ℝ V] [IsScalarTower ℝ ℂ V]
    (A A' : Finset J) (b : J) (τ : Representation ℂ K[J] V) [Representation.IsIrreducible τ]
    (e : (Z[A,b]).toRepresentation.IntertwiningMap (Z[A',b]).toRepresentation) (he : Function.Injective e) :
    (∀ (hV : Module.Finite ℂ V), IsSmoothFiniteRepresentation (I := Iₛ[J]) hV (τ.comp ιₛ[J]) →
      ∀ f : τ.IntertwiningMap P[A'], f ≠ 0 → ∀ g : τ.IntertwiningMap P[A'], ∃ c : ℂ, g = c • f) →
    ((∃ g : τ.IntertwiningMap (typeAOrthogonalGrassmannQuotient A A' b e), Function.Injective g) ↔
    (∃ f : τ.IntertwiningMap (Z[A',b]).toRepresentation, Function.Injective f) ∧
      ¬ (∃ f : τ.IntertwiningMap (Z[A,b]).toRepresentation, Function.Injective f)) := by
  intro hprop
  let Z := Z[A,b]
  let Y := Z[A',b]
  let : AddCommGroup (coindV (B[A]).subtype (Representation.trivial ℂ (B[A]) ℂ)) :=
    Submodule.addCommGroup (R := ℂ) (M := K[J] → ℂ) _
  let : AddCommGroup (coindV (B[A']).subtype (Representation.trivial ℂ (B[A']) ℂ)) :=
    Submodule.addCommGroup (R := ℂ) (M := K[J] → ℂ) _
  let : AddCommGroup Z.toSubmodule := Submodule.addCommGroup (R := ℂ) Z.toSubmodule
  let : AddCommGroup Y.toSubmodule := Submodule.addCommGroup (R := ℂ) Y.toSubmodule
  exact exists_injective_intertwiningMap_quotient_range_iff
    (k := ℂ) (G := K[J]) (V := Z.toSubmodule) (W := Y.toSubmodule)
    (ρ := Z.toRepresentation) (σ := Y.toRepresentation) τ
    (isSemisimple_typeAOrthogonalGrassmannCompactFiniteFunctions A' b) e he
    (grassmannCompactFinite_scalar_of_multiplicity A' b τ hprop)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2100000 in
/-- An irreducible type occurs in an even successive Grassmannian quotient
exactly when it occurs in the higher degree and is absent from the lower degree.

Blueprint: unitary_shimura.type_a_grassmann_successive_quotient
-/
theorem exists_injective_typeAEvenGrassmannSuccessiveQuotient_iff
    (r p : ℕ) (hp : p + 1 ≤ r + 1) {V : Type*}
    [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]
    (τ : Representation ℂ K[T₀[r + 1]] V) [Representation.IsIrreducible τ] :
    let x : Fin (r + 1) ↪ T₀[r + 1] := ⟨Sum.inl, Sum.inl_injective⟩
    let b : T₀[r + 1] := .inr (Fin.last r)
    let A := typeAGrassmannCoordinateBlock x ((Nat.le_succ p).trans hp)
    let A' := typeAGrassmannCoordinateBlock x hp
    ∀ e : (Z[A,b]).toRepresentation.IntertwiningMap (Z[A',b]).toRepresentation, Function.Injective e →
      ((∃ g : τ.IntertwiningMap (typeAOrthogonalGrassmannQuotient A A' b e), Function.Injective g) ↔
      (∃ f : τ.IntertwiningMap (Z[A',b]).toRepresentation, Function.Injective f) ∧
        ¬ (∃ f : τ.IntertwiningMap (Z[A,b]).toRepresentation, Function.Injective f)) := by
  intro x b A A' e he
  apply grassmannSuccessiveQuotient_iff_of_multiplicity A A' b τ e he
  intro hV hτ f hf
  let := hV
  let τ₀ : Representation ℂ SO[T₀[r + 1]] V := τ.comp ιₛ[T₀[r + 1]]
  let : Nontrivial τ.asModule := IsSimpleModule.nontrivial ℂ[K[T₀[r + 1]]] τ.asModule
  let : Nontrivial V := τ.asModuleEquiv.symm.toEquiv.nontrivial
  obtain ⟨S, hS⟩ := exists_irreducible_subrepresentation_of_finite τ₀
  let := hS
  let := Module.restrictScalars ℝ ℂ S.toSubmodule
  let := IsScalarTower.restrictScalars ℝ ℂ S.toSubmodule
  let j : S.toRepresentation.IntertwiningMap τ₀ := ⟨S.toSubmodule.subtype, fun _ ↦ by ext; rfl⟩
  have hj : Function.Injective j := Subtype.val_injective
  let hW := Module.Finite.of_injective j.toLinearMap hj
  exact exists_typeAEvenGrassmannIntertwiner_scalar r (p + 1) hp hV hW τ hτ S.toRepresentation j hj f hf

set_option backward.isDefEq.respectTransparency false in
/-- An irreducible type occurs in an odd successive Grassmannian quotient
exactly when it occurs in the higher degree and is absent from the lower degree.

Blueprint: unitary_shimura.type_a_grassmann_successive_quotient
-/
theorem exists_injective_typeAOddGrassmannSuccessiveQuotient_iff
    (r p : ℕ) (hp : p + 1 ≤ r) {V : Type*}
    [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]
    (τ : Representation ℂ K[T₁[r]] V) [Representation.IsIrreducible τ] :
    let x : Fin r ↪ T₁[r] := ⟨fun i ↦ .inr (.inl i), fun _ _ h ↦ Sum.inl.inj (Sum.inr.inj h)⟩
    let b : T₁[r] := .inl ()
    let A := typeAGrassmannCoordinateBlock x ((Nat.le_succ p).trans hp)
    let A' := typeAGrassmannCoordinateBlock x hp
    ∀ e : (Z[A,b]).toRepresentation.IntertwiningMap (Z[A',b]).toRepresentation, Function.Injective e →
      ((∃ g : τ.IntertwiningMap (typeAOrthogonalGrassmannQuotient A A' b e), Function.Injective g) ↔
      (∃ f : τ.IntertwiningMap (Z[A',b]).toRepresentation, Function.Injective f) ∧
        ¬ (∃ f : τ.IntertwiningMap (Z[A,b]).toRepresentation, Function.Injective f)) := by
  intro x b A A' e he
  apply grassmannSuccessiveQuotient_iff_of_multiplicity A A' b τ e he
  intro hV hτ f hf
  exact exists_typeAOddGrassmannIntertwiner_scalar r (p + 1) hp hV τ hτ f hf

end Langlands.RealCoveringGroups
