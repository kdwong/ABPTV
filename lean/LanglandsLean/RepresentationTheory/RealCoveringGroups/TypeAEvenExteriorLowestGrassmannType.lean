import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAEvenExteriorGrassmannQuotient
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAGrassmannQuotientWeight
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAEvenGrassmannWeightProfile

/-! # The lowest exterior type in the even successive Grassmannian quotient -/

noncomputable section

open Matrix Module Representation
open scoped ContDiff Manifold Matrix.Norms.Operator MonoidAlgebra TensorProduct

namespace Langlands.RealCoveringGroups

open scoped SpecialOrthogonalCayley
attribute [local instance] LieRing.ofAssociativeRing
set_option quotPrecheck false

local notation "T[" r "]" => (Fin (r + 1) ⊕ Fin (r + 1))
local notation "K[" J "]" => typeAGeneralLinearOrthogonalSubgroup J
local notation "SO[" J "]" => ↥(Matrix.specialOrthogonalGroup J ℝ)
local notation "Iₛ[" J "]" => 𝓘(ℝ, ↥(LieSubalgebra.toSubmodule (LieAlgebra.Orthogonal.so J ℝ)))
local notation "𝔨[" J "]" => GroupLieAlgebra Iₛ[J] SO[J]
local notation "ιₛ[" U "]" => ((GeneralLinearGroup.det.comp (K[U]).subtype).ker.subtype.comp
  (typeASpecialOrthogonalToDeterminantKernel (J := U)))
local notation "op[" r "]" => (orthogonalEvenOpposite (ι := Fin (r + 1)))
local notation "ho[" r "]" => (orthogonalEvenOpposite_involutive (ι := Fin (r + 1)))
local notation "L[" r "]" => skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix op[r])
local notation "Planes[" r "]" => (Fin (r + 1) → (Fin 2 ⊕ Fin (Fintype.card T[r] - 2)) ≃ T[r])
local notation "W[" J "," q "]" => (⋀[ℂ]^q (J → ℂ))
local notation "V[" J "," q "]" => (W[J,q] ⊗[ℂ] W[J,q])
local notation "Z[" A "," b "]" => typeAOrthogonalGrassmannCompactFiniteFunctions A b

attribute [local instance] evenExteriorGrassmannOrder evenExteriorGrassmannRegularity
  evenExteriorGrassmannTensorGroup evenExteriorGrassmannTensorReal evenExteriorGrassmannTensorTower

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1500000 in
private theorem liftGrassmannQuotientOccurrence
    {J U : Type*} [Fintype J] [DecidableEq J] [AddCommGroup U] [Module ℂ U]
    (A A' : Finset J) (b : J) (τ : Representation ℂ K[J] U)
    (f : (Z[A,b]).toRepresentation.IntertwiningMap (Z[A',b]).toRepresentation)
    (z : τ.IntertwiningMap (typeAOrthogonalGrassmannQuotient A A' b f))
    (hz : Function.Injective z) :
    ∃ g : τ.IntertwiningMap (Z[A',b]).toRepresentation, Function.Injective g := by
  let Y := Z[A',b]
  let B := typeAOrthogonalBlockSubgroup A'
  let : AddCommGroup (Representation.coindV B.subtype (Representation.trivial ℂ B ℂ)) :=
    Submodule.addCommGroup (R := ℂ) (M := K[J] → ℂ) _
  let : AddCommGroup Y.toSubmodule := Submodule.addCommGroup (R := ℂ) Y.toSubmodule
  have hsem : IsSemisimpleRepresentation Y.toRepresentation :=
    isSemisimple_typeAOrthogonalGrassmannCompactFiniteFunctions A' b
  obtain ⟨s, hs⟩ := exists_subrepresentationQuotient_section f.range hsem
  let π := subrepresentationQuotientMap f.range
  have hs' : Function.Injective s := fun x y he ↦
    (hs x).symm.trans ((congrArg π he).trans (hs y))
  exact ⟨s.comp z, hs'.comp hz⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1500000 in
private theorem coindOccurrence_of_grassmannCompactFinite
    {J U : Type*} [Fintype J] [DecidableEq J] [AddCommGroup U] [Module ℂ U]
    (A : Finset J) (b : J) (τ : Representation ℂ K[J] U) [IsIrreducible τ]
    (g : τ.IntertwiningMap (Z[A,b]).toRepresentation) (hg : Function.Injective g) :
    let B := typeAOrthogonalBlockSubgroup A
    ∃ u : τ.IntertwiningMap (Representation.coind B.subtype (Representation.trivial ℂ B ℂ)),
      u ≠ 0 := by
  have h := (exists_injective_typeAOrthogonalGrassmannCompactFinite_iff A b τ).mp ⟨g, hg⟩
  obtain ⟨u, hu, _⟩ := h
  exact ⟨u, hu⟩

set_option maxHeartbeats 4300000 in
/-- In every even successive Grassmannian quotient the prescribed exterior
type attains the shifted norm bound, and every equality case is equivalent
to that exterior type.

Blueprint: unitary_shimura.type_a_even_exterior_lowest_grassmann_type
-/
theorem exists_typeAEvenExteriorLowestGrassmannType (r k : ℕ) (hk : k + 1 ≤ r + 1)
    (hV : Module.Finite ℂ V[T[r],k + 1]) :
    let n : Fin (r + 1) ↪ T[r] := ⟨Sum.inl, Sum.inl_injective⟩
    let b : T[r] := .inr (Fin.last r)
    let A := typeAGrassmannCoordinateBlock n ((Nat.le_succ k).trans hk)
    let A' := typeAGrassmannCoordinateBlock n hk
    ∀ f : (Z[A,b]).toRepresentation.IntertwiningMap (Z[A',b]).toRepresentation,
      Function.Injective f →
      let μ := typeAExteriorHighestWeight (l := r + 1) (k + 1) false
      let h := evenDecreasingPairHeight (r + 1)
      let Q := orthogonalPairingRootVector op[r] ho[r]
      let Z (e : Planes[r]) (i : Fin (r + 1)) := Complex.I ⊗ₜ[ℝ] rootCompactGenerator (I := Iₛ[T[r]])
        (typeACompactPlaneRotation (e i)) (typeACompactPlaneRotation_zero (e i))
      ∃ (p : Fin (k + 1) × Bool ↪ T[r]) (c : Fin (k + 1) → ℂ), (∀ i, c i * c i = -1) ∧
        let x := coordinatePairWedge p c ⊗ₜ[ℂ] coordinatePairWedge p c
        let P := typeAOrthogonalExteriorOrbit (k + 1) x
        let C := compactExteriorTensorOrbitSpan (k + 1) x
        let ρ := P.toRepresentation
        let τ := C.toRepresentation
        letI : Module ℝ C.toSubmodule := Module.restrictScalars ℝ ℂ _
        letI : IsScalarTower ℝ ℂ C.toSubmodule := IsScalarTower.restrictScalars ℝ ℂ _
        IsIrreducible ρ ∧ IsIrreducible τ ∧
        (∃ z : ρ.IntertwiningMap (typeAOrthogonalGrassmannQuotient A A' b f), Function.Injective z) ∧
        ∃ (hC : Module.Finite ℂ C.toSubmodule)
          (hsC : IsSmoothFiniteRepresentation (I := Iₛ[T[r]]) hC τ)
          (e : Planes[r]) (E : (ℂ ⊗[ℝ] 𝔨[T[r]]) ≃ₗ⁅ℂ⁆ L[r]) (v : C.toSubmodule),
          (∀ i, e i (.inl 0) = .inl i ∧ e i (.inl 1) = .inr i ∧ E (Z e i) = Q (.inr i) (.inr i)) ∧
          v ≠ 0 ∧
          (∀ i, complexifiedFiniteRepresentationDifferential hC τ hsC
            (E.symm (Q (.inr i) (.inr i))) v = (μ i : ℂ) • v) ∧
          (∀ i j, h j < h i → complexifiedFiniteRepresentationDifferential hC τ hsC
            (E.symm (Q i j)) v = 0) ∧
          ∀ {U : Type*} [AddCommGroup U] [Module ℂ U] [Module ℝ U] [IsScalarTower ℝ ℂ U]
            (σ : Representation ℂ K[T[r]] U) [IsIrreducible σ]
            (w₀ : σ.IntertwiningMap (typeAOrthogonalGrassmannQuotient A A' b f)), Function.Injective w₀ →
              let υ : Representation ℂ SO[T[r]] U := σ.comp ιₛ[T[r]]
              ∃ R : Subrepresentation υ,
                Representation.IsIrreducible R.toRepresentation ∧
                ∃ (hR : Module.Finite ℂ R.toSubmodule)
                  (hsR : IsSmoothFiniteRepresentation (I := Iₛ[T[r]]) hR R.toRepresentation)
                  (e' : Planes[r]) (E' : (ℂ ⊗[ℝ] 𝔨[T[r]]) ≃ₗ⁅ℂ⁆ L[r]) (w : R.toSubmodule)
                  (m : Fin (r + 1) → ℤ),
                  (∀ i, e' i (.inl 0) = .inl i ∧ e' i (.inl 1) = .inr i ∧ E' (Z e' i) = Q (.inr i) (.inr i)) ∧
                  w ≠ 0 ∧
                  (∀ i, complexifiedFiniteRepresentationDifferential hR R.toRepresentation hsR
                    (E'.symm (Q (.inr i) (.inr i))) w = (m i : ℂ) • w) ∧
                  (∀ i j, h j < h i → complexifiedFiniteRepresentationDifferential hR R.toRepresentation hsR
                    (E'.symm (Q i j)) w = 0) ∧
                  typeACompactWeightNorm false μ ≤ typeACompactWeightNorm false m ∧
                  (typeACompactWeightNorm false μ = typeACompactWeightNorm false m → Nonempty (ρ.Equiv σ)) := by
  intro n b A A' f hf μ h Q Z
  have hocc := exists_typeAEvenExteriorGrassmannQuotient_with_matrix r k hk hV f hf
  obtain ⟨φ, F, hs, e, p, c, hc, hφ, hF, he, hIC, hIP, hxD, hxR, z, hz⟩ := hocc
  let := typeAOrthogonalChartedSpace b
  let E := φ.trans F
  let x := coordinatePairWedge p c ⊗ₜ[ℂ] coordinatePairWedge p c
  let P := typeAOrthogonalExteriorOrbit (k + 1) x
  let C := compactExteriorTensorOrbitSpan (k + 1) x
  let ρ := P.toRepresentation
  let τ := C.toRepresentation
  let : IsIrreducible ρ := hIP
  let : IsIrreducible τ := hIC
  let : Module ℝ P.toSubmodule := Module.restrictScalars ℝ ℂ _
  let : IsScalarTower ℝ ℂ P.toSubmodule := IsScalarTower.restrictScalars ℝ ℂ _
  let : Module ℝ C.toSubmodule := Module.restrictScalars ℝ ℂ _
  let : IsScalarTower ℝ ℂ C.toSubmodule := IsScalarTower.restrictScalars ℝ ℂ _
  let := hV
  have hx : x ≠ 0 := by
    intro hx₀
    have hbot : P.toSubmodule = ⊥ := by
      change Submodule.span ℂ (Set.range
        (fun g : K[T[r]] ↦ typeAOrthogonalExteriorTensorRepresentation (k + 1) g x)) = ⊥
      simp [hx₀]
    let : Subsingleton P.toSubmodule := Submodule.subsingleton_iff_eq_bot.mpr hbot
    exact (bot_ne_top : (⊥ : Subrepresentation ρ) ≠ ⊤)
      (Subrepresentation.toSubmodule_injective (Subsingleton.elim _ _))
  let j := C.toSubmodule.subtype
  have hj : Function.Injective j := Subtype.val_injective
  let hC := Module.Finite.of_injective j hj
  let σ₀ := compactExteriorTensorRepresentation (ι := T[r]) (k + 1)
  have hjg (t : SO[T[r]]) (u : C.toSubmodule) : j (τ t u) = σ₀ t (j u) := rfl
  let hsC := isSmoothFiniteRepresentation_of_injective_intertwining hV hC σ₀ τ hs j hj hjg
  let v : C.toSubmodule := ⟨x, Submodule.subset_span ⟨1, by
    change σ₀ 1 x = x
    rw [map_one, Module.End.one_apply]⟩⟩
  have hv : v ≠ 0 := fun h₀ ↦ hx (congrArg Subtype.val h₀)
  have hnat (X : L[r]) : j (complexifiedFiniteRepresentationDifferential hC τ hsC (E.symm X) v) =
      complexifiedFiniteRepresentationDifferential hV σ₀ hs (E.symm X) x :=
    complexifiedFiniteRepresentationDifferential_natural_of_intertwining
      hV hC σ₀ τ hs hsC j hjg (E.symm X) v
  have hvD (i : Fin (r + 1)) : complexifiedFiniteRepresentationDifferential hC τ hsC
      (E.symm (Q (.inr i) (.inr i))) v = (μ i : ℂ) • v := by
    apply hj
    rw [hnat, map_smul]
    exact hxD i
  have hvR (i j' : T[r]) (hij : h j' < h i) : complexifiedFiniteRepresentationDifferential hC τ hsC
      (E.symm (Q i j')) v = 0 := by
    apply hj
    rw [hnat, map_zero]
    exact hxR i j' hij
  have hCP : C.toSubmodule ≤ P.toSubmodule := by
    have hspan : P.toSubmodule = C.toSubmodule ⊔
        (compactExteriorTensorOrbitSpan (k + 1)
          (typeAOrthogonalExteriorTensorRepresentation (k + 1) (typeAOrthogonalReflection b) x)).toSubmodule :=
      typeAOrthogonalExteriorOrbitSpan_eq_sup b (k + 1) x
    exact le_sup_left.trans hspan.symm.le
  let ρ₁ : Representation ℂ SO[T[r]] P.toSubmodule := ρ.comp ιₛ[T[r]]
  let jC : τ.IntertwiningMap ρ₁ :=
    ⟨Submodule.inclusion hCP, fun t ↦ LinearMap.ext fun u ↦ Subtype.ext (by
      change σ₀ t u.val = typeAOrthogonalExteriorTensorRepresentation (k + 1) (ιₛ[T[r]] t) u.val
      rw [typeAOrthogonalExteriorTensor_apply_specialOrthogonal])⟩
  have hjC : Function.Injective jC := Submodule.inclusion_injective hCP
  have hliftP := liftGrassmannQuotientOccurrence A A' b ρ f z hz
  obtain ⟨g, hg⟩ := hliftP
  let jP := P.toSubmodule.subtype
  have hjP : Function.Injective jP := Subtype.val_injective
  let hP := Module.Finite.of_injective jP hjP
  have hjPg (t : SO[T[r]]) (u : P.toSubmodule) : jP (ρ₁ t u) = σ₀ t (jP u) :=
    LinearMap.congr_fun (typeAOrthogonalExteriorTensor_apply_specialOrthogonal (k + 1) t) u.val
  let hρ := isSmoothFiniteRepresentation_of_injective_intertwining hV hP σ₀ ρ₁ hs jP hjP hjPg
  have huP := coindOccurrence_of_grassmannCompactFinite A' b ρ g hg
  obtain ⟨u, hu⟩ := huP
  refine ⟨p, c, hc, hIP, hIC, ⟨z, hz⟩, hC, hsC, e, E, v, he, hv, hvD, hvR, ?_⟩
  intro U _ _ _ _ σ hIσ w₀ hw₀ υ
  have hliftU := liftGrassmannQuotientOccurrence A A' b σ f w₀ hw₀
  obtain ⟨g', hg'⟩ := hliftU
  obtain ⟨hU, hsU⟩ := finite_smooth_of_typeAOrthogonalGrassmannCompactFiniteFunctions A' b σ g' hg'
  let := hU
  let : Nontrivial σ.asModule := IsSimpleModule.nontrivial ℂ[K[T[r]]] σ.asModule
  let : Nontrivial U := σ.asModuleEquiv.symm.toEquiv.nontrivial
  obtain ⟨R, hIR⟩ := exists_irreducible_subrepresentation_of_finite υ
  let := hIR
  let jR : R.toRepresentation.IntertwiningMap υ := ⟨R.toSubmodule.subtype, fun _ ↦ by ext; rfl⟩
  have hjR : Function.Injective jR := Subtype.val_injective
  let hR := Module.Finite.of_injective jR.toLinearMap hjR
  obtain ⟨hsR, e', E', w, m, he', hw, hwD, hwR, _, hdom, _, hle, heq⟩ :=
    exists_typeAEvenGrassmannHighestWeight_of_successiveQuotient r k hk hR σ R.toRepresentation jR hjR f hf w₀ hw₀
  refine ⟨R, hIR, hR, hsR, e', E', w, m, he', hw, hwD, hwR, hle, ?_⟩
  intro hem
  have habs := heq.mp hem
  have hm (i : Fin (r + 1)) (hi : i ≠ Fin.last r) : m i = μ i := by
    have hlt : i < Fin.last r := lt_of_le_of_ne (Fin.le_last i) hi
    exact (abs_of_nonneg ((abs_nonneg _).trans (hdom i (Fin.last r) hlt))).symm.trans (habs i)
  have hlast : |m (Fin.last r)| = |μ (Fin.last r)| :=
    (habs _).trans (abs_of_nonneg ((typeAExteriorHighestWeight_properties hk false).2.2.1 rfl _)).symm
  have huU := coindOccurrence_of_grassmannCompactFinite A' b σ g' hg'
  obtain ⟨u', hu'⟩ := huU
  have hσ : IsSmoothFiniteRepresentation (I := Iₛ[T[r]]) hU υ :=
    hsU.comp (ιₛ[T[r]]) (contMDiff_typeASpecialOrthogonal_inclusion b)
  obtain ⟨a⟩ := exists_typeAEvenGrassmannOrthogonalEquiv_of_matching_profiles
    r (k + 1) (k + 1) hk hk hU hP hR hC σ ρ hσ hρ R.toRepresentation τ hsR hsC jR hjR jC hjC
    e' e E' φ hφ F hF w v hw hv m μ he' he hwD hvD hwR hvR hm hlast u' u hu' hu
  exact ⟨a.symm⟩

end Langlands.RealCoveringGroups
