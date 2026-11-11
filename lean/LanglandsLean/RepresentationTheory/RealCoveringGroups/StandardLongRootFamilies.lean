import LanglandsLean.AlgebraicGroups.RootData.SpanningLongRootFamilies
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SpanningStronglyOrthogonalRoots
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Self-centralizing long-root families in standard coordinates

Home node: `unitary_shimura.standard_long_root_families`.
The roots, canonical root form, and normalized homomorphisms are the original
objects of the split Cartan. No root family is assumed in the public results.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false

open Module LieAlgebra LieModule
open scoped Classical

namespace Langlands.RealCoveringGroups

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L] [IsKilling ℝ L]
  (a : LieSubalgebra ℝ L) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a L]
  (ϑ : L ≃ₗ⁅ℝ⁆ L) (ha : ∀ h : a, ϑ (h : L) = -(h : L))
  (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ L)
  (hφ : ∀ j, φ j ≠ 0) (he : ∀ j, φ j sl2E ∈ weightSpace L (j.1 : a → ℝ))
  (hτ : ∀ j X, φ j (sl2NegativeTranspose X) = ϑ (φ j X))

include ha hφ he hτ in
private theorem exists_selfCentralizing_family_of_spanning_orthogonal_maximal
    (S : Finset a.root)
    (horth : (↑S : Set a.root).Pairwise (fun i j ↦ (IsKilling.rootSystem a).pairing i j = 0))
    (hmax : ∀ i ∈ S, ∀ j, ((IsKilling.rootSystem a).posRootForm ℤ).rootLength j ≤
      ((IsKilling.rootSystem a).posRootForm ℤ).rootLength i)
    (hspan : Submodule.span ℝ ((IsKilling.rootSystem a).root '' (↑S : Set a.root)) = ⊤) :
    ∃ S : Finset a.root,
      (↑S : Set a.root).Pairwise (IsKilling.rootSystem a).IsStronglyOrthogonal ∧
      (∀ i ∈ S, ∀ j, ((IsKilling.rootSystem a).posRootForm ℤ).rootLength j ≤
        ((IsKilling.rootSystem a).posRootForm ℤ).rootLength i) ∧
      (⨅ j : S, LinearMap.ker (j.1.1 : a →ₗ[ℝ] ℝ)) = ⊥ ∧
      ∀ X : fixedLieSubalgebra ϑ,
        (∀ j ∈ S, ⁅normalizedRootGenerator (φ j), (X : L)⁆ = 0) →
          (X : L) ∈ Submodule.span ℝ
            ((fun j ↦ normalizedRootGenerator (φ j)) '' (↑S : Set a.root)) := by
  let P := IsKilling.rootSystem a
  have hS : (↑S : Set a.root).Pairwise P.IsStronglyOrthogonal := by
    intro i hi j hj hij
    apply isStronglyOrthogonal_of_rootLength_max_in_addSubgroup a (P.posRootForm ℤ) ⊤ i j
      (fun k _ ↦ hmax i hi k) (by trivial) (by trivial)
    exact horth hj hi hij.symm
  have hker : (⨅ j : S, LinearMap.ker (j.1.1 : a →ₗ[ℝ] ℝ)) = ⊥ := by
    apply bot_unique
    intro x hx
    change x = 0
    apply (Module.forall_dual_apply_eq_zero_iff ℝ x).mp
    intro f
    have hf : f ∈ Submodule.span ℝ (P.root '' (↑S : Set a.root)) :=
      hspan.symm ▸ Submodule.mem_top
    induction hf using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨j, hj, rfl⟩ := hf
      exact (iInf_le (fun j : S ↦ LinearMap.ker (j.1.1 : a →ₗ[ℝ] ℝ)) ⟨j, hj⟩) hx
    | zero => simp
    | add f g hf hg ihf ihg => simpa only [LinearMap.add_apply, ihf, ihg, add_zero]
    | smul r f hf ih => simpa only [LinearMap.smul_apply, ih, smul_zero]
  refine ⟨S, hS, hmax, hker, ?_⟩
  intro X hX
  exact selfCentralizing_compact_root_span_of_commonRootKernel_eq_bot a ϑ ha S hS φ
    (fun j _ ↦ hφ j) (fun j _ ↦ he j) (fun j _ ↦ hτ j) hker X hX

include ha hφ he hτ in
/-- A standard C realization constructs the all-long strongly orthogonal family
with zero common root kernel and self-centralizing original compact generators.

Blueprint: unitary_shimura.standard_long_root_families
-/
theorem exists_selfCentralizing_maximal_family_of_rootSetC
    {I : Type*} [Fintype I] (e : Basis I ℝ (Module.Dual ℝ a)) (c : ℝ) (hc : 0 < c)
    (hform : ∀ i j, ((IsKilling.rootSystem a).posRootForm ℤ).form (e i) (e j) =
      if i = j then c else 0)
    (hroots : Set.range (IsKilling.rootSystem a).root = Langlands.RootData.rootSetC e) :
    ∃ S : Finset a.root,
      (↑S : Set a.root).Pairwise (IsKilling.rootSystem a).IsStronglyOrthogonal ∧
      (∀ i ∈ S, ∀ j, ((IsKilling.rootSystem a).posRootForm ℤ).rootLength j ≤
        ((IsKilling.rootSystem a).posRootForm ℤ).rootLength i) ∧
      (⨅ j : S, LinearMap.ker (j.1.1 : a →ₗ[ℝ] ℝ)) = ⊥ ∧
      ∀ X : fixedLieSubalgebra ϑ,
        (∀ j ∈ S, ⁅normalizedRootGenerator (φ j), (X : L)⁆ = 0) →
          (X : L) ∈ Submodule.span ℝ
            ((fun j ↦ normalizedRootGenerator (φ j)) '' (↑S : Set a.root)) := by
  obtain ⟨S, _, horth, hmax, hspan⟩ :=
    Langlands.RootData.exists_spanning_orthogonal_maximal_family_of_rootSetC
      (IsKilling.rootSystem a) ((IsKilling.rootSystem a).posRootForm ℤ) e c hc hform hroots
  exact exists_selfCentralizing_family_of_spanning_orthogonal_maximal
    a ϑ ha φ hφ he hτ S horth hmax hspan

include ha hφ he hτ in
/-- A standard even-rank B realization constructs the all-long strongly orthogonal
family with zero common root kernel and self-centralizing original generators.

Blueprint: unitary_shimura.standard_long_root_families
-/
theorem exists_selfCentralizing_maximal_family_of_rootSetB_even
    {I : Type*} [Fintype I] (e : Basis (I × Fin 2) ℝ (Module.Dual ℝ a))
    (c : ℝ) (hc : 0 < c)
    (hform : ∀ i j, ((IsKilling.rootSystem a).posRootForm ℤ).form (e i) (e j) =
      if i = j then c else 0)
    (hroots : Set.range (IsKilling.rootSystem a).root = Langlands.RootData.rootSetB e) :
    ∃ S : Finset a.root,
      (↑S : Set a.root).Pairwise (IsKilling.rootSystem a).IsStronglyOrthogonal ∧
      (∀ i ∈ S, ∀ j, ((IsKilling.rootSystem a).posRootForm ℤ).rootLength j ≤
        ((IsKilling.rootSystem a).posRootForm ℤ).rootLength i) ∧
      (⨅ j : S, LinearMap.ker (j.1.1 : a →ₗ[ℝ] ℝ)) = ⊥ ∧
      ∀ X : fixedLieSubalgebra ϑ,
        (∀ j ∈ S, ⁅normalizedRootGenerator (φ j), (X : L)⁆ = 0) →
          (X : L) ∈ Submodule.span ℝ
            ((fun j ↦ normalizedRootGenerator (φ j)) '' (↑S : Set a.root)) := by
  obtain ⟨S, horth, hmax, hspan⟩ :=
    Langlands.RootData.exists_spanning_orthogonal_maximal_family_of_rootSetB_even
      (IsKilling.rootSystem a) ((IsKilling.rootSystem a).posRootForm ℤ) e c hc hform hroots
  exact exists_selfCentralizing_family_of_spanning_orthogonal_maximal
    a ϑ ha φ hφ he hτ S horth hmax hspan

include ha hφ he hτ in
/-- A standard F4 realization constructs the all-long strongly orthogonal family
with zero common root kernel and self-centralizing original compact generators.

Blueprint: unitary_shimura.standard_long_root_families
-/
theorem exists_selfCentralizing_maximal_family_of_rootSetF4
    (e : Basis (Fin 4) ℝ (Module.Dual ℝ a)) (c : ℝ) (hc : 0 < c)
    (hform : ∀ i j, ((IsKilling.rootSystem a).posRootForm ℤ).form (e i) (e j) =
      if i = j then c else 0)
    (hroots : Set.range (IsKilling.rootSystem a).root = Langlands.RootData.rootSetF4 e) :
    ∃ S : Finset a.root,
      (↑S : Set a.root).Pairwise (IsKilling.rootSystem a).IsStronglyOrthogonal ∧
      (∀ i ∈ S, ∀ j, ((IsKilling.rootSystem a).posRootForm ℤ).rootLength j ≤
        ((IsKilling.rootSystem a).posRootForm ℤ).rootLength i) ∧
      (⨅ j : S, LinearMap.ker (j.1.1 : a →ₗ[ℝ] ℝ)) = ⊥ ∧
      ∀ X : fixedLieSubalgebra ϑ,
        (∀ j ∈ S, ⁅normalizedRootGenerator (φ j), (X : L)⁆ = 0) →
          (X : L) ∈ Submodule.span ℝ
            ((fun j ↦ normalizedRootGenerator (φ j)) '' (↑S : Set a.root)) := by
  obtain ⟨S, horth, hmax, hspan⟩ :=
    Langlands.RootData.exists_spanning_orthogonal_maximal_family_of_rootSetF4
      (IsKilling.rootSystem a) ((IsKilling.rootSystem a).posRootForm ℤ) e c hc hform hroots
  exact exists_selfCentralizing_family_of_spanning_orthogonal_maximal
    a ϑ ha φ hφ he hτ S horth hmax hspan

end Langlands.RealCoveringGroups
