import LanglandsLean.RepresentationTheory.RealCoveringGroups.RootCommutatorNormalizedForm
import LanglandsLean.RepresentationTheory.RealCoveringGroups.LatticeCommutatorFromGenerators
import LanglandsLean.RepresentationTheory.RealCoveringGroups.AssociatedCompactCartanCenter

/-! # Lattice commutators from original root endpoints

This assembly extends the endpoint formula to all lattice evaluations in the actual
base group. Endpoint compatibility and the original metaplectic criterion are explicit
inputs to this intermediate theorem, not new axioms for ABPTV Lemma 6.3.
-/

noncomputable section
namespace Langlands.RealCoveringGroups
open scoped commutatorElement

variable {I X Y : Type*} [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
    (P : RootPairing I ℚ X Y) [Fintype I] [P.IsRootSystem] [P.IsCrystallographic]
    (long : I) (t : I → ℤ)
    (ht : ∀ i, (t i : ℚ) * relativeRootLength P long i = 1)

open scoped Classical in
/-- Actual projected root endpoints determine all lattice-lift commutators. -/
theorem commutatorElement_lattice_of_root_endpoints
    {G E : Type*} [CommGroup G] [Group E]
    (C : RealCoveringGroup.AlgebraicDoubleCover G E)
    (q : Multiplicative (P.corootSpan ℤ) →* G)
    (m : I → E) (hm : ∀ i, C.proj (m i) = q (Multiplicative.ofAdd (P.corootSpanMem ℤ i)))
    (metaplectic : I → Prop)
    (hmeta : ∀ i, metaplectic i ↔ ¬ (2 : ℤ) ∣ t i)
    (hcomm : ∀ i j, ⁅m i, m j⁆ =
      if metaplectic i ∧ metaplectic j then C.z ^ P.pairingIn ℤ i j else 1)
    (x y : P.corootSpan ℤ) (a b : E)
    (ha : C.proj a = q (Multiplicative.ofAdd x))
    (hb : C.proj b = q (Multiplicative.ofAdd y)) :
    ⁅a, b⁆ = C.z ^ integralNormalizedCorootForm P long t ht x y := by
  apply commutatorElement_lattice_of_generators C q
    (integralNormalizedCorootForm P long t ht) (Set.range (P.corootSpanMem ℤ))
    (closure_range_corootSpanMem_eq_top P) ?_ x y a b ha hb
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
  rw [← hm i, ← hm j, commutatorPairing_apply_proj]
  exact commutatorElement_eq_integralNormalizedCorootForm P long t ht C.z
    (by simpa only [pow_two] using C.z_mul_z) m metaplectic hmeta hcomm i j

open scoped Classical in
/-- The compact centre image follows from the root endpoint calculation and the
associated lattice image. This theorem works on the actual base groups. -/
theorem range_eq_map_center_of_root_endpoints
    {L G G' E : Type*} [AddCommGroup L] [CommGroup G] [Group G'] [Group E]
    (ψ : L →ₗ[ℤ] P.corootSpan ℤ)
    (hψ : ∀ x, x ∈ ψ.range ↔ ∀ y, (2 : ℤ) ∣ integralNormalizedCorootForm P long t ht x y)
    (q : Multiplicative (P.corootSpan ℤ) →* G) (hq : Function.Surjective q)
    (q' : Multiplicative L →* G') (hq' : Function.Surjective q')
    (f : G' →* G) (hf : ∀ x : L, f (q' (Multiplicative.ofAdd x)) =
      q (Multiplicative.ofAdd (ψ x)))
    (C : RealCoveringGroup.AlgebraicDoubleCover G E)
    (m : I → E) (hm : ∀ i, C.proj (m i) = q (Multiplicative.ofAdd (P.corootSpanMem ℤ i)))
    (metaplectic : I → Prop)
    (hmeta : ∀ i, metaplectic i ↔ ¬ (2 : ℤ) ∣ t i)
    (hcomm : ∀ i j, ⁅m i, m j⁆ =
      if metaplectic i ∧ metaplectic j then C.z ^ P.pairingIn ℤ i j else 1) :
    f.range = (Subgroup.center E).map C.proj := by
  exact range_eq_map_center_of_lattice_evaluation ψ
    (integralNormalizedCorootForm P long t ht) hψ q hq q' hq' f hf C
    (commutatorElement_lattice_of_root_endpoints P long t ht C q m hm
      metaplectic hmeta hcomm)

end Langlands.RealCoveringGroups


