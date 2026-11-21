import LanglandsLean.RepresentationTheory.RealCoveringGroups.AssociatedCartanImage

/-!
# Compact image of the associated Cartan map

Home entry: `unitary_shimura.associated_root_datum_and_cartan_image`.
The actual associated lattice maps discharge the lattice-image hypotheses.
The covering commutator formula remains an explicit input: these are
intermediate lemmas for ABPTV 6.3, not an unconditional original-group proof.

## Conversions

`Multiplicative` writes the additive lattice quotient multiplicatively.
`toAddMonoidHom.toMultiplicative` changes notation, not the underlying map.
-/

noncomputable section
namespace Langlands.RealCoveringGroups
open scoped Pointwise commutatorElement
variable {ι X Y : Type*} [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module ℚ Y]
  (P : RootPairing ι ℚ X Y) [Fintype ι] [P.IsRootSystem] [P.IsCrystallographic]

/-- Odd root-length reciprocals give the retained compact centre image,
without a separate lattice-image hypothesis. -/
theorem range_associatedCompactCartanMap_retained_eq_map_center
    (long : ι) (t : ι → ℤ) (ht : ∀ i, ¬ (2 : ℤ) ∣ t i)
    (hlen : ∀ i, (t i : ℚ) * relativeRootLength P long i = 1)
    {E : Type*} [Group E]
    (C : RealCoveringGroup.AlgebraicDoubleCover
      (Multiplicative (P.corootSpan ℤ ⧸ (2 : ℤ) • (⊤ : Submodule ℤ (P.corootSpan ℤ)))) E)
    (hcomm : ∀ (x y : P.corootSpan ℤ) (a b : E),
      C.proj a = Multiplicative.ofAdd (Submodule.Quotient.mk x) →
      C.proj b = Multiplicative.ofAdd (Submodule.Quotient.mk y) →
      ⁅a, b⁆ = C.z ^ integralNormalizedCorootForm P long t hlen x y) :
    (associatedCompactCartanMap
      (associatedLatticeMap P (associatedScaling : Y ≃ₗ[ℚ] Y).toLinearMap
        (P.corootSpan ℤ))).toAddMonoidHom.toMultiplicative.range =
      (Subgroup.center E).map C.proj := by
  apply range_associatedCompactCartanMap_eq_map_center _
    (integralNormalizedCorootForm P long t hlen) _ C hcomm
  exact mem_range_associatedLatticeMap_iff P long t ht hlen _
    (cast_integralNormalizedCorootForm P long t hlen)

/-- The dual compact centre image follows from the normalized integral form,
without a separate lattice-image hypothesis. -/
theorem range_associatedCompactCartanMap_dual_eq_map_center
    (long : ι) (t : ι → ℤ)
    (hlen : ∀ i, (t i : ℚ) * relativeRootLength P long i = 1)
    {E : Type*} [Group E]
    (C : RealCoveringGroup.AlgebraicDoubleCover
      (Multiplicative (P.corootSpan ℤ ⧸ (2 : ℤ) • (⊤ : Submodule ℤ (P.corootSpan ℤ)))) E)
    (hcomm : ∀ (x y : P.corootSpan ℤ) (a b : E),
      C.proj a = Multiplicative.ofAdd (Submodule.Quotient.mk x) →
      C.proj b = Multiplicative.ofAdd (Submodule.Quotient.mk y) →
      ⁅a, b⁆ = C.z ^ integralNormalizedCorootForm P long t hlen x y) :
    (associatedCompactCartanMap
      (associatedLatticeMap P.flip (associatedDualScaling P long : X →ₗ[ℚ] Y)
        (P.corootSpan ℤ))).toAddMonoidHom.toMultiplicative.range =
      (Subgroup.center E).map C.proj := by
  apply range_associatedCompactCartanMap_eq_map_center _
    (integralNormalizedCorootForm P long t hlen) _ C hcomm
  exact mem_range_associatedDualLatticeMap_iff P long _
    (cast_integralNormalizedCorootForm P long t hlen)

/-- For G₂ the compact centre image is trivial under the normalized
commutator formula; the vanishing follows from the actual compact map. -/
theorem map_center_eq_bot_of_isG2 [P.IsG2]
    (long : ι) (t : ι → ℤ) (ht : ∀ i, ¬ (2 : ℤ) ∣ t i)
    (hlen : ∀ i, (t i : ℚ) * relativeRootLength P long i = 1)
    {E : Type*} [Group E]
    (C : RealCoveringGroup.AlgebraicDoubleCover
      (Multiplicative (P.corootSpan ℤ ⧸ (2 : ℤ) • (⊤ : Submodule ℤ (P.corootSpan ℤ)))) E)
    (hcomm : ∀ (x y : P.corootSpan ℤ) (a b : E),
      C.proj a = Multiplicative.ofAdd (Submodule.Quotient.mk x) →
      C.proj b = Multiplicative.ofAdd (Submodule.Quotient.mk y) →
      ⁅a, b⁆ = C.z ^ integralNormalizedCorootForm P long t hlen x y) :
    (Subgroup.center E).map C.proj = ⊥ := by
  rw [← range_associatedCompactCartanMap_retained_eq_map_center P long t ht hlen C hcomm,
    associatedCompactCartanMap_eq_zero_of_isG2 P]
  ext x
  change (∃ y, (1 : Multiplicative _) = x) ↔ x = 1
  simp [eq_comm]

end Langlands.RealCoveringGroups


