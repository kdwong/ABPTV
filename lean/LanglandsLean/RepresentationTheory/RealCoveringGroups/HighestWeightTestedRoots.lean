import LanglandsLean.AlgebraicGroups.RootData.IrreducibleRootClassification
import LanglandsLean.AlgebraicGroups.RootData.LieRootSystem
import LanglandsLean.RepresentationTheory.RealCoveringGroups.FundamentalCartanNormalizer
import TauCeti.LinearAlgebra.RootSystem.Weyl.CartanType

/-!
# The original imaginary-root test set on one irreducible component

Home node: unitary_shimura.highest_weight_tested_roots.
Each use is componentwise. The base here reads the ambient component type;
it is independent of the positive compact base defining a highest weight.
Longness and strict shortness are measured only in that same component.
Draft: verification is deferred until all final proof sources are ready.
-/

noncomputable section

open LieAlgebra LieModule
open scoped Classical

namespace Langlands.RealCoveringGroups

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
  [IsKilling ℂ L] (b : LieSubalgebra ℂ L) [b.IsCartanSubalgebra]
  (Θ : L ≃ₗ⁅ℂ⁆ L)

/-- An imaginary root vanishes on the anti-fixed part of the original
Cartan under the original complexified Cartan involution.

Blueprint: unitary_shimura.highest_weight_tested_roots
-/
def IsImaginaryRoot (β : b.root) : Prop :=
  ∀ H : b, Θ (H : L) = -(H : L) → β.1 H = 0

/-- A compact imaginary root is imaginary and its original root space
lies in the fixed algebra of the original complexified involution.

Blueprint: unitary_shimura.highest_weight_tested_roots
-/
def IsCompactImaginaryRoot (β : b.root) : Prop :=
  IsImaginaryRoot b Θ β ∧
    ∀ X ∈ rootSpace b (β.1 : b → ℂ), Θ X = X

/-- A noncompact imaginary root is imaginary and its original root space
lies in the anti-fixed space of the original complexified involution.

Blueprint: unitary_shimura.highest_weight_tested_roots
-/
def IsNoncompactImaginaryRoot (β : b.root) : Prop :=
  IsImaginaryRoot b Θ β ∧
    ∀ X ∈ rootSpace b (β.1 : b → ℂ), Θ X = -X

/-- On one irreducible component, the original level test roots are all
noncompact imaginary roots in odd B and G2; otherwise they are the
noncompact long and compact strictly short imaginary roots.

Blueprint: unitary_shimura.highest_weight_tested_roots
-/
def levelRootSet (Δ : (IsKilling.rootSystem b).Base) : Set b.root :=
  if (∃ n : ℕ, 2 ≤ n ∧ Odd n ∧
      TauCeti.HasCartanType (IsKilling.rootSystem b) Δ (.B n)) ∨
      TauCeti.HasCartanType (IsKilling.rootSystem b) Δ .G2 then
    {β | IsNoncompactImaginaryRoot b Θ β}
  else
    {β | (IsNoncompactImaginaryRoot b Θ β ∧
        ∀ γ, ((IsKilling.rootSystem b).posRootForm ℤ).rootLength γ ≤
          ((IsKilling.rootSystem b).posRootForm ℤ).rootLength β) ∨
      (IsCompactImaginaryRoot b Θ β ∧
        ∃ γ, ((IsKilling.rootSystem b).posRootForm ℤ).rootLength β <
          ((IsKilling.rootSystem b).posRootForm ℤ).rootLength γ)}

/-- The original tested coroots are the actual canonical Lie coroots
of the component test roots, included in the original ambient algebra.

Blueprint: unitary_shimura.highest_weight_tested_roots
-/
def levelCorootSet (Δ : (IsKilling.rootSystem b).Base) : Set L :=
  (fun β : b.root ↦ ((IsKilling.coroot β.1 : b) : L)) '' levelRootSet b Θ Δ

/-- The auxiliary ambient base changes neither the component type nor
the original imaginary-root test set.

Blueprint: unitary_shimura.highest_weight_tested_roots
-/
theorem levelRootSet_eq_of_base (Δ Δ' : (IsKilling.rootSystem b).Base) :
    levelRootSet b Θ Δ = levelRootSet b Θ Δ' := by
  let E : (IsKilling.rootSystem b).Base → Prop := fun d ↦
    (∃ n : ℕ, 2 ≤ n ∧ Odd n ∧
      TauCeti.HasCartanType (IsKilling.rootSystem b) d (.B n)) ∨
      TauCeti.HasCartanType (IsKilling.rootSystem b) d .G2
  have hE : E Δ ↔ E Δ' := by
    constructor
    · rintro (⟨n, hn, ho, ht⟩ | ht)
      · exact Or.inl ⟨n, hn, ho, ht.of_base Δ'⟩
      · exact Or.inr (ht.of_base Δ')
    · rintro (⟨n, hn, ho, ht⟩ | ht)
      · exact Or.inl ⟨n, hn, ho, ht.of_base Δ⟩
      · exact Or.inr (ht.of_base Δ)
  unfold levelRootSet
  change (if E Δ then _ else _) = (if E Δ' then _ else _)
  by_cases h : E Δ
  · have h' : E Δ' := hE.mp h
    simp only [if_pos h, if_pos h']
  · have h' : ¬ E Δ' := fun h' ↦ h (hE.mpr h')
    simp only [if_neg h, if_neg h']

/-- The canonical tested coroot set is independent of the auxiliary
ambient base used to read the original component type.

Blueprint: unitary_shimura.highest_weight_tested_roots
-/
theorem levelCorootSet_eq_of_base (Δ Δ' : (IsKilling.rootSystem b).Base) :
    levelCorootSet b Θ Δ = levelCorootSet b Θ Δ' := by
  unfold levelCorootSet
  rw [levelRootSet_eq_of_base b Θ Δ Δ']

/-- The component test set is finite, being a subset of the original
finite root set.

Blueprint: unitary_shimura.highest_weight_tested_roots
-/
theorem finite_levelRootSet (Δ : (IsKilling.rootSystem b).Base) :
    (levelRootSet b Θ Δ).Finite := Set.toFinite _

/-- The original component coroot set is finite.

Blueprint: unitary_shimura.highest_weight_tested_roots
-/
theorem finite_levelCorootSet (Δ : (IsKilling.rootSystem b).Base) :
    (levelCorootSet b Θ Δ).Finite :=
  (finite_levelRootSet b Θ Δ).image _

/-- A nonzero scalar action on an original root space forces the root
to vanish on every anti-fixed original Cartan vector.

Blueprint: unitary_shimura.highest_weight_tested_roots
-/
theorem isImaginaryRoot_of_rootSpace_scalar (β : b.root) (ε : ℂ) (hε : ε ≠ 0)
    (hs : ∀ X ∈ rootSpace b (β.1 : b → ℂ), Θ X = ε • X) :
    IsImaginaryRoot b Θ β := by
  obtain ⟨E, hE, hne⟩ := β.1.exists_ne_zero
  intro H hH
  have hbr : ⁅(H : L), E⁆ = β.1 H • E := IsKilling.lie_eq_smul_of_mem_rootSpace hE H
  have he := congrArg Θ hbr
  rw [Θ.map_lie, hH, hs E hE, neg_lie, lie_smul, hbr, map_smul,
    hs E hE, smul_smul, smul_smul] at he
  have he' : (-(ε * β.1 H)) • E = (ε * β.1 H) • E := by
    simpa only [neg_smul, mul_comm] using he
  have hz : ((-2 : ℂ) * ε * β.1 H) • E = 0 := by
    rw [show (-2 : ℂ) * ε * β.1 H = -(ε * β.1 H) - ε * β.1 H by ring,
      sub_smul, he', sub_self]
  have hz' := (smul_eq_zero.mp hz).resolve_right hne
  exact (mul_eq_zero.mp hz').resolve_left (mul_ne_zero (by norm_num) hε)

/-- The compact sign on the original root space already implies
imaginarity, so both parts of the usual predicate are retained and proved.

Blueprint: unitary_shimura.highest_weight_tested_roots
-/
theorem isCompactImaginaryRoot_iff_rootSpace_sign (β : b.root) :
    IsCompactImaginaryRoot b Θ β ↔
      ∀ X ∈ rootSpace b (β.1 : b → ℂ), Θ X = X := by
  constructor
  · exact fun h ↦ h.2
  · intro h
    refine ⟨isImaginaryRoot_of_rootSpace_scalar b Θ β 1 one_ne_zero ?_, h⟩
    simpa only [one_smul] using h

/-- The noncompact sign on the original root space already implies
imaginarity.

Blueprint: unitary_shimura.highest_weight_tested_roots
-/
theorem isNoncompactImaginaryRoot_iff_rootSpace_sign (β : b.root) :
    IsNoncompactImaginaryRoot b Θ β ↔
      ∀ X ∈ rootSpace b (β.1 : b → ℂ), Θ X = -X := by
  constructor
  · exact fun h ↦ h.2
  · intro h
    refine ⟨isImaginaryRoot_of_rootSpace_scalar b Θ β (-1) (by norm_num) ?_, h⟩
    simpa only [neg_one_smul] using h

/-- A Cartan normalizer commuting with the original involution preserves
the literal componentwise tested coroot set.

Blueprint: unitary_shimura.highest_weight_tested_roots
-/
theorem image_levelCorootSet_eq_of_normalizes
    (c : L ≃ₗ⁅ℂ⁆ L) (hcomm : ∀ X, Θ (c X) = c (Θ X))
    (hmap : b.map c.toLieHom = b) (Δ : (IsKilling.rootSystem b).Base) :
    c '' levelCorootSet b Θ Δ = levelCorootSet b Θ Δ := by
  classical
  obtain ⟨F, hcor, _, hlength, hsign⟩ :=
    exists_rootEquiv_preserving_signs_of_normalizes b c Θ hcomm hmap
  let ℓ := ((IsKilling.rootSystem b).posRootForm ℤ).rootLength
  have hnc (i : b.root) :
      IsNoncompactImaginaryRoot b Θ i ↔ IsNoncompactImaginaryRoot b Θ (F i) := by
    rw [isNoncompactImaginaryRoot_iff_rootSpace_sign,
      isNoncompactImaginaryRoot_iff_rootSpace_sign]
    simpa only [neg_one_smul] using hsign i (-1)
  have hcomp (i : b.root) :
      IsCompactImaginaryRoot b Θ i ↔ IsCompactImaginaryRoot b Θ (F i) := by
    rw [isCompactImaginaryRoot_iff_rootSpace_sign,
      isCompactImaginaryRoot_iff_rootSpace_sign]
    simpa only [one_smul] using hsign i 1
  have hlong (i : b.root) : (∀ j, ℓ j ≤ ℓ i) ↔ ∀ j, ℓ j ≤ ℓ (F i) := by
    rw [show ℓ i = ℓ (F i) from hlength i]
  have hshort (i : b.root) : (∃ j, ℓ i < ℓ j) ↔ ∃ j, ℓ (F i) < ℓ j := by
    rw [show ℓ i = ℓ (F i) from hlength i]
  have hset (i : b.root) : i ∈ levelRootSet b Θ Δ ↔ F i ∈ levelRootSet b Θ Δ := by
    unfold levelRootSet
    split_ifs
    · exact hnc i
    · exact or_congr (and_congr (hnc i) (hlong i))
        (and_congr (hcomp i) (hshort i))
  ext X
  constructor
  · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩
    exact ⟨F i, (hset i).mp hi, hcor i⟩
  · rintro ⟨i, hi, rfl⟩
    refine ⟨((IsKilling.coroot (F.symm i).1 : b) : L), ?_, ?_⟩
    · exact ⟨F.symm i, (hset (F.symm i)).mpr
        (by simpa only [F.apply_symm_apply] using hi), rfl⟩
    · simpa only [F.apply_symm_apply] using (hcor (F.symm i)).symm

end Langlands.RealCoveringGroups
