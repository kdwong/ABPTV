import LanglandsLean.AlgebraicGroups.RootData.CartanRootPairingTransport
import LanglandsLean.AlgebraicGroups.RootData.LieEquivCartanRoots
import LanglandsLean.RepresentationTheory.RealCoveringGroups.HighestWeightTestedRoots

/-!
# The original component test sets under actual Cartan conjugacy

Home node: unitary_shimura.highest_weight_tested_root_transport.
The odd-B and G2 exceptions, strict shortness, original root-space signs,
and original canonical coroots are retained. Both auxiliary bases are arbitrary.
Draft: verification is deferred until all remaining proofs are written.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false

open LieAlgebra LieModule Langlands.RootData
open scoped Classical

namespace Langlands.RealCoveringGroups

/-- Actual Cartan conjugacy commuting with the involution transports the
literal componentwise coroot set, including both exceptional type clauses.

Blueprint: unitary_shimura.highest_weight_tested_root_transport
-/
theorem image_levelCorootSet_eq_of_cartan_map
    {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L] [IsKilling ℂ L]
    (a b : LieSubalgebra ℂ L) [a.IsCartanSubalgebra] [b.IsCartanSubalgebra]
    (c Θ : L ≃ₗ⁅ℂ⁆ L) (hcomm : ∀ X, Θ (c X) = c (Θ X))
    (hmap : a.map c.toLieHom = b)
    (Δ : (IsKilling.rootSystem a).Base) (Δ' : (IsKilling.rootSystem b).Base) :
    c '' levelCorootSet a Θ Δ = levelCorootSet b Θ Δ' := by
  obtain ⟨E, hcor, _, hlength, hsign⟩ :=
    exists_rootPairingEquiv_preserving_involution_signs a b c Θ hcomm hmap
  have htype (t : TauCeti.DynkinType) :
      TauCeti.HasCartanType (IsKilling.rootSystem a) Δ t ↔
        TauCeti.HasCartanType (IsKilling.rootSystem b) Δ' t := by
    constructor
    · intro h
      exact (h.map E).of_base Δ'
    · intro h
      exact (h.map E.symm).of_base Δ
  have hnc (i : a.root) :
      IsNoncompactImaginaryRoot a Θ i ↔ IsNoncompactImaginaryRoot b Θ (E.indexEquiv i) := by
    rw [isNoncompactImaginaryRoot_iff_rootSpace_sign,
      isNoncompactImaginaryRoot_iff_rootSpace_sign]
    simpa only [neg_one_smul] using hsign i (-1)
  have hcomp (i : a.root) :
      IsCompactImaginaryRoot a Θ i ↔ IsCompactImaginaryRoot b Θ (E.indexEquiv i) := by
    rw [isCompactImaginaryRoot_iff_rootSpace_sign,
      isCompactImaginaryRoot_iff_rootSpace_sign]
    simpa only [one_smul] using hsign i 1
  let ℓa := ((IsKilling.rootSystem a).posRootForm ℤ).rootLength
  let ℓb := ((IsKilling.rootSystem b).posRootForm ℤ).rootLength
  have hℓ (i : a.root) : ℓa i = ℓb (E.indexEquiv i) := hlength i
  have hlong (i : a.root) :
      (∀ j, ℓa j ≤ ℓa i) ↔ ∀ j, ℓb j ≤ ℓb (E.indexEquiv i) := by
    constructor
    · intro h j
      obtain ⟨k, rfl⟩ := E.indexEquiv.surjective j
      rw [← hℓ k, ← hℓ i]
      exact h k
    · intro h j
      rw [hℓ j, hℓ i]
      exact h (E.indexEquiv j)
  have hshort (i : a.root) :
      (∃ j, ℓa i < ℓa j) ↔ ∃ j, ℓb (E.indexEquiv i) < ℓb j := by
    constructor
    · rintro ⟨j, hj⟩
      exact ⟨E.indexEquiv j, by simpa only [hℓ i, hℓ j] using hj⟩
    · rintro ⟨j, hj⟩
      obtain ⟨k, rfl⟩ := E.indexEquiv.surjective j
      exact ⟨k, by simpa only [hℓ i, hℓ k] using hj⟩
  have hflag :
      ((∃ n : ℕ, 2 ≤ n ∧ Odd n ∧
          TauCeti.HasCartanType (IsKilling.rootSystem a) Δ (.B n)) ∨
        TauCeti.HasCartanType (IsKilling.rootSystem a) Δ .G2) ↔
      ((∃ n : ℕ, 2 ≤ n ∧ Odd n ∧
          TauCeti.HasCartanType (IsKilling.rootSystem b) Δ' (.B n)) ∨
        TauCeti.HasCartanType (IsKilling.rootSystem b) Δ' .G2) := by
    simp_rw [htype]
  have hset (i : a.root) :
      i ∈ levelRootSet a Θ Δ ↔ E.indexEquiv i ∈ levelRootSet b Θ Δ' := by
    unfold levelRootSet
    simp only [← hflag]
    split_ifs
    · exact hnc i
    · exact or_congr (and_congr (hnc i) (hlong i))
        (and_congr (hcomp i) (hshort i))
  ext X
  constructor
  · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩
    exact ⟨E.indexEquiv i, (hset i).mp hi, hcor i⟩
  · rintro ⟨i, hi, rfl⟩
    refine ⟨((IsKilling.coroot (E.indexEquiv.symm i).1 : a) : L), ?_, ?_⟩
    · exact ⟨E.indexEquiv.symm i, (hset (E.indexEquiv.symm i)).mpr
        (by simpa only [E.indexEquiv.apply_symm_apply] using hi), rfl⟩
    · simpa only [E.indexEquiv.apply_symm_apply] using
        (hcor (E.indexEquiv.symm i)).symm

/-- An original Lie isomorphism intertwining the original involutions transports
the literal tested coroot sets of the two original Cartan pairs.

Blueprint: unitary_shimura.highest_weight_tested_root_transport
-/
theorem image_levelCorootSet_eq_of_lieEquiv
    {L₁ L₂ : Type*}
    [LieRing L₁] [LieAlgebra ℂ L₁] [FiniteDimensional ℂ L₁] [IsKilling ℂ L₁]
    [LieRing L₂] [LieAlgebra ℂ L₂] [FiniteDimensional ℂ L₂] [IsKilling ℂ L₂]
    (a : LieSubalgebra ℂ L₁) [a.IsCartanSubalgebra]
    (b : LieSubalgebra ℂ L₂) [b.IsCartanSubalgebra]
    (c : L₁ ≃ₗ⁅ℂ⁆ L₂) (Θ₁ : L₁ ≃ₗ⁅ℂ⁆ L₁) (Θ₂ : L₂ ≃ₗ⁅ℂ⁆ L₂)
    (hcomm : ∀ X, Θ₂ (c X) = c (Θ₁ X)) (hmap : a.map c.toLieHom = b)
    (Δ : (IsKilling.rootSystem a).Base) (Δ' : (IsKilling.rootSystem b).Base) :
    c '' levelCorootSet a Θ₁ Δ = levelCorootSet b Θ₂ Δ' := by
  obtain ⟨E, hcor, hspace, hlength⟩ := exists_rootPairingEquiv_of_lieEquiv a b c hmap
  have hsign (α : a.root) (ε : ℂ) :
      (∀ X ∈ rootSpace a (α.1 : a → ℂ), Θ₁ X = ε • X) ↔
        ∀ X ∈ rootSpace b ((E.indexEquiv α).1 : b → ℂ), Θ₂ X = ε • X := by
    constructor
    · intro h X hX
      obtain ⟨Y, rfl⟩ := c.surjective X
      change Θ₂ (c Y) = ε • c Y
      rw [hcomm, h Y ((hspace α Y).mp hX), map_smul]
    · intro h X hX
      apply c.injective
      change c (Θ₁ X) = c (ε • X)
      rw [← hcomm, h (c X) ((hspace α X).mpr hX), map_smul]
  have htype (t : TauCeti.DynkinType) :
      TauCeti.HasCartanType (IsKilling.rootSystem a) Δ t ↔
        TauCeti.HasCartanType (IsKilling.rootSystem b) Δ' t := by
    constructor
    · intro h
      exact (h.map E).of_base Δ'
    · intro h
      exact (h.map E.symm).of_base Δ
  have hnc (i : a.root) :
      IsNoncompactImaginaryRoot a Θ₁ i ↔ IsNoncompactImaginaryRoot b Θ₂ (E.indexEquiv i) := by
    rw [isNoncompactImaginaryRoot_iff_rootSpace_sign,
      isNoncompactImaginaryRoot_iff_rootSpace_sign]
    simpa only [neg_one_smul] using hsign i (-1)
  have hcomp (i : a.root) :
      IsCompactImaginaryRoot a Θ₁ i ↔ IsCompactImaginaryRoot b Θ₂ (E.indexEquiv i) := by
    rw [isCompactImaginaryRoot_iff_rootSpace_sign,
      isCompactImaginaryRoot_iff_rootSpace_sign]
    simpa only [one_smul] using hsign i 1
  let ℓa := ((IsKilling.rootSystem a).posRootForm ℤ).rootLength
  let ℓb := ((IsKilling.rootSystem b).posRootForm ℤ).rootLength
  have hℓ (i : a.root) : ℓa i = ℓb (E.indexEquiv i) := hlength i
  have hlong (i : a.root) :
      (∀ j, ℓa j ≤ ℓa i) ↔ ∀ j, ℓb j ≤ ℓb (E.indexEquiv i) := by
    constructor
    · intro h j
      obtain ⟨k, rfl⟩ := E.indexEquiv.surjective j
      rw [← hℓ k, ← hℓ i]
      exact h k
    · intro h j
      rw [hℓ j, hℓ i]
      exact h (E.indexEquiv j)
  have hshort (i : a.root) :
      (∃ j, ℓa i < ℓa j) ↔ ∃ j, ℓb (E.indexEquiv i) < ℓb j := by
    constructor
    · rintro ⟨j, hj⟩
      exact ⟨E.indexEquiv j, by simpa only [hℓ i, hℓ j] using hj⟩
    · rintro ⟨j, hj⟩
      obtain ⟨k, rfl⟩ := E.indexEquiv.surjective j
      exact ⟨k, by simpa only [hℓ i, hℓ k] using hj⟩
  have hflag :
      ((∃ n : ℕ, 2 ≤ n ∧ Odd n ∧
          TauCeti.HasCartanType (IsKilling.rootSystem a) Δ (.B n)) ∨
        TauCeti.HasCartanType (IsKilling.rootSystem a) Δ .G2) ↔
      ((∃ n : ℕ, 2 ≤ n ∧ Odd n ∧
          TauCeti.HasCartanType (IsKilling.rootSystem b) Δ' (.B n)) ∨
        TauCeti.HasCartanType (IsKilling.rootSystem b) Δ' .G2) := by
    simp_rw [htype]
  have hset (i : a.root) :
      i ∈ levelRootSet a Θ₁ Δ ↔ E.indexEquiv i ∈ levelRootSet b Θ₂ Δ' := by
    unfold levelRootSet
    simp only [← hflag]
    split_ifs
    · exact hnc i
    · exact or_congr (and_congr (hnc i) (hlong i))
        (and_congr (hcomp i) (hshort i))
  ext X
  constructor
  · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩
    exact ⟨E.indexEquiv i, (hset i).mp hi, hcor i⟩
  · rintro ⟨i, hi, rfl⟩
    refine ⟨((IsKilling.coroot (E.indexEquiv.symm i).1 : a) : L₁), ?_, ?_⟩
    · exact ⟨E.indexEquiv.symm i, (hset (E.indexEquiv.symm i)).mpr
        (by simpa only [E.indexEquiv.apply_symm_apply] using hi), rfl⟩
    · simpa only [E.indexEquiv.apply_symm_apply] using
        (hcor (E.indexEquiv.symm i)).symm

end Langlands.RealCoveringGroups
