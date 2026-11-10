import LanglandsLean.AlgebraicGroups.RootData.CartanTypeIntegralPairingTransport
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ComplexSplitCartan
import TauCeti.LinearAlgebra.RootSystem.Weyl.CartanType

/-!
# The original real and complex Cartan types

Home node: unitary_shimura.split_complex_cartan_type.
Type agreement follows from the original Cayley root bijection and its
integral pairing identity, without a separate type-comparison hypothesis.
Draft: verification is deferred until all remaining proofs are written.
-/

noncomputable section

open LieAlgebra LieModule Langlands.RootData
open scoped TensorProduct

namespace Langlands.RealCoveringGroups

/-- The original splitting real Cartan and its complex Cayley transport
have the same Cartan type for every pair of auxiliary bases.

Blueprint: unitary_shimura.split_complex_cartan_type
-/
theorem hasCartanType_cayleyCartan_iff
    {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L] [IsKilling ℝ L]
    (a : LieSubalgebra ℝ L) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a L]
    (c : (ℂ ⊗[ℝ] L) ≃ₗ⁅ℂ⁆ (ℂ ⊗[ℝ] L)) :
    let aC := complexifiedLieSubalgebra a
    let : aC.IsCartanSubalgebra := isCartanSubalgebra_complexifiedLieSubalgebra a
    let b := aC.map c.toLieHom
    let : b.IsCartanSubalgebra := isCartanSubalgebra_map_lieEquiv aC c
    let : IsKilling ℂ (ℂ ⊗[ℝ] L) := isKilling_complexification
    ∀ (Δ : (IsKilling.rootSystem a).Base) (Δ' : (IsKilling.rootSystem b).Base)
      (t : TauCeti.DynkinType),
      TauCeti.HasCartanType (IsKilling.rootSystem a) Δ t ↔
        TauCeti.HasCartanType (IsKilling.rootSystem b) Δ' t := by
  classical
  intro aC _ b _ _ Δ Δ' t
  let P := IsKilling.rootSystem a
  let Q := IsKilling.rootSystem b
  obtain ⟨f, _, _, hpair, _⟩ := exists_cayleyCartan_rootEquiv_preserves_length a c
  constructor
  · intro ht
    obtain ⟨d, _, hd⟩ := exists_base_hasCartanType_of_pairingIn_eq P Q f hpair Δ t ht
    exact hd.of_base Δ'
  · intro ht
    have hp (i j : b.root) : Q.pairingIn ℤ i j = P.pairingIn ℤ (f.symm i) (f.symm j) := by
      simpa only [f.apply_symm_apply] using (hpair (f.symm i) (f.symm j)).symm
    obtain ⟨d, _, hd⟩ := exists_base_hasCartanType_of_pairingIn_eq Q P f.symm hp Δ' t ht
    exact hd.of_base Δ

end Langlands.RealCoveringGroups
