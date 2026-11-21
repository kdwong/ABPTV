import LanglandsLean.AlgebraicGroups.RootData.LieEquivCartanScalars
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Root-pairing equivalence under the original Cartan transport

Home node: root_data.cartan_root_pairing_transport.
The weight and coweight maps are the actual inverse Cartan maps.
The original root spaces, canonical coroots, and canonical lengths are retained.
Draft: verification is deferred until all remaining proofs are written.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false

open Module LieAlgebra LieModule

namespace Langlands.RootData

/-- An actual Cartan transport gives an equivalence of the original
root pairings with all original involution-sign and canonical-length identities.

Blueprint: root_data.cartan_root_pairing_transport
-/
theorem exists_rootPairingEquiv_preserving_involution_signs
    {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L] [IsKilling ℂ L]
    (a b : LieSubalgebra ℂ L) [a.IsCartanSubalgebra] [b.IsCartanSubalgebra]
    (c Θ : L ≃ₗ⁅ℂ⁆ L) (hcomm : ∀ X, Θ (c X) = c (Θ X))
    (hmap : a.map c.toLieHom = b) :
    ∃ E : (IsKilling.rootSystem a).Equiv (IsKilling.rootSystem b),
      (∀ i : a.root, ((IsKilling.coroot (E.indexEquiv i).1 : b) : L) =
        c ((IsKilling.coroot i.1 : a) : L)) ∧
      (∀ i : a.root, ∀ X : L,
        c X ∈ rootSpace b ((E.indexEquiv i).1 : b → ℂ) ↔
          X ∈ rootSpace a (i.1 : a → ℂ)) ∧
      (∀ i : a.root, ((IsKilling.rootSystem a).posRootForm ℤ).rootLength i =
        ((IsKilling.rootSystem b).posRootForm ℤ).rootLength (E.indexEquiv i)) ∧
      ∀ (i : a.root) (ε : ℂ),
        (∀ X ∈ rootSpace a (i.1 : a → ℂ), Θ X = ε • X) ↔
          ∀ X ∈ rootSpace b ((E.indexEquiv i).1 : b → ℂ), Θ X = ε • X := by
  exact exists_rootPairingEquiv_intertwining_scalar_actions a b c hmap Θ Θ
    (fun X ↦ (hcomm X).symm)

end Langlands.RootData
