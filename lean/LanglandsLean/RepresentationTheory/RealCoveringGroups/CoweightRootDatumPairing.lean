import LanglandsLean.RepresentationTheory.RealCoveringGroups.AssociatedRootDatum

/-!
# Cartan integers of the root datum on a coweight lattice

The home entry is `unitary_shimura.associated_root_datum_and_cartan_image`.
The root datum constructed on an intermediate coweight lattice retains the
original rational root pairing's integral Cartan integers on the same indices.
-/

noncomputable section

open Module

namespace Langlands.RealCoveringGroups

variable {ι X Y : Type*} [AddCommGroup X] [Module ℚ X]
  [AddCommGroup Y] [Module ℚ Y]
  (P : RootPairing ι ℚ X Y) [P.IsRootSystem] [P.IsCrystallographic]
  (L : Submodule ℤ Y) [Module.Finite ℤ L]
  (hL : L ≤ integralCoweightLattice P) (hR : P.corootSpan ℤ ≤ L)

/-- The evaluation pairing of the constructed root datum on its roots and
coroots equals the original integral Cartan integer.

Blueprint: unitary_shimura.associated_root_datum_and_cartan_image
-/
theorem rootDatumOnCoweightLattice_root_coroot_pairing (i j : ι) :
    (rootDatumOnCoweightLattice P L hL hR).toLinearMap
      ((rootDatumOnCoweightLattice P L hL hR).root i)
      ((rootDatumOnCoweightLattice P L hL hR).coroot j) = P.pairingIn ℤ i j := by
  apply Int.cast_injective (α := ℚ)
  change (rootOnCoweightLattice P L hL i
    ⟨P.coroot j, hR (P.corootSpanMem ℤ j).property⟩ : ℚ) = (P.pairingIn ℤ i j : ℚ)
  rw [cast_rootOnCoweightLattice]
  exact (P.algebraMap_pairingIn ℤ i j).symm

/-- The integral Cartan integers of the constructed datum are unchanged.

Blueprint: unitary_shimura.associated_root_datum_and_cartan_image
-/
theorem rootDatumOnCoweightLattice_pairingIn (i j : ι) :
    (rootDatumOnCoweightLattice P L hL hR).pairingIn ℤ i j = P.pairingIn ℤ i j := by
  have h := (rootDatumOnCoweightLattice P L hL hR).algebraMap_pairingIn ℤ i j
  change (rootDatumOnCoweightLattice P L hL hR).pairingIn ℤ i j =
    (rootDatumOnCoweightLattice P L hL hR).toLinearMap
      ((rootDatumOnCoweightLattice P L hL hR).root i)
      ((rootDatumOnCoweightLattice P L hL hR).coroot j) at h
  exact h.trans (rootDatumOnCoweightLattice_root_coroot_pairing P L hL hR i j)

end Langlands.RealCoveringGroups