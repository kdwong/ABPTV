import LanglandsLean.RepresentationTheory.RealCoveringGroups.SignedSubsetRepresentations
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAGenuinePetiteClassification

/-! The parameters and Weyl modules in ABPTV Table 6.

The right factor has dimension `n + 1`. A sign is represented by
`true` for the negative last coordinate. The degree-zero exterior
case is included at degree zero in the first row. -/

noncomputable section

open Representation

namespace Langlands.RealCoveringGroups

/-- The possible left compact highest weights in Table 6. The middle
weight has last coordinate `-1` when its sign is `true`. -/
inductive TypeBSpinTableSixLeftWeight
  | trivial
  | exterior (degree : ℕ)
  | middle (negative : Bool)

/-- A row of Table 6 records a compact type together with its inducing
type. The two even exterior constructors correspond to the two
possible inducing chiralities of the same compact type. -/
inductive TypeBSpinTableSixRow (n : ℕ)
  | singleFactor (inducing : TypeASpinLabel n) (k : Fin ((n + 1) / 2 + 1))
  | evenExterior (he : Even (n + 1)) (k : ℕ) (hk : 0 < k ∧ k ≤ (n + 1) / 2)
      (negative : Bool)
  | evenExteriorOther (he : Even (n + 1)) (k : ℕ) (hk : 0 < k ∧ k ≤ (n + 1) / 2)
      (negative : Bool)
  | oddExterior (ho : Odd (n + 1)) (k : ℕ) (hk : 0 < k ∧ k ≤ (n + 1) / 2)
  | oddMiddle (ho : Odd (n + 1)) (negative : Bool)

namespace TypeBSpinTableSixRow

variable {n : ℕ}
local notation "J" => Fin (n + 1)
local notation "W" => SignedPermutation J

/-- The left compact highest-weight parameter. -/
def leftHighestWeight : TypeBSpinTableSixRow n → TypeBSpinTableSixLeftWeight
  | .singleFactor _ _ => .trivial
  | .evenExterior _ k _ _ => .exterior k
  | .evenExteriorOther _ k _ _ => .exterior k
  | .oddExterior _ k _ => .exterior k
  | .oddMiddle _ negative => .middle negative

/-- The number of entries of magnitude three halves in the right
compact highest weight. -/
def rightDegree : TypeBSpinTableSixRow n → ℕ
  | .singleFactor _ k => k
  | _ => 0

/-- The sign of the last right coordinate of the compact type. -/
def rightNegative : TypeBSpinTableSixRow n → Bool
  | .singleFactor b k => typeAPetiteLastNegative b k
  | .evenExterior _ _ _ negative => negative
  | .evenExteriorOther _ _ _ negative => negative
  | _ => false

/-- The right spin label of the inducing type. -/
def inducingLabel : TypeBSpinTableSixRow n → TypeASpinLabel n
  | .singleFactor b _ => b
  | .evenExterior he k _ negative => ⟨Bool.xor (decide (Odd k)) negative, fun _ ↦ he⟩
  | .evenExteriorOther he k _ negative => ⟨Bool.xor (decide (Odd (k + 1))) negative, fun _ ↦ he⟩
  | _ => ⟨false, fun h ↦ by cases h⟩

/-- The full contravariant Weyl multiplicity from Table 6. -/
def weylRepresentation : TypeBSpinTableSixRow n → FDRep ℂ W
  | .singleFactor _ k =>
      FDRep.of ((typeATwoRowFDRep n k.val).ρ.comp SemidirectProduct.rightHom)
  | .evenExterior _ k _ _ => FDRep.of (signedSubsetRepresentation k)
  | .evenExteriorOther _ k _ _ => FDRep.of (signedSubsetRepresentation (n + 2 - k))
  | .oddExterior _ k _ =>
      FDRep.of ((signedSubsetRepresentation k).prod (signedSubsetRepresentation (n + 2 - k)))
  | .oddMiddle _ _ => FDRep.of (signedSubsetRepresentation ((n + 2) / 2))

end TypeBSpinTableSixRow

end Langlands.RealCoveringGroups
