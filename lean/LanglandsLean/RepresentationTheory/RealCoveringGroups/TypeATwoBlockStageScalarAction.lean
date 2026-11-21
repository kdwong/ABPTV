import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeATwoBlockInducingNormalization
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAParabolicStageBorel
import LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizedInductionStages
import Mathlib.GroupTheory.NoncommCoprod

/-! # The scalar inducing coefficient on the original Levi Borel -/

noncomputable section

open Matrix Representation
open scoped Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

attribute [local instance] locallyCompactSpace_typeAParabolic

variable {J A D : Type*} [Fintype J] [LinearOrder J]
  [Fintype A] [LinearOrder A] [Fintype D] [LinearOrder D]

local notation "B₀[" X "]" => typeAUpperTriangularSubgroup (X)
local notation "m[" e "]" => typeATwoBlockWeights (e)
local notation "P[" e "]" => cocharacterMatrixStabilizer (B := ℝ) m[e]
local notation "L[" e "]" => typeAParabolicLeviSubgroup m[e]
local notation "D[" e "]" => (B₀[J]).comap (L[e]).subtype
local notation "S[" e "]" => (D[e]).comap (typeAParabolicLeviRetraction m[e])

private theorem scalarEnd_apply (u : Module.End ℂ ℂ) (z : ℂ) : u z = u 1 * z := by
  calc
    u z = u (z • (1 : ℂ)) := by simp
    _ = z • u 1 := u.map_smul z 1
    _ = u 1 * z := mul_comm _ _

private theorem scalarEnd_commute (u v : Module.End ℂ ℂ) : Commute u v := by
  apply LinearMap.ext
  intro z
  change u (v z) = v (u z)
  rw [scalarEnd_apply u (v z), scalarEnd_apply v (u z),
    scalarEnd_apply u z, scalarEnd_apply v z]
  ring

/-- The product of the two actual scalar actions transported to the
original Levi Borel.

Blueprint: unitary_shimura.type_a_two_block_inducing_normalization
-/
def typeATwoBlockLeviScalarRepresentation (e : J ≃ A ⊕ D)
    (hA : StrictMono (fun a : A ↦ e.symm (.inl a)))
    (hD : StrictMono (fun d : D ↦ e.symm (.inr d)))
    (σA : Representation ℂ B₀[A] ℂ) (σD : Representation ℂ B₀[D] ℂ) :
    Representation ℂ D[e] ℂ :=
  (σA.noncommCoprod σD (fun a d ↦ scalarEnd_commute (σA a) (σD d))).comp
    (typeATwoBlockLeviBorelEquiv e hA hD).symm.toMulEquiv.toMonoidHom

/-- The stage Borel twist pulls back to the original normalized scalar
representation on the actual ambient Borel.

Blueprint: unitary_shimura.type_a_two_block_inducing_normalization
-/
theorem normalizedInducingRepresentation_typeA_eq_stageTwist
    (e : J ≃ A ⊕ D) (hA : StrictMono (fun a : A ↦ e.symm (.inl a)))
    (hD : StrictMono (fun d : D ↦ e.symm (.inr d)))
    (hsep : ∀ a d, e.symm (.inl a) < e.symm (.inr d))
    {M MA MD : Type*} [Group M] [Group MA] [Group MD]
    (m₀ : B₀[J] →* M) (mA : B₀[A] →* MA) (mD : B₀[D] →* MD)
    (lam : J → ℝ) :
    let lamA : A → ℝ := fun a ↦ lam (e.symm (.inl a))
    let lamD : D → ℝ := fun d ↦ lam (e.symm (.inr d))
    let σA := normalizedInducingRepresentation mA typeAUpperTriangularLog
      (Representation.trivial ℂ MA ℂ) (typeAMatrixPositiveRoots A) (typeAMatrixParameter lamA)
    let σD := normalizedInducingRepresentation mD typeAUpperTriangularLog
      (Representation.trivial ℂ MD ℂ) (typeAMatrixPositiveRoots D) (typeAMatrixParameter lamD)
    let σL := typeATwoBlockLeviScalarRepresentation e hA hD σA σD
    let r := typeAParabolicLeviRetraction m[e]
    let χ : P[e] →* ℂˣ := halfModularCharacter
    let β := typeAParabolicStageBorelEquiv (antitone_typeATwoBlockWeights e hsep)
    normalizedInducingRepresentation m₀ typeAUpperTriangularLog (Representation.trivial ℂ M ℂ)
      (typeAMatrixPositiveRoots J) (typeAMatrixParameter lam) =
      (scalarCharacterTwist (χ.comp (S[e]).subtype) (σL.comp (r.subgroupComap D[e]))).comp
        β.toMulEquiv.toMonoidHom := by
  intro lamA lamD σA σD σL r χ β
  apply MonoidHom.ext
  intro b
  let p := (β b).val
  let l := r.subgroupComap D[e] (β b)
  let E := typeATwoBlockLeviBorelEquiv e hA hD
  let b' := E.symm l
  have h : typeATwoBlockLeviMulEquiv e (b'.1.val,b'.2.val) = r p := by
    have he := congrArg Subtype.val (E.apply_symm_apply l)
    exact he
  change _ = (χ p : ℂ) • (σA b'.1 * σD b'.2)
  exact normalizedInducingRepresentation_typeA_twoBlocks e hA hD hsep
    m₀ mA mD lam b b'.1 b'.2 h

end Langlands.RealCoveringGroups
