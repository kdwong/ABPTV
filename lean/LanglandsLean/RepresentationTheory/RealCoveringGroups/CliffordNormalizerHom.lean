import LanglandsLean.RepresentationTheory.RealCoveringGroups.CliffordVolumeHom
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ComplexSpinConjugation
import Mathlib.RepresentationTheory.Intertwining
import Mathlib.RepresentationTheory.Subrepresentation

/-! The conjugation modules giving the spin and half-spin Hom spaces. -/

noncomputable section

open CliffordAlgebra Module Representation
open Langlands.ClassicalAndExceptionalGroups

namespace Langlands.RealCoveringGroups

set_option quotPrecheck false

variable {G A V : Type*} [Group G] [Ring A] [Algebra ℂ A]
  [AddCommGroup V] [Module ℂ V]

/-- A unit-valued homomorphism acts on its algebra by conjugation. -/
def algebraUnitConjugation (u : G →* Aˣ) : Representation ℂ G A where
  toFun g :=
    { toFun := fun x ↦ (u g : A) * x * (↑((u g)⁻¹) : A)
      map_add' := fun x y ↦ by simp only [mul_add, add_mul]
      map_smul' := fun c x ↦ by
        simp only [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, RingHom.id_apply] }
  map_one' := LinearMap.ext fun x ↦ by simp
  map_mul' g h := LinearMap.ext fun x ↦ by
    change (u (g * h) : A) * x * (↑((u (g * h))⁻¹) : A) =
      (u g : A) * ((u h : A) * x * (↑((u h)⁻¹) : A)) * (↑((u g)⁻¹) : A)
    simp only [map_mul, mul_inv_rev, Units.val_mul, mul_assoc]

local notation "ρ[" F "," u "]" => (F : A ≃ₐ[ℂ] Module.End ℂ V).toAlgHom.toMonoidHom.comp
  ((Units.coeHom A).comp u)

/-- An algebra identification with the full endomorphism algebra gives the
Hom of the associated representation with itself, equivariantly. -/
def algebraUnitConjugationEquivHom (F : A ≃ₐ[ℂ] Module.End ℂ V) (u : G →* Aˣ) :
    (algebraUnitConjugation u).Equiv (linHom ρ[F,u] ρ[F,u]) := by
  refine Representation.Equiv.mk F.toLinearEquiv ?_
  intro g
  apply LinearMap.ext
  intro x
  apply LinearMap.ext
  intro v
  change F ((u g : A) * x * (↑((u g)⁻¹) : A)) v =
    F (u g : A) (F x (F (u g⁻¹ : A) v))
  rw [map_inv u, map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply]

/-- The two simultaneous volume eigenvalue conditions are invariant
under conjugation by units commuting with the volume. -/
def volumeHomConjugation (u : G →* Aˣ) (ω : A)
    (hu : ∀ g, Commute ω (u g : A)) (ε γ : ℂ) :
    Subrepresentation (algebraUnitConjugation u) where
  toSubmodule := volumeHomSubmodule ω ε γ
  apply_mem_toSubmodule g x hx :=
    conjugate_mem_volumeHomSubmodule ω ε γ (u g) (hu g) x hx

/-- The volume eigenspaces in the endomorphism realization are
subrepresentations of the unit action. -/
def algebraVolumeEigenspace (F : A ≃ₐ[ℂ] Module.End ℂ V)
    (u : G →* Aˣ) (ω : A) (hu : ∀ g, Commute ω (u g : A)) (ε : ℂ) :
    Subrepresentation ρ[F,u] where
  toSubmodule := (F ω).eigenspace ε
  apply_mem_toSubmodule g x hx := by
    have h := (hu g).map F
    apply Module.End.mem_eigenspace_iff.mpr
    change F ω (F (u g : A) x) = ε • F (u g : A) x
    change (F ω * F (u g : A)) x = _
    rw [h.eq]
    change F (u g : A) (F ω x) = _
    rw [Module.End.mem_eigenspace_iff.mp hx, map_smul]

set_option backward.isDefEq.respectTransparency false in
/-- The Clifford volume identification intertwines conjugation with the
Hom action between the two indicated volume eigenspaces. -/
def volumeHomConjugationEquivHom (F : A ≃ₐ[ℂ] Module.End ℂ V)
    (u : G →* Aˣ) (ω : A) (hω : ω * ω = 1) (hu : ∀ g, Commute ω (u g : A))
    (ε γ : ℂ) (hε : ε * ε = 1) :
    (volumeHomConjugation u ω hu ε γ).toRepresentation.Equiv
      (linHom (algebraVolumeEigenspace F u ω hu ε).toRepresentation
        (algebraVolumeEigenspace F u ω hu γ).toRepresentation) := by
  let P := cliffordVolumeHomEquiv F ω hω ε γ hε
  refine Representation.Equiv.mk P ?_
  intro g
  apply LinearMap.ext
  intro x
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  change ((P ⟨(u g : A) * x.val * (↑((u g)⁻¹) : A),
      conjugate_mem_volumeHomSubmodule ω ε γ (u g) (hu g) x.val x.property⟩) v).val = _
  dsimp only [P]
  rw [cliffordVolumeHomEquiv_conjugate_apply F ω hω ε γ hε (u g) (hu g) x v]
  change F (u g : A) (F x.val (F (↑((u g)⁻¹) : A) v.val)) =
    F (u g : A) (F x.val (F (u g⁻¹ : A) v.val))
  rw [map_inv u]

variable {J : Type*} [Fintype J] (w : J → ℝ)

local notation "Qᵣ" => QuadraticMap.weightedSumSquares ℝ w
local notation "Q꜀" => QuadraticMap.weightedSumSquares ℂ (fun j ↦ (w j : ℂ))

/-- The real spin group gives a unit-valued homomorphism in the complex
even Clifford algebra. -/
def realSpinComplexEvenUnits : spinGroup Qᵣ →* (CliffordAlgebra.even Q꜀)ˣ where
  toFun g :=
    { val := realSpinToComplexEvenClifford w g
      inv := realSpinToComplexEvenClifford w g⁻¹
      val_inv := by rw [← map_mul, mul_inv_cancel, map_one]
      inv_val := by rw [← map_mul, inv_mul_cancel, map_one] }
  map_one' := Units.ext ((realSpinToComplexEvenClifford w).map_one)
  map_mul' g h := Units.ext ((realSpinToComplexEvenClifford w).map_mul g h)

/-- The complex Clifford units of the real spin group, viewed in the
full Clifford algebra. -/
def realSpinComplexUnits : spinGroup Qᵣ →* (CliffordAlgebra Q꜀)ˣ where
  toFun := complexCoordinateSpinUnit w
  map_one' := Units.ext ((complexifyCoordinateClifford w).map_one)
  map_mul' g h := Units.ext ((complexifyCoordinateClifford w).map_mul g.val h.val)

/-- The conjugation representation on the full Clifford algebra is the
action induced by the complexified orthogonal vector action. -/
theorem algebraUnitConjugation_realSpin_eq_cliffordMap [DecidableEq J]
    (g : spinGroup Qᵣ) (x : CliffordAlgebra Q꜀) :
    algebraUnitConjugation (realSpinComplexUnits w) g x =
      CliffordAlgebra.map (complexCoordinateSpinIsometry w g) x :=
  (cliffordMap_complexCoordinateSpinIsometry w g x).symm

/-- The complexified spin vector action is the entrywise extension of the
given real orthogonal matrix. -/
theorem complexCoordinateSpinLinear_eq_matrix [DecidableEq J]
    (g : spinGroup Qᵣ) (A : Matrix J J ℝ)
    (hA : A = LinearMap.toMatrixAlgEquiv' (spinVectorAction Qᵣ g : Module.End ℝ (J → ℝ))) :
    complexCoordinateSpinLinear w g = ((algebraMap ℝ ℂ).mapMatrix A).toLin' := by
  apply (Pi.basisFun ℂ J).ext
  intro i
  unfold complexCoordinateSpinLinear
  rw [Basis.constr_basis]
  have hcol : ((algebraMap ℝ ℂ).mapMatrix A).toLin' (Pi.basisFun ℂ J i) =
      Matrix.col ((algebraMap ℝ ℂ).mapMatrix A) i := by
    rw [Matrix.toLin'_apply, Pi.basisFun_apply, Matrix.mulVec_single_one]
  rw [hcol]
  ext j
  rw [Matrix.col_apply]
  let L := (spinVectorAction Qᵣ g : Module.End ℝ (J → ℝ))
  change (algebraMap ℝ ℂ) (L (Pi.basisFun ℝ J i) j) = (algebraMap ℝ ℂ) (A j i)
  apply congrArg (algebraMap ℝ ℂ)
  rw [hA, LinearMap.toMatrixAlgEquiv'_apply, Pi.basisFun_apply]


end Langlands.RealCoveringGroups

