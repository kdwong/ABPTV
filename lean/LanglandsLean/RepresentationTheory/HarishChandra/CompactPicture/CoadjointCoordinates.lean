import LanglandsLean.RepresentationTheory.HarishChandra.AlgebraicGroups.LinearCoordinates
import LanglandsLean.RepresentationTheory.HarishChandra.CompactPicture.CompactSymbols
import LanglandsLean.RepresentationTheory.HarishChandra.AlgebraicGroups.OrbitalDifferential

/-! # Coordinates of a coadjoint orbit -/

noncomputable section

open Langlands.RealCoveringGroups LieAlgebra Module

namespace Langlands.HarishChandra.Orbit

variable {K g : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g]
  (P : HarishChandraPair K g) (η : Dual ℂ g)

/-- The uncentered matrix coefficients of the orbit.

Blueprint: harish_chandra.coadjoint_coordinates
-/
def coadjoint : g →ₗ[ℂ] K → ℂ where
  toFun X k := η (P.adjoint k X)
  map_add' X Y := funext fun k ↦ by rw [map_add,map_add]; rfl
  map_smul' c X := funext fun k ↦ by rw [map_smul,map_smul]; rfl

set_option quotPrecheck false
local notation "R" => coadjoint P η
local notation "A" => coordinateRing (coadjoint P η)

/-- Centering at the identity agrees with the coordinates used in induction.

Blueprint: harish_chandra.coadjoint_coordinates
-/
theorem uncentered :
    Algebra.adjoin ℂ (Set.range (Parabolic.orbitCoordinate P η)) = A := by
  let u := (Pi.evalAlgHom ℂ (fun _ : K ↦ ℂ) 1).comp (A).val
  have h : Parabolic.orbitCoordinate P η = centered R u := by
    funext X k
    change η (P.adjoint k X) - η X = η (P.adjoint k X) - η (P.adjoint 1 X)
    rw [map_one,End.one_apply]
  rw [h,adjoin_centered]

/-- All polynomials in the coordinates are regular.

Blueprint: harish_chandra.coadjoint_coordinates
-/
theorem regular_coordinates (f) (hf : f ∈ A) : P.group.Regular f := by
  induction hf using Algebra.adjoin_induction with
  | mem f hf =>
    obtain ⟨X,rfl⟩ := hf
    exact P.rational.2 X η
  | algebraMap c => exact P.group.regular_const c
  | add f g _ _ hf hg =>
    obtain ⟨x,hx⟩ := hf
    obtain ⟨y,hy⟩ := hg
    exact ⟨x+y,fun k ↦ by rw [map_add,hx,hy]; rfl⟩
  | mul f g _ _ hf hg =>
    obtain ⟨x,hx⟩ := hf
    obtain ⟨y,hy⟩ := hg
    exact ⟨x*y,fun k ↦ by rw [map_mul,hx,hy]; rfl⟩

/-- Stability by the full group of right translations.

Blueprint: harish_chandra.coadjoint_coordinates
-/
theorem right_coordinates (a : A) (k : K) : (fun x ↦ a.val (x*k)) ∈ A := by
  obtain ⟨f,hf⟩ := a
  change (fun x ↦ f (x*k)) ∈ A
  induction hf using Algebra.adjoin_induction with
  | mem f hf =>
    obtain ⟨X,rfl⟩ := hf
    have h : (fun x ↦ coadjoint P η X (x*k)) = coadjoint P η (P.adjoint k X) := by
      funext x
      change η (P.adjoint (x*k) X) = _
      rw [map_mul,End.mul_apply]; rfl
    rw [h]
    exact (coordinateMap R _).property
  | algebraMap c => exact (A).algebraMap_mem c
  | add f g _ _ hf hg => exact (A).add_mem hf hg
  | mul f g _ _ hf hg => exact (A).mul_mem hf hg

/-- The infinitesimal action on each generator.

Blueprint: harish_chandra.coadjoint_coordinates
-/
theorem differentiate_coordinates
    (D : P.group.Lie →ₗ[ℂ] End ℂ A)
    (hD : ∀ Z (a : A) k, ∃ b, (∀ h, P.group.point h b = a.val (k*h)) ∧
      P.group.tangent Z b = (D Z a).val k)
    (Z : P.group.Lie) (X : g) :
    D Z (coordinateMap R X) = coordinateMap R ⁅P.embedding Z,X⁆ := by
  refine Subtype.ext (funext fun k ↦ ?_)
  obtain ⟨b,hb,hb'⟩ := hD Z (coordinateMap R X) k
  obtain ⟨c,hc,hc'⟩ := P.differential Z X (η.comp (P.adjoint k))
  have h : b = c := P.group.separates fun h ↦ by
    rw [hb,hc]
    change η (P.adjoint (k*h) X) = _
    rw [map_mul,End.mul_apply]; rfl
  rw [h] at hb'
  exact hb'.symm.trans hc'

end Langlands.HarishChandra.Orbit
