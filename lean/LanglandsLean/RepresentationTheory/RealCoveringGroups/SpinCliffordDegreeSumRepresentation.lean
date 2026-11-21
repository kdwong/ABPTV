import LanglandsLean.RepresentationTheory.RealCoveringGroups.SpinCliffordDegreeEquivariance
import Mathlib.RepresentationTheory.Intertwining
import Mathlib.RepresentationTheory.Subrepresentation

/-! The direct sums of complementary Clifford degrees as representations. -/

noncomputable section

open CliffordAlgebra Module Representation
open scoped DirectSum

namespace Langlands.RealCoveringGroups

section Summation

variable {G J X : Type*} [Monoid G] [DecidableEq J] [AddCommGroup X] [Module ℂ X]
  {ρ : Representation ℂ G X} (A : J → Subrepresentation ρ) (B : Subrepresentation ρ)

set_option backward.isDefEq.respectTransparency false in
/-- A linear isomorphism extending the inclusions of a family of
subrepresentations intertwines the direct sum action with the action
on its image. -/
def summationRepresentationEquiv
    (e : (⨁ j, (A j).toSubmodule) ≃ₗ[ℂ] B.toSubmodule)
    (he : ∀ j (x : (A j).toSubmodule),
      (e (DirectSum.lof ℂ J (fun j ↦ (A j).toSubmodule) j x)).val = x.val) :
    (Representation.directSum (fun j ↦ (A j).toRepresentation)).Equiv B.toRepresentation := by
  refine Representation.Equiv.mk e ?_
  intro g
  apply DirectSum.linearMap_ext
  intro j
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  change (e (DirectSum.lmap (fun j ↦ (A j).toRepresentation g)
    (DirectSum.lof ℂ J (fun j ↦ (A j).toSubmodule) j x))).val =
    ρ g (e (DirectSum.lof ℂ J (fun j ↦ (A j).toSubmodule) j x)).val
  rw [DirectSum.lmap_lof, he, he]
  rfl

end Summation

section Clifford

variable {G I V : Type*} [Monoid G] [Fintype I] [LinearOrder I]
  [AddCommGroup V] [Module ℂ V]
  (Q : QuadraticForm ℂ V) (b : Basis I ℂ V)
  (ρ : Representation ℂ G (CliffordAlgebra Q))
  (f : G → Q →qᵢ Q)
  (hρ : ∀ g x, ρ g x = CliffordAlgebra.map (f g) x)

local notation "D" => Fin (Fintype.card I / 2 + 1)
local notation "ω" => normalizedCoordinateCliffordVolume Q b

/-- Complementary pairs of degrees are invariant under an action
induced by quadratic isometries. -/
def cliffordExteriorPairSubrepresentation
    (horth : ∀ i j, i ≠ j → Q.IsOrtho (b i) (b j)) (m : D) :
    Subrepresentation ρ where
  toSubmodule := cliffordExteriorPair Q m
  apply_mem_toSubmodule g x hx := by
    rw [hρ]
    exact cliffordMap_mem_exteriorPair Q b horth (f g) m hx

/-- The simultaneous volume eigenspace is a subrepresentation when
the isometries fix the volume. -/
def cliffordVolumeHomSubrepresentation
    (hω : ∀ g, CliffordAlgebra.map (f g) ω = ω)
    (ε γ : ℂ) : Subrepresentation ρ where
  toSubmodule := volumeHomSubmodule ω ε γ
  apply_mem_toSubmodule g x hx := by
    rw [hρ]
    exact cliffordMap_mem_volumeHom Q b (f g) (hω g) ε γ hx

private theorem cliffordMap_mem_even (a : Q →qᵢ Q) {x : CliffordAlgebra Q}
    (hx : x ∈ CliffordAlgebra.even Q) :
    CliffordAlgebra.map a x ∈ CliffordAlgebra.even Q := by
  let T := CliffordAlgebra.map a
  have hc : (CliffordAlgebra.involute (Q := Q)).comp T =
      T.comp CliffordAlgebra.involute := by
    apply CliffordAlgebra.hom_ext
    apply LinearMap.ext
    intro v
    simp [T, AlgHom.comp_apply]
  rw [← cliffordInvolute_eq_self_iff_mem_even Q] at hx ⊢
  change CliffordAlgebra.involute (T x) = T x
  rw [show CliffordAlgebra.involute (T x) = T (CliffordAlgebra.involute x)
    from AlgHom.congr_fun hc x, hx]

/-- The even Clifford algebra is invariant under the induced action. -/
def cliffordEvenSubrepresentation : Subrepresentation ρ where
  toSubmodule := (CliffordAlgebra.even Q).toSubmodule
  apply_mem_toSubmodule g x hx := by
    rw [hρ]
    exact cliffordMap_mem_even Q (f g) hx

set_option backward.isDefEq.respectTransparency false in
/-- In even dimension, the joint volume eigenspace decomposes
equivariantly into its intersections with the complementary pairs. -/
def evenRankVolumeHomDirectSumRepresentationEquiv
    (horth : ∀ i j, i ≠ j → Q.IsOrtho (b i) (b j))
    (hnorm : ∀ i, Q (b i) = -1) (heven : Even (Fintype.card I))
    (hω : ∀ g, CliffordAlgebra.map (f g) ω = ω) (ε γ : ℂ) :
    (Representation.directSum (fun m : D ↦
      ((cliffordExteriorPairSubrepresentation Q b ρ f hρ horth m) ⊓
        (cliffordVolumeHomSubrepresentation Q b ρ f hρ hω ε γ)).toRepresentation)).Equiv
      (cliffordVolumeHomSubrepresentation Q b ρ f hρ hω ε γ).toRepresentation := by
  let B := cliffordVolumeHomSubrepresentation Q b ρ f hρ hω ε γ
  let A (m : D) := cliffordExteriorPairSubrepresentation Q b ρ f hρ horth m ⊓ B
  refine summationRepresentationEquiv A B
    (evenRankVolumeHomDirectSumEquiv Q b horth hnorm heven ε γ) ?_
  intro m x
  change (evenRankVolumeHomDirectSumEquiv Q b horth hnorm heven ε γ
    (DirectSum.lof ℂ D (fun j ↦ ↥(cliffordExteriorPair Q j ⊓ volumeHomSubmodule ω ε γ))
      m x)).val = x.val
  unfold evenRankVolumeHomDirectSumEquiv
  apply independentSubmoduleSumEquiv_apply_lof

set_option backward.isDefEq.respectTransparency false in
/-- The even Clifford algebra decomposes equivariantly into the even
parts of the complementary pairs. -/
def evenCliffordExteriorPairDirectSumRepresentationEquiv
    (horth : ∀ i j, i ≠ j → Q.IsOrtho (b i) (b j)) :
    (Representation.directSum (fun m : D ↦
      ((cliffordExteriorPairSubrepresentation Q b ρ f hρ horth m) ⊓
        (cliffordEvenSubrepresentation Q ρ f hρ)).toRepresentation)).Equiv
      (cliffordEvenSubrepresentation Q ρ f hρ).toRepresentation := by
  let B := cliffordEvenSubrepresentation Q ρ f hρ
  let A (m : D) := cliffordExteriorPairSubrepresentation Q b ρ f hρ horth m ⊓ B
  refine summationRepresentationEquiv A B (evenCliffordExteriorPairDirectSumEquiv Q b horth) ?_
  intro m x
  change (evenCliffordExteriorPairDirectSumEquiv Q b horth (DirectSum.lof ℂ D
    (fun j ↦ ↥(cliffordExteriorPair Q j ⊓ (CliffordAlgebra.even Q).toSubmodule)) m x)).val = x.val
  unfold evenCliffordExteriorPairDirectSumEquiv
  apply independentSubmoduleSumEquiv_apply_lof

end Clifford

end Langlands.RealCoveringGroups
