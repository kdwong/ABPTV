import LanglandsLean.RepresentationTheory.RealCoveringGroups.ComplexSpinConjugation
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CliffordExteriorDegreePairs

/-! The direct sums of complementary Clifford degrees as representations. -/

noncomputable section

namespace Langlands.RealCoveringGroups

section
open CliffordAlgebra Module

private local instance : Invertible (2 : ℂ) := invertibleOfNonzero (by norm_num)

section General

variable {I V : Type*} [Fintype I] [LinearOrder I] [AddCommGroup V] [Module ℂ V]
  (Q : QuadraticForm ℂ V) (b : Basis I ℂ V)

local notation "ω" => normalizedCoordinateCliffordVolume Q b
local notation "F[" f "]" => CliffordAlgebra.map f
local notation "n" => Fintype.card I

/-- An isometry preserves each complementary pair of Clifford degrees. -/
theorem cliffordMap_mem_exteriorPair
    (horth : ∀ i j, i ≠ j → Q.IsOrtho (b i) (b j)) (f : Q →qᵢ Q)
    (m : Fin (n / 2 + 1)) {x : CliffordAlgebra Q} (hx : x ∈ cliffordExteriorPair Q m) :
    F[f] x ∈ cliffordExteriorPair Q m := by
  obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hx
  rw [map_add]
  exact Submodule.mem_sup.mpr ⟨F[f] u, cliffordMap_mem_exteriorDegree Q b horth f m.val hu,
    F[f] v, cliffordMap_mem_exteriorDegree Q b horth f (n - m.val) hv, rfl⟩

/-- A Clifford isometry fixing the volume preserves the two volume
eigenvalue conditions. -/
theorem cliffordMap_mem_volumeHom
    (f : Q →qᵢ Q) (hω : F[f] ω = ω) (ε γ : ℂ) {x : CliffordAlgebra Q}
    (hx : x ∈ volumeHomSubmodule ω ε γ) :
    F[f] x ∈ volumeHomSubmodule ω ε γ := by
  rw [mem_volumeHomSubmodule] at hx ⊢
  constructor
  · simpa only [map_mul, map_smul, hω] using congrArg F[f] hx.1
  · simpa only [map_mul, map_smul, hω] using congrArg F[f] hx.2

/-- The even-dimensional graph comparison intertwines the exterior
action with the corresponding Clifford action. -/
theorem volumeHomExteriorPairEquiv_natural
    (horth : ∀ i j, i ≠ j → Q.IsOrtho (b i) (b j)) (hnorm : ∀ i, Q (b i) = -1)
    (heven : Even n) (m : ℕ) (hm : m < n - m)
    (ε γ : ℂ) (hε : ε * ε = 1) (hpar : (-1 : ℂ) ^ m * ε = γ)
    (f : Q →qᵢ Q) (hω : F[f] ω = ω) (x : ⋀[ℂ]^m V) :
    (volumeHomExteriorPairEquiv Q b horth hnorm heven m hm ε γ hε hpar
      (exteriorPower.map m f.toLinearMap x)).val =
    F[f] (volumeHomExteriorPairEquiv Q b horth hnorm heven m hm ε γ hε hpar x).val := by
  rw [volumeHomExteriorPairEquiv_apply, volumeHomExteriorPairEquiv_apply,
    map_add, map_smul, map_mul, hω]
  have h := LinearMap.congr_fun (exteriorPowerToClifford_intertwines Q b horth m f) x
  change exteriorPowerToClifford Q m (exteriorPower.map m f.toLinearMap x) =
    F[f] (exteriorPowerToClifford Q m x) at h
  rw [h]

/-- The odd-dimensional comparison with the even Clifford algebra
intertwines the exterior action with the Clifford action. -/
theorem oddRankExteriorPairEvenEquiv_natural
    (horth : ∀ i j, i ≠ j → Q.IsOrtho (b i) (b j)) (hnorm : ∀ i, Q (b i) = -1)
    (hodd : Odd n) (m : ℕ) (hm : m < n - m)
    (f : Q →qᵢ Q) (hω : F[f] ω = ω) (x : ⋀[ℂ]^m V) :
    (oddRankExteriorPairEvenEquiv Q b horth hnorm hodd m hm
      (exteriorPower.map m f.toLinearMap x)).val =
    F[f] (oddRankExteriorPairEvenEquiv Q b horth hnorm hodd m hm x).val := by
  have h := LinearMap.congr_fun (exteriorPowerToClifford_intertwines Q b horth m f) x
  change exteriorPowerToClifford Q m (exteriorPower.map m f.toLinearMap x) =
    F[f] (exteriorPowerToClifford Q m x) at h
  rw [oddRankExteriorPairEvenEquiv_apply, oddRankExteriorPairEvenEquiv_apply, h]
  split <;> simp only [map_mul, hω]

end General


section Middle

variable {I : Type*} [Fintype I] [LinearOrder I] (Q : QuadraticForm ℂ (I → ℂ))

local notation "b" => Pi.basisFun ℂ I
local notation "ω" => normalizedCoordinateCliffordVolume Q b
local notation "phase[" m "]" => (Complex.I ^ cliffordMonomialSquareExponent (Fintype.card I) *
  (-1 : ℂ) ^ cliffordMonomialSquareExponent m)

/-- The middle Hodge identification intertwines the exterior action
and the Clifford action of an isometry fixing the volume. -/
theorem middleVolumeHomHodgeEquiv_natural
    (horth : ∀ i j, i ≠ j → Q.IsOrtho (b i) (b j)) (hnorm : ∀ i, Q (b i) = -1)
    (m : ℕ) (hm : m + m = Fintype.card I) (ε γ : ℂ) (hpar : (-1 : ℂ) ^ m * ε = γ)
    (f : Q →qᵢ Q) (hf : CliffordAlgebra.map f ω = ω)
    (x : Module.End.eigenspace (orthogonalHodgeOperator (ι := I) m) (ε / phase[m])) :
    ∃ y : Module.End.eigenspace (orthogonalHodgeOperator (ι := I) m) (ε / phase[m]),
      y.val = exteriorPower.map m f.toLinearMap x.val ∧
      (middleVolumeHomHodgeEquiv Q horth hnorm m hm ε γ hpar y).val =
        CliffordAlgebra.map f (middleVolumeHomHodgeEquiv Q horth hnorm m hm ε γ hpar x).val := by
  let z := exteriorPower.map m f.toLinearMap x.val
  have h := LinearMap.congr_fun (exteriorPowerToClifford_intertwines Q b horth m f) x.val
  change exteriorPowerToClifford Q m z =
      CliffordAlgebra.map f (exteriorPowerToClifford Q m x.val) at h
  have hx := Submodule.mem_inf.mp
    ((mem_middle_volumeHom_iff Q horth hnorm m hm ε γ hpar x.val).mpr x.property)
  have hz : exteriorPowerToClifford Q m z ∈
      cliffordExteriorDegree Q m ⊓ volumeHomSubmodule ω ε γ := by
    rw [h]
    exact Submodule.mem_inf.mpr ⟨cliffordMap_mem_exteriorDegree Q b horth f m hx.1,
      cliffordMap_mem_volumeHom Q b f hf ε γ hx.2⟩
  refine ⟨⟨z, (mem_middle_volumeHom_iff Q horth hnorm m hm ε γ hpar z).mp hz⟩, rfl, ?_⟩
  rw [middleVolumeHomHodgeEquiv_apply, middleVolumeHomHodgeEquiv_apply]
  exact h

end Middle
section Coordinate

variable {I : Type*} [Fintype I] [LinearOrder I] (w : I → ℝ)

local notation "Qℝ" => QuadraticMap.weightedSumSquares ℝ w
local notation "Qℂ" => QuadraticMap.weightedSumSquares ℂ (fun i ↦ (w i : ℂ))
local notation "b" => Pi.basisFun ℂ I
local notation "Cl" => CliffordAlgebra Qℂ
local notation "ω" => normalizedCoordinateCliffordVolume Qℂ b

/-- The isometry of a complexified real spin element preserves the
normalized volume of an orthogonal coordinate basis. -/
theorem complexCoordinateSpinIsometry_volume
    (horth : ∀ i j, i ≠ j → QuadraticMap.IsOrtho Qℂ (b i) (b j)) (g : spinGroup Qℝ) :
    CliffordAlgebra.map (complexCoordinateSpinIsometry w g) ω = ω := by
  let u := complexCoordinateSpinUnit w g
  have hu : (↑u : Cl) * ↑u⁻¹ = 1 := u.val_inv
  have hc := normalizedCoordinateCliffordVolume_commute_even Qℂ b horth (u : Cl)
    (complexCoordinateSpinUnit_mem_even w g)
  rw [cliffordMap_complexCoordinateSpinIsometry]
  change (↑u : Cl) * ω * ↑u⁻¹ = ω
  rw [← hc.eq, mul_assoc, hu, mul_one]

end Coordinate
end
open CliffordAlgebra Module Representation
open scoped DirectSum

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

/-- The even Clifford algebra is invariant under the induced action. -/
def cliffordEvenSubrepresentation : Subrepresentation ρ where
  toSubmodule := (CliffordAlgebra.even Q).toSubmodule
  apply_mem_toSubmodule g x hx := by
    rw [hρ]
    exact cliffordMap_mem_even (f g) hx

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
