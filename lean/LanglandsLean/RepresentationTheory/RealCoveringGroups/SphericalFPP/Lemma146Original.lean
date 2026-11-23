import LanglandsLean.RepresentationTheory.RealCoveringGroups.SphericalFPP.HarishChandraFPP
import LanglandsLean.AlgebraicGroups.ClassicalAndExceptionalGroups.TypeBMatrixKilling
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SphericalFPP.OriginalTypeBCoroots
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SphericalFPP.TypeBPositiveCoroots
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SphericalFPP.OddOrthogonalGroup
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SphericalFPP.Coordinates

/-! # The general spherical bound in the original odd orthogonal coordinates -/

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme LieAlgebra LieAlgebra.Orthogonal LieModule Module
open Langlands.AlgebraicGeometry Langlands.ReductiveGroups Langlands.ClassicalAndExceptionalGroups
open scoped CategoryTheory.MonObj ContDiff Manifold TensorProduct Classical

namespace Langlands.RealCoveringGroups

open scoped OriginalSplitReal

set_option quotPrecheck false
attribute [local irreducible] AlgebraicGeometry.instCartesianMonoidalCategoryOverScheme SphericalFPP

attribute [local instance] isCartanSubalgebra_typeBDiagonalCartan
  isTriangularizable_typeBDiagonalCartan isKilling_typeB LieRing.ofAssociativeRing

variable (G : Grp (Over S)) [IsAffine G.X.left] [Smooth G.X.hom]
  [GeometricallyConnected G.X.hom] (T B : Subobject G)
  [IsAffine (T : Grp (Over S)).X.left] [Smooth (T : Grp (Over S)).X.hom]
  (θ : MulAut (pt ⟶ G.X)) (a : LieSubalgebra ℝ (Tangent G)) [a.IsCartanSubalgebra]
  (Y : a) (cA : a ≃ₗ[ℝ] Model (T : Grp (Over S)))
  (m : subgroupSchemePoints G B pt →*
    ↥(subgroupSchemePoints G B pt ⊓ cartanFixedSubgroup θ))
  (logA : subgroupSchemePoints G B pt →* Multiplicative (Model (T : Grp (Over S))))
  (h : IsOriginalGeometricBorelFactorization G T B θ a Y cA m logA)
  (hreg : ∀ α : a.root, α.1 Y ≠ 0)

local notation "D" => derivedSeries ℝ (Tangent G) 1
variable [IsKilling ℝ (Tangent G)] {r : ℕ}
    (x : a ≃ₗ[ℝ] (Fin (r + 1) → ℝ))
    (u : a.root ≃ (typeBDiagonalCartan : LieSubalgebra ℝ (typeB (Fin (r + 1)) ℝ)).root)
    (hu : ∀ (α : a.root) (X : a), α.1 X = (u α).1 (typeBDiagonalLinearEquiv (-(x X))))
    (hYorder : ∀ i : Fin r, x Y i.succ < x Y i.castSucc)
    (hYpos : 0 < x Y (Fin.last r))

include h hreg hu hYorder hYpos

set_option backward.isDefEq.respectTransparency true in
set_option cleanup.letToHave false in
set_option maxHeartbeats 6000000 in
/-- Simple-coroot bounds in the prescribed orthogonal Cartan. -/
theorem sphericalFPP_typeB_original_coordinates
    (ν : Dual ℝ a) (v : Fin (r + 1) → ℝ)
    (hv : ∀ i, ν (x.symm (Pi.single i 1)) = v i)
    (horder : ∀ i : Fin r, v i.succ ≤ v i.castSucc) (hnonneg : 0 ≤ v (Fin.last r))
    (hunit : SphericalPrincipalSeriesUnitarizable (F := Model G) (subgroupSchemePoints G B pt)
      (cartanFixedSubgroup θ) m logA (OriginalSpherical.positiveRoots G T a Y cA) (OriginalSpherical.parameter G T a cA ν)) :
    (∀ i : Fin r, v i.castSucc - v i.succ ≤ 1) ∧ v (Fin.last r) ≤ 1 / 2 := by
  let : FiniteDimensional ℝ (Tangent G) := originalCompactComponentsFinite G
  let : HasCentralRadical ℝ (Tangent G) :=
    original_geometric_borel_hasCentralRadical G T B θ a Y cA m logA h
  let : IsTriangularizable ℝ a (Tangent G) :=
    original_geometric_borel_isTriangularizable G T B θ a Y cA m logA h
  let d := a.comap (D).incl
  let : d.IsCartanSubalgebra := isCartanSubalgebra_comap_derivedSeries a
  let : IsTriangularizable ℝ d D := Langlands.RootData.isTriangularizable_comap_ideal a D
  let : IsKilling ℝ D := isKilling_derivedSeries
  let : FiniteDimensional ℝ D := FiniteDimensional.of_injective (D).incl.toLinearMap Subtype.val_injective
  let params := exists_derivedCartan_positive_parameter a Y hreg cA
  let f := params.choose
  let b := params.choose_spec.choose
  have happly := params.choose_spec.choose_spec.choose_spec.1
  have hpos := params.choose_spec.choose_spec.choose_spec.2.1
  have hD : D = ⊤ := by
    simpa only [center_eq_bot, bot_sup_eq] using
      (isCompl_center_derivedSeries («K» := ℝ) (L := Tangent G)).sup_eq_top
  let eD : d ≃ₗ[ℝ] a := Submodule.comapSubtypeEquivOfLe
    (show a.toSubmodule ≤ (D).toSubmodule by rw [hD]; exact le_top)
  let xD := eD.trans x
  let YD := eD.symm Y
  have hYD : eD YD = Y := eD.apply_symm_apply _
  have hXYD : xD YD = x Y := congrArg x hYD
  have hb (β : d.root) : b.IsPos β ↔ 0 < β.1 YD := by
    obtain ⟨α, rfl⟩ := f.surjective β
    rw [hpos, happly]
    change (0 < α.1 Y) ↔ 0 < α.1 (eD YD)
    rw [hYD]
  let uD := f.symm.trans u
  have huD (β : d.root) (H : d) : β.1 H = (uD β).1 (typeBDiagonalLinearEquiv (-(xD H))) := by
    obtain ⟨α, rfl⟩ := f.surjective β
    change (f α).1 H = (u (f.symm (f α))).1 (typeBDiagonalLinearEquiv (-(x (eD H))))
    rw [f.symm_apply_apply, happly]
    exact hu α (eD H)
  obtain ⟨e, he, hroots⟩ := exists_rootSetB_of_typeB_pairedRootWeights d xD uD huD
  let chamber := Module.Dual.eval ℝ d YD
  have heY (i : Fin (r + 1)) : chamber (e i) = x Y i :=
    (he i YD).trans (congrFun hXYD i)
  obtain ⟨s, _, _, hchain, hlast⟩ := exists_typeB_simple_coroot_pairings_for_positive_base
    (IsKilling.rootSystem d) e hroots b chamber hb (fun j ↦ by simpa only [heY] using hYorder j)
    (by simpa only [heY] using hYpos)
  let q := ν.comp eD.toLinearMap
  let value (β : b.support) : ℝ := q ((IsKilling.rootSystem d).coroot β.val)
  have hvD (i : Fin (r + 1)) : e.equivFun q i = v i := by
    rw [dual_basis_coefficient_in_coordinates xD e he]
    change ν (eD (eD.symm (x.symm (Pi.single i 1)))) = v i
    rw [eD.apply_symm_apply, hv]
  let coordinate := params.choose_spec.choose_spec.choose
  let ξ := OriginalSpherical.parameter G T a cA ν
  have hvalue (β : b.support) :
      (ξ (coordinate ((IsKilling.rootSystem d).coroot β))).re = value β := by
    rw [params.choose_spec.choose_spec.choose_spec.2.2]
    change ν (cA.symm (cA _)) = _
    exact congrArg ν (cA.symm_apply_apply _)
  have value_chain (i : Fin r) : value (s.symm i.castSucc) = v i.castSucc - v i.succ :=
    (hchain q i).trans (congrArg₂ (· - ·) (hvD i.castSucc) (hvD i.succ))
  have value_last : value (s.symm (Fin.last r)) = 2 * v (Fin.last r) :=
    (hlast q).trans (congrArg (2 * ·) (hvD (Fin.last r)))
  have value_nonneg (i : Fin (r + 1)) : 0 ≤ value (s.symm i) := by
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · rw [value_last]
      positivity
    · rw [value_chain]
      exact sub_nonneg.mpr (horder j)
  have hunitary := sphericalFPP G T B θ a Y cA m logA h hreg
  have hcoroots : originalSphericalSimpleCoroots G T B θ a Y cA m logA h hreg =
      b.support.image (coordinate ∘ (IsKilling.rootSystem d).coroot) := rfl
  rw [hcoroots] at hunitary
  unfold SphericalFPP at hunitary
  have hdom (H) (hH : H ∈ b.support.image (coordinate ∘ (IsKilling.rootSystem d).coroot)) :
      0 ≤ (ξ H).re := by
    obtain ⟨β, hβ, rfl⟩ := Finset.mem_image.mp hH
    let i : b.support := ⟨β, hβ⟩
    exact (hvalue i).symm ▸ (s.symm_apply_apply i ▸ value_nonneg (s i))
  have hb := hunitary ξ (fun _ ↦ Complex.ofReal_im _) hdom hunit
  have bound (i : b.support) : value i ≤ 1 :=
    (hvalue i) ▸ hb _ (Finset.mem_image_of_mem _ i.property)
  exact ⟨fun i ↦ value_chain i ▸ bound (s.symm i.castSucc), by
    have hl := value_last ▸ bound (s.symm (Fin.last r))
    linarith⟩

local notation "Coords" n:arg => (Fin n → ℝ)
local notation "Ort" n:arg => splitOddOrthogonalGroup n

variable {s : ℕ} {E M : Type*} [Group M]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]
    [TopologicalSpace (Ort (r + 1 + s))] [ChartedSpace E (Ort (r + 1 + s))]
    [LieGroup 𝓘(ℝ, E) ∞ (Ort (r + 1 + s))]
    (B₀ K₀ : Subgroup (Ort (r + 1 + s))) (m₀ : B₀ →* M)
    (log₀ : B₀ →* Multiplicative (Coords (r + 1 + s))) (roots₀ : Finset (Coords (r + 1 + s) →ₗ[ℝ] ℝ))
    (ν₀ : Coords (r + 1 + s) →ₗ[ℝ] ℂ) (v : Fin (r + 1) → ℝ) (z : Fin s → ℂ)
    (hv : ∀ i, ν₀ (Pi.single i 1) = Fin.append (fun j ↦ (v j : ℂ)) z i)
    (hz : ∀ i, (z i).im ≠ 0) (horder : ∀ i : Fin r, v i.succ ≤ v i.castSucc)
    (hnonneg : 0 ≤ v (Fin.last r))
    (h8 : ∀ (ξ : Coords (r + 1 + s) →ₗ[ℝ] ℂ) (w : Fin (r + 1) → ℝ) (t : Fin s → ℂ),
      (∀ i, ξ (Pi.single i 1) = Fin.append (fun j ↦ (w j : ℂ)) t i) →
      (∀ i, (t i).im ≠ 0) → SphericalPrincipalSeriesUnitarizable (F := E) B₀ K₀ m₀ log₀ roots₀ ξ →
      ∃ q : Dual ℝ a, (∀ i, q (x.symm (Pi.single i 1)) = w i) ∧
        SphericalPrincipalSeriesUnitarizable (F := Model G) (subgroupSchemePoints G B pt)
          (cartanFixedSubgroup θ) m logA (OriginalSpherical.positiveRoots G T a Y cA) (OriginalSpherical.parameter G T a cA q))

include hv hz horder hnonneg h8

/-- The unitary real factor supplied by (8.3) satisfies the type B simple-coroot bounds. -/
theorem orthogonal_unitary_coordinate_bounds
    (hunit : SphericalPrincipalSeriesUnitarizable (F := E) B₀ K₀ m₀ log₀ roots₀ ν₀) :
    (∀ i : Fin r, v i.castSucc - v i.succ ≤ 1) ∧ v (Fin.last r) ≤ 1 / 2 := by
  obtain ⟨q, hq, hunitq⟩ := h8 ν₀ v z hv hz hunit
  exact sphericalFPP_typeB_original_coordinates G T B θ a Y cA m logA h hreg
    x u hu hYorder hYpos q v hq horder hnonneg hunitq

/-- Lemma 14.6 for the full odd orthogonal group with arbitrary nonreal coordinates.

Blueprint: unitary_shimura.orthogonal_spherical_bound
-/
theorem lemma146_original_orthogonal
    (hbad : 1 / 2 < v (Fin.last r) ∨ ∃ i : Fin r, 1 < v i.castSucc - v i.succ) :
    ¬ SphericalPrincipalSeriesUnitarizable (F := E) B₀ K₀ m₀ log₀ roots₀ ν₀ := by
  intro hunit
  obtain ⟨hadj, hlast⟩ := orthogonal_unitary_coordinate_bounds G T B θ a Y cA m logA h hreg
    x u hu hYorder hYpos B₀ K₀ m₀ log₀ roots₀ ν₀ v z hv hz horder hnonneg h8 hunit
  exact hbad.elim (not_lt_of_ge hlast) fun ⟨i, hi⟩ ↦ (hadj i).not_gt hi

/-- Summing the simple-coroot bounds gives the endpoint used in Fact 0(a).

Blueprint: unitary_shimura.orthogonal_spherical_bound
-/
theorem h146 (hunit : SphericalPrincipalSeriesUnitarizable (F := E) B₀ K₀ m₀ log₀ roots₀ ν₀) :
    v 0 ≤ (r + 1 + s : ℕ) - (1 / 2 : ℝ) := by
  obtain ⟨hadj, hlast⟩ := orthogonal_unitary_coordinate_bounds G T B θ a Y cA m logA h hreg
    x u hu hYorder hYpos B₀ K₀ m₀ log₀ roots₀ ν₀ v z hv hz horder hnonneg h8 hunit
  exact (typeB_first_coordinate_le v hadj hlast).trans (by
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) s])

end Langlands.RealCoveringGroups

#print axioms Langlands.RealCoveringGroups.lemma146_original_orthogonal
#print axioms Langlands.RealCoveringGroups.h146
