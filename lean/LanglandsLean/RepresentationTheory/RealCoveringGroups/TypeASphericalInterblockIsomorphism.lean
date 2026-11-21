import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAParabolicCoordinateInterchanges
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAOriginalRankOneBijection
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeASphericalFixedLine

/-! # Nonsingular interblock changes of the original scalar principal series -/

noncomputable section

open Matrix Relation Representation
open scoped ContDiff Manifold Matrix.Norms.Operator LieGroup TensorProduct

namespace Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing
set_option quotPrecheck false

variable {n : ℕ}
local notation "J" => Fin n
local notation "Mat" => Matrix J J ℝ
local notation "G" => Matrix.GeneralLinearGroup J ℝ
local notation "B" => typeAUpperTriangularSubgroup J
local notation "K" => typeAGeneralLinearOrthogonalSubgroup J
local notation "M" => ((B) ⊓ (K) : Subgroup G)
local notation "Iₘ" => 𝓘(ℝ, Mat)
local notation "𝔤" => GroupLieAlgebra Iₘ G

local notation "P[" p "]" =>
  normalizedPrincipalSeries Iₘ B K (1 : B →* ↥M) typeAUpperTriangularLog
    (Representation.trivial ℂ ↥M ℂ) (typeAMatrixPositiveRoots J) (typeAMatrixParameter (p))

local notation "d[" p "]" =>
  normalizedPrincipalSeriesLieAction Iₘ B K (1 : B →* ↥M) typeAUpperTriangularLog
    (Representation.trivial ℂ ↥M ℂ) (typeAMatrixPositiveRoots J) (typeAMatrixParameter (p))

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 6000000 in
/-- If the original interblock label differences avoid positive odd
integers, the entire interblock map is bijective and preserves the
spherical normalization.

Blueprint: unitary_shimura.type_a_spherical_interblock_intertwiners
-/
theorem exists_typeASphericalInterblockIsomorphism
    {L : Type*} (o : J) (b : L → Bool) (lam : L → ℝ) {u v : List L} (hlen : u.length = n)
    (hseq : ReflTransGen (typeAParabolicAdjacentInterchange b lam) u v)
    (hodd : ∀ x ∈ u, ∀ y ∈ u, b x = true → b y = false →
      ∀ a : ℕ, lam x - lam y ≠ 2 * (a : ℝ) + 1) :
    let pu : J → ℝ := typeAListInducingCoordinates lam u
    let pv : J → ℝ := typeAListInducingCoordinates lam v
    ∃ T : (P[pu]).toRepresentation.IntertwiningMap (P[pv]).toRepresentation,
      (∀ (X : ℂ ⊗[ℝ] 𝔤) (f : (P[pu]).toSubmodule),
        T ((d[pu]) X f) = (d[pv]) X (T f)) ∧ Function.Bijective T ∧
      ∃ w : (P[pu]).toSubmodule, (∀ k : K, (P[pu]).toRepresentation k w = w) ∧
        w.val.val (1 : G) = 1 ∧ (T w).val.val (1 : G) = 1 := by
  intro pu pv
  have hfixed (p : J → ℝ) : ∃ w : (P[p]).toSubmodule,
      (∀ k : K, (P[p]).toRepresentation k w = w) ∧ w.val.val (1 : G) = 1 := by
    obtain ⟨w, hw, hone, _⟩ := exists_typeASphericalFixedLine o
      (typeAMatrixParameter p) (typeAMatrixPositiveRoots J)
    exact ⟨w, hw, hone⟩
  choose w hw hone using hfixed
  let mapSpec (p q : J → ℝ) := ∃ T : (P[p]).toRepresentation.IntertwiningMap
      (P[q]).toRepresentation,
    (∀ (X : ℂ ⊗[ℝ] 𝔤) (f : (P[p]).toSubmodule),
      T ((d[p]) X f) = (d[q]) X (T f)) ∧ Function.Bijective T ∧ T (w p) = w q
  have hId (p : J → ℝ) : mapSpec p p :=
    ⟨IntertwiningMap.id _, fun _ _ ↦ rfl, Function.bijective_id, rfl⟩
  have adjacent (p : J → ℝ) (i j : J) (hstep : j.val = i.val + 1)
      (hs₀ : 0 ≤ p i - p j) (hsodd : ∀ a : ℕ, p i - p j ≠ 2 * (a : ℝ) + 1) :
      mapSpec p (p ∘ Equiv.swap i j) := by
    by_cases hs : 0 < p i - p j
    · let q : J → ℝ := p ∘ Equiv.swap i j
      let c : ℂ := ∫ t in (0 : ℝ)..Real.pi, ((Real.sin t ^ (p i - p j - 1) : ℝ) : ℂ)
      obtain ⟨e, _, _, _, T, hval, hlie, hfix, hc, _⟩ :=
        exists_typeASphericalAdjacentIntertwiner.{0, 0} o (OrderIso.refl J) i j hstep p hs
      have hbt := bijective_typeASphericalIntertwiner_of_not_odd o e
        (typeAMatrixParameter p) (typeAMatrixParameter q) hs hsodd T hval
      have hv := hfix ⟨w p, hw p⟩ ⟨w q, hw q⟩ (hone p) (hone q)
      refine ⟨c⁻¹ • T, ?_, ?_, ?_⟩
      · intro X f
        change c⁻¹ • T ((d[p]) X f) = (d[q]) X (c⁻¹ • T f)
        rw [hlie, map_smul]
      · have hscale : Function.Bijective (fun g : (P[q]).toSubmodule ↦ c⁻¹ • g) :=
          (isUnit_iff_ne_zero.mpr (inv_ne_zero hc)).smul_bijective
        change Function.Bijective ((fun g : (P[q]).toSubmodule ↦ c⁻¹ • g) ∘
          (T : (P[p]).toSubmodule → (P[q]).toSubmodule))
        exact hscale.comp hbt
      · change c⁻¹ • T (w p) = w q
        rw [hv, smul_smul, inv_mul_cancel₀ hc, one_smul]
    · have he : p i = p j := sub_eq_zero.mp (le_antisymm (le_of_not_gt hs) hs₀)
      have hswap : p ∘ Equiv.swap i j = p := funext (Equiv.apply_swap_eq_self he)
      rw [hswap]
      exact hId p
  let coord (l : List L) : J → ℝ := typeAListInducingCoordinates lam l
  have hchain {z : List L} (h : ReflTransGen (typeAParabolicAdjacentInterchange b lam) u z) :
      z.Perm u ∧ mapSpec (coord u) (coord z) := by
    induction h with
    | refl => exact ⟨List.Perm.refl _, hId _⟩
    | @tail y z _ hstep ih =>
      obtain ⟨hy, T, hT, hbT, hwT⟩ := ih
      obtain ⟨_, i, j, hnext, hcoord, hpos, _, x, hx, y', hy', hbx, hby, hdiff⟩ :=
        typeAParabolicAdjacentInterchange_inducingCoordinates_with_labels
          (hy.length_eq.trans hlen) hstep
      have hstepOdd (a : ℕ) : coord y i - coord y j ≠ 2 * (a : ℝ) + 1 := by
        change typeAListInducingCoordinates lam y i - typeAListInducingCoordinates lam y j ≠ _
        rw [hdiff]
        exact hodd x (hy.mem_iff.mp hx) y' (hy.mem_iff.mp hy') hbx hby a
      have hz : z.Perm y := by
        obtain ⟨l, r, a, a', _, _, _, _, rfl, rfl⟩ := hstep
        exact (List.Perm.swap a a' r).append_left l
      have hspec : mapSpec (coord y) (coord z) := by
        change mapSpec (typeAListInducingCoordinates lam y) (typeAListInducingCoordinates lam z)
        rw [hcoord]
        exact adjacent (coord y) i j hnext hpos hstepOdd
      obtain ⟨S, hS, hbS, hwS⟩ := hspec
      refine ⟨hz.trans hy, S.comp T, ?_, hbS.comp hbT, ?_⟩
      · intro X f
        change S (T ((d[coord u]) X f)) = (d[coord z]) X (S (T f))
        rw [hT, hS]
      · change S (T (w (coord u))) = w (coord z)
        rw [hwT, hwS]
  obtain ⟨_, T, hT, hbT, hwT⟩ := hchain hseq
  refine ⟨T, hT, hbT, w pu, hw pu, hone pu, ?_⟩
  rw [hwT, hone]

end Langlands.RealCoveringGroups
