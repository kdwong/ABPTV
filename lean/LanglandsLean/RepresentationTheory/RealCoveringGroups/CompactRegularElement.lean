import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Projection
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Topology.Instances.Matrix

/-! # A single element with the common centralizer of a commuting family -/

noncomputable section

open scoped Topology
open Filter Set

namespace Langlands.RealCoveringGroups

variable {V : Type*}

private theorem exists_ker_add_smul_eq_inf [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (B : LinearMap.BilinForm ℝ V) (hs : B.IsSymm) (hp : ∀ v ≠ 0, 0 < B v v)
    (A C : Module.End ℝ V)
    (hA : ∀ x y, B (A x) y = -B x (A y))
    (hC : ∀ x y, B (C x) y = -B x (C y))
    (hAC : ∀ x, A (C x) = C (A x)) :
    ∃ t : ℝ, LinearMap.ker (A + t • C) = LinearMap.ker A ⊓ LinearMap.ker C := by
  let K := LinearMap.ker A
  let L := B.orthogonal K
  have hdis : Disjoint K L := by
    apply Submodule.disjoint_def.mpr
    intro x hx hx'
    by_contra hne
    exact (ne_of_gt (hp x hne)) (hx' x hx)
  have hcompl : IsCompl K L := (B.isCompl_orthogonal_iff_disjoint hs.isRefl).mpr hdis
  have hAK (x : V) (hx : x ∈ K) : A x ∈ K := by
    change A x = 0 at hx
    rw [hx]
    exact K.zero_mem
  have hCK (x : V) (hx : x ∈ K) : C x ∈ K := by
    change A x = 0 at hx
    change A (C x) = 0
    rw [hAC, hx, map_zero]
  have hAL (x : V) (hx : x ∈ L) : A x ∈ L := by
    intro y hy
    rw [← neg_eq_iff_eq_neg.mpr (hA y x), hx (A y) (hAK y hy), neg_zero]
  have hCL (x : V) (hx : x ∈ L) : C x ∈ L := by
    intro y hy
    rw [← neg_eq_iff_eq_neg.mpr (hC y x), hx (C y) (hCK y hy), neg_zero]
  let a : Module.End ℝ L := A.restrict hAL
  let c : Module.End ℝ L := C.restrict hCL
  have ha : a.ker = ⊥ := by
    apply (LinearMap.ker_eq_bot').mpr
    intro x hx
    apply Subtype.ext
    exact Submodule.disjoint_def.mp hdis x (congrArg Subtype.val hx) x.property
  have haDet : a.det ≠ 0 := fun h ↦ (LinearMap.det_eq_zero_iff_ker_ne_bot.mp h) ha
  let b := Module.finBasis ℝ L
  let f (t : ℝ) := (LinearMap.toMatrix b b (a + t • c)).det
  have hf : Continuous f := by
    simp only [f, map_add, map_smul]
    exact (continuous_const.add (continuous_id.smul continuous_const)).matrix_det
  have hf0 : f 0 ≠ 0 := by
    change (LinearMap.toMatrix b b (a + (0 : ℝ) • c)).det ≠ 0
    rwa [zero_smul, add_zero, LinearMap.det_toMatrix]
  have hnear : ∀ᶠ t in 𝓝 (0 : ℝ), f t ≠ 0 :=
    hf.continuousAt (isOpen_ne.mem_nhds hf0)
  let : NeBot (𝓝[Set.Ioi (0 : ℝ)] (0 : ℝ)) := nhdsWithin_Ioi_neBot le_rfl
  have hpos : ∀ᶠ t in 𝓝[Set.Ioi (0 : ℝ)] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t, ht, htdet⟩ := (hpos.and (hnear.filter_mono nhdsWithin_le_nhds)).exists
  have hker : (a + t • c).ker = ⊥ := by
    by_contra h
    apply htdet
    rw [show f t = (a + t • c).det from LinearMap.det_toMatrix b _]
    exact LinearMap.det_eq_zero_iff_ker_ne_bot.mpr h
  refine ⟨t, le_antisymm ?_ ?_⟩
  · intro x hx
    obtain ⟨u, v, hu, hv, hsum⟩ := K.codisjoint_iff_exists_add_eq.mp hcompl.codisjoint x
    have hAu : A u = 0 := hu
    change (A + t • C) x = 0 at hx
    rw [← hsum, map_add] at hx
    change A u + t • C u + (A v + t • C v) = 0 at hx
    rw [hAu, zero_add] at hx
    have hV : A v + t • C v = 0 := by
      apply Submodule.disjoint_def.mp hdis
      · rw [eq_neg_of_add_eq_zero_right hx]
        exact K.neg_mem (K.smul_mem t (hCK u hu))
      · exact L.add_mem (hAL v hv) (L.smul_mem t (hCL v hv))
    have hv' : (⟨v, hv⟩ : L) ∈ (a + t • c).ker := by
      apply LinearMap.mem_ker.mpr
      exact Subtype.ext hV
    have hv0 : v = 0 := by
      rw [hker, Submodule.mem_bot] at hv'
      exact congrArg Subtype.val hv'
    have hCu : C u = 0 := by
      rw [hV, add_zero] at hx
      exact (smul_eq_zero.mp hx).resolve_left (ne_of_gt ht)
    rw [hv0, add_zero] at hsum
    exact hsum ▸ ⟨hu, hCu⟩
  · intro x hx
    have hAx : A x = 0 := hx.1
    have hCx : C x = 0 := hx.2
    change A x + t • C x = 0
    rw [hAx, hCx, smul_zero, add_zero]

/-- For a finite commuting family in a Lie algebra with a positive definite
invariant form, one vector in its span has exactly the common centralizer
of the family.

Blueprint: unitary_shimura.compact_regular_element
-/
theorem exists_element_centralizer_eq_common_centralizer
    [LieRing V] [LieAlgebra ℝ V] [FiniteDimensional ℝ V]
    (B : LinearMap.BilinForm ℝ V) (hs : B.IsSymm) (hp : ∀ v ≠ 0, 0 < B v v)
    (hB : ∀ z x y : V, B ⁅z, x⁆ y = -B x ⁅z, y⁆)
    {ι : Type*} (s : Finset ι) (z : ι → V)
    (hcomm : ∀ x ∈ Submodule.span ℝ (z '' (↑s : Set ι)),
      ∀ y ∈ Submodule.span ℝ (z '' (↑s : Set ι)), ⁅x, y⁆ = 0) :
    ∃ Z ∈ Submodule.span ℝ (z '' (↑s : Set ι)),
      ∀ X : V, ⁅Z, X⁆ = 0 ↔ ∀ j ∈ s, ⁅z j, X⁆ = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, Submodule.zero_mem _, by simp⟩
  | @insert j s hj ih =>
    let W := Submodule.span ℝ (z '' (↑(insert j s) : Set ι))
    have hle : Submodule.span ℝ (z '' (↑s : Set ι)) ≤ W :=
      Submodule.span_mono (Set.image_mono (Finset.subset_insert j s))
    obtain ⟨Z, hZ, hc⟩ := ih (fun x hx y hy ↦ hcomm x (hle hx) y (hle hy))
    have hzj : z j ∈ W := Submodule.subset_span ⟨j, Finset.mem_insert_self _ _, rfl⟩
    have hcommute : ∀ X : V, ⁅Z, ⁅z j, X⁆⁆ = ⁅z j, ⁅Z, X⁆⁆ := by
      intro X
      apply sub_eq_zero.mp
      rw [← lie_lie, hcomm Z (hle hZ) (z j) hzj, zero_lie]
    obtain ⟨t, ht⟩ := exists_ker_add_smul_eq_inf B hs hp
      (LieAlgebra.ad ℝ V Z) (LieAlgebra.ad ℝ V (z j)) (hB Z) (hB (z j)) hcommute
    refine ⟨Z + t • z j, W.add_mem (hle hZ) (W.smul_mem t hzj), ?_⟩
    intro X
    have he : ⁅Z + t • z j, X⁆ = 0 ↔
        X ∈ LinearMap.ker (LieAlgebra.ad ℝ V Z + t • LieAlgebra.ad ℝ V (z j)) := by
      rw [add_lie, smul_lie]
      rfl
    rw [he, ht, Submodule.mem_inf]
    change (⁅Z, X⁆ = 0 ∧ ⁅z j, X⁆ = 0) ↔ ∀ i ∈ insert j s, ⁅z i, X⁆ = 0
    rw [hc, Finset.forall_mem_insert, and_comm]

end Langlands.RealCoveringGroups
