import LanglandsLean.RepresentationTheory.RealCoveringGroups.BorelLieComparison
import LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.DerivedCartanRootComparison
import LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.ImaginaryParameterPositiveRoots

/-!
# A Cartan element positive on a closed set of roots

The Killing-form dual is taken in the actual derived Cartan. Its original
inclusion gives the required element of the full Cartan, including the case
of a nonzero central solvable radical.
-/

noncomputable section

open LieAlgebra LieModule Langlands.RootData
open scoped BigOperators

namespace Langlands.RealCoveringGroups

private theorem exists_cartan_pos_of_closedRootSet_of_isKilling
    {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L] [IsKilling ℝ L]
    (a : LieSubalgebra ℝ L) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a L]
    (A : Finset a.root)
    (hadd : ∀ i ∈ A, ∀ j ∈ A, ∀ k,
      (IsKilling.rootSystem a).root k =
        (IsKilling.rootSystem a).root i + (IsKilling.rootSystem a).root j → k ∈ A)
    (hopp : ∀ i ∈ A, (IsKilling.rootSystem a).reflectionPerm i i ∉ A) :
    ∃ h : a, ∀ i ∈ A, 0 < i.1 h := by
  classical
  let μ : a →ₗ[ℝ] ℝ := ∑ j ∈ A, (j.1 : a →ₗ[ℝ] ℝ)
  let ν : a →ₗ[ℝ] ℂ := Complex.I • (Complex.ofRealCLM.toLinearMap.comp μ)
  refine ⟨imaginaryParameterElement a ν, fun i hi ↦ ?_⟩
  apply (root_imaginaryParameterElement_pos_iff a ν i.1 (a.isNonZero_coe_root i)).mpr
  have hp := sum_pairingIn_pos_of_closedRootSet (IsKilling.rootSystem a) A hadd hopp i hi
  have hpR : 0 < ∑ j ∈ A, ((IsKilling.rootSystem a).pairingIn ℤ j i : ℝ) := by
    exact_mod_cast hp
  have hμ : μ (IsKilling.coroot i.1) =
      ∑ j ∈ A, ((IsKilling.rootSystem a).pairingIn ℤ j i : ℝ) := by
    simp only [μ, LinearMap.sum_apply, Weight.toLinear_apply]
    apply Finset.sum_congr rfl
    intro j _
    exact ((IsKilling.rootSystem a).algebraMap_pairingIn ℤ j i).symm
  have hν : (ν (IsKilling.coroot i.1)).im = μ (IsKilling.coroot i.1) := by
    simp [ν]
  rwa [hν, hμ]

set_option maxHeartbeats 1800000 in
/-- A set of original roots closed under root addition and containing no
opposite pair admits a strictly positive element of the original Cartan.
The ambient solvable radical may be nonzero, provided it is central.

Blueprint: unitary_shimura.borel_cartan_comparison
-/
theorem exists_cartan_pos_of_closedRootSet
    {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
    [HasCentralRadical ℝ L]
    (a : LieSubalgebra ℝ L) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a L]
    (A : Finset a.root)
    (hadd : ∀ i ∈ A, ∀ j ∈ A, ∀ k,
      (i.1 : a → ℝ) + (j.1 : a → ℝ) = (k.1 : a → ℝ) → k ∈ A)
    (hopp : ∀ i ∈ A, ∀ j ∈ A, (i.1 : a → ℝ) ≠ -(j.1 : a → ℝ)) :
    ∃ h : a, ∀ i ∈ A, 0 < i.1 h := by
  classical
  let D := derivedSeries ℝ L 1
  let b := a.comap D.incl
  let : b.IsCartanSubalgebra := isCartanSubalgebra_comap_derivedSeries a
  let : IsTriangularizable ℝ b D := Langlands.RootData.isTriangularizable_comap_ideal a D
  let : IsKilling ℝ D := isKilling_derivedSeries
  obtain ⟨q, hq⟩ := exists_rootEquiv_derivedCartan a
  have heq (χ ψ : a →ₗ[ℝ] ℝ)
      (hχ : ∀ z : a, (z : L) ∈ center ℝ L → χ z = 0)
      (hψ : ∀ z : a, (z : L) ∈ center ℝ L → ψ z = 0)
      (hr : ∀ x : b, χ ⟨x.1.1, x.2⟩ = ψ ⟨x.1.1, x.2⟩) : χ = ψ := by
    ext h
    obtain ⟨z, hz, d, hd, hh⟩ :=
      Langlands.RootData.exists_mem_center_add_mem_cartan_comap a D
        center_sup_derived_toSubmodule h
    let za : a := ⟨z, center_le_of_isCartanSubalgebra a hz⟩
    let da : a := ⟨d, hd⟩
    have hh' : h = za + da := Subtype.ext hh
    rw [hh', map_add, map_add, hχ za hz, hψ za hz, zero_add, zero_add]
    exact hr ⟨d, hd⟩
  let A' := A.image q
  have hadd' : ∀ i ∈ A', ∀ j ∈ A', ∀ k,
      (IsKilling.rootSystem b).root k =
        (IsKilling.rootSystem b).root i + (IsKilling.rootSystem b).root j → k ∈ A' := by
    intro i hi j hj k hsum
    obtain ⟨i, hiA, rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨j, hjA, rfl⟩ := Finset.mem_image.mp hj
    let k' := q.symm k
    have hk' : q k' = k := q.apply_symm_apply k
    have he : (k'.1 : a →ₗ[ℝ] ℝ) =
        (i.1 : a →ₗ[ℝ] ℝ) + (j.1 : a →ₗ[ℝ] ℝ) := by
      apply heq
      · exact root_apply_center_eq_zero a k'
      · intro z hz
        change i.1 z + j.1 z = 0
        rw [root_apply_center_eq_zero a i z hz, root_apply_center_eq_zero a j z hz,
          zero_add]
      · intro x
        have heD : (q k').1 x = (q i).1 x + (q j).1 x := by
          change (IsKilling.rootSystem b).root (q k') x =
            ((IsKilling.rootSystem b).root (q i) +
              (IsKilling.rootSystem b).root (q j)) x
          rw [hk']
          exact LinearMap.congr_fun hsum x
        rw [hq k' x, hq i x, hq j x] at heD
        exact heD
    have hkA : k' ∈ A := hadd i hiA j hjA k'
      (funext fun x ↦ (LinearMap.congr_fun he x).symm)
    exact Finset.mem_image.mpr ⟨k', hkA, hk'⟩
  have hopp' : ∀ i ∈ A', (IsKilling.rootSystem b).reflectionPerm i i ∉ A' := by
    intro i hi hs
    obtain ⟨i, hiA, rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨j, hjA, hjq⟩ := Finset.mem_image.mp hs
    have heD : (IsKilling.rootSystem b).root (q j) =
        -(IsKilling.rootSystem b).root (q i) := by
      rw [hjq, RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self]
    have he : (j.1 : a →ₗ[ℝ] ℝ) = -(i.1 : a →ₗ[ℝ] ℝ) := by
      apply heq
      · exact root_apply_center_eq_zero a j
      · intro z hz
        change -(i.1 z) = 0
        rw [root_apply_center_eq_zero a i z hz, neg_zero]
      · intro x
        have hx : (q j).1 x = -((q i).1 x) := LinearMap.congr_fun heD x
        rw [hq j x, hq i x] at hx
        exact hx
    exact hopp j hjA i hiA (funext fun x ↦ LinearMap.congr_fun he x)
  obtain ⟨h, hh⟩ := exists_cartan_pos_of_closedRootSet_of_isKilling b A' hadd' hopp'
  refine ⟨⟨h.1.1, h.2⟩, fun i hi ↦ ?_⟩
  have hp := hh (q i) (Finset.mem_image_of_mem q hi)
  rwa [hq i h] at hp

/-- The positive Cartan element for a closed root set without opposites
may be chosen regular, meaning that no original root vanishes on it.

Blueprint: unitary_shimura.borel_cartan_comparison
-/
theorem exists_regular_cartan_pos_of_closedRootSet
    {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
    [HasCentralRadical ℝ L]
    (a : LieSubalgebra ℝ L) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a L]
    (A : Finset a.root)
    (hadd : ∀ i ∈ A, ∀ j ∈ A, ∀ k,
      (i.1 : a → ℝ) + (j.1 : a → ℝ) = (k.1 : a → ℝ) → k ∈ A)
    (hopp : ∀ i ∈ A, ∀ j ∈ A, (i.1 : a → ℝ) ≠ -(j.1 : a → ℝ)) :
    ∃ h : a, (∀ i ∈ A, 0 < i.1 h) ∧ ∀ i : a.root, i.1 h ≠ 0 := by
  classical
  obtain ⟨h, hh⟩ := exists_cartan_pos_of_closedRootSet a A hadd hopp
  have hf (i : a.root) : ∃ x : a, (i.1 : a →ₗ[ℝ] ℝ) x ≠ 0 := by
    by_contra! hz
    exact a.isNonZero_coe_root i (funext hz)
  obtain ⟨v, hv⟩ := Module.Dual.exists_forall_ne_zero_of_forall_exists
    (fun i : a.root ↦ (i.1 : a →ₗ[ℝ] ℝ)) hf
  let S : Set ℝ := Set.range fun i : a.root ↦ -(i.1 h) / i.1 v
  let U : Set ℝ := {t | ∀ i ∈ A, 0 < i.1 h + t * i.1 v}
  have hU : IsOpen U := by
    have ho := isOpen_biInter_finset (s := A)
      (f := fun i ↦ {t : ℝ | 0 < i.1 h + t * i.1 v})
      (fun i _ ↦ isOpen_lt continuous_const
        (continuous_const.add (continuous_id.mul continuous_const)))
    simpa only [U, Set.ofPred_forall] using ho
  have hU0 : (0 : ℝ) ∈ U := by
    simpa only [U, Set.mem_ofPred_eq, zero_mul, add_zero] using hh
  have hd : Dense Sᶜ := by
    rw [Set.compl_eq_univ_sdiff]
    exact dense_univ.sdiff_finite
      (Set.finite_range fun i : a.root ↦ -(i.1 h) / i.1 v)
  obtain ⟨t, htS, htU⟩ := hd.exists_mem_open hU ⟨0, hU0⟩
  refine ⟨h + t • v, ?_, ?_⟩
  · intro i hi
    change 0 < (i.1 : a →ₗ[ℝ] ℝ) (h + t • v)
    rw [map_add, map_smul, smul_eq_mul]
    exact htU i hi
  · intro i he
    change (i.1 : a →ₗ[ℝ] ℝ) (h + t • v) = 0 at he
    rw [map_add, map_smul, smul_eq_mul] at he
    change i.1 h + t * i.1 v = 0 at he
    have ht : t = -(i.1 h) / i.1 v :=
      (eq_div_iff (show i.1 v ≠ 0 from hv i)).mpr (by linarith only [he])
    exact htS ⟨i, ht.symm⟩

end Langlands.RealCoveringGroups
