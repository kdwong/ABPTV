import LanglandsLean.RepresentationTheory.RealCoveringGroups.SymplecticCoordinateRotations
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Topology.Homotopy.Lifting

/-!
# The lifts of symplectic coordinate half-turns

The coordinate-rotation homomorphism lifts from its real vector space of
angles. Its restriction to integer multiples of pi projects to the sign
subgroup. The image of the zero-sum integer tuples omits the covering
involution when the coordinate half-turns have a common square.
-/

open Matrix

namespace Langlands.RealCoveringGroups

/-- A continuous homomorphism from a simply connected additive group has a unique
identity-based lift through a covering homomorphism; that lift preserves addition. -/
theorem existsUnique_covering_additiveMap_lift
    {W G U : Type*} [AddGroup W] [TopologicalSpace W] [IsTopologicalAddGroup W]
    [SimplyConnectedSpace W] [LocallyPathConnectedSpace W]
    [Group G] [TopologicalSpace G] [Group U] [TopologicalSpace U] [IsTopologicalGroup U]
    (q : U →* G) (hq : IsCoveringMap (q : U → G))
    (F : Multiplicative W →* G) (hF : Continuous (fun t ↦ F (Multiplicative.ofAdd t))) :
    ∃! γ : ContinuousMap W U, γ 0 = 1 ∧
      (fun t ↦ q (γ t)) = (fun t ↦ F (Multiplicative.ofAdd t)) ∧
      ∀ s t, γ (s + t) = γ s * γ t := by
  obtain ⟨γ, ⟨h0, hproj⟩, hu⟩ := hq.existsUnique_continuousMap_lifts ⟨_, hF⟩ 0 1 (by simp)
  have hγ (t : W) : q (γ t) = F (Multiplicative.ofAdd t) := congrFun hproj t
  refine ⟨γ, ⟨h0, hproj, ?_⟩, fun η hη ↦ hu η ⟨hη.1, hη.2.1⟩⟩
  intro s t
  refine congrFun (hq.eq_of_comp_eq
    (γ.continuous.comp (continuous_const.add continuous_id)) (continuous_const.mul γ.continuous)
    (a := (0 : W)) ?_ (by simp [h0])) t
  funext v
  change q (γ (s + v)) = q (γ s * γ v)
  rw [q.map_mul, hγ, hγ, hγ]
  exact F.map_mul (Multiplicative.ofAdd s) (Multiplicative.ofAdd v)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The coordinate rotations have a unique continuous homomorphism lift
from the real vector space of angles.

Blueprint: unitary_shimura.symplectic_coordinate_rotations
-/
theorem existsUnique_symplecticCoordinateRotationsLift
    {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    (C : RealCoveringGroup.AlgebraicDoubleCover (symplecticGroup ι ℝ) E)
    (hp : IsCoveringMap (C.proj : E → symplecticGroup ι ℝ)) :
    ∃! L : Multiplicative (ι → ℝ) →* E,
      Continuous (fun t : ι → ℝ ↦ L (Multiplicative.ofAdd t)) ∧
        C.proj.comp L = symplecticCoordinateRotations := by
  obtain ⟨γ, ⟨h0, hpγ, hadd⟩, hu⟩ := existsUnique_covering_additiveMap_lift
    C.proj hp symplecticCoordinateRotations continuous_symplecticCoordinateRotations
  let L : Multiplicative (ι → ℝ) →* E :=
    { toFun := fun t ↦ γ t.toAdd, map_one' := h0, map_mul' := fun s t ↦ hadd s.toAdd t.toAdd }
  refine ⟨L, ⟨γ.continuous, MonoidHom.ext fun t ↦ congrFun hpγ t.toAdd⟩, ?_⟩
  intro L' hL'
  have he : (⟨fun t ↦ L' (Multiplicative.ofAdd t), hL'.1⟩ : ContinuousMap (ι → ℝ) E) = γ :=
    hu _ ⟨map_one L', funext fun t ↦ DFunLike.congr_fun hL'.2 (Multiplicative.ofAdd t),
      fun s t ↦ L'.map_mul (Multiplicative.ofAdd s) (Multiplicative.ofAdd t)⟩
  exact MonoidHom.ext fun t ↦ congrArg (fun f : ContinuousMap (ι → ℝ) E ↦ f t.toAdd) he

/-- If the coordinate half-turns have a common square, a zero-sum tuple
whose lifted sign projects to the identity has trivial lift.

Blueprint: unitary_shimura.symplectic_coordinate_rotations
-/
theorem symplecticLiftedSign_eq_one_of_sum_eq_zero
    {E : Type*} [Group E]
    (C : RealCoveringGroup.AlgebraicDoubleCover (symplecticGroup ι ℝ) E)
    (q : Multiplicative (ι → ℤ) →* E) (hq : C.proj.comp q = symplecticCorootSigns)
    (c : E) (hc : ∀ i, q (Multiplicative.ofAdd (Pi.single i 1)) ^ 2 = c)
    (x : ι → ℤ) (hsum : ∑ i, x i = 0)
    (hx : C.proj (q (Multiplicative.ofAdd x)) = 1) : q (Multiplicative.ofAdd x) = 1 := by
  have hsign : symplecticCorootSigns (Multiplicative.ofAdd x) = 1 :=
    (DFunLike.congr_fun hq (Multiplicative.ofAdd x)).symm.trans hx
  obtain ⟨y, hy⟩ := Classical.axiomOfChoice ((symplecticCorootSigns_eq_one_iff x).mp hsign)
  have hxy : x = (2 : ℕ) • y := by
    funext i
    change x i = (2 : ℕ) • y i
    rw [two_nsmul, hy i]
  let f : Multiplicative (ι → ℤ) →* E :=
    { toFun := fun u ↦ q (Multiplicative.ofAdd ((2 : ℕ) • u.toAdd))
      map_one' := by
        change q (Multiplicative.ofAdd ((2 : ℕ) • (0 : ι → ℤ))) = 1
        rw [nsmul_zero]
        exact map_one q
      map_mul' := fun u v ↦ by
        change q (Multiplicative.ofAdd ((2 : ℕ) • (u.toAdd + v.toAdd))) = _
        rw [nsmul_add]
        exact map_mul q _ _ }
  let g : Multiplicative (ι → ℤ) →* E :=
    { toFun := fun u ↦ c ^ (∑ i, u.toAdd i)
      map_one' := by
        change c ^ (∑ _ : ι, (0 : ℤ)) = 1
        simp
      map_mul' := fun u v ↦ by
        change c ^ (∑ i, (u.toAdd i + v.toAdd i)) =
          c ^ (∑ i, u.toAdd i) * c ^ (∑ i, v.toAdd i)
        rw [Finset.sum_add_distrib, _root_.zpow_add] }
  let H := (f.eqLocus g).toAddSubgroup
  have hsingle (i : ι) : Pi.single i 1 ∈ H := by
    change q (Multiplicative.ofAdd ((2 : ℕ) • Pi.single i 1)) =
      c ^ (∑ j, (Pi.single i 1 : ι → ℤ) j)
    rw [two_nsmul]
    change q (Multiplicative.ofAdd (Pi.single i 1) * Multiplicative.ofAdd (Pi.single i 1)) = _
    rw [← pow_two, map_pow, hc]
    simp
  have hdecomp : y = ∑ i, y i • (Pi.single i 1 : ι → ℤ) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply, mul_ite]
  have hymem : y ∈ H := hdecomp ▸ H.sum_mem fun i _ ↦ H.zsmul_mem (hsingle i) (y i)
  have hyq : q (Multiplicative.ofAdd ((2 : ℕ) • y)) = c ^ (∑ i, y i) := hymem
  have hysum : ∑ i, y i = 0 := by
    rw [hxy] at hsum
    simp only [two_nsmul, Pi.add_apply, Finset.sum_add_distrib] at hsum
    omega
  rw [hxy, hyq, hysum, zpow_zero]

/-- The subgroup generated by the lifted differences of coordinate
half-turns omits the covering involution if the half-turns have a common
square.

Blueprint: unitary_shimura.symplectic_coordinate_rotations
-/
theorem kernel_not_mem_closure_symplecticLiftedSign_differences
    {E : Type*} [Group E]
    (C : RealCoveringGroup.AlgebraicDoubleCover (symplecticGroup ι ℝ) E)
    (q : Multiplicative (ι → ℤ) →* E) (hq : C.proj.comp q = symplecticCorootSigns)
    (c : E) (hc : ∀ i, q (Multiplicative.ofAdd (Pi.single i 1)) ^ 2 = c) :
    C.z ∉ Subgroup.closure (Set.range fun ij : ι × ι ↦
      q (Multiplicative.ofAdd (Pi.single ij.1 1 - Pi.single ij.2 1))) := by
  let sumCoordinates : (ι → ℤ) →+ ℤ := ∑ i, Pi.evalAddMonoidHom (fun _ : ι ↦ ℤ) i
  have hsum (x : ι → ℤ) : sumCoordinates x = ∑ i, x i := by
    simp [sumCoordinates]
  let H := sumCoordinates.ker.toSubgroup.map q
  have hle : Subgroup.closure (Set.range fun ij : ι × ι ↦
      q (Multiplicative.ofAdd (Pi.single ij.1 1 - Pi.single ij.2 1))) ≤ H := by
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨⟨i, j⟩, rfl⟩
    refine ⟨_, ?_, rfl⟩
    change sumCoordinates (Pi.single i 1 - Pi.single j 1) = 0
    rw [map_sub, hsum, hsum]
    simp
  intro h
  obtain ⟨x, hzero, hqz⟩ := hle h
  have hsumzero : ∑ i, x.toAdd i = 0 := by
    change sumCoordinates x.toAdd = 0 at hzero
    rwa [hsum] at hzero
  have hproj : C.proj (q x) = 1 := hqz ▸ C.proj_z
  exact C.z_ne_one (hqz.symm.trans
    (symplecticLiftedSign_eq_one_of_sum_eq_zero C q hq c hc x.toAdd hsumzero hproj))

private theorem symplecticCoordinateRotations_permutation (σ : Equiv.Perm ι) :
    ∃ u : symplecticGroup ι ℝ, ∀ t : ι → ℝ,
      u * symplecticCoordinateRotations (Multiplicative.ofAdd t) =
        symplecticCoordinateRotations (Multiplicative.ofAdd (t ∘ σ)) * u := by
  let P := σ.permMatrix ℝ
  have hP : Pᵀ * P = 1 := by
    change (σ.permMatrix ℝ)ᵀ * σ.permMatrix ℝ = 1
    rw [transpose_permMatrix, ← permMatrix_mul, mul_inv_cancel, permMatrix_one]
  let u : symplecticGroup ι ℝ := ⟨fromBlocks P 0 0 P, by
    rw [SymplecticGroup.fromBlocks_mem_iff]
    simp [hP]⟩
  have hd (d : ι → ℝ) : P * diagonal d = diagonal (d ∘ σ) * P := by
    ext i j
    simp only [mul_diagonal, diagonal_mul, P, Equiv.Perm.permMatrix,
      PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Function.comp_apply]
    by_cases h : σ i = j
    · simp [h]
    · simp [h]
  refine ⟨u, fun t ↦ ?_⟩
  apply Subtype.ext
  let M := Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ
  change fromBlocks P 0 0 P * (symplecticCoordinateRotations (Multiplicative.ofAdd t) : M) =
    (symplecticCoordinateRotations (Multiplicative.ofAdd (t ∘ σ)) : M) * fromBlocks P 0 0 P
  rw [symplecticCoordinateRotations_coe, symplecticCoordinateRotations_coe,
    fromBlocks_multiply, fromBlocks_multiply, fromBlocks_inj]
  simp only [zero_mul, mul_zero, add_zero, zero_add, mul_neg, neg_mul, neg_zero]
  exact ⟨hd _, congrArg Neg.neg (hd _), hd _, hd _⟩

/-- Permutations of the symplectic pairs conjugate the lifted half-turns.
Their squares lie in the central kernel and hence are all equal.

Blueprint: unitary_shimura.symplectic_coordinate_rotations
-/
theorem symplecticLiftedHalfTurn_sq_eq
    {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    (C : RealCoveringGroup.AlgebraicDoubleCover (symplecticGroup ι ℝ) E)
    (hp : IsCoveringMap (C.proj : E → symplecticGroup ι ℝ))
    (L : Multiplicative (ι → ℝ) →* E)
    (hL : Continuous (fun t : ι → ℝ ↦ L (Multiplicative.ofAdd t)))
    (hproj : C.proj.comp L = symplecticCoordinateRotations) (i j : ι) :
    ((L.comp symplecticHalfTurnAngles) (Multiplicative.ofAdd (Pi.single i 1))) ^ 2 =
      ((L.comp symplecticHalfTurnAngles) (Multiplicative.ofAdd (Pi.single j 1))) ^ 2 := by
  obtain ⟨u, hu⟩ := symplecticCoordinateRotations_permutation (Equiv.swap i j)
  obtain ⟨v, hv⟩ := C.surjective u
  let curve (k : ι) (t : ℝ) : E := L (Multiplicative.ofAdd (Pi.single k t))
  have hcont (k : ι) : Continuous (curve k) := by
    apply hL.comp
    apply continuous_pi
    intro a
    by_cases h : a = k
    · subst a
      simp only [Pi.single_eq_same]
      exact continuous_id
    · simpa only [Pi.single_eq_of_ne h] using
        (continuous_const : Continuous (fun _ : ℝ ↦ (0 : ℝ)))
  have hproj_curve (k : ι) (t : ℝ) : C.proj (curve k t) =
      symplecticCoordinateRotations (Multiplicative.ofAdd (Pi.single k t)) :=
    DFunLike.congr_fun hproj _
  have hswap (t : ℝ) : Pi.single i t ∘ Equiv.swap i j = Pi.single j t := by
    funext a
    have he : Equiv.swap i j a = i ↔ a = j := by
      rw [← Equiv.eq_symm_apply]
      simp
    simp only [Function.comp_apply, Pi.single_apply, he]
  have he : (fun t : ℝ ↦ v * curve i t * v⁻¹) = curve j := by
    apply hp.eq_of_comp_eq ((continuous_const.mul (hcont i)).mul continuous_const)
      (hcont j) (a := (0 : ℝ))
    · funext t
      change C.proj (v * curve i t * v⁻¹) = C.proj (curve j t)
      rw [map_mul, map_mul, map_inv, hv, hproj_curve, hproj_curve, hu, hswap,
        mul_assoc, mul_inv_cancel, mul_one]
    · simp [curve]
  let q := L.comp symplecticHalfTurnAngles
  have hq : C.proj.comp q = symplecticCorootSigns := by
    change (C.proj.comp L).comp symplecticHalfTurnAngles = _
    rw [hproj, symplecticCoordinateRotations_comp_halfTurnAngles]
  have hqval (k : ι) : q (Multiplicative.ofAdd (Pi.single k 1)) = curve k Real.pi := by
    apply congrArg L
    apply Multiplicative.toAdd.injective
    funext a
    change ((Pi.single k 1 : ι → ℤ) a : ℝ) * Real.pi = (Pi.single k Real.pi : ι → ℝ) a
    by_cases ha : a = k
    · subst a
      simp
    · simp [Pi.single_eq_of_ne ha]
  have hsq : C.proj (q (Multiplicative.ofAdd (Pi.single i 1)) ^ 2) = 1 := by
    rw [← map_pow]
    change (C.proj.comp q) ((Multiplicative.ofAdd (Pi.single i 1)) ^ 2) = 1
    rw [hq]
    apply (symplecticCorootSigns_eq_one_iff _).mpr
    intro a
    change Even (((2 : ℕ) • (Pi.single i 1 : ι → ℤ)) a)
    rw [two_nsmul]
    exact ⟨(Pi.single i 1 : ι → ℤ) a, rfl⟩
  have hk := (C.kernel_iff _).mp hsq
  rw [hqval] at hk
  have hcomm : Commute v (curve i Real.pi ^ 2) := by
    rcases hk with h | h
    · rw [h]
      exact Commute.one_right v
    · rw [h]
      exact (show Commute C.z v from C.z_central v).symm
  change q (Multiplicative.ofAdd (Pi.single i 1)) ^ 2 =
    q (Multiplicative.ofAdd (Pi.single j 1)) ^ 2
  rw [hqval, hqval, ← congrFun he Real.pi]
  calc
    _ = v * (curve i Real.pi ^ 2) * v⁻¹ := by
      rw [hcomm.eq, mul_assoc, mul_inv_cancel, mul_one]
    _ = _ := map_pow (MulAut.conj v) (curve i Real.pi) 2

/-- The image of the lifted differences is the subgroup of the diagonal
signs generated by the short type-C coroots.

Blueprint: unitary_shimura.symplectic_coordinate_rotations
-/
theorem map_closure_symplecticLiftedSign_differences
    {E : Type*} [Group E]
    (C : RealCoveringGroup.AlgebraicDoubleCover (symplecticGroup ι ℝ) E)
    (q : Multiplicative (ι → ℤ) →* E) (hq : C.proj.comp q = symplecticCorootSigns) :
    (Subgroup.closure (Set.range fun ij : ι × ι ↦
      q (Multiplicative.ofAdd (Pi.single ij.1 1 - Pi.single ij.2 1)))).map C.proj =
    Subgroup.closure (symplecticCorootSigns '' {x : Multiplicative (ι → ℤ) |
      ∃ i j, i ≠ j ∧ (x.toAdd = Pi.single i 1 - Pi.single j 1 ∨
        x.toAdd = Pi.single i 1 + Pi.single j 1)}) := by
  let s := symplecticCorootSigns (ι := ι)
  let e (i : ι) : Multiplicative (ι → ℤ) := Multiplicative.ofAdd (Pi.single i 1)
  have hproj (x : Multiplicative (ι → ℤ)) : C.proj (q x) = s x := DFunLike.congr_fun hq x
  have hinv (i : ι) : (s (e i))⁻¹ = s (e i) := by
    apply inv_eq_of_mul_eq_one_right
    rw [← map_mul]
    apply (symplecticCorootSigns_eq_one_iff _).mpr
    intro j
    change Even ((Pi.single i 1 : ι → ℤ) j + (Pi.single i 1 : ι → ℤ) j)
    exact ⟨(Pi.single i 1 : ι → ℤ) j, rfl⟩
  have hsign (i j : ι) :
      s (Multiplicative.ofAdd (Pi.single i 1 - Pi.single j 1)) =
        s (Multiplicative.ofAdd (Pi.single i 1 + Pi.single j 1)) := by
    change s (e i / e j) = s (e i * e j)
    rw [map_div, div_eq_mul_inv, hinv, map_mul]
  rw [MonoidHom.map_closure]
  apply le_antisymm
  · apply (Subgroup.closure_le _).mpr
    rintro _ ⟨_, ⟨⟨i, j⟩, rfl⟩, rfl⟩
    rw [hproj]
    by_cases h : i = j
    · subst j
      simp [sub_self, show Multiplicative.ofAdd (0 : ι → ℤ) = 1 from rfl]
    · exact Subgroup.subset_closure
        ⟨_, ⟨i, j, h, Or.inl rfl⟩, rfl⟩
  · apply (Subgroup.closure_le _).mpr
    rintro _ ⟨x, ⟨i, j, _, hx | hx⟩, rfl⟩
    · refine Subgroup.subset_closure ⟨_, ⟨(i, j), rfl⟩, ?_⟩
      rw [hproj]
      exact congrArg s (Multiplicative.toAdd.injective hx.symm)
    · refine Subgroup.subset_closure ⟨_, ⟨(i, j), rfl⟩, ?_⟩
      rw [hproj, hsign]
      exact congrArg s (Multiplicative.toAdd.injective hx.symm)

/-- The actual coordinate-rotation lift gives a subgroup over the short
coroot signs that omits the covering involution.

Blueprint: unitary_shimura.symplectic_coordinate_rotations
-/
theorem exists_symplecticCoordinateRotationsLift_with_shortCoroot_subgroup
    [Nonempty ι] {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    (C : RealCoveringGroup.AlgebraicDoubleCover (symplecticGroup ι ℝ) E)
    (hp : IsCoveringMap (C.proj : E → symplecticGroup ι ℝ)) :
    ∃ L : Multiplicative (ι → ℝ) →* E,
      Continuous (fun t : ι → ℝ ↦ L (Multiplicative.ofAdd t)) ∧
      C.proj.comp L = symplecticCoordinateRotations ∧
      let q := L.comp symplecticHalfTurnAngles
      let H := Subgroup.closure (Set.range fun ij : ι × ι ↦
        q (Multiplicative.ofAdd (Pi.single ij.1 1 - Pi.single ij.2 1)))
      C.z ∉ H ∧
      H.map C.proj = Subgroup.closure (symplecticCorootSigns '' {x : Multiplicative (ι → ℤ) |
        ∃ i j, i ≠ j ∧ (x.toAdd = Pi.single i 1 - Pi.single j 1 ∨
          x.toAdd = Pi.single i 1 + Pi.single j 1)}) := by
  obtain ⟨L, ⟨hL, hproj⟩, _⟩ := existsUnique_symplecticCoordinateRotationsLift C hp
  let q := L.comp symplecticHalfTurnAngles
  have hq : C.proj.comp q = symplecticCorootSigns := by
    change (C.proj.comp L).comp symplecticHalfTurnAngles = _
    rw [hproj, symplecticCoordinateRotations_comp_halfTurnAngles]
  let i₀ : ι := Classical.choice inferInstance
  refine ⟨L, hL, hproj, ?_, map_closure_symplecticLiftedSign_differences C q hq⟩
  exact kernel_not_mem_closure_symplecticLiftedSign_differences C q hq
    (q (Multiplicative.ofAdd (Pi.single i₀ 1)) ^ 2)
    (fun i ↦ symplecticLiftedHalfTurn_sq_eq C hp L hL hproj i i₀)

end Langlands.RealCoveringGroups
