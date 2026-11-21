import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Algebra.Lie.Weights.Cartan
import Mathlib.Algebra.Lie.Weights.Linear
import Mathlib.Analysis.Complex.Polynomial.Basic
import LanglandsLean.RepresentationTheory.RealCoveringGroups.RootTriangularDecomposition
import Mathlib.Algebra.Lie.Weights.Killing
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Eigenspace.Zero
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PseudosphericalExtension.BorelMatrixOrbit
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ComplexCartanRootSpaces
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CartanInvolution

/-!
# The Cartan intersection of the prescribed Borel

## Knowledge base

The geometric prerequisites of Proposition 5.2.
-/

section

namespace Langlands.RealCoveringGroups

/-- Adding a strictly block-triangular matrix to a block-triangular
matrix for the same ordered blocks preserves the characteristic polynomial. -/
theorem charpoly_add_of_strictBlockTriangular
    {R I J : Type*} [CommRing R] [Fintype I] [DecidableEq I] [LinearOrder J]
    (b : I → J) (D N : Matrix I I R)
    (hD : D.BlockTriangular b) (hN : N.BlockTriangular b)
    (hdiag : ∀ i j, b i = b j → N i j = 0) :
    (D + N).charpoly = D.charpoly := by
  have h : (D + N).BlockTriangular b := by
    intro i j hij
    simp only [Matrix.add_apply, hD hij, hN hij, add_zero]
  rw [h.charpoly, hD.charpoly]
  apply Finset.prod_congr rfl
  intro a _
  congr 1
  ext i j
  change D i j + N i j = D i j
  rw [hdiag i j (i.property.trans j.property.symm), add_zero]

/-- A perturbation that strictly increases degree in a direct-sum
decomposition preserves the characteristic polynomial of a map that
preserves every summand. -/
theorem charpoly_add_of_strictly_raises_degree
    {K V I J : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [DecidableEq I] [LinearOrder J] (A : I → Submodule K V) (hA : DirectSum.IsInternal A)
    (d : I → J) (D N : Module.End K V)
    (hD : ∀ i, Set.MapsTo D (A i) (A i))
    (hN : ∀ i, Set.MapsTo N (A i) (↑(⨆ j : {j // d i < d j}, A j.1) : Set V)) :
    (D + N).charpoly = D.charpoly := by
  classical
  let a (i : I) := Module.finBasis K (A i)
  let c := hA.collectedBasis a
  let e := c.indexEquiv (Module.finBasis K V)
  let : Fintype (Σ i, Fin (Module.finrank K (A i))) := Fintype.ofEquiv _ e.symm
  let deg (i : Σ i, Fin (Module.finrank K (A i))) : Jᵒᵈ := OrderDual.toDual (d i.1)
  rw [← LinearMap.charpoly_toMatrix (D + N) c, ← LinearMap.charpoly_toMatrix D c, map_add]
  have hNzero (i j : Σ i, Fin (Module.finrank K (A i))) (hij : d i.1 ≤ d j.1) :
      N.toMatrix c c i j = 0 := by
    rw [LinearMap.toMatrix_apply]
    have hNj := hN j.1 (hA.collectedBasis_mem a j)
    refine Submodule.iSup_induction (fun k : {k // d j.1 < d k} ↦ A k.1)
      (motive := fun x ↦ c.repr x i = 0) hNj ?_ ?_ ?_
    · intro k x hx
      have hne : k.1 ≠ i.1 := by
        intro he
        exact (not_lt_of_ge hij) (he ▸ k.property)
      exact hA.collectedBasis_repr_of_mem_ne a hne hx
    · simp
    · intro x y hx hy
      simp [hx, hy]
  apply charpoly_add_of_strictBlockTriangular deg
  · intro i j hij
    rw [LinearMap.toMatrix_apply]
    have hlt : d i.1 < d j.1 := hij
    have hne : j.1 ≠ i.1 := fun he ↦ (ne_of_lt hlt) (congrArg d he.symm)
    exact hA.collectedBasis_repr_of_mem_ne a hne (hD j.1 (hA.collectedBasis_mem a j))
  · intro i j hij
    exact hNzero i j (show d i.1 < d j.1 from hij).le
  · intro i j hij
    exact hNzero i j (show d i.1 = d j.1 from hij).le

open LieAlgebra LieModule in
/-- In a complex Lie algebra, adding a sum of root vectors with strictly
positive real evaluation at a Cartan element does not change the
characteristic polynomial of its adjoint endomorphism. -/
theorem charpoly_ad_add_of_mem_positive_root_sum
    {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
    (a : LieSubalgebra ℂ L) [a.IsCartanSubalgebra] (H : a) (Y : L)
    (hY : Y ∈ ⨆ α : {α : Weight ℂ a L // 0 < (α H).re},
      (rootSpace a (α.1 : a → ℂ)).toSubmodule) :
    (ad ℂ L ((H : L) + Y)).charpoly = (ad ℂ L H).charpoly := by
  classical
  let A (α : Weight ℂ a L) := (rootSpace a (α : a → ℂ)).toSubmodule
  let deg (α : Weight ℂ a L) := (α H).re
  have hA : DirectSum.IsInternal A := by
    apply DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    · exact LieSubmodule.iSupIndep_toSubmodule.mpr
        ((iSupIndep_genWeightSpace ℂ a L).comp DFunLike.coe_injective)
    · rw [← LieSubmodule.iSup_toSubmodule, iSup_genWeightSpace_eq_top' ℂ a L]
      rfl
  rw [map_add]
  apply charpoly_add_of_strictly_raises_degree A hA deg
  · intro α X hX
    exact (rootSpace a (α : a → ℂ)).lie_mem hX
  · intro β X hX
    let B := ⨆ α : {α : Weight ℂ a L // deg β < deg α}, A α.1
    change ⁅Y, X⁆ ∈ B
    refine Submodule.iSup_induction
      (fun α : {α : Weight ℂ a L // 0 < deg α} ↦ A α.1)
      (motive := fun y ↦ ⁅y, X⁆ ∈ B) hY ?_ ?_ ?_
    · intro α Z hZ
      have hbr : ⁅Z, X⁆ ∈ rootSpace a ((α.1 : a → ℂ) + (β : a → ℂ)) :=
        lie_mem_genWeightSpace_of_mem_genWeightSpace hZ hX
      by_cases hz : ⁅Z, X⁆ = 0
      · rw [hz]
        exact B.zero_mem
      · let γ : Weight ℂ a L := ⟨(α.1 : a → ℂ) + (β : a → ℂ),
          fun he ↦ hz (by simpa only [he, LieSubmodule.mem_bot] using hbr)⟩
        have hdeg : deg β < deg γ := by
          change (β H).re < (α.1 H + β H).re
          rw [Complex.add_re]
          exact lt_add_of_pos_left _ α.property
        exact Submodule.mem_iSup_of_mem ⟨γ, hdeg⟩ hbr
    · simp
    · intro U V hU hV
      rw [add_lie]
      exact B.add_mem hU hV

end Langlands.RealCoveringGroups

end


section

namespace Langlands.RealCoveringGroups

open LieAlgebra LieModule

private theorem orthogonal_cartan_sup_eq_of_pairings
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (Q : LinearMap.BilinForm K V) (hQ : Q.Nondegenerate) (hs : Q.IsSymm)
    (A P N : Submodule K V) (hspan : (A ⊔ P) ⊔ N = ⊤)
    (hA : (Q.restrict A).Nondegenerate)
    (hAP : P ≤ Q.orthogonal A) (hAN : N ≤ Q.orthogonal A)
    (hP : P ≤ Q.orthogonal P) (hN : N ≤ Q.orthogonal N) :
    Q.orthogonal (A ⊔ P) = P := by
  apply le_antisymm
  · intro x hx
    have hx' : x ∈ (A ⊔ P) ⊔ N := hspan.symm ▸ Submodule.mem_top
    obtain ⟨w, hw, y, hy, rfl⟩ := Submodule.mem_sup.mp hx'
    obtain ⟨v, hv, p, hp, rfl⟩ := Submodule.mem_sup.mp hw
    have hyzero : y = 0 := by
      apply hQ.2
      intro z
      have hz : z ∈ (A ⊔ P) ⊔ N := hspan.symm ▸ Submodule.mem_top
      obtain ⟨w', hw', n, hn, rfl⟩ := Submodule.mem_sup.mp hz
      obtain ⟨v', hv', p', hp', rfl⟩ := Submodule.mem_sup.mp hw'
      have hv'y : Q v' y = 0 := hAN hy v' hv'
      have hny : Q n y = 0 := hN hy n hn
      have hp'y : Q p' y = 0 := by
        have he := hx p' ((show P ≤ A ⊔ P from le_sup_right) hp')
        rw [map_add, map_add, hs.eq p' v, hAP hp' v hv, hP hp p' hp',
          add_zero, zero_add] at he
        exact he
      simp only [map_add, LinearMap.add_apply, hv'y, hp'y, hny, add_zero]
    rw [hyzero, add_zero] at hx ⊢
    have hvzero : v = 0 := by
      have he : (⟨v, hv⟩ : A) = 0 := hA.2 _ (by
        rintro ⟨u, hu⟩
        have hu' := hx u ((show A ≤ A ⊔ P from le_sup_left) hu)
        rw [map_add, hAP hp u hu, add_zero] at hu'
        exact hu')
      exact congrArg Subtype.val he
    rwa [hvzero, zero_add]
  · intro p hp x hx
    obtain ⟨v, hv, w, hw, rfl⟩ := Submodule.mem_sup.mp hx
    simp only [map_add, LinearMap.add_apply, hAP hp v hv, hP hp w hw, add_zero]

set_option backward.isDefEq.respectTransparency false in
/-- An invariant nondegenerate symmetric form pairs the Cartan and positive
root sum orthogonally to precisely the positive root sum. -/
theorem orthogonal_cartan_sup_positive_eq_of_invariant_form
    {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
    (a : LieSubalgebra ℂ L) [a.IsCartanSubalgebra] (H : a)
    (Q : LinearMap.BilinForm ℂ L) (hQ : Q.Nondegenerate) (hs : Q.IsSymm)
    (hinv : ∀ h x y : L, Q ⁅h, x⁆ y = -Q x ⁅h, y⁆)
    (hweight : ∀ r, rootSpace a r = weightSpace L r)
    (hreg : ∀ f : Module.Dual ℂ a, rootSpace a (f : a → ℂ) ≠ ⊥ → (f H).re = 0 → f = 0) :
    Q.orthogonal (a.toSubmodule ⊔ (positiveRootSubalgebra a H).toSubmodule) =
      (positiveRootSubalgebra a H).toSubmodule := by
  have hpair {f g : a → ℂ} {x y : L} (hx : x ∈ rootSpace a f)
      (hy : y ∈ rootSpace a g) (hfg : f + g ≠ 0) : Q x y = 0 := by
    obtain ⟨h, hh⟩ : ∃ h : a, f h + g h ≠ 0 := by
      by_contra! hall
      exact hfg (funext hall)
    have hx' : ⁅(h : L), x⁆ = f h • x := (mem_weightSpace _ _).mp (hweight f ▸ hx) h
    have hy' : ⁅(h : L), y⁆ = g h • y := (mem_weightSpace _ _).mp (hweight g ▸ hy) h
    have he := hinv (h : L) x y
    rw [hx', hy', map_smul, LinearMap.smul_apply, map_smul, smul_eq_mul, smul_eq_mul] at he
    apply (mul_eq_zero.mp (_ : (f h + g h) * Q x y = 0)).resolve_left hh
    rw [add_mul, he, neg_add_cancel]
  let P (H₀ : a) := (positiveRootSubalgebra a H₀).toSubmodule
  have hP (H₀ : a) : P H₀ = ⨆ f : {f : Module.Dual ℂ a // 0 < (f H₀).re},
      (rootSpace a (f.1 : a → ℂ)).toSubmodule := by
    simp only [P, positiveRootSubalgebra, LieSubmodule.iSup_toSubmodule, iSup_subtype']
  have hPP (H₀ : a) : P H₀ ≤ Q.orthogonal (P H₀) := by
    intro x hx y hy
    rw [hP] at hx hy
    let roots (f : {f : Module.Dual ℂ a // 0 < (f H₀).re}) :=
      (rootSpace a (f.1 : a → ℂ)).toSubmodule
    refine Submodule.iSup_induction roots (motive := fun v ↦ Q y v = 0) hx ?_ ?_ ?_
    · intro f v hv
      refine Submodule.iSup_induction roots (motive := fun u ↦ Q u v = 0) hy ?_ ?_ ?_
      · intro g u hu
        refine hpair hu hv ?_
        intro he
        have hh : (g.1 H₀ + f.1 H₀).re = 0 := congrArg Complex.re (congrFun he H₀)
        rw [Complex.add_re] at hh
        exact (add_pos g.2 f.2).ne' hh
      · simp
      · intro u z hu hz
        rw [map_add, LinearMap.add_apply, hu, hz, add_zero]
    · simp
    · intro u z hu hz
      rw [map_add, hu, hz, add_zero]
  have hAP (H₀ : a) : P H₀ ≤ Q.orthogonal a.toSubmodule := by
    intro x hx y hy
    rw [hP] at hx
    have hy' : y ∈ rootSpace a (0 : a → ℂ) := by
      rw [rootSpace_zero_eq ℂ L a]
      exact hy
    let roots (f : {f : Module.Dual ℂ a // 0 < (f H₀).re}) :=
      (rootSpace a (f.1 : a → ℂ)).toSubmodule
    refine Submodule.iSup_induction roots (motive := fun v ↦ Q y v = 0) hx ?_ ?_ ?_
    · intro f v hv
      refine hpair hy' hv ?_
      intro he
      have hh : (0 + f.1 H₀).re = 0 := congrArg Complex.re (congrFun he H₀)
      rw [zero_add] at hh
      exact f.2.ne' hh
    · simp
    · intro u z hu hz
      rw [map_add, hu, hz, add_zero]
  have hreg' (f : Module.Dual ℂ a) (hf : rootSpace a (f : a → ℂ) ≠ ⊥)
      (he : (f (-H)).re = 0) : f = 0 := by
    apply hreg f hf
    simpa only [map_neg, Complex.neg_re, neg_eq_zero] using he
  have hspan : (a.toSubmodule ⊔ P H) ⊔ P (-H) = ⊤ := by
    simpa only [neg_neg] using
      (isCompl_positive_cartan_sup_negative_rootSubalgebra a (-H) hreg').symm.sup_eq_top
  have hright (x : a) (hx : ∀ y : a, Q (y : L) (x : L) = 0) : x = 0 := by
    apply Subtype.ext
    apply hQ.2
    intro y
    have hy : y ∈ (a.toSubmodule ⊔ P H) ⊔ P (-H) := hspan.symm ▸ Submodule.mem_top
    obtain ⟨z, hz, n, hn, rfl⟩ := Submodule.mem_sup.mp hy
    obtain ⟨v, hv, p, hp, rfl⟩ := Submodule.mem_sup.mp hz
    have hp' : Q p (x : L) = 0 := (hs.eq _ _).trans (hAP H hp _ x.property)
    have hn' : Q n (x : L) = 0 := (hs.eq _ _).trans (hAP (-H) hn _ x.property)
    simp only [map_add, LinearMap.add_apply, hx ⟨v, hv⟩, hp', hn', add_zero]
  have hA : (Q.restrict a.toSubmodule).Nondegenerate :=
    ⟨fun x hx ↦ hright x fun y ↦ (hs.eq _ _).trans (hx y), hright⟩
  exact orthogonal_cartan_sup_eq_of_pairings Q hQ hs a.toSubmodule (P H) (P (-H))
    hspan hA (hAP H) (hAP (-H)) (hPP H) (hPP (-H))

set_option backward.isDefEq.respectTransparency false in
/-- For a regular positive root decomposition, the Killing orthogonal
complement of the Cartan plus its positive root spaces is precisely the
positive root subalgebra. -/
theorem killing_orthogonal_cartan_sup_positive_eq
    {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L] [IsKilling ℂ L]
    (a : LieSubalgebra ℂ L) [a.IsCartanSubalgebra] (H : a)
    (hreg : ∀ f : Module.Dual ℂ a, rootSpace a (f : a → ℂ) ≠ ⊥ → (f H).re = 0 → f = 0) :
    (killingForm ℂ L).orthogonal (a.toSubmodule ⊔ (positiveRootSubalgebra a H).toSubmodule) =
      (positiveRootSubalgebra a H).toSubmodule := by
  exact orthogonal_cartan_sup_positive_eq_of_invariant_form a H (killingForm ℂ L)
    (IsKilling.killingForm_nondegenerate ℂ L) ⟨traceForm_comm ℂ L L⟩
    (traceForm_apply_lie_apply' ℂ L L)
    (fun r ↦ le_antisymm
      (fun _ hx ↦ (mem_weightSpace _ _).mpr (IsKilling.lie_eq_smul_of_mem_rootSpace hx))
      (weightSpace_le_genWeightSpace L r)) hreg

set_option backward.isDefEq.respectTransparency false in
/-- If the bracket of a vector with the regular Cartan element belongs to
the Cartan plus its positive root spaces, the vector belongs to the same
sum. In particular the normalizer of this sum is contained in it. -/
theorem mem_cartan_sup_positive_of_lie_mem
    {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L] [IsKilling ℂ L]
    (a : LieSubalgebra ℂ L) [a.IsCartanSubalgebra] (H : a)
    (hreg : ∀ f : Module.Dual ℂ a, rootSpace a (f : a → ℂ) ≠ ⊥ → (f H).re = 0 → f = 0)
    (X : L)
    (hX : ⁅(H : L), X⁆ ∈ a.toSubmodule ⊔ (positiveRootSubalgebra a H).toSubmodule) :
    X ∈ a.toSubmodule ⊔ (positiveRootSubalgebra a H).toSubmodule := by
  let Q := killingForm ℂ L
  let P := (positiveRootSubalgebra a H).toSubmodule
  let W := a.toSubmodule ⊔ P
  have horth : Q.orthogonal W = P := killing_orthogonal_cartan_sup_positive_eq a H hreg
  have hsym : Q.IsSymm := ⟨fun x y ↦ traceForm_comm ℂ L L x y⟩
  change X ∈ W
  rw [← Q.orthogonal_orthogonal (IsKilling.killingForm_nondegenerate ℂ L) hsym.isRefl W, horth]
  intro y hy
  let roots (f : {f : Module.Dual ℂ a // 0 < (f H).re}) :=
    (rootSpace a (f.1 : a → ℂ)).toSubmodule
  have hP : P = ⨆ f, roots f := by
    simp only [P, roots, positiveRootSubalgebra, LieSubmodule.iSup_toSubmodule, iSup_subtype']
  rw [hP] at hy
  refine Submodule.iSup_induction roots (motive := fun v ↦ Q v X = 0) hy ?_ ?_ ?_
  · intro f v hv
    have hvP : v ∈ P := hP.symm ▸ Submodule.mem_iSup_of_mem f hv
    have hvorth : v ∈ Q.orthogonal W := horth.symm ▸ hvP
    have hz : Q v ⁅(H : L), X⁆ = 0 := (hsym.eq _ _).trans (hvorth _ hX)
    have h := traceForm_apply_lie_apply' ℂ L L (H : L) v X
    change Q ⁅(H : L), v⁆ X = - Q v ⁅(H : L), X⁆ at h
    have hf : ⁅(H : L), v⁆ = f.1 H • v :=
      IsKilling.lie_eq_smul_of_mem_rootSpace (H := a) hv H
    rw [hf, hz, neg_zero, map_smul, LinearMap.smul_apply, smul_eq_mul] at h
    exact (mul_eq_zero.mp h).resolve_left (fun he ↦ f.property.ne' (by rw [he]; rfl))
  · simp
  · intro u v hu hv
    rw [map_add, LinearMap.add_apply, hu, hv, add_zero]

end Langlands.RealCoveringGroups

end


section

open LieAlgebra LieModule

namespace Langlands.RealCoveringGroups

private theorem ker_ad_eq_cartan_of_regular_re
    {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L] [IsKilling ℂ L]
    (a : LieSubalgebra ℂ L) [a.IsCartanSubalgebra] (H : a)
    (hreg : ∀ f : Module.Dual ℂ a, rootSpace a (f : a → ℂ) ≠ ⊥ → (f H).re = 0 → f = 0) :
    LinearMap.ker (ad ℂ L (H : L)) = a.toSubmodule := by
  let P := (positiveRootSubalgebra a H).toSubmodule
  let N := (positiveRootSubalgebra a (-H)).toSubmodule
  apply le_antisymm
  · intro x hx
    have hx0 : ⁅(H : L), x⁆ = 0 := hx
    have hxP : x ∈ a.toSubmodule ⊔ P :=
      mem_cartan_sup_positive_of_lie_mem a H hreg x (by rw [hx0]; exact zero_mem _)
    have hr (f : Module.Dual ℂ a) (hf : rootSpace a (f : a → ℂ) ≠ ⊥)
        (he : (f (-H)).re = 0) : f = 0 := by
      apply hreg f hf
      simpa only [map_neg, Complex.neg_re, neg_eq_zero] using he
    have hxN : x ∈ a.toSubmodule ⊔ N :=
      mem_cartan_sup_positive_of_lie_mem a (-H) hr x (by
        change ⁅-(H : L), x⁆ ∈ a.toSubmodule ⊔ N
        rw [neg_lie, hx0, neg_zero]
        exact zero_mem _)
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hxP
    have hzN : z ∈ a.toSubmodule ⊔ N := by
      simpa only [add_sub_cancel_left] using
        (a.toSubmodule ⊔ N).sub_mem hxN
          ((show a.toSubmodule ≤ a.toSubmodule ⊔ N from le_sup_left) hy)
    have hd : Disjoint P (a.toSubmodule ⊔ N) :=
      (isCompl_positive_cartan_sup_negative_rootSubalgebra a H hreg).disjoint
    have he : z = 0 := Submodule.disjoint_def.mp hd z hz hzN
    simpa only [he, add_zero] using hy
  · intro x hx
    change ⁅(H : L), x⁆ = 0
    exact congrArg Subtype.val (trivial_lie_zero a a H ⟨x, hx⟩)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1200000 in
/-- An abelian complement to the positive root sum in a conjugate of
the standard Borel contains an element whose centralizer is that
complement. -/
theorem exists_ad_ker_eq_of_abelian_complement_positive_of_finrank
    {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
    (a : LieSubalgebra ℂ L) [a.IsCartanSubalgebra] (H : a)
    (htrail : Module.finrank ℂ a.toSubmodule = (ad ℂ L (H : L)).charpoly.natTrailingDegree)
    (e : L ≃ₗ⁅ℂ⁆ L) (U : LieSubalgebra ℂ L) [IsLieAbelian U]
    (hcompl :
      let P := (positiveRootSubalgebra a H).toSubmodule
      U.toSubmodule ⊔ P.map e.toLinearMap = (a.toSubmodule ⊔ P).map e.toLinearMap)
    (hdisj : Disjoint U.toSubmodule ((positiveRootSubalgebra a H).toSubmodule.map e.toLinearMap)) :
    ∃ x : U, LinearMap.ker (ad ℂ L (x : L)) = U.toSubmodule := by
  let P := (positiveRootSubalgebra a H).toSubmodule
  let P' := P.map e.toLinearMap
  have hH : e (H : L) ∈ U.toSubmodule ⊔ P' := by
    rw [hcompl]
    exact Submodule.mem_map_of_mem
      ((show a.toSubmodule ≤ a.toSubmodule ⊔ P from le_sup_left) H.property)
  obtain ⟨x, hx, y, hy, he⟩ := Submodule.mem_sup.mp hH
  obtain ⟨z, hz, rfl⟩ := Submodule.mem_map.mp hy
  have hx' : e.symm x = (H : L) + (-z) := by
    apply e.injective
    change e (e.symm x) = e ((H : L) + -z)
    change x + e z = e (H : L) at he
    rw [e.apply_symm_apply, map_add, map_neg, ← he, add_neg_cancel_right]
  have hroot : -z ∈ ⨆ α : {α : Weight ℂ a L // 0 < (α H).re},
      (rootSpace a (α.1 : a → ℂ)).toSubmodule := by
    apply (show P ≤ _ from ?_) (P.neg_mem hz)
    rw [show P = ⨆ f : Module.Dual ℂ a, ⨆ (_ : 0 < (f H).re),
        (rootSpace a (f : a → ℂ)).toSubmodule from by
          simp only [P, positiveRootSubalgebra, LieSubmodule.iSup_toSubmodule]]
    apply iSup_le
    intro f
    apply iSup_le
    intro hf
    by_cases hbot : rootSpace a (f : a → ℂ) = ⊥
    · simp only [hbot, LieSubmodule.bot_toSubmodule, bot_le]
    · exact le_iSup (fun α : {α : Weight ℂ a L // 0 < (α H).re} ↦
        (rootSpace a (α.1 : a → ℂ)).toSubmodule) ⟨⟨f, hbot⟩, hf⟩
  have hconj : e.toLinearEquiv.conj (ad ℂ L (e.symm x)) = ad ℂ L x := by
    ext w
    change e ⁅e.symm x, e.symm w⁆ = ⁅x, w⁆
    rw [e.map_lie, e.apply_symm_apply, e.apply_symm_apply]
  have hpoly : (ad ℂ L x).charpoly = (ad ℂ L (H : L)).charpoly := by
    rw [← hconj, e.toLinearEquiv.charpoly_conj, hx']
    exact charpoly_ad_add_of_mem_positive_root_sum a H (-z) hroot
  have hdim := Submodule.finrank_sup_add_finrank_inf_eq U.toSubmodule P'
  have hdimB' : Module.finrank ℂ ((a.toSubmodule ⊔ P).map e.toLinearMap) =
      Module.finrank ℂ ↥(a.toSubmodule ⊔ P) :=
    LinearEquiv.finrank_map_eq e.toLinearEquiv (a.toSubmodule ⊔ P)
  have hdimP' : Module.finrank ℂ P' = Module.finrank ℂ P :=
    LinearEquiv.finrank_map_eq e.toLinearEquiv P
  rw [hcompl, hdisj.eq_bot, finrank_bot, add_zero, hdimB', hdimP'] at hdim
  have hdim' := Submodule.finrank_sup_add_finrank_inf_eq a.toSubmodule P
  rw [(disjoint_cartan_positive_rootSubalgebra a H).eq_bot, finrank_bot, add_zero] at hdim'
  have hu : Module.finrank ℂ U.toSubmodule = Module.finrank ℂ a.toSubmodule := by omega
  refine ⟨⟨x, hx⟩, ?_⟩
  apply (Submodule.eq_of_le_of_finrank_le ?_ ?_).symm
  · intro w hw
    change ⁅x, w⁆ = 0
    exact congrArg Subtype.val (trivial_lie_zero U U ⟨x, hx⟩ ⟨w, hw⟩)
  · have hk : LinearMap.ker (ad ℂ L x) ≤ (ad ℂ L x).maxGenEigenspace 0 := by
      rw [← Module.End.eigenspace_zero]
      exact Module.End.eigenspace_le_maxGenEigenspace
    refine (Submodule.finrank_mono hk).trans ?_
    rw [LinearMap.finrank_maxGenEigenspace_zero_eq, hpoly, ← htrail, hu]

/-- The nondegenerate Killing form ensures that the multiplicity of zero
for the chosen regular adjoint operator is the Cartan dimension. -/
theorem exists_ad_ker_eq_of_abelian_complement_positive
    {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L] [IsKilling ℂ L]
    (a : LieSubalgebra ℂ L) [a.IsCartanSubalgebra] (H : a)
    (hreg : ∀ f : Module.Dual ℂ a, rootSpace a (f : a → ℂ) ≠ ⊥ → (f H).re = 0 → f = 0)
    (e : L ≃ₗ⁅ℂ⁆ L) (U : LieSubalgebra ℂ L) [IsLieAbelian U]
    (hcompl :
      let P := (positiveRootSubalgebra a H).toSubmodule
      U.toSubmodule ⊔ P.map e.toLinearMap = (a.toSubmodule ⊔ P).map e.toLinearMap)
    (hdisj : Disjoint U.toSubmodule ((positiveRootSubalgebra a H).toSubmodule.map e.toLinearMap)) :
    ∃ x : U, LinearMap.ker (ad ℂ L (x : L)) = U.toSubmodule := by
  have hker := ker_ad_eq_cartan_of_regular_re a H hreg
  have hss := IsKilling.isSemisimple_ad_of_mem_isCartanSubalgebra (H := a) H.property
  have htrail := LinearMap.finrank_maxGenEigenspace_zero_eq (ad ℂ L (H : L))
  rw [hss.isFinitelySemisimple.maxGenEigenspace_eq_eigenspace,
    Module.End.eigenspace_zero, hker] at htrail
  exact exists_ad_ker_eq_of_abelian_complement_positive_of_finrank a H htrail e U hcompl hdisj

end Langlands.RealCoveringGroups

end


section

open LieAlgebra LieModule
open scoped TensorProduct

namespace Langlands.RealCoveringGroups

private theorem map_eq_comap_of_involutive
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (s : V →ₗ[K] V) (hs : Function.Involutive s) (b : Submodule K V) :
    b.map s = b.comap s := by
  ext z
  change (∃ y ∈ b, s y = z) ↔ s z ∈ b
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa only [hs y] using hy
  · intro hz
    exact ⟨s z, hz, hs z⟩

private theorem complexificationLieEquiv_involutive
    {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    (s : L ≃ₗ⁅ℝ⁆ L) (hs : Function.Involutive s) :
    Function.Involutive (complexificationLieEquiv s) := by
  intro z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul c x => simp only [complexificationLieEquiv_tmul, hs x]
  | add x y hx hy => rw [map_add, map_add, hx, hy]

private theorem complexifiedLieSubalgebra_isLieAbelian
    {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    (a : LieSubalgebra ℝ L) [IsLieAbelian a] :
    IsLieAbelian (complexifiedLieSubalgebra a) := by
  constructor
  intro u v
  apply Subtype.ext
  change ⁅(u : ℂ ⊗[ℝ] L), (v : ℂ ⊗[ℝ] L)⁆ = 0
  obtain ⟨hur, hui⟩ := (mem_complexifiedLieSubalgebra_iff a u).mp u.property
  obtain ⟨hvr, hvi⟩ := (mem_complexifiedLieSubalgebra_iff a v).mp v.property
  have hz {x y : L} (hx : x ∈ a) (hy : y ∈ a) : ⁅x, y⁆ = 0 :=
    congrArg Subtype.val (trivial_lie_zero a a ⟨x, hx⟩ ⟨y, hy⟩)
  rw [complexification_eq_parts (u : ℂ ⊗[ℝ] L), complexification_eq_parts (v : ℂ ⊗[ℝ] L)]
  simp only [add_lie, lie_add, LieAlgebra.ExtendScalars.bracket_tmul, hz hur hvr, hz hur hvi,
    hz hui hvr, hz hui hvi, TensorProduct.tmul_zero, add_zero]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1200000 in
/-- With an invariant form positive after the Cartan twist, the standard
Borel comparison determines the involution and centralizer of the intersection. -/
theorem negation_and_selfCentralization_of_complexBorelComparison_of_bilinForm
    {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
    (τ : L ≃ₗ⁅ℝ⁆ L) (hτ : Function.Involutive τ)
    (b : LieSubalgebra ℝ L) [IsLieAbelian ↥(b ⊓ b.comap τ.toLieHom)]
    (a₀ : LieSubalgebra ℂ (ℂ ⊗[ℝ] L)) [a₀.IsCartanSubalgebra] (H : a₀)
    (htrail : Module.finrank ℂ a₀.toSubmodule =
      (ad ℂ (ℂ ⊗[ℝ] L) (H : ℂ ⊗[ℝ] L)).charpoly.natTrailingDegree)
    (e : (ℂ ⊗[ℝ] L) ≃ₗ⁅ℂ⁆ (ℂ ⊗[ℝ] L))
    (hB : (complexifiedLieSubalgebra b).toSubmodule =
      (a₀.toSubmodule ⊔ (positiveRootSubalgebra a₀ H).toSubmodule).map e.toLinearMap)
    (Q : LinearMap.BilinForm ℝ L) (hs : (Q.baseChange ℂ).IsSymm)
    (hpos : ∀ x ≠ 0, 0 < -Q (τ x) x)
    (horth : (Q.baseChange ℂ).orthogonal (complexifiedLieSubalgebra b).toSubmodule =
      (positiveRootSubalgebra a₀ H).toSubmodule.map e.toLinearMap)
    (hdim : Module.finrank ℝ (LinearMap.ker (τ.toLinearMap - LinearMap.id)) +
      Module.finrank ℝ b ≤ Module.finrank ℝ L) :
    let a := b ⊓ b.comap τ.toLieHom
    (∀ x ∈ a, τ x = -x) ∧ (∀ x : L, (∀ y : a, ⁅(y : L), x⁆ = 0) → x ∈ a) := by
  dsimp only
  let V := ℂ ⊗[ℝ] L
  let W := (complexifiedLieSubalgebra b).toSubmodule
  let s := complexificationLieEquiv τ
  let P := (positiveRootSubalgebra a₀ H).toSubmodule
  let QC := Q.baseChange ℂ
  let a := b ⊓ b.comap τ.toLieHom
  let U := complexifiedLieSubalgebra a
  change W = (a₀.toSubmodule ⊔ P).map e.toLinearMap at hB
  have hcois : QC.orthogonal W ≤ W := by
    rw [horth, hB]
    exact Submodule.map_mono le_sup_right
  obtain ⟨hsup, hcompl, hdisj⟩ :=
    complexified_borel_sup_and_inf_sup_orthogonal_of_bilinForm τ hτ b Q hs hpos hcois
  change (W ⊓ W.map s.toLinearMap) ⊔ QC.orthogonal W = W at hcompl
  change Disjoint (W ⊓ W.map s.toLinearMap) (QC.orthogonal W) at hdisj
  have ha : a.toSubmodule = b.toSubmodule ⊓ b.toSubmodule.map τ.toLinearMap := by
    rw [map_eq_comap_of_involutive τ.toLinearMap hτ]
    rfl
  have hU : U.toSubmodule = W ⊓ W.map s.toLinearMap := by
    rw [map_eq_comap_of_involutive s.toLinearMap (complexificationLieEquiv_involutive τ hτ)]
    dsimp only [U, a]
    rw [complexifiedLieSubalgebra_inf_comap]
    rfl
  constructor
  · intro x hx
    apply involution_apply_eq_neg_of_mem_inf_map τ.toLinearEquiv hτ b.toSubmodule
      (sup_map_eq_top_of_complexified_sup_map_eq_top b τ hsup) hdim
    change x ∈ b.toSubmodule ⊓ b.toSubmodule.map τ.toLinearMap
    rw [← ha]
    exact hx
  · intro x hx
    let : IsLieAbelian U := complexifiedLieSubalgebra_isLieAbelian a
    obtain ⟨z, hz⟩ := exists_ad_ker_eq_of_abelian_complement_positive_of_finrank a₀ H htrail e U
      (by
        change U.toSubmodule ⊔ P.map e.toLinearMap = (a₀.toSubmodule ⊔ P).map e.toLinearMap
        rw [hU, ← horth, hcompl, hB])
      (by
        change Disjoint U.toSubmodule (P.map e.toLinearMap)
        rwa [hU, ← horth])
    apply mem_of_centralizes_of_complexified_centralizer_le a (z : V) z.property _ x hx
    intro w hw
    change w ∈ U.toSubmodule
    rw [← hz]
    exact hw

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1200000 in
/-- A complex conjugacy with a standard Borel, together with the fixed-space
dimension bound, gives negation by the Cartan involution and self-centralization
on the abelian intersection of the real Borel with its transform. -/
theorem negation_and_selfCentralization_of_complexBorelComparison
    {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
    [IsSemisimple ℝ L] [IsKilling ℝ L] [IsKilling ℂ (ℂ ⊗[ℝ] L)]
    (τ : L ≃ₗ⁅ℝ⁆ L) (hτ : IsCartanInvolution τ)
    (b : LieSubalgebra ℝ L) [IsLieAbelian ↥(b ⊓ b.comap τ.toLieHom)]
    (a₀ : LieSubalgebra ℂ (ℂ ⊗[ℝ] L)) [a₀.IsCartanSubalgebra] (H : a₀)
    (hreg : ∀ f : Module.Dual ℂ a₀,
      rootSpace a₀ (f : a₀ → ℂ) ≠ ⊥ → (f H).re = 0 → f = 0)
    (e : (ℂ ⊗[ℝ] L) ≃ₗ⁅ℂ⁆ (ℂ ⊗[ℝ] L))
    (hB : (complexifiedLieSubalgebra b).toSubmodule =
      (a₀.toSubmodule ⊔ (positiveRootSubalgebra a₀ H).toSubmodule).map e.toLinearMap)
    (hdim : Module.finrank ℝ (LinearMap.ker (τ.toLinearMap - LinearMap.id)) +
      Module.finrank ℝ b ≤ Module.finrank ℝ L) :
    let a := b ⊓ b.comap τ.toLieHom
    (∀ x ∈ a, τ x = -x) ∧ (∀ x : L, (∀ y : a, ⁅(y : L), x⁆ = 0) → x ∈ a) := by
  let Q := killingForm ℝ L
  have hQ : killingForm ℂ (ℂ ⊗[ℝ] L) = Q.baseChange ℂ :=
    traceForm_baseChange ℝ L L ℂ
  have horth : (Q.baseChange ℂ).orthogonal (complexifiedLieSubalgebra b).toSubmodule =
      (positiveRootSubalgebra a₀ H).toSubmodule.map e.toLinearMap := by
    rw [← hQ, hB, killing_orthogonal_map_eq, killing_orthogonal_cartan_sup_positive_eq a₀ H hreg]
  have htrail := LinearMap.finrank_maxGenEigenspace_zero_eq (ad ℂ (ℂ ⊗[ℝ] L) (H : ℂ ⊗[ℝ] L))
  rw [(IsKilling.isSemisimple_ad_of_mem_isCartanSubalgebra (H := a₀) H.property
    ).isFinitelySemisimple.maxGenEigenspace_eq_eigenspace,
    Module.End.eigenspace_zero, ker_ad_eq_cartan_of_regular_re a₀ H hreg] at htrail
  have hsym : (Q.baseChange ℂ).IsSymm := by
    rw [← hQ]
    exact ⟨fun x y ↦ traceForm_comm ℂ (ℂ ⊗[ℝ] L) (ℂ ⊗[ℝ] L) x y⟩
  exact negation_and_selfCentralization_of_complexBorelComparison_of_bilinForm τ hτ.1 b a₀ H htrail e hB Q
    hsym
    (fun x hx ↦ by rw [show Q (τ x) x = Q x (τ x) from traceForm_comm ℝ L L _ _]
                   exact hτ.2 x hx) horth hdim

end Langlands.RealCoveringGroups

end


section

noncomputable section

open LieAlgebra LieModule
open scoped TensorProduct

namespace Langlands.RealCoveringGroups

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]

/-- The image of a real Cartan vector in the complexified Cartan. -/
def complexifiedCartanVector (a : LieSubalgebra ℝ L) (H : a) : complexifiedLieSubalgebra a :=
  ⟨(1 : ℂ) ⊗ₜ[ℝ] (H : L), (1 : ℂ) ⊗ₜ[ℝ] H, rfl⟩

private theorem exists_real_root_of_nonzero_complex_weight
    (a : LieSubalgebra ℝ L) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a L]
    (hweight : ∀ r, rootSpace a r = weightSpace L r)
    (f : Module.Dual ℂ (complexifiedLieSubalgebra a)) :
    letI : (complexifiedLieSubalgebra a).IsCartanSubalgebra := isCartanSubalgebra_complexifiedLieSubalgebra a
    rootSpace (complexifiedLieSubalgebra a) (f : _ → ℂ) ≠ ⊥ → f ≠ 0 →
      ∃ α : a.root, (f : _ → ℂ) = complexifiedRootFunctional a (α.1 : a → ℝ) := by
  let b := complexifiedLieSubalgebra a
  let : b.IsCartanSubalgebra := isCartanSubalgebra_complexifiedLieSubalgebra a
  intro hf hne
  let β : Weight ℂ b (ℂ ⊗[ℝ] L) := ⟨f, hf⟩
  have hβ : β.IsNonZero := by
    intro hz
    apply hne
    ext z
    exact congrFun hz z
  exact exists_real_root_of_complexified_root_of_rootSpace_eq_weightSpace a hweight
    ⟨β, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hβ⟩⟩

/-- A regular direction in a real split Cartan has regular real root
evaluations after complexification. -/
theorem complexifiedCartanVector_regular_re_of_rootSpace_eq_weightSpace
    (a : LieSubalgebra ℝ L) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a L]
    (H : a) (hreg : ∀ α : a.root, α.1 H ≠ 0)
    (hweight : ∀ r, rootSpace a r = weightSpace L r)
    (f : Module.Dual ℂ (complexifiedLieSubalgebra a)) :
    letI : (complexifiedLieSubalgebra a).IsCartanSubalgebra := isCartanSubalgebra_complexifiedLieSubalgebra a
    rootSpace (complexifiedLieSubalgebra a) (f : _ → ℂ) ≠ ⊥ →
      (f (complexifiedCartanVector a H)).re = 0 → f = 0 := by
  intro hf hz
  by_contra hne
  obtain ⟨α, hα⟩ := exists_real_root_of_nonzero_complex_weight a hweight f hf hne
  have he := congrFun hα (complexifiedCartanVector a H)
  change f (complexifiedCartanVector a H) = _ at he
  have hval : complexifiedRootFunctional a (α.1 : a → ℝ) (complexifiedCartanVector a H) =
      (α.1 H : ℂ) :=
    complexifiedRootFunctional_one_tmul a (α.1 : a →ₗ[ℝ] ℝ) H (complexifiedCartanVector a H).property
  rw [he, hval, Complex.ofReal_re] at hz
  exact hreg α hz

private theorem complexificationPart_mem_real_rootSpace
    (a : LieSubalgebra ℝ L) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a L]
    (hweight : ∀ r, rootSpace a r = weightSpace L r)
    (α : a.root) (p : ℂ →ₗ[ℝ] ℝ) (z : ℂ ⊗[ℝ] L) :
    letI : (complexifiedLieSubalgebra a).IsCartanSubalgebra := isCartanSubalgebra_complexifiedLieSubalgebra a
    z ∈ weightSpace (ℂ ⊗[ℝ] L) (complexifiedRootFunctional a (α.1 : a → ℝ)) →
      complexificationPart p z ∈ rootSpace a (α.1 : a → ℝ) := by
  intro hz
  let b := complexifiedLieSubalgebra a
  let : b.IsCartanSubalgebra := isCartanSubalgebra_complexifiedLieSubalgebra a
  rw [hweight]
  apply (mem_weightSpace _ _).mpr
  intro X
  have h := (mem_weightSpace _ _).mp hz (complexifiedCartanVector a X)
  have hval := complexifiedRootFunctional_one_tmul a (α.1 : a →ₗ[ℝ] ℝ) X
    (complexifiedCartanVector a X).property
  change ⁅(1 : ℂ) ⊗ₜ[ℝ] (X : L), z⁆ =
    complexifiedRootFunctional a (α.1 : a → ℝ) (complexifiedCartanVector a X) • z at h
  rw [show complexifiedRootFunctional a (α.1 : a → ℝ) (complexifiedCartanVector a X) =
    algebraMap ℝ ℂ (α.1 X) from hval, IsScalarTower.algebraMap_smul ℂ] at h
  have h' := congrArg (complexificationPart p) h
  rw [← lie_skew ((1 : ℂ) ⊗ₜ[ℝ] (X : L)) z, map_neg, complexificationPart_lie_one_tmul,
    lie_skew, map_smul] at h'
  exact h'

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1400000 in
/-- Complexification of the sum of a split Cartan and its positive real
root spaces gives the Cartan and positive complex root spaces for the
same regular direction. -/
theorem complexified_borel_eq_cartan_sup_positive_of_rootSpace_eq_weightSpace
    (a : LieSubalgebra ℝ L) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a L]
    (hweight : ∀ r, rootSpace a r = weightSpace L r)
    (hweightC : letI : (complexifiedLieSubalgebra a).IsCartanSubalgebra :=
      isCartanSubalgebra_complexifiedLieSubalgebra a
      ∀ r, rootSpace (complexifiedLieSubalgebra a) r = weightSpace (ℂ ⊗[ℝ] L) r)
    (H : a) (b : LieSubalgebra ℝ L)
    (hb : b.toSubmodule = a.toSubmodule ⊔
      ⨆ α : {α : a.root // 0 < α.1.1 H}, (rootSpace a (α.1.1 : a → ℝ)).toSubmodule) :
    letI : (complexifiedLieSubalgebra a).IsCartanSubalgebra := isCartanSubalgebra_complexifiedLieSubalgebra a
    (complexifiedLieSubalgebra b).toSubmodule = (complexifiedLieSubalgebra a).toSubmodule ⊔
      (positiveRootSubalgebra (complexifiedLieSubalgebra a) (complexifiedCartanVector a H)).toSubmodule := by
  let aC := complexifiedLieSubalgebra a
  let : aC.IsCartanSubalgebra := isCartanSubalgebra_complexifiedLieSubalgebra a
  let HC := complexifiedCartanVector a H
  let P := (positiveRootSubalgebra aC HC).toSubmodule
  let W := aC.toSubmodule ⊔ P
  let N := ⨆ α : {α : a.root // 0 < α.1.1 H}, (rootSpace a (α.1.1 : a → ℝ)).toSubmodule
  have hP : P = ⨆ f : {f : Module.Dual ℂ aC // 0 < (f HC).re},
      (rootSpace aC (f.1 : aC → ℂ)).toSubmodule := by
    simp only [P, positiveRootSubalgebra, LieSubmodule.iSup_toSubmodule, iSup_subtype']
  have hle : a ≤ b := by
    intro x hx
    change x ∈ b.toSubmodule
    rw [hb]
    exact (show a.toSubmodule ≤ a.toSubmodule ⊔ N from le_sup_left) hx
  apply le_antisymm
  · let J := TensorProduct.mk ℝ ℂ L 1
    have hJ : b.toSubmodule ≤ (W.restrictScalars ℝ).comap J := by
      rw [hb]
      apply sup_le
      · intro x hx
        exact (show aC.toSubmodule ≤ W from le_sup_left)
          (show J x ∈ aC from ⟨(1 : ℂ) ⊗ₜ[ℝ] (⟨x, hx⟩ : a), rfl⟩)
      · apply iSup_le
        intro α x hx
        by_cases hx0 : x = 0
        · rw [hx0]; exact zero_mem _
        have hxC := weightSpace_le_genWeightSpace _ _
          (one_tmul_mem_complexified_weightSpace a (α.1.1 : a → ℝ) (hweight _ ▸ hx))
        let q := complexifiedRootFunctional a (α.1.1 : a → ℝ)
        change (1 : ℂ) ⊗ₜ[ℝ] x ∈ rootSpace aC q at hxC
        have hq : q HC = (α.1.1 H : ℂ) :=
          complexifiedRootFunctional_one_tmul a (α.1.1 : a →ₗ[ℝ] ℝ) H HC.property
        have hQnonzero : rootSpace aC q ≠ ⊥ := by
          intro he
          rw [he, LieSubmodule.mem_bot] at hxC
          apply hx0
          have hp := congrArg (complexificationPart Complex.reLm) hxC
          simpa only [complexificationPart_tmul, show Complex.reLm 1 = (1 : ℝ) from rfl,
            one_smul, map_zero] using hp
        let Q : Module.Dual ℂ aC := (⟨q, hQnonzero⟩ : Weight ℂ aC (ℂ ⊗[ℝ] L))
        have hQ : (Q : aC → ℂ) = q := rfl

        have hpos : 0 < (Q HC).re := by
          rw [show Q HC = q HC from congrFun hQ HC, hq, Complex.ofReal_re]
          exact α.property
        have hm : J x ∈ P := by
          rw [hP]
          apply Submodule.mem_iSup_of_mem ⟨Q, hpos⟩
          rw [hQ]
          exact hxC
        exact (show P ≤ W from le_sup_right) hm
    intro z hz
    obtain ⟨hr, hi⟩ := (mem_complexifiedLieSubalgebra_iff b z).mp hz
    rw [complexification_eq_parts z, TensorProduct.tmul_eq_smul_one_tmul Complex.I]
    exact W.add_mem (hJ hr) (W.smul_mem _ (hJ hi))
  · apply sup_le
    · intro z hz
      obtain ⟨hr, hi⟩ := (mem_complexifiedLieSubalgebra_iff a z).mp hz
      exact (mem_complexifiedLieSubalgebra_iff b z).mpr ⟨hle hr, hle hi⟩
    · change P ≤ (complexifiedLieSubalgebra b).toSubmodule
      rw [hP]
      apply iSup_le
      intro f z hz
      by_cases hbot : rootSpace aC (f.1 : aC → ℂ) = ⊥
      · rw [hbot, LieSubmodule.bot_toSubmodule, Submodule.mem_bot] at hz
        rw [hz]
        exact zero_mem _
      have hne : f.1 ≠ 0 := by
        intro h
        exact f.property.ne' (by rw [h]; rfl)
      obtain ⟨α, hα⟩ := exists_real_root_of_nonzero_complex_weight a hweight f.1 hbot hne
      have hv : f.1 HC = (α.1 H : ℂ) :=
        (congrFun hα HC).trans
          (complexifiedRootFunctional_one_tmul a (α.1 : a →ₗ[ℝ] ℝ) H HC.property)
      have hpos : 0 < α.1 H := by simpa only [hv, Complex.ofReal_re] using f.property
      change z ∈ rootSpace aC (f.1 : aC → ℂ) at hz
      rw [hα, hweightC] at hz
      apply (mem_complexifiedLieSubalgebra_iff b z).mpr
      have hmem (p : ℂ →ₗ[ℝ] ℝ) : complexificationPart p z ∈ b := by
        change complexificationPart p z ∈ b.toSubmodule
        rw [hb]
        apply (show N ≤ a.toSubmodule ⊔ N from le_sup_right)
        exact Submodule.mem_iSup_of_mem ⟨α, hpos⟩ (complexificationPart_mem_real_rootSpace a hweight α p z hz)
      exact ⟨hmem Complex.reLm, hmem Complex.imLm⟩


private theorem rootSpace_eq_weightSpace_of_isKilling
    {K V : Type*} [Field K] [PerfectField K] [LieRing V] [LieAlgebra K V]
    [FiniteDimensional K V] [IsKilling K V]
    (a : LieSubalgebra K V) [a.IsCartanSubalgebra] [IsTriangularizable K a V] (r : a → K) :
    rootSpace a r = weightSpace V r :=
  le_antisymm
    (fun _ hx ↦ (mem_weightSpace _ _).mpr (IsKilling.lie_eq_smul_of_mem_rootSpace hx))
    (weightSpace_le_genWeightSpace V r)

/-- Regularity of the real direction is preserved by complexification. -/
theorem complexifiedCartanVector_regular_re
    [IsKilling ℝ L] (a : LieSubalgebra ℝ L) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a L]
    (H : a) (hreg : ∀ α : a.root, α.1 H ≠ 0)
    (f : Module.Dual ℂ (complexifiedLieSubalgebra a)) :
    letI : (complexifiedLieSubalgebra a).IsCartanSubalgebra := isCartanSubalgebra_complexifiedLieSubalgebra a
    rootSpace (complexifiedLieSubalgebra a) (f : _ → ℂ) ≠ ⊥ →
      (f (complexifiedCartanVector a H)).re = 0 → f = 0 :=
  complexifiedCartanVector_regular_re_of_rootSpace_eq_weightSpace a
    H hreg (rootSpace_eq_weightSpace_of_isKilling a) f

/-- Complexification preserves the Cartan and positive root decomposition of a split Borel. -/
theorem complexified_borel_eq_cartan_sup_positive
    [IsKilling ℝ L] (a : LieSubalgebra ℝ L) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a L]
    (H : a) (b : LieSubalgebra ℝ L)
    (hb : b.toSubmodule = a.toSubmodule ⊔
      ⨆ α : {α : a.root // 0 < α.1.1 H}, (rootSpace a (α.1.1 : a → ℝ)).toSubmodule) :
    letI : (complexifiedLieSubalgebra a).IsCartanSubalgebra := isCartanSubalgebra_complexifiedLieSubalgebra a
    (complexifiedLieSubalgebra b).toSubmodule = (complexifiedLieSubalgebra a).toSubmodule ⊔
      (positiveRootSubalgebra (complexifiedLieSubalgebra a) (complexifiedCartanVector a H)).toSubmodule := by
  let : IsKilling ℂ (ℂ ⊗[ℝ] L) := isKilling_complexification
  let : (complexifiedLieSubalgebra a).IsCartanSubalgebra :=
    isCartanSubalgebra_complexifiedLieSubalgebra a
  exact complexified_borel_eq_cartan_sup_positive_of_rootSpace_eq_weightSpace a
    (rootSpace_eq_weightSpace_of_isKilling a)
    (rootSpace_eq_weightSpace_of_isKilling (complexifiedLieSubalgebra a)) H b hb

end Langlands.RealCoveringGroups

end
end


section

namespace Langlands.RealCoveringGroups

open LieAlgebra LieModule

/-- Positivity on the Cartan and orthogonality of the positive root spaces
give the dimension bound for the fixed space of the involution. -/
theorem finrank_fixed_add_finrank_cartan_sup_positive_le_of_bilinForm
    {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
    (a : LieSubalgebra ℝ L) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a L]
    (H : a) (τ : L ≃ₗ⁅ℝ⁆ L) (B : LinearMap.BilinForm ℝ L)
    (hs : B.IsSymm) (hpos : ∀ x ≠ 0, 0 < -B (τ x) x)
    (ha : ∀ x : a, 0 ≤ B x x)
    (hpair : ∀ {f g : a → ℝ} {x y : L}, x ∈ rootSpace a f →
      y ∈ rootSpace a g → f + g ≠ 0 → B x y = 0) :
    let n := ⨆ α : {α : a.root // 0 < α.1.1 H}, (rootSpace a (α.1.1 : a → ℝ)).toSubmodule
    Module.finrank ℝ (LinearMap.ker (τ.toLinearMap - LinearMap.id)) +
      Module.finrank ℝ ↥(a.toSubmodule ⊔ n) ≤ Module.finrank ℝ L := by
  dsimp only
  let Pos := {α : a.root // 0 < α.1.1 H}
  let roots (α : Pos) := (rootSpace a (α.1.1 : a → ℝ)).toSubmodule
  let n := ⨆ α, roots α
  let k := LinearMap.ker (τ.toLinearMap - LinearMap.id)
  have hnil (x y : L) (hx : x ∈ n) (hy : y ∈ n) : B x y = 0 := by
    refine Submodule.iSup_induction roots (motive := fun v ↦ B v y = 0) hx ?_ ?_ ?_
    · intro α u hu
      refine Submodule.iSup_induction roots (motive := fun v ↦ B u v = 0) hy ?_ ?_ ?_
      · intro β v hv
        refine hpair hu hv ?_
        intro he
        have heval := congrFun he H
        exact (add_pos α.property β.property).ne' heval
      · simp
      · intro v z hv hz
        rw [map_add, hv, hz, add_zero]
    · simp
    · intro u z hu hz
      rw [map_add, LinearMap.add_apply, hu, hz, add_zero]
  have hortho (x : a) (y : L) (hy : y ∈ n) : B x y = 0 := by
    refine Submodule.iSup_induction roots (motive := fun v ↦ B x v = 0) hy ?_ ?_ ?_
    · intro α v hv
      have hx : (x : L) ∈ rootSpace a (0 : a → ℝ) := by
        rw [rootSpace_zero_eq ℝ L a]
        exact x.property
      refine hpair hx hv ?_
      intro he
      have heval : 0 + (α.1.1 : a → ℝ) H = 0 := congrFun he H
      rw [zero_add] at heval
      exact α.property.ne' heval
    · simp
    · intro u v hu hv
      rw [map_add, hu, hv, add_zero]
  have hnonneg (x : L) (hx : x ∈ a.toSubmodule ⊔ n) : 0 ≤ B x x := by
    obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hx
    have h := ha ⟨u, hu⟩
    simpa only [map_add, LinearMap.add_apply, hortho ⟨u, hu⟩ v hv,
      hs.eq v u,
      hnil v v hv hv, add_zero] using h
  have hd : Disjoint k (a.toSubmodule ⊔ n) := by
    rw [Submodule.disjoint_def]
    intro x hxk hx
    by_contra hne
    have hfix : τ x = x := by simpa [k, sub_eq_zero] using hxk
    have h := hpos x hne
    rw [hfix] at h
    exact (not_lt_of_ge (hnonneg x hx)) (neg_pos.mp h)
  exact Submodule.finrank_add_finrank_le_of_disjoint hd

/-- The Killing form is nonnegative on the sum of a split Cartan and
the root spaces with positive evaluation at a Cartan element.
This sum is disjoint from the fixed space of a Cartan involution. -/
theorem finrank_fixed_add_finrank_cartan_sup_positive_le
    {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
    [LieAlgebra.IsSemisimple ℝ L] [IsKilling ℝ L]
    (a : LieSubalgebra ℝ L) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a L]
    (H : a) (τ : L ≃ₗ⁅ℝ⁆ L) (hτ : IsCartanInvolution τ) :
    let n := ⨆ α : {α : a.root // 0 < α.1.1 H}, (rootSpace a (α.1.1 : a → ℝ)).toSubmodule
    Module.finrank ℝ (LinearMap.ker (τ.toLinearMap - LinearMap.id)) +
      Module.finrank ℝ ↥(a.toSubmodule ⊔ n) ≤ Module.finrank ℝ L := by
  let B := killingForm ℝ L
  refine finrank_fixed_add_finrank_cartan_sup_positive_le_of_bilinForm a H τ B
    ⟨fun x y ↦ traceForm_comm ℝ L L x y⟩ ?_ ?_
    (fun hx hy hfg ↦ killingForm_apply_eq_zero_of_mem_rootSpace_of_add_ne_zero ℝ L a hx hy hfg)
  · intro x hx
    rw [show B (τ x) x = B x (τ x) from traceForm_comm ℝ L L _ _]
    exact hτ.2 x hx
  · intro u
    have he := congrArg (fun F : LinearMap.BilinForm ℝ a ↦ F u u)
      (IsKilling.restrict_killingForm_eq_sum (K := ℝ) (L := L) (H := a))
    change 0 ≤ (B.restrict a.toSubmodule) u u
    rw [he]
    simp only [LinearMap.sum_apply, LinearMap.smulRight_apply]
    exact Finset.sum_nonneg fun α _ ↦ mul_self_nonneg (α u)

end Langlands.RealCoveringGroups

end


section

open LieAlgebra LieModule
open scoped TensorProduct

namespace Langlands.RealCoveringGroups

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1200000 in
/-- If the complexification of a real Borel is conjugate to that of a
standard split Borel, its abelian intersection with its Cartan transform
is negated by the involution and is self-centralizing. -/
theorem negation_and_selfCentralization_of_splitBorelComparison
    {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
    [IsSemisimple ℝ L] [IsKilling ℝ L]
    (τ : L ≃ₗ⁅ℝ⁆ L) (hτ : IsCartanInvolution τ)
    (b : LieSubalgebra ℝ L) [IsLieAbelian ↥(b ⊓ b.comap τ.toLieHom)]
    (a₀ : LieSubalgebra ℝ L) [a₀.IsCartanSubalgebra] [IsTriangularizable ℝ a₀ L]
    (H : a₀) (hreg : ∀ α : a₀.root, α.1 H ≠ 0)
    (b₀ : LieSubalgebra ℝ L)
    (h₀ : b₀.toSubmodule = a₀.toSubmodule ⊔
      ⨆ α : {α : a₀.root // 0 < α.1.1 H}, (rootSpace a₀ (α.1.1 : a₀ → ℝ)).toSubmodule)
    (e : (ℂ ⊗[ℝ] L) ≃ₗ⁅ℂ⁆ (ℂ ⊗[ℝ] L))
    (hB : (complexifiedLieSubalgebra b).toSubmodule =
      (complexifiedLieSubalgebra b₀).toSubmodule.map e.toLinearMap) :
    let a := b ⊓ b.comap τ.toLieHom
    (∀ x ∈ a, τ x = -x) ∧ (∀ x : L, (∀ y : a, ⁅(y : L), x⁆ = 0) → x ∈ a) := by
  let : IsKilling ℂ (ℂ ⊗[ℝ] L) := isKilling_complexification
  let aC := complexifiedLieSubalgebra a₀
  let : aC.IsCartanSubalgebra := isCartanSubalgebra_complexifiedLieSubalgebra a₀
  have hdimB : Module.finrank ℝ b = Module.finrank ℝ b₀ := by
    rw [← finrank_complexifiedLieSubalgebra b, ← finrank_complexifiedLieSubalgebra b₀]
    change Module.finrank ℂ (complexifiedLieSubalgebra b).toSubmodule =
      Module.finrank ℂ (complexifiedLieSubalgebra b₀).toSubmodule
    rw [hB]
    exact LinearEquiv.finrank_map_eq e.toLinearEquiv (complexifiedLieSubalgebra b₀).toSubmodule
  have hdim := finrank_fixed_add_finrank_cartan_sup_positive_le a₀ H τ hτ
  dsimp only at hdim
  rw [← h₀] at hdim
  apply negation_and_selfCentralization_of_complexBorelComparison τ hτ b aC
    (complexifiedCartanVector a₀ H) (complexifiedCartanVector_regular_re a₀ H hreg) e
  · rw [hB, complexified_borel_eq_cartan_sup_positive a₀ H b₀ h₀]
  · rw [hdimB]
    exact hdim

end Langlands.RealCoveringGroups

end

