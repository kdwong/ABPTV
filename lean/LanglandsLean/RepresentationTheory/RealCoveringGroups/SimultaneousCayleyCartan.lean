import LanglandsLean.RepresentationTheory.RealCoveringGroups.ComplexSplitCartan
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SelfCentralizingCompactRoots

/-! # The real Cartan after simultaneous Cayley conjugation -/

noncomputable section

open scoped TensorProduct
open LieAlgebra LieModule

namespace Langlands.RealCoveringGroups

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L] [IsKilling ℝ L]

set_option backward.isDefEq.respectTransparency false in
private theorem sub_sum_coroots_mem_commonRootKernel
    (a : LieSubalgebra ℝ L) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a L]
    (S : Finset a.root) (hS : (↑S : Set a.root).Pairwise (IsKilling.rootSystem a).IsStronglyOrthogonal)
    (v : a) :
    v - (∑ j ∈ S, (j.1 v / 2) • IsKilling.coroot j.1) ∈
      ⨅ j : S, LinearMap.ker (j.1.1 : a →ₗ[ℝ] ℝ) := by
  classical
  apply (Submodule.mem_iInf _).mpr
  rintro ⟨i, hi⟩
  change (i.1 : a →ₗ[ℝ] ℝ) (v - ∑ j ∈ S, (j.1 v / 2) • IsKilling.coroot j.1) = 0
  rw [map_sub, map_sum, Finset.sum_eq_single_of_mem i hi]
  · have hhi : (i.1 : a →ₗ[ℝ] ℝ) (IsKilling.coroot i.1) = 2 :=
      IsKilling.root_apply_coroot (a.isNonZero_coe_root i)
    rw [map_smul, hhi, smul_eq_mul]
    change i.1 v - (i.1 v / 2) * 2 = 0
    ring
  · intro j hj hji
    obtain ⟨hne, hnopp, hadd, hsub⟩ := hS hi hj hji.symm
    have hzero : (i.1 : a →ₗ[ℝ] ℝ) (IsKilling.coroot j.1) = 0 :=
      (IsKilling.rootSystem a).pairing_eq_zero_of_add_notMem_of_sub_notMem hne hnopp hadd hsub
    simp only [map_smul, hzero, smul_zero]

set_option backward.isDefEq.respectTransparency false in
/-- The functionals annihilating the common kernel of a strongly orthogonal
set have coordinates in those roots given by half their coroot evaluations.

Blueprint: unitary_shimura.highest_weight_spectral_comparison
-/
theorem vanishes_commonRootKernel_iff_eq_sum
    (a : LieSubalgebra ℝ L) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a L]
    (S : Finset a.root) (hS : (↑S : Set a.root).Pairwise (IsKilling.rootSystem a).IsStronglyOrthogonal)
    (r : a →ₗ[ℝ] ℝ) :
    (∀ v ∈ (⨅ j : S, LinearMap.ker (j.1.1 : a →ₗ[ℝ] ℝ)), r v = 0) ↔
      r = ∑ j ∈ S, (r (IsKilling.coroot j.1) / 2) • (j.1 : a →ₗ[ℝ] ℝ) := by
  constructor
  · intro h
    ext v
    have hv := h _ (sub_sum_coroots_mem_commonRootKernel a S hS v)
    rw [map_sub, map_sum, sub_eq_zero] at hv
    rw [LinearMap.sum_apply, hv]
    apply Finset.sum_congr rfl
    intro j _
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, Weight.toLinear_apply]
    ring
  · intro hr v hv
    rw [hr, LinearMap.sum_apply]
    apply Finset.sum_eq_zero
    intro j hj
    have h := (Submodule.mem_iInf _).mp hv (⟨j, hj⟩ : S)
    change (j.1 : a →ₗ[ℝ] ℝ) v = 0 at h
    rw [LinearMap.smul_apply, h, smul_zero]

set_option backward.isDefEq.respectTransparency false in
/-- A root in the span of selected roots of twice its squared length
has exactly two nonzero coroot coordinates, each equal to (1) or (-1)
before division by two in the coordinate expansion.

Blueprint: unitary_shimura.highest_weight_spectral_comparison
-/
theorem card_nonzero_coroot_coordinates_of_double_rootLength
    (a : LieSubalgebra ℝ L) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a L]
    (B : (IsKilling.rootSystem a).RootPositiveForm ℤ) (S : Finset a.root) (α : a.root)
    (hLength : ∀ j ∈ S, B.rootLength j = 2 * B.rootLength α)
    (hCoord : (α.1 : a →ₗ[ℝ] ℝ) =
      ∑ j ∈ S, (α.1 (IsKilling.coroot j.1) / 2) • (j.1 : a →ₗ[ℝ] ℝ)) :
    let p (j : a.root) := (IsKilling.rootSystem a).pairingIn ℤ α j
    (∀ j ∈ S, p j ∈ ({-1, 0, 1} : Set ℤ)) ∧ (S.filter fun j ↦ p j ≠ 0).card = 2 := by
  classical
  intro p
  let P := IsKilling.rootSystem a
  have hpos := B.rootLength_pos α
  have hsmall (j : a.root) (hj : j ∈ S) : p j ∈ ({-1, 0, 1} : Set ℤ) := by
    have hnlen : B.rootLength α ≠ B.rootLength j := by
      rw [hLength j hj]
      omega
    have hne : P.root α ≠ P.root j := fun h ↦ hnlen (congrArg B.rootLength (P.root.injective h))
    have hneg : P.root α ≠ -P.root j := by
      intro h
      apply hnlen
      rw [(P.root_eq_neg_iff).mp h, B.rootLength_reflectionPerm_self]
    by_contra hn
    have hlt := B.rootLength_lt_of_pairingIn_notMem hne hneg hn
    rw [hLength j hj] at hlt
    omega
  have hswap (j : a.root) (hj : j ∈ S) : P.pairingIn ℤ j α = 2 * p j := by
    have h := B.pairingIn_mul_eq_pairingIn_mul_swap α j
    change P.pairingIn ℤ j α * B.rootLength α = p j * B.rootLength j at h
    rw [hLength j hj, ← mul_assoc, mul_comm (p j) 2] at h
    exact mul_right_cancel₀ hpos.ne' h
  have hpair (i j : a.root) :
      (i.1 : a →ₗ[ℝ] ℝ) (IsKilling.coroot j.1) = (P.pairingIn ℤ i j : ℝ) :=
    (P.algebraMap_pairingIn ℤ i j).symm
  have hsum : (2 : ℝ) = ∑ j ∈ S, (p j : ℝ) ^ 2 := by
    have he := LinearMap.congr_fun hCoord (IsKilling.coroot α.1)
    rw [LinearMap.sum_apply,
      show (α.1 : a →ₗ[ℝ] ℝ) (IsKilling.coroot α.1) = 2 from
        IsKilling.root_apply_coroot (a.isNonZero_coe_root α)] at he
    refine he.trans (Finset.sum_congr rfl fun j hj ↦ ?_)
    rw [LinearMap.smul_apply, smul_eq_mul,
      show α.1 (IsKilling.coroot j.1) = (p j : ℝ) from hpair α j, hpair j α, hswap j hj]
    push_cast
    ring
  have hsumInt : (2 : ℤ) = ∑ j ∈ S, p j ^ 2 := by exact_mod_cast hsum
  refine ⟨hsmall, ?_⟩
  have hcard : ((S.filter fun j ↦ p j ≠ 0).card : ℤ) = ∑ j ∈ S, p j ^ 2 := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum]
    simp only [Nat.cast_one, Finset.sum_filter]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hm := hsmall j hj
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm
    rcases hm with h | h | h <;> norm_num [h]
  exact_mod_cast hcard.trans hsumInt.symm

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1100000 in
private theorem cayleyCartan_imaginary_root_coordinates
    (a : LieSubalgebra ℝ L) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a L]
    (S : Finset a.root) (hS : (↑S : Set a.root).Pairwise (IsKilling.rootSystem a).IsStronglyOrthogonal)
    (θ : L ≃ₗ⁅ℝ⁆ L) (ha : ∀ v : a, θ (v : L) = -(v : L))
    (c : (ℂ ⊗[ℝ] L) ≃ₗ⁅ℂ⁆ (ℂ ⊗[ℝ] L))
    (hU : ∀ u ∈ (⨅ j : S, LinearMap.ker (j.1.1 : a →ₗ[ℝ] ℝ)),
      c ((1 : ℂ) ⊗ₜ[ℝ] (u : L)) = (1 : ℂ) ⊗ₜ[ℝ] (u : L))
    (hH : ∀ j ∈ S,
      complexificationLieEquiv θ (c ((1 : ℂ) ⊗ₜ[ℝ] ((IsKilling.coroot j.1 : a) : L))) =
        c ((1 : ℂ) ⊗ₜ[ℝ] ((IsKilling.coroot j.1 : a) : L)))
    (hStable : ∀ z ∈ (complexifiedLieSubalgebra a).map c.toLieHom,
      complexificationLieEquiv θ z ∈ (complexifiedLieSubalgebra a).map c.toLieHom) :
    let aC := complexifiedLieSubalgebra a
    letI : aC.IsCartanSubalgebra := isCartanSubalgebra_complexifiedLieSubalgebra a
    let bC := aC.map c.toLieHom
    letI : bC.IsCartanSubalgebra := isCartanSubalgebra_map_lieEquiv aC c
    ∀ β : bC.root, ∃ α : a.root,
      (∀ v : a, ∀ hv : (1 : ℂ) ⊗ₜ[ℝ] (v : L) ∈ aC,
        β.1 (aC.equivMapOfInjective (f := c.toLieHom) c.injective ⟨_, hv⟩) = (α.1 v : ℂ)) ∧
      ((∀ z : bC, ∃ z' : bC, complexificationLieEquiv θ (z : ℂ ⊗[ℝ] L) =
        (z' : ℂ ⊗[ℝ] L) ∧ β.1 z' = β.1 z) ↔
        (α.1 : a →ₗ[ℝ] ℝ) = ∑ j ∈ S, (α.1 (IsKilling.coroot j.1) / 2) • (j.1 : a →ₗ[ℝ] ℝ)) := by
  intro aC bC β
  let haC : aC.IsCartanSubalgebra := isCartanSubalgebra_complexifiedLieSubalgebra a
  let hbC : bC.IsCartanSubalgebra := isCartanSubalgebra_map_lieEquiv aC c
  let hK : IsKilling ℂ (ℂ ⊗[ℝ] L) := isKilling_complexification
  let e := aC.equivMapOfInjective (f := c.toLieHom) c.injective
  let ϑ := complexificationLieEquiv θ
  let θb : bC →ₗ[ℂ] bC :=
    (ϑ.toLinearEquiv.toLinearMap.comp bC.incl.toLinearMap).codRestrict bC.toSubmodule
      (fun z ↦ hStable z z.property)
  let βlin : bC →ₗ[ℂ] ℂ := β.1
  let F : aC →ₗ[ℂ] ℂ := (βlin.comp θb - βlin).comp e.toLinearEquiv.toLinearMap
  let jA : a →ₗ[ℝ] aC := LinearMap.codRestrict (aC.toSubmodule.restrictScalars ℝ)
    ((TensorProduct.mk ℝ ℂ L 1).comp a.incl.toLinearMap) (fun v ↦ ⟨(1 : ℂ) ⊗ₜ[ℝ] v, rfl⟩)
  obtain ⟨α, hα⟩ := exists_real_root_of_cayleyCartan_root a c β
  have hf (z : aC) : F z = βlin (θb (e z)) - βlin (e z) := rfl
  have hEval (v : a) : βlin (e (jA v)) = (α.1 v : ℂ) := hα v (jA v).property
  have huF (u : a) (hu : u ∈ ⨅ j : S, LinearMap.ker (j.1.1 : a →ₗ[ℝ] ℝ)) :
      F (jA u) = -(α.1 u : ℂ) - (α.1 u : ℂ) := by
    have heq : θb (e (jA u)) = -(e (jA u)) := by
      apply Subtype.ext
      change ϑ (c ((1 : ℂ) ⊗ₜ[ℝ] (u : L))) = -c ((1 : ℂ) ⊗ₜ[ℝ] (u : L))
      rw [hU u hu, complexificationLieEquiv_tmul, ha u, TensorProduct.tmul_neg]
    rw [hf, heq, map_neg, hEval]
  have hHF (j : a.root) (hj : j ∈ S) : F (jA (IsKilling.coroot j.1)) = 0 := by
    have heq : θb (e (jA (IsKilling.coroot j.1))) = e (jA (IsKilling.coroot j.1)) :=
      Subtype.ext (hH j hj)
    rw [hf, heq, sub_self]
  refine ⟨α, hα, ?_⟩
  change _ ↔ (α.1 : a →ₗ[ℝ] ℝ) =
    ∑ j ∈ S, ((α.1 : a →ₗ[ℝ] ℝ) (IsKilling.coroot j.1) / 2) • (j.1 : a →ₗ[ℝ] ℝ)
  rw [← vanishes_commonRootKernel_iff_eq_sum a S hS (α.1 : a →ₗ[ℝ] ℝ)]
  constructor
  · intro hImag u hu
    obtain ⟨z, hz, hβ⟩ := hImag (e (jA u))
    have heq : θb (e (jA u)) = z := Subtype.ext hz
    have hzero : F (jA u) = 0 := by rw [hf, heq, show βlin z = βlin (e (jA u)) from hβ, sub_self]
    rw [huF u hu] at hzero
    apply Complex.ofReal_injective
    change (α.1 u : ℂ) = 0
    linear_combination -(1 / 2 : ℂ) * hzero
  · intro hvan
    let P := (F.restrictScalars ℝ).comp jA
    have hP (v : a) : P v = 0 := by
      let d : a.root → a := fun j ↦ (j.1 v / 2) • IsKilling.coroot j.1
      let u := v - ∑ j ∈ S, d j
      have hu := sub_sum_coroots_mem_commonRootKernel a S hS v
      have hu0 : P u = 0 := by
        change F (jA u) = 0
        rw [huF u hu]
        have hαu : α.1 u = 0 := hvan u hu
        rw [hαu]
        simp
      have hd : ∀ j ∈ S, P (d j) = 0 := by
        intro j hj
        change P ((j.1 v / 2) • IsKilling.coroot j.1) = 0
        rw [map_smul, show P (IsKilling.coroot j.1) = 0 from hHF j hj, smul_zero]
      have hv : v = u + ∑ j ∈ S, d j := (sub_add_cancel _ _).symm
      rw [hv, map_add, map_sum, hu0, Finset.sum_eq_zero hd, add_zero]
    have hF : F = 0 := complexifiedLieSubalgebra_linearMap_eq_zero_of_one_tmul a F
      (fun v _ ↦ hP v)
    intro z
    obtain ⟨v, rfl⟩ := e.surjective z
    refine ⟨θb (e v), rfl, sub_eq_zero.mp ?_⟩
    change F v = 0
    rw [hF, LinearMap.zero_apply]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2200000 in
/-- Simultaneous Cayley conjugation at strongly orthogonal real split roots
gives the complexification of a real Cartan. Its real form is the sum of
the common root kernel and the span of the normalized compact generators.
The automorphism fixes the common root kernel pointwise. The latter span
is the fixed part under the Cartan involution. A root of
the new Cartan is imaginary exactly when its real pullback is in the
span of the selected roots, with the displayed coroot coordinates.

Blueprint: unitary_shimura.highest_weight_spectral_comparison
-/
theorem exists_cayley_realCartan_fixes_commonRootKernel
    (a : LieSubalgebra ℝ L) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a L]
    (θ : L ≃ₗ⁅ℝ⁆ L) (ha : ∀ v : a, θ (v : L) = -(v : L))
    (S : Finset a.root) (hS : (↑S : Set a.root).Pairwise (IsKilling.rootSystem a).IsStronglyOrthogonal)
    (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ L)
    (hφ : ∀ j ∈ S, φ j ≠ 0)
    (he : ∀ j ∈ S, φ j sl2E ∈ weightSpace L (j.1 : a → ℝ))
    (hθ : ∀ j ∈ S, ∀ x, φ j (sl2NegativeTranspose x) = θ (φ j x)) :
    let Z (j : a.root) := normalizedRootGenerator (φ j)
    let U₀ : Submodule ℝ a := ⨅ j : S, LinearMap.ker (j.1.1 : a →ₗ[ℝ] ℝ)
    let U := U₀.map a.incl.toLinearMap
    let T := Submodule.span ℝ (Z '' (↑S : Set a.root))
    ∃ (c : (ℂ ⊗[ℝ] L) ≃ₗ⁅ℂ⁆ (ℂ ⊗[ℝ] L)) (b : LieSubalgebra ℝ L),
      b.IsCartanSubalgebra ∧ b.toSubmodule = U ⊔ T ∧
      complexifiedLieSubalgebra b = (complexifiedLieSubalgebra a).map c.toLieHom ∧
      (∀ w ∈ U₀, c ((1 : ℂ) ⊗ₜ[ℝ] (w : L)) = (1 : ℂ) ⊗ₜ[ℝ] (w : L)) ∧
      (∀ j ∈ S, c ((1 : ℂ) ⊗ₜ[ℝ] ((IsKilling.coroot j.1 : a) : L)) = Complex.I ⊗ₜ[ℝ] Z j ∧
        c ((1 : ℂ) ⊗ₜ[ℝ] φ j sl2E) = (1 : ℂ) ⊗ₜ[ℝ] φ j sl2E +
          Complex.I ⊗ₜ[ℝ] ((IsKilling.coroot j.1 : a) : L) + (1 : ℂ) ⊗ₜ[ℝ] φ j sl2F) ∧
      (∀ x ∈ b, θ x ∈ b) ∧ (b ⊓ fixedLieSubalgebra θ).toSubmodule = T ∧
      let aC := complexifiedLieSubalgebra a
      letI : aC.IsCartanSubalgebra := isCartanSubalgebra_complexifiedLieSubalgebra a
      let bC := aC.map c.toLieHom
      letI : bC.IsCartanSubalgebra := isCartanSubalgebra_map_lieEquiv aC c
      ∀ β : bC.root, ∃ α : a.root,
        (∀ v : a, ∀ hv : (1 : ℂ) ⊗ₜ[ℝ] (v : L) ∈ aC,
          β.1 (aC.equivMapOfInjective (f := c.toLieHom) c.injective ⟨_, hv⟩) = (α.1 v : ℂ)) ∧
        ((∀ z : bC, ∃ z' : bC, complexificationLieEquiv θ (z : ℂ ⊗[ℝ] L) =
          (z' : ℂ ⊗[ℝ] L) ∧ β.1 z' = β.1 z) ↔
          (α.1 : a →ₗ[ℝ] ℝ) = ∑ j ∈ S, (α.1 (IsKilling.coroot j.1) / 2) • (j.1 : a →ₗ[ℝ] ℝ)) := by
  classical
  intro Z U₀ U T
  let H (j : a.root) : a := IsKilling.coroot j.1
  let X (j : a.root) : L := φ j sl2E
  let Y (j : a.root) : L := φ j sl2F
  let aC := complexifiedLieSubalgebra a
  let haC : aC.IsCartanSubalgebra := isCartanSubalgebra_complexifiedLieSubalgebra a
  let hK : IsKilling ℂ (ℂ ⊗[ℝ] L) := isKilling_complexification
  let hQ : LieAlgebra ℚ (ℂ ⊗[ℝ] L) :=
    LieAlgebra.RestrictScalars.lieAlgebra ℚ ℂ (ℂ ⊗[ℝ] L)
  let J := TensorProduct.mk ℝ ℂ L 1
  have hX (j : a.root) (hj : j ∈ S) : X j ∈ rootSpace a (j.1 : a → ℝ) :=
    weightSpace_le_genWeightSpace L _ (he j hj)
  have hY (j : a.root) (hj : j ∈ S) : Y j ∈ rootSpace a (-(j.1 : a → ℝ)) :=
    cartan_root_hom_F_mem_rootSpace a θ ha j (φ j) (he j hj) (hθ j hj)
  have hTcomplex (j : a.root) (hj : j ∈ S) :
      IsSl2Triple (J (H j)) (J (X j)) (J (Y j)) ∧
      IsNilpotent (LieAlgebra.ad ℂ (ℂ ⊗[ℝ] L) (J (X j))) ∧
      IsNilpotent (LieAlgebra.ad ℂ (ℂ ⊗[ℝ] L) (J (Y j))) := by
    have hH : φ j sl2H = (H j : L) :=
      cartan_root_hom_H_eq_coroot a θ ha j (φ j) (hφ j hj) (he j hj) (hθ j hj)
    have ht : IsSl2Triple (H j : L) (X j) (Y j) := hH ▸ sl2Hom_imageTriple (φ j) (hφ j hj)
    obtain ⟨β, _, hx, hy, hcoroot, htC⟩ :=
      exists_complexified_root_of_sl2Triple a j (X j) (Y j) (hX j hj) (hY j hj) ht
    have hβ : (β.1 : aC → ℂ) ≠ 0 := aC.isNonZero_coe_root β
    rw [hcoroot] at htC
    exact ⟨htC, LieAlgebra.isNilpotent_ad_of_mem_rootSpace aC hβ hx,
      LieAlgebra.isNilpotent_ad_of_mem_rootSpace aC (neg_ne_zero.mpr hβ) hy⟩
  have hcomm (i : a.root) (hi : i ∈ S) (j : a.root) (hj : j ∈ S) (hij : i ≠ j) :
      ⁅J (X i), J (X j)⁆ = 0 ∧ ⁅J (X i), J (Y j)⁆ = 0 ∧
        ⁅J (Y i), J (X j)⁆ = 0 ∧ ⁅J (Y i), J (Y j)⁆ = 0 := by
    obtain ⟨hxx, hxy, hyx, hyy⟩ := lie_eq_zero_of_stronglyOrthogonal_rootSpaces a i j
      (hS hi hj hij) (hX i hi) (hY i hi) (hX j hj) (hY j hj)
    change ⁅(1 : ℂ) ⊗ₜ[ℝ] X i, (1 : ℂ) ⊗ₜ[ℝ] X j⁆ = 0 ∧
      ⁅(1 : ℂ) ⊗ₜ[ℝ] X i, (1 : ℂ) ⊗ₜ[ℝ] Y j⁆ = 0 ∧
      ⁅(1 : ℂ) ⊗ₜ[ℝ] Y i, (1 : ℂ) ⊗ₜ[ℝ] X j⁆ = 0 ∧
      ⁅(1 : ℂ) ⊗ₜ[ℝ] Y i, (1 : ℂ) ⊗ₜ[ℝ] Y j⁆ = 0
    simp only [LieAlgebra.ExtendScalars.bracket_tmul, hxx, hxy, hyx, hyy,
      TensorProduct.tmul_zero, and_self]
  obtain ⟨c, hc, hcfix⟩ := exists_lieEquiv_cayley_of_commuting_sl2Triples S
    (fun j ↦ J (H j)) (fun j ↦ J (X j)) (fun j ↦ J (Y j))
    (fun j hj ↦ (hTcomplex j hj).1) (fun j hj ↦ (hTcomplex j hj).2.1)
    (fun j hj ↦ (hTcomplex j hj).2.2) hcomm
  have hcH (j : a.root) (hj : j ∈ S) :
      c (J (H j)) = Complex.I ⊗ₜ[ℝ] Z j := by
    rw [(hc j hj).1]
    change Complex.I • ((1 : ℂ) ⊗ₜ[ℝ] X j - (1 : ℂ) ⊗ₜ[ℝ] Y j) =
      Complex.I ⊗ₜ[ℝ] Z j
    rw [show Z j = X j - Y j from normalizedRootGenerator_eq (φ j)]
    rw [← TensorProduct.tmul_sub, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  have hcU₀ (u : a) (hu : u ∈ U₀) : c (J u) = J u := by
    apply hcfix
    intro j hj
    have hα := (Submodule.mem_iInf _).mp hu (⟨j, hj⟩ : S)
    change j.1 u = 0 at hα
    have hxu : ⁅(u : L), X j⁆ = j.1 u • X j :=
      IsKilling.lie_eq_smul_of_mem_rootSpace (hX j hj) u
    have hyu : ⁅(u : L), Y j⁆ = (-j.1 u) • Y j :=
      IsKilling.lie_eq_smul_of_mem_rootSpace (hY j hj) u
    change ⁅(1 : ℂ) ⊗ₜ[ℝ] X j, (1 : ℂ) ⊗ₜ[ℝ] (u : L)⁆ = 0 ∧
      ⁅(1 : ℂ) ⊗ₜ[ℝ] Y j, (1 : ℂ) ⊗ₜ[ℝ] (u : L)⁆ = 0
    simp only [LieAlgebra.ExtendScalars.bracket_tmul, ← lie_skew (X j) (u : L),
      ← lie_skew (Y j) (u : L), hxu, hyu, hα, neg_zero, zero_smul, TensorProduct.tmul_zero,
      and_self]
  let W := U ⊔ T
  let bC := aC.map c.toLieHom
  let hbC : bC.IsCartanSubalgebra := isCartanSubalgebra_map_lieEquiv aC c
  have hjA (v : a) : J v ∈ aC := ⟨(1 : ℂ) ⊗ₜ[ℝ] v, rfl⟩
  have hjB (v : a) : c (J v) ∈ bC := ⟨J v, hjA v, rfl⟩
  have hZ (j : a.root) (hj : j ∈ S) : Z j ∈ T := Submodule.subset_span ⟨j, hj, rfl⟩
  have hUB (x : L) (hx : x ∈ U) : J x ∈ bC := by
    obtain ⟨v, hv, rfl⟩ := Submodule.mem_map.mp hx
    exact hcU₀ v hv ▸ hjB v
  have hTB : T ≤ (bC.toSubmodule.restrictScalars ℝ).comap J := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j, hj, rfl⟩
    change (1 : ℂ) ⊗ₜ[ℝ] Z j ∈ bC
    have h := bC.smul_mem (-Complex.I) (hcH j hj ▸ hjB (H j))
    rwa [TensorProduct.smul_tmul', smul_eq_mul, neg_mul, Complex.I_mul_I, neg_neg] at h
  have hCA (v : a) : c (J v) ∈ W.baseChange ℂ := by
    let d : a.root → a := fun j ↦ (j.1 v / 2) • H j
    let u : a := v - ∑ j ∈ S, d j
    have hu : u ∈ U₀ := sub_sum_coroots_mem_commonRootKernel a S hS v
    let f := (c.toLinearEquiv.toLinearMap.restrictScalars ℝ).comp (J.comp a.incl.toLinearMap)
    have hv : v = u + ∑ j ∈ S, d j := (sub_add_cancel _ _).symm
    change f v ∈ W.baseChange ℂ
    rw [hv, map_add, map_sum]
    refine Submodule.add_mem _ ?_ (Submodule.sum_mem _ fun j hj ↦ ?_)
    · change c (J u) ∈ W.baseChange ℂ
      rw [hcU₀ u hu]
      exact Submodule.tmul_mem_baseChange_of_mem 1
        ((show U ≤ W from le_sup_left) (Submodule.mem_map_of_mem hu))
    · change f ((j.1 v / 2) • H j) ∈ W.baseChange ℂ
      rw [map_smul]
      change (j.1 v / 2) • c (J (H j)) ∈ W.baseChange ℂ
      rw [hcH j hj]
      exact ((W.baseChange ℂ).restrictScalars ℝ).smul_mem _
        (Submodule.tmul_mem_baseChange_of_mem Complex.I ((show T ≤ W from le_sup_right) (hZ j hj)))
  have hWC : bC.toSubmodule = W.baseChange ℂ := by
    apply le_antisymm
    · change aC.toSubmodule.map c.toLinearEquiv.toLinearMap ≤ W.baseChange ℂ
      rw [show aC.toSubmodule = a.toSubmodule.baseChange ℂ from rfl,
        Submodule.baseChange_eq_span, Submodule.map_span]
      apply Submodule.span_le.mpr
      rintro _ ⟨z, hz, rfl⟩
      obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hz
      exact hCA ⟨x, hx⟩
    · rw [Submodule.baseChange_eq_span]
      apply Submodule.span_le.mpr
      intro z hz
      obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hz
      obtain ⟨u, hu, t, ht, rfl⟩ := Submodule.mem_sup.mp hx
      change J (u + t) ∈ bC
      rw [map_add]
      exact bC.add_mem (hUB u hu) (hTB ht)
  obtain ⟨b, hb, hbComplex, hbCartan⟩ := exists_realCartan_of_complexifiedSubmodule bC W hWC
  have hUneg (u : L) (hu : u ∈ U) : θ u = -u := by
    obtain ⟨v, _, rfl⟩ := Submodule.mem_map.mp hu
    exact ha v
  have hTFix : T ≤ (fixedLieSubalgebra θ).toSubmodule := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j, hj, rfl⟩
    exact (mem_fixedLieSubalgebra θ _).mpr (by
      simpa only [sl2NegativeTranspose_compactGenerator, normalizedRootGenerator, Z] using
        (hθ j hj sl2CompactGenerator).symm)
  have hbStable (x : L) (hx : x ∈ b) : θ x ∈ b := by
    change x ∈ b.toSubmodule at hx
    rw [hb] at hx
    obtain ⟨u, hu, t, ht, rfl⟩ := Submodule.mem_sup.mp hx
    change θ (u + t) ∈ b.toSubmodule
    rw [hb, map_add, hUneg u hu, (mem_fixedLieSubalgebra θ t).mp (hTFix ht)]
    exact Submodule.mem_sup.mpr ⟨-u, U.neg_mem hu, t, ht, rfl⟩
  have hbFix : (b ⊓ fixedLieSubalgebra θ).toSubmodule = T := by
    apply le_antisymm
    · intro x hx
      change x ∈ b.toSubmodule ∧ x ∈ fixedLieSubalgebra θ at hx
      obtain ⟨hx, hfix⟩ := hx
      rw [hb] at hx
      obtain ⟨u, hu, t, ht, rfl⟩ := Submodule.mem_sup.mp hx
      have hf := (mem_fixedLieSubalgebra θ _).mp hfix
      rw [map_add, hUneg u hu, (mem_fixedLieSubalgebra θ t).mp (hTFix ht), add_right_cancel_iff] at hf
      have hu0 : u = 0 := by
        have hs : (2 : ℝ) • u = 0 := by
          rw [two_smul]
          exact (congrArg (· + u) hf).symm.trans (neg_add_cancel u)
        exact (smul_eq_zero.mp hs).resolve_left (by norm_num)
      simpa only [hu0, zero_add] using ht
    · intro x hx
      change x ∈ b.toSubmodule ∧ x ∈ fixedLieSubalgebra θ
      exact ⟨hb.symm ▸ (show T ≤ W from le_sup_right) hx, hTFix hx⟩
  refine ⟨c, b, hbCartan, hb, hbComplex, hcU₀, ?_, hbStable, hbFix, ?_⟩
  · intro j hj
    refine ⟨hcH j hj, ?_⟩
    change c (J (X j)) = _
    rw [(hc j hj).2]
    change (1 : ℂ) ⊗ₜ[ℝ] X j + Complex.I • ((1 : ℂ) ⊗ₜ[ℝ] (H j : L)) +
      (1 : ℂ) ⊗ₜ[ℝ] Y j = _
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  · apply cayleyCartan_imaginary_root_coordinates a S hS θ ha c hcU₀
    · intro j hj
      change complexificationLieEquiv θ (c (J (H j))) = c (J (H j))
      rw [hcH j hj, complexificationLieEquiv_tmul,
        (mem_fixedLieSubalgebra θ _).mp (hTFix (hZ j hj))]
    · intro z hz
      change z ∈ bC at hz
      change complexificationLieEquiv θ z ∈ bC
      rw [← hbComplex] at hz ⊢
      exact complexificationLieEquiv_mem_complexifiedLieSubalgebra b θ hbStable hz

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2200000 in
/-- Simultaneous Cayley conjugation at strongly orthogonal real split roots
gives the complexification of a real Cartan. Its real form is the sum of
the common root kernel and the span of the normalized compact generators.
The latter span is the fixed part under the Cartan involution. A root of
the new Cartan is imaginary exactly when its real pullback is in the
span of the selected roots, with the displayed coroot coordinates.

Blueprint: unitary_shimura.highest_weight_spectral_comparison
-/
theorem exists_cayley_realCartan_with_imaginary_root_coordinates
    (a : LieSubalgebra ℝ L) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a L]
    (θ : L ≃ₗ⁅ℝ⁆ L) (ha : ∀ v : a, θ (v : L) = -(v : L))
    (S : Finset a.root) (hS : (↑S : Set a.root).Pairwise (IsKilling.rootSystem a).IsStronglyOrthogonal)
    (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ L)
    (hφ : ∀ j ∈ S, φ j ≠ 0)
    (he : ∀ j ∈ S, φ j sl2E ∈ weightSpace L (j.1 : a → ℝ))
    (hθ : ∀ j ∈ S, ∀ x, φ j (sl2NegativeTranspose x) = θ (φ j x)) :
    let Z (j : a.root) := normalizedRootGenerator (φ j)
    let U₀ : Submodule ℝ a := ⨅ j : S, LinearMap.ker (j.1.1 : a →ₗ[ℝ] ℝ)
    let U := U₀.map a.incl.toLinearMap
    let T := Submodule.span ℝ (Z '' (↑S : Set a.root))
    ∃ (c : (ℂ ⊗[ℝ] L) ≃ₗ⁅ℂ⁆ (ℂ ⊗[ℝ] L)) (b : LieSubalgebra ℝ L),
      b.IsCartanSubalgebra ∧ b.toSubmodule = U ⊔ T ∧
      complexifiedLieSubalgebra b = (complexifiedLieSubalgebra a).map c.toLieHom ∧
      (∀ j ∈ S, c ((1 : ℂ) ⊗ₜ[ℝ] ((IsKilling.coroot j.1 : a) : L)) = Complex.I ⊗ₜ[ℝ] Z j ∧
        c ((1 : ℂ) ⊗ₜ[ℝ] φ j sl2E) = (1 : ℂ) ⊗ₜ[ℝ] φ j sl2E +
          Complex.I ⊗ₜ[ℝ] ((IsKilling.coroot j.1 : a) : L) + (1 : ℂ) ⊗ₜ[ℝ] φ j sl2F) ∧
      (∀ x ∈ b, θ x ∈ b) ∧ (b ⊓ fixedLieSubalgebra θ).toSubmodule = T ∧
      let aC := complexifiedLieSubalgebra a
      letI : aC.IsCartanSubalgebra := isCartanSubalgebra_complexifiedLieSubalgebra a
      let bC := aC.map c.toLieHom
      letI : bC.IsCartanSubalgebra := isCartanSubalgebra_map_lieEquiv aC c
      ∀ β : bC.root, ∃ α : a.root,
        (∀ v : a, ∀ hv : (1 : ℂ) ⊗ₜ[ℝ] (v : L) ∈ aC,
          β.1 (aC.equivMapOfInjective (f := c.toLieHom) c.injective ⟨_, hv⟩) = (α.1 v : ℂ)) ∧
        ((∀ z : bC, ∃ z' : bC, complexificationLieEquiv θ (z : ℂ ⊗[ℝ] L) =
          (z' : ℂ ⊗[ℝ] L) ∧ β.1 z' = β.1 z) ↔
          (α.1 : a →ₗ[ℝ] ℝ) = ∑ j ∈ S, (α.1 (IsKilling.coroot j.1) / 2) • (j.1 : a →ₗ[ℝ] ℝ))  := by
  intro Z U₀ U T
  obtain ⟨c, b, hb, hsum, hC, _, hc, hstable, hfix, hcoords⟩ :=
    exists_cayley_realCartan_fixes_commonRootKernel a θ ha S hS φ hφ he hθ
  exact ⟨c, b, hb, hsum, hC, hc, hstable, hfix, hcoords⟩

/-- Simultaneous Cayley conjugation at strongly orthogonal real split roots
gives the complexification of a real Cartan. Its real form is the sum of
the common root kernel and the span of the normalized compact generators.
The latter span is the fixed part under the Cartan involution.

Blueprint: unitary_shimura.highest_weight_spectral_comparison
-/
theorem exists_cayley_realCartan_of_stronglyOrthogonal
    (a : LieSubalgebra ℝ L) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a L]
    (θ : L ≃ₗ⁅ℝ⁆ L) (ha : ∀ v : a, θ (v : L) = -(v : L))
    (S : Finset a.root) (hS : (↑S : Set a.root).Pairwise (IsKilling.rootSystem a).IsStronglyOrthogonal)
    (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ L)
    (hφ : ∀ j ∈ S, φ j ≠ 0)
    (he : ∀ j ∈ S, φ j sl2E ∈ weightSpace L (j.1 : a → ℝ))
    (hθ : ∀ j ∈ S, ∀ x, φ j (sl2NegativeTranspose x) = θ (φ j x)) :
    let Z (j : a.root) := normalizedRootGenerator (φ j)
    let U₀ : Submodule ℝ a := ⨅ j : S, LinearMap.ker (j.1.1 : a →ₗ[ℝ] ℝ)
    let U := U₀.map a.incl.toLinearMap
    let T := Submodule.span ℝ (Z '' (↑S : Set a.root))
    ∃ (c : (ℂ ⊗[ℝ] L) ≃ₗ⁅ℂ⁆ (ℂ ⊗[ℝ] L)) (b : LieSubalgebra ℝ L),
      b.IsCartanSubalgebra ∧ b.toSubmodule = U ⊔ T ∧
      complexifiedLieSubalgebra b = (complexifiedLieSubalgebra a).map c.toLieHom ∧
      (∀ j ∈ S, c ((1 : ℂ) ⊗ₜ[ℝ] ((IsKilling.coroot j.1 : a) : L)) = Complex.I ⊗ₜ[ℝ] Z j ∧
        c ((1 : ℂ) ⊗ₜ[ℝ] φ j sl2E) = (1 : ℂ) ⊗ₜ[ℝ] φ j sl2E +
          Complex.I ⊗ₜ[ℝ] ((IsKilling.coroot j.1 : a) : L) + (1 : ℂ) ⊗ₜ[ℝ] φ j sl2F) ∧
      (∀ x ∈ b, θ x ∈ b) ∧ (b ⊓ fixedLieSubalgebra θ).toSubmodule = T := by
  obtain ⟨c, b, hb, hsum, hC, hc, hstable, hfix, _⟩ :=
    exists_cayley_realCartan_with_imaginary_root_coordinates a θ ha S hS φ hφ he hθ
  exact ⟨c, b, hb, hsum, hC, hc, hstable, hfix⟩

set_option backward.isDefEq.respectTransparency false in
private theorem fundamentalCartan_of_selfCentralizing_root_family
    (a : LieSubalgebra ℝ L) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a L]
    (θ : L ≃ₗ⁅ℝ⁆ L) (ha : ∀ v : a, θ (v : L) = -(v : L))
    (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ L)
    (hφ : ∀ j, φ j ≠ 0)
    (he : ∀ j : a.root, φ j sl2E ∈ weightSpace L (j.1 : a → ℝ))
    (hθ : ∀ j x, φ j (sl2NegativeTranspose x) = θ (φ j x))
    (S : Finset a.root) (hS : (↑S : Set a.root).Pairwise (IsKilling.rootSystem a).IsStronglyOrthogonal)
    (hcent : ∀ X : fixedLieSubalgebra θ,
      (∀ j ∈ S, ⁅normalizedRootGenerator (φ j), (X : L)⁆ = 0) →
        (X : L) ∈ Submodule.span ℝ ((fun j ↦ normalizedRootGenerator (φ j)) '' (↑S : Set a.root))) :
    let aC := complexifiedLieSubalgebra a
    letI : aC.IsCartanSubalgebra := isCartanSubalgebra_complexifiedLieSubalgebra a
    letI : IsKilling ℂ (ℂ ⊗[ℝ] L) := isKilling_complexification
    let Z (j : a.root) := normalizedRootGenerator (φ j)
    ∃ (c : (ℂ ⊗[ℝ] L) ≃ₗ⁅ℂ⁆ (ℂ ⊗[ℝ] L)) (b : LieSubalgebra ℝ L),
      b.IsCartanSubalgebra ∧ (∀ x ∈ b, θ x ∈ b) ∧
      complexifiedLieSubalgebra b = aC.map c.toLieHom ∧
      (b ⊓ fixedLieSubalgebra θ).toSubmodule = Submodule.span ℝ (Z '' (↑S : Set a.root)) ∧
      (∀ x : fixedLieSubalgebra θ,
        (∀ y ∈ b ⊓ fixedLieSubalgebra θ, ⁅(x : L), y⁆ = 0) ↔ (x : L) ∈ b) ∧
      let bC := aC.map c.toLieHom
      letI : bC.IsCartanSubalgebra := isCartanSubalgebra_map_lieEquiv aC c
      ∀ j ∈ S, ∃ β : bC.root,
        (∀ v : a, ∀ hv : (1 : ℂ) ⊗ₜ[ℝ] (v : L) ∈ aC,
          β.1 (aC.equivMapOfInjective (f := c.toLieHom) c.injective ⟨_, hv⟩) = (j.1 v : ℂ)) ∧
        ((IsKilling.coroot β.1 : bC) : ℂ ⊗[ℝ] L) = Complex.I ⊗ₜ[ℝ] Z j ∧
        (∀ z : bC, ∃ z' : bC, complexificationLieEquiv θ (z : ℂ ⊗[ℝ] L) =
          (z' : ℂ ⊗[ℝ] L) ∧ β.1 z' = β.1 z) ∧
        (∀ z ∈ rootSpace bC (β.1 : bC → ℂ), complexificationLieEquiv θ z = -z) := by
  intro aC Z
  let haC : aC.IsCartanSubalgebra := isCartanSubalgebra_complexifiedLieSubalgebra a
  let hK : IsKilling ℂ (ℂ ⊗[ℝ] L) := isKilling_complexification
  obtain ⟨c, b, hb, _, hC, hc, hstable, hfix⟩ := exists_cayley_realCartan_of_stronglyOrthogonal
    a θ ha S hS φ (fun j _ ↦ hφ j) (fun j _ ↦ he j) (fun j _ ↦ hθ j)
  let : b.IsCartanSubalgebra := hb
  refine ⟨c, b, hb, hstable, hC, hfix, fun x ↦ ?_, ?_⟩
  · let T := Submodule.span ℝ (Z '' (↑S : Set a.root))
    change (∀ y ∈ (b ⊓ fixedLieSubalgebra θ).toSubmodule, ⁅(x : L), y⁆ = 0) ↔ (x : L) ∈ b
    constructor
    · intro hx
      have hxT : (x : L) ∈ T := hcent x (fun j hj ↦ by
        have hjT : Z j ∈ T := Submodule.subset_span ⟨j, hj, rfl⟩
        rw [← lie_skew, hx _ (hfix.symm ▸ hjT), neg_zero])
      have hxB : (x : L) ∈ (b ⊓ fixedLieSubalgebra θ).toSubmodule := hfix.symm ▸ hxT
      exact (show (x : L) ∈ b ∧ (x : L) ∈ fixedLieSubalgebra θ from hxB).1
    · intro hx y hy
      have hyB : y ∈ b := (show y ∈ b ∧ y ∈ fixedLieSubalgebra θ from hy).1
      exact congrArg Subtype.val (trivial_lie_zero b b ⟨_, hx⟩ ⟨_, hyB⟩)
  · intro bC j hj
    let hbC : bC.IsCartanSubalgebra := isCartanSubalgebra_map_lieEquiv aC c
    let H : a := IsKilling.coroot j.1
    let X := φ j sl2E
    let Y := φ j sl2F
    have hX : X ∈ rootSpace a (j.1 : a → ℝ) := weightSpace_le_genWeightSpace L _ (he j)
    have hY : Y ∈ rootSpace a (-(j.1 : a → ℝ)) :=
      cartan_root_hom_F_mem_rootSpace a θ ha j (φ j) (he j) (hθ j)
    have hH : φ j sl2H = (H : L) :=
      cartan_root_hom_H_eq_coroot a θ ha j (φ j) (hφ j) (he j) (hθ j)
    have ht : IsSl2Triple (H : L) X Y := hH ▸ sl2Hom_imageTriple (φ j) (hφ j)
    obtain ⟨α, hα, hx, hy, hcor, htC⟩ := exists_complexified_root_of_sl2Triple a j X Y hX hY ht
    obtain ⟨β, hβ, hcor', hx'⟩ := exists_transported_root_of_sl2Triple aC α _ _ hx hy htC c
    let e := complexificationLieEquiv θ
    have hStable (z : bC) : e (z : ℂ ⊗[ℝ] L) ∈ bC := by
      change e (z : ℂ ⊗[ℝ] L) ∈ aC.map c.toLieHom
      rw [← hC]
      exact complexificationLieEquiv_mem_complexifiedLieSubalgebra b θ hstable
        (by rw [hC]; exact z.property)
    have hθX : θ X = -Y := by simpa only [X, Y, sl2NegativeTranspose_E, map_neg] using
      (hθ j sl2E).symm
    have hθY : θ Y = -X := by simpa only [X, Y, sl2NegativeTranspose_F, map_neg] using
      (hθ j sl2F).symm
    have hθX' : e (c ((1 : ℂ) ⊗ₜ[ℝ] X)) = -c ((1 : ℂ) ⊗ₜ[ℝ] X) := by
      change e (c ((1 : ℂ) ⊗ₜ[ℝ] φ j sl2E)) = -c ((1 : ℂ) ⊗ₜ[ℝ] φ j sl2E)
      rw [(hc j hj).2]
      change e ((1 : ℂ) ⊗ₜ[ℝ] X + Complex.I ⊗ₜ[ℝ] (H : L) + (1 : ℂ) ⊗ₜ[ℝ] Y) = _
      simp only [e, map_add, complexificationLieEquiv_tmul, hθX, hθY, ha H, TensorProduct.tmul_neg]
      abel
    have hxne : c ((1 : ℂ) ⊗ₜ[ℝ] X) ≠ 0 :=
      fun h ↦ htC.e_ne_zero (c.injective (h.trans c.map_zero.symm))
    obtain ⟨hImag, hNC⟩ := root_isImaginary_and_noncompact_of_neg_eigenvector
      bC β _ hx' hxne e hStable hθX'
    exact ⟨β, fun v hv ↦ (hβ ⟨_, hv⟩).trans (hα v hv),
      hcor'.trans ((congrArg c hcor).trans (hc j hj).1), hImag, hNC⟩

set_option backward.isDefEq.respectTransparency false in
/-- A strongly orthogonal family can be chosen so that the simultaneous
Cayley transform gives a real Cartan whose fixed part is maximal abelian
in the fixed Lie algebra. The imaginary multiples of the selected
generators are the coroots of the transported noncompact imaginary roots.

Blueprint: unitary_shimura.highest_weight_spectral_comparison
-/
theorem exists_fundamentalCartan_of_normalized_split_roots
    (a : LieSubalgebra ℝ L) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a L]
    (θ : L ≃ₗ⁅ℝ⁆ L) (ha : ∀ v : a, θ (v : L) = -(v : L))
    (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ L)
    (hφ : ∀ j, φ j ≠ 0)
    (he : ∀ j : a.root, φ j sl2E ∈ weightSpace L (j.1 : a → ℝ))
    (hθ : ∀ j x, φ j (sl2NegativeTranspose x) = θ (φ j x)) :
    let aC := complexifiedLieSubalgebra a
    letI : aC.IsCartanSubalgebra := isCartanSubalgebra_complexifiedLieSubalgebra a
    letI : IsKilling ℂ (ℂ ⊗[ℝ] L) := isKilling_complexification
    let Z (j : a.root) := normalizedRootGenerator (φ j)
    ∃ (S : Finset a.root) (c : (ℂ ⊗[ℝ] L) ≃ₗ⁅ℂ⁆ (ℂ ⊗[ℝ] L)) (b : LieSubalgebra ℝ L),
      (↑S : Set a.root).Pairwise (IsKilling.rootSystem a).IsStronglyOrthogonal ∧
      b.IsCartanSubalgebra ∧ (∀ x ∈ b, θ x ∈ b) ∧
      complexifiedLieSubalgebra b = aC.map c.toLieHom ∧
      (b ⊓ fixedLieSubalgebra θ).toSubmodule = Submodule.span ℝ (Z '' (↑S : Set a.root)) ∧
      (∀ x : fixedLieSubalgebra θ,
        (∀ y ∈ b ⊓ fixedLieSubalgebra θ, ⁅(x : L), y⁆ = 0) ↔ (x : L) ∈ b) ∧
      let bC := aC.map c.toLieHom
      letI : bC.IsCartanSubalgebra := isCartanSubalgebra_map_lieEquiv aC c
      ∀ j ∈ S, ∃ β : bC.root,
        (∀ v : a, ∀ hv : (1 : ℂ) ⊗ₜ[ℝ] (v : L) ∈ aC,
          β.1 (aC.equivMapOfInjective (f := c.toLieHom) c.injective ⟨_, hv⟩) = (j.1 v : ℂ)) ∧
        ((IsKilling.coroot β.1 : bC) : ℂ ⊗[ℝ] L) = Complex.I ⊗ₜ[ℝ] Z j ∧
        (∀ z : bC, ∃ z' : bC, complexificationLieEquiv θ (z : ℂ ⊗[ℝ] L) =
          (z' : ℂ ⊗[ℝ] L) ∧ β.1 z' = β.1 z) ∧
        (∀ z ∈ rootSpace bC (β.1 : bC → ℂ), complexificationLieEquiv θ z = -z) := by
  obtain ⟨S, hS, hcent⟩ := exists_selfCentralizing_span_of_stronglyOrthogonal_roots a θ ha φ hφ he hθ
  obtain ⟨c, b, hb, hstable, hC, hfix, hcentral, hroots⟩ :=
    fundamentalCartan_of_selfCentralizing_root_family a θ ha φ hφ he hθ S hS
      (fun x ↦ (hcent x).mp)
  exact ⟨S, c, b, hS, hb, hstable, hC, hfix, hcentral, hroots⟩

set_option backward.isDefEq.respectTransparency false in
/-- A split root of maximal squared length can be prescribed in the
strongly orthogonal family defining a fundamental Cartan. Its transported
root is noncompact imaginary, has maximal squared length, and has coroot
equal to the imaginary multiple of the prescribed compact generator.

Blueprint: unitary_shimura.highest_weight_spectral_comparison
-/
theorem exists_fundamentalCartan_with_prescribed_maximal_root
    (a : LieSubalgebra ℝ L) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a L]
    (θ : L ≃ₗ⁅ℝ⁆ L) (ha : ∀ v : a, θ (v : L) = -(v : L))
    (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ L)
    (hφ : ∀ j, φ j ≠ 0)
    (he : ∀ j : a.root, φ j sl2E ∈ weightSpace L (j.1 : a → ℝ))
    (hθ : ∀ j x, φ j (sl2NegativeTranspose x) = θ (φ j x))
    (i : a.root) (hmax : ∀ j, ((IsKilling.rootSystem a).posRootForm ℤ).rootLength j ≤
      ((IsKilling.rootSystem a).posRootForm ℤ).rootLength i) :
    let aC := complexifiedLieSubalgebra a
    letI : aC.IsCartanSubalgebra := isCartanSubalgebra_complexifiedLieSubalgebra a
    letI : IsKilling ℂ (ℂ ⊗[ℝ] L) := isKilling_complexification
    ∃ (c : (ℂ ⊗[ℝ] L) ≃ₗ⁅ℂ⁆ (ℂ ⊗[ℝ] L)) (b : LieSubalgebra ℝ L),
      b.IsCartanSubalgebra ∧ (∀ x ∈ b, θ x ∈ b) ∧
      complexifiedLieSubalgebra b = aC.map c.toLieHom ∧
      (∀ x : fixedLieSubalgebra θ,
        (∀ y ∈ b ⊓ fixedLieSubalgebra θ, ⁅(x : L), y⁆ = 0) ↔ (x : L) ∈ b) ∧
      let bC := aC.map c.toLieHom
      letI : bC.IsCartanSubalgebra := isCartanSubalgebra_map_lieEquiv aC c
      ∃ β : bC.root,
        (∀ v : a, ∀ hv : (1 : ℂ) ⊗ₜ[ℝ] (v : L) ∈ aC,
          β.1 (aC.equivMapOfInjective (f := c.toLieHom) c.injective ⟨_, hv⟩) = (i.1 v : ℂ)) ∧
        ((IsKilling.coroot β.1 : bC) : ℂ ⊗[ℝ] L) = Complex.I ⊗ₜ[ℝ] normalizedRootGenerator (φ i) ∧
        (∀ z : bC, ∃ z' : bC, complexificationLieEquiv θ (z : ℂ ⊗[ℝ] L) =
          (z' : ℂ ⊗[ℝ] L) ∧ β.1 z' = β.1 z) ∧
        (∀ z ∈ rootSpace bC (β.1 : bC → ℂ), complexificationLieEquiv θ z = -z) ∧
        ∀ δ : bC.root, ((IsKilling.rootSystem bC).posRootForm ℤ).rootLength δ ≤
          ((IsKilling.rootSystem bC).posRootForm ℤ).rootLength β := by
  intro aC
  let hCartan : aC.IsCartanSubalgebra := isCartanSubalgebra_complexifiedLieSubalgebra a
  let hK : IsKilling ℂ (ℂ ⊗[ℝ] L) := isKilling_complexification
  let : HasCentralRadical ℝ L :=
    hasCentralRadical_of_radical_le ℝ _ (by rw [radical_eq_bot]; exact bot_le)
  let U : AddSubgroup (Module.Dual ℝ a) := ⊤
  obtain ⟨S, hi, _, hS, hcent⟩ :=
    exists_stronglyOrthogonal_centralizer_containing_maximal a
      ((IsKilling.rootSystem a).posRootForm ℤ) U i (by simp [U])
      (fun j _ ↦ hmax j) θ ha φ hφ he hθ
  have hspan : compactRootSpanInAddSubgroup a φ U = (fixedLieSubalgebra θ).toSubmodule := by
    change Submodule.span ℝ ((fun j ↦ normalizedRootGenerator (φ j)) ''
      {j : a.root | (IsKilling.rootSystem a).root j ∈ U}) = _
    rw [show {j : a.root | (IsKilling.rootSystem a).root j ∈ U} = Set.univ by simp [U],
      Set.image_univ]
    exact span_normalizedRootGenerators_eq_fixed a θ ha φ hφ he hθ
  obtain ⟨c, b, hb, hstable, hC, _, hcentral, hroots⟩ :=
    fundamentalCartan_of_selfCentralizing_root_family a θ ha φ hφ he hθ S hS
      (fun x ↦ hcent x (hspan.symm ▸ x.property))
  refine ⟨c, b, hb, hstable, hC, hcentral, ?_⟩
  intro bC
  let hbC : bC.IsCartanSubalgebra := isCartanSubalgebra_map_lieEquiv aC c
  obtain ⟨β, hv, hcor, hImag, hNC⟩ := hroots i hi
  obtain ⟨f, hval, _, _, hlength⟩ := exists_cayleyCartan_rootEquiv_preserves_length a c
  let e := aC.equivMapOfInjective (f := c.toLieHom) c.injective
  have hfβ : f i = β := by
    apply Subtype.ext
    apply Weight.ext
    intro z
    obtain ⟨w, rfl⟩ := e.surjective z
    let d : aC →ₗ[ℂ] ℂ := ((f i).1 : bC →ₗ[ℂ] ℂ).comp e.toLinearMap -
      (β.1 : bC →ₗ[ℂ] ℂ).comp e.toLinearMap
    have hd : d = 0 := by
      apply complexifiedLieSubalgebra_linearMap_eq_zero_of_one_tmul a
      intro v hv'
      change (f i).1 (e ⟨_, hv'⟩) - β.1 (e ⟨_, hv'⟩) = 0
      rw [hval i v hv', hv v hv', sub_self]
    exact sub_eq_zero.mp (show d w = 0 by rw [hd, LinearMap.zero_apply])
  refine ⟨β, hv, hcor, hImag, hNC, fun δ ↦ ?_⟩
  obtain ⟨j, rfl⟩ := f.surjective δ
  rw [← hfβ, ← hlength j, ← hlength i]
  exact hmax j

set_option backward.isDefEq.respectTransparency false in
/-- If the fixed part of a real Cartan is its own centralizer in the
fixed Lie algebra, then its centralizer in the full Lie algebra is the
real Cartan.

Blueprint: unitary_shimura.highest_weight_spectral_comparison
-/
theorem centralizes_fixedPart_iff_mem_of_selfCentralizing_fixedPart
    [LieAlgebra.IsSemisimple ℝ L]
    (θ : L ≃ₗ⁅ℝ⁆ L) (hθ : IsCartanInvolution θ)
    (b : LieSubalgebra ℝ L) [b.IsCartanSubalgebra]
    (hcent : ∀ x : fixedLieSubalgebra θ,
      (∀ y ∈ b ⊓ fixedLieSubalgebra θ, ⁅(x : L), y⁆ = 0) ↔ (x : L) ∈ b)
    (x : L) : (∀ y ∈ b ⊓ fixedLieSubalgebra θ, ⁅x, y⁆ = 0) ↔ x ∈ b := by
  let t := b ⊓ fixedLieSubalgebra θ
  let central (z : L) : Prop := ∀ y ∈ t, ⁅z, y⁆ = 0
  let p := Module.End.eigenspace θ.toLinearMap (-1)
  change central x ↔ x ∈ b
  have hb (z : L) (hz : z ∈ b) : central z := by
    intro y hy
    have hyb : y ∈ b := (show y ∈ b ∧ y ∈ fixedLieSubalgebra θ from hy).1
    exact congrArg Subtype.val (trivial_lie_zero b b ⟨z, hz⟩ ⟨y, hyb⟩)
  have hparts (z : L) (hz : central z) :
      ∃ k ∈ t, ∃ u ∈ p, central u ∧ k + u = z := by
    let k := (2⁻¹ : ℝ) • (z + θ z)
    let u := (2⁻¹ : ℝ) • (z - θ z)
    have hk : k ∈ fixedLieSubalgebra θ := half_add_mem_eigenspace θ hθ.1 z
    have hu : u ∈ p := half_sub_mem_eigenspace θ hθ.1 z
    have hzθ : central (θ z) := by
      intro y hy
      have hyfix : θ y = y := (mem_fixedLieSubalgebra θ y).mp
        (show y ∈ b ∧ y ∈ fixedLieSubalgebra θ from hy).2
      rw [← hyfix, ← θ.map_lie, hz y hy, map_zero]
    have hkcent : central k := by
      intro y hy
      dsimp only [k]
      rw [smul_lie, add_lie, hz y hy, hzθ y hy, add_zero, smul_zero]
    have hkb : k ∈ b := (hcent ⟨k, hk⟩).mp hkcent
    refine ⟨k, ⟨hkb, hk⟩, u, hu, ?_, half_add_add_half_sub θ z⟩
    intro y hy
    dsimp only [u]
    rw [smul_lie, sub_lie, hz y hy, hzθ y hy, sub_self, smul_zero]
  have huu (u v : L) (hu : u ∈ p) (hv : v ∈ p) (huc : central u) (hvc : central v) :
      ⁅u, v⁆ = 0 := by
    have hfix : ⁅u, v⁆ ∈ fixedLieSubalgebra θ := lie_mem_antifixed_antifixed θ hu hv
    have hbr : central ⁅u, v⁆ := by
      intro y hy
      rw [lie_lie, huc y hy, hvc y hy, lie_zero, lie_zero, sub_self]
    have hin : ⁅u, v⁆ ∈ t := ⟨(hcent ⟨_, hfix⟩).mp hbr, hfix⟩
    have hK : killingForm ℝ L ⁅u, v⁆ ⁅u, v⁆ = 0 := by
      change traceForm ℝ L L ⁅u, v⁆ ⁅u, v⁆ = 0
      rw [traceForm_apply_lie_apply, hvc _ hin, map_zero]
    by_contra hn
    exact (ne_of_lt (hθ.killingForm_neg hfix hn)) hK
  have hcomm (z w : L) (hz : central z) (hw : central w) : ⁅z, w⁆ = 0 := by
    obtain ⟨k, hk, u, hu, huc, hzu⟩ := hparts z hz
    obtain ⟨l, hl, v, hv, hvc, hwv⟩ := hparts w hw
    have hkl : ⁅k, l⁆ = 0 := hb k (show k ∈ b ∧ k ∈ fixedLieSubalgebra θ from hk).1 l hl
    have hkv : ⁅k, v⁆ = 0 := by rw [← lie_skew, hvc k hk, neg_zero]
    rw [← hzu, ← hwv, add_lie, lie_add, lie_add, hkl, hkv, huc l hl, huu u v hu hv huc hvc]
    simp
  refine ⟨?_, hb x⟩
  intro hx
  suffices x ∈ b.normalizer by rwa [LieSubalgebra.IsCartanSubalgebra.self_normalizing] at this
  exact (b.mem_normalizer_iff x).mpr fun y hy ↦ hcomm x y hx (hb y hy) ▸ b.zero_mem

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1500000 in
/-- After transport of a strongly orthogonal family, centralizing the common
root kernel and the coroots outside two selected directions implies
centralizing the common kernel of those two transported functionals.

Blueprint: unitary_shimura.highest_weight_spectral_comparison
-/
theorem centralizes_commonRootKernel_of_cayley
    (a : LieSubalgebra ℝ L) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a L]
    (S : Finset a.root) (hS : (↑S : Set a.root).Pairwise
      (IsKilling.rootSystem a).IsStronglyOrthogonal)
    (u v : a.root) (hu : u ∈ S) (hv : v ∈ S) (huv : u ≠ v)
    (c : (ℂ ⊗[ℝ] L) ≃ₗ⁅ℂ⁆ (ℂ ⊗[ℝ] L)) :
    let aC := complexifiedLieSubalgebra a
    let bC := aC.map c.toLieHom
    let e := aC.equivMapOfInjective (f := c.toLieHom) c.injective
    ∀ p q : bC →ₗ[ℂ] ℂ,
      (∀ w : a, ∀ hw : (1 : ℂ) ⊗ₜ[ℝ] (w : L) ∈ aC,
        p (e ⟨_, hw⟩) = (u.1 w : ℂ)) →
      (∀ w : a, ∀ hw : (1 : ℂ) ⊗ₜ[ℝ] (w : L) ∈ aC,
        q (e ⟨_, hw⟩) = (v.1 w : ℂ)) →
      ∀ x : ℂ ⊗[ℝ] L,
        (∀ w ∈ (⨅ j : S, LinearMap.ker (j.1.1 : a →ₗ[ℝ] ℝ)),
          ⁅c ((1 : ℂ) ⊗ₜ[ℝ] (w : L)), x⁆ = 0) →
        (∀ j ∈ S, j ≠ u → j ≠ v →
          ⁅c ((1 : ℂ) ⊗ₜ[ℝ] ((IsKilling.coroot j.1 : a) : L)), x⁆ = 0) →
        ∀ z : bC, p z = 0 → q z = 0 → ⁅(z : ℂ ⊗[ℝ] L), x⁆ = 0 := by
  classical
  intro aC bC e p q hp hq x hU hcomm
  let C := ℂ ⊗[ℝ] L
  let jA : a →ₗ[ℝ] aC := LinearMap.codRestrict (aC.toSubmodule.restrictScalars ℝ)
    ((TensorProduct.mk ℝ ℂ L 1).comp a.incl.toLinearMap)
      (fun w ↦ ⟨(1 : ℂ) ⊗ₜ[ℝ] w, rfl⟩)
  let H (j : a.root) : a := IsKilling.coroot j.1
  let T : bC →ₗ[ℂ] C :=
    { toFun := fun z ↦ ⁅(z : C), x⁆
      map_add' := fun z w ↦ add_lie (z : C) (w : C) x
      map_smul' := fun r z ↦ smul_lie r (z : C) x }
  let A := (2⁻¹ : ℂ) • T (e (jA (H u)))
  let B := (2⁻¹ : ℂ) • T (e (jA (H v)))
  let F : aC →ₗ[ℂ] C := (T - p.smulRight A - q.smulRight B).comp e.toLinearEquiv.toLinearMap
  have hF (w : aC) : F w = T (e w) - p (e w) • A - q (e w) • B := rfl
  have hpe (w : a) : p (e (jA w)) = (u.1 w : ℂ) := hp w (jA w).property
  have hqe (w : a) : q (e (jA w)) = (v.1 w : ℂ) := hq w (jA w).property
  have horth (i : a.root) (hi : i ∈ S) (j : a.root) (hj : j ∈ S) (hne : i ≠ j) :
      i.1 (H j) = 0 := by
    obtain ⟨hn, hnopp, hadd, hsub⟩ := hS hi hj hne
    exact (IsKilling.rootSystem a).pairing_eq_zero_of_add_notMem_of_sub_notMem
      hn hnopp hadd hsub
  have hself (j : a.root) : j.1 (H j) = 2 :=
    IsKilling.root_apply_coroot (a.isNonZero_coe_root j)
  have hFU (w : a) (hw : w ∈ ⨅ j : S, LinearMap.ker (j.1.1 : a →ₗ[ℝ] ℝ)) :
      F (jA w) = 0 := by
    have hpu : u.1 w = 0 := (Submodule.mem_iInf _).mp hw ⟨u, hu⟩
    have hpv : v.1 w = 0 := (Submodule.mem_iInf _).mp hw ⟨v, hv⟩
    rw [hF, hpe, hqe, hpu, hpv]
    simp only [Complex.ofReal_zero, zero_smul, sub_zero]
    change ⁅c ((1 : ℂ) ⊗ₜ[ℝ] (w : L)), x⁆ = 0
    exact hU w hw
  have hFH (j : a.root) (hj : j ∈ S) : F (jA (H j)) = 0 := by
    by_cases hju : j = u
    · subst j
      rw [hF, hpe, hqe, hself, horth v hv u hu huv.symm]
      simp [A, smul_smul]
    by_cases hjv : j = v
    · subst j
      rw [hF, hpe, hqe, horth u hu v hv huv, hself]
      simp [B, smul_smul]
    · rw [hF, hpe, hqe, horth u hu j hj (Ne.symm hju), horth v hv j hj (Ne.symm hjv)]
      simp only [Complex.ofReal_zero, zero_smul, sub_zero]
      change ⁅c ((1 : ℂ) ⊗ₜ[ℝ] ((IsKilling.coroot j.1 : a) : L)), x⁆ = 0
      exact hcomm j hj hju hjv
  let P := (F.restrictScalars ℝ).comp jA
  have hP (w : a) : P w = 0 := by
    let d : a.root → a := fun j ↦ (j.1 w / 2) • H j
    let w₀ := w - ∑ j ∈ S, d j
    have hw₀ := sub_sum_coroots_mem_commonRootKernel a S hS w
    have hP₀ : P w₀ = 0 := hFU w₀ hw₀
    have hd : ∀ j ∈ S, P (d j) = 0 := by
      intro j hj
      change P ((j.1 w / 2) • H j) = 0
      rw [map_smul, show P (H j) = 0 from hFH j hj, smul_zero]
    have hw : w = w₀ + ∑ j ∈ S, d j := (sub_add_cancel _ _).symm
    rw [hw, map_add, map_sum, hP₀, Finset.sum_eq_zero hd, add_zero]
  have hzero : F = 0 := complexifiedLieSubalgebra_linearMap_eq_zero_of_one_tmul a F
    (fun w _ ↦ hP w)
  intro z hpz hqz
  obtain ⟨w, rfl⟩ := e.surjective z
  change p (e w) = 0 at hpz
  change q (e w) = 0 at hqz
  have hw : F w = 0 := by rw [hzero, LinearMap.zero_apply]
  rw [hF, hpz, hqz, zero_smul, zero_smul, sub_zero, sub_zero] at hw
  exact hw



set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1500000 in
/-- If a root has only the selected coroot coordinates and each selected
root has twice its squared length, exactly two distinct selected roots
express it as a signed half-sum.

Blueprint: unitary_shimura.highest_weight_spectral_comparison
-/
theorem exists_two_signed_root_coordinates_of_double_rootLength
    (a : LieSubalgebra ℝ L) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a L]
    (B : (IsKilling.rootSystem a).RootPositiveForm ℤ) (S : Finset a.root) (α : a.root)
    (hLength : ∀ j ∈ S, B.rootLength j = 2 * B.rootLength α)
    (hCoord : (α.1 : a →ₗ[ℝ] ℝ) =
      ∑ j ∈ S, (α.1 (IsKilling.coroot j.1) / 2) • (j.1 : a →ₗ[ℝ] ℝ)) :
    ∃ u ∈ S, ∃ v ∈ S, u ≠ v ∧ ∃ r s : ℝ,
      (r = 1 ∨ r = -1) ∧ (s = 1 ∨ s = -1) ∧
      (α.1 : a →ₗ[ℝ] ℝ) = (r / 2) • (u.1 : a →ₗ[ℝ] ℝ) +
        (s / 2) • (v.1 : a →ₗ[ℝ] ℝ) := by
  classical
  let p (j : a.root) := (IsKilling.rootSystem a).pairingIn ℤ α j
  obtain ⟨hsmall, hcard⟩ :=
    card_nonzero_coroot_coordinates_of_double_rootLength a B S α hLength hCoord
  change ∀ j ∈ S, p j ∈ ({-1, 0, 1} : Set ℤ) at hsmall
  change (S.filter fun j ↦ p j ≠ 0).card = 2 at hcard
  obtain ⟨u, v, hne, hfilter⟩ := Finset.card_eq_two.mp hcard
  have hu : u ∈ S.filter fun j ↦ p j ≠ 0 := by rw [hfilter]; simp
  have hv : v ∈ S.filter fun j ↦ p j ≠ 0 := by rw [hfilter]; simp
  have huS := (Finset.mem_filter.mp hu).1
  have hvS := (Finset.mem_filter.mp hv).1
  have hsign (j : a.root) (hj : j ∈ S.filter fun j ↦ p j ≠ 0) :
      (p j : ℝ) = 1 ∨ (p j : ℝ) = -1 := by
    have hs := hsmall j (Finset.mem_filter.mp hj).1
    have hn := (Finset.mem_filter.mp hj).2
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs
    rcases hs with hs | hs | hs
    · right
      norm_num [hs]
    · exact (hn hs).elim
    · left
      norm_num [hs]
  have hsum : (∑ j ∈ S, (α.1 (IsKilling.coroot j.1) / 2) • (j.1 : a →ₗ[ℝ] ℝ)) =
      ∑ j ∈ S.filter (fun j ↦ p j ≠ 0),
        (α.1 (IsKilling.coroot j.1) / 2) • (j.1 : a →ₗ[ℝ] ℝ) := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro j hj hjn
    have hzero : p j = 0 := by simpa only [Finset.mem_filter, hj, true_and, not_not] using hjn
    have heval : α.1 (IsKilling.coroot j.1) = 0 := by
      have h := (IsKilling.rootSystem a).algebraMap_pairingIn ℤ α j
      change (algebraMap ℤ ℝ) (p j) = α.1 (IsKilling.coroot j.1) at h
      rw [hzero, map_zero] at h
      exact h.symm
    rw [heval, zero_div, zero_smul]
  refine ⟨u, huS, v, hvS, hne, (p u : ℝ), (p v : ℝ), hsign u hu, hsign v hv, ?_⟩
  rw [hCoord, hsum, hfilter, Finset.sum_pair hne]
  have hcast (j : a.root) : (p j : ℝ) = α.1 (IsKilling.coroot j.1) :=
    (IsKilling.rootSystem a).algebraMap_pairingIn ℤ α j
  rw [hcast u, hcast v]


set_option backward.isDefEq.respectTransparency false in
/-- At a Cayley Cartan fixing the common root kernel and making each
selected coroot compact, imaginary roots are exactly the transported roots
with the selected coroot-coordinate expansion.

Blueprint: unitary_shimura.highest_weight_spectral_comparison
-/
theorem imaginary_root_coordinates_of_cayley
    (a : LieSubalgebra ℝ L) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a L]
    (S : Finset a.root)
    (hS : (↑S : Set a.root).Pairwise (IsKilling.rootSystem a).IsStronglyOrthogonal)
    (θ : L ≃ₗ⁅ℝ⁆ L) (ha : ∀ v : a, θ (v : L) = -(v : L))
    (c : (ℂ ⊗[ℝ] L) ≃ₗ⁅ℂ⁆ (ℂ ⊗[ℝ] L))
    (hU : ∀ u ∈ (⨅ j : S, LinearMap.ker (j.1.1 : a →ₗ[ℝ] ℝ)),
      c ((1 : ℂ) ⊗ₜ[ℝ] (u : L)) = (1 : ℂ) ⊗ₜ[ℝ] (u : L))
    (hH : ∀ j ∈ S,
      complexificationLieEquiv θ (c ((1 : ℂ) ⊗ₜ[ℝ] ((IsKilling.coroot j.1 : a) : L))) =
        c ((1 : ℂ) ⊗ₜ[ℝ] ((IsKilling.coroot j.1 : a) : L)))
    (hStable : ∀ z ∈ (complexifiedLieSubalgebra a).map c.toLieHom,
      complexificationLieEquiv θ z ∈ (complexifiedLieSubalgebra a).map c.toLieHom) :
    let aC := complexifiedLieSubalgebra a
    letI : aC.IsCartanSubalgebra := isCartanSubalgebra_complexifiedLieSubalgebra a
    let bC := aC.map c.toLieHom
    letI : bC.IsCartanSubalgebra := isCartanSubalgebra_map_lieEquiv aC c
    ∀ β : bC.root, ∃ α : a.root,
      (∀ v : a, ∀ hv : (1 : ℂ) ⊗ₜ[ℝ] (v : L) ∈ aC,
        β.1 (aC.equivMapOfInjective (f := c.toLieHom) c.injective ⟨_, hv⟩) = (α.1 v : ℂ)) ∧
      ((∀ z : bC, ∃ z' : bC, complexificationLieEquiv θ (z : ℂ ⊗[ℝ] L) =
        (z' : ℂ ⊗[ℝ] L) ∧ β.1 z' = β.1 z) ↔
        (α.1 : a →ₗ[ℝ] ℝ) = ∑ j ∈ S, (α.1 (IsKilling.coroot j.1) / 2) • (j.1 : a →ₗ[ℝ] ℝ)) := by
  exact cayleyCartan_imaginary_root_coordinates a S hS θ ha c hU hH hStable

end Langlands.RealCoveringGroups
