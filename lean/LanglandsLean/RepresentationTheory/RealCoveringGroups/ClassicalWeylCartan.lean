import LanglandsLean.RepresentationTheory.RealCoveringGroups.PetiteEvenSigned
import LanglandsLean.RepresentationTheory.RealCoveringGroups.EvenSignedPermutationGenerators
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SignedCoordinateAction
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SignedSubsetForkReflection
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ClassicalSignedWeyl
import Mathlib.LinearAlgebra.RootSystem.BaseExists
import TauCeti.LinearAlgebra.RootSystem.DynkinType
import TauCeti.LinearAlgebra.RootSystem.SimpleReflections
import TauCeti.LinearAlgebra.RootSystem.Weyl.Orbit.Basic

/-!
# Classical Weyl groups and the simple reflections

The Cartan matrix determines the reflection matrices in the simple-root
basis. Comparing these actions gives identifications respecting the
specified base.
-/

noncomputable section

open Function Set Module RootPairing


namespace Langlands.RealCoveringGroups

section Comparison

variable {ι M N : Type*} [Fintype ι]
  [AddCommGroup M] [Module ℝ M] [AddCommGroup N] [Module ℝ N]
  (P : RootPairing ι ℝ M N) [P.IsRootSystem] [P.IsCrystallographic] [P.IsReduced]
  (b : P.Base)
  {G E : Type*} [Group G] [AddCommGroup E] [Module ℝ E]

omit [Fintype ι] [P.IsCrystallographic] [P.IsReduced] in
private theorem coroots_detect_zero {x : M}
    (h : ∀ i : b.support, P.coroot' i x = 0) : x = 0 := by
  apply P.toPerfPair.injective
  apply b.toCoweightBasis.ext
  intro i
  rw [b.toCoweightBasis_apply, map_zero, LinearMap.zero_apply]
  exact h i

/-- Comparison of a based Weyl group with a faithful action on coordinate
simple roots having the same Cartan pairings. -/
private theorem exists_weyl_equiv_of_cartan_action
    (A : Representation ℝ G E) (g : b.support → G) (r : b.support → E)
    (c : b.support → E →ₗ[ℝ] ℝ)
    (hc : ∀ i j, c j (r i) = P.pairing i j)
    (hg : ∀ i j, A (g j) (r i) = r i - P.pairing i j • r j)
    (hgen : Subgroup.closure (range g) = ⊤)
    (hfaithful : ∀ u : G, (∀ i, A u (r i) = r i) → u = 1) :
    ∃ q : G ≃* P.weylGroup, ∀ i : b.support, q (g i) = weylGroup.ofIdx P i := by
  let F : M →ₗ[ℝ] E := b.toWeightBasis.constr ℝ r
  have hF (i : b.support) : F (P.root i) = r i := by
    rw [← b.toWeightBasis_apply i, Basis.constr_basis]
  have hpair (j : b.support) : (c j).comp F = P.coroot' j := by
    apply b.toWeightBasis.ext
    intro i
    rw [b.toWeightBasis_apply, LinearMap.comp_apply, hF, hc, P.root_coroot'_eq_pairing]
  have hinj : Injective F := by
    apply LinearMap.ker_eq_bot.mp
    apply eq_bot_iff.mpr
    intro x hx
    have hx' : F x = 0 := hx
    apply (Submodule.mem_bot ℝ).mpr
    apply coroots_detect_zero P b
    intro j
    rw [← hpair, LinearMap.comp_apply, hx', map_zero]
  let H : Subgroup (G × P.weylGroup) :=
    { carrier := {u | ∀ x, A u.1 (F x) = F (u.2 • x)}
      one_mem' := by
        intro x
        change A 1 (F x) = F ((1 : P.weylGroup) • x)
        rw [map_one, Module.End.one_apply, one_smul]
      mul_mem' := by
        intro u v hu hv x
        change A (u.1 * v.1) (F x) = F ((u.2 * v.2) • x)
        rw [map_mul, Module.End.mul_apply, show A v.1 (F x) = _ from hv x,
          show A u.1 (F (v.2 • x)) = _ from hu (v.2 • x), mul_smul]
      inv_mem' := by
        intro u hu x
        change A u.1⁻¹ (F x) = F (u.2⁻¹ • x)
        have he := congrArg (A u.1⁻¹) (hu (u.2⁻¹ • x))
        change (A u.1⁻¹ * A u.1) (F (u.2⁻¹ • x)) = A u.1⁻¹ (F (u.2 • (u.2⁻¹ • x))) at he
        simpa only [← map_mul, inv_mul_cancel, map_one, Module.End.one_apply, smul_inv_smul]
          using he.symm }
  have hsimple (j : b.support) : (g j, weylGroup.ofIdx P j) ∈ H := by
    have he : (A (g j)).comp F = F.comp (P.reflection j).toLinearMap := by
      apply b.toWeightBasis.ext
      intro i
      simp only [b.toWeightBasis_apply, LinearMap.comp_apply, hF, LinearEquiv.coe_coe,
        RootPairing.reflection_apply_root, map_sub, map_smul, hg]
    intro x
    exact DFunLike.congr_fun he x
  let f : H →* G := (MonoidHom.fst G P.weylGroup).comp H.subtype
  let h : H →* P.weylGroup := (MonoidHom.snd G P.weylGroup).comp H.subtype
  have hf : Bijective f := by
    constructor
    · apply (injective_iff_map_eq_one f).mpr
      intro u hu
      have hw : (u : G × P.weylGroup).2 = 1 := by
        apply weylGroup.eq_one_of_smul_eq_self
        intro x
        apply hinj
        have hx := u.2 x
        change (u : G × P.weylGroup).1 = 1 at hu
        simpa only [hu, map_one, Module.End.one_apply] using hx.symm
      exact Subtype.ext (Prod.ext hu hw)
    · apply MonoidHom.range_eq_top.mp
      apply top_unique
      rw [← hgen, Subgroup.closure_le]
      rintro _ ⟨i, rfl⟩
      exact ⟨⟨_, hsimple i⟩, rfl⟩
  have hh : Bijective h := by
    constructor
    · apply (injective_iff_map_eq_one h).mpr
      intro u hu
      have hw : (u : G × P.weylGroup).1 = 1 := by
        apply hfaithful
        intro i
        have hx := u.2 (P.root i)
        change (u : G × P.weylGroup).2 = 1 at hu
        simpa only [hu, one_smul, hF] using hx
      exact Subtype.ext (Prod.ext hw hu)
    · apply MonoidHom.range_eq_top.mp
      apply top_unique
      rw [TauCeti.weylGroup_eq_closure_simple P b, Subgroup.closure_le]
      rintro _ ⟨i, rfl⟩
      exact ⟨⟨_, hsimple i⟩, rfl⟩
  let f' := MulEquiv.ofBijective f hf
  let h' := MulEquiv.ofBijective h hh
  refine ⟨f'.symm.trans h', fun i ↦ ?_⟩
  have he : f' ⟨_, hsimple i⟩ = g i := rfl
  rw [← he, MulEquiv.trans_apply, MulEquiv.symm_apply_apply]
  rfl

end Comparison


section TypeA

open Equiv

private def coord {I : Type*} (i : I) : (I → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj i

private def unitVector {I : Type*} [DecidableEq I] (i : I) : I → ℝ :=
  Pi.single i 1

private def difference {I : Type*} [DecidableEq I] (a b : I) : I → ℝ :=
  unitVector a - unitVector b

private def permCoordinates (I : Type*) : Representation ℝ (Perm I) (I → ℝ) :=
  (signedCoordinateRepresentation (I := I)).comp SemidirectProduct.inr

@[simp] private theorem permCoordinates_apply {I : Type*} (p : Perm I) (x : I → ℝ) (i : I) :
    permCoordinates I p x i = x (p.symm i) := by
  change signedCoordinateRepresentation (SemidirectProduct.inr p) x i = x (p.symm i)
  simp

private theorem permCoordinates_swap {I : Type*} [DecidableEq I] (a b : I)
    (x : I → ℝ) (hab : a ≠ b) :
    permCoordinates I (swap a b) x = x - (x a - x b) • difference a b := by
  ext i
  simp only [permCoordinates_apply, symm_swap, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  by_cases ha : i = a
  · subst i
    simp [difference, unitVector, Pi.single_eq_of_ne, hab, sub_sub_cancel]
  by_cases hb : i = b
  · subst i
    simp [difference, unitVector, Pi.single_eq_of_ne, hab.symm]
  simp [swap_apply_of_ne_of_ne ha hb, difference, unitVector, Pi.single_eq_of_ne, ha, hb]

private def chainRoot (n : ℕ) (i : Fin n) : Fin (n + 1) → ℝ :=
  difference i.castSucc i.succ

private def chainCoroot (n : ℕ) (j : Fin n) : (Fin (n + 1) → ℝ) →ₗ[ℝ] ℝ :=
  coord j.castSucc - coord j.succ

private theorem chainCartan (n : ℕ) (i j : Fin n) :
    chainCoroot n j (chainRoot n i) = (CartanMatrix.A n i j : ℝ) := by
  simp only [chainCoroot, chainRoot, coord, difference, unitVector, LinearMap.sub_apply,
    LinearMap.proj_apply, Pi.sub_apply, Pi.single_apply, CartanMatrix.A, Matrix.of_apply]
  split_ifs <;> (try norm_num) <;>
    simp only [Fin.ext_iff, Fin.val_castSucc, Fin.val_succ] at * <;> omega

private theorem chain_fixed_diff {n : ℕ} (p : Perm (Fin (n + 1)))
    (h : ∀ i, permCoordinates _ p (chainRoot n i) = chainRoot n i)
    (i : Fin n) : p i.castSucc = i.castSucc ∧ p i.succ = i.succ := by
  have hi := congrFun (h i) (p i.castSucc)
  have hj := congrFun (h i) (p i.succ)
  simp only [permCoordinates_apply, symm_apply_apply, chainRoot, difference, unitVector,
    Pi.sub_apply, Pi.single_apply] at hi hj
  have hn : i.castSucc ≠ i.succ := fun e ↦ by
    have := congrArg Fin.val e
    simp at this
  constructor
  · by_contra! hne
    split_ifs at hi <;> norm_num at hi
  · by_contra! hne
    split_ifs at hj <;> norm_num at hj
    exact hn.symm ‹_›

private theorem chain_faithful {n : ℕ} (p : Perm (Fin (n + 1)))
    (h : ∀ i, permCoordinates _ p (chainRoot n i) = chainRoot n i) : p = 1 := by
  cases n with
  | zero =>
    apply Equiv.ext
    intro x
    apply Fin.ext
    have hx := x.isLt
    have hp := (p x).isLt
    change (p x).val = x.val
    omega
  | succ n =>
    apply Equiv.ext
    intro x
    change p x = x
    refine Fin.lastCases ?_ (fun i ↦ (chain_fixed_diff p h i).1) x
    simpa only [Fin.succ_last] using (chain_fixed_diff p h (Fin.last n)).2

private theorem chain_generates (n : ℕ) :
    Subgroup.closure (range fun i : Fin n ↦ swap i.castSucc i.succ) = ⊤ := by
  apply top_unique
  intro g _
  have h : (⊤ : Submonoid (Perm (Fin (n + 1)))) ≤
      (Subgroup.closure (range fun i : Fin n ↦ swap i.castSucc i.succ)).toSubmonoid := by
    rw [← Perm.mclosure_swap_castSucc_succ n, Submonoid.closure_le]
    exact Subgroup.subset_closure
  exact h (Submonoid.mem_top g)

variable {ι M N : Type*} [Fintype ι]
  [AddCommGroup M] [Module ℝ M] [AddCommGroup N] [Module ℝ N]
  (P : RootPairing ι ℝ M N) [P.IsRootSystem] [P.IsCrystallographic] [P.IsReduced]
  (b : P.Base)

omit [Fintype ι] [P.IsRootSystem] [P.IsReduced] in
private theorem pairing_eq_of_hasCartanType {t : TauCeti.DynkinType}
    (e : b.support ≃ Fin t.rank)
    (he : ∀ i j, b.cartanMatrix i j = t.cartanMatrix (e i) (e j)) (i j : b.support) :
    P.pairing i j = (t.cartanMatrix (e i) (e j) : ℝ) := by
  rw [← b.algebraMap_cartanMatrixIn_apply ℤ i j]
  exact congrArg (fun x : ℤ ↦ (x : ℝ)) (he i j)

/-- The Weyl group of a based root system of type A, with the labelled
simple reflections identified with successive transpositions. -/
theorem exists_weylEquiv_typeA {n : ℕ}
    (e : b.support ≃ Fin n)
    (he : ∀ i j, b.cartanMatrix i j = CartanMatrix.A n (e i) (e j)) :
    ∃ q : Perm (Fin (n + 1)) ≃* P.weylGroup,
      ∀ i : b.support, q (swap (e i).castSucc (e i).succ) = weylGroup.ofIdx P i := by
  let g (i : b.support) := swap (e i).castSucc (e i).succ
  have hp (i j : b.support) := pairing_eq_of_hasCartanType P b (t := .A n) e he i j
  refine exists_weyl_equiv_of_cartan_action P b (permCoordinates _) g
    (chainRoot n ∘ e) (chainCoroot n ∘ e) (fun i j ↦ (chainCartan n _ _).trans (hp i j).symm)
    (fun i j ↦ ?_) ?_ (fun p h ↦ chain_faithful p fun i ↦ ?_)
  · dsimp only [g, Function.comp_apply]
    rw [permCoordinates_swap _ _ _ (fun h ↦ by have := congrArg Fin.val h; simp at this)]
    change _ - chainCoroot n (e j) (chainRoot n (e i)) • chainRoot n (e j) = _
    rw [chainCartan]
    exact congrArg (fun z : ℝ ↦ chainRoot n (e i) - z • chainRoot n (e j)) (hp i j).symm
  · rw [show range g = range (fun i : Fin n ↦ swap i.castSucc i.succ) from
      e.surjective.range_comp (fun i : Fin n ↦ swap i.castSucc i.succ)]
    exact chain_generates n
  · simpa only [Function.comp_apply, e.apply_symm_apply] using h (e.symm i)

end TypeA



section Signed

open Equiv


private def lastFlip (n : ℕ) : SignedPermutation (Fin (n + 1)) :=
  SemidirectProduct.inl (Pi.mulSingle (Fin.last n) (-1 : ℤˣ))

private def unsignedSwap (n : ℕ) (i : Fin n) : SignedPermutation (Fin (n + 1)) :=
  SemidirectProduct.inr (swap i.castSucc i.succ)

private def signedChain (n : ℕ) : Fin (n + 1) → SignedPermutation (Fin (n + 1)) :=
  fun i ↦ Fin.lastCases (lastFlip n) (unsignedSwap n) i

private def endRoot (n : ℕ) (a : ℝ) : Fin (n + 1) → ℝ :=
  a • unitVector (Fin.last n)

private def endCoroot (n : ℕ) (a : ℝ) : (Fin (n + 1) → ℝ) →ₗ[ℝ] ℝ :=
  a • coord (Fin.last n)

private def signedRoot (n : ℕ) (a : ℝ) (i : Fin (n + 1)) : Fin (n + 1) → ℝ :=
  Fin.lastCases (endRoot n a) (chainRoot n) i

private def signedCoroot (n : ℕ) (a : ℝ) (i : Fin (n + 1)) :
    (Fin (n + 1) → ℝ) →ₗ[ℝ] ℝ :=
  Fin.lastCases (endCoroot n a) (chainCoroot n) i

private theorem castSucc_ne_succ {n : ℕ} (i : Fin n) : i.castSucc ≠ i.succ := by
  intro h
  have he := congrArg Fin.val h
  simp at he

private theorem endFlip_action (n : ℕ) (a b : ℝ) (hab : a * b = 2)
    (x : Fin (n + 1) → ℝ) :
    signedCoordinateRepresentation (lastFlip n) x =
      x - (endCoroot n b) x • endRoot n a := by
  funext i
  simp only [lastFlip, signedCoordinateRepresentation_apply, SemidirectProduct.left_inl,
    SemidirectProduct.right_inl, show (1 : Perm (Fin (n + 1))).symm i = i from rfl,
    Pi.sub_apply, Pi.smul_apply, endCoroot, endRoot, coord, LinearMap.smul_apply,
    LinearMap.proj_apply, smul_eq_mul]
  by_cases h : i = Fin.last n
  · subst i
    simp only [Pi.mulSingle_eq_same, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one,
      neg_mul, one_mul, unitVector, Pi.single_eq_same, mul_one]
    linear_combination x (Fin.last n) * hab
  · simp [unitVector, Pi.single_eq_of_ne h, Pi.mulSingle_eq_of_ne h]

private theorem signedChain_action (n : ℕ) (a b : ℝ) (hab : a * b = 2)
    (j : Fin (n + 1)) (x : Fin (n + 1) → ℝ) :
    signedCoordinateRepresentation (signedChain n j) x =
      x - (signedCoroot n b j) x • signedRoot n a j := by
  refine Fin.lastCases ?_ (fun j ↦ ?_) j
  · simpa [signedChain, signedRoot, signedCoroot] using endFlip_action n a b hab x
  · simpa [signedChain, signedRoot, signedCoroot, unsignedSwap, permCoordinates,
      chainRoot, chainCoroot, coord] using
      permCoordinates_swap j.castSucc j.succ x (castSucc_ne_succ j)

private theorem signedChain_generates (n : ℕ) :
    Subgroup.closure (range (signedChain n)) = ⊤ := by
  apply signedPermutation_subgroup_eq_top_of_simple_generators n
  · intro i
    apply Subgroup.subset_closure
    exact ⟨i.castSucc, by simp [signedChain, unsignedSwap]⟩
  · apply Subgroup.subset_closure
    exact ⟨Fin.last n, by simp [signedChain, lastFlip]⟩

private theorem fixes_all_units_of_chain {n : ℕ}
    (T : Module.End ℝ (Fin (n + 1) → ℝ))
    (h : ∀ i, T (chainRoot n i) = chainRoot n i)
    (hLast : T (unitVector (Fin.last n)) = unitVector (Fin.last n)) :
    ∀ i, T (unitVector i) = unitVector i := by
  intro i
  induction i using Fin.reverseInduction with
  | last => exact hLast
  | cast i hi =>
    have he := h i
    change T (unitVector i.castSucc - unitVector i.succ) =
      unitVector i.castSucc - unitVector i.succ at he
    rw [map_sub, hi, sub_left_inj] at he
    exact he

private theorem signed_eq_one_of_fixes_units {n : ℕ} (p : SignedPermutation (Fin (n + 1)))
    (h : ∀ i, signedCoordinateRepresentation p (unitVector i) = unitVector i) : p = 1 := by
  apply signedCoordinateRepresentation_injective
  rw [map_one]
  apply (Pi.basisFun ℝ (Fin (n + 1))).ext
  intro i
  simpa only [Pi.basisFun_apply, Module.End.one_apply, unitVector] using h i

private theorem signedChain_faithful {n : ℕ} {a : ℝ} (ha : a ≠ 0)
    (p : SignedPermutation (Fin (n + 1)))
    (h : ∀ i, signedCoordinateRepresentation p (signedRoot n a i) = signedRoot n a i) :
    p = 1 := by
  apply signed_eq_one_of_fixes_units
  apply fixes_all_units_of_chain
  · intro i
    simpa [signedRoot] using h i.castSucc
  · have he := h (Fin.last n)
    simp only [signedRoot, Fin.lastCases_last, endRoot, map_smul] at he
    exact smul_right_injective _ ha he

private theorem endCoroot_chain (n : ℕ) (a : ℝ) (i : Fin n) :
    endCoroot n a (chainRoot n i) = if i.val + 1 = n then -a else 0 := by
  simp only [endCoroot, LinearMap.smul_apply, coord, LinearMap.proj_apply, chainRoot,
    difference, unitVector, Pi.sub_apply, Pi.single_apply, smul_eq_mul]
  have h₁ : Fin.last n ≠ i.castSucc := by
    intro h
    have he := congrArg Fin.val h
    have := i.isLt
    simp at he
    omega
  have h₂ : Fin.last n = i.succ ↔ i.val + 1 = n := by
    rw [Fin.ext_iff]
    exact eq_comm
  simp only [if_neg h₁, h₂]
  split_ifs <;> ring

private theorem chainCoroot_end (n : ℕ) (a : ℝ) (i : Fin n) :
    chainCoroot n i (endRoot n a) = if i.val + 1 = n then -a else 0 := by
  simp only [chainCoroot, LinearMap.sub_apply, coord, LinearMap.proj_apply, endRoot,
    unitVector, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  have h₁ : i.castSucc ≠ Fin.last n := by
    intro h
    have he := congrArg Fin.val h
    have := i.isLt
    simp at he
    omega
  have h₂ : i.succ = Fin.last n ↔ i.val + 1 = n := Fin.ext_iff
  simp only [if_neg h₁, h₂]
  split_ifs <;> ring

private theorem signedCartanB (n : ℕ) (i j : Fin (n + 1)) :
    signedCoroot n 2 j (signedRoot n 1 i) = (CartanMatrix.B (n + 1) i j : ℝ) := by
  refine Fin.lastCases ?_ (fun i ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j ↦ ?_) j
  · simp [signedCoroot, signedRoot, endCoroot, endRoot, coord, unitVector]
  · simp only [signedCoroot, signedRoot, Fin.lastCases_castSucc, Fin.lastCases_last,
      chainCoroot_end, CartanMatrix.B, Matrix.of_apply, Fin.ext_iff, Fin.val_last, Fin.val_castSucc]
    split_ifs <;> (try norm_num) <;> omega
  · simp only [signedCoroot, signedRoot, Fin.lastCases_castSucc, Fin.lastCases_last,
      endCoroot_chain, CartanMatrix.B, Matrix.of_apply, Fin.ext_iff, Fin.val_last, Fin.val_castSucc]
    split_ifs <;> (try norm_num) <;> omega
  · rw [signedRoot, signedCoroot, Fin.lastCases_castSucc, Fin.lastCases_castSucc, chainCartan]
    congr 1
    simp only [CartanMatrix.A, CartanMatrix.B, Matrix.of_apply, Fin.ext_iff, Fin.val_castSucc]
    split_ifs <;> omega

private theorem signedCartanC (n : ℕ) (i j : Fin (n + 1)) :
    signedCoroot n 1 j (signedRoot n 2 i) = (CartanMatrix.C (n + 1) i j : ℝ) := by
  refine Fin.lastCases ?_ (fun i ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j ↦ ?_) j
  · simp [signedCoroot, signedRoot, endCoroot, endRoot, coord, unitVector]
  · simp only [signedCoroot, signedRoot, Fin.lastCases_castSucc, Fin.lastCases_last,
      chainCoroot_end, CartanMatrix.C, Matrix.of_apply, Fin.ext_iff, Fin.val_last, Fin.val_castSucc]
    split_ifs <;> (try norm_num) <;> omega
  · simp only [signedCoroot, signedRoot, Fin.lastCases_castSucc, Fin.lastCases_last,
      endCoroot_chain, CartanMatrix.C, Matrix.of_apply, Fin.ext_iff, Fin.val_last, Fin.val_castSucc]
    split_ifs <;> (try norm_num) <;> omega
  · rw [signedRoot, signedCoroot, Fin.lastCases_castSucc, Fin.lastCases_castSucc, chainCartan]
    congr 1
    simp only [CartanMatrix.A, CartanMatrix.C, Matrix.of_apply, Fin.ext_iff, Fin.val_castSucc]
    split_ifs <;> omega

variable {ι M N : Type*} [Fintype ι]
  [AddCommGroup M] [Module ℝ M] [AddCommGroup N] [Module ℝ N]
  (P : RootPairing ι ℝ M N) [P.IsRootSystem] [P.IsCrystallographic] [P.IsReduced]
  (b : P.Base)

private theorem exists_weylEquiv_signedChain {n : ℕ}
    (e : b.support ≃ Fin (n + 1)) (a d : ℝ) (ha : a ≠ 0) (had : a * d = 2)
    (hp : ∀ i j : b.support,
      signedCoroot n d (e j) (signedRoot n a (e i)) = P.pairing i j) :
    ∃ q : SignedPermutation (Fin (n + 1)) ≃* P.weylGroup,
      ∀ i : b.support, q (signedChain n (e i)) = weylGroup.ofIdx P i := by
  refine exists_weyl_equiv_of_cartan_action P b signedCoordinateRepresentation (signedChain n ∘ e)
    (signedRoot n a ∘ e) (signedCoroot n d ∘ e) hp (fun i j ↦ ?_) ?_ (fun p h ↦ ?_)
  · change signedCoordinateRepresentation (signedChain n (e j)) (signedRoot n a (e i)) = _
    rw [signedChain_action n a d had, hp]
    rfl
  · rw [e.surjective.range_comp]
    exact signedChain_generates n
  · apply signedChain_faithful ha p
    intro i
    simpa only [Function.comp_apply, e.apply_symm_apply] using h (e.symm i)

end Signed



section TypeD

open Equiv

private def penultimate (n : ℕ) : Fin (n + 2) := (Fin.last n).castSucc

private def forkRoot (n : ℕ) : Fin (n + 2) → ℝ :=
  unitVector (penultimate n) + unitVector (Fin.last (n + 1))

private def forkCoroot (n : ℕ) : (Fin (n + 2) → ℝ) →ₗ[ℝ] ℝ :=
  coord (penultimate n) + coord (Fin.last (n + 1))

private def doubleFlip {I : Type*} [DecidableEq I] (a b : I) : SignedPermutation I :=
  SemidirectProduct.inl (Pi.mulSingle a (-1 : ℤˣ) * Pi.mulSingle b (-1 : ℤˣ))

private theorem doubleFlip_even {I : Type*} [Fintype I] [DecidableEq I] (a b : I) :
    doubleFlip a b ∈ evenSignedPermutation := by
  change subsetSign (Pi.mulSingle a (-1 : ℤˣ) * Pi.mulSingle b (-1 : ℤˣ)) Finset.univ = 1
  rw [subsetSign_mul, subsetSign_flip, subsetSign_flip]
  simp

private def forkSwap (n : ℕ) : evenSignedPermutation (ι := Fin (n + 2)) :=
  ⟨doubleFlip (penultimate n) (Fin.last (n + 1)), doubleFlip_even _ _⟩ *
    evenSignedUnsigned (swap (penultimate n) (Fin.last (n + 1)))

private def evenChain (n : ℕ) : Fin (n + 2) → evenSignedPermutation (ι := Fin (n + 2)) :=
  Fin.lastCases (forkSwap n) (fun i ↦ evenSignedUnsigned (swap i.castSucc i.succ))

private def evenRoot (n : ℕ) : Fin (n + 2) → Fin (n + 2) → ℝ :=
  Fin.lastCases (forkRoot n) (chainRoot (n + 1))

private def evenCoroot (n : ℕ) : Fin (n + 2) → (Fin (n + 2) → ℝ) →ₗ[ℝ] ℝ :=
  Fin.lastCases (forkCoroot n) (chainCoroot (n + 1))

private def evenCoordinates (I : Type*) [Fintype I] :
    Representation ℝ (evenSignedPermutation (ι := I)) (I → ℝ) :=
  signedCoordinateRepresentation.comp (evenSignedPermutation (ι := I)).subtype

private theorem forkSwap_action (n : ℕ) (x : Fin (n + 2) → ℝ) :
    evenCoordinates _ (forkSwap n) x = x - (forkCoroot n) x • forkRoot n := by
  let a := penultimate n
  let b := Fin.last (n + 1)
  have hab : a ≠ b := castSucc_ne_succ (Fin.last n)
  funext i
  have he : ((forkSwap n : evenSignedPermutation (ι := Fin (n + 2))) :
      SignedPermutation (Fin (n + 2))) =
      doubleFlip a b * SemidirectProduct.inr (swap a b) := rfl
  change signedCoordinateRepresentation (forkSwap n).val x i = _
  rw [he]
  simp only [signedCoordinateRepresentation_apply, forkCoroot, coord, forkRoot,
    LinearMap.add_apply, LinearMap.proj_apply, Pi.sub_apply, Pi.smul_apply, Pi.add_apply,
    smul_eq_mul]
  simp only [doubleFlip, SemidirectProduct.mul_left, SemidirectProduct.left_inl,
    SemidirectProduct.right_inl, SemidirectProduct.left_inr, map_one,
    mul_one, SemidirectProduct.mul_right, SemidirectProduct.right_inr, one_mul]
  change ((((Pi.mulSingle a (-1 : ℤˣ) * Pi.mulSingle b (-1 : ℤˣ) :
      Fin (n + 2) → ℤˣ) i : ℤ) : ℝ) * x ((swap a b).symm i)) =
    x i - (x a + x b) * (unitVector a i + unitVector b i)
  by_cases ha : i = a
  · subst i
    simp [hab, unitVector, Pi.single_eq_of_ne, Pi.mulSingle_eq_of_ne]
  by_cases hb : i = b
  · subst i
    simp [hab.symm, unitVector, Pi.single_eq_of_ne, Pi.mulSingle_eq_of_ne]
  simp [ha, hb, unitVector, Pi.single_eq_of_ne, Pi.mulSingle_eq_of_ne,
    swap_apply_of_ne_of_ne ha hb]

private theorem evenChain_action (n : ℕ) (j : Fin (n + 2)) (x : Fin (n + 2) → ℝ) :
    evenCoordinates _ (evenChain n j) x = x - (evenCoroot n j) x • evenRoot n j := by
  refine Fin.lastCases ?_ (fun j ↦ ?_) j
  · simpa [evenChain, evenRoot, evenCoroot] using forkSwap_action n x
  · simpa [evenChain, evenRoot, evenCoroot, evenCoordinates, evenSignedUnsigned,
      permCoordinates, chainRoot, chainCoroot, coord] using
      permCoordinates_swap j.castSucc j.succ x (castSucc_ne_succ j)

private theorem evenChain_faithful (n : ℕ) (p : evenSignedPermutation (ι := Fin (n + 2)))
    (h : ∀ i, evenCoordinates _ p (evenRoot n i) = evenRoot n i) : p = 1 := by
  apply Subtype.ext
  apply signed_eq_one_of_fixes_units
  apply fixes_all_units_of_chain
  · intro i
    have he := h i.castSucc
    rw [evenRoot, Fin.lastCases_castSucc] at he
    change signedCoordinateRepresentation (p : SignedPermutation (Fin (n + 2)))
      (chainRoot (n + 1) i) = chainRoot (n + 1) i at he
    exact he
  · have h₁ := h (Fin.last (n + 1))
    have h₂ := h (Fin.last n).castSucc
    simp only [evenRoot, Fin.lastCases_last, Fin.lastCases_castSucc, forkRoot, chainRoot,
      difference, penultimate, Fin.succ_last] at h₁ h₂
    have heq := congrArg₂ (· - ·) h₁ h₂
    let z := unitVector (Fin.last (n + 1))
    let w := unitVector (Fin.last n).castSucc
    change evenCoordinates _ p (w + z) - evenCoordinates _ p (w - z) = (w + z) - (w - z) at heq
    rw [← map_sub, show (w + z) - (w - z) = (2 : ℝ) • z by module, map_smul] at heq
    exact smul_right_injective _ (by norm_num : (2 : ℝ) ≠ 0) heq

set_option maxHeartbeats 600000 in
private theorem evenChain_generates (n : ℕ) :
    Subgroup.closure (range (evenChain n)) = ⊤ := by
  let H := Subgroup.closure (range (evenChain n))
  have hu (p : Perm (Fin (n + 2))) : evenSignedUnsigned p ∈ H := by
    have he : (⊤ : Submonoid (Perm (Fin (n + 2)))) ≤ H.toSubmonoid.comap evenSignedUnsigned := by
      rw [← Perm.mclosure_swap_castSucc_succ (n + 1), Submonoid.closure_le]
      rintro _ ⟨i, rfl⟩
      exact Subgroup.subset_closure ⟨i.castSucc, by simp [evenChain]⟩
    exact he (Submonoid.mem_top p)
  let a := penultimate n
  let b := Fin.last (n + 1)
  let d : evenSignedPermutation (ι := Fin (n + 2)) := ⟨doubleFlip a b, doubleFlip_even a b⟩
  have hd : d ∈ H := by
    have hmem : forkSwap n ∈ H :=
      Subgroup.subset_closure ⟨Fin.last (n + 1), by simp [evenChain]⟩
    have he : d = forkSwap n * (evenSignedUnsigned (swap a b))⁻¹ := by
      change d = (d * evenSignedUnsigned (swap a b)) * _
      rw [mul_inv_cancel_right]
    rw [he]
    exact H.mul_mem hmem (H.inv_mem (hu _))
  let K := H.map (evenSignedPermutation (ι := Fin (n + 2))).subtype
  have hK : evenSignedPermutation ≤ K := by
    apply evenSignedPermutation_le_of_swaps_doubleFlips
    · intro i j
      refine ⟨evenSignedUnsigned (swap i j), hu _, ?_⟩
      change (evenSignedUnsigned (swap i j)).val = _
      apply SemidirectProduct.ext
      · funext z
        rfl
      · simp only [evenSignedUnsigned, MonoidHom.codRestrict_apply,
          SemidirectProduct.right_inr]
        apply Equiv.ext
        intro z
        simp only [swap_apply_def]
        split_ifs <;> rfl
    · intro i j
      by_cases hij : i = j
      · subst j
        have he : ∀ (u : SignedPermutation (Fin (n + 2))), u.left = 1 →
            u.right = 1 → u ∈ K := by
          intro u hleft hright
          have h : u = 1 := SemidirectProduct.ext hleft hright
          rw [h]
          exact K.one_mem
        apply he
        · funext z
          simp only [SemidirectProduct.left_inl, Pi.mul_apply, Pi.one_apply, Pi.mulSingle_apply]
          split_ifs <;> norm_num
        · rfl
      have hab : a ≠ b := castSucc_ne_succ (Fin.last n)
      obtain ⟨p, hp⟩ := Perm.exists_extending_pair (![a, b] : Fin 2 → Fin (n + 2)) ![i, j]
        (by intro u v he; fin_cases u <;> fin_cases v <;> simp_all [eq_comm])
        (by intro u v he; fin_cases u <;> fin_cases v <;> simp_all [eq_comm])
      have hpa : p a = i := hp 0
      have hpb : p b = j := hp 1
      have hconj : (evenSignedUnsigned p : SignedPermutation (Fin (n + 2))) *
          (d : SignedPermutation (Fin (n + 2))) * ((evenSignedUnsigned p)⁻¹ :
            evenSignedPermutation (ι := Fin (n + 2))) = doubleFlip i j := by
        change (SemidirectProduct.inr p : SignedPermutation (Fin (n + 2))) *
          SemidirectProduct.inl (Pi.mulSingle a (-1 : ℤˣ) * Pi.mulSingle b (-1 : ℤˣ)) *
          SemidirectProduct.inr p⁻¹ = _
        rw [← SemidirectProduct.inl_aut, map_mul, coordinateSignAction_mulSingle,
          coordinateSignAction_mulSingle, hpa, hpb]
        rfl
      refine ⟨evenSignedUnsigned p * d * (evenSignedUnsigned p)⁻¹,
        H.mul_mem (H.mul_mem (hu p) hd) (H.inv_mem (hu p)), ?_⟩
      rw [map_mul, map_mul, map_inv]
      change (evenSignedUnsigned p : SignedPermutation (Fin (n + 2))) *
        (d : SignedPermutation (Fin (n + 2))) *
        ((evenSignedUnsigned p : SignedPermutation (Fin (n + 2))))⁻¹ = _
      refine (show (evenSignedUnsigned p : SignedPermutation (Fin (n + 2))) *
        (d : SignedPermutation (Fin (n + 2))) *
        ((evenSignedUnsigned p : SignedPermutation (Fin (n + 2))))⁻¹ = doubleFlip i j
          from hconj).trans ?_
      apply SemidirectProduct.ext
      · funext z
        simp only [doubleFlip, SemidirectProduct.left_inl, Pi.mul_apply, Pi.mulSingle_apply]
        split_ifs <;> rfl
      · rfl
  apply top_unique
  intro p _
  obtain ⟨q, hq, he⟩ := hK p.2
  have hp : q = p := Subtype.ext he
  change p ∈ H; exact hp ▸ hq

private theorem forkCoroot_chain (n : ℕ) (i : Fin (n + 1)) :
    forkCoroot n (chainRoot (n + 1) i) = if i.val + 1 = n then -1 else 0 := by
  simp only [forkCoroot, chainRoot, coord, difference, unitVector, LinearMap.add_apply,
    LinearMap.proj_apply, Pi.sub_apply, Pi.single_apply, penultimate]
  split_ifs <;> (try norm_num) <;>
    simp only [Fin.ext_iff, Fin.val_castSucc, Fin.val_succ, Fin.val_last] at * <;> omega

private theorem chainCoroot_fork (n : ℕ) (i : Fin (n + 1)) :
    chainCoroot (n + 1) i (forkRoot n) = if i.val + 1 = n then -1 else 0 := by
  simp only [chainCoroot, forkRoot, coord, unitVector, LinearMap.sub_apply,
    LinearMap.proj_apply, Pi.add_apply, Pi.single_apply, penultimate]
  split_ifs <;> (try norm_num) <;>
    simp only [Fin.ext_iff, Fin.val_castSucc, Fin.val_succ, Fin.val_last] at * <;> omega

private theorem evenCartan (n : ℕ) (hn : 3 ≤ n + 2) (i j : Fin (n + 2)) :
    evenCoroot n j (evenRoot n i) = (CartanMatrix.D (n + 2) i j : ℝ) := by
  refine Fin.lastCases ?_ (fun i ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j ↦ ?_) j
  · have he : penultimate n ≠ Fin.last (n + 1) := castSucc_ne_succ (Fin.last n)
    norm_num [evenCoroot, evenRoot, forkCoroot, forkRoot, coord, unitVector,
      Pi.single_eq_of_ne, he, he.symm]
  · simp only [evenCoroot, evenRoot, Fin.lastCases_castSucc, Fin.lastCases_last, chainCoroot_fork,
      CartanMatrix.D, Matrix.of_apply, Fin.ext_iff, Fin.val_last, Fin.val_castSucc]
    have hj := j.isLt
    have h₁ : j.val ≠ n + 1 := by omega
    split_ifs <;> (try norm_num) <;> first | omega | simp_all
  · simp only [evenCoroot, evenRoot, Fin.lastCases_castSucc, Fin.lastCases_last, forkCoroot_chain,
      CartanMatrix.D, Matrix.of_apply, Fin.ext_iff, Fin.val_last, Fin.val_castSucc]
    have hi := i.isLt
    split_ifs <;> (try norm_num) <;> first | omega | simp_all
  · simp only [evenCoroot, evenRoot, Fin.lastCases_castSucc, chainCartan]
    congr 1
    simp only [CartanMatrix.A, CartanMatrix.D, Matrix.of_apply, Fin.ext_iff, Fin.val_castSucc]
    split_ifs <;> omega

variable {ι M N : Type*} [Fintype ι]
  [AddCommGroup M] [Module ℝ M] [AddCommGroup N] [Module ℝ N]
  (P : RootPairing ι ℝ M N) [P.IsRootSystem] [P.IsCrystallographic] [P.IsReduced]
  (b : P.Base)

/-- The Weyl group of a based root system of type D, with its prescribed
simple reflections identified with the simple even signed permutations. -/
theorem exists_weylEquiv_typeD {n : ℕ} (hn : 4 ≤ n + 2) (e : b.support ≃ Fin (n + 2))
    (he : ∀ i j, b.cartanMatrix i j = CartanMatrix.D (n + 2) (e i) (e j)) :
    ∃ q : evenSignedPermutation (ι := Fin (n + 2)) ≃* P.weylGroup,
      ∀ i : b.support, q (evenChain n (e i)) = weylGroup.ofIdx P i := by
  let g := evenChain n ∘ e
  have hp (i j : b.support) : evenCoroot n (e j) (evenRoot n (e i)) = P.pairing i j :=
    (evenCartan n (by omega) _ _).trans
      (pairing_eq_of_hasCartanType P b (t := .D (n + 2)) e he i j).symm
  refine exists_weyl_equiv_of_cartan_action P b (evenCoordinates _) g
    (evenRoot n ∘ e) (evenCoroot n ∘ e) hp (fun i j ↦ ?_) ?_ (fun p h ↦ ?_)
  · dsimp only [g, Function.comp_apply]
    rw [evenChain_action, hp]
  · change Subgroup.closure (range (evenChain n ∘ e)) = ⊤
    rw [e.surjective.range_comp]
    exact evenChain_generates n
  · apply evenChain_faithful
    intro i
    simpa only [Function.comp_apply, e.apply_symm_apply] using h (e.symm i)

end TypeD



section Classification

open Equiv

variable {ι M N V : Type*} [Fintype ι] [AddCommGroup M] [Module ℝ M]
  [FiniteDimensional ℝ M] [AddCommGroup N] [Module ℝ N] [AddCommGroup V] [Module ℂ V]
  {P : RootPairing ι ℝ M N} [P.IsRootSystem] [P.IsCrystallographic] [P.IsReduced]
  {b : P.Base} {ρ : Representation ℂ P.weylGroup V} [Representation.IsIrreducible ρ]

omit [Fintype ι] [FiniteDimensional ℝ M] [P.IsRootSystem] [P.IsReduced] in
private theorem adjacent_of_cartan_ne_zero {i j : b.support} (hij : i ≠ j)
    (h : b.cartanMatrix i j ≠ 0) : AreAdjacentRoots P i j :=
  ⟨b.linearIndependent_pair_of_ne hij, fun hzero ↦ h
    (b.cartanMatrix_apply_eq_zero_iff_pairing.mpr hzero)⟩

omit [Fintype ι] [FiniteDimensional ℝ M] [P.IsRootSystem] [P.IsReduced] in
/-- In a labelled type A base, adjacent roots have consecutive indices. -/
theorem typeA_adjacent_indices {n : ℕ} (e : b.support ≃ Fin n)
    (he : ∀ i j, b.cartanMatrix i j = CartanMatrix.A n (e i) (e j))
    {i j : b.support} (h : AreAdjacentRoots P i j) :
    (e i).val + 1 = (e j).val ∨ (e j).val + 1 = (e i).val := by
  have hij : i ≠ j := by
    intro heq
    subst j
    have hn := h.1.injective.ne (show (0 : Fin 2) ≠ 1 by decide)
    exact hn (by simp)
  have hne : e i ≠ e j := e.injective.ne hij
  have hn : b.cartanMatrix i j ≠ 0 := fun hz ↦
    h.2 (b.cartanMatrix_apply_eq_zero_iff_pairing.mp hz)
  rw [he i j] at hn
  by_contra! hc
  simp [CartanMatrix.A, Matrix.of_apply, hne, hc.1, hc.2] at hn

private theorem consecutive_triangle {n : ℕ} (hn : 2 ≤ n) :
    ∃ i j : Fin n, i.val = 0 ∧ j.val = 1 ∧
      i.succ = j.castSucc ∧ i.succ ≠ i.castSucc ∧ i.succ ≠ j.succ ∧
      i.castSucc ≠ j.succ := by
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨1, by omega⟩
  refine ⟨i, j, rfl, rfl, ?_, ?_, ?_, ?_⟩
  all_goals simp [Fin.ext_iff, i, j]

/-- The type A petite classification holds for the Weyl identification
that sends the specified successive transpositions to the simple reflections. -/
theorem petiteWeylRepresentation_typeA_of_weylEquiv {n : ℕ}
    (e : b.support ≃ Fin n) (he : ∀ i j, b.cartanMatrix i j = CartanMatrix.A n (e i) (e j))
    (q : Perm (Fin (n + 1)) ≃* P.weylGroup)
    (hq : ∀ i : b.support, q (swap (e i).castSucc (e i).succ) = weylGroup.ofIdx P i)
    (hρ : IsPetiteWeylRepresentation P b ρ) :
    Nonempty (Representation.Equiv (ρ.comp q.toMonoidHom)
        (Representation.trivial ℂ (Perm (Fin (n + 1))) ℂ)) ∨
      ∃ j, 2 * (j + 1) ≤ n + 1 ∧ Nonempty (Representation.Equiv
        (ρ.comp q.toMonoidHom) (twoRowDeletionKernel (ι := Fin (n + 1)) j).toRepresentation) := by
  simpa only [Fintype.card_fin] using
    (petiteWeylRepresentation_trivial_or_twoRow hρ q (fun hcard ↦ by
      have hn' := hcard
      rw [Fintype.card_fin] at hn'
      have hn : 2 ≤ n := by omega
      obtain ⟨i, j, hi, hj, hmid, hab, hac, hbc⟩ := consecutive_triangle hn
      let u := e.symm i
      let v := e.symm j
      have hu : e u = i := e.apply_symm_apply i
      have hv : e v = j := e.apply_symm_apply j
      have huv : u ≠ v := fun hx ↦ by
        have heq := congrArg (fun w ↦ (e w).val) hx
        rw [hu, hv, hi, hj] at heq
        omega
      refine ⟨i.succ, i.castSucc, j.succ, u, v, hab, hac, hbc, u.2, v.2,
        adjacent_of_cartan_ne_zero huv ?_, ?_, ?_⟩
      · rw [he, hu, hv]
        have hne : i ≠ j := fun hx ↦ by omega
        simp [CartanMatrix.A, Matrix.of_apply, hne, hi, hj]
      · rw [swap_comm i.succ i.castSucc]
        simpa only [hu] using hq u
      · have heq := hq v
        rw [hv, ← hmid] at heq
        exact heq))

/-- Proposition 9.2 for type A, with the original petite hypothesis.

Blueprint: unitary_shimura.petite_classical_classification
-/
theorem petiteWeylRepresentation_typeA {n : ℕ} (h : TauCeti.HasCartanType P b (.A n))
    (hρ : IsPetiteWeylRepresentation P b ρ) :
    ∃ q : Perm (Fin (n + 1)) ≃* P.weylGroup,
      Nonempty (Representation.Equiv (ρ.comp q.toMonoidHom)
        (Representation.trivial ℂ (Perm (Fin (n + 1))) ℂ)) ∨
      ∃ j, 2 * (j + 1) ≤ n + 1 ∧ Nonempty (Representation.Equiv
        (ρ.comp q.toMonoidHom) (twoRowDeletionKernel (ι := Fin (n + 1)) j).toRepresentation) := by
  obtain ⟨e, he⟩ : ∃ e : b.support ≃ Fin n,
      ∀ i j, b.cartanMatrix i j = CartanMatrix.A n (e i) (e j) := h
  obtain ⟨q, hq⟩ := exists_weylEquiv_typeA P b (n := n) e he
  exact ⟨q, petiteWeylRepresentation_typeA_of_weylEquiv e he q hq hρ⟩

/-- The simple reflections in the signed permutation realization of type B.

Blueprint: unitary_shimura.orthogonal_weyl_petiteness
-/
abbrev typeBStandardSimpleReflection (n : ℕ) (i : Fin (n + 1)) :
    SignedPermutation (Fin (n + 1)) := signedChain n i

/-- The simple reflections in the even signed permutation realization of type D.

Blueprint: unitary_shimura.orthogonal_weyl_petiteness
-/
abbrev typeDStandardSimpleReflection (n : ℕ) (i : Fin (n + 2)) :
    evenSignedPermutation (ι := Fin (n + 2)) := evenChain n i

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 4000000 in
/-- The coordinate type D root set has its ordered base and the
coordinate Weyl identification sends each designated simple even
signed permutation to its simple reflection.

Blueprint: unitary_shimura.type_d_original_cartan
-/
theorem exists_typeD_base_with_signed_reflections
    [FiniteDimensional ℝ M] {n : ℕ} (hn : 3 ≤ n + 2)
    (e : Basis (Fin (n + 2)) ℝ M) (hroots : range P.root = Langlands.RootData.rootSetD e) :
    ∃ (b : P.Base) (s : b.support ≃ Fin (n + 2)),
      (∀ i j, b.cartanMatrix i j = CartanMatrix.D (n + 2) (s i) (s j)) ∧
      ∀ i : b.support, evenSignedPermutationWeylEquiv_of_rootSetD P e hroots
        (typeDStandardSimpleReflection n (s i)) = weylGroup.ofIdx P i := by
  classical
  let F := e.equivFun
  let g (k : Fin (n + 2)) := F.symm (evenRoot n k)
  let C := AddSubmonoid.closure (range g)
  let last := Fin.last (n + 1)
  have hunit (i : Fin (n + 2)) : F.symm (unitVector i) = e i := by
    apply F.injective
    rw [F.apply_symm_apply]
    ext j
    change unitVector i j = e.equivFun (e i) j
    simp only [unitVector, Pi.single_apply, Basis.equivFun_self, eq_comm]
  have hstep (i : Fin (n + 1)) : g i.castSucc = e i.castSucc - e i.succ := by
    simp only [g, evenRoot, Fin.lastCases_castSucc, chainRoot, difference, map_sub, hunit]
  have hfork : g last = e (penultimate n) + e last := by
    simp only [g, last, evenRoot, Fin.lastCases_last, forkRoot, map_add, hunit]
  have hdiff : ∀ (m : ℕ) (q : Fin (n + 2)), q.val = m →
      ∀ p : Fin (n + 2), p.val ≤ m → e p - e q ∈ C := by
    intro m
    induction m with
    | zero =>
      intro q hq p hp
      have he : p = q := Fin.ext (by omega)
      simpa only [he, sub_self] using C.zero_mem
    | succ m ih =>
      intro q hq p hp
      by_cases he : p = q
      · simpa only [he, sub_self] using C.zero_mem
      have hne : p.val ≠ q.val := fun hz ↦ he (Fin.ext hz)
      let i : Fin (n + 1) := ⟨m, by have h := q.isLt; omega⟩
      have hi : i.succ = q := Fin.ext hq.symm
      have hm : e i.castSucc - e i.succ ∈ C := by
        rw [← hstep]
        exact AddSubmonoid.subset_closure (mem_range_self i.castSucc)
      have h := C.add_mem (ih i.castSucc rfl p (by omega)) hm
      rwa [sub_add_sub_cancel, hi] at h
  have hsum (i j : Fin (n + 2)) (hij : i < j) : e i + e j ∈ C := by
    have hi : i.val ≤ (penultimate n).val := by
      have hj := j.isLt
      have hlt : i.val < j.val := hij
      dsimp [penultimate]
      omega
    have hj : j.val ≤ last.val := by
      have hj := j.isLt
      dsimp [last]
      omega
    have hf : e (penultimate n) + e last ∈ C := by
      rw [← hfork]
      exact AddSubmonoid.subset_closure (mem_range_self last)
    have h := C.add_mem (C.add_mem (hdiff _ _ rfl i hi) (hdiff _ _ rfl j hj)) hf
    rw [show (e i - e (penultimate n)) + (e j - e last) + (e (penultimate n) + e last) =
      e i + e j by abel] at h
    exact h
  have hpositive (α : ι) : P.root α ∈ C ∨ -P.root α ∈ C := by
    obtain ⟨i, j, hij, ε, δ, hε, hδ, h⟩ := hroots ▸ mem_range_self α
    rw [h]
    have hab (p q : Fin (n + 2)) : e p - e q ∈ C ∨ -(e p - e q) ∈ C := by
      rcases le_total p.val q.val with hp | hp
      · exact Or.inl (hdiff _ _ rfl p hp)
      · exact Or.inr (by simpa only [neg_sub] using hdiff _ _ rfl q hp)
    have hab' : e i + e j ∈ C := by
      rcases lt_or_gt_of_ne hij with hlt | hlt
      · exact hsum i j hlt
      · simpa only [add_comm] using hsum j i hlt
    rcases hε with rfl | rfl <;> rcases hδ with rfl | rfl
    · exact Or.inl (by simpa only [one_smul] using hab')
    · simpa only [one_smul, neg_one_smul, sub_eq_add_neg] using hab i j
    · simpa only [one_smul, neg_one_smul, sub_eq_add_neg, add_comm] using hab j i
    · exact Or.inr (by simpa only [neg_one_smul, ← neg_add, neg_neg] using hab')
  have hspan : (⊤ : Submodule ℝ M) ≤ Submodule.span ℝ (range g) := by
    have hC : C ≤ (Submodule.span ℝ (range g)).toAddSubmonoid :=
      AddSubmonoid.closure_le.mpr Submodule.subset_span
    rw [← RootPairing.IsRootSystem.span_root_eq_top (P := P), Submodule.span_le]
    rintro _ ⟨α, rfl⟩
    rcases hpositive α with h | h
    · exact hC h
    · change P.root α ∈ Submodule.span ℝ (range g)
      have h' : -P.root α ∈ Submodule.span ℝ (range g) := hC h
      simpa only [neg_neg] using (Submodule.span ℝ (range g)).neg_mem h'
  have hLI : LinearIndependent ℝ g :=
    linearIndependent_of_top_le_span_of_card_eq_finrank hspan (finrank_eq_card_basis e).symm
  have hrange (k : Fin (n + 2)) : g k ∈ range P.root := by
    rw [hroots]
    refine Fin.lastCases ?_ (fun i ↦ ?_) k
    · rw [show g (Fin.last (n + 1)) = e (penultimate n) + e last from hfork]
      exact ⟨penultimate n, last, castSucc_ne_succ (Fin.last n), 1, 1,
        Or.inl rfl, Or.inl rfl, by simp⟩
    · rw [hstep]
      exact ⟨i.castSucc, i.succ, castSucc_ne_succ i, 1, -1,
        Or.inl rfl, Or.inr rfl, by simp [sub_eq_add_neg]⟩
  choose α hα using hrange
  let a : Fin (n + 2) ↪ ι := ⟨α, fun i j h ↦ hLI.injective
    ((hα i).symm.trans ((congrArg P.root h).trans (hα j)))⟩
  have haRoot (k : Fin (n + 2)) : P.root (a k) = g k := hα k
  have ha : P.root ∘ a = g := funext haRoot
  have hC : P.root '' range a = range g := by
    rw [← ha, range_comp]
  let b₀ := RootPairing.Base.mk' P (range a)
    ((linearIndepOn_range_iff a.injective P.root).mpr (ha.symm ▸ hLI))
    (by intro α; rw [hC]; exact hpositive α)
  have hsupport : (b₀.support : Set ι) = range a := by simp [b₀, RootPairing.Base.mk']
  let t : Fin (n + 2) ≃ b₀.support :=
    (Equiv.ofInjective a a.injective).trans (Equiv.setCongr hsupport.symm)
  have ht (i : b₀.support) : a (t.symm i) = (i : ι) :=
    congrArg Subtype.val (t.apply_symm_apply i)
  let w := evenSignedPermutationWeylEquiv_of_rootSetD P e hroots
  let l (k : Fin (n + 2)) := (evenCoroot n k).comp F.toLinearMap
  have hpre (k : Fin (n + 2)) :
      preReflection (P.root (a k)) (l k) =
        (signedBasisLinearEquiv e (evenChain n k) : M →ₗ[ℝ] M) := by
    ext y
    apply F.injective
    rw [preReflection_apply, map_sub, map_smul, haRoot]
    change F y - evenCoroot n k (F y) • F (F.symm (evenRoot n k)) =
      F (F.symm (evenCoordinates _ (evenChain n k) (F y)))
    simp only [F.apply_symm_apply]
    exact (evenChain_action n k (F y)).symm
  have hc (k : Fin (n + 2)) : P.coroot' (a k) = l k := by
    apply Dual.eq_of_preReflection_mapsTo (finite_range P.root)
      (RootPairing.IsRootSystem.span_root_eq_top (P := P))
      (P.coroot_root_two (a k)) (P.mapsTo_reflection_root (a k))
    · change evenCoroot n k (F (P.root (a k))) = 2
      rw [haRoot]
      change evenCoroot n k (F (F.symm (evenRoot n k))) = 2
      rw [F.apply_symm_apply, evenCartan n (by omega)]
      simp [CartanMatrix.D]
    · rw [hpre]
      rintro _ ⟨β, rfl⟩
      exact ⟨P.weylGroupToPerm (w (evenChain n k)) β, by
        rw [← P.weylGroup_apply_root]
        change (RootPairing.Equiv.weightHom P ((w (evenChain n k) : P.weylGroup) : P.Aut))
          (P.root β) = (signedBasisLinearEquiv e (evenChain n k)) (P.root β)
        rw [evenSignedPermutationWeylEquiv_of_rootSetD_weight]⟩
  refine ⟨b₀, t.symm, ?_, ?_⟩
  · intro i j
    apply FaithfulSMul.algebraMap_injective ℤ ℝ
    rw [RootPairing.Base.cartanMatrix, b₀.algebraMap_cartanMatrixIn_apply ℤ,
      ← P.root_coroot'_eq_pairing, ← ht i, ← ht j, hc, haRoot]
    change evenCoroot n (t.symm j) (F (F.symm (evenRoot n (t.symm i)))) = _
    rw [F.apply_symm_apply]
    exact evenCartan n (by omega) (t.symm i) (t.symm j)
  · intro i
    change w (evenChain n (t.symm i)) = weylGroup.ofIdx P (i : ι)
    rw [← ht i]
    apply Subtype.ext
    apply RootPairing.Equiv.weightHom_injective P
    have hReflection (j : ι) :
        RootPairing.Equiv.weightHom P (weylGroup.ofIdx P j : P.Aut) = P.reflection j :=
      RootPairing.Equiv.reflection_weightEquiv P j
    rw [evenSignedPermutationWeylEquiv_of_rootSetD_weight, hReflection]
    apply LinearEquiv.toLinearMap_inj.mp
    rw [← hpre]
    exact LinearMap.ext fun X ↦ by simp only [preReflection_apply, LinearEquiv.coe_coe,
      RootPairing.reflection_apply, hc]

/-- In the coordinate base in rank at least three, the first two
unsigned simple reflections exclude the sign of a triple. -/
theorem typeD_excludesTripleSign_of_standardBase
    {n : ℕ} (hn : 3 ≤ n + 2) (s : b.support ≃ Fin (n + 2))
    (hC : ∀ i j, b.cartanMatrix i j = CartanMatrix.D (n + 2) (s i) (s j))
    (q : evenSignedPermutation (ι := Fin (n + 2)) ≃* P.weylGroup)
    (hq : ∀ i : b.support, q (typeDStandardSimpleReflection n (s i)) = weylGroup.ofIdx P i)
    (hρ : IsPetiteWeylRepresentation P b ρ) :
    ExcludesTripleSign ((ρ.comp q.toMonoidHom).comp
      (evenSignedUnsigned (I := Fin (n + 2)))) := by
  obtain ⟨i, j, hi, hj, hij, h₁, h₂, h₃⟩ := consecutive_triangle (n := n + 1) (by omega)
  let u := s.symm i.castSucc
  let v := s.symm j.castSucc
  have hu : s u = i.castSucc := s.apply_symm_apply _
  have hv : s v = j.castSucc := s.apply_symm_apply _
  have hne : i.castSucc ≠ j.castSucc := fun h ↦ by
    have hh := congrArg Fin.val h
    simp only [Fin.val_castSucc, hi, hj] at hh
    omega
  have huv : u ≠ v := fun h ↦ hne (hu.symm.trans ((congrArg s h).trans hv))
  have hAdj : AreAdjacentRoots P (u : ι) (v : ι) := adjacent_of_cartan_ne_zero huv (by
    have huc : (s u).val = 0 := by rw [hu]; exact hi
    have hvc : (s v).val = 1 := by rw [hv]; exact hj
    have hu₀ : s u = ⟨0, by omega⟩ := Fin.ext huc
    have hv₁ : s v = ⟨1, by omega⟩ := Fin.ext hvc
    rw [hC, hu₀, hv₁]
    by_cases hsmall : n = 1
    · subst n
      norm_num [CartanMatrix.D]
    · have hlarge : 1 + 2 < n + 2 := by omega
      have hnonzero : ¬n + 2 ≤ 2 := by omega
      have hlt : 1 < n := by omega
      norm_num [CartanMatrix.D, hlarge, hnonzero, hlt])
  have hu' : q (evenSignedUnsigned (Equiv.swap i.succ i.castSucc)) =
      weylGroup.ofIdx P u := by
    rw [Equiv.swap_comm i.succ i.castSucc]
    have H := hq u
    rw [hu, typeDStandardSimpleReflection, evenChain, Fin.lastCases_castSucc] at H
    exact H
  have hv' : q (evenSignedUnsigned (Equiv.swap i.succ j.succ)) =
      weylGroup.ofIdx P v := by
    rw [hij]
    have H := hq v
    rw [hv, typeDStandardSimpleReflection, evenChain, Fin.lastCases_castSucc] at H
    exact H
  apply excludesTripleSign_of_single_triple _ h₁ h₂ h₃
  intro x hx hy
  by_contra hnz
  exact (IsPetiteWeylRepresentation.simple_pair P hρ u.property v.property hAdj)
    ((containsRootPairSign_iff_exists_negative_eigenvector P ρ u v).mpr
      ⟨x, hnz, by simpa only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, hu'] using hx,
        by simpa only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, hv'] using hy⟩)

/-- The type B and C classification with the values of the coordinate
isomorphism on the simple reflections.

Blueprint: unitary_shimura.petite_classical_classification
-/
theorem petiteWeylRepresentation_typeBC_with_simple_reflections
    {n : ℕ} {t : TauCeti.DynkinType}
    (ht : t = .B (n + 1) ∨ t = .C (n + 1))
    (e' : b.support ≃ Fin t.rank)
    (he' : ∀ i j, b.cartanMatrix i j = t.cartanMatrix (e' i) (e' j))
    (hρ : IsPetiteWeylRepresentation P b ρ) :
    let hn : t.rank = n + 1 := by rcases ht with rfl | rfl <;> rfl
    ∃ q : SignedPermutation (Fin (n + 1)) ≃* P.weylGroup,
      (∀ i : b.support, q (typeBStandardSimpleReflection n (finCongr hn (e' i))) =
        weylGroup.ofIdx P i) ∧
      (Nonempty (Representation.Equiv (ρ.comp q.toMonoidHom)
        (Representation.trivial ℂ (SignedPermutation (Fin (n + 1))) ℂ)) ∨
      (∃ j, 2 * (j + 1) ≤ n + 1 ∧ Nonempty (Representation.Equiv (ρ.comp q.toMonoidHom)
        ((twoRowDeletionKernel (ι := Fin (n + 1)) j).toRepresentation.comp
          SemidirectProduct.rightHom))) ∨
      ∃ k, k ≤ n + 1 ∧ Nonempty (Representation.Equiv (ρ.comp q.toMonoidHom)
        (signedSubsetRepresentation (ι := Fin (n + 1)) k))) := by
  intro hn
  let e := e'.trans (finCongr hn)
  have he (i j : b.support) :
      b.cartanMatrix i j =
        t.cartanMatrix ((finCongr hn).symm (e i)) ((finCongr hn).symm (e j)) := by
    simpa only [e, Equiv.trans_apply, Equiv.symm_apply_apply] using he' i j
  obtain ⟨q, hq⟩ : ∃ q : SignedPermutation (Fin (n + 1)) ≃* P.weylGroup,
      ∀ i : b.support, q (signedChain n (e i)) = weylGroup.ofIdx P i := by
    have hp (i j : b.support) := pairing_eq_of_hasCartanType P b e' he' i j
    rcases ht with rfl | rfl
    · apply exists_weylEquiv_signedChain P b e 1 2 (by norm_num) (by norm_num)
      intro i j
      rw [signedCartanB, hp]
      rfl
    · apply exists_weylEquiv_signedChain P b e 2 1 (by norm_num) (by norm_num)
      intro i j
      rw [signedCartanC, hp]
      rfl
  refine ⟨q, hq, ?_⟩
  simpa only [Fintype.card_fin] using
    (petiteWeylRepresentation_signed_trivial_or_twoRow_or_subset hρ q (fun hcard ↦ by
      have hn' := hcard
      rw [Fintype.card_fin] at hn'
      have hn : 2 ≤ n := by omega
      obtain ⟨i, j, hi, hj, hmid, hab, hac, hbc⟩ := consecutive_triangle hn
      let u := e.symm i.castSucc
      let v := e.symm j.castSucc
      have hu : e u = i.castSucc := e.apply_symm_apply _
      have hv : e v = j.castSucc := e.apply_symm_apply _
      have hne : i.castSucc ≠ j.castSucc := fun hx ↦ by
        have heq := congrArg Fin.val hx
        simp only [Fin.val_castSucc, hi, hj] at heq
        omega
      have huv : u ≠ v := fun hx ↦ hne (hu.symm.trans ((congrArg e hx).trans hv))
      refine ⟨i.succ, i.castSucc, j.succ, u, v, hab, hac, hbc, u.2, v.2,
        adjacent_of_cartan_ne_zero huv ?_, ?_, ?_⟩
      · rw [he, hu, hv]
        rcases ht with rfl | rfl
        · change CartanMatrix.B (n + 1) i.castSucc j.castSucc ≠ 0
          have hn'' : 1 ≠ n := by omega
          simp [CartanMatrix.B, Matrix.of_apply, hne, hi, hj, hn'']
        · change CartanMatrix.C (n + 1) i.castSucc j.castSucc ≠ 0
          simp [CartanMatrix.C, Matrix.of_apply, hne, hi, hj]
      · rw [swap_comm i.succ i.castSucc]
        simpa [hu, signedChain, unsignedSwap] using hq u
      · have heq := hq v
        rw [hv, signedChain, Fin.lastCases_castSucc, unsignedSwap, ← hmid] at heq
        exact heq) (fun hcard ↦ by
      have hn' := hcard
      rw [Fintype.card_fin] at hn'
      have hn : 1 ≤ n := by omega
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      let i := Fin.last m
      let u := e.symm i.castSucc
      let v := e.symm (Fin.last (m + 1))
      have hu : e u = i.castSucc := e.apply_symm_apply _
      have hv : e v = Fin.last (m + 1) := e.apply_symm_apply _
      have hab : i.castSucc ≠ i.succ := castSucc_ne_succ i
      have hne : i.castSucc ≠ Fin.last (m + 1) := by simpa only [Fin.succ_last, i] using hab
      have huv : u ≠ v := fun hx ↦ hne (hu.symm.trans ((congrArg e hx).trans hv))
      refine ⟨i.castSucc, Fin.last (m + 1), u, v, hne, u.2, v.2,
        adjacent_of_cartan_ne_zero huv ?_, ?_, ?_⟩
      · rw [he, hu, hv]
        rcases ht with rfl | rfl
        · change CartanMatrix.B (m + 2) i.castSucc (Fin.last (m + 1)) ≠ 0
          simp [CartanMatrix.B, Matrix.of_apply, hne, i]
        · change CartanMatrix.C (m + 2) i.castSucc (Fin.last (m + 1)) ≠ 0
          simp [CartanMatrix.C, Matrix.of_apply, hne, i]
      · simpa [hu, signedChain, unsignedSwap, Fin.succ_last, i] using hq u
      · simpa [hv, signedChain, lastFlip] using hq v))

/-- Proposition 9.2 for types B and C, with the original petite hypothesis.

Blueprint: unitary_shimura.petite_classical_classification
-/
theorem petiteWeylRepresentation_typeBC {n : ℕ} {t : TauCeti.DynkinType}
    (ht : t = .B (n + 1) ∨ t = .C (n + 1)) (h : TauCeti.HasCartanType P b t)
    (hρ : IsPetiteWeylRepresentation P b ρ) :
    ∃ q : SignedPermutation (Fin (n + 1)) ≃* P.weylGroup,
      Nonempty (Representation.Equiv (ρ.comp q.toMonoidHom)
        (Representation.trivial ℂ (SignedPermutation (Fin (n + 1))) ℂ)) ∨
      (∃ j, 2 * (j + 1) ≤ n + 1 ∧ Nonempty (Representation.Equiv (ρ.comp q.toMonoidHom)
        ((twoRowDeletionKernel (ι := Fin (n + 1)) j).toRepresentation.comp
          SemidirectProduct.rightHom))) ∨
      ∃ k, k ≤ n + 1 ∧ Nonempty (Representation.Equiv (ρ.comp q.toMonoidHom)
        (signedSubsetRepresentation (ι := Fin (n + 1)) k)) := by
  obtain ⟨e, he⟩ := h
  obtain ⟨q, _, hq⟩ := petiteWeylRepresentation_typeBC_with_simple_reflections ht e he hρ
  exact ⟨q, hq⟩

/-- The type D classification with the values of the even signed
coordinate isomorphism on the simple reflections.

Blueprint: unitary_shimura.petite_classical_classification
-/
theorem petiteWeylRepresentation_typeD_with_simple_reflections {n : ℕ} (hn : 4 ≤ n + 2)
    (e : b.support ≃ Fin (n + 2))
    (he : ∀ i j, b.cartanMatrix i j = CartanMatrix.D (n + 2) (e i) (e j))
    (hρ : IsPetiteWeylRepresentation P b ρ) :
    ∃ q : evenSignedPermutation (ι := Fin (n + 2)) ≃* P.weylGroup,
      (∀ i : b.support, q (typeDStandardSimpleReflection n (e i)) = weylGroup.ofIdx P i) ∧
      let H := evenSignedPermutation (ι := Fin (n + 2))
      let R := ρ.comp q.toMonoidHom
      Nonempty (Representation.Equiv R (Representation.trivial ℂ H ℂ)) ∨
        (∃ j, 2 * (j + 1) ≤ n + 2 ∧ Nonempty (Representation.Equiv R
          ((twoRowDeletionKernel (ι := Fin (n + 2)) j).toRepresentation.comp
            (SemidirectProduct.rightHom.comp H.subtype)))) ∨
        ∃ k, k ≤ n + 2 ∧
          ((2 * k ≠ n + 2 ∧ Nonempty (Representation.Equiv R
            ((signedSubsetRepresentation (ι := Fin (n + 2)) k).comp H.subtype))) ∨
           ∃ (hk : 2 * k = n + 2) (s : ℂ), (s = 1 ∨ s = -1) ∧
             Nonempty (Representation.Equiv R
               (evenSignedSubsetEigenspace (ι := Fin (n + 2)) k
                 (by simpa only [Fintype.card_fin] using hk) s).toRepresentation)) := by
  obtain ⟨q, hq⟩ := exists_weylEquiv_typeD P b hn e he
  let emb : Fin 4 ↪ Fin (n + 2) := Fin.castLEEmb hn
  refine ⟨q, hq, ?_⟩
  simpa only [Fintype.card_fin] using
    (petiteWeylRepresentation_evenSigned_trivial_or_twoRow_or_subset hρ q emb (by
      obtain ⟨i, j, hi, hj, hmid, hab, hac, hbc⟩ := consecutive_triangle (n := n + 1) (by omega)
      let u := e.symm i.castSucc
      let v := e.symm j.castSucc
      have hu : e u = i.castSucc := e.apply_symm_apply _
      have hv : e v = j.castSucc := e.apply_symm_apply _
      have hne : i.castSucc ≠ j.castSucc := fun hx ↦ by
        have heq := congrArg Fin.val hx
        simp only [Fin.val_castSucc, hi, hj] at heq
        omega
      have huv : u ≠ v := fun hx ↦ hne (hu.symm.trans ((congrArg e hx).trans hv))
      refine ⟨i.succ, i.castSucc, j.succ, u, v, hab, hac, hbc, u.2, v.2,
        adjacent_of_cartan_ne_zero huv ?_, ?_, ?_⟩
      · rw [he, hu, hv]
        have hn' : ¬ n + 2 ≤ 2 := by omega
        have hn'' : 1 < n := by omega
        simp [CartanMatrix.D, Matrix.of_apply, hne, hi, hj, hn', hn'']
      · rw [swap_comm i.succ i.castSucc]
        have heq := hq u
        rw [hu, evenChain, Fin.lastCases_castSucc] at heq
        exact heq
      · have heq := hq v
        rw [hv, evenChain, Fin.lastCases_castSucc, ← hmid] at heq
        exact heq))

/-- Proposition 9.2 for type D, with the original petite hypothesis.

Blueprint: unitary_shimura.petite_classical_classification
-/
theorem petiteWeylRepresentation_typeD {n : ℕ} (hn : 4 ≤ n + 2)
    (h : TauCeti.HasCartanType P b (.D (n + 2))) (hρ : IsPetiteWeylRepresentation P b ρ) :
    ∃ q : evenSignedPermutation (ι := Fin (n + 2)) ≃* P.weylGroup,
      let H := evenSignedPermutation (ι := Fin (n + 2))
      let R := ρ.comp q.toMonoidHom
      Nonempty (Representation.Equiv R (Representation.trivial ℂ H ℂ)) ∨
        (∃ j, 2 * (j + 1) ≤ n + 2 ∧ Nonempty (Representation.Equiv R
          ((twoRowDeletionKernel (ι := Fin (n + 2)) j).toRepresentation.comp
            (SemidirectProduct.rightHom.comp H.subtype)))) ∨
        ∃ k, k ≤ n + 2 ∧
          ((2 * k ≠ n + 2 ∧ Nonempty (Representation.Equiv R
            ((signedSubsetRepresentation (ι := Fin (n + 2)) k).comp H.subtype))) ∨
           ∃ (hk : 2 * k = n + 2) (s : ℂ), (s = 1 ∨ s = -1) ∧
             Nonempty (Representation.Equiv R
               (evenSignedSubsetEigenspace (ι := Fin (n + 2)) k
                 (by simpa only [Fintype.card_fin] using hk) s).toRepresentation)) := by
  obtain ⟨e, he⟩ := h
  obtain ⟨q, _, hq⟩ := petiteWeylRepresentation_typeD_with_simple_reflections hn e he hρ
  exact ⟨q, hq⟩

end Classification


section OrthogonalWeylPetiteness

open Equiv Representation

local notation "X[" n "," k "]" => (Set.powersetCard (Fin n) k → ℂ)
local notation "Q[" n "," k "]" => signedSubsetRepresentation (ι := Fin n) k
local notation "U[" n "]" => SemidirectProduct.inr (φ := coordinateSignAction (Fin n))
local notation "D[" n "]" => SemidirectProduct.inl (φ := coordinateSignAction (Fin n))

private theorem swap_classical_eq {I : Type*} [DecidableEq I] (a b : I) :
    @swap I (fun x y ↦ Classical.propDecidable (x = y)) a b = swap a b :=
  congrArg (fun d : DecidableEq I ↦ @swap I d a b) (Subsingleton.elim _ _)

private theorem flip_classical_eq {I : Type*} [DecidableEq I] (a : I) :
    @Pi.mulSingle I (fun _ ↦ ℤˣ) _ (fun x y ↦ Classical.propDecidable (x = y)) a (-1) =
      Pi.mulSingle a (-1 : ℤˣ) :=
  congrArg (fun d : DecidableEq I ↦ @Pi.mulSingle I (fun _ ↦ ℤˣ) _ d a (-1)) (Subsingleton.elim _ _)

private theorem unsignedSubsetRepresentation_eq_signed_inr {n k : ℕ} (g : Perm (Fin n)) :
    unsignedSubsetRepresentation k g = Q[n,k] (U[n] g) := by
  apply LinearMap.ext
  intro v
  funext S
  simp only [signedSubsetRepresentation_apply, SemidirectProduct.left_inr,
    SemidirectProduct.right_inr, subsetSign_one, one_mul]
  rfl

private theorem signedSubset_ordered_consecutive_eq_zero {n k : ℕ} (i j : Fin n)
    (h : i.val + 1 = j.val) (v : X[n+1,k])
    (hi : Q[n+1,k] (U[n+1] (swap i.castSucc i.succ)) v = -v)
    (hj : Q[n+1,k] (U[n+1] (swap j.castSucc j.succ)) v = -v) : v = 0 := by
  have hmid : i.succ = j.castSucc := Fin.ext h
  have hbc : i.succ ≠ j.succ := fun he ↦ by
    have hv := congrArg Fin.val he
    simp only [Fin.val_succ] at hv
    omega
  have hac : i.castSucc ≠ j.succ := fun he ↦ by
    have hv := congrArg Fin.val he
    simp only [Fin.val_castSucc, Fin.val_succ] at hv
    omega
  apply signedSubsetRepresentation_eq_zero_of_adjacent_swaps
    k i.castSucc i.succ j.succ hbc hac v
  · rwa [swap_classical_eq]
  · rwa [swap_classical_eq, hmid]

private theorem signedSubset_consecutive_eq_zero {n k : ℕ} (i j : Fin n)
    (h : i.val + 1 = j.val ∨ j.val + 1 = i.val) (v : X[n+1,k])
    (hi : Q[n+1,k] (U[n+1] (swap i.castSucc i.succ)) v = -v)
    (hj : Q[n+1,k] (U[n+1] (swap j.castSucc j.succ)) v = -v) : v = 0 := by
  rcases h with h | h
  · exact signedSubset_ordered_consecutive_eq_zero i j h v hi hj
  · exact signedSubset_ordered_consecutive_eq_zero j i h v hj hi

private theorem typeB_nonzero_off_diagonal {n : ℕ} {i j : Fin (n + 1)}
    (hne : i ≠ j) (h₀ : CartanMatrix.B (n + 1) i j ≠ 0) :
    i.val + 1 = j.val ∨ j.val + 1 = i.val := by
  by_contra! h
  exact h₀ (by simp [CartanMatrix.B, Matrix.of_apply, hne, h.1, h.2])

private theorem typeB_subset_pair_eq_zero {n k : ℕ}
    (R : Fin (n + 1) → Module.End ℂ X[n+1,k])
    (hchain : ∀ i : Fin n, R i.castSucc = Q[n+1,k] (U[n+1] (swap i.castSucc i.succ)))
    (hend : ∀ i : Fin n, i.val + 1 = n → ∀ v, R i.castSucc v = -v →
      R (Fin.last n) v = -v → v = 0)
    (i j : Fin (n + 1)) (hne : i ≠ j) (h : CartanMatrix.B (n + 1) i j ≠ 0)
    (v : X[n+1,k]) (hi : R i v = -v) (hj : R j v = -v) : v = 0 := by
  have hc := typeB_nonzero_off_diagonal hne h
  revert hc hi hj
  refine Fin.lastCases ?_ (fun i ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j ↦ ?_) j
  · intro _ _ hc
    simp only [Fin.val_last] at hc
    omega
  · intro hi hj hc
    exact hend j (by simp only [Fin.val_castSucc, Fin.val_last] at hc; omega) v hj hi
  · intro hi hj hc
    exact hend i (by simp only [Fin.val_castSucc, Fin.val_last] at hc; omega) v hi hj
  · intro hi hj hc
    rw [hchain i] at hi
    rw [hchain j] at hj
    exact signedSubset_consecutive_eq_zero i j hc v hi hj

private theorem typeD_subset_pair_eq_zero {n k : ℕ} (hn : 4 ≤ n + 2)
    (R : Fin (n + 2) → Module.End ℂ X[n+2,k])
    (hchain : ∀ i : Fin (n + 1), R i.castSucc = Q[n+2,k] (U[n+2] (swap i.castSucc i.succ)))
    (hend : ∀ i : Fin (n + 1), i.val + 1 = n → ∀ v, R i.castSucc v = -v →
      R (Fin.last (n + 1)) v = -v → v = 0)
    (i j : Fin (n + 2)) (hne : i ≠ j) (h : CartanMatrix.D (n + 2) i j ≠ 0)
    (v : X[n+2,k]) (hi : R i v = -v) (hj : R j v = -v) : v = 0 := by
  revert hne h hi hj
  refine Fin.lastCases ?_ (fun i ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j ↦ ?_) j
  · intro hne
    exact (hne rfl).elim
  · intro _ h hi hj
    have hd := evenCartan n (by omega) (Fin.last (n + 1)) j.castSucc
    simp only [evenCoroot, evenRoot, Fin.lastCases_castSucc, Fin.lastCases_last, chainCoroot_fork] at hd
    have hc : j.val + 1 = n := by
      by_contra hv
      rw [if_neg hv] at hd
      exact h (by exact_mod_cast hd.symm)
    exact hend j hc v hj hi
  · intro _ h hi hj
    have hd := evenCartan n (by omega) i.castSucc (Fin.last (n + 1))
    simp only [evenCoroot, evenRoot, Fin.lastCases_castSucc, Fin.lastCases_last, forkCoroot_chain] at hd
    have hc : i.val + 1 = n := by
      by_contra hv
      rw [if_neg hv] at hd
      exact h (by exact_mod_cast hd.symm)
    exact hend i hc v hi hj
  · intro hne h hi hj
    have hd := evenCartan n (by omega) i.castSucc j.castSucc
    simp only [evenCoroot, evenRoot, Fin.lastCases_castSucc, chainCartan] at hd
    have he : CartanMatrix.D (n + 2) i.castSucc j.castSucc = CartanMatrix.A (n + 1) i j := by
      exact_mod_cast hd.symm
    have hij : i ≠ j := fun hv ↦ hne (congrArg Fin.castSucc hv)
    have hc : i.val + 1 = j.val ∨ j.val + 1 = i.val := by
      by_contra! hv
      exact h (by rw [he]; simp [CartanMatrix.A, Matrix.of_apply, hij, hv.1, hv.2])
    rw [hchain i] at hi
    rw [hchain j] at hj
    exact signedSubset_consecutive_eq_zero i j hc v hi hj

theorem typeB_signedSubset_pair_eq_zero {n k : ℕ} (i j : Fin (n + 1))
    (hne : i ≠ j) (h₀ : CartanMatrix.B (n + 1) i j ≠ 0) (v : X[n+1,k])
    (hi : Q[n+1,k] (signedChain n i) v = -v) (hj : Q[n+1,k] (signedChain n j) v = -v) :
    v = 0 := by
  refine typeB_subset_pair_eq_zero (fun u ↦ Q[n+1,k] (signedChain n u)) ?_ ?_ i j hne h₀ v hi hj
  · intro u
    simp only [signedChain, Fin.lastCases_castSucc, unsignedSwap]
  · intro u hu f hswap hflip
    have he : u.succ = Fin.last n := Fin.ext hu
    apply signedSubsetRepresentation_eq_zero_of_swap_flip k u.castSucc u.succ f
    · simpa only [signedChain, Fin.lastCases_castSucc, unsignedSwap, swap_classical_eq] using hswap
    · simpa only [signedChain, Fin.lastCases_last, lastFlip, flip_classical_eq, he] using hflip

theorem typeB_unsignedSubset_pair_eq_zero {n k : ℕ} (i j : Fin (n + 1))
    (hne : i ≠ j) (h₀ : CartanMatrix.B (n + 1) i j ≠ 0) (v : X[n+1,k])
    (hi : unsignedSubsetRepresentation k (signedChain n i).right v = -v)
    (hj : unsignedSubsetRepresentation k (signedChain n j).right v = -v) : v = 0 := by
  refine typeB_subset_pair_eq_zero (fun u ↦ unsignedSubsetRepresentation k (signedChain n u).right)
    ?_ ?_ i j hne h₀ v hi hj
  · intro u
    simpa only [signedChain, Fin.lastCases_castSucc, unsignedSwap, SemidirectProduct.right_inr] using
      (unsignedSubsetRepresentation_eq_signed_inr (k := k) (swap u.castSucc u.succ))
  · intro _ _ f _ hf
    change unsignedSubsetRepresentation k (signedChain n (Fin.last n)).right f = -f at hf
    rw [show (signedChain n (Fin.last n)).right = 1 by simp [signedChain, lastFlip],
      map_one, Module.End.one_apply] at hf
    funext S
    exact CharZero.eq_neg_self_iff.mp (congrFun hf S)

private theorem typeD_signedSubset_pair_eq_zero {n k : ℕ} (hn : 4 ≤ n + 2)
    (i j : Fin (n + 2)) (hne : i ≠ j) (h₀ : CartanMatrix.D (n + 2) i j ≠ 0)
    (v : X[n+2,k])
    (hi : Q[n+2,k] (evenChain n i).val v = -v) (hj : Q[n+2,k] (evenChain n j).val v = -v) :
    v = 0 := by
  refine typeD_subset_pair_eq_zero hn (fun u ↦ Q[n+2,k] (evenChain n u).val)
    ?_ ?_ i j hne h₀ v hi hj
  · intro u
    rw [evenChain, Fin.lastCases_castSucc]
    rfl
  · intro u hu f hswap hfork
    have he : u.succ = penultimate n := Fin.ext hu
    have hbc : u.succ ≠ Fin.last (n + 1) := by
      intro he'
      have hh := congrArg Fin.val he'
      change u.val + 1 = n + 1 at hh
      omega
    have hac : u.castSucc ≠ Fin.last (n + 1) := by
      intro he'
      have hh := congrArg Fin.val he'
      change u.val = n + 1 at hh
      omega
    apply signedSubsetRepresentation_eq_zero_of_swap_twisted_swap
      k u.castSucc u.succ (Fin.last (n + 1)) hbc hac f
    · rw [evenChain, Fin.lastCases_castSucc] at hswap
      exact hswap
    · rw [he]
      rw [evenChain, Fin.lastCases_last] at hfork
      exact hfork

private theorem typeD_unsignedSubset_pair_eq_zero {n k : ℕ} (hn : 4 ≤ n + 2)
    (i j : Fin (n + 2)) (hne : i ≠ j) (h₀ : CartanMatrix.D (n + 2) i j ≠ 0)
    (v : X[n+2,k])
    (hi : unsignedSubsetRepresentation k (evenChain n i).val.right v = -v)
    (hj : unsignedSubsetRepresentation k (evenChain n j).val.right v = -v) : v = 0 := by
  refine typeD_subset_pair_eq_zero hn (fun u ↦ unsignedSubsetRepresentation k (evenChain n u).val.right)
    ?_ ?_ i j hne h₀ v hi hj
  · intro u
    rw [evenChain, Fin.lastCases_castSucc]
    exact unsignedSubsetRepresentation_eq_signed_inr _
  · intro u hu f hswap hfork
    have he : u.succ = penultimate n := Fin.ext hu
    have hbc : u.succ ≠ Fin.last (n + 1) := by
      intro he'
      have hh := congrArg Fin.val he'
      change u.val + 1 = n + 1 at hh
      omega
    have hac : u.castSucc ≠ Fin.last (n + 1) := by
      intro he'
      have hh := congrArg Fin.val he'
      change u.val = n + 1 at hh
      omega
    have h₁ : unsignedSubsetRepresentation k (swap u.castSucc u.succ) f = -f := by
      rw [evenChain, Fin.lastCases_castSucc] at hswap
      exact hswap
    have h₂ : unsignedSubsetRepresentation k (swap u.succ (Fin.last (n + 1))) f = -f := by
      rw [he]
      rw [evenChain, Fin.lastCases_last] at hfork
      exact hfork
    rw [unsignedSubsetRepresentation_eq_signed_inr] at h₁ h₂
    apply signedSubsetRepresentation_eq_zero_of_adjacent_swaps
      k u.castSucc u.succ (Fin.last (n + 1)) hbc hac f
    · rwa [swap_classical_eq]
    · rwa [swap_classical_eq]

private theorem fin_chain_eq_first {m : ℕ} (d : Fin (m + 1) → ℤ)
    (h : ∀ i : Fin m, d i.castSucc = d i.succ) (i : Fin (m + 1)) : d i = d 0 := by
  obtain ⟨i, hi⟩ := i
  induction i with
  | zero => rfl
  | succ i ih =>
    have hi' : i < m := by omega
    exact (h ⟨i, hi'⟩).symm.trans (ih (by omega))

section RootLengths

variable {ι M N : Type*} [Fintype ι] [AddCommGroup M] [Module ℝ M]
  [AddCommGroup N] [Module ℝ N]
  (P : RootPairing ι ℝ M N) [P.IsRootSystem] [P.IsCrystallographic] [P.IsReduced]
  (b : P.Base)

omit [P.IsRootSystem] in
private theorem isEmpty_embeddedG2_of_simple_rootLengths (F : P.RootPositiveForm ℤ)
    (c : ℤ) (hc : 0 < c)
    (h : ∀ i : b.support, F.rootLength (i : ι) = c ∨ F.rootLength (i : ι) = 2 * c) :
    IsEmpty P.EmbeddedG2 := by
  refine ⟨fun S ↦ ?_⟩
  obtain ⟨i, hi, hlong⟩ := F.exists_mem_support_rootLength_eq b S.long
  obtain ⟨j, hj, hshort⟩ := F.exists_mem_support_rootLength_eq b S.short
  have hp := (F.pairingIn_mul_eq_pairingIn_mul_swap S.long S.short).symm
  rw [S.pairingIn_long_short, S.pairingIn_short_long, hlong, hshort] at hp
  have h₁ : F.rootLength i = c ∨ F.rootLength i = 2 * c := h ⟨i, hi⟩
  have h₂ : F.rootLength j = c ∨ F.rootLength j = 2 * c := h ⟨j, hj⟩
  rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂ <;> omega

omit [Fintype ι] [P.IsRootSystem] [P.IsReduced] in
private theorem cartan_symmetrizes_rootLengths (F : P.RootPositiveForm ℤ)
    {m : ℕ} (e : b.support ≃ Fin m) (C : Matrix (Fin m) (Fin m) ℤ)
    (hC : ∀ i j, b.cartanMatrix i j = C (e i) (e j)) (i j : Fin m) :
    C i j * F.rootLength (e.symm j : ι) = C j i * F.rootLength (e.symm i : ι) := by
  have h := (F.pairingIn_mul_eq_pairingIn_mul_swap (e.symm i : ι) (e.symm j : ι)).symm
  change b.cartanMatrix (e.symm i) (e.symm j) * F.rootLength (e.symm j : ι) =
    b.cartanMatrix (e.symm j) (e.symm i) * F.rootLength (e.symm i : ι) at h
  simpa only [hC, e.apply_symm_apply] using h

omit [P.IsRootSystem] in
/-- A root system with the indicated type B Cartan matrix has no
embedded root subsystem of type G₂.

Blueprint: unitary_shimura.orthogonal_weyl_petiteness
-/
theorem isEmpty_embeddedG2_of_typeB_cartan {n : ℕ} (e : b.support ≃ Fin (n + 1))
    (hC : ∀ i j, b.cartanMatrix i j = CartanMatrix.B (n + 1) (e i) (e j)) :
    IsEmpty P.EmbeddedG2 := by
  let F := P.posRootForm ℤ
  cases n with
  | zero =>
    apply isEmpty_embeddedG2_of_simple_rootLengths P b F (F.rootLength (e.symm 0 : ι))
      (F.rootLength_pos _)
    intro i
    have he : e i = 0 := Fin.ext (by have hi := (e i).isLt; change (e i).val = 0; omega)
    have h := congrArg (fun j : Fin 1 ↦ F.rootLength (e.symm j : ι)) he
    rw [e.symm_apply_apply] at h
    exact Or.inl h
  | succ m =>
    let d (i : Fin (m + 2)) := F.rootLength (e.symm i : ι)
    have hsym (i j : Fin (m + 2)) : CartanMatrix.B (m + 2) i j * d j =
        CartanMatrix.B (m + 2) j i * d i :=
      cartan_symmetrizes_rootLengths P b F e _ hC i j
    have hstep (i : Fin m) : d i.castSucc.castSucc = d i.succ.castSucc := by
      have hi := i.isLt
      have h₁ : CartanMatrix.B (m + 2) i.castSucc.castSucc i.succ.castSucc = -1 := by
        simp only [CartanMatrix.B, Matrix.of_apply, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
        split_ifs <;> omega
      have h₂ : CartanMatrix.B (m + 2) i.succ.castSucc i.castSucc.castSucc = -1 := by
        simp only [CartanMatrix.B, Matrix.of_apply, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
        split_ifs <;> omega
      have hh := hsym i.castSucc.castSucc i.succ.castSucc
      rw [h₁, h₂] at hh
      omega
    let j := (Fin.last m).castSucc
    let l := Fin.last (m + 1)
    have hlast : d j = 2 * d l := by
      have h₁ : CartanMatrix.B (m + 2) j l = -2 := by
        simp only [j, l, CartanMatrix.B, Matrix.of_apply, Fin.ext_iff, Fin.val_castSucc, Fin.val_last]
        split_ifs <;> omega
      have h₂ : CartanMatrix.B (m + 2) l j = -1 := by
        simp only [j, l, CartanMatrix.B, Matrix.of_apply, Fin.ext_iff, Fin.val_castSucc, Fin.val_last]
        split_ifs <;> omega
      have hh := hsym j l
      rw [h₁, h₂] at hh
      omega
    have hall (i : Fin (m + 2)) : d i = d l ∨ d i = 2 * d l := by
      refine Fin.lastCases (Or.inl rfl) (fun i ↦ Or.inr ?_) i
      have he := fin_chain_eq_first (fun i : Fin (m + 1) ↦ d i.castSucc) hstep i
      have hj := fin_chain_eq_first (fun i : Fin (m + 1) ↦ d i.castSucc) hstep (Fin.last m)
      exact he.trans (hj.symm.trans hlast)
    apply isEmpty_embeddedG2_of_simple_rootLengths P b F (d l) (F.rootLength_pos _)
    intro i
    simpa only [d, e.symm_apply_apply] using hall (e i)

omit [P.IsRootSystem] in
/-- A root system with the indicated type D Cartan matrix has no
embedded root subsystem of type G₂.

Blueprint: unitary_shimura.orthogonal_weyl_petiteness
-/
theorem isEmpty_embeddedG2_of_typeD_cartan {n : ℕ} (hn : 4 ≤ n + 2)
    (e : b.support ≃ Fin (n + 2))
    (hC : ∀ i j, b.cartanMatrix i j = CartanMatrix.D (n + 2) (e i) (e j)) :
    IsEmpty P.EmbeddedG2 := by
  let F := P.posRootForm ℤ
  let d (i : Fin (n + 2)) := F.rootLength (e.symm i : ι)
  have hsym (i j : Fin (n + 2)) : CartanMatrix.D (n + 2) i j * d j =
      CartanMatrix.D (n + 2) j i * d i :=
    cartan_symmetrizes_rootLengths P b F e _ hC i j
  have hchain (i j : Fin (n + 1)) :
      CartanMatrix.D (n + 2) i.castSucc j.castSucc = CartanMatrix.A (n + 1) i j := by
    have h := evenCartan n (by omega) i.castSucc j.castSucc
    simp only [evenCoroot, evenRoot, Fin.lastCases_castSucc, chainCartan] at h
    exact_mod_cast h.symm
  have hstep (i : Fin n) : d i.castSucc.castSucc = d i.succ.castSucc := by
    have h₁ : CartanMatrix.A (n + 1) i.castSucc i.succ = -1 := by
      simp [CartanMatrix.A, Matrix.of_apply, Fin.ext_iff]
    have h₂ : CartanMatrix.A (n + 1) i.succ i.castSucc = -1 := by
      simp [CartanMatrix.A, Matrix.of_apply, Fin.ext_iff]
    have hh := hsym i.castSucc.castSucc i.succ.castSucc
    rw [hchain, hchain, h₁, h₂] at hh
    omega
  let j : Fin (n + 1) := ⟨n - 1, by omega⟩
  have hj : j.val + 1 = n := by dsimp [j]; omega
  have hfork : d (Fin.last (n + 1)) = d j.castSucc := by
    have h₁ := evenCartan n (by omega) j.castSucc (Fin.last (n + 1))
    have h₂ := evenCartan n (by omega) (Fin.last (n + 1)) j.castSucc
    simp only [evenCoroot, evenRoot, Fin.lastCases_castSucc, Fin.lastCases_last,
      forkCoroot_chain, chainCoroot_fork, if_pos hj] at h₁ h₂
    have h₁' : CartanMatrix.D (n + 2) j.castSucc (Fin.last (n + 1)) = -1 := by exact_mod_cast h₁.symm
    have h₂' : CartanMatrix.D (n + 2) (Fin.last (n + 1)) j.castSucc = -1 := by exact_mod_cast h₂.symm
    have hh := hsym j.castSucc (Fin.last (n + 1))
    rw [h₁', h₂'] at hh
    omega
  have hall (i : Fin (n + 2)) : d i = d 0 := by
    refine Fin.lastCases ?_ (fun i ↦ ?_) i
    · exact hfork.trans (fin_chain_eq_first (fun i : Fin (n + 1) ↦ d i.castSucc) hstep j)
    · exact fin_chain_eq_first (fun i : Fin (n + 1) ↦ d i.castSucc) hstep i
  apply isEmpty_embeddedG2_of_simple_rootLengths P b F (d 0) (F.rootLength_pos _)
  intro i
  exact Or.inl (by simpa only [d, e.symm_apply_apply] using hall (e i))

end RootLengths

section BasedPetiteness

/-- The type B chain reflection is the ordinary adjacent transposition.

Blueprint: unitary_shimura.orthogonal_weyl_petiteness
-/
theorem typeBStandardSimpleReflection_castSucc (n : ℕ) (i : Fin n) :
    typeBStandardSimpleReflection n i.castSucc = ⟨1, Equiv.swap i.castSucc i.succ⟩ := by
  simpa only [typeBStandardSimpleReflection, signedChain, Fin.lastCases_castSucc] using
    (show unsignedSwap n i = ⟨1, Equiv.swap i.castSucc i.succ⟩ by rfl)

/-- The last simple reflection of type B changes the last coordinate's sign.

Blueprint: unitary_shimura.orthogonal_weyl_petiteness
-/
theorem typeBStandardSimpleReflection_last (n : ℕ) :
    typeBStandardSimpleReflection n (Fin.last n) =
      ⟨Pi.mulSingle (Fin.last n) (-1 : ℤˣ), 1⟩ := by
  simpa only [typeBStandardSimpleReflection, signedChain, Fin.lastCases_last] using
    (show lastFlip n = ⟨Pi.mulSingle (Fin.last n) (-1 : ℤˣ), 1⟩ by rfl)

/-- The type D chain reflection is the ordinary adjacent transposition.

Blueprint: unitary_shimura.orthogonal_weyl_petiteness
-/
theorem typeDStandardSimpleReflection_castSucc (n : ℕ) (i : Fin (n + 1)) :
    (typeDStandardSimpleReflection n i.castSucc).val = ⟨1, Equiv.swap i.castSucc i.succ⟩ := by
  simpa only [typeDStandardSimpleReflection, evenChain, Fin.lastCases_castSucc] using
    (show (evenSignedUnsigned (Equiv.swap i.castSucc i.succ)).val =
      ⟨1, Equiv.swap i.castSucc i.succ⟩ by rfl)

/-- The type D fork reflection interchanges the last two coordinates
and changes both signs.

Blueprint: unitary_shimura.orthogonal_weyl_petiteness
-/
theorem typeDStandardSimpleReflection_last (n : ℕ) :
    (typeDStandardSimpleReflection n (Fin.last (n + 1))).val =
      ⟨Pi.mulSingle (Fin.last n).castSucc (-1 : ℤˣ) * Pi.mulSingle (Fin.last (n + 1)) (-1 : ℤˣ),
        Equiv.swap (Fin.last n).castSucc (Fin.last (n + 1))⟩ := by
  simp only [typeDStandardSimpleReflection, evenChain, Fin.lastCases_last, forkSwap,
    Subgroup.coe_mul, doubleFlip, evenSignedUnsigned, MonoidHom.codRestrict_apply, penultimate]
  exact (SemidirectProduct.mk_eq_inl_mul_inr _ _).symm

variable {ι M N : Type*} [Fintype ι] [AddCommGroup M] [Module ℝ M] [FiniteDimensional ℝ M]
  [AddCommGroup N] [Module ℝ N]
  (P : RootPairing ι ℝ M N) [P.IsRootSystem] [P.IsCrystallographic] [P.IsReduced]
  (b : P.Base)

theorem petite_of_labelled_pair_test {m : ℕ} {G V : Type*}
    [Group G] [AddCommGroup V] [Module ℂ V]
    (e : b.support ≃ Fin m) (C : Matrix (Fin m) (Fin m) ℤ)
    (hC : ∀ i j, b.cartanMatrix i j = C (e i) (e j)) (g : Fin m → G)
    (q : G ≃* P.weylGroup) (hq : ∀ i : b.support, q (g (e i)) = weylGroup.ofIdx P i)
    (hG₂ : IsEmpty P.EmbeddedG2) (ρ : Representation ℂ G V)
    (ht : ∀ i j : Fin m, i ≠ j → C i j ≠ 0 → ∀ v : V,
      ρ (g i) v = -v → ρ (g j) v = -v → v = 0) :
    IsPetiteWeylRepresentation P b (ρ.comp q.symm.toMonoidHom) := by
  refine ⟨?_, fun S ↦ (hG₂.false S).elim⟩
  intro i hi j hj ha hz
  let u : b.support := ⟨i, hi⟩
  let w : b.support := ⟨j, hj⟩
  have huw : u ≠ w := by
    intro he
    have hij : i = j := congrArg Subtype.val he
    subst j
    exact (ha.1.injective.ne (show (0 : Fin 2) ≠ 1 by decide)) (by simp)
  have hc : C (e u) (e w) ≠ 0 := fun he ↦ ha.2
    (b.cartanMatrix_apply_eq_zero_iff_pairing.mp ((hC u w).trans he))
  obtain ⟨v, hv, hvi, hvj⟩ := (containsRootPairSign_iff_exists_negative_eigenvector P _ i j).mp hz
  change ρ (q.symm (weylGroup.ofIdx P i)) v = -v at hvi
  change ρ (q.symm (weylGroup.ofIdx P j)) v = -v at hvj
  rw [← (show q (g (e u)) = weylGroup.ofIdx P i from hq u), q.symm_apply_apply] at hvi
  rw [← (show q (g (e w)) = weylGroup.ofIdx P j from hq w), q.symm_apply_apply] at hvj
  exact hv (ht (e u) (e w) (e.injective.ne huw) hc v hvi hvj)

theorem petite_comp_subrepresentation {G V : Type*} [Group G]
    [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ G V}
    (S : Subrepresentation ρ) (f : P.weylGroup →* G)
    (h : IsPetiteWeylRepresentation P b (ρ.comp f)) :
    IsPetiteWeylRepresentation P b (S.toRepresentation.comp f) := by
  have transfer (i j : ι) (hij : ContainsRootPairSign P (S.toRepresentation.comp f) i j) :
      ContainsRootPairSign P (ρ.comp f) i j := by
    obtain ⟨v, hv, hi, hj⟩ :=
      (containsRootPairSign_iff_exists_negative_eigenvector P _ i j).mp hij
    exact (containsRootPairSign_iff_exists_negative_eigenvector P _ i j).mpr
      ⟨v.val, fun hz ↦ hv (Subtype.ext hz), congrArg Subtype.val hi, congrArg Subtype.val hj⟩
  exact ⟨fun i hi j hj ha hz ↦ h.1 i hi j hj ha (transfer i j hz),
    fun T i j hi hj ha hz ↦ h.2 T i j hi hj ha (transfer i j hz)⟩

set_option maxHeartbeats 1200000 in
/-- Under the based type B Weyl identification, the signed subset
representations and the two-row deletion representations pulled
back from the permutation group are petite.

Blueprint: unitary_shimura.orthogonal_weyl_petiteness
-/
theorem exists_typeB_weylEquiv_signedSubset_and_twoRow_petite {n : ℕ}
    (e : b.support ≃ Fin (n + 1))
    (hC : ∀ i j, b.cartanMatrix i j = CartanMatrix.B (n + 1) (e i) (e j)) :
    ∃ q : SignedPermutation (Fin (n + 1)) ≃* P.weylGroup,
      (∀ i : b.support, q (signedChain n (e i)) = weylGroup.ofIdx P i) ∧
      (∀ k, IsPetiteWeylRepresentation P b (Q[n+1,k].comp q.symm.toMonoidHom)) ∧
      (∀ k, IsPetiteWeylRepresentation P b ((twoRowDeletionKernel (ι := Fin (n + 1)) k).toRepresentation.comp
        (SemidirectProduct.rightHom.comp q.symm.toMonoidHom))) := by
  obtain ⟨q, hq⟩ := exists_weylEquiv_signedChain P b e 1 2 (by norm_num) (by norm_num)
    (fun i j ↦ (signedCartanB n (e i) (e j)).trans
      ((pairing_eq_of_hasCartanType P b (t := .B (n + 1)) e hC i j)).symm)
  let hG₂ := isEmpty_embeddedG2_of_typeB_cartan P b e hC
  refine ⟨q, hq, ?_, ?_⟩
  · intro k
    exact petite_of_labelled_pair_test P b e _ hC (signedChain n) q hq hG₂ Q[n+1,k]
      typeB_signedSubset_pair_eq_zero
  · intro k
    apply petite_comp_subrepresentation P b
    have hu := petite_of_labelled_pair_test P b e _ hC (signedChain n) q hq hG₂
      ((unsignedSubsetRepresentation (ι := Fin (n + 1)) (k + 1)).comp SemidirectProduct.rightHom)
      typeB_unsignedSubset_pair_eq_zero
    exact hu

set_option maxHeartbeats 1400000 in
/-- Under the based type D Weyl identification, the even signed
restrictions of signed subset representations, their middle
complement eigenspaces, and the two-row deletion representations
pulled back from the permutation group are petite.

Blueprint: unitary_shimura.orthogonal_weyl_petiteness
-/
theorem exists_typeD_weylEquiv_signedSubset_and_twoRow_petite {n : ℕ} (hn : 4 ≤ n + 2)
    (e : b.support ≃ Fin (n + 2))
    (hC : ∀ i j, b.cartanMatrix i j = CartanMatrix.D (n + 2) (e i) (e j)) :
    ∃ q : evenSignedPermutation (ι := Fin (n + 2)) ≃* P.weylGroup,
      (∀ i : b.support, q (evenChain n (e i)) = weylGroup.ofIdx P i) ∧
      let f := (evenSignedPermutation (ι := Fin (n + 2))).subtype.comp q.symm.toMonoidHom
      (∀ k, IsPetiteWeylRepresentation P b (Q[n+2,k].comp f)) ∧
      (∀ k (hk : 2 * k = Fintype.card (Fin (n + 2))) (a : ℂ),
        IsPetiteWeylRepresentation P b
          ((evenSignedSubsetEigenspace (ι := Fin (n + 2)) k hk a).toRepresentation.comp q.symm.toMonoidHom)) ∧
      (∀ k, IsPetiteWeylRepresentation P b ((twoRowDeletionKernel (ι := Fin (n + 2)) k).toRepresentation.comp
        (SemidirectProduct.rightHom.comp f))) := by
  obtain ⟨q, hq⟩ := exists_weylEquiv_typeD P b hn e hC
  let hG₂ := isEmpty_embeddedG2_of_typeD_cartan P b hn e hC
  let H := evenSignedPermutation (ι := Fin (n + 2))
  have hs (k : ℕ) : IsPetiteWeylRepresentation P b
      ((Q[n+2,k].comp H.subtype).comp q.symm.toMonoidHom) :=
    petite_of_labelled_pair_test P b e _ hC (evenChain n) q hq hG₂
      (Q[n+2,k].comp H.subtype) (typeD_signedSubset_pair_eq_zero hn)
  refine ⟨q, hq, hs, ?_, ?_⟩
  · intro k hk a
    exact petite_comp_subrepresentation P b (evenSignedSubsetEigenspace k hk a) q.symm.toMonoidHom (hs k)
  · intro k
    apply petite_comp_subrepresentation P b
    have hu := petite_of_labelled_pair_test P b e _ hC (evenChain n) q hq hG₂
      ((unsignedSubsetRepresentation (ι := Fin (n + 2)) (k + 1)).comp
        (SemidirectProduct.rightHom.comp H.subtype)) (typeD_unsignedSubset_pair_eq_zero hn)
    exact hu

end BasedPetiteness

end OrthogonalWeylPetiteness

end Langlands.RealCoveringGroups
