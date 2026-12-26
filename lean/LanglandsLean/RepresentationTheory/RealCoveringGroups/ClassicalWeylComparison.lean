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
specified base. The auxiliary coordinate formulae in
ClassicalWeylCoordinates are deliberately unmarked.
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

def ClassicalWeylCoordinates.unitVector {I : Type*} [DecidableEq I] (i : I) : I → ℝ :=
  Pi.single i 1

open ClassicalWeylCoordinates

def ClassicalWeylCoordinates.difference {I : Type*} [DecidableEq I] (a b : I) : I → ℝ :=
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

def ClassicalWeylCoordinates.chainRoot (n : ℕ) (i : Fin n) : Fin (n + 1) → ℝ :=
  difference i.castSucc i.succ

private def chainCoroot (n : ℕ) (j : Fin n) : (Fin (n + 1) → ℝ) →ₗ[ℝ] ℝ :=
  coord j.castSucc - coord j.succ

theorem ClassicalWeylCoordinates.chainCartan (n : ℕ) (i j : Fin n) :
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
theorem ClassicalWeylCoordinates.pairing_eq_of_hasCartanType {t : TauCeti.DynkinType}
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

open ClassicalWeylCoordinates

section Signed

open Equiv

def ClassicalWeylCoordinates.lastFlip (n : ℕ) : SignedPermutation (Fin (n + 1)) :=
  SemidirectProduct.inl (Pi.mulSingle (Fin.last n) (-1 : ℤˣ))

def ClassicalWeylCoordinates.unsignedSwap (n : ℕ) (i : Fin n) : SignedPermutation (Fin (n + 1)) :=
  SemidirectProduct.inr (swap i.castSucc i.succ)

def ClassicalWeylCoordinates.signedChain (n : ℕ) : Fin (n + 1) → SignedPermutation (Fin (n + 1)) :=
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

theorem ClassicalWeylCoordinates.castSucc_ne_succ {n : ℕ} (i : Fin n) : i.castSucc ≠ i.succ := by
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

theorem ClassicalWeylCoordinates.signedCartanB (n : ℕ) (i j : Fin (n + 1)) :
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

theorem ClassicalWeylCoordinates.signedCartanC (n : ℕ) (i j : Fin (n + 1)) :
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

theorem ClassicalWeylCoordinates.exists_weylEquiv_signedChain {n : ℕ}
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

def ClassicalWeylCoordinates.penultimate (n : ℕ) : Fin (n + 2) := (Fin.last n).castSucc

def ClassicalWeylCoordinates.forkRoot (n : ℕ) : Fin (n + 2) → ℝ :=
  unitVector (penultimate n) + unitVector (Fin.last (n + 1))

private def forkCoroot (n : ℕ) : (Fin (n + 2) → ℝ) →ₗ[ℝ] ℝ :=
  coord (penultimate n) + coord (Fin.last (n + 1))

def ClassicalWeylCoordinates.doubleFlip {I : Type*} [DecidableEq I] (a b : I) : SignedPermutation I :=
  SemidirectProduct.inl (Pi.mulSingle a (-1 : ℤˣ) * Pi.mulSingle b (-1 : ℤˣ))

private theorem doubleFlip_even {I : Type*} [Fintype I] [DecidableEq I] (a b : I) :
    doubleFlip a b ∈ evenSignedPermutation := by
  change subsetSign (Pi.mulSingle a (-1 : ℤˣ) * Pi.mulSingle b (-1 : ℤˣ)) Finset.univ = 1
  rw [subsetSign_mul, subsetSign_flip, subsetSign_flip]
  simp

def ClassicalWeylCoordinates.forkSwap (n : ℕ) : evenSignedPermutation (ι := Fin (n + 2)) :=
  ⟨doubleFlip (penultimate n) (Fin.last (n + 1)), doubleFlip_even _ _⟩ *
    evenSignedUnsigned (swap (penultimate n) (Fin.last (n + 1)))

def ClassicalWeylCoordinates.evenChain (n : ℕ) : Fin (n + 2) → evenSignedPermutation (ι := Fin (n + 2)) :=
  Fin.lastCases (forkSwap n) (fun i ↦ evenSignedUnsigned (swap i.castSucc i.succ))

def ClassicalWeylCoordinates.evenRoot (n : ℕ) : Fin (n + 2) → Fin (n + 2) → ℝ :=
  Fin.lastCases (forkRoot n) (chainRoot (n + 1))

def ClassicalWeylCoordinates.evenCoroot (n : ℕ) : Fin (n + 2) → (Fin (n + 2) → ℝ) →ₗ[ℝ] ℝ :=
  Fin.lastCases (forkCoroot n) (chainCoroot (n + 1))

def ClassicalWeylCoordinates.evenCoordinates (I : Type*) [Fintype I] :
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

theorem ClassicalWeylCoordinates.evenChain_action (n : ℕ) (j : Fin (n + 2)) (x : Fin (n + 2) → ℝ) :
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

theorem ClassicalWeylCoordinates.forkCoroot_chain (n : ℕ) (i : Fin (n + 1)) :
    forkCoroot n (chainRoot (n + 1) i) = if i.val + 1 = n then -1 else 0 := by
  simp only [forkCoroot, chainRoot, coord, difference, unitVector, LinearMap.add_apply,
    LinearMap.proj_apply, Pi.sub_apply, Pi.single_apply, penultimate]
  split_ifs <;> (try norm_num) <;>
    simp only [Fin.ext_iff, Fin.val_castSucc, Fin.val_succ, Fin.val_last] at * <;> omega

theorem ClassicalWeylCoordinates.chainCoroot_fork (n : ℕ) (i : Fin (n + 1)) :
    chainCoroot (n + 1) i (forkRoot n) = if i.val + 1 = n then -1 else 0 := by
  simp only [chainCoroot, forkRoot, coord, unitVector, LinearMap.sub_apply,
    LinearMap.proj_apply, Pi.add_apply, Pi.single_apply, penultimate]
  split_ifs <;> (try norm_num) <;>
    simp only [Fin.ext_iff, Fin.val_castSucc, Fin.val_succ, Fin.val_last] at * <;> omega

theorem ClassicalWeylCoordinates.evenCartan (n : ℕ) (hn : 3 ≤ n + 2) (i j : Fin (n + 2)) :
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

end Langlands.RealCoveringGroups
