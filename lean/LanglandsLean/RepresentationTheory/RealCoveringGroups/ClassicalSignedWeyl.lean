import LanglandsLean.AlgebraicGroups.RootData.StandardRootSets
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SignedCoordinateAction
import LanglandsLean.RepresentationTheory.RealCoveringGroups.EvenSignedPermutationGenerators
import Mathlib.LinearAlgebra.RootSystem.Basic
import Mathlib.LinearAlgebra.RootSystem.WeylGroup
import TauCeti.LinearAlgebra.RootSystem.Weyl.Transport

/-!
# Signed permutations and the Weyl groups in standard B, C, and D coordinates

Home node: `unitary_shimura.classical_signed_weyl_groups`.

Every signed permutation preserves the coordinate root set. A linear
automorphism preserving the roots of a finite real root system determines
an automorphism of the root pairing. Coordinate swaps and single-coordinate
sign changes are root reflections, and all other reflections are their
conjugates by signed permutations.
-/

noncomputable section

open scoped Classical BigOperators
open Function Module Set RootPairing
open Langlands.RootData

namespace Langlands.RealCoveringGroups

variable {I J V N : Type*} [Fintype I] [Finite J]
  [AddCommGroup V] [Module ℝ V] [AddCommGroup N] [Module ℝ N]

set_option quotPrecheck false in
local notation "roots[" s "," e "]" =>
  {x | (∃ i, ∃ a : ℝ, (a = 1 ∨ a = -1) ∧ x = (s * a) • e i) ∨
    ∃ i j, i ≠ j ∧ ∃ a b : ℝ, (a = 1 ∨ a = -1) ∧ (b = 1 ∨ b = -1) ∧
      x = a • e i + b • e j}

omit [Finite J] in
private theorem signedBasis_preserves_coordinate_roots (P : RootPairing J ℝ V N)
    (e : Basis I ℝ V) (s : ℝ)
    (hcoords : range P.root = roots[s, e])
    (g : SignedPermutation I) :
    MapsTo (signedBasisLinearEquiv e g) (range P.root) (range P.root) := by
  let c (i : I) : ℝ := ((g.left (g.right i) : ℤ) : ℝ)
  have hc (i : I) : c i = 1 ∨ c i = -1 := by
    rcases Int.units_eq_one_or (g.left (g.right i)) with h | h <;> norm_num [c, h]
  have hsign {a b : ℝ} (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) :
      a * b = 1 ∨ a * b = -1 := by
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> norm_num
  intro x hx
  rw [hcoords] at hx ⊢
  rcases hx with ⟨i, a, ha, rfl⟩ | ⟨i, j, hij, a, b, ha, hb, rfl⟩
  · exact Or.inl ⟨g.right i, a * c i, hsign ha (hc i), by
      rw [map_smul, signedBasisLinearEquiv_apply_basis, smul_smul, mul_assoc]⟩
  · exact Or.inr ⟨g.right i, g.right j, g.right.injective.ne hij,
      a * c i, b * c j, hsign ha (hc i), hsign hb (hc j), by
        rw [map_add, map_smul, map_smul, signedBasisLinearEquiv_apply_basis,
          signedBasisLinearEquiv_apply_basis, smul_smul, smul_smul]⟩

variable (P : RootPairing J ℝ V N) [P.IsRootSystem] (e : Basis I ℝ V)

private def signedRootIndexEquiv
    (hpres : ∀ g : SignedPermutation I,
      MapsTo (signedBasisLinearEquiv e g) (range P.root) (range P.root))
    (g : SignedPermutation I) : Equiv.Perm J := by
  let E := Equiv.ofInjective P.root P.root.injective
  let f := signedBasisLinearEquiv e g
  let h (x : V) : x ∈ range P.root ↔ f x ∈ range P.root := by
    refine ⟨fun hx ↦ hpres g hx, fun hx ↦ ?_⟩
    have he := hpres g⁻¹ hx
    rw [map_inv] at he
    change f.symm (f x) ∈ range P.root at he
    rwa [LinearEquiv.symm_apply_apply] at he
  exact E.trans ((f.toEquiv.subtypeEquiv h).trans E.symm)

omit [Finite J] [P.IsRootSystem] in
private theorem signedRootIndexEquiv_root
    (hpres : ∀ g : SignedPermutation I,
      MapsTo (signedBasisLinearEquiv e g) (range P.root) (range P.root))
    (g : SignedPermutation I) (r : J) :
    P.root (signedRootIndexEquiv P e hpres g r) = signedBasisLinearEquiv e g (P.root r) := by
  let E := Equiv.ofInjective P.root P.root.injective
  change ((E (E.symm _)) : V) = _
  rw [E.apply_symm_apply]
  rfl

private def signedRootHom
    (hpres : ∀ g : SignedPermutation I,
      MapsTo (signedBasisLinearEquiv e g) (range P.root) (range P.root)) :
    SignedPermutation I →* P.Aut where
  toFun g := RootPairing.Equiv.mk' P P (signedBasisLinearEquiv e g)
    (signedRootIndexEquiv P e hpres g) (fun r ↦ (signedRootIndexEquiv_root P e hpres g r).symm)
  map_one' := by
    apply RootPairing.Equiv.weightHom_injective P
    apply LinearEquiv.toLinearMap_inj.mp
    change (signedBasisLinearEquiv e 1 : V →ₗ[ℝ] V) = _
    rw [map_one]
    rfl
  map_mul' g h := by
    apply RootPairing.Equiv.weightHom_injective P
    rw [map_mul (RootPairing.Equiv.weightHom P)]
    apply LinearEquiv.toLinearMap_inj.mp
    change (signedBasisLinearEquiv e (g * h) : V →ₗ[ℝ] V) =
      ((signedBasisLinearEquiv e g * signedBasisLinearEquiv e h : V ≃ₗ[ℝ] V) : V →ₗ[ℝ] V)
    rw [map_mul]

private theorem signedRootHom_weight
    (hpres : ∀ g : SignedPermutation I,
      MapsTo (signedBasisLinearEquiv e g) (range P.root) (range P.root))
    (g : SignedPermutation I) :
    RootPairing.Equiv.weightHom P (signedRootHom P e hpres g) = signedBasisLinearEquiv e g :=
  LinearEquiv.toLinearMap_inj.mp rfl

private theorem signedRootHom_injective
    (hpres : ∀ g : SignedPermutation I,
      MapsTo (signedBasisLinearEquiv e g) (range P.root) (range P.root)) :
    Injective (signedRootHom P e hpres) := by
  intro g h he
  apply signedBasisLinearEquiv_injective e
  simpa only [signedRootHom_weight] using congrArg (RootPairing.Equiv.weightHom P) he

private theorem signedRootHom_eq_reflection
    (hpres : ∀ g : SignedPermutation I,
      MapsTo (signedBasisLinearEquiv e g) (range P.root) (range P.root))
    (r : J) (g : SignedPermutation I) (l : Module.Dual ℝ V) (hl : l (P.root r) = 2)
    (hv : ∀ i, preReflection (P.root r) l (e i) = signedBasisLinearEquiv e g (e i)) :
    signedRootHom P e hpres g = RootPairing.Equiv.reflection P r := by
  have he : preReflection (P.root r) l = (signedBasisLinearEquiv e g : V →ₗ[ℝ] V) :=
    e.ext hv
  have hmaps : MapsTo (preReflection (P.root r) l) (range P.root) (range P.root) := by
    rw [he]
    exact hpres g
  have hc : P.coroot' r = l :=
    Dual.eq_of_preReflection_mapsTo (finite_range P.root)
      (RootPairing.IsRootSystem.span_root_eq_top (P := P))
      (P.coroot_root_two r) (P.mapsTo_reflection_root r) hl hmaps
  apply RootPairing.Equiv.weightHom_injective P
  rw [signedRootHom_weight, RootPairing.Equiv.weightHom_apply,
    RootPairing.Equiv.reflection_weightEquiv]
  apply LinearEquiv.toLinearMap_inj.mp
  rw [← he]
  exact LinearMap.ext (fun x ↦ by simp only [preReflection_apply, LinearEquiv.coe_coe,
    RootPairing.reflection_apply, hc])

private theorem signedRootHom_flip [DecidableEq I]
    (hpres : ∀ g : SignedPermutation I,
      MapsTo (signedBasisLinearEquiv e g) (range P.root) (range P.root))
    (r : J) (i : I) (s : ℝ) (hs : s = 1 ∨ s = 2) (hr : P.root r = s • e i) :
    signedRootHom P e hpres (SemidirectProduct.inl (Pi.mulSingle i (-1 : ℤˣ))) =
      RootPairing.Equiv.reflection P r := by
  let l := (2 / s) • e.coord i
  apply signedRootHom_eq_reflection P e hpres r _ l
  · rw [hr]
    rcases hs with rfl | rfl <;> norm_num [l, Basis.coord_apply]
  · intro j
    rw [hr, signedBasisLinearEquiv_apply_basis]
    rcases hs with rfl | rfl <;> by_cases h : j = i
    all_goals
      simp [l, preReflection_apply, Basis.coord_apply, h, eq_comm (a := i) (b := j)]
    all_goals module

private theorem signedRootHom_swap [DecidableEq I]
    (hpres : ∀ g : SignedPermutation I,
      MapsTo (signedBasisLinearEquiv e g) (range P.root) (range P.root))
    (r : J) (i j : I) (hij : i ≠ j) (hr : P.root r = e i - e j) :
    signedRootHom P e hpres (SemidirectProduct.inr (Equiv.swap i j)) =
      RootPairing.Equiv.reflection P r := by
  let l := e.coord i - e.coord j
  apply signedRootHom_eq_reflection P e hpres r _ l
  · rw [hr]
    norm_num [l, Basis.coord_apply, hij, hij.symm]
  · intro k
    rw [hr, signedBasisLinearEquiv_apply_basis]
    by_cases hki : k = i
    · subst k
      simp [l, preReflection_apply, Basis.coord_apply, hij.symm]
    by_cases hkj : k = j
    · subst k
      simp [l, preReflection_apply, Basis.coord_apply, hij]
    simp [l, preReflection_apply, Basis.coord_apply, Ne.symm hki,
      Ne.symm hkj, Equiv.swap_apply_of_ne_of_ne hki hkj]

private theorem exists_signUnit (a : ℝ) (ha : a = 1 ∨ a = -1) :
    ∃ u : ℤˣ, ((u : ℤ) : ℝ) = a := by
  rcases ha with rfl | rfl
  · exact ⟨1, by norm_num⟩
  · exact ⟨-1, by norm_num⟩

private theorem signedRootHom_range_eq_weylGroup {n : ℕ}
    (e : Basis (Fin (n + 1)) ℝ V) (s : ℝ) (hs : s = 1 ∨ s = 2)
    (hcoords : range P.root = roots[s, e]) :
    (signedRootHom P e (signedBasis_preserves_coordinate_roots P e s hcoords)).range =
      P.weylGroup := by
  let hpres := signedBasis_preserves_coordinate_roots P e s hcoords
  let f := signedRootHom P e hpres
  change f.range = P.weylGroup
  have haxis (i : Fin (n + 1)) : ∃ r, P.root r = s • e i := by
    have hi : s • e i ∈ range P.root := by
      rw [hcoords]
      exact Or.inl ⟨i, 1, Or.inl rfl, by rw [mul_one]⟩
    exact hi
  have hdiff (i j : Fin (n + 1)) (hij : i ≠ j) : ∃ r, P.root r = e i - e j := by
    have h : e i - e j ∈ range P.root := by
      rw [hcoords]
      exact Or.inr ⟨i, j, hij, 1, -1, Or.inl rfl, Or.inr rfl,
        by simp only [one_smul, neg_one_smul, sub_eq_add_neg]⟩
    exact h
  have hflip (i : Fin (n + 1)) :
      ∃ r, P.root r = s • e i ∧
        f (SemidirectProduct.inl (Pi.mulSingle i (-1 : ℤˣ))) =
          RootPairing.Equiv.reflection P r := by
    obtain ⟨r, hr⟩ := haxis i
    exact ⟨r, hr, signedRootHom_flip P e hpres r i s hs hr⟩
  have hswap (i j : Fin (n + 1)) (hij : i ≠ j) :
      ∃ r, P.root r = e i - e j ∧
        f (SemidirectProduct.inr (Equiv.swap i j)) = RootPairing.Equiv.reflection P r := by
    obtain ⟨r, hr⟩ := hdiff i j hij
    exact ⟨r, hr, signedRootHom_swap P e hpres r i j hij hr⟩
  apply le_antisymm
  · have htop : P.weylGroup.comap f = ⊤ := by
      apply signedPermutation_subgroup_eq_top_of_simple_generators n
      · intro i
        have hne : i.castSucc ≠ i.succ := by
          intro he
          have h' := congrArg Fin.val he
          simp only [Fin.val_castSucc, Fin.val_succ] at h'
          omega
        obtain ⟨r, _, hr⟩ := hswap i.castSucc i.succ hne
        change f _ ∈ P.weylGroup
        rw [hr]
        exact P.reflection_mem_weylGroup r
      · obtain ⟨r, _, hr⟩ := hflip (Fin.last n)
        change f _ ∈ P.weylGroup
        rw [hr]
        exact P.reflection_mem_weylGroup r
    rintro _ ⟨g, rfl⟩
    change g ∈ P.weylGroup.comap f
    rw [htop]
    exact Subgroup.mem_top _
  · rw [RootPairing.weylGroup, Subgroup.closure_le]
    rintro _ ⟨r, rfl⟩
    have hconj (g : SignedPermutation (Fin (n + 1))) (r₀ : J)
        (h₀ : RootPairing.Equiv.reflection P r₀ ∈ f.range)
        (hr : signedBasisLinearEquiv e g (P.root r₀) = P.root r) :
        RootPairing.Equiv.reflection P r ∈ f.range := by
      have he : (f g).indexEquiv r₀ = r := P.root.injective
        ((signedRootIndexEquiv_root P e hpres g r₀).trans hr)
      have h := (f g).autCongr_reflection r₀
      rw [he] at h
      have h' : f g * RootPairing.Equiv.reflection P r₀ * (f g)⁻¹ =
          RootPairing.Equiv.reflection P r := by
        rw [mul_assoc]
        exact h
      rw [← h']
      exact f.range.mul_mem (f.range.mul_mem ⟨g, rfl⟩ h₀) (f.range.inv_mem ⟨g, rfl⟩)
    have hroot : P.root r ∈ roots[s, e] := hcoords ▸ mem_range_self r
    rcases hroot with ⟨i, a, ha, hr⟩ | ⟨i, j, hij, a, b, ha, hb, hr⟩
    · obtain ⟨u, hu⟩ := exists_signUnit a ha
      obtain ⟨r₀, hr₀, h₀⟩ := hflip i
      let g : SignedPermutation (Fin (n + 1)) := SemidirectProduct.inl (fun _ ↦ u)
      apply hconj g r₀ ⟨_, h₀⟩
      rw [hr₀, hr, map_smul, signedBasisLinearEquiv_apply_basis, smul_smul]
      simp only [g, SemidirectProduct.right_inl, SemidirectProduct.left_inl,
        Equiv.Perm.one_apply, hu]
    · obtain ⟨u, hu⟩ := exists_signUnit a ha
      have hneg : -b = 1 ∨ -b = -1 := by rcases hb with rfl | rfl <;> norm_num
      obtain ⟨v, hv⟩ := exists_signUnit (-b) hneg
      obtain ⟨r₀, hr₀, h₀⟩ := hswap i j hij
      let g : SignedPermutation (Fin (n + 1)) := SemidirectProduct.inl
        (fun k ↦ if k = i then u else v)
      apply hconj g r₀ ⟨_, h₀⟩
      rw [hr₀, hr, map_sub, signedBasisLinearEquiv_apply_basis,
        signedBasisLinearEquiv_apply_basis]
      simp [g, hu, hv, hij.symm, sub_eq_add_neg]

private def signedPermutationWeylEquiv {n : ℕ}
    (e : Basis (Fin (n + 1)) ℝ V) (s : ℝ) (hs : s = 1 ∨ s = 2)
    (hcoords : range P.root = roots[s, e]) :
    SignedPermutation (Fin (n + 1)) ≃* P.weylGroup := by
  let hpres := signedBasis_preserves_coordinate_roots P e s hcoords
  let f := signedRootHom P e hpres
  have h : f.range = P.weylGroup := signedRootHom_range_eq_weylGroup P e s hs hcoords
  let F := f.codRestrict P.weylGroup (fun g ↦ h ▸ ⟨g, rfl⟩)
  refine MulEquiv.ofBijective F ⟨?_, ?_⟩
  · intro a b he
    exact signedRootHom_injective P e hpres (congrArg Subtype.val he)
  · intro w
    obtain ⟨g, hg⟩ : (w : P.Aut) ∈ f.range := h.symm ▸ w.2
    exact ⟨g, Subtype.ext hg⟩

omit [Fintype I] in
private theorem rootSetB_eq_coordinateRoots (e : Basis I ℝ V) :
    rootSetB e = roots[(1 : ℝ), e] := by
  ext x
  simp only [rootSetB, one_mul]

/-- For a root pairing with the standard type B root set, the actual Weyl
group is identified with the signed permutation group in those coordinates.

Blueprint: unitary_shimura.classical_signed_weyl_groups
-/
def signedPermutationWeylEquiv_of_rootSetB {n : ℕ}
    (e : Basis (Fin (n + 1)) ℝ V) (hroots : range P.root = rootSetB e) :
    SignedPermutation (Fin (n + 1)) ≃* P.weylGroup :=
  signedPermutationWeylEquiv P e 1 (Or.inl rfl) (hroots.trans (rootSetB_eq_coordinateRoots e))

/-- The type B Weyl group identification gives the prescribed action on
the real weight space.

Blueprint: unitary_shimura.classical_signed_weyl_groups
-/
theorem signedPermutationWeylEquiv_of_rootSetB_weight {n : ℕ}
    (e : Basis (Fin (n + 1)) ℝ V) (hroots : range P.root = rootSetB e)
    (g : SignedPermutation (Fin (n + 1))) :
    RootPairing.Equiv.weightHom P
        (signedPermutationWeylEquiv_of_rootSetB P e hroots g : P.Aut) =
      signedBasisLinearEquiv e g :=
  LinearEquiv.toLinearMap_inj.mp rfl

/-- The unsigned transposition in type B is the reflection of the
corresponding difference root.

Blueprint: unitary_shimura.classical_signed_weyl_groups
-/
theorem signedPermutationWeylEquiv_of_rootSetB_swap {n : ℕ}
    (e : Basis (Fin (n + 1)) ℝ V) (hroots : range P.root = rootSetB e)
    (r : J) (i j : Fin (n + 1)) (hij : i ≠ j) (hr : P.root r = e i - e j) :
    signedPermutationWeylEquiv_of_rootSetB P e hroots (SemidirectProduct.inr (Equiv.swap i j)) =
      weylGroup.ofIdx P r := by
  apply Subtype.ext
  exact signedRootHom_swap P e
    (signedBasis_preserves_coordinate_roots P e 1 (hroots.trans (rootSetB_eq_coordinateRoots e)))
    r i j hij hr

/-- The single sign change in type B is the reflection of the
corresponding short root.

Blueprint: unitary_shimura.classical_signed_weyl_groups
-/
theorem signedPermutationWeylEquiv_of_rootSetB_flip {n : ℕ}
    (e : Basis (Fin (n + 1)) ℝ V) (hroots : range P.root = rootSetB e)
    (r : J) (i : Fin (n + 1)) (hr : P.root r = e i) :
    signedPermutationWeylEquiv_of_rootSetB P e hroots (SemidirectProduct.inl (Pi.mulSingle i (-1 : ℤˣ))) =
      weylGroup.ofIdx P r := by
  apply Subtype.ext
  exact signedRootHom_flip P e
    (signedBasis_preserves_coordinate_roots P e 1 (hroots.trans (rootSetB_eq_coordinateRoots e)))
    r i 1 (Or.inl rfl) (by simpa only [one_smul] using hr)

/-- For a root pairing with the standard type C root set, the actual Weyl
group is identified with the signed permutation group in those coordinates.

Blueprint: unitary_shimura.classical_signed_weyl_groups
-/
def signedPermutationWeylEquiv_of_rootSetC {n : ℕ}
    (e : Basis (Fin (n + 1)) ℝ V) (hroots : range P.root = rootSetC e) :
    SignedPermutation (Fin (n + 1)) ≃* P.weylGroup :=
  signedPermutationWeylEquiv P e 2 (Or.inr rfl) hroots

/-- The type C Weyl group identification gives the prescribed action on
the real weight space.

Blueprint: unitary_shimura.classical_signed_weyl_groups
-/
theorem signedPermutationWeylEquiv_of_rootSetC_weight {n : ℕ}
    (e : Basis (Fin (n + 1)) ℝ V) (hroots : range P.root = rootSetC e)
    (g : SignedPermutation (Fin (n + 1))) :
    RootPairing.Equiv.weightHom P
        (signedPermutationWeylEquiv_of_rootSetC P e hroots g : P.Aut) =
      signedBasisLinearEquiv e g :=
  LinearEquiv.toLinearMap_inj.mp rfl

/-- Under the signed coordinate identification, the unsigned transposition
is the reflection of the corresponding type C difference root.

Blueprint: unitary_shimura.classical_signed_weyl_groups
-/
theorem signedPermutationWeylEquiv_of_rootSetC_swap {n : ℕ}
    (e : Basis (Fin (n + 1)) ℝ V) (hroots : range P.root = rootSetC e)
    (r : J) (i j : Fin (n + 1)) (hij : i ≠ j) (hr : P.root r = e i - e j) :
    signedPermutationWeylEquiv_of_rootSetC P e hroots (SemidirectProduct.inr (Equiv.swap i j)) =
      weylGroup.ofIdx P r := by
  apply Subtype.ext
  exact signedRootHom_swap P e (signedBasis_preserves_coordinate_roots P e 2 hroots) r i j hij hr

/-- Under the signed coordinate identification, a sign change is the
reflection of the corresponding type C long root.

Blueprint: unitary_shimura.classical_signed_weyl_groups
-/
theorem signedPermutationWeylEquiv_of_rootSetC_flip {n : ℕ}
    (e : Basis (Fin (n + 1)) ℝ V) (hroots : range P.root = rootSetC e)
    (r : J) (i : Fin (n + 1)) (hr : P.root r = (2 : ℝ) • e i) :
    signedPermutationWeylEquiv_of_rootSetC P e hroots (SemidirectProduct.inl (Pi.mulSingle i (-1 : ℤˣ))) =
      weylGroup.ofIdx P r := by
  apply Subtype.ext
  exact signedRootHom_flip P e (signedBasis_preserves_coordinate_roots P e 2 hroots) r i 2 (Or.inr rfl) hr


omit [Finite J] [P.IsRootSystem] in
private theorem signedBasis_preserves_rootSetD (hroots : range P.root = rootSetD e)
    (g : SignedPermutation I) :
    MapsTo (signedBasisLinearEquiv e g) (range P.root) (range P.root) := by
  intro x hx
  rw [hroots] at hx ⊢
  obtain ⟨i, j, hij, a, b, ha, hb, rfl⟩ := hx
  let c (k : I) : ℝ := ((g.left (g.right k) : ℤ) : ℝ)
  have hsign (k : I) (t : ℝ) (ht : t = 1 ∨ t = -1) :
      t * c k = 1 ∨ t * c k = -1 := by
    rcases Int.units_eq_one_or (g.left (g.right k)) with hk | hk <;>
      rcases ht with rfl | rfl <;> norm_num [c, hk]
  exact ⟨g.right i, g.right j, g.right.injective.ne hij, a * c i, b * c j,
    hsign i a ha, hsign j b hb, by
      rw [map_add, map_smul, map_smul, signedBasisLinearEquiv_apply_basis,
        signedBasisLinearEquiv_apply_basis, smul_smul, smul_smul]⟩

private theorem signedRootHom_signedSwap
    (hpres : ∀ g : SignedPermutation I,
      MapsTo (signedBasisLinearEquiv e g) (range P.root) (range P.root))
    (r : J) (i j : I) (hij : i ≠ j) (a b : ℝ)
    (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1)
    (hr : P.root r = a • e i + b • e j) (u : ℤˣ) (hu : ((u : ℤ) : ℝ) = -(a * b)) :
    signedRootHom P e hpres
      (SemidirectProduct.inl (Pi.mulSingle i u * Pi.mulSingle j u) *
        SemidirectProduct.inr (Equiv.swap i j)) = RootPairing.Equiv.reflection P r := by
  let ε : I → ℤˣ := Pi.mulSingle i u * Pi.mulSingle j u
  let g : SignedPermutation I := SemidirectProduct.inl ε * SemidirectProduct.inr (Equiv.swap i j)
  change signedRootHom P e hpres g = RootPairing.Equiv.reflection P r
  let l := a • e.coord i + b • e.coord j
  apply signedRootHom_eq_reflection P e hpres r g l
  · rw [hr]
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
      norm_num [l, Basis.coord_apply, hij, hij.symm]
  · intro k
    rw [hr, signedBasisLinearEquiv_apply_basis]
    by_cases hki : k = i
    · subst k
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
        simp [l, g, ε, hu, preReflection_apply, Basis.coord_apply, hij.symm,
          SemidirectProduct.mul_left, SemidirectProduct.mul_right]
    by_cases hkj : k = j
    · subst k
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
        simp [l, g, ε, hu, preReflection_apply, Basis.coord_apply, hij,
          SemidirectProduct.mul_left, SemidirectProduct.mul_right]
    simp [l, g, ε, preReflection_apply, Basis.coord_apply, Ne.symm hki,
      Ne.symm hkj, Equiv.swap_apply_of_ne_of_ne hki hkj,
      SemidirectProduct.mul_left, SemidirectProduct.mul_right]


private theorem evenSignedRootHom_map_eq_weylGroup [Nonempty I]
    (hroots : range P.root = rootSetD e) :
    (evenSignedPermutation (ι := I)).map
      (signedRootHom P e (signedBasis_preserves_rootSetD P e hroots)) = P.weylGroup := by
  let hpres := signedBasis_preserves_rootSetD P e hroots
  let f := signedRootHom P e hpres
  let l : (I → ℤˣ) →* SignedPermutation I := SemidirectProduct.inl
  let p : Equiv.Perm I →* SignedPermutation I := SemidirectProduct.inr
  let H := P.weylGroup.comap f
  change evenSignedPermutation.map f = P.weylGroup
  have hs (i j : I) : p (Equiv.swap i j) ∈ H := by
    change f (p (Equiv.swap i j)) ∈ P.weylGroup
    by_cases hij : i = j
    · subst j
      rw [Equiv.swap_self]
      change f (p 1) ∈ P.weylGroup
      rw [map_one, map_one]
      exact P.weylGroup.one_mem
    · have h : e i - e j ∈ range P.root := by
        rw [hroots]
        exact ⟨i, j, hij, 1, -1, Or.inl rfl, Or.inr rfl,
          by simp only [one_smul, neg_one_smul, sub_eq_add_neg]⟩
      obtain ⟨r, hr⟩ := h
      rw [signedRootHom_swap P e hpres r i j hij hr]
      exact P.reflection_mem_weylGroup r
  have hf (i j : I) : l (Pi.mulSingle i (-1 : ℤˣ) * Pi.mulSingle j (-1 : ℤˣ)) ∈ H := by
    by_cases hij : i = j
    · subst j
      rw [← Pi.mulSingle_mul, neg_mul_neg, one_mul, Pi.mulSingle_one, map_one]
      exact H.one_mem
    · have h : e i + e j ∈ range P.root := by
        rw [hroots]
        exact ⟨i, j, hij, 1, 1, Or.inl rfl, Or.inl rfl, by simp⟩
      obtain ⟨r, hr⟩ := h
      let t := p (Equiv.swap i j)
      let x := l (Pi.mulSingle i (-1 : ℤˣ) * Pi.mulSingle j (-1 : ℤˣ))
      change x ∈ H
      have hx : x * t ∈ H := by
        change f (x * t) ∈ P.weylGroup
        have he := signedRootHom_signedSwap P e hpres r i j hij 1 1
          (Or.inl rfl) (Or.inl rfl) (by simpa using hr) (-1) (by norm_num)
        rw [show f (x * t) = RootPairing.Equiv.reflection P r from he]
        exact P.reflection_mem_weylGroup r
      have hxt := H.mul_mem hx (H.inv_mem (hs i j))
      change (x * t) * t⁻¹ ∈ H at hxt
      simpa only [mul_assoc, mul_inv_cancel, mul_one] using hxt
  apply le_antisymm
  · rintro w ⟨g, hg, rfl⟩
    exact evenSignedPermutation_le_of_swaps_doubleFlips H hs hf hg
  · rw [RootPairing.weylGroup, Subgroup.closure_le]
    rintro _ ⟨r, rfl⟩
    have h : P.root r ∈ rootSetD e := hroots ▸ mem_range_self r
    obtain ⟨i, j, hij, a, b, ha, hb, hr⟩ := h
    have hsign : -(a * b) = 1 ∨ -(a * b) = -1 := by
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> norm_num
    obtain ⟨u, hu⟩ := exists_signUnit (-(a * b)) hsign
    let ε : I → ℤˣ := Pi.mulSingle i u * Pi.mulSingle j u
    let g := l ε * p (Equiv.swap i j)
    refine ⟨g, (totalCoordinateSign_eq_one_iff_prod g).mpr ?_,
      signedRootHom_signedSwap P e hpres r i j hij a b ha hb hr u hu⟩
    have hu₂ : u * u = 1 := by
      rcases Int.units_eq_one_or u with he | he <;> simp [he]
    simp [g, l, p, ε, SemidirectProduct.mul_left, Finset.prod_mul_distrib, hu₂]

/-- For a root pairing with the standard type D root set, the actual Weyl
group is identified with the even signed permutation group.

Blueprint: unitary_shimura.classical_signed_weyl_groups
-/
def evenSignedPermutationWeylEquiv_of_rootSetD [Nonempty I]
    (hroots : range P.root = rootSetD e) :
    (evenSignedPermutation (ι := I)) ≃* P.weylGroup := by
  let hpres := signedBasis_preserves_rootSetD P e hroots
  let f := signedRootHom P e hpres
  have h : evenSignedPermutation.map f = P.weylGroup :=
    evenSignedRootHom_map_eq_weylGroup P e hroots
  let F := (f.comp evenSignedPermutation.subtype).codRestrict P.weylGroup
    (fun g ↦ h ▸ ⟨g.1, g.2, rfl⟩)
  refine MulEquiv.ofBijective F ⟨?_, ?_⟩
  · intro g k he
    exact Subtype.ext (signedRootHom_injective P e hpres (congrArg Subtype.val he))
  · intro w
    obtain ⟨g, hg, hw⟩ : (w : P.Aut) ∈ evenSignedPermutation.map f := h.symm ▸ w.2
    exact ⟨⟨g, hg⟩, Subtype.ext hw⟩

/-- The type D Weyl group identification gives the prescribed action on
the real weight space.

Blueprint: unitary_shimura.classical_signed_weyl_groups
-/
theorem evenSignedPermutationWeylEquiv_of_rootSetD_weight [Nonempty I]
    (hroots : range P.root = rootSetD e) (g : evenSignedPermutation (ι := I)) :
    RootPairing.Equiv.weightHom P
        (evenSignedPermutationWeylEquiv_of_rootSetD P e hroots g : P.Aut) =
      signedBasisLinearEquiv e g :=
  LinearEquiv.toLinearMap_inj.mp rfl

end Langlands.RealCoveringGroups
