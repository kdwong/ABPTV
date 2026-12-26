import LanglandsLean.RepresentationTheory.RealCoveringGroups.RealGroupPointTopology
import LanglandsLean.AlgebraicGroups.Tori.SplitTorusRealPoints
import Mathlib.Algebra.Module.ZMod
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactCartanFiniteness
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CorootReflectionRealPoints

/-! # Generation of the real signs of a split torus by cocharacters -/

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme Opposite
open Langlands.AlgebraicGeometry Langlands.AlgebraicGeometry.AlgHomPointsPresheaf Langlands.Tori
open scoped CategoryTheory.MonObj

namespace Langlands.RealCoveringGroups

local notation "R" => CommRingCat.of ℝ
local notation "S" => specOver ℝ ℝ

attribute [local instance] originalCompactComponentsOver originalCompactComponentsGrpObj originalCompactComponentsTopology

private theorem exists_signHom_of_generates
    {I D : Type*} [Fintype I] [DecidableEq I] [CommGroup D]
    (m : I → D) (hD : ∀ x : D, x ^ 2 = 1)
    (hgen : Subgroup.closure (Set.range m) = ⊤) :
    ∃ f : Multiplicative (I → ZMod 2) →* D, Function.Surjective f ∧
      ∀ i, f (Multiplicative.ofAdd (Pi.single i 1)) = m i := by
  let : Module (ZMod 2) (Additive D) :=
    AddCommGroup.zmodModule (n := 2) (fun x ↦ hD (Additive.toMul x))
  let b := Pi.basisFun (ZMod 2) I
  let l := b.constr (ZMod 2) (fun i ↦ Additive.ofMul (m i))
  let f : Multiplicative (I → ZMod 2) →* D :=
    AddMonoidHom.toMultiplicativeLeft l.toAddMonoidHom
  have hf (i : I) : f (Multiplicative.ofAdd (Pi.single i 1)) = m i := by
    change Additive.toMul (l (Pi.single i 1)) = m i
    rw [← Pi.basisFun_apply, Module.Basis.constr_basis]
    rfl
  have hsurj : Function.Surjective f := by
    intro x
    have hle : Subgroup.closure (Set.range m) ≤ f.range := by
      apply (Subgroup.closure_le _).mpr
      rintro _ ⟨i, rfl⟩
      exact ⟨_, hf i⟩
    rw [hgen] at hle
    exact hle (Subgroup.mem_top x)
  exact ⟨f, hsurj, hf⟩

/-- A generating family of an abelian group of exponent two gives the
coordinate sign basis when the group has at least as many elements as
the corresponding space over (mathbb F_2).

Blueprint: unitary_shimura.projected_cartan_sign_generation
-/
theorem exists_signBasis_of_generates_and_card_le
    {I D : Type*} [Fintype I] [DecidableEq I] [CommGroup D]
    (m : I → D) (hD : ∀ x : D, x ^ 2 = 1)
    (hgen : Subgroup.closure (Set.range m) = ⊤)
    (hcard : 2 ^ Fintype.card I ≤ Nat.card D) :
    ∃ e : Multiplicative (I → ZMod 2) ≃* D,
      ∀ i, e (Multiplicative.ofAdd (Pi.single i 1)) = m i := by
  obtain ⟨f, hsurj, hf⟩ := exists_signHom_of_generates m hD hgen
  have hc : Nat.card (Multiplicative (I → ZMod 2)) = 2 ^ Fintype.card I := by
    rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, Fintype.card_fun, ZMod.card]
  exact ⟨MulEquiv.ofBijective f (hsurj.bijective_of_nat_card_le (hc.symm ▸ hcard)), hf⟩

/-- A family of involutions with independent projected signs generates a
subgroup disjoint from the kernel of the projection.

Blueprint: unitary_shimura.projected_cartan_sign_generation
-/
theorem disjoint_closure_ker_of_independent_involutions
    {I D W : Type*} [Fintype I] [DecidableEq I] [CommGroup D]
    [AddCommGroup W] [Module (ZMod 2) W]
    (m : I → D) (hsq : ∀ i, m i ^ 2 = 1)
    (p : D →* Multiplicative W)
    (hi : LinearIndependent (ZMod 2) (fun i ↦ (p (m i)).toAdd)) :
    Disjoint (Subgroup.closure (Set.range m)) p.ker := by
  let L := Subgroup.closure (Set.range m)
  let m' (i : I) : L := ⟨m i, Subgroup.subset_closure ⟨i, rfl⟩⟩
  have hL (x : L) : x ^ 2 = 1 := by
    apply Subtype.ext
    change (x : D) ^ 2 = 1
    exact (Subgroup.closure_le ((powMonoidHom (α := D) 2).ker)).mpr (by
      rintro _ ⟨i, rfl⟩
      exact hsq i) x.property
  have hg : Subgroup.closure (Set.range m') = ⊤ := by
    apply (Subgroup.map_injective (f := L.subtype) L.subtype_injective)
    rw [MonoidHom.map_closure, ← Set.range_comp, ← MonoidHom.range_eq_map, Subgroup.range_subtype]
    rfl
  obtain ⟨s, hsurj, hs⟩ := exists_signHom_of_generates m' hL hg
  let q : Multiplicative (I → ZMod 2) →* Multiplicative W := p.comp (L.subtype.comp s)
  let F : (I → ZMod 2) →ₗ[ZMod 2] W :=
    (show (I → ZMod 2) →+ W from q.toAdditiveLeft).toZModLinearMap 2
  have hF : F = Fintype.linearCombination (ZMod 2) (fun i ↦ (p (m i)).toAdd) := by
    apply (Pi.basisFun (ZMod 2) I).ext
    intro i
    rw [Pi.basisFun_apply, Fintype.linearCombination_apply_single, one_smul]
    change (p (s (Multiplicative.ofAdd (Pi.single i 1)) : D)).toAdd = _
    rw [hs i]
  have hinj : Function.Injective F := hF.symm ▸
    (linearIndependent_iff_injective_fintypeLinearCombination.mp hi)
  rw [disjoint_iff]
  apply le_antisymm ?_ bot_le
  intro x hx
  have hxL : x ∈ L := hx.1
  obtain ⟨v, hv⟩ := hsurj ⟨x, hxL⟩
  have hv0 : v.toAdd = 0 := by
    apply hinj
    change (p (s v : D)).toAdd = F 0
    rw [hv, map_zero]
    exact hx.2
  have hv1 : v = 1 := hv0
  apply Subgroup.mem_bot.mpr
  exact (congrArg Subtype.val hv).symm.trans (by rw [hv1, map_one]; rfl)

open scoped BigOperators in
/-- A sign character in a coordinate sign basis is given by the sum of
the pairings with the basis signs.

Blueprint: unitary_shimura.projected_cartan_sign_generation
-/
theorem signHom_eq_sum_of_basis_values
    {I D : Type*} [Fintype I] [DecidableEq I] [Group D]
    (u : Multiplicative (I → ZMod 2) →* D) (σ : D →* Multiplicative (ZMod 2))
    (c : I → ZMod 2)
    (hc : ∀ i, (σ (u (Multiplicative.ofAdd (Pi.single i 1)))).toAdd = c i)
    (v : I → ZMod 2) :
    (σ (u (Multiplicative.ofAdd v))).toAdd = ∑ i, v i * c i := by
  let F : (I → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
    (show (I → ZMod 2) →+ ZMod 2 from (σ.comp u).toAdditiveLeft).toZModLinearMap 2
  have hF : F = Fintype.linearCombination (ZMod 2) c := by
    apply (Pi.basisFun (ZMod 2) I).ext
    intro i
    rw [Pi.basisFun_apply, Fintype.linearCombination_apply_single, one_smul]
    exact hc i
  change F v = _
  simp only [hF, Fintype.linearCombination_apply, smul_eq_mul]

end Langlands.RealCoveringGroups
