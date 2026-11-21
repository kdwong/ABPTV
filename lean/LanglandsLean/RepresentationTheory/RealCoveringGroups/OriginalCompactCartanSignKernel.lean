import Mathlib.LinearAlgebra.FreeModule.ModN
import Mathlib.Data.Fintype.EquivFin
import Mathlib.SetTheory.Cardinal.Finite
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SplitCartanRank
import LanglandsLean.AlgebraicGroups.Tori.SplitTorusRealPoints
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-! # The kernel of sign evaluation without an integral realization

For a split real torus the number of square-one points is at least two
raised to the dimension of its tangent space. Consequently a surjective
evaluation of a lattice of that rank at minus one has kernel twice the lattice.
-/

noncomputable section

namespace Langlands.RealCoveringGroups

/-- A surjective sign evaluation from a free lattice of rank $r$ onto a group
of exponent two and order at least $2^r$ has kernel the doubled lattice. -/
theorem signHom_eq_one_iff_of_card_ge
    {L M : Type*} [AddCommGroup L] [Module.Free ℤ L] [Module.Finite ℤ L]
    [Group M] [Finite M] (s : Multiplicative L →* M) (hs : Function.Surjective s)
    (hsq : ∀ m : M, m ^ 2 = 1) (hcard : 2 ^ Module.finrank ℤ L ≤ Nat.card M)
    (x : L) : s (Multiplicative.ofAdd x) = 1 ↔ ∃ y : L, (2 : ℤ) • y = x := by
  classical
  let f : L →+ Additive M := s.toAdditiveRight
  have h2 (y : L) : 2 • f y = 0 := hsq (s (Multiplicative.ofAdd y))
  let g : ModN L 2 →+ Additive M := ModN.liftEquiv.symm ⟨f, h2⟩
  have hfg (y : L) : g (ModN.mkQ 2 y) = f y := by
    have he := congrArg Subtype.val (ModN.liftEquiv.apply_symm_apply ⟨f, h2⟩)
    exact DFunLike.congr_fun he y
  have hgs : Function.Surjective g := by
    intro m
    obtain ⟨y, hy⟩ := hs m.toMul
    exact ⟨ModN.mkQ 2 y.toAdd, (hfg y.toAdd).trans hy⟩
  let : Fintype (ModN L 2) := Fintype.ofFinite _
  let : Fintype (Additive M) := Fintype.ofFinite _
  have hcard' : Fintype.card (ModN L 2) = Fintype.card (Additive M) := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, ModN.natCard_eq]
    apply le_antisymm hcard
    change Nat.card (Additive M) ≤ _
    simpa only [ModN.natCard_eq] using Nat.card_le_card_of_surjective g hgs
  have hgi : Function.Injective g := hgs.injective_of_finite (Fintype.equivOfCardEq hcard')
  change f x = 0 ↔ _
  rw [← hfg x, ← g.map_zero, hgi.eq_iff]
  change (Submodule.Quotient.mk x : ModN L 2) = 0 ↔ _
  exact Submodule.Quotient.mk_eq_zero (p := LinearMap.range (LinearMap.lsmul ℤ L 2)) (x := x)

open _root_.AlgebraicGeometry CategoryTheory Opposite _root_.AlgebraicGeometry.Scheme
open Langlands.AlgebraicGeometry Langlands.Tori
open scoped CategoryTheory.MonObj

local notation "R" => CommRingCat.of ℝ
local notation "S" => Spec R
local notation "pt" => specOver ℝ ℝ

local instance signKernelOver (T : Grp (Over S)) : T.X.left.Over S := ⟨T.X.hom⟩
local instance signKernelGrp (T : Grp (Over S)) : GrpObj (T.X.left.asOver S) := T.grp
local instance signKernelSmooth (T : Grp (Over S)) [h : Smooth T.X.hom] :
    Smooth (T.X.left ↘ S) := h

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1500000 in
/-- The square-one subgroup of a split real torus has at least $2^d$
elements, where $d$ is the dimension of the tangent space at the identity. -/
theorem pow_realPointsDimension_le_natCard_of_square_one
    (T : Grp (Over S)) [IsAffine T.X.left] [Smooth T.X.hom]
    (hT : IsSplitTorus ℝ T)
    (N : Subgroup (pt ⟶ T.X)) (hN : ∀ x, x ∈ N ↔ x ^ 2 = 1) :
    2 ^ realPointsDimension T.X.left ≤ Nat.card N := by
  obtain ⟨L, hfree, ⟨e⟩⟩ := hT
  have hmodule : L.obj.isModule = AddCommGroup.toIntModule (↑L : Type) := Subsingleton.elim _ _
  have hfree' := hmodule ▸ hfree
  have hfinite : Module.Finite ℤ L := inferInstance
  have hfinite' := hmodule ▸ hfinite
  let : Module ℤ (↑L : Type) := AddCommGroup.toIntModule _
  let : Module.Free ℤ (↑L : Type) := hfree'
  let : Module.Finite ℤ (↑L : Type) := hfinite'
  let r := Module.finrank ℤ (↑L : Type)
  let b : Module.Basis (Fin r) ℤ (↑L : Type) := Module.finBasis ℤ _
  let : Smooth (T.X.left ↘ S) := inferInstanceAs (Smooth T.X.hom)
  have hr : realPointsDimension T.X.left ≤ r :=
    realPointsDimension_le_of_splitCartan_basis T.X.left b e
  have hsign : Nat.card (rootsOfUnity 2 ℝ) = 2 :=
    (show IsPrimitiveRoot (-1 : ℝ) 2 from IsPrimitiveRoot.neg_one 0 (by decide)).card_rootsOfUnity
  have hc : Nat.card N = 2 ^ r := by
    rw [Nat.card_congr (realPoints_subgroup_mulEquiv_signs T b e N hN).toEquiv,
      Nat.card_fun, Nat.card_fin, hsign]
  rw [hc]
  exact Nat.pow_le_pow_right (by decide) hr

end Langlands.RealCoveringGroups

