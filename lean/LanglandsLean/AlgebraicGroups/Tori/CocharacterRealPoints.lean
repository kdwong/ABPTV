import LanglandsLean.AlgebraicGeometry.RealPoints
import LanglandsLean.AlgebraicGroups.Tori.CharacterGroup
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Order.Interval.Set.Infinite

/-!
# Algebraic cocharacters and positive real points

The spectrum of Laurent evaluation at a unit of a commutative real
algebra defines a point of the multiplicative group. Morphisms from this scheme to any affine scheme are determined
by their values on positive real units. The proof uses global regular
functions and the finite-root theorem for a nonzero polynomial.

The final assertions apply to the existing categorical `CocharacterGroup`.
No topological or analytic cocharacter replaces a morphism of group schemes.
In particular, the value at minus one is determined by algebraicity, not by
an assertion that the positive real points are topologically dense.

## Knowledge base

The home node is `tori.cocharacter_real_points`, in `AlgebraicGroups.Tori`.
This is auxiliary algebraic background for ABPTV, Section 4, p. 711, the
diagonal cocharacter identity preceding equation (4.7). It does not assert
existence of the algebraic rank-one homomorphism.
-/

noncomputable section
open AlgebraicGeometry CategoryTheory Scheme Opposite
open Langlands.AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Tori

/-- A Laurent polynomial is zero if its value at every positive real unit is zero.

Blueprint: tori.cocharacter_real_points
-/
theorem laurentPolynomial_eq_zero_of_eval_pos (p : LaurentPolynomial ℝ)
    (h : ∀ x : ℝˣ, 0 < (x : ℝ) → LaurentPolynomial.eval₂ (RingHom.id ℝ) x p = 0) :
    p = 0 := by
  obtain ⟨n, q, hq⟩ := p.exists_T_pow
  have hqzero : q = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply (Set.Ioi_infinite (0 : ℝ)).mono
    intro x hx
    let u : ℝˣ := Units.mk0 x (ne_of_gt hx)
    have he := congrArg (LaurentPolynomial.eval₂ (RingHom.id ℝ) u) hq
    rw [LaurentPolynomial.eval₂_toLaurent, map_mul, h u hx, zero_mul] at he
    simpa [Polynomial.IsRoot, Polynomial.eval₂_id, u] using he
  have hmul : p * LaurentPolynomial.T (n : ℤ) = 0 := by
    rw [← hq, hqzero, map_zero]
  exact (mul_eq_zero.mp hmul).resolve_right (LaurentPolynomial.isUnit_T _).ne_zero

private theorem laurent_eq_of_eval_pos (p q : LaurentPolynomial ℝ)
    (h : ∀ x : ℝˣ, 0 < (x : ℝ) → LaurentPolynomial.eval₂ (RingHom.id ℝ) x p =
      LaurentPolynomial.eval₂ (RingHom.id ℝ) x q) : p = q := by
  apply sub_eq_zero.mp
  apply laurentPolynomial_eq_zero_of_eval_pos
  intro x hx
  rw [map_sub, h x hx, sub_self]

/-- Laurent evaluation defines a point of the multiplicative group over any
commutative real algebra. -/
def gmPoint {A : Type} [CommRing A] [Algebra ℝ A] (z : Aˣ) :
    specOver ℝ A ⟶ multiplicativeGroup (CommRingCat.of ℝ) := by
  refine Over.homMk (Spec.map (CommRingCat.ofHom
    (LaurentPolynomial.eval₂ (algebraMap ℝ A) z))) ?_
  change Spec.map (CommRingCat.ofHom (LaurentPolynomial.eval₂ (algebraMap ℝ A) z)) ≫
    Spec.map (CommRingCat.ofHom (algebraMap ℝ (LaurentPolynomial ℝ))) =
    Spec.map (CommRingCat.ofHom (algebraMap ℝ A))
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 2
  ext r
  exact LaurentPolynomial.eval₂_C _ _ r

/-- Evaluation at a real unit.

Blueprint: tori.cocharacter_real_points
-/
abbrev gmRealPoint (x : ℝˣ) := gmPoint x

/-- Pullback of a global function along a point is Laurent evaluation.

Blueprint: tori.cocharacter_real_points
-/
theorem gmPoint_appTop_eq_eval {A : Type} [CommRing A] [Algebra ℝ A] (z : Aˣ)
    (p : Γ(Gm (CommRingCat.of ℝ), ⊤)) :
    (Scheme.ΓSpecIso (CommRingCat.of A)).hom ((gmPoint z).left.appTop p) =
      LaurentPolynomial.eval₂ (algebraMap ℝ A) z
        ((Scheme.ΓSpecIso (CommRingCat.of (LaurentPolynomial ℝ))).hom p) := by
  change ((Spec.map (CommRingCat.ofHom (LaurentPolynomial.eval₂ (algebraMap ℝ A) z))).appTop ≫
    (Scheme.ΓSpecIso (CommRingCat.of A)).hom) p = _
  rw [Scheme.ΓSpecIso_naturality]
  rfl

/-- Scheme morphisms from the existing real multiplicative group to an
affine scheme are equal if their values agree at every positive real unit.
No group law on the target is required.

Blueprint: tori.cocharacter_real_points
-/
theorem gm_hom_ext_of_pos {H : Scheme} [IsAffine H]
    {f g : Gm (CommRingCat.of ℝ) ⟶ H}
    (h : ∀ x : ℝˣ, 0 < (x : ℝ) → (gmRealPoint x).left ≫ f =
      (gmRealPoint x).left ≫ g) : f = g := by
  apply AlgebraicGeometry.ext_of_isAffine
  ext a
  apply (Scheme.ΓSpecIso (CommRingCat.of (LaurentPolynomial ℝ))).commRingCatIsoToRingEquiv.injective
  apply laurent_eq_of_eval_pos
  intro x hx
  have he := congrArg (fun k : Spec (CommRingCat.of ℝ) ⟶ H ↦
    (Scheme.ΓSpecIso (CommRingCat.of ℝ)).hom (k.appTop a)) (h x hx)
  simp only [Scheme.Hom.comp_appTop] at he
  change (Scheme.ΓSpecIso (CommRingCat.of ℝ)).hom
    ((gmRealPoint x).left.appTop (f.appTop a)) =
    (Scheme.ΓSpecIso (CommRingCat.of ℝ)).hom
    ((gmRealPoint x).left.appTop (g.appTop a)) at he
  rw [gmRealPoint, gmPoint_appTop_eq_eval, gmPoint_appTop_eq_eval] at he
  exact he

/-- Two actual cocharacters of an affine real group scheme are equal if
they agree on positive real units. The conclusion is equality of morphisms
of group schemes, not merely equality on real points.

Blueprint: tori.cocharacter_real_points
-/
theorem cocharacter_ext_of_pos
    {G : Grp (Over (Spec (CommRingCat.of ℝ)))} [IsAffine G.X.left]
    {f g : CocharacterGroup (CommRingCat.of ℝ) G}
    (h : ∀ x : ℝˣ, 0 < (x : ℝ) → (gmRealPoint x).left ≫ f.hom.hom.left =
      (gmRealPoint x).left ≫ g.hom.hom.left) : f = g := by
  have he : f.hom.hom.left = g.hom.hom.left := gm_hom_ext_of_pos h
  exact Grp.hom_ext f g (Over.OverMorphism.ext he)

/-- Equality of actual algebraic cocharacters on positive real units
implies equality at minus one. This is the algebraic continuation needed
when passing from a positive diagonal identity to the endpoint in ABPTV (4.7).

Blueprint: tori.cocharacter_real_points
-/
theorem cocharacter_neg_one_eq_of_pos
    {G : Grp (Over (Spec (CommRingCat.of ℝ)))} [IsAffine G.X.left]
    {f g : CocharacterGroup (CommRingCat.of ℝ) G}
    (h : ∀ x : ℝˣ, 0 < (x : ℝ) → (gmRealPoint x).left ≫ f.hom.hom.left =
      (gmRealPoint x).left ≫ g.hom.hom.left) :
    (gmRealPoint (-1)).left ≫ f.hom.hom.left =
      (gmRealPoint (-1)).left ≫ g.hom.hom.left := by
  rw [cocharacter_ext_of_pos h]

end Langlands.Tori
