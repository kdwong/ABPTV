import LanglandsLean.RepresentationTheory.RealCoveringGroups.SphericalFPP.CartanEigen
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SphericalFPP.CartanMultiplicity

/-! # The rank-one Cartan restriction in the original compact multiplicity

The compact rank-one operator on the full dual adjoint representation is
supplied with its admitted Section 13 scalar formulas. Its restriction to
the original CompactMultiplicity is the same compact-picture operator.
The Killing-form embedding transfers the Cartan quadratic and cubic identities
to the contragredient generator. No condition is imposed on other weights.
This is a constituent of task 11 in the fixed inventory.
-/

noncomputable section

open LieAlgebra Representation

namespace Langlands.RealCoveringGroups

variable {G L : Type*} [Group G] [LieRing L] [LieAlgebra ℂ L]

set_option backward.isDefEq.respectTransparency false in
/-- The three admitted scalar formulas on the full dual adjoint space
determine the simple intertwiner on the Cartan part of the original
spherical compact multiplicity. The ambient adjoint representation is
allowed to have arbitrary other compact weights. -/
theorem rank_one_operator_on_cartan_compact_multiplicity
    (A K : Subgroup G) (a : LieSubalgebra ℂ L) (ρ : Representation ℂ K L)
    (j : a →ₗ[ℂ] CompactMultiplicity A K
      (Representation.trivial ℂ ↥(A ⊓ K) ℂ) ρ)
    (hj : ∀ H X, j H X = killingForm ℂ L (H : L) X)
    (D : Module.End ℂ L) (S : Module.End ℂ a)
    (hskew : ∀ x y, killingForm ℂ L (D x) y = -killingForm ℂ L x (D y))
    (hcubic : ∀ H : a, D (D (D (H : L))) = -D (H : L))
    (hquadratic : ∀ H : a, D (D (H : L)) =
      (1 / 2 : ℂ) • ((S H : L) - (H : L)))
    (Q : Module.End ℂ (Module.Dual ℂ L))
    (T : Module.End ℂ (CompactMultiplicity A K
      (Representation.trivial ℂ ↥(A ⊓ K) ℂ) ρ))
    (hrestriction : ∀ f, (T f).toLinearMap = Q f.toLinearMap)
    (z : ℂ) (hz : 1 + z ≠ 0)
    (h13zero : ∀ f, -D.dualMap f = 0 → Q f = f)
    (h13plus : ∀ f, -D.dualMap f = Complex.I • f → Q f = ((1 - z) / (1 + z)) • f)
    (h13minus : ∀ f, -D.dualMap f = -Complex.I • f → Q f = ((1 - z) / (1 + z)) • f)
    (H : a) :
    T (j H) = j (normalizedWeylFactor S z H) := by
  let M := CompactMultiplicity A K (Representation.trivial ℂ ↥(A ⊓ K) ℂ) ρ
  let i : M →ₗ[ℂ] Module.Dual ℂ L :=
    { toFun := fun f ↦ f.toLinearMap
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let k : L →ₗ[ℂ] Module.Dual ℂ L := killingForm ℂ L
  let JD : a →ₗ[ℂ] Module.Dual ℂ L := i.comp j
  let DD : Module.End ℂ (Module.Dual ℂ L) := -D.dualMap
  have hJD (H : a) : JD H = k (H : L) := by
    ext X
    exact hj H X
  have hDk (x : L) : DD (k x) = k (D x) := by
    ext y
    change -killingForm ℂ L x (D y) = killingForm ℂ L (D x) y
    exact (hskew x y).symm
  have hc : DD (DD (DD (JD H))) = -DD (JD H) := by
    rw [hJD, hDk, hDk, hDk, hcubic, map_neg]
  have hq : DD (DD (JD H)) = (1 / 2 : ℂ) • (JD (S H) - JD H) := by
    simp only [hJD, hDk, hquadratic, map_smul, map_sub]
  have he : Q (JD H) = JD (normalizedWeylFactor S z H) :=
    rank_one_operator_on_cartan_embedding JD DD Q S z hz
      h13zero h13plus h13minus H hc hq
  ext X
  have ht : i (T (j H)) = Q (JD H) := hrestriction (j H)
  exact congrArg (fun f : Module.Dual ℂ L ↦ f X) (ht.trans he)

end Langlands.RealCoveringGroups

#print axioms Langlands.RealCoveringGroups.rank_one_operator_on_cartan_compact_multiplicity
