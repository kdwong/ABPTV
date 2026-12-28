import LanglandsLean.RepresentationTheory.HarishChandra.Induction.NormalizedPrincipalSeries
import Mathlib.GroupTheory.OrderOfElement

/-!
# Normalization under the original Cartan maps

Commuting actual finite projections and split logarithms identify the
normalized inducing representations. The positive roots and parameter
are pulled back through the given real Cartan equivalence.

`Multiplicative A` writes an additive split logarithm as a group homomorphism.
-/

noncomputable section

open scoped Classical

namespace Langlands.RealCoveringGroups

/-- The original normalized inducing action pulls back to the normalized
action for the commuting actual Cartan maps, including the pulled-back
parameter and the half-sum of the pulled-back positive roots.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem normalizedInducingRepresentation_comp_eq_of_cartan_maps
    {Bhat B Mhat M Ahat A V : Type*}
    [Group Bhat] [Group B] [Group Mhat] [Group M]
    [AddCommGroup Ahat] [Module ℝ Ahat] [AddCommGroup A] [Module ℝ A]
    [AddCommGroup V] [Module ℂ V]
    (pB : Bhat →* B) (pM : Mhat →* M) (mhat : Bhat →* Mhat) (m : B →* M)
    (loghat : Bhat →* Multiplicative Ahat) (logA : B →* Multiplicative A)
    (e : Ahat ≃ₗ[ℝ] A)
    (hm : ∀ b, pM (mhat b) = m (pB b))
    (hlog : ∀ b, e (loghat b).toAdd = (logA (pB b)).toAdd)
    (δ : Representation ℂ M V) (positiveRoots : Finset (A →ₗ[ℝ] ℝ))
    (ν : A →ₗ[ℝ] ℂ) :
    (normalizedInducingRepresentation m logA δ positiveRoots ν).comp pB =
      normalizedInducingRepresentation mhat loghat (δ.comp pM)
        (positiveRoots.image (fun α ↦ α.comp e.toLinearMap)) (ν.comp e.toLinearMap) := by
  classical
  have hinj : Function.Injective (fun α : A →ₗ[ℝ] ℝ ↦ α.comp e.toLinearMap) := by
    intro α β h
    apply LinearMap.ext
    intro x
    obtain ⟨y, rfl⟩ := e.surjective x
    exact DFunLike.congr_fun h y
  have hsum (x : Ahat) :
      (∑ α ∈ positiveRoots.image (fun α : A →ₗ[ℝ] ℝ ↦ α.comp e.toLinearMap), α) x =
        (∑ α ∈ positiveRoots, α) (e x) := by
    rw [Finset.sum_image hinj.injOn]
    simp only [LinearMap.sum_apply, LinearMap.comp_apply, LinearEquiv.coe_coe]
  let ρ := (1 / 2 : ℝ) • (Algebra.linearMap ℝ ℂ).comp (∑ α ∈ positiveRoots, α)
  let ρhat := (1 / 2 : ℝ) • (Algebra.linearMap ℝ ℂ).comp
    (∑ α ∈ positiveRoots.image (fun α ↦ α.comp e.toLinearMap), α)
  have harg (b : Bhat) :
      (ν + ρ) (logA (pB b)).toAdd =
        (ν.comp e.toLinearMap + ρhat) (loghat b).toAdd := by
    simp only [LinearMap.add_apply, LinearMap.comp_apply, ρ, ρhat,
      LinearMap.smul_apply, hsum, ← hlog b, LinearEquiv.coe_coe]
  ext b v
  change Complex.exp ((ν + ρ) (logA (pB b)).toAdd) • δ (m (pB b)) v =
    Complex.exp ((ν.comp e.toLinearMap + ρhat) (loghat b).toAdd) • δ (pM (mhat b)) v
  rw [harg, hm]

/-- Projection of the inducing subgroup across a finite kernel preserves
the normalized spherical inducing character for every complex parameter.
The descended split logarithm has the same target and positive roots. -/
theorem exists_sphericalInducing_descend_of_finite_kernel
    {G G' A M : Type*} [Group G] [Group G'] [Group M]
    [AddCommGroup A] [Module ℝ A]
    (p : G →* G') [Finite p.ker] (B : Subgroup G)
    (m : B →* M) (logA : B →* Multiplicative A) :
    let q := (p.comp B.subtype).rangeRestrict
    ∃ l : (p.comp B.subtype).range →* Multiplicative A,
      l.comp q = logA ∧
      ∀ roots ν, (normalizedInducingRepresentation (1 : (p.comp B.subtype).range →* M) l
        (Representation.trivial ℂ M ℂ) roots ν).comp q =
          normalizedInducingRepresentation m logA (Representation.trivial ℂ M ℂ) roots ν := by
  intro q
  let f : q.ker → p.ker := fun x ↦ ⟨x.val.val, congrArg Subtype.val x.property⟩
  have hf : Function.Injective f := by
    intro x y h
    have he := congrArg (fun z : p.ker ↦ (z : G)) h
    exact Subtype.ext (Subtype.ext he)
  let : Finite q.ker := Finite.of_injective f hf
  let : IsAddTorsionFree A := IsAddTorsionFree.of_isTorsionFree ℝ A
  have hker : q.ker ≤ logA.ker := by
    intro x h
    let z : q.ker := ⟨x, h⟩
    have hz : IsOfFinOrder x := q.ker.subtype.isOfFinOrder (isOfFinOrder_of_finite z)
    exact (logA.isOfFinOrder hz).eq_one'
  let hq := (p.comp B.subtype).rangeRestrict_surjective
  let l := q.liftOfSurjective hq ⟨logA, hker⟩
  have hl : l.comp q = logA :=
    q.liftOfRightInverse_comp _ (Function.rightInverse_surjInv hq) ⟨logA, hker⟩
  refine ⟨l, hl, fun roots ν ↦ ?_⟩
  ext b
  have hb : l (q b) = logA b := DFunLike.congr_fun hl b
  simp [normalizedInducingRepresentation, hb, Representation.trivial]

end Langlands.RealCoveringGroups

#print axioms Langlands.RealCoveringGroups.exists_sphericalInducing_descend_of_finite_kernel
