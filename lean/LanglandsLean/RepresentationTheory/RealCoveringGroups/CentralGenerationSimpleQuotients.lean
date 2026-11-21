import LanglandsLean.RepresentationTheory.RealCoveringGroups.AlgebraActionRestriction
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SmoothLocallyFiniteIntertwinerLifting
import Mathlib.RingTheory.SimpleModule.Basic

/-!
# Simple quotients determined by a compact type and its central action

The compact multiplicity space of an ambient module is assumed to be
generated from one embedding by the specified operators. Two simple
quotients on which those operators act by the same scalars are compared
using exactness on the map to the product.
-/

noncomputable section

open scoped ContDiff Manifold

namespace Langlands.RealCoveringGroups

/-- Suppose the multiplicity space of a compact type in a smooth locally
finite module is generated from its specified embedding by the center.
Two simple quotients in which that embedding survives are isomorphic
whenever their central characters agree.

Blueprint: unitary_shimura.distinguished_factor
-/
theorem nonempty_equiv_simpleQuotients_of_central_generation
    {E H K A U V S T Z : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H)
    [Group K] [TopologicalSpace K] [ChartedSpace H K] [IsTopologicalGroup K]
    [T2Space K] [CompactSpace K]
    [Ring A] [Algebra ℂ A]
    [AddCommGroup U] [Module ℂ U] [Module ℝ U] [IsScalarTower ℝ ℂ U] [Module.Finite ℂ U]
    [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]
    [Module A V] [IsScalarTower ℂ A V]
    [AddCommGroup S] [Module ℂ S] [Module A S] [IsScalarTower ℂ A S]
    [AddCommGroup T] [Module ℂ T] [Module A T] [IsScalarTower ℂ A T]
    [IsSimpleModule A S] [IsSimpleModule A T]
    (κ : K →* A) (μ : Representation ℂ K U)
    (hμ : IsSmoothFiniteRepresentation (I := I) inferInstance μ)
    (hV : IsSmoothLocallyFinite (I := I) (algebraActionRepresentation κ V))
    (i : μ.IntertwiningMap (algebraActionRepresentation κ V))
    (c : Z → A) (χ : Z → ℂ)
    (hgen : ∀ f : μ.IntertwiningMap (algebraActionRepresentation κ V),
      ∃ z : Z, ∀ u, f u = c z • i u)
    (p : V →ₗ[A] S) (q : V →ₗ[A] T) (hp : Function.Surjective p) (hq : Function.Surjective q)
    (hpμ : ∃ u, p (i u) ≠ 0) (hqμ : ∃ u, q (i u) ≠ 0)
    (hpχ : ∀ (z : Z) (s : S), c z • s = χ z • s)
    (hqχ : ∀ (z : Z) (t : T), c z • t = χ z • t) :
    Nonempty (S ≃ₗ[A] T) := by
  have hk : LinearMap.ker p ≤ LinearMap.ker q := by
    by_contra hn
    have hqk : q.comp (LinearMap.ker p).subtype ≠ 0 := by
      intro h
      apply hn
      intro v hv
      apply LinearMap.mem_ker.mpr
      exact DFunLike.congr_fun h ⟨v, hv⟩
    have hqks := LinearMap.surjective_of_ne_zero hqk
    have hpq : Function.Surjective (p.prod q) := by
      rintro ⟨s, t⟩
      obtain ⟨v, hv⟩ := hp s
      obtain ⟨w, hw⟩ := hqks (t - q v)
      refine ⟨v + w.val, Prod.ext ?_ ?_⟩
      · change p (v + w.val) = s
        rw [map_add, hv, LinearMap.mem_ker.mp w.property, add_zero]
      · change q (v + w.val) = t
        change q w.val = t - q v at hw
        rw [map_add, hw, add_comm, sub_add_cancel]
    let iS : μ.IntertwiningMap (algebraActionRepresentation κ S) :=
      (algebraActionIntertwiner κ p).comp i
    let j : μ.IntertwiningMap (algebraActionRepresentation κ (S × T)) :=
      ⟨iS.toLinearMap.prod 0, by
        intro k
        apply LinearMap.ext
        intro u
        change (iS (μ k u), (0 : T)) = (κ k • iS u, κ k • (0 : T))
        exact Prod.ext (iS.isIntertwining _ _ k u) (smul_zero _).symm⟩
    obtain ⟨f, hf⟩ := exists_intertwining_lift_of_smoothLocallyFinite
      hμ hV (algebraActionIntertwiner κ (p.prod q)) hpq j
    obtain ⟨z, hz⟩ := hgen f
    obtain ⟨v, hv⟩ := hqμ
    have hqv : q (f v) = 0 := congrArg Prod.snd (hf v)
    have hχ : χ z = 0 := by
      rw [hz, map_smul, hqχ] at hqv
      exact (smul_eq_zero.mp hqv).resolve_right hv
    obtain ⟨u, hu⟩ := hpμ
    have hpu : p (f u) = p (i u) := congrArg Prod.fst (hf u)
    rw [hz, map_smul, hpχ, hχ, zero_smul] at hpu
    exact hu hpu.symm
  let r : S →ₗ[A] T :=
    ((LinearMap.ker p).liftQ q hk).comp (p.quotKerEquivOfSurjective hp).symm.toLinearMap
  have hr (v : V) : r (p v) = q v := by
    change (LinearMap.ker p).liftQ q hk ((p.quotKerEquivOfSurjective hp).symm (p v)) = q v
    rw [LinearMap.quotKerEquivOfSurjective_symm_apply, Submodule.liftQ_apply]
  have hrs : Function.Surjective r := by
    intro t
    obtain ⟨v, rfl⟩ := hq t
    exact ⟨p v, hr v⟩
  have hr0 : r ≠ 0 := by
    obtain ⟨u, hu⟩ := hqμ
    intro hz
    apply hu
    rw [← hr (i u), hz, LinearMap.zero_apply]
  exact ⟨LinearEquiv.ofBijective r ⟨LinearMap.injective_of_ne_zero hr0, hrs⟩⟩

end Langlands.RealCoveringGroups
