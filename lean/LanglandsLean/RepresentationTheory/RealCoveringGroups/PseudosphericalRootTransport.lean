import LanglandsLean.RepresentationTheory.RealCoveringGroups.PseudosphericalQuarterTransport
import Mathlib.LinearAlgebra.RootSystem.Base
import Mathlib.Topology.Covering.Basic

/-!
# Transport of the simple-root comparison to all rotations

The projected conjugation law determines the corresponding conjugation of
lifted curves by covering uniqueness. The comparison with the Cartan action
then propagates by the induction principle for simple reflections.
-/

noncomputable section

open scoped ContDiff Manifold

namespace Langlands.RealCoveringGroups

variable {E H K G M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [ChartedSpace H K]
  [Group G] [TopologicalSpace G] [Group M]
  [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]

/-- With the indicated conjugation laws for the projected rotations, agreement
of the differentials at the simple roots implies agreement of the differentials,
endpoints and level bounds at every root.

Blueprint: unitary_shimura.pseudospherical_quarter_transport
-/
theorem pseudospherical_rotation_agreement_of_simple_roots
    {ι R X Y : Type*} [Finite ι] [CommRing R] [IsDomain R] [CharZero R]
    [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]
    (P : RootPairing ι R X Y) [P.IsCrystallographic] [P.IsReduced] (b : P.Base)
    (hV : Module.Finite ℂ V) (μ : Representation ℂ K V)
    (hμ : IsSmoothFiniteRepresentation (I := I) hV μ)
    (q : K →* G) (hq : IsCoveringMap (q : K → G)) (j : M →* G) (hj : Function.Injective j)
    (γ : ι → ℝ → K) (hs : ∀ i, ContMDiff 𝓘(ℝ, ℝ) I ∞ (γ i)) (h0 : ∀ i, γ i 0 = 1)
    (hmul : ∀ i s t, γ i (s + t) = γ i s * γ i t)
    (δ : Representation ℂ M V) (m : ι → M) (z : M) (hz : δ z = -1)
    (hsq : ∀ i, m i ^ 2 = 1 ∨ m i ^ 2 = z)
    (hps : ∀ i, ¬ Module.End.HasEigenvalue (δ (m i)) (-1 : ℂ))
    (hπ : ∀ i, q (γ i Real.pi) = j (m i))
    (hcartan : ∀ k ∈ b.support, ∀ n : M, ∃ ε : Bool, ∀ t,
      j n * q (γ k t) * (j n)⁻¹ = q (γ k (if ε then t else -t)))
    (hneg : ∀ i, ∃ ε : Bool, ∀ t,
      q (γ i t) = q (γ (P.reflectionPerm i i) (if ε then t else -t)))
    (hreflect : ∀ i k, k ∈ b.support → ∃ ε : Bool, ∀ t,
      q (γ k (Real.pi / 2)) * q (γ i t) * (q (γ k (Real.pi / 2)))⁻¹ =
        q (γ (P.reflectionPerm k i) (if ε then t else -t)))
    (hsimple : ∀ i ∈ b.support,
      finiteRepresentationDifferential hV μ hμ (rootCompactGenerator (I := I) (γ i) (h0 i)) =
        pseudosphericalEndpointOperator δ (m i)) :
    ∀ i, (finiteRepresentationDifferential hV μ hμ
      (rootCompactGenerator (I := I) (γ i) (h0 i)) = pseudosphericalEndpointOperator δ (m i)) ∧
      μ (γ i Real.pi) = δ (m i) ∧
      ∀ w : ℂ, (imaginaryFiniteRepresentationDifferential hV μ hμ
        (rootCompactGenerator (I := I) (γ i) (h0 i))).HasEigenvalue w → ‖w‖ ≤ 1 / 2 := by
  have hinv (i : ι) (t : ℝ) : γ i (-t) = (γ i t)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← hmul, neg_add_cancel, h0]
  have hLift (i k : ι) (a : K) (ε : Bool)
      (hp : ∀ t, q a * q (γ i t) * (q a)⁻¹ = q (γ k (if ε then t else -t))) :
      (∀ t, a * γ i t * a⁻¹ = γ k (if ε then t else -t)) ∧
        j (if ε then m k else (m k)⁻¹) = q a * j (m i) * (q a)⁻¹ := by
    constructor
    · have hf : Continuous (fun t : ℝ ↦ a * γ i t * a⁻¹) :=
        (continuous_const.mul (hs i).continuous).mul continuous_const
      have hg : Continuous (fun t : ℝ ↦ γ k (if ε then t else -t)) := by
        cases ε
        · exact (hs k).continuous.comp continuous_neg
        · exact (hs k).continuous
      have he := hq.eq_of_comp_eq hf hg (a := (0 : ℝ))
        (funext fun t ↦ by simpa only [Function.comp_apply, map_mul, map_inv] using hp t)
        (by simp [h0])
      exact congrFun he
    · have he := (hp Real.pi).symm
      cases ε
      · simpa only [Bool.false_eq_true, if_false, hinv, map_inv, hπ] using he
      · simpa [hπ] using he
  let D (i : ι) := finiteRepresentationDifferential hV μ hμ
    (rootCompactGenerator (I := I) (γ i) (h0 i))
  have hAll (i : ι) : D i = pseudosphericalEndpointOperator δ (m i) := by
    refine b.induction_reflect i ?_ hsimple ?_
    · intro i hi
      obtain ⟨ε, hp⟩ := hneg i
      let k := P.reflectionPerm i i
      obtain ⟨hcurve, hm⟩ := hLift i k 1 ε (fun t ↦ by simpa using hp t)
      have he : (if ε then m k else (m k)⁻¹) = m i := hj (by simpa using hm)
      exact differential_eq_endpointOperator_of_conjugate_curves hV μ hμ
        (γ i) (γ k) (hs i) (hs k) (h0 i) (h0 k) δ (m i) (m k) 1 ε hcurve
        (by rw [he, map_one, one_mul, mul_one]) hi
    · intro i k hi hk
      obtain ⟨ε, hp⟩ := hreflect i k hk
      let l := P.reflectionPerm k i
      let a := γ k (Real.pi / 2)
      obtain ⟨hcurve, hm⟩ := hLift i l a ε hp
      obtain ⟨s, hsign⟩ := hcartan k hk (m i)
      have he := quarter_rotation_mul_eq_of_projected_conj hV μ hμ q j hj
        (γ k) (hs k) (h0 k) (hmul k) δ (m k) (m i) (if ε then m l else (m l)⁻¹)
        z hz (hsq k) (hps k) (hsimple k hk) (hπ k) s hsign hm
      exact differential_eq_endpointOperator_of_conjugate_curves hV μ hμ
        (γ i) (γ l) (hs i) (hs l) (h0 i) (h0 l) δ (m i) (m l) a ε hcurve he hi
  intro i
  exact ⟨hAll i, endpoint_eq_and_level_of_differential_eq_endpointOperator
    hV μ hμ (γ i) (hs i) (h0 i) (hmul i) δ (m i) z hz (hsq i) (hps i) (hAll i)⟩

end Langlands.RealCoveringGroups
