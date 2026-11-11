import LanglandsLean.RepresentationTheory.RealCoveringGroups.EnergyMinimizingExponentialProduct
import LanglandsLean.RepresentationTheory.RealCoveringGroups.LogarithmicEnergyVariation
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! # Surjectivity of the exponential in the presence of an invariant positive form -/

noncomputable section

open scoped ContDiff Manifold Topology
open Metric

namespace Langlands.RealCoveringGroups

variable {E H G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [Group G] [TopologicalSpace G] [ChartedSpace H G] [LieGroup I ∞ G]
  [BoundarylessManifold I G] [T2Space G]

local notation "𝔤" => GroupLieAlgebra I G
local notation "IR" => 𝓘(ℝ, ℝ)
local notation "IE" => 𝓘(ℝ, E)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1800000 in
private theorem eq_of_minimizing_adjacent_energy
    (B : LinearMap.BilinForm ℝ 𝔤) (hs : B.IsSymm) (hpos : ∀ X ≠ 0, 0 < B X X)
    (hB : ∀ g : G, ∀ X Y : 𝔤,
      B (LieGroups.lieAdjoint (I := I) g X) (LieGroups.lieAdjoint (I := I) g Y) = B X Y)
    (Φ : PartialDiffeomorph IE I E G ∞)
    (hΦ : Set.EqOn (fun X : E ↦ lieGroupExp (I := I) (G := G) X) Φ Φ.source)
    (r : ℝ) (hr : ball (0 : E) r ⊆ Φ.source)
    (X Z : E) (hX : X ∈ ball 0 r) (hZ : Z ∈ ball 0 r)
    (hmin : ∀ U V : E, U ∈ ball 0 r → V ∈ ball 0 r →
      lieGroupExp (I := I) (G := G) U * lieGroupExp (I := I) (G := G) V =
        lieGroupExp (I := I) (G := G) X * lieGroupExp (I := I) (G := G) Z →
      B X X + B Z Z ≤ B U U + B V V) :
    X = Z := by
  let e (W : E) : G := lieGroupExp (I := I) W
  have hpair (Y : 𝔤) : B X Y = B Z Y := by
    let p (t : ℝ) := e X * e (t • Y)
    let q (t : ℝ) := e (t • (-Y)) * e Z
    have hp : ContMDiff IR I ∞ p := contMDiff_const.mul (contMDiff_lieGroupExp_smul Y)
    have hq : ContMDiff IR I ∞ q := (contMDiff_lieGroupExp_smul (-Y)).mul contMDiff_const
    have hp0 : p 0 = e X := by simp [p, e, lieGroupExp_zero]
    have hq0 : q 0 = e Z := by simp [q, e, lieGroupExp_zero]
    have hloc (a : ℝ → G) (ha : ContMDiff IR I ∞ a) (W : E)
        (hW : W ∈ ball (0 : E) r) (ha0 : a 0 = e W) :
        (∀ᶠ t in 𝓝 (0 : ℝ), a t ∈ Φ.target ∧ Φ.symm (a t) ∈ ball (0 : E) r) ∧
          Φ.symm (a 0) = W := by
      have heW : e W = Φ W := hΦ (hr hW)
      have haW : a 0 = Φ W := ha0.trans heW
      have ht : a 0 ∈ Φ.target := haW.symm ▸ Φ.map_source (hr hW)
      have hsymm : Φ.symm (a 0) = W := by rw [haW]; exact Φ.left_inv (hr hW)
      have hcont : ContinuousAt (Φ.symm ∘ a) 0 :=
        (Φ.symm.contMDiffOn.contMDiffAt (Φ.open_target.mem_nhds ht)).continuousAt.comp
          ha.continuous.continuousAt
      have htarget : ∀ᶠ t in 𝓝 (0 : ℝ), a t ∈ Φ.target :=
        ha.continuous.continuousAt (Φ.open_target.mem_nhds ht)
      have hu0 : Φ.symm (a 0) ∈ ball (0 : E) r := by rw [hsymm]; exact hW
      have hball : ∀ᶠ t in 𝓝 (0 : ℝ), Φ.symm (a t) ∈ ball (0 : E) r :=
        hcont (isOpen_ball.mem_nhds hu0)
      exact ⟨htarget.and hball, hsymm⟩
    obtain ⟨hpnear, hU0⟩ := hloc p hp X hX hp0
    obtain ⟨hqnear, hV0⟩ := hloc q hq Z hZ hq0
    let F (t : ℝ) := B (Φ.symm (p t)) (Φ.symm (p t)) + B (Φ.symm (q t)) (Φ.symm (q t))
    have hlocal : IsLocalMin F 0 := by
      filter_upwards [hpnear, hqnear] with t ht ht'
      change F 0 ≤ F t
      have hpE : e (Φ.symm (p t)) = p t :=
        (hΦ (Φ.map_target ht.1)).trans (Φ.right_inv ht.1)
      have hqE : e (Φ.symm (q t)) = q t :=
        (hΦ (Φ.map_target ht'.1)).trans (Φ.right_inv ht'.1)
      have hpq : p t * q t = e X * e Z := by
        have he : e (t • (-Y)) = (e (t • Y))⁻¹ := by
          change lieGroupExp (I := I) (t • (-Y)) = (lieGroupExp (I := I) (t • Y) : G)⁻¹
          rw [smul_neg, lieGroupExp_neg]
        simp only [p, q, he, mul_assoc, mul_inv_cancel_left]
      have h := hmin _ _ ht.2 ht'.2
        (show e (Φ.symm (p t)) * e (Φ.symm (q t)) = e X * e Z by rwa [hpE, hqE])
      simpa only [F, hU0, hV0] using h
    have hpTangent : @Eq E (mfderiv IR I (fun t ↦ (p 0)⁻¹ * p t) 0 (1 : ℝ)) Y := by
      have he : (fun t ↦ (p 0)⁻¹ * p t) = fun t ↦ e (t • Y) := by
        funext t
        change (p 0)⁻¹ * (e X * e (t • Y)) = e (t • Y)
        rw [hp0, inv_mul_cancel_left]
      rw [he]
      exact mfderiv_lieGroupExp_smul_zero Y
    have hqTangent : @Eq E (mfderiv IR I (fun t ↦ (q 0)⁻¹ * q t) 0 (1 : ℝ))
        (LieGroups.lieAdjoint (I := I) (e Z)⁻¹ (-Y)) := by
      let c (t : ℝ) := e (t • (-Y))
      have hc0 : c 0 = 1 := by simp [c, e, lieGroupExp_zero]
      have he : (fun t ↦ (q 0)⁻¹ * q t) = (MulAut.conj (e Z)⁻¹) ∘ c := by
        funext t
        simp only [hq0, q, c, Function.comp_apply, MulAut.conj_apply, inv_inv, mul_assoc]
      rw [he]
      have h := mfderiv_comp_apply_of_eq (0 : ℝ)
        ((LieGroups.contMDiff_conjugation (I := I) (e Z)⁻¹).mdifferentiableAt (by simp))
        ((contMDiff_lieGroupExp_smul (-Y)).mdifferentiableAt (by simp)) hc0 (1 : ℝ)
      have hcD : @Eq E (mfderiv IR I c 0 (1 : ℝ)) (-Y) := mfderiv_lieGroupExp_smul_zero (-Y)
      change @Eq E (mfderiv IR I ((MulAut.conj (e Z)⁻¹) ∘ c) 0 (1 : ℝ))
        (LieGroups.lieAdjoint (I := I) (e Z)⁻¹ (mfderiv IR I c 0 (1 : ℝ))) at h
      rw [hcD] at h
      exact h
    have hZfix : LieGroups.lieAdjoint (I := I) (e Z)⁻¹ Z = Z := by
      have he : (e Z)⁻¹ = lieGroupExp (I := I) ((-1 : ℝ) • (Z : 𝔤)) := by
        rw [neg_smul, one_smul, lieGroupExp_neg]
      rw [he]
      exact lieAdjoint_lieGroupExp_smul_self (I := I) Z (-1)
    have hqPair : B Z (mfderiv IR I (fun t ↦ (q 0)⁻¹ * q t) 0 (1 : ℝ)) = -B Z Y := by
      rw [hqTangent]
      have h := hB (e Z)⁻¹ Z (-Y)
      rw [hZfix] at h
      exact h.trans ((B Z).map_neg Y)
    have hdp := hasDerivAt_local_logarithmic_energy B hs hB Φ hΦ p
      (hp.mdifferentiableAt (by simp)) X (hr hX) (hp0.trans (hΦ (hr hX)))
    have hdq := hasDerivAt_local_logarithmic_energy B hs hB Φ hΦ q
      (hq.mdifferentiableAt (by simp)) Z (hr hZ) (hq0.trans (hΦ (hr hZ)))
    rw [hpTangent] at hdp
    rw [hqPair] at hdq
    have h := hlocal.hasDerivAt_eq_zero (hdp.add hdq)
    linarith
  by_contra hne
  let V : 𝔤 := (fun x z : E ↦ x - z) X Z
  have hV : V ≠ 0 := sub_ne_zero.mpr hne
  have h := hpos V hV
  have hz : B V V = 0 := calc
    B V V = B X V - B Z V := congrArg (fun T : 𝔤 →ₗ[ℝ] ℝ ↦ T V) (B.map_sub X Z)
    _ = 0 := sub_eq_zero.mpr (hpair V)
  exact (ne_of_gt h) hz

omit [NormedSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E] in
private theorem exists_replicate_of_eq_adjacent (l : List E)
    (h : ∀ (pre : List E) (X Z : E) (post : List E),
      l = pre ++ X :: Z :: post → X = Z) :
    ∃ X : E, l = List.replicate l.length X := by
  induction l with
  | nil => exact ⟨0, rfl⟩
  | cons X l ih =>
    cases l with
    | nil => exact ⟨X, rfl⟩
    | cons Z post =>
      have hXZ := h [] X Z post rfl
      obtain ⟨W, hW⟩ := ih fun pre U V rest he ↦
        h (X :: pre) U V rest (congrArg (List.cons X) he)
      have hZW : Z = W := List.eq_of_mem_replicate (hW ▸ List.mem_cons_self)
      refine ⟨W, ?_⟩
      rw [List.length_cons, List.replicate_succ, hXZ.trans hZW]
      exact congrArg (List.cons W) hW

set_option backward.isDefEq.respectTransparency false in
/-- Every element of the identity component is an exponential when the
Lie algebra has a positive definite symmetric form invariant under the
adjoint action of the group.

Blueprint: unitary_shimura.invariant_form_exponential_surjectivity
-/
theorem exists_lieGroupExp_eq_of_adjointInvariant_form_of_mem_connectedComponent
    (B : LinearMap.BilinForm ℝ 𝔤) (hs : B.IsSymm) (hpos : ∀ X ≠ 0, 0 < B X X)
    (hB : ∀ g : G, ∀ X Y : 𝔤,
      B (LieGroups.lieAdjoint (I := I) g X) (LieGroups.lieAdjoint (I := I) g Y) = B X Y)
    (g : G) (hg : g ∈ connectedComponent (1 : G)) :
    ∃ X : E, lieGroupExp (I := I) X = g := by
  obtain ⟨Φ, hΦ0, _, hΦ⟩ := exists_lieGroupExp_localDiffeomorph (I := I) (G := G)
  obtain ⟨r, hr, hrΦ⟩ := Metric.mem_nhds_iff.mp (Φ.open_source.mem_nhds hΦ0)
  let b : LinearMap.BilinForm ℝ E := B
  obtain ⟨l, hl, hprod, hmin⟩ := exists_energy_minimizing_exponential_product_of_mem_connectedComponent
    (I := I) b hpos g hg r hr
  let e (X : E) : G := lieGroupExp (I := I) X
  have hadj (pre : List E) (X Z : E) (post : List E)
      (he : l = pre ++ X :: Z :: post) : X = Z := by
    rw [he] at hl hprod hmin
    have hx := hl X (List.mem_append_right _ List.mem_cons_self)
    have hz := hl Z (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self))
    refine eq_of_minimizing_adjacent_energy B hs hpos hB Φ hΦ r hrΦ X Z hx hz ?_
    intro U V hU hV hUV
    have hk (W : E) (hW : W ∈ pre ++ U :: V :: post) : W ∈ closedBall (0 : E) r := by
      apply ball_subset_closedBall
      rcases List.mem_append.mp hW with hp | ht
      · exact hl W (List.mem_append_left _ hp)
      · simp only [List.mem_cons] at ht
        rcases ht with rfl | rfl | ht
        · exact hU
        · exact hV
        · exact hl W (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht)))
    have hkprod : ((pre ++ U :: V :: post).map e).prod = g := by
      have h : e U * e V = e X * e Z := hUV
      change ((pre ++ X :: Z :: post).map e).prod = g at hprod
      simp only [List.map_append, List.map_cons, List.prod_append, List.prod_cons] at hprod ⊢
      rwa [← mul_assoc (e U), h, mul_assoc (e X)]
    have h := hmin (pre ++ U :: V :: post) (by simp) hk hkprod
    simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons] at h
    let P := (pre.map (fun W ↦ b W W)).sum
    let Q := (post.map (fun W ↦ b W W)).sum
    change P + (B X X + (B Z Z + Q)) ≤ P + (B U U + (B V V + Q)) at h
    linarith only [h]
  obtain ⟨X, hX⟩ := exists_replicate_of_eq_adjacent l hadj
  change (l.map e).prod = g at hprod
  rw [hX, List.map_replicate, List.prod_replicate] at hprod
  exact ⟨(l.length : ℝ) • X, (lieGroupExp_natCast_smul (I := I) X l.length).trans hprod⟩

/-- The exponential of a connected group with an adjoint-invariant
positive definite symmetric form is surjective.

Blueprint: unitary_shimura.invariant_form_exponential_surjectivity
-/
theorem surjective_lieGroupExp_of_adjointInvariant_form [ConnectedSpace G]
    (B : LinearMap.BilinForm ℝ 𝔤) (hs : B.IsSymm) (hpos : ∀ X ≠ 0, 0 < B X X)
    (hB : ∀ g : G, ∀ X Y : 𝔤,
      B (LieGroups.lieAdjoint (I := I) g X) (LieGroups.lieAdjoint (I := I) g Y) = B X Y) :
    Function.Surjective (fun X : E ↦ lieGroupExp (I := I) (G := G) X) := by
  intro g
  exact exists_lieGroupExp_eq_of_adjointInvariant_form_of_mem_connectedComponent B hs hpos hB g
    (by rw [PreconnectedSpace.connectedComponent_eq_univ]; exact Set.mem_univ _)

end Langlands.RealCoveringGroups
