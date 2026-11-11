import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalSimpleRootIntegralIntertwiner
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalCompactPrincipalSeriesAffine
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalAffineFamilyReflection
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalPrincipalSeriesHaarCoefficients
import Mathlib.Tactic

/-!
# Simple-root reflection of the original normalized principal series

The same original compact restriction maps give actual affine Lie
actions. The full original integral Lie intertwiners at positive odd
coroot parameters then give polynomial reflection for every original
complex parameter, including singular values and central directions.

Home node: `unitary_shimura.linear_pseudospherical_criteria`.
-/

noncomputable section

open LieAlgebra LieModule MeasureTheory
open scoped ContDiff Manifold TensorProduct

namespace Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] originalRootFiniteDimensional
open scoped Classical

local instance originalReflectionRegularity :
    ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3000000 in
/-- Every original complex parameter has the same distinguished
spherical unitarity predicate as its actual original simple reflection.
The full original inducing Cartan and original subquotients are retained.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem original_normalizedPrincipalSeries_simple_reflection_unitarity
    {EG EB EK G A D : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [NormedAddCommGroup EG] [NormedSpace ℝ EG] [CompleteSpace EG]
    [FiniteDimensional ℝ EG] [ChartedSpace EG G] [LieGroup 𝓘(ℝ, EG) ∞ G]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
    (B K M : Subgroup G) [Finite M] [CompactSpace K] (hM : M = B ⊓ K)
    (hsq : ∀ x : M, x ^ 2 = 1)
    [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
    [ChartedSpace EB B] [LieGroup 𝓘(ℝ, EB) ∞ B]
    [NormedAddCommGroup EK] [NormedSpace ℝ EK] [FiniteDimensional ℝ EK]
    [ChartedSpace EK K] [LieGroup 𝓘(ℝ, EK) ∞ K]
    (hB : ContMDiff 𝓘(ℝ, EB) 𝓘(ℝ, EG) ∞ (B.subtype : B → G))
    (hK : ContMDiff 𝓘(ℝ, EK) 𝓘(ℝ, EG) ∞ (K.subtype : K → G))
    [NormedRing D] [NormedAlgebra ℝ D] [CompleteSpace D]
    (R : G →* Dˣ) (hR : ContMDiff 𝓘(ℝ, EG) 𝓘(ℝ, D) ∞ R)
    (hRi : Function.Injective R)
    [HasCentralRadical ℝ (GroupLieAlgebra 𝓘(ℝ, EG) G)]
    (a : LieSubalgebra ℝ (GroupLieAlgebra 𝓘(ℝ, EG) G))
    [a.IsCartanSubalgebra] [IsTriangularizable ℝ a (GroupLieAlgebra 𝓘(ℝ, EG) G)]
    (ϑ : GroupLieAlgebra 𝓘(ℝ, EG) G ≃ₗ⁅ℝ⁆ GroupLieAlgebra 𝓘(ℝ, EG) G)
    (ha : ∀ X : a, ϑ (X : GroupLieAlgebra 𝓘(ℝ, EG) G) =
      -(X : GroupLieAlgebra 𝓘(ℝ, EG) G))
    (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ GroupLieAlgebra 𝓘(ℝ, EG) G)
    (hφ : ∀ β, φ β ≠ 0) (hH : ∀ β, φ β sl2H ∈ a)
    (hE : ∀ β, φ β sl2E ∈ weightSpace (GroupLieAlgebra 𝓘(ℝ, EG) G) (β.1 : a → ℝ))
    (hτ : ∀ β X, φ β (sl2NegativeTranspose X) = ϑ (φ β X))
    (H₀ : a) (hreg : ∀ β : a.root, β.1 H₀ ≠ 0)
    (hBimage : (LieGroups.homLieDifferential (I := 𝓘(ℝ, EB)) (J := 𝓘(ℝ, EG))
      B.subtype).toLinearMap.range = a.toSubmodule ⊔
        (⨆ β : {β : a.root // 0 < β.1 H₀},
          (rootSpace a (β.1.1 : a → ℝ)).toSubmodule))
    (hsum : Function.Surjective
      ((mfderiv 𝓘(ℝ, EB) 𝓘(ℝ, EG) B.subtype 1).coprod
        (mfderiv 𝓘(ℝ, EK) 𝓘(ℝ, EG) K.subtype 1)))
    (m : B →* M) (logA : B →* Multiplicative A) (hm : Continuous m)
    (hlog : ContMDiff 𝓘(ℝ, EB) 𝓘(ℝ, A) ∞ (fun y : B ↦ (logA y).toAdd))
    (c₀ : a ≃ₗ[ℝ] A)
    (hlogCartan : ∀ (Y : GroupLieAlgebra 𝓘(ℝ, EB) B)
      (hY : mfderiv 𝓘(ℝ, EB) 𝓘(ℝ, EG) B.subtype 1 Y ∈ a),
      mfderiv 𝓘(ℝ, EB) 𝓘(ℝ, A) (fun b : B ↦ (logA b).toAdd) 1 Y =
        c₀ ⟨mfderiv 𝓘(ℝ, EB) 𝓘(ℝ, EG) B.subtype 1 Y, hY⟩)
    (b : G → B) (k : G → K) (hBK : ∀ g, (b g : G) * (k g : G) = g)
    (hb : ContMDiff 𝓘(ℝ, EG) 𝓘(ℝ, EB) ∞ b)
    (hk : ContMDiff 𝓘(ℝ, EG) 𝓘(ℝ, EK) ∞ k)
    (α : a.root)
    (hSimple : IsAddIndecomposable (fun β : a.root ↦ (β.1 : a →ₗ[ℝ] ℝ))
      {β : a.root | 0 < β.1 H₀} α)
    (r : ℝ → K)
    (hr : IsNormalizedRootRotation (IG := 𝓘(ℝ, EG)) (IK := 𝓘(ℝ, EK))
      K.subtype (φ α) r)
    (hpi : r Real.pi ∈ B.comap K.subtype)
    (hconj : ∀ x : B.comap K.subtype,
      (∀ t : ℝ, r t * (x : K) = (x : K) * r t) ∨
      (∀ t : ℝ, r t * (x : K) = (x : K) * r (-t)))
    (Φ : RealCoveringGroup.RealSL 2 →* G)
    (hΦ : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, EG) ∞ Φ)
    (hdΦ : ∀ X : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ × ℝ) (RealCoveringGroup.RealSL 2),
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, EG) Φ 1 X = φ α (sl2TangentLieEquiv X))
    (ν : A →ₗ[ℝ] ℂ) :
    let roots := (Finset.univ.filter (fun β : a.root ↦ 0 < β.1 H₀)).image
      (fun β ↦ (β.1 : a →ₗ[ℝ] ℝ).comp c₀.symm.toLinearMap)
    let Hα := c₀ ⟨φ α sl2H, hH α⟩
    let αA := (α.1 : a →ₗ[ℝ] ℝ).comp c₀.symm.toLinearMap
    let η := ν - ν Hα • (Algebra.linearMap ℝ ℂ).comp αA
    let P := fun ξ ↦ normalizedPrincipalSeries 𝓘(ℝ, EG) B K m logA
      (Representation.trivial ℂ M ℂ) roots ξ
    let d := fun ξ ↦ normalizedPrincipalSeriesLieAction 𝓘(ℝ, EG) B K m logA
      (Representation.trivial ℂ M ℂ) roots ξ
    IsUnitarizableDistinguishedConstituent (V := (P ν).toSubmodule)
          (L := GroupLieAlgebra 𝓘(ℝ, EG) G) (P ν).toRepresentation (d ν)
      (Representation.trivial ℂ K ℂ) ↔
        IsUnitarizableDistinguishedConstituent (V := (P η).toSubmodule)
          (L := GroupLieAlgebra 𝓘(ℝ, EG) G) (P η).toRepresentation (d η)
          (Representation.trivial ℂ K ℂ) := by
  classical
  let I := 𝓘(ℝ, EG)
  let IB := 𝓘(ℝ, EB)
  let IK := 𝓘(ℝ, EK)
  let : CompleteSpace EK := FiniteDimensional.complete ℝ EK
  dsimp only
  let roots := (Finset.univ.filter (fun β : a.root ↦ 0 < β.1 H₀)).image
    (fun β ↦ (β.1 : a →ₗ[ℝ] ℝ).comp c₀.symm.toLinearMap)
  let Hα := c₀ ⟨φ α sl2H, hH α⟩
  let αA := (α.1 : a →ₗ[ℝ] ℝ).comp c₀.symm.toLinearMap
  let αC := (Algebra.linearMap ℝ ℂ).comp αA
  let «λ» := (1 / 2 : ℝ) • αC
  let z := ν Hα
  let ν₀ := ν - z • «λ»
  let line := fun w : ℂ ↦ ν₀ + w • «λ»
  let P := fun ξ ↦ normalizedPrincipalSeries I B K m logA
    (Representation.trivial ℂ M ℂ) roots ξ
  let d := fun ξ ↦ normalizedPrincipalSeriesLieAction I B K m logA
    (Representation.trivial ℂ M ℂ) roots ξ
  let C := B.comap K.subtype
  let U := smoothFiniteCoinducedSubrepresentation IK
    (MonoidHom.id K) C.subtype (Representation.trivial ℂ C ℂ)
  let : AddCommGroup U.toSubmodule := Submodule.addCommGroup (R := ℂ) U.toSubmodule
  let ρ := U.toRepresentation
  have hAffine := original_compactPrincipalSeries_lieAction_affine
    B K M hM hsq m logA hm hlog b k hBK hb hk roots
  let e := Classical.choose hAffine
  have he := (Classical.choose_spec hAffine).1
  have heInv := (Classical.choose_spec hAffine).2.1
  have haffine := (Classical.choose_spec hAffine).2.2
  have hCoordinates := original_simple_root_normalized_parameter_coordinates
      a ϑ ha φ hφ hH hE hτ H₀ hreg c₀ α hSimple
  have htwo := Classical.choose hCoordinates
  have hhalf := (Classical.choose_spec hCoordinates).1
  have hreflect := (Classical.choose_spec hCoordinates).2.1
  have «hλ» := (Classical.choose_spec hCoordinates).2.2.1
  have hline := (Classical.choose_spec hCoordinates).2.2.2
  have hν₀ : ν₀ Hα = 0 := by
    change ν Hα - z * «λ» Hα = 0
    rw [«hλ»]
    simp only [z, mul_one, sub_self]
  have hlineReflect := (hline ν₀ hν₀).1
  have hlineOdd (n : ℕ) : line (2 * (n : ℂ) + 1) Hα =
      ((2 * n + 1 : ℕ) : ℂ) := by
    change ν₀ Hα + (2 * (n : ℂ) + 1) * «λ» Hα = _
    rw [hν₀, «hλ»]
    push_cast
    ring
  have hlineη (w : ℂ) :
      line w - line w Hα • αC = line (-w) := by
    have h := (hreflect (line w)).symm.trans (hlineReflect w)
    simpa only [line, neg_smul, sub_eq_add_neg] using h
  have hHaar := exists_original_sphericalPrincipalSeries_vector_and_haar_functional
      B K M hM hsq m logA hm hlog b k hBK hb hk roots (0 : A →ₗ[ℝ] ℂ)
  let v₀ := Classical.choose hHaar
  have hv₀one := (Classical.choose_spec hHaar).1
  have hv₀ := (Classical.choose_spec hHaar).2.2.1
  let l₀ := Classical.choose ((Classical.choose_spec hHaar).2.2.2)
  have hl₀ := (Classical.choose_spec ((Classical.choose_spec hHaar).2.2.2)).1
  have hKl₀ := (Classical.choose_spec ((Classical.choose_spec hHaar).2.2.2)).2.1
  have hρbase := (Classical.choose_spec ((Classical.choose_spec hHaar).2.2.2)).2.2.2.1
  have hdimbase := (Classical.choose_spec ((Classical.choose_spec hHaar).2.2.2)).2.2.2.2.1
  let v : (Representation.invariants (V := U.toSubmodule) ρ) := ⟨e 0 (v₀ : (P 0).toSubmodule), fun u ↦ by
    have h := (e 0).toIntertwiningMap.isIntertwining (P 0).toRepresentation ρ u
      (v₀ : (P 0).toSubmodule)
    rw [v₀.property u] at h
    exact h.symm⟩
  have hv : v ≠ 0 := by
    intro hz
    apply hv₀
    apply Subtype.ext
    apply (e 0).injective
    have hzero := congrArg (fun w : (Representation.invariants (V := U.toSubmodule) ρ) ↦ (w : U.toSubmodule)) hz
    change e 0 (v₀ : (P 0).toSubmodule) = 0 at hzero
    change e 0 (v₀ : (P 0).toSubmodule) = e 0 0
    simpa only [map_zero] using hzero
  have hvone (u : K) : v.val.val.val u = 1 := by
    change (e 0 (v₀ : (P 0).toSubmodule)).val.val u = 1
    rw [he]
    have h := congrArg (fun f : (P 0).toSubmodule ↦ f.val.val (1 : G))
      (v₀.property u)
    have hfixed : v₀.val.val.val (u : G) = v₀.val.val.val (1 : G) := by
      change v₀.val.val.val ((1 : G) * (u : G)) = v₀.val.val.val (1 : G) at h
      simpa only [one_mul] using h
    exact hfixed.trans hv₀one
  have hρ : IsSmoothLocallyFinite (I := IK) (K := K) (V := U.toSubmodule) ρ :=
    isSmoothLocallyFinite_smoothFiniteCoinduced IK IK
      (MonoidHom.id K) C.subtype (Representation.trivial ℂ C ℂ) contMDiff_id
  have hdim : Module.finrank ℂ (Representation.invariants (V := U.toSubmodule) ρ) = 1 :=
    (finrank_invariants_of_equiv (e 0)).symm.trans hdimbase
  let : Module ℝ U.toSubmodule := Module.restrictScalars ℝ ℂ U.toSubmodule
  let : IsScalarTower ℝ ℂ U.toSubmodule :=
    IsScalarTower.restrictScalars ℝ ℂ U.toSubmodule
  let l : U.toSubmodule →ₗ[ℂ] ℂ :=
    l₀.comp (e 0).symm.toLinearEquiv.toLinearMap
  have hl : l (v : U.toSubmodule) = 1 := by
    change l₀ ((e 0).symm (e 0 (v₀ : (P 0).toSubmodule))) = 1
    exact (congrArg l₀ ((e 0).symm_apply_apply (v₀ : (P 0).toSubmodule))).trans hl₀
  have hlK (u : K) (x : U.toSubmodule) : l (ρ u x) = l x := by
    change l₀ ((e 0).symm (ρ u x)) = l₀ ((e 0).symm x)
    have hinter : (e 0).symm (ρ u x) =
        (P 0).toRepresentation u ((e 0).symm x) :=
      (e 0).symm.toIntertwiningMap.isIntertwining ρ (P 0).toRepresentation u x
    exact (congrArg l₀ hinter).trans (hKl₀ u ((e 0).symm x))
  let w : ∀ q : ℂ, Representation.invariants (V := (P (line q)).toSubmodule) (P (line q)).toRepresentation := fun q ↦
    ⟨(e (line q)).symm (v : U.toSubmodule), fun u ↦ by
      have h := (e (line q)).symm.toIntertwiningMap.isIntertwining
        ρ (P (line q)).toRepresentation u (v : U.toSubmodule)
      rw [v.property u] at h
      exact h.symm⟩
  have hwone (q : ℂ) : (w q).val.val.val (1 : G) = 1 := by
    have h := he (line q) ((e (line q)).symm (v : U.toSubmodule)) (1 : K)
    rw [(e (line q)).apply_symm_apply] at h
    exact h.symm.trans (hvone 1)
  let c := fun n : ℕ ↦ ∫ t in (0 : ℝ)..Real.pi, (Real.sin t : ℂ) ^ (2 * n)
  have hIntegral (n : ℕ) :
      ∃ T : Representation.IntertwiningMap (A := ℂ) (G := K)
          (V := (P (line (2 * (n : ℂ) + 1))).toSubmodule)
          (W := (P (line (-(2 * (n : ℂ) + 1)))).toSubmodule)
          (P (line (2 * (n : ℂ) + 1))).toRepresentation
          (P (line (-(2 * (n : ℂ) + 1)))).toRepresentation,
        (∀ (X : ℂ ⊗[ℝ] GroupLieAlgebra I G)
          (f : (P (line (2 * (n : ℂ) + 1))).toSubmodule),
          T (d (line (2 * (n : ℂ) + 1)) X f) =
            d (line (-(2 * (n : ℂ) + 1))) X (T f)) ∧
        e (line (-(2 * (n : ℂ) + 1)))
            (T ((e (line (2 * (n : ℂ) + 1))).symm (v : U.toSubmodule))) =
          c n • (v : U.toSubmodule) ∧ c n ≠ 0 := by
    have hraw := exists_original_simple_root_integral_lie_intertwiner
      B K M hM hsq hB hK R hR hRi a ϑ ha φ hφ hH hE hτ H₀ hreg hBimage hsum
        m logA hm hlog c₀ hlogCartan b k hBK hb hk α hSimple r hr hpi hconj
        Φ hΦ hdΦ (line (2 * (n : ℂ) + 1)) n (hlineOdd n)
    dsimp only at hraw
    let nativeTarget : A →ₗ[ℝ] ℂ :=
      line (2 * (n : ℂ) + 1) -
        line (2 * (n : ℂ) + 1) Hα • αC
    let Packet := fun ξ : A →ₗ[ℝ] ℂ ↦
      ∃ T : Representation.IntertwiningMap (A := ℂ) (G := K)
          (V := (P (line (2 * (n : ℂ) + 1))).toSubmodule)
          (W := (P ξ).toSubmodule)
          (P (line (2 * (n : ℂ) + 1))).toRepresentation (P ξ).toRepresentation,
        (∀ (X : ℂ ⊗[ℝ] GroupLieAlgebra I G)
            (f : (P (line (2 * (n : ℂ) + 1))).toSubmodule),
          T (d (line (2 * (n : ℂ) + 1)) X f) = d ξ X (T f)) ∧
        (∀ (vP : Representation.invariants
              (V := (P (line (2 * (n : ℂ) + 1))).toSubmodule)
              (P (line (2 * (n : ℂ) + 1))).toRepresentation)
            (vQ : Representation.invariants (V := (P ξ).toSubmodule)
              (P ξ).toRepresentation),
          vP.val.val.val (1 : G) = 1 → vQ.val.val.val (1 : G) = 1 →
            T (vP : (P (line (2 * (n : ℂ) + 1))).toSubmodule) =
              c n • (vQ : (P ξ).toSubmodule)) ∧ c n ≠ 0
    let Traw : Representation.IntertwiningMap (A := ℂ) (G := K)
        (V := (P (line (2 * (n : ℂ) + 1))).toSubmodule)
        (W := (P nativeTarget).toSubmodule)
        (P (line (2 * (n : ℂ) + 1))).toRepresentation
        (P nativeTarget).toRepresentation := Classical.choose hraw
    have hLie : ∀ (X : ℂ ⊗[ℝ] GroupLieAlgebra I G)
        (f : (P (line (2 * (n : ℂ) + 1))).toSubmodule),
        Traw (d (line (2 * (n : ℂ) + 1)) X f) =
          d nativeTarget X (Traw f) := (Classical.choose_spec hraw).2.1
    have hNative : Packet nativeTarget := Exists.intro Traw
      (And.intro hLie (And.intro (Classical.choose_spec hraw).2.2.1
        (Classical.choose_spec hraw).2.2.2.1))
    have hTarget : nativeTarget = line (-(2 * (n : ℂ) + 1)) :=
      hlineη (2 * (n : ℂ) + 1)
    have hPacket : Packet (line (-(2 * (n : ℂ) + 1))) :=
      Eq.mp (congrArg Packet hTarget) hNative
    let T : Representation.IntertwiningMap (A := ℂ) (G := K)
        (V := (P (line (2 * (n : ℂ) + 1))).toSubmodule)
        (W := (P (line (-(2 * (n : ℂ) + 1)))).toSubmodule)
        (P (line (2 * (n : ℂ) + 1))).toRepresentation
        (P (line (-(2 * (n : ℂ) + 1)))).toRepresentation := Classical.choose hPacket
    have hTLie : ∀ (X : ℂ ⊗[ℝ] GroupLieAlgebra I G)
        (f : (P (line (2 * (n : ℂ) + 1))).toSubmodule),
        T (d (line (2 * (n : ℂ) + 1)) X f) =
          d (line (-(2 * (n : ℂ) + 1))) X (T f) :=
      (Classical.choose_spec hPacket).1
    have hTsphere := (Classical.choose_spec hPacket).2.1
    have hmass : c n ≠ 0 := (Classical.choose_spec hPacket).2.2
    have hsphere : e (line (-(2 * (n : ℂ) + 1)))
        (T ((e (line (2 * (n : ℂ) + 1))).symm (v : U.toSubmodule))) =
          c n • (v : U.toSubmodule) := by
      have h := hTsphere (w (2 * (n : ℂ) + 1)) (w (-(2 * (n : ℂ) + 1)))
        (hwone _) (hwone _)
      have h' := congrArg (e (line (-(2 * (n : ℂ) + 1)))) h
      simpa only [w, map_smul, (e (line (-(2 * (n : ℂ) + 1)))).apply_symm_apply]
        using h'
    exact Exists.intro T (And.intro hTLie (And.intro hsphere hmass))
  let T := fun n ↦ Classical.choose (hIntegral n)
  have hTLie := fun n ↦ (Classical.choose_spec (hIntegral n)).1
  have hTsphere := fun n ↦ (Classical.choose_spec (hIntegral n)).2.1
  have hmass := fun n ↦ (Classical.choose_spec (hIntegral n)).2.2
  let Dc : (A →ₗ[ℝ] ℂ) →
      (ℂ ⊗[ℝ] GroupLieAlgebra I G) → Module.End ℂ U.toSubmodule :=
    fun ξ X ↦
      let ec : (P ξ).toSubmodule ≃ₗ[ℂ] U.toSubmodule := (e ξ).toLinearEquiv
      let ax : Module.End ℂ (P ξ).toSubmodule := d ξ X
      LinearEquiv.lieConj (R := ℂ)
        (M₁ := (P ξ).toSubmodule) (M₂ := U.toSubmodule) ec ax
  have hAffineLine (q : ℂ) (X : ℂ ⊗[ℝ] GroupLieAlgebra I G) :
      Dc (line q) X = Dc (line 0) X +
        q • (Dc (line 1) X - Dc (line 0) X) := by
    have hZeroParam : line (0 : ℂ) = ν₀ := by
      simp only [line, zero_smul, add_zero]
    have hOneParam : line (1 : ℂ) = ν₀ + «λ» := by
      simp only [line, one_smul]
    have hAtQ : Dc (line q) X = Dc ν₀ X +
        q • (Dc (ν₀ + «λ») X - Dc ν₀ X) :=
      haffine ν₀ «λ» q X
    have hZeroOp := congrArg (fun ξ ↦ Dc ξ X) hZeroParam
    have hOneOp := congrArg (fun ξ ↦ Dc ξ X) hOneParam
    have hRhs := congrArg₂
      (fun (S T : Module.End ℂ U.toSubmodule) ↦ S + q • (T - S))
      hZeroOp hOneOp
    exact hAtQ.trans hRhs.symm
  let PropAt : (A →ₗ[ℝ] ℂ) → Prop := fun ξ =>
    IsUnitarizableDistinguishedConstituent
      (V := (P ξ).toSubmodule) (L := GroupLieAlgebra I G)
      (P ξ).toRepresentation (d ξ) (Representation.trivial ℂ K ℂ)
  let Vline : ℂ → Type _ := fun q => (P (line q)).toSubmodule
  let : ∀ q, AddCommGroup (Vline q) :=
    fun q => Submodule.addCommGroup (R := ℂ) (P (line q)).toSubmodule
  let : ∀ q, Module ℂ (Vline q) :=
    fun q => Submodule.module (P (line q)).toSubmodule
  let πline : ∀ q, Representation ℂ K (Vline q) :=
    fun q => (P (line q)).toRepresentation
  let dline : ∀ q, (ℂ ⊗[ℝ] GroupLieAlgebra I G) →ₗ⁅ℂ⁆ Module.End ℂ (Vline q) :=
    fun q => d (line q)
  let eline : ∀ q, Representation.Equiv (πline q) ρ :=
    fun q => e (line q)
  have hSmoothLine (q : ℂ) :
      IsSmoothLocallyFinite (I := IK) (K := K) (V := Vline q) (πline q) :=
    (normalizedPrincipalSeries_spherical_properties_of_global_factors
      (EG := EG) (EB := EB) (EK := EK) (G := G) (A := A)
      B K M hM hsq m logA hm hlog b k hBK hb hk roots (line q)).1
  have hU := original_family_reflection_unitarity_of_affine_compact_realization
    (E := EK) (H := EK) (K := K) (L := GroupLieAlgebra I G)
    (U := U.toSubmodule) (I := IK)
    Vline πline dline ρ eline hSmoothLine
    hρ hdim v hv l hl hlK
    hAffineLine
    T hTLie c hmass hTsphere
  have hνline : line z = ν := by
    change ν - z • «λ» + z • «λ» = ν
    abel
  have hηline : line (-z) = ν - ν Hα • αC := by
    rw [← hlineη, hνline]
  have hEndpoints : PropAt (line z) ↔ PropAt (line (-z)) := hU z
  exact Eq.mp
    (congrArg₂ (fun ξ η => PropAt ξ ↔ PropAt η) hνline hηline) hEndpoints

end Langlands.RealCoveringGroups
