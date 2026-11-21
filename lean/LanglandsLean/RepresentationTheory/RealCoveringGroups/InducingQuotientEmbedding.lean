import LanglandsLean.RepresentationTheory.RealCoveringGroups.SmoothCompactRealization
import LanglandsLean.RepresentationTheory.RealCoveringGroups.DifferentiatedInduction
import LanglandsLean.RepresentationTheory.RealCoveringGroups.FiniteSmoothSubrepresentation
import LanglandsLean.RepresentationTheory.RealCoveringGroups.JointActionAlgebra

/-!
# Embedding in smooth induction from an inducing quotient

The quotient map is recovered by evaluation at the identity. The
compatibility of the Lie actions can be checked there along the
inducing and compact tangent directions.
-/

noncomputable section

open scoped Manifold ContDiff TensorProduct

namespace Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing

variable {EG HG EB HB EK HK G V W : Type*} [Group G] [TopologicalSpace G]
  [NormedAddCommGroup EG] [NormedSpace ℝ EG] [TopologicalSpace HG]
  [CompleteSpace EG] [FiniteDimensional ℝ EG]
  (IG : ModelWithCorners ℝ EG HG) [ChartedSpace HG G] [LieGroup IG ∞ G]
  (B K : Subgroup G)
  [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
  (IB : ModelWithCorners ℝ EB HB) [ChartedSpace HB B]
  [NormedAddCommGroup EK] [NormedSpace ℝ EK] [TopologicalSpace HK]
  (IK : ModelWithCorners ℝ EK HK) [ChartedSpace HK K] [LieGroup IK ∞ K]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
  [IsScalarTower ℝ ℂ V] [Module.Finite ℂ V]
  [AddCommGroup W] [Module ℂ W] [Module ℝ W] [IsScalarTower ℝ ℂ W]
  (σ : Representation ℂ B V) (π : Representation ℂ K W)

local instance : LieGroup IG (minSmoothness ℝ 3) G :=
  LieGroup.of_le (n := ∞) (by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact (inferInstance : ENat.LEInfty (3 : ℕ∞ω)).out)

set_option quotPrecheck false
local notation "P" => smoothFiniteCoinducedSubrepresentation IG K.subtype B.subtype σ
local notation "dP" => differentiatedInducedAction (I := IG) K.subtype B.subtype σ
local notation "gC" => ℂ ⊗[ℝ] GroupLieAlgebra IG G
local notation "BK" => B.comap K.subtype
local notation "dB" => LieGroups.homLieDifferential (I := IB) (J := IG) B.subtype
local notation "dK" => LieGroups.homLieDifferential (I := IK) (J := IG) K.subtype
local notation "Ad[" k "]" => TensorProduct.map (LinearMap.id : ℂ →ₗ[ℝ] ℂ)
  (LieGroups.lieAdjoint (I := IG) (k : G)).toLinearMap

local instance : AddCommGroup ((P).toSubmodule) :=
  Submodule.addCommGroup (R := ℂ) (M := Representation.coindV B.subtype σ) ((P).toSubmodule)

omit [Module ℝ W] [IsScalarTower ℝ ℂ W] in
set_option backward.isDefEq.respectTransparency false in
private theorem lie_intertwining_of_evaluation_at_one
    (d : gC →ₗ⁅ℂ⁆ Module.End ℂ W)
    (hcov : ∀ (k : K) (X : gC) (w : W), π k (d X w) = d (Ad[k] X) (π k w))
    (hBK : ∀ g : G, ∃ (b : B) (k : K), (b : G) * (k : G) = g)
    (F : π.IntertwiningMap (P).toRepresentation)
    (he : ∀ (X : gC) (w : W), (F (d X w)).val.val 1 = (dP X (F w)).val.val 1) :
    ∀ (X : gC) (w : W), F (d X w) = dP X (F w) := by
  intro X w
  apply Subtype.ext
  apply Subtype.ext
  funext g
  obtain ⟨b, k, rfl⟩ := hBK g
  change (F (d X w)).val.val (B.subtype b * (k : G)) =
    (dP X (F w)).val.val (B.subtype b * (k : G))
  rw [(F (d X w)).val.property b (k : G), (dP X (F w)).val.property b (k : G)]
  apply congrArg (σ b)
  have h (f : (P).toSubmodule) : ((P).toRepresentation k f).val.val 1 =
      f.val.val (k : G) := by
    change f.val.val (1 * (k : G)) = f.val.val (k : G)
    rw [one_mul]
  rw [← h (F (d X w)), ← h (dP X (F w)), ← F.isIntertwining, hcov, he, F.isIntertwining]
  exact congrArg (fun f : (P).toSubmodule ↦ f.val.val 1)
    (differentiatedInducedAction_covariant K.subtype B.subtype σ k X (F w)).symm

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
/-- A nonzero map to the inducing space that intertwines the intersection
and the inducing differential gives an injective intertwiner from a
simple joint module to smooth compact-finite induction.

Blueprint: unitary_shimura.distinguished_factor
-/
theorem exists_injective_intertwiner_induction_of_inducingQuotient
    (hπ : IsSmoothLocallyFinite (I := IK) π)
    (d : gC →ₗ⁅ℂ⁆ Module.End ℂ W) [IsSimpleModule (jointActionAlgebra π d) W]
    (hcov : ∀ (k : K) (X : gC) (w : W), π k (d X w) = d (Ad[k] X) (π k w))
    (hcompat : ∀ (S : Subrepresentation π) (hS : Module.Finite ℂ S.toSubmodule)
      (_ : IsSmoothFiniteRepresentation (I := IK) hS S.toRepresentation)
      (w : S.toSubmodule) (Y : GroupLieAlgebra IK K),
      S.toSubmodule.subtype (finiteOrbitDerivative (I := IK) hS S.toRepresentation w Y) =
        d (1 ⊗ₜ[ℝ] dK Y) (w : W))
    (hBi : ContMDiff IB IG ∞ (B.subtype : B → G))
    (hKi : ContMDiff IK IG ∞ (K.subtype : K → G))
    (b : G → B) (k : G → K) (hBK : ∀ g, (b g : G) * (k g : G) = g)
    (hb : ContMDiff IG IB ∞ b) (hk : ContMDiff IG IK ∞ k)
    (hσ : ContMDiff (IB.prod 𝓘(ℝ, V)) 𝓘(ℝ, V) ∞ (fun p : B × V ↦ σ p.1 p.2))
    (hspan : ∀ X : GroupLieAlgebra IG G, ∃ (Y : GroupLieAlgebra IB B)
      (Z : GroupLieAlgebra IK K), dB Y + dK Z = X)
    (ℓ : W →ₗ[ℂ] V) (hℓ : ℓ ≠ 0)
    (hM : ∀ (m : BK) (w : W), ℓ (π m.val w) = σ (K.subtype.subgroupComap B m) (ℓ w))
    (hB : ∀ (Y : GroupLieAlgebra IB B) (w : W),
      ℓ (d (1 ⊗ₜ[ℝ] dB Y) w) =
        mfderiv IB 𝓘(ℝ, V) (fun p : B ↦ σ p (ℓ w)) 1 Y) :
    ∃ F : π.IntertwiningMap (P).toRepresentation, Function.Injective F ∧
      (∀ (X : gC) (w : W), F (d X w) = dP X (F w)) ∧
      ∀ w : W, (F w).val.val 1 = ℓ w := by
  let σM := σ.comp (K.subtype.subgroupComap B)
  let U := smoothFiniteCoinducedSubrepresentation IK (MonoidHom.id K) (BK).subtype σM
  let r : π.IntertwiningMap (Representation.coind (BK).subtype σM) :=
    { toLinearMap :=
        { toFun := fun w ↦ ⟨fun k ↦ ℓ (π k w), fun m k ↦ by
            change ℓ (π (m.val * k) w) = σ (K.subtype.subgroupComap B m) (ℓ (π k w))
            rw [map_mul, Module.End.mul_apply]
            exact hM m (π k w)⟩
          map_add' := fun _ _ ↦ Subtype.ext (funext fun _ ↦ by simp only [map_add]; rfl)
          map_smul' := fun _ _ ↦ Subtype.ext (funext fun _ ↦ by simp only [map_smul]; rfl) }
      isIntertwining' := fun k ↦ by
        apply LinearMap.ext
        intro w
        apply Subtype.ext
        funext u
        change ℓ (π u (π k w)) = ℓ (π (u * k) w)
        rw [map_mul, Module.End.mul_apply] }
  have hr (w : W) : r w ∈ U := by
    obtain ⟨S, hw, hS, hsm⟩ := hπ w
    refine ⟨?_, map_mem_kFiniteVectors r (hπ.isLocallyFinite w)⟩
    exact contMDiff_linearMap_finite_orbit hS S.toRepresentation hsm
      (ℓ.comp S.toSubmodule.subtype) ⟨w, hw⟩
  let q : π.IntertwiningMap U.toRepresentation :=
    ⟨r.toLinearMap.codRestrict U.toSubmodule hr, fun k ↦ by
      apply LinearMap.ext
      intro w
      exact Subtype.ext (r.isIntertwining _ _ k w)⟩
  obtain ⟨e, he⟩ :=
    exists_equiv_smoothFiniteCoinduced_restriction IG B K IB IK σ hKi b k hBK hb hk hσ
  let F : π.IntertwiningMap (P).toRepresentation := e.symm.toIntertwiningMap.comp q
  have hres (w : W) (u : K) : (F w).val.val (u : G) = ℓ (π u w) := by
    have h := he (F w) u
    change (e (e.symm (q w))).val.val u = (F w).val.val (u : G) at h
    rw [e.apply_symm_apply] at h
    exact h.symm
  have hEval (w : W) : (F w).val.val 1 = ℓ w := by
    simpa only [Subgroup.coe_one, map_one, Module.End.one_apply] using hres w 1
  have hEqB (Y : GroupLieAlgebra IB B) (w : W) :
      (F (d (1 ⊗ₜ[ℝ] dB Y) w)).val.val 1 = (dP (1 ⊗ₜ[ℝ] dB Y) (F w)).val.val 1 := by
    rw [hEval, hB, differentiatedInducedAction_tmul_apply]
    simp only [one_smul, rightTranslationDerivative, one_mul, mvfderiv_apply_eq_mfderiv_apply]
    let f : G → V := (F w).val.val
    have hf : ContMDiff IG 𝓘(ℝ, V) ∞ f := (F w).property.1
    have hfun : f ∘ (B.subtype : B → G) = fun p : B ↦ σ p (ℓ w) := by
      funext p
      change f (B.subtype p) = σ p (ℓ w)
      have h := (F w).val.property p 1
      simpa only [mul_one, hEval] using h
    have hc := mfderiv_comp_apply_of_eq (I := IB) (I' := IG) (I'' := 𝓘(ℝ, V)) (1 : B)
      (hf.mdifferentiableAt (by simp)) (hBi.mdifferentiableAt (by simp)) B.subtype.map_one Y
    rw [hfun] at hc
    exact hc
  have hEqK (Y : GroupLieAlgebra IK K) (w : W) :
      F (d (1 ⊗ₜ[ℝ] dK Y) w) = dP (1 ⊗ₜ[ℝ] dK Y) (F w) := by
    obtain ⟨S, hw, hS, hsm⟩ := hπ w
    let j : S.toRepresentation.IntertwiningMap π :=
      ⟨S.toSubmodule.subtype, fun _ ↦ by apply LinearMap.ext; intro x; rfl⟩
    let v : S.toSubmodule := ⟨w, hw⟩
    have h := differentiatedInducedAction_intertwiningMap_finiteOrbitDerivative
      K.subtype B.subtype σ hKi S.toRepresentation hS hsm (F.comp j) v Y
    change F (j (finiteOrbitDerivative (I := IK) hS S.toRepresentation v Y)) =
      dP (1 ⊗ₜ[ℝ] dK Y) (F w) at h
    have hv : j (finiteOrbitDerivative (I := IK) hS S.toRepresentation v Y) =
      d (1 ⊗ₜ[ℝ] dK Y) w := hcompat S hS hsm v Y
    rwa [hv] at h
  have hEvalLie (X : gC) (w : W) :
      (F (d X w)).val.val 1 = (dP X (F w)).val.val 1 := by
    let eval : (P).toSubmodule →ₗ[ℂ] V :=
      (LinearMap.proj 1).comp ((Representation.coindV B.subtype σ).subtype.comp (P).toSubmodule.subtype)
    let L : gC →ₗ[ℂ] V := (eval.comp F.toLinearMap).comp (d.toLinearMap.flip w)
    let R : gC →ₗ[ℂ] V := eval.comp ((dP).toLinearMap.flip (F w))
    change L X = R X
    have hreal (X : GroupLieAlgebra IG G) : L (1 ⊗ₜ[ℝ] X) = R (1 ⊗ₜ[ℝ] X) := by
      obtain ⟨Y, Z, hYZ⟩ := hspan X
      have h₁ : L (1 ⊗ₜ[ℝ] dB Y) = R (1 ⊗ₜ[ℝ] dB Y) := hEqB Y w
      have h₂ : L (1 ⊗ₜ[ℝ] dK Z) = R (1 ⊗ₜ[ℝ] dK Z) :=
        congrArg (fun f : (P).toSubmodule ↦ f.val.val 1) (hEqK Z w)
      rw [← hYZ, TensorProduct.tmul_add, map_add, map_add, h₁, h₂]
    induction X using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero]
    | tmul c X =>
      have hc : c ⊗ₜ[ℝ] X = c • ((1 : ℂ) ⊗ₜ[ℝ] X) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [hc, map_smul, map_smul, hreal X]
    | add X Y hX hY => rw [map_add, map_add, hX, hY]
  have hLie := lie_intertwining_of_evaluation_at_one IG B K σ π d hcov
    (fun g ↦ ⟨b g, k g, hBK g⟩) F hEvalLie
  obtain ⟨S, hS⟩ := (exists_jointActionSubmodule_iff π d F.toLinearMap.ker).mpr
    ⟨fun k w hw ↦ by
      change F (π k w) = 0
      rw [F.isIntertwining, show F w = 0 from hw, map_zero],
      fun X w hw ↦ by
        change F (d X w) = 0
        rw [hLie, show F w = 0 from hw, map_zero]⟩
  refine ⟨F, ?_, hLie, hEval⟩
  change Function.Injective F.toLinearMap
  refine (LinearMap.ker_eq_bot (f := F.toLinearMap)).mp ?_
  rcases eq_bot_or_eq_top S with h | h
  · rw [← hS, h]
    rfl
  · exfalso
    apply hℓ
    apply LinearMap.ext
    intro w
    have hw : w ∈ F.toLinearMap.ker := hS ▸ (show w ∈ S from h ▸ Submodule.mem_top)
    rw [← hEval, show F w = 0 from hw]
    rfl

end Langlands.RealCoveringGroups
