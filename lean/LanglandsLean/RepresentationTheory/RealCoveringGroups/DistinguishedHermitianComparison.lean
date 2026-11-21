import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactHaarDistinguishedQuotient

/-! # Invariant forms under distinguished subquotient comparison -/

noncomputable section

open scoped TensorProduct ComplexConjugate

namespace Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing

local instance hermitianComparisonModuleReal (W : Type*)
    [AddCommGroup W] [Module ℂ W] : Module ℝ W :=
  Module.restrictScalars ℝ ℂ W

local instance hermitianComparisonScalarTower (W : Type*)
    [AddCommGroup W] [Module ℂ W] : IsScalarTower ℝ ℂ W :=
  IsScalarTower.restrictScalars ℝ ℂ W

local instance hermitianComparisonSubmoduleAddCommGroup {K g W : Type*}
    [Group K] [AddCommGroup W] [Module ℂ W] [LieRing g] [LieAlgebra ℂ g]
    {ρ : Representation ℂ K W} {d : g →ₗ⁅ℂ⁆ Module.End ℂ W}
    (S : Submodule (jointActionAlgebra ρ d) W) : AddCommGroup S :=
  Submodule.addCommGroup (R := jointActionAlgebra ρ d) (M := W) S

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- A nonzero invariant Hermitian form passes across a joint comparison
of distinguished simple subquotients.

Blueprint: unitary_shimura.distinguished_paired_quotients
-/
theorem HasHermitianDistinguishedSubquotient.of_comparison
    {K L U V W : Type*} [Group K] [LieRing L] [LieAlgebra ℝ L]
    [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W]
    {μ : Representation ℂ K U}
    {ρ : Representation ℂ K V} {π : Representation ℂ K W}
    {d : (ℂ ⊗[ℝ] L) →ₗ⁅ℂ⁆ Module.End ℂ V}
    {s : (ℂ ⊗[ℝ] L) →ₗ⁅ℂ⁆ Module.End ℂ W}
    (h : HasHermitianDistinguishedSubquotient ρ μ d)
    (heq : JointCompactTypeSubquotientsEquivalent μ ρ d π s)
    (hπ : HasDistinguishedJointTypeSubquotient μ π s) :
    HasHermitianDistinguishedSubquotient π μ s := by
  obtain ⟨P, N, hP, hmult, H, hH, hInv⟩ := h
  obtain ⟨S, T, hS, hmult', _⟩ := hπ
  let P' := P ⧸ N
  let S' := S ⧸ T
  let ρ' := algebraActionRepresentation (jointActionCompactHom ρ d) P'
  let π' := algebraActionRepresentation (jointActionCompactHom π s) S'
  have hp : 0 < Module.finrank ℂ (μ.IntertwiningMap ρ') := hmult.symm ▸ Nat.zero_lt_one
  have hs : 0 < Module.finrank ℂ (μ.IntertwiningMap π') := hmult'.symm ▸ Nat.zero_lt_one
  let : Module.Finite ℂ (μ.IntertwiningMap ρ') := Module.finite_of_finrank_pos hp
  let : Module.Finite ℂ (μ.IntertwiningMap π') := Module.finite_of_finrank_pos hs
  obtain ⟨f, hf⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hp
  obtain ⟨f', hf'⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hs
  obtain ⟨e, he⟩ := heq.symm S T P N hS hP f' f hf' hf
  let F : S' →ₗ⋆[ℂ] S' →ₗ[ℂ] ℂ :=
    LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ) (fun v w ↦ H (e v) (e w))
      (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
      (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
  have hF : F ≠ 0 := by
    intro hz
    apply hH
    apply DFunLike.ext
    intro v
    apply DFunLike.ext
    intro w
    obtain ⟨x, rfl⟩ := e.surjective v
    obtain ⟨y, rfl⟩ := e.surjective w
    change F x y = 0
    rw [hz, LinearMap.zero_apply, LinearMap.zero_apply]
  unfold HasHermitianDistinguishedSubquotient
  refine ⟨S, T, hS, hmult', F, hF, ⟨?_, ?_, ?_⟩⟩
  · exact ⟨fun v w ↦ hInv.1.eq (e v) (e w)⟩
  · intro k v w
    change H (e (π' k v)) (e (π' k w)) = H (e v) (e w)
    have hk (u : S') : e (π' k u) = ρ' k (e u) :=
      e.toIntertwiningMap.isIntertwining π' ρ' k u
    rw [hk, hk]
    exact hInv.2.1 k _ _
  · intro X v w
    let ds := jointActionLieRepresentation π s S'
    let dr := jointActionLieRepresentation ρ d P'
    change H (e (ds (1 ⊗ₜ[ℝ] X) v)) (e w) +
      H (e v) (e (ds (1 ⊗ₜ[ℝ] X) w)) = 0
    have hx (u : S') : e (ds (1 ⊗ₜ[ℝ] X) u) = dr (1 ⊗ₜ[ℝ] X) (e u) :=
      he (1 ⊗ₜ[ℝ] X) u
    rw [hx, hx]
    exact hInv.2.2 X _ _

end Langlands.RealCoveringGroups
