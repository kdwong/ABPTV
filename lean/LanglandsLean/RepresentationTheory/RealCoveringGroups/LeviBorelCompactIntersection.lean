import LanglandsLean.RepresentationTheory.RealCoveringGroups.SmoothLocallyFinitePart
import Mathlib.RepresentationTheory.Coinduced

/-! # The Levi Borel–compact intersection and its equivariant functions -/

noncomputable section

open Representation
open scoped Manifold

namespace Langlands.RealCoveringGroups

/-- The compact intersection of the original Borel is the image of the
compact intersection of the Levi Borel under the Levi inclusion.

Blueprint: unitary_shimura.normalized_induction_stages
-/
theorem exists_mulEquiv_leviBorelCompactIntersection
    {G : Type*} [Group G] (B P L K : Subgroup G) (hBP : B ≤ P) (hPK : P ⊓ K ≤ L) :
    let M := K.comap L.subtype
    let D := B.comap L.subtype
    let N := D.comap M.subtype
    let R := B.comap K.subtype
    let a := L.subtype.subgroupComap K
    ∃ e : N ≃* R, ∀ n : N, (e n : K) = a (n : M) := by
  intro M D N R a
  let f : N →* R := (a.comp N.subtype).codRestrict R (fun n ↦ n.property)
  have hf : Function.Injective f := by
    intro n n' h
    apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun r : R ↦ ((r : K) : G)) h
  have hs : Function.Surjective f := by
    intro r
    let l : L := ⟨(r : K), hPK ⟨hBP r.property, (r : K).property⟩⟩
    let m : M := ⟨l, (r : K).property⟩
    let n : N := ⟨m, r.property⟩
    exact ⟨n, Subtype.ext (Subtype.ext rfl)⟩
  exact ⟨MulEquiv.ofBijective f ⟨hf, hs⟩, fun _ ↦ rfl⟩

local instance compactIntersectionModuleReal (V : Type*) [AddCommGroup V] [Module ℂ V] :
    Module ℝ V := Module.restrictScalars ℝ ℂ V

local instance compactIntersectionScalarTower (V : Type*) [AddCommGroup V] [Module ℂ V] :
    IsScalarTower ℝ ℂ V := IsScalarTower.restrictScalars ℝ ℂ V

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 900000 in
/-- A surjective change of the inducing group with pulled-back
coefficients preserves the smooth locally finite equivariant functions.

Blueprint: unitary_shimura.normalized_induction_stages
-/
theorem exists_equiv_smoothCompactCoinduced_comp_inducing
    {C D K V E H : Type*} [Monoid C] [Monoid D] [Group K]
    [AddCommGroup V] [Module ℂ V] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [TopologicalSpace K] [ChartedSpace H K]
    (I : ModelWithCorners ℝ E H) (j : D →* K) (p : C →* D)
    (hp : Function.Surjective p) (σ : Representation ℂ D V) :
    let S := smoothLocallyFinitePart I (coind j σ)
    let T := smoothLocallyFinitePart I (coind (j.comp p) (σ.comp p))
    ∃ e : Representation.Equiv S.toRepresentation T.toRepresentation,
      ∀ (f : S.toSubmodule) (k : K), (e f).val.val k = f.val.val k := by
  intro S T
  let F := coindV j σ
  let U := coindV (j.comp p) (σ.comp p)
  let L : F ≃ₗ[ℂ] U :=
    { toFun := fun f ↦ ⟨f.val, fun c k ↦ f.property (p c) k⟩
      invFun := fun f ↦ ⟨f.val, fun d k ↦ by
        obtain ⟨c, rfl⟩ := hp d
        exact f.property c k⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let e : (coind j σ).Equiv (coind (j.comp p) (σ.comp p)) :=
    Representation.Equiv.mk L (fun _ ↦ LinearMap.ext fun _ ↦ rfl)
  let A := smoothLocallyFinitePartMap I e.toIntertwiningMap
  let B := smoothLocallyFinitePartMap I e.symm.toIntertwiningMap
  have hleft (f : S.toSubmodule) : B (A f) = f :=
    Subtype.ext (e.symm_apply_apply f.val)
  have hright (f : T.toSubmodule) : A (B f) = f :=
    Subtype.ext (e.apply_symm_apply f.val)
  exact ⟨A.ofBijective ⟨Function.LeftInverse.injective hleft,
    Function.RightInverse.surjective hright⟩, fun _ _ ↦ rfl⟩

end Langlands.RealCoveringGroups
