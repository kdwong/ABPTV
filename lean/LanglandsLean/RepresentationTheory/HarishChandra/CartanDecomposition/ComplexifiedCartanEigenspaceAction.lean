import LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.ComplexifiedComplement

/-! # Adjoint action on the complexified Cartan decomposition -/

noncomputable section

open LieAlgebra
open scoped ContDiff Manifold TensorProduct

namespace Langlands.RealCoveringGroups

set_option backward.isDefEq.respectTransparency false in
private theorem baseChange_mem_of_mem
    {L : Type*} [AddCommGroup L] [Module ℝ L] (P : Submodule ℝ L)
    (f : L →ₗ[ℝ] L) (hf : ∀ x ∈ P, f x ∈ P)
    {x : ℂ ⊗[ℝ] L} (hx : x ∈ P.baseChange ℂ) :
    f.baseChange ℂ x ∈ P.baseChange ℂ := by
  let fP := f.restrict hf
  have he : f.comp P.subtype = P.subtype.comp fP := rfl
  obtain ⟨v, rfl⟩ := hx
  exact ⟨fP.baseChange ℂ v, by
    rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, ← he,
      LinearMap.baseChange_comp, LinearMap.comp_apply]⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1200000 in
/-- The compact action on the complexified negative eigenspace is the
restriction of the ambient adjoint action, and the projection along
the complexified fixed subalgebra is equivariant.

Blueprint: unitary_shimura.distinguished_factor
-/
theorem exists_complexifiedCartanEigenspaceAction
    {L K : Type*} [LieRing L] [LieAlgebra ℝ L] [Group K]
    (θ : L ≃ₗ⁅ℝ⁆ L) (hθ : Function.Involutive θ)
    (r : K → L →ₗ[ℝ] L) (hr : ∀ t X, θ (r t X) = r t (θ X))
    (R : Representation ℂ K (ℂ ⊗[ℝ] L))
    (hR : ∀ t, R t = (r t).baseChange ℂ) :
    let g := ℂ ⊗[ℝ] L
    let p := (Module.End.eigenspace θ.toLinearMap (-1)).baseChange ℂ
    let k := complexifiedLieSubalgebra (fixedLieSubalgebra θ)
    ∃ (s : Representation ℂ K p) (q : g →ₗ[ℂ] p),
      (∀ t (x : p), (s t x : g) = R t (x : g)) ∧
      (∀ X : g, X - (q X : g) ∈ k) ∧
      (∀ t X, q (R t X) = s t (q X)) ∧
      (∀ t (X : k), R t (X : g) ∈ k) := by
  intro g p k
  let p₀ := Module.End.eigenspace θ.toLinearMap (-1)
  let k₀ := fixedLieSubalgebra θ
  have hp₀ (t : K) (x : L) (hx : x ∈ p₀) : r t x ∈ p₀ := by
    rw [Module.End.mem_eigenspace_iff, neg_one_smul] at hx ⊢
    change θ (r t x) = -r t x
    rw [hr, show θ x = -x from hx, map_neg]
  have hk₀ (t : K) (x : L) (hx : x ∈ k₀.toSubmodule) : r t x ∈ k₀.toSubmodule := by
    change r t x ∈ fixedLieSubalgebra θ
    rw [mem_fixedLieSubalgebra, hr, (mem_fixedLieSubalgebra θ x).mp hx]
  have hp (t : K) (x : g) (hx : x ∈ p) : R t x ∈ p := by
    rw [hR]
    exact baseChange_mem_of_mem p₀ (r t) (hp₀ t) hx
  have hk (t : K) (X : k) : R t (X : g) ∈ k := by
    rw [hR]
    exact baseChange_mem_of_mem k₀.toSubmodule (r t) (hk₀ t) X.property
  let s : Representation ℂ K p :=
    { toFun := fun t ↦ (R t).restrict (hp t)
      map_one' := by
        apply LinearMap.ext
        intro x
        apply Subtype.ext
        change R 1 (x : g) = (x : g)
        rw [map_one]
        rfl
      map_mul' := by
        intro t u
        apply LinearMap.ext
        intro x
        apply Subtype.ext
        change R (t * u) (x : g) = R t (R u (x : g))
        rw [map_mul]
        rfl }
  let hc := isCompl_complexified_cartan_eigenspaces θ hθ
  let q := p.projectionOnto k.toSubmodule hc
  have hq₁ (x : p) : q (x : g) = x := p.projectionOnto_apply_left hc x
  have hq₂ (X : g) : X - (q X : g) ∈ k := by
    apply (Submodule.projectionOnto_apply_eq_zero_iff hc).mp
    change q (X - (q X : g)) = 0
    rw [map_sub, hq₁, sub_self]
  refine ⟨s, q, fun _ _ ↦ rfl, hq₂, fun t X ↦ ?_, hk⟩
  have hrem : q (R t (X - (q X : g))) = 0 :=
    p.projectionOnto_apply_of_mem_right hc (hk t ⟨_, hq₂ X⟩)
  rw [map_sub, map_sub, sub_eq_zero] at hrem
  exact hrem.trans (hq₁ (s t (q X)))

/-- The scalar extension of an eigenspace has the same eigenvalue
for the scalar-extended automorphism.

Blueprint: unitary_shimura.distinguished_factor
-/
theorem complexificationLieEquiv_apply_of_eigenvalue
    {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    (θ : L ≃ₗ⁅ℝ⁆ L) (p : Submodule ℝ L) (c : ℝ)
    (hp : ∀ x ∈ p, θ x = c • x)
    (X : ℂ ⊗[ℝ] L) (hX : X ∈ p.baseChange ℂ) :
    complexificationLieEquiv θ X = (c : ℂ) • X := by
  obtain ⟨v, rfl⟩ := hX
  induction v using TensorProduct.induction_on with
  | zero => simp only [map_zero, smul_zero]
  | tmul z x =>
    rw [LinearMap.baseChange_tmul]
    change complexificationLieEquiv θ (z ⊗ₜ[ℝ] (x : L)) = (c : ℂ) • (z ⊗ₜ[ℝ] (x : L))
    rw [complexificationLieEquiv_tmul, hp _ x.property,
      TensorProduct.tmul_smul]
    exact (IsScalarTower.algebraMap_smul ℂ c _).symm
  | add x y hx hy => simp only [map_add, smul_add, hx, hy]

end Langlands.RealCoveringGroups
