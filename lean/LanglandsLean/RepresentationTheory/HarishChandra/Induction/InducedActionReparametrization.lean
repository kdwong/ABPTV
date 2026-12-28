import LanglandsLean.RepresentationTheory.HarishChandra.Induction.DifferentiatedInduction

/-!
# Surjective changes of the compact acting group

The original invariant subspaces and smooth equivariant functions are
unchanged by a surjective change of the acting group. The resulting identity
on functions also intertwines differentiated right translation.
-/

noncomputable section

open scoped Manifold ContDiff LieGroup TensorProduct

namespace Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing

/-- A surjective change of the acting monoid leaves the finite vectors
unchanged, in the same original representation space.

Blueprint: unitary_shimura.smooth_compact_realization
-/
theorem mem_kFiniteVectors_comp_iff_of_surjective
    {K K' V : Type*} [Monoid K] [Monoid K'] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ K V) (q : K' →* K) (hq : Function.Surjective q) (v : V) :
    v ∈ kFiniteVectors (ρ.comp q) ↔ v ∈ kFiniteVectors ρ := by
  constructor
  · rintro ⟨S, hv, hS⟩
    let T : Subrepresentation ρ :=
      { toSubmodule := S.toSubmodule
        apply_mem_toSubmodule := fun k x hx ↦ by
          obtain ⟨k', rfl⟩ := hq k
          exact S.apply_mem_toSubmodule k' hx }
    exact ⟨T, hv, hS⟩
  · rintro ⟨S, hv, hS⟩
    let T : Subrepresentation (ρ.comp q) :=
      { toSubmodule := S.toSubmodule
        apply_mem_toSubmodule := fun k _ hx ↦ S.apply_mem_toSubmodule (q k) hx }
    exact ⟨T, hv, hS⟩

variable {E H G K K' B V : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H)
  [Group G] [TopologicalSpace G] [ChartedSpace H G] [LieGroup I ∞ G]
  [Monoid K] [Monoid K'] [Monoid B]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
  [IsScalarTower ℝ ℂ V] [Module.Finite ℂ V]
  (i : K →* G) (φ : B →* G) (σ : Representation ℂ B V)
  (q : K' →* K)

/-- The identity on the original equivariant functions identifies the
smooth finite induced spaces for a surjective change of the acting group.

Blueprint: unitary_shimura.smooth_compact_realization
-/
theorem exists_equiv_smoothFiniteCoinduced_comp_surjective (hq : Function.Surjective q) :
    let F' := smoothFiniteCoinducedSubrepresentation I (i.comp q) φ σ
    let F := smoothFiniteCoinducedSubrepresentation I i φ σ
    ∃ e : Representation.Equiv F'.toRepresentation (F.toRepresentation.comp q),
      ∀ f g, (e f).val.val g = f.val.val g := by
  dsimp only
  let F' := smoothFiniteCoinducedSubrepresentation I (i.comp q) φ σ
  let F := smoothFiniteCoinducedSubrepresentation I i φ σ
  let ρ := (Representation.coind φ σ).comp i
  let eL : F'.toSubmodule ≃ₗ[ℂ] F.toSubmodule :=
    { toFun := fun f ↦ ⟨f.val, f.property.1,
        (mem_kFiniteVectors_comp_iff_of_surjective ρ q hq f.val).mp f.property.2⟩
      invFun := fun f ↦ ⟨f.val, f.property.1,
        (mem_kFiniteVectors_comp_iff_of_surjective ρ q hq f.val).mpr f.property.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  exact ⟨Representation.Equiv.mk eL (fun _ ↦ LinearMap.ext fun _ ↦ rfl), fun _ _ ↦ rfl⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
/-- The same original-function equivalence also intertwines the actual
complexified infinitesimal right translations.

Blueprint: unitary_shimura.differentiated_induction
-/
theorem exists_equiv_differentiatedInduction_comp_surjective
    [CompleteSpace E] [FiniteDimensional ℝ E] (hq : Function.Surjective q) :
    let F' := smoothFiniteCoinducedSubrepresentation I (i.comp q) φ σ
    let F := smoothFiniteCoinducedSubrepresentation I i φ σ
    let : AddCommGroup F'.toSubmodule := Submodule.addCommGroup (R := ℂ) F'.toSubmodule
    let : AddCommGroup F.toSubmodule := Submodule.addCommGroup (R := ℂ) F.toSubmodule
    ∃ e : Representation.Equiv F'.toRepresentation (F.toRepresentation.comp q),
      (∀ f g, (e f).val.val g = f.val.val g) ∧
      ∀ (X : ℂ ⊗[ℝ] GroupLieAlgebra I G) f,
        e (differentiatedInducedAction (I := I) (i.comp q) φ σ X f) =
          differentiatedInducedAction (I := I) i φ σ X (e f) := by
  dsimp only
  obtain ⟨e, he⟩ := exists_equiv_smoothFiniteCoinduced_comp_surjective I i φ σ q hq
  refine ⟨e, he, ?_⟩
  intro X f
  induction X using TensorProduct.induction_on with
  | zero => simp only [map_zero, LinearMap.zero_apply]
  | add X Y hX hY => simp only [map_add, LinearMap.add_apply, hX, hY]
  | tmul z X =>
    apply Subtype.ext
    apply Subtype.ext
    funext g
    rw [he _ g, differentiatedInducedAction_tmul_apply,
      differentiatedInducedAction_tmul_apply]
    have hfun : (e f).val.val = f.val.val := funext (he f)
    rw [hfun]

set_option backward.isDefEq.respectTransparency false in
private theorem exists_equiv_smoothFiniteCoinduced_inducing_comp_surjective
    {B' : Type*} [Monoid B'] (u : B' →* B) (hu : Function.Surjective u) :
    let F := smoothFiniteCoinducedSubrepresentation I i φ σ
    let F' := smoothFiniteCoinducedSubrepresentation I i (φ.comp u) (σ.comp u)
    ∃ e : Representation.Equiv F.toRepresentation F'.toRepresentation,
      ∀ f g, (e f).val.val g = f.val.val g := by
  intro F F'
  let C := Representation.coindV φ σ
  let C' := Representation.coindV (φ.comp u) (σ.comp u)
  let a : C ≃ₗ[ℂ] C' :=
    { toFun := fun f ↦ ⟨f.val, fun b g ↦ f.property (u b) g⟩
      invFun := fun f ↦ ⟨f.val, fun b g ↦ by
        obtain ⟨b', rfl⟩ := hu b
        exact f.property b' g⟩
      left_inv := fun f ↦ Subtype.ext rfl
      right_inv := fun f ↦ Subtype.ext rfl
      map_add' := fun _ _ ↦ Subtype.ext rfl
      map_smul' := fun _ _ ↦ Subtype.ext rfl }
  let ρ := (Representation.coind φ σ).comp i
  let τ := (Representation.coind (φ.comp u) (σ.comp u)).comp i
  let b : Representation.Equiv ρ τ :=
    Representation.Equiv.mk a (fun _ ↦ LinearMap.ext fun _ ↦ Subtype.ext rfl)
  let eL : F.toSubmodule ≃ₗ[ℂ] F'.toSubmodule :=
    { toFun := fun f ↦ ⟨b f.val, f.property.1,
        map_mem_kFiniteVectors b.toIntertwiningMap f.property.2⟩
      invFun := fun f ↦ ⟨b.symm f.val, f.property.1,
        map_mem_kFiniteVectors b.symm.toIntertwiningMap f.property.2⟩
      left_inv := fun f ↦ Subtype.ext (b.symm_apply_apply f.val)
      right_inv := fun f ↦ Subtype.ext (b.apply_symm_apply f.val)
      map_add' := fun f g ↦ Subtype.ext (b.map_add f.val g.val)
      map_smul' := fun c f ↦ Subtype.ext (a.map_smul c f.val) }
  refine ⟨Representation.Equiv.mk eL ?_, fun _ _ ↦ rfl⟩
  intro k
  apply LinearMap.ext
  intro f
  exact Subtype.ext (b.toIntertwiningMap.isIntertwining _ _ k f.val)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
/-- A surjective change of the inducing domain leaves the original smooth
equivariant functions and both induced actions unchanged.

Blueprint: unitary_shimura.differentiated_induction
-/
theorem exists_equiv_differentiatedInduction_inducing_comp_surjective
    [CompleteSpace E] [FiniteDimensional ℝ E]
    {B' : Type*} [Monoid B'] (u : B' →* B) (hu : Function.Surjective u) :
    let F := smoothFiniteCoinducedSubrepresentation I i φ σ
    let F' := smoothFiniteCoinducedSubrepresentation I i (φ.comp u) (σ.comp u)
    let : AddCommGroup F.toSubmodule := Submodule.addCommGroup (R := ℂ) F.toSubmodule
    let : AddCommGroup F'.toSubmodule := Submodule.addCommGroup (R := ℂ) F'.toSubmodule
    ∃ e : Representation.Equiv F.toRepresentation F'.toRepresentation,
      (∀ f g, (e f).val.val g = f.val.val g) ∧
      ∀ (X : ℂ ⊗[ℝ] GroupLieAlgebra I G) f,
        e (differentiatedInducedAction (I := I) i φ σ X f) =
          differentiatedInducedAction (I := I) i (φ.comp u) (σ.comp u) X (e f) := by
  dsimp only
  obtain ⟨e, he⟩ := exists_equiv_smoothFiniteCoinduced_inducing_comp_surjective I i φ σ u hu
  refine ⟨e, he, ?_⟩
  intro X f
  induction X using TensorProduct.induction_on with
  | zero => simp only [map_zero, LinearMap.zero_apply]
  | add X Y hX hY => simp only [map_add, hX, hY, LinearMap.add_apply]
  | tmul z X =>
    apply Subtype.ext
    apply Subtype.ext
    funext g
    rw [he _ g, differentiatedInducedAction_tmul_apply, differentiatedInducedAction_tmul_apply]
    have hfun : (e f).val.val = f.val.val := funext (he f)
    rw [hfun]


end Langlands.RealCoveringGroups
