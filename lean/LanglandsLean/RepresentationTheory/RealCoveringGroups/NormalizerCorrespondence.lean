import LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizerIsotypic
import LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizerTensorIrreducibility

/-!
# The normalizer tensor–multiplicity correspondence

The algebraic correspondence underlying ABPTV Lemma 10.2: a finite normal
subgroup, an irreducible complex subgroup type extending to the ambient group,
and finite-dimensional representations. The geometric identification of the
paper's normalizer quotient with its Weyl group is a separate specialization.
-/
noncomputable section
namespace Langlands.RealCoveringGroups
open Representation
open scoped TensorProduct MonoidAlgebra
variable {G F E E' V : Type*} [Group G]
  [AddCommGroup F] [Module ℂ F] [AddCommGroup E] [Module ℂ E]
  [AddCommGroup E'] [Module ℂ E'] [AddCommGroup V] [Module ℂ V]
  (H : Subgroup G) [H.Normal] (μ : Representation ℂ G F)

/-- A nonzero quotient vector gives the literal subgroup embedding `f ↦ e ⊗ f`.
Blueprint: unitary_shimura.multiplicity_weyl_action
-/
def normalizerTensorTypeEmbedding (σ : Representation ℂ (G ⧸ H) E) (e : E) :
    IntertwiningMap (μ.comp H.subtype)
      ((normalizerTensorRepresentation H μ σ).comp H.subtype) :=
  normalizerMultiplicityEquivHom H μ (normalizerTensorRepresentation H μ σ)
    (normalizerTensorUnit H μ σ e)

@[simp] theorem normalizerTensorTypeEmbedding_apply
    (σ : Representation ℂ (G ⧸ H) E) (e : E) (f : F) :
    normalizerTensorTypeEmbedding H μ σ e f = e ⊗ₜ[ℂ] f := rfl

/-- Tensoring with a nonzero quotient vector is injective.
Blueprint: unitary_shimura.multiplicity_weyl_action
-/
theorem normalizerTensorTypeEmbedding_injective
    (σ : Representation ℂ (G ⧸ H) E) {e : E} (he : e ≠ 0) :
    Function.Injective (normalizerTensorTypeEmbedding H μ σ e) := by
  obtain ⟨l, hl⟩ := Module.Projective.exists_dual_eq_one ℂ he
  intro f f' h
  have hh := congrArg (fun x : E ⊗[ℂ] F =>
    TensorProduct.lid ℂ F (TensorProduct.map l (LinearMap.id : F →ₗ[ℂ] F) x)) h
  simpa [hl] using hh

/-- Every nonzero quotient representation tensors to a representation containing the fixed type.
Blueprint: unitary_shimura.multiplicity_weyl_action
-/
theorem normalizerTensor_contains (σ : Representation ℂ (G ⧸ H) E) [Nontrivial E] :
    ∃ f : IntertwiningMap (μ.comp H.subtype)
      ((normalizerTensorRepresentation H μ σ).comp H.subtype), Function.Injective f := by
  obtain ⟨e, he⟩ := exists_ne (0 : E)
  exact ⟨normalizerTensorTypeEmbedding H μ σ e,
    normalizerTensorTypeEmbedding_injective H μ σ he⟩

/-- An isomorphism to an irreducible representation implies irreducibility. -/
theorem irreducible_of_representationEquiv
    {A B : Type*} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    {ρ : Representation ℂ G A} {π : Representation ℂ G B}
    [IsIrreducible π] (e : Representation.Equiv ρ π) : IsIrreducible ρ := by
  let q : ρ.asModule ≃ₗ[ℂ[G]] π.asModule :=
    LinearEquiv.ofBijective (IntertwiningMap.equivLinearMapAsModule ρ π e.toIntertwiningMap)
      e.bijective
  have : IsSimpleModule ℂ[G] ρ.asModule := IsSimpleModule.congr q
  exact (irreducible_iff_isSimpleModule_asModule ρ).mpr this

/-- The multiplicity representation of an irreducible ambient representation containing
the fixed type is irreducible for the quotient.
Blueprint: unitary_shimura.multiplicity_weyl_action
-/
theorem normalizerMultiplicity_irreducible_of_contains [Finite H]
    [FiniteDimensional ℂ F] [FiniteDimensional ℂ V]
    [IsIrreducible (μ.comp H.subtype)] (τ : Representation ℂ G V) [IsIrreducible τ]
    (f : IntertwiningMap (μ.comp H.subtype) (τ.comp H.subtype))
    (hf : Function.Injective f) : IsIrreducible (normalizerMultiplicityRepresentation H μ τ) := by
  have : IsIrreducible
      (normalizerTensorRepresentation H μ (normalizerMultiplicityRepresentation H μ τ)) :=
    irreducible_of_representationEquiv (normalizerMultiplicityEvaluationEquiv_of_finite H μ τ f hf)
  exact quotient_irreducible_of_normalizerTensor H μ (normalizerMultiplicityRepresentation H μ τ)

/-- Tensoring an equivalence of quotient representations with the extending type.
Blueprint: unitary_shimura.multiplicity_weyl_action
-/
def normalizerTensorEquiv {σ : Representation ℂ (G ⧸ H) E}
    {σ' : Representation ℂ (G ⧸ H) E'} (e : Representation.Equiv σ σ') :
    Representation.Equiv (normalizerTensorRepresentation H μ σ)
      (normalizerTensorRepresentation H μ σ') :=
  Representation.Equiv.mk (TensorProduct.congr e.toLinearEquiv (LinearEquiv.refl ℂ F)) (by
    intro g
    apply TensorProduct.ext
    apply LinearMap.ext
    intro v
    apply LinearMap.ext
    intro f
    change e (σ (g : G ⧸ H) v) ⊗ₜ[ℂ] μ g f =
      σ' (g : G ⧸ H) (e v) ⊗ₜ[ℂ] μ g f
    exact congrArg (fun x : E' => x ⊗ₜ[ℂ] μ g f)
      (e.toIntertwiningMap.isIntertwining σ σ' (g : G ⧸ H) v))

/-- The tensor construction gives distinct ambient isomorphism classes exactly when
the quotient classes are distinct; no choice of representatives is built into the statement.
Blueprint: unitary_shimura.multiplicity_weyl_action
-/
theorem normalizerTensor_equiv_iff [Finite H]
    [FiniteDimensional ℂ F] [FiniteDimensional ℂ E] [FiniteDimensional ℂ E']
    [IsIrreducible (μ.comp H.subtype)]
    (σ : Representation ℂ (G ⧸ H) E) (σ' : Representation ℂ (G ⧸ H) E') :
    Nonempty (Representation.Equiv (normalizerTensorRepresentation H μ σ)
      (normalizerTensorRepresentation H μ σ')) ↔ Nonempty (Representation.Equiv σ σ') := by
  constructor
  · rintro ⟨e⟩
    exact ⟨(normalizerTensorUnitEquiv H μ σ).trans
      ((normalizerMultiplicityEquiv H μ e).trans (normalizerTensorUnitEquiv H μ σ').symm)⟩
  · rintro ⟨e⟩
    exact ⟨normalizerTensorEquiv H μ e⟩

/-- Algebraic form of ABPTV Lemma 10.2: tensoring and taking covariant multiplicities
preserve the specified irreducibles, and the canonical unit and evaluation give inverse
isomorphisms. The equivalence of isomorphism classes is `normalizerTensor_equiv_iff`.
Blueprint: unitary_shimura.multiplicity_weyl_action
-/
theorem normalizer_irreducible_correspondence [Finite H]
    [FiniteDimensional ℂ F] [FiniteDimensional ℂ E] [FiniteDimensional ℂ V]
    [IsIrreducible (μ.comp H.subtype)]
    (σ : Representation ℂ (G ⧸ H) E) [IsIrreducible σ]
    (τ : Representation ℂ G V) [IsIrreducible τ]
    (f : IntertwiningMap (μ.comp H.subtype) (τ.comp H.subtype))
    (hf : Function.Injective f) :
    IsIrreducible (normalizerTensorRepresentation H μ σ) ∧
    (∃ a : IntertwiningMap (μ.comp H.subtype)
      ((normalizerTensorRepresentation H μ σ).comp H.subtype), Function.Injective a) ∧
    IsIrreducible (normalizerMultiplicityRepresentation H μ τ) ∧
    Nonempty (Representation.Equiv σ
      (normalizerMultiplicityRepresentation H μ (normalizerTensorRepresentation H μ σ))) ∧
    Nonempty (Representation.Equiv
      (normalizerTensorRepresentation H μ (normalizerMultiplicityRepresentation H μ τ)) τ) := by
  have : Nontrivial σ.asModule := IsSimpleModule.nontrivial ℂ[G ⧸ H] σ.asModule
  have : Nontrivial E := σ.asModuleEquiv.symm.toEquiv.nontrivial
  exact ⟨normalizerTensorRepresentation_irreducible H μ σ,
    normalizerTensor_contains H μ σ,
    normalizerMultiplicity_irreducible_of_contains H μ τ f hf,
    ⟨normalizerTensorUnitEquiv H μ σ⟩,
    ⟨normalizerMultiplicityEvaluationEquiv_of_finite H μ τ f hf⟩⟩

end Langlands.RealCoveringGroups

