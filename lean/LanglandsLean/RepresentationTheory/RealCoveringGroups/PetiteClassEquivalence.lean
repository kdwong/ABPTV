import LanglandsLean.RepresentationTheory.HarishChandra.KTypes.CompactMultiplicityWeylAction
import LanglandsLean.RepresentationTheory.HarishChandra.KTypes.NormalizerMultiplicityDuality
import LanglandsLean.RepresentationTheory.HarishChandra.KTypes.CompactTypeLevel
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PseudosphericalRestrictionClasses

/-! # Bijections induced on representation classes -/

noncomputable section

namespace Langlands.RealCoveringGroups

section

open Representation
open scoped MonoidAlgebra TensorProduct ContDiff Manifold

set_option quotPrecheck false

variable {G : Type*} [Group G] {A K : Subgroup G} [Finite ↥(A ⊓ K)]

local notation "M" => A ⊓ K
local notation "N" => K ⊓ Subgroup.normalizer (A : Set G)
local notation "D" => A.subgroupOf N
local notation "iM" => Subgroup.inclusion (inf_le_right : M ≤ K)
local notation "iN" => Subgroup.inclusion (inf_le_left : N ≤ K)
local notation "Q" => ↥N ⧸ D

variable {F V U : Type*} [AddCommGroup F] [Module ℂ F] [FiniteDimensional ℂ F]
  [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]

/-- The evaluation map identifies a finite-dimensional representation with
its double contragredient.

Blueprint: unitary_shimura.compact_multiplicity_weyl_action
-/
theorem nonempty_representation_equiv_doubleDual {H : Type*} [Group H]
    (σ : Representation ℂ H V) : Nonempty (σ.Equiv σ.dual.dual) := by
  refine ⟨Representation.Equiv.mk (Module.evalEquiv ℂ V) ?_⟩
  intro g
  ext v l
  change l (σ g v) = (σ.dual g⁻¹ l) v
  rw [Representation.dual_apply, inv_inv]
  rfl

omit [FiniteDimensional ℂ F] [FiniteDimensional ℂ V] [FiniteDimensional ℂ U] in
/-- A simple constituent of an isotypic representation is isomorphic to
its isotypic type.

Blueprint: unitary_shimura.compact_multiplicity_weyl_action
-/
theorem nonempty_representation_equiv_of_isotypic_of_injective
    {H : Type*} [Group H] {δ : Representation ℂ H F}
    {π : Representation ℂ H V} {ρ : Representation ℂ H U}
    [Representation.IsIrreducible δ]
    (h : IsIsotypicOfType ℂ[H] ρ.asModule π.asModule)
    (f : IntertwiningMap δ ρ) (hf : Function.Injective f) :
    Nonempty (δ.Equiv π) := by
  let L := IntertwiningMap.equivLinearMapAsModule δ ρ f
  let R := LinearEquiv.ofInjective L hf
  let : IsSimpleModule ℂ[H] L.range := IsSimpleModule.congr R.symm
  obtain ⟨e⟩ := h L.range
  let E := R.trans e
  let g := (IntertwiningMap.equivLinearMapAsModule δ π).symm E.toLinearMap
  exact ⟨g.ofBijective E.bijective⟩

/-- For the normalizer tensor action on the restriction of a compact
representation, the multiplicity space of Definition 10.5 carries the
dual of the tensor factor.

Blueprint: unitary_shimura.compact_multiplicity_weyl_action
-/
theorem nonempty_compactMultiplicity_equiv_dual_of_tensor
    {δ : Representation ℂ ↥M F} [IsIrreducible δ]
    {μ₀ : Representation ℂ ↥K F} {μ : Representation ℂ ↥K U}
    (hδ : μ₀.comp iM = δ) (σ : Representation ℂ Q V)
    (e : (normalizerTensorRepresentation D (μ₀.comp iN) σ).Equiv (μ.comp iN)) :
    Nonempty ((compactMultiplicityRepresentation (μ := μ) hδ).Equiv σ.dual) := by
  let d := (normalizerCartanIntersectionEquiv A K).trans
    (MulEquiv.subgroupCongr (inf_comm K A))
  let : Finite D := Finite.of_equiv ↥M d.symm.toEquiv
  let τ₀ := μ₀.comp iN
  let τ := μ.comp iN
  have hres : τ₀.comp (D).subtype = δ.comp d.toMonoidHom := by rw [← hδ]; rfl
  let : IsIrreducible (τ₀.comp (D).subtype) := by
    rw [hres]
    exact (irreducible_comp_surjective_iff d.toMonoidHom d.surjective δ).mpr inferInstance
  let e₁ := (normalizerTensorUnitEquiv D τ₀ σ).trans (normalizerMultiplicityEquiv D τ₀ e)
  let e₂ := ((compactMultiplicityRepresentationEquivNormalizer (μ := μ) hδ).symm.trans
    (normalizerMultiplicityDualEquiv D τ₀ τ))
  have he₁ : Nonempty ((normalizerMultiplicityRepresentation D τ₀ τ).dual.Equiv σ.dual) := by
    refine ⟨Representation.Equiv.mk e₁.toLinearEquiv.dualMap ?_⟩
    intro g
    ext l v
    change l ((normalizerMultiplicityRepresentation D τ₀ τ) g⁻¹ (e₁ v)) =
      l (e₁ (σ g⁻¹ v))
    exact congrArg l (e₁.toIntertwiningMap.isIntertwining _ _ (g⁻¹) v).symm
  exact ⟨e₂.trans he₁.some⟩

end

open CategoryTheory
open scoped TensorProduct MonoidAlgebra

/-- A relation that meets every class on each side and identifies classes
on either side precisely when it identifies the corresponding classes
on the other side induces a bijection of quotient sets.

Blueprint: unitary_shimura.normalizer_type_correspondence
-/
theorem exists_quotientEquiv_of_class_relation
    {A B D : Type*} (a : Setoid A) (b : Setoid B) (d : Setoid D)
    (R : A → B → D → Prop)
    (hA : ∀ x, ∃ y z, R x y z) (hBD : ∀ y z, ∃ x, R x y z)
    (hR : ∀ {x x' y y' z z'}, R x y z → R x' y' z' →
      (a.r x x' ↔ b.r y y' ∧ d.r z z')) :
    ∃ e : Quotient a ≃ Quotient b × Quotient d, ∀ x y z, R x y z →
      e (Quotient.mk a x) = (Quotient.mk b y, Quotient.mk d z) := by
  classical
  choose f g hfg using hA
  let F : Quotient a → Quotient b × Quotient d :=
    Quotient.lift (fun x ↦ (Quotient.mk b (f x), Quotient.mk d (g x))) (by
      intro x x' hx
      obtain ⟨hy, hz⟩ := (hR (hfg x) (hfg x')).mp hx
      exact Prod.ext (Quotient.sound hy) (Quotient.sound hz))
  have hF (x : A) (y : B) (z : D) (h : R x y z) :
      F (Quotient.mk a x) = (Quotient.mk b y, Quotient.mk d z) := by
    obtain ⟨hy, hz⟩ := (hR (hfg x) h).mp (a.refl x)
    exact Prod.ext (Quotient.sound hy) (Quotient.sound hz)
  refine ⟨Equiv.ofBijective F ⟨?_, ?_⟩, hF⟩
  · intro q q'
    refine Quotient.inductionOn₂ q q' ?_
    intro x x' h
    change (Quotient.mk b (f x), Quotient.mk d (g x)) =
      (Quotient.mk b (f x'), Quotient.mk d (g x')) at h
    exact Quotient.sound ((hR (hfg x) (hfg x')).mpr
      ⟨Quotient.exact (congrArg Prod.fst h), Quotient.exact (congrArg Prod.snd h)⟩)
  · rintro ⟨y, z⟩
    obtain ⟨y, rfl⟩ := Quotient.exists_rep y
    obtain ⟨z, rfl⟩ := Quotient.exists_rep z
    obtain ⟨x, hx⟩ := hBD y z
    exact ⟨Quotient.mk a x, hF x y z hx⟩

/-- Tensoring with the identity on the Weyl factor preserves an
equivalence on the extending Cartan factor.

Blueprint: unitary_shimura.normalizer_type_correspondence
-/
theorem nonempty_normalizerTensor_equiv_of_cartanEquiv
    {G F F' V : Type*} [Group G] (D : Subgroup G) [D.Normal]
    [AddCommGroup F] [Module ℂ F] [AddCommGroup F'] [Module ℂ F']
    [AddCommGroup V] [Module ℂ V]
    {μ : Representation ℂ G F} {μ' : Representation ℂ G F'}
    (e : Representation.Equiv μ μ') (σ : Representation ℂ (G ⧸ D) V) :
    Nonempty ((normalizerTensorRepresentation D μ σ).Equiv
      (normalizerTensorRepresentation D μ' σ)) := by
  refine ⟨Representation.Equiv.mk (TensorProduct.congr (LinearEquiv.refl ℂ V) e.toLinearEquiv) ?_⟩
  intro g
  apply TensorProduct.ext'
  intro x y
  change (σ (g : G ⧸ D) x) ⊗ₜ[ℂ] e (μ g y) =
    (σ (g : G ⧸ D) x) ⊗ₜ[ℂ] μ' g (e y)
  exact congrArg (fun v : F' ↦ σ (g : G ⧸ D) x ⊗ₜ[ℂ] v)
    (e.toIntertwiningMap.isIntertwining μ μ' g y)

/-- Pullback along an isomorphism of groups both preserves and reflects
isomorphism of representations.

Blueprint: unitary_shimura.normalizer_type_correspondence
-/
theorem nonempty_representationEquiv_comp_mulEquiv_iff
    {G H V U : Type*} [Group G] [Group H]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]
    (p : G ≃* H) (σ : Representation ℂ H V) (τ : Representation ℂ H U) :
    Nonempty (Representation.Equiv (σ.comp p.toMonoidHom) (τ.comp p.toMonoidHom)) ↔
      Nonempty (σ.Equiv τ) := by
  constructor
  · rintro ⟨e⟩
    refine ⟨Representation.Equiv.mk e.toLinearEquiv (fun h ↦ ?_)⟩
    obtain ⟨g, rfl⟩ := p.surjective h
    exact e.toIntertwiningMap.isIntertwining' g
  · rintro ⟨e⟩
    exact ⟨Representation.Equiv.mk e.toLinearEquiv (fun g ↦ e.toIntertwiningMap.isIntertwining' (p g))⟩

/-- An equivalence of representations induces an equivalence of their
contragredients by pullback in the reverse direction.

Blueprint: unitary_shimura.normalizer_type_correspondence
-/
theorem nonempty_dual_representationEquiv
    {G V U : Type*} [Group G]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]
    {σ : Representation ℂ G V} {τ : Representation ℂ G U} (e : Representation.Equiv σ τ) :
    Nonempty (τ.dual.Equiv σ.dual) := by
  refine ⟨Representation.Equiv.mk e.toLinearEquiv.dualMap ?_⟩
  intro g
  ext l v
  change l (τ g⁻¹ (e v)) = l (e (σ g⁻¹ v))
  exact congrArg l (e.toIntertwiningMap.isIntertwining σ τ g⁻¹ v).symm

/-- Pullback commutes with taking the contragredient.

Blueprint: unitary_shimura.normalizer_type_correspondence
-/
theorem dual_comp_mulEquiv {G H V : Type*} [Group G] [Group H]
    [AddCommGroup V] [Module ℂ V] (p : G ≃* H) (σ : Representation ℂ H V) :
    Representation.dual (σ.comp p.toMonoidHom) = σ.dual.comp p.toMonoidHom := by
  apply DFunLike.ext
  intro g
  rw [Representation.dual_apply]
  change Module.Dual.transpose (σ (p g⁻¹)) = σ.dual (p g)
  rw [Representation.dual_apply, map_inv]

/-- The dual of the pulled-back contragredient is the pulled-back original
representation under the finite-dimensional evaluation isomorphism. -/
theorem nonempty_dual_comp_mulEquiv_equiv {G H V : Type*} [Group G] [Group H]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (p : G ≃* H) (σ : Representation ℂ H V) :
    Nonempty (Representation.Equiv
      (Representation.dual (σ.dual.comp p.toMonoidHom)) (σ.comp p.toMonoidHom)) := by
  have h : Representation.dual (σ.dual.comp p.toMonoidHom) =
      σ.dual.dual.comp p.toMonoidHom := dual_comp_mulEquiv p σ.dual
  rw [h]
  exact (nonempty_representationEquiv_comp_mulEquiv_iff p σ.dual.dual σ).mpr
    ⟨(nonempty_representation_equiv_doubleDual σ).some.symm⟩

/-- A tensor restriction is isotypic on the quotient denominator.

Blueprint: unitary_shimura.normalizer_type_correspondence
-/
theorem isotypic_of_normalizerTensor_equiv
    {G F E V : Type*} [Group G] (D : Subgroup G) [D.Normal] [Finite D]
    [AddCommGroup F] [Module ℂ F] [AddCommGroup E] [Module ℂ E]
    [AddCommGroup V] [Module ℂ V]
    (μ : Representation ℂ G F) [Representation.IsIrreducible (μ.comp D.subtype)]
    (σ : Representation ℂ (G ⧸ D) E) (τ : Representation ℂ G V)
    (e : Representation.Equiv (normalizerTensorRepresentation D μ σ) τ) :
    IsIsotypicOfType ℂ[D] (Representation.asModule (τ.comp D.subtype))
      (Representation.asModule (μ.comp D.subtype)) := by
  let π := normalizerTensorRepresentation D μ σ
  have h : IsIsotypicOfType ℂ[D] (Representation.asModule (π.comp D.subtype))
      (Representation.asModule (μ.comp D.subtype)) := by
    dsimp only [π]
    rw [normalizerTensorRepresentation_restrict]
    exact isotypic_of_multiplicityEvaluation_surjective _ _
      (multiplicityEvaluation_tensor_surjective (E := E) (μ.comp D.subtype))
  let f : Representation.IntertwiningMap (τ.comp D.subtype) (π.comp D.subtype) :=
    ⟨e.symm.toLinearEquiv.toLinearMap, fun d ↦ e.symm.toIntertwiningMap.isIntertwining' d⟩
  exact h.of_injective (Representation.IntertwiningMap.equivLinearMapAsModule _ _ f) e.symm.injective

/-- Two irreducible denominator types underlying isomorphic tensor
representations are themselves isomorphic.

Blueprint: unitary_shimura.normalizer_type_correspondence
-/
theorem nonempty_cartanEquiv_of_normalizerTensor_equiv
    {G F F' E E' : Type*} [Group G] (D : Subgroup G) [D.Normal] [Finite D]
    [AddCommGroup F] [Module ℂ F] [FiniteDimensional ℂ F]
    [AddCommGroup F'] [Module ℂ F'] [FiniteDimensional ℂ F']
    [AddCommGroup E] [Module ℂ E]
    [AddCommGroup E'] [Module ℂ E'] [FiniteDimensional ℂ E'] [Nontrivial E']
    (μ : Representation ℂ G F) (μ' : Representation ℂ G F')
    [Representation.IsIrreducible (μ.comp D.subtype)]
    [Representation.IsIrreducible (μ'.comp D.subtype)]
    (σ : Representation ℂ (G ⧸ D) E) (σ' : Representation ℂ (G ⧸ D) E')
    (e : Representation.Equiv
      (normalizerTensorRepresentation D μ σ) (normalizerTensorRepresentation D μ' σ')) :
    Nonempty (Representation.Equiv (μ.comp D.subtype) (μ'.comp D.subtype)) := by
  let τ := normalizerTensorRepresentation D μ' σ'
  obtain ⟨f, hf⟩ := normalizerTensor_contains D μ' σ'
  have h := isotypic_of_normalizerTensor_equiv D μ σ τ e
  obtain ⟨g⟩ := nonempty_representation_equiv_of_isotypic_of_injective h f hf
  exact ⟨g.symm⟩

/-- A tensor restriction is isotypic on a subgroup identified with the
quotient denominator.

Blueprint: unitary_shimura.normalizer_type_correspondence
-/
theorem isotypic_of_normalizerTensor_equiv_comp_denominator
    {G K M F E V : Type*} [Group G] [Group K] [Group M]
    (D : Subgroup G) [D.Normal] (d : D ≃* M)
    (j : G →* K) (i : M →* K)
    (hdi : ∀ m, j (D.subtype (d.symm m)) = i m)
    [AddCommGroup F] [Module ℂ F] [FiniteDimensional ℂ F]
    [AddCommGroup E] [Module ℂ E] [AddCommGroup V] [Module ℂ V]
    (δ : Representation ℂ M F) [Representation.IsIrreducible δ]
    (μ₀ : Representation ℂ K F) (hδ : μ₀.comp i = δ)
    (σ : Representation ℂ (G ⧸ D) E) (μ : Representation ℂ K V)
    (e : Representation.Equiv (normalizerTensorRepresentation D (μ₀.comp j) σ) (μ.comp j)) :
    IsIsotypicOfType ℂ[M] (Representation.asModule (μ.comp i)) (Representation.asModule δ) := by
  let τ := normalizerTensorRepresentation D (μ₀.comp j) σ
  let π := (Representation.trivial ℂ M E).tprod δ
  have htriv (m : M) : τ (D.subtype (d.symm m)) = π m := by
    have h := DFunLike.congr_fun (normalizerTensorRepresentation_restrict D (μ₀.comp j) σ) (d.symm m)
    have hμ₀ := DFunLike.congr_fun hδ m
    change τ (D.subtype (d.symm m)) = (Representation.trivial ℂ D E).tprod
      ((μ₀.comp j).comp D.subtype) (d.symm m) at h
    refine h.trans ?_
    apply TensorProduct.ext'
    intro x y
    change x ⊗ₜ[ℂ] μ₀ (j (D.subtype (d.symm m))) y = x ⊗ₜ[ℂ] δ m y
    rw [hdi]
    exact congrArg (fun z ↦ x ⊗ₜ[ℂ] z) (DFunLike.congr_fun hμ₀ y)
  let e' : Representation.Equiv π (μ.comp i) :=
    Representation.Equiv.mk e.toLinearEquiv (fun m ↦ by
      have h := e.toIntertwiningMap.isIntertwining' (D.subtype (d.symm m))
      change e.toLinearEquiv.toLinearMap.comp (τ (D.subtype (d.symm m))) =
        μ (j (D.subtype (d.symm m))) ∘ₗ e.toLinearEquiv.toLinearMap at h
      rw [htriv, hdi] at h
      exact h)
  have hi := isotypic_of_multiplicityEvaluation_surjective δ π
    (multiplicityEvaluation_tensor_surjective (E := E) δ)
  exact hi.of_injective (Representation.IntertwiningMap.equivLinearMapAsModule _ _
    e'.symm.toIntertwiningMap) e'.symm.injective

end Langlands.RealCoveringGroups
