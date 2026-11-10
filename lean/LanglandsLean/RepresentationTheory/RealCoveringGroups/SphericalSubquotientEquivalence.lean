import LanglandsLean.RepresentationTheory.RealCoveringGroups.SphericalCompactMultiplicity
import LanglandsLean.RepresentationTheory.RealCoveringGroups.JointActionEquivalence
import LanglandsLean.RepresentationTheory.RealCoveringGroups.DistinguishedSubquotientEquivalence
import LanglandsLean.RepresentationTheory.RealCoveringGroups.DistinguishedSubquotientComparison

/-!
# Spherical simple subquotients of equivalent representations

Conjugation identifies the joint action algebras. Restriction of scalars
along that algebra equivalence makes the original ambient equivalence
linear over the first joint action algebra. The uniqueness theorem then
applies to the original inclusion and quotient of the second representation.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open scoped Manifold ContDiff

namespace Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K g V W : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]
  [AddCommGroup W] [Module ℂ W]
  (ρ : Representation ℂ K V) (σ : g →ₗ⁅ℂ⁆ Module.End ℂ V)
  (π : Representation ℂ K W) (τ : g →ₗ⁅ℂ⁆ Module.End ℂ W)
  {E C : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace C] {I : ModelWithCorners ℝ E C}
  [TopologicalSpace K] [ChartedSpace C K] [IsTopologicalGroup K] [T2Space K] [CompactSpace K]

local instance (P : Submodule (jointActionAlgebra ρ σ) V) : AddCommGroup P :=
  Submodule.addCommGroup (R := jointActionAlgebra ρ σ) (M := V) P
local instance (S : Submodule (jointActionAlgebra π τ) W) : AddCommGroup S :=
  Submodule.addCommGroup (R := jointActionAlgebra π τ) (M := W) S

local notation "A" => jointActionAlgebra ρ σ
local notation "B" => jointActionAlgebra π τ
local notation "κ" => jointActionCompactHom ρ σ
local notation "κ'" => jointActionCompactHom π τ

set_option maxHeartbeats 2200000 in
/-- An equivalence of the group and complex Lie algebra actions carries the
simple spherical subquotient to the simple spherical subquotient when the
first ambient representation is smooth locally finite with a one-dimensional
fixed space. Both actions on the original quotients are intertwined.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem exists_equiv_spherical_subquotients_of_intertwining_equiv
    (eV : Representation.Equiv ρ π) (heV : ∀ X v, eV (σ X v) = τ X (eV v))
    (hρ : IsSmoothLocallyFinite (I := I) ρ) (hdim : Module.finrank ℂ ρ.invariants = 1)
    (P : Submodule A V) (N : Submodule A P) (hP : IsSimpleModule A (P ⧸ N))
    (wP : Representation.invariants (algebraActionRepresentation κ (P ⧸ N))) (hwP : wP ≠ 0)
    (S : Submodule B W) (T : Submodule B S) (hS : IsSimpleModule B (S ⧸ T))
    (wS : Representation.invariants (algebraActionRepresentation κ' (S ⧸ T))) (hwS : wS ≠ 0) :
    ∃ e : Representation.Equiv (algebraActionRepresentation κ (P ⧸ N))
      (algebraActionRepresentation κ' (S ⧸ T)),
      ∀ (X : g) (v : P ⧸ N), e (jointActionModuleLieHom ρ σ (P ⧸ N) X v) =
        jointActionModuleLieHom π τ (S ⧸ T) X (e v) := by
  classical
  obtain ⟨E, hE⟩ := exists_jointActionAlgebra_equiv_of_intertwining_equiv ρ σ π τ eV heV
  let : Module A B := E.toAlgHom.toModule
  let : Module A W := Module.compHom W E.toRingHom
  let : IsScalarTower A B W := ⟨fun a b w ↦ mul_smul (E a) b w⟩
  let : IsScalarTower ℂ A W := ⟨fun c a w ↦ by
    change E (c • a) • w = c • (E a • w)
    rw [map_smul]
    exact smul_assoc c (E a) w⟩
  let : Module A S := Submodule.module' S
  let : IsScalarTower A B S := Submodule.isScalarTower S
  let : Module A (S ⧸ T) := Module.compHom (S ⧸ T) E.toRingHom
  let : IsScalarTower A B (S ⧸ T) := ⟨fun a b v ↦ mul_smul (E a) b v⟩
  let : IsScalarTower ℂ A (S ⧸ T) := ⟨fun c a v ↦ by
    change E (c • a) • v = c • (E a • v)
    rw [map_smul]
    exact smul_assoc c (E a) v⟩
  have hκ (k : K) : E (κ k) = κ' k := by
    apply Subtype.ext
    apply LinearMap.ext
    intro w
    obtain ⟨v, rfl⟩ := eV.surjective w
    exact (hE (κ k) v).symm.trans (eV.toIntertwiningMap.isIntertwining ρ π k v)
  have hσ (X : g) : E (jointActionLieHom ρ σ X) = jointActionLieHom π τ X := by
    apply Subtype.ext
    apply LinearMap.ext
    intro w
    obtain ⟨v, rfl⟩ := eV.surjective w
    exact (hE (jointActionLieHom ρ σ X) v).symm.trans (heV X v)
  let eA : V ≃ₗ[A] W :=
    { eV.toLinearEquiv.toEquiv with
      map_add' := fun v w ↦ eV.map_add v w
      map_smul' := fun a v ↦ hE a v }
  have hsmul (a : A) (v : S ⧸ T) : a • v = E a • v := by
    rfl
  let : RingHomSurjective E.toRingHom := ⟨E.surjective⟩
  let idQ : (S ⧸ T) →ₛₗ[E.toRingHom] (S ⧸ T) :=
    { toFun := id
      map_add' := fun _ _ ↦ rfl
      map_smul' := hsmul }
  have hQ : IsSimpleModule A (S ⧸ T) :=
    (LinearMap.isSimpleModule_iff_of_bijective idQ Function.bijective_id).mpr hS
  let μ := Representation.trivial ℂ K ℂ
  let fP : μ.IntertwiningMap (algebraActionRepresentation κ (P ⧸ N)) :=
    ⟨(LinearMap.id : ℂ →ₗ[ℂ] ℂ).smulRight (wP : P ⧸ N), fun k ↦ by
      apply LinearMap.ext
      intro c
      change c • (wP : P ⧸ N) =
        algebraActionRepresentation κ (P ⧸ N) k (c • (wP : P ⧸ N))
      rw [map_smul, wP.property k]⟩
  have hfP : fP ≠ 0 := by
    intro h
    apply hwP
    apply Subtype.ext
    change (wP : P ⧸ N) = 0
    have he := DFunLike.congr_fun h (1 : ℂ)
    change (1 : ℂ) • (wP : P ⧸ N) = 0 at he
    simpa only [one_smul] using he
  let fS : μ.IntertwiningMap (algebraActionRepresentation κ (S ⧸ T)) :=
    ⟨(LinearMap.id : ℂ →ₗ[ℂ] ℂ).smulRight (wS : S ⧸ T), fun k ↦ by
      apply LinearMap.ext
      intro c
      change c • (wS : S ⧸ T) =
        algebraActionRepresentation κ (S ⧸ T) k (c • (wS : S ⧸ T))
      rw [map_smul]
      apply congrArg (c • ·)
      change (wS : S ⧸ T) = κ k • (wS : S ⧸ T)
      rw [hsmul, hκ]
      exact (wS.property k).symm⟩
  have hfS : fS ≠ 0 := by
    intro h
    apply hwS
    apply Subtype.ext
    change (wS : S ⧸ T) = 0
    have he := DFunLike.congr_fun h (1 : ℂ)
    change (1 : ℂ) • (wS : S ⧸ T) = 0 at he
    simpa only [one_smul] using he
  have hD := hasDistinguishedJointTypeSubquotient_trivial_of_finrank_invariants_eq_one ρ σ hρ hdim
  let j : S →ₗ[A] V := eA.symm.toLinearMap.comp (S.subtype.restrictScalars A)
  obtain ⟨eR⟩ := nonempty_linearEquiv_of_distinguished_type_subquotient κ μ hD P N hP fP hfP
    j (eA.symm.injective.comp Subtype.val_injective)
    (T.mkQ.restrictScalars A) T.mkQ_surjective hQ fS hfS
  let e : Representation.Equiv (algebraActionRepresentation κ (P ⧸ N))
      (algebraActionRepresentation κ' (S ⧸ T)) :=
    .mk (eR.symm.restrictScalars ℂ) (fun k ↦ by
      apply LinearMap.ext
      intro v
      change eR.symm (κ k • v) = κ' k • eR.symm v
      rw [eR.symm.map_smul, hsmul, hκ])
  refine ⟨e, fun X v ↦ ?_⟩
  change eR.symm (jointActionLieHom ρ σ X • v) = jointActionLieHom π τ X • eR.symm v
  rw [eR.symm.map_smul, hsmul, hσ]

end Langlands.RealCoveringGroups

namespace Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing


variable {K g V W U : Type*} [Group K] [TopologicalSpace K]
  [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]
  [AddCommGroup W] [Module ℂ W] [Module ℝ W] [IsScalarTower ℝ ℂ W]
  [AddCommGroup U] [Module ℂ U]
  (ρ : Representation ℂ K V) (σ : g →ₗ⁅ℂ⁆ Module.End ℂ V)
  (H : Subgroup K) [H.Normal] [H.FiniteIndex]
  (π : Representation ℂ H W) (τ : g →ₗ⁅ℂ⁆ Module.End ℂ W)
  {E C : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace C] {I : ModelWithCorners ℝ E C} [ChartedSpace C H]
  [IsTopologicalGroup H] [T2Space H] [CompactSpace H]

local instance (S : Submodule (jointActionAlgebra ρ σ) V) : AddCommGroup S :=
  Submodule.addCommGroup (R := jointActionAlgebra ρ σ) (M := V) S
local instance (P : Submodule (jointActionAlgebra π τ) W) : AddCommGroup P :=
  Submodule.addCommGroup (R := jointActionAlgebra π τ) (M := W) P
local instance (P : Submodule (jointActionAlgebra (ρ.comp H.subtype) σ) V) : AddCommGroup P :=
  Submodule.addCommGroup (R := jointActionAlgebra (ρ.comp H.subtype) σ) (M := V) P

local notation "A" => jointActionAlgebra ρ σ
local notation "B" => jointActionAlgebra π τ
local notation "κ" => jointActionCompactHom ρ σ
local notation "κ'" => jointActionCompactHom π τ

set_option maxHeartbeats 2200000 in
/-- A restriction equivalence with a smooth locally finite spherical
representation identifies the restricted simple subquotient containing the
prescribed type with the spherical simple subquotient on the other side.
The compact and complex Lie algebra actions are both intertwined.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem exists_equiv_spherical_subquotient_of_restriction_equiv
    (adj : K → g → g)
    (hcov : ∀ k X v, ρ k (σ X v) = σ (adj k X) (ρ k v))
    (eV : Representation.Equiv (ρ.comp H.subtype) π)
    (heV : ∀ X v, eV (σ X v) = τ X (eV v))
    (hπ : IsSmoothLocallyFinite (I := I) π) (hdim : Module.finrank ℂ π.invariants = 1)
    (μ : Representation ℂ K U) (hμ : ∀ (k : H) u, μ k u = u)
    (S : Submodule A V) (T : Submodule A S) (hS : IsSimpleModule A (S ⧸ T))
    (f : μ.IntertwiningMap (algebraActionRepresentation κ (S ⧸ T))) (hf : f ≠ 0)
    (P : Submodule B W) (N : Submodule B P) (hP : IsSimpleModule B (P ⧸ N))
    (wP : Representation.invariants (algebraActionRepresentation κ' (P ⧸ N))) (hwP : wP ≠ 0) :
    ∃ e : Representation.Equiv
      ((algebraActionRepresentation κ (S ⧸ T)).comp H.subtype)
      (algebraActionRepresentation κ' (P ⧸ N)),
      ∀ (X : g) (v : S ⧸ T), e (jointActionModuleLieHom ρ σ (S ⧸ T) X v) =
        jointActionModuleLieHom π τ (P ⧸ N) X (e v) := by
  have hρ := hπ.of_injective eV.toIntertwiningMap eV.injective
  have hdimρ := (finrank_invariants_of_equiv eV).trans hdim
  have hD := hasDistinguishedJointTypeSubquotient_trivial_of_finrank_invariants_eq_one
    (ρ.comp H.subtype) σ hρ hdimρ
  rcases hD with ⟨P₀, N₀, hP₀, hmult₀, _⟩
  let κ₀ := jointActionCompactHom (ρ.comp H.subtype) σ
  have hfix₀ : Module.finrank ℂ
      (Representation.invariants (algebraActionRepresentation κ₀ (P₀ ⧸ N₀))) = 1 :=
    (finrank_invariants_eq_finrank_intertwiningMap_trivial _).trans hmult₀
  let : Nontrivial (Representation.invariants (algebraActionRepresentation κ₀ (P₀ ⧸ N₀))) :=
    Module.nontrivial_of_finrank_pos (R := ℂ) (by rw [hfix₀]; decide)
  obtain ⟨w₀, hw₀⟩ := exists_ne
    (0 : Representation.invariants (algebraActionRepresentation κ₀ (P₀ ⧸ N₀)))
  obtain ⟨e₁, he₁⟩ := exists_equiv_spherical_subquotient_restriction ρ σ H adj hcov hρ hdimρ
    μ hμ S T hS f hf P₀ N₀ hP₀ w₀ hw₀
  obtain ⟨e₂, he₂⟩ := exists_equiv_spherical_subquotients_of_intertwining_equiv
    (ρ.comp H.subtype) σ π τ eV heV hρ hdimρ P₀ N₀ hP₀ w₀ hw₀ P N hP wP hwP
  refine ⟨e₁.trans e₂, fun X v ↦ ?_⟩
  change e₂ (e₁ (jointActionModuleLieHom ρ σ (S ⧸ T) X v)) =
    jointActionModuleLieHom π τ (P ⧸ N) X (e₂ (e₁ v))
  rw [he₁, he₂]

end Langlands.RealCoveringGroups

namespace Langlands.RealCoveringGroups

open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K L V W U : Type*} [Group K] [TopologicalSpace K] [LieRing L] [LieAlgebra ℝ L]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup U] [Module ℂ U]
  (ρ : Representation ℂ K V) (d : (ℂ ⊗[ℝ] L) →ₗ⁅ℂ⁆ Module.End ℂ V)
  (H : Subgroup K) [H.Normal] [H.FiniteIndex]
  (π : Representation ℂ H W) (τ : (ℂ ⊗[ℝ] L) →ₗ⁅ℂ⁆ Module.End ℂ W)
  {E C : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace C] {I : ModelWithCorners ℝ E C} [ChartedSpace C H]
  [IsTopologicalGroup H] [T2Space H] [CompactSpace H]

local instance (Z : Type*) [AddCommGroup Z] [Module ℂ Z] : Module ℝ Z :=
  Module.restrictScalars ℝ ℂ Z
local instance (Z : Type*) [AddCommGroup Z] [Module ℂ Z] : IsScalarTower ℝ ℂ Z :=
  IsScalarTower.restrictScalars ℝ ℂ Z

local instance (S : Submodule (jointActionAlgebra ρ d) V) : AddCommGroup S :=
  Submodule.addCommGroup (R := jointActionAlgebra ρ d) (M := V) S
local instance (P : Submodule (jointActionAlgebra π τ) W) : AddCommGroup P :=
  Submodule.addCommGroup (R := jointActionAlgebra π τ) (M := W) P

local notation "A" => jointActionAlgebra ρ d
local notation "B" => jointActionAlgebra π τ
local notation "κ" => jointActionCompactHom ρ d
local notation "κ'" => jointActionCompactHom π τ

set_option maxHeartbeats 2000000 in
/-- A restriction equivalence of the ambient actions identifies the
unitarizability of the distinguished constituent with that of the simple
spherical subquotient on the other side.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem isUnitarizableDistinguishedConstituent_iff_of_restriction_equiv
    (adj : K → L →ₗ[ℝ] L)
    (hcov : ∀ k X v, ρ k (d X v) =
      d (TensorProduct.map (LinearMap.id : ℂ →ₗ[ℝ] ℂ) (adj k) X) (ρ k v))
    (eV : Representation.Equiv (ρ.comp H.subtype) π)
    (heV : ∀ X v, eV (d X v) = τ X (eV v))
    (hπ : IsSmoothLocallyFinite (I := I) π) (hdim : Module.finrank ℂ π.invariants = 1)
    (μ : Representation ℂ K U) (hμ : ∀ (k : H) u, μ k u = u)
    (hD : HasDistinguishedJointTypeSubquotient μ ρ d)
    (S : Submodule A V) (T : Submodule A S) (hS : IsSimpleModule A (S ⧸ T))
    (f : μ.IntertwiningMap (algebraActionRepresentation κ (S ⧸ T))) (hf : f ≠ 0)
    (P : Submodule B W) (N : Submodule B P) (hP : IsSimpleModule B (P ⧸ N))
    (w : Representation.invariants (algebraActionRepresentation κ' (P ⧸ N))) (hw : w ≠ 0) :
    IsUnitarizableDistinguishedConstituent ρ d μ ↔ IsUnitarizableJointAction π τ (P ⧸ N) := by
  have hρ := hπ.of_injective eV.toIntertwiningMap eV.injective
  have hdimρ := (finrank_invariants_of_equiv eV).trans hdim
  obtain ⟨_, _, hU⟩ := distinguished_subquotient_restriction ρ d H adj hcov hρ hdimρ
    μ hμ hD S T hS f hf
  obtain ⟨e, he⟩ := exists_equiv_spherical_subquotient_of_restriction_equiv ρ d H π τ
    (fun k ↦ TensorProduct.map (LinearMap.id : ℂ →ₗ[ℝ] ℂ) (adj k)) hcov eV heV hπ hdim
    μ hμ S T hS f hf P N hP w hw
  exact hU.trans (isUnitarizable_iff_of_intertwining_equiv e
    (fun X v ↦ he (1 ⊗ₜ[ℝ] X) v))

set_option maxHeartbeats 2200000 in
/-- The actual restriction equivalence preserves and reflects unitarizability
of the distinguished constituent itself. The spherical distinguished
constituent exists by the smooth one-dimensional fixed-space theorem, and
the comparison is independent of all chosen simple subquotient representatives.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem isUnitarizableDistinguishedConstituent_iff_trivial_of_restriction_equiv
    (adj : K → L →ₗ[ℝ] L)
    (hcov : ∀ k X v, ρ k (d X v) =
      d (TensorProduct.map (LinearMap.id : ℂ →ₗ[ℝ] ℂ) (adj k) X) (ρ k v))
    (eV : Representation.Equiv (ρ.comp H.subtype) π)
    (heV : ∀ X v, eV (d X v) = τ X (eV v))
    (hπ : IsSmoothLocallyFinite (I := I) π) (hdim : Module.finrank ℂ π.invariants = 1)
    (μ : Representation ℂ K U) (hμ : ∀ (k : H) u, μ k u = u)
    (hD : HasDistinguishedJointTypeSubquotient μ ρ d) :
    IsUnitarizableDistinguishedConstituent ρ d μ ↔
      IsUnitarizableDistinguishedConstituent π τ (Representation.trivial ℂ H ℂ) := by
  let μ₀ := Representation.trivial ℂ H ℂ
  have hD₀ : HasDistinguishedJointTypeSubquotient μ₀ π τ :=
    hasDistinguishedJointTypeSubquotient_trivial_of_finrank_invariants_eq_one π τ hπ hdim
  have hDcopy := hD
  obtain ⟨S, T, hS, hmult, _⟩ := hDcopy
  let F := μ.IntertwiningMap (algebraActionRepresentation κ (S ⧸ T))
  have hF : Module.finrank ℂ F = 1 := hmult
  let : Nontrivial F := Module.nontrivial_of_finrank_pos (R := ℂ) (by rw [hF]; decide)
  obtain ⟨f, hf⟩ := exists_ne (0 : F)
  have hD₀copy := hD₀
  obtain ⟨P, N, hP, hmult₀, _⟩ := hD₀copy
  let F₀ := μ₀.IntertwiningMap (algebraActionRepresentation κ' (P ⧸ N))
  have hF₀ : Module.finrank ℂ F₀ = 1 := hmult₀
  let : Nontrivial F₀ := Module.nontrivial_of_finrank_pos (R := ℂ) (by rw [hF₀]; decide)
  obtain ⟨f₀, hf₀⟩ := exists_ne (0 : F₀)
  have hf₀one : f₀ (1 : ℂ) ≠ 0 := by
    intro hz
    apply hf₀
    apply DFunLike.ext
    intro c
    change f₀ c = 0
    have hc := f₀.toLinearMap.map_smul c (1 : ℂ)
    change f₀ (c * 1) = c • f₀ 1 at hc
    simpa only [mul_one, hz, smul_zero] using hc
  let w : Representation.invariants (algebraActionRepresentation κ' (P ⧸ N)) :=
    ⟨f₀ 1, fun h ↦ by
      have hh := f₀.isIntertwining μ₀ _ h (1 : ℂ)
      simpa only [μ₀, Representation.trivial_apply, Module.End.one_apply] using hh.symm⟩
  have hw : w ≠ 0 := fun he ↦ hf₀one (congrArg Subtype.val he)
  have hsource := isUnitarizableDistinguishedConstituent_iff_of_restriction_equiv
    ρ d H π τ adj hcov eV heV hπ hdim μ hμ hD S T hS f hf P N hP w hw
  exact hsource.trans
    (isUnitarizableDistinguishedConstituent_iff π τ μ₀ hD₀ P N hP f₀ hf₀).symm

end Langlands.RealCoveringGroups

