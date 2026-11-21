import LanglandsLean.RepresentationTheory.RealCoveringGroups.ComplexCartanRootSpaces
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OneSidedHarishChandraProjection
import Mathlib.RingTheory.TensorProduct.Basic

/-!
# Characters of the original complexified Cartan

A real Cartan weight extends uniquely to the actual complexified image
subalgebra. Lie evaluation identities extend by complex linearity from
the original real generators. The opposite Harish-Chandra projection and
ordinary enveloping evaluation then construct the central parameter
character and its scalar identity under the stated linear evaluation.

Home node: `unitary_shimura.infinitesimal_character`.
-/

noncomputable section

open scoped TensorProduct

namespace Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing

set_option backward.isDefEq.respectTransparency false in
/-- A real-linear Cartan weight extends uniquely to a complex Lie character
on the actual complexified image subalgebra, with its prescribed real values. -/
theorem existsUnique_complexified_cartan_character
    {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    (a : LieSubalgebra ℝ L) [IsLieAbelian (complexifiedLieSubalgebra a)]
    (η : a →ₗ[ℝ] ℂ) :
    ∃! «λ» : complexifiedLieSubalgebra a →ₗ⁅ℂ⁆ ℂ,
      ∀ (X : a) (Z : complexifiedLieSubalgebra a),
        (Z : ℂ ⊗[ℝ] L) = (1 : ℂ) ⊗ₜ[ℝ] (X : L) → «λ» Z = η X := by
  let j := a.incl.toLinearMap.baseChange ℂ
  have hj : Function.Injective j := by
    intro x y hxy
    have hr := congrArg (complexificationPart Complex.reLm) hxy
    have hi := congrArg (complexificationPart Complex.imLm) hxy
    change complexificationPart Complex.reLm (a.incl.toLinearMap.baseChange ℂ x) =
      complexificationPart Complex.reLm (a.incl.toLinearMap.baseChange ℂ y) at hr
    change complexificationPart Complex.imLm (a.incl.toLinearMap.baseChange ℂ x) =
      complexificationPart Complex.imLm (a.incl.toLinearMap.baseChange ℂ y) at hi
    rw [complexificationPart_baseChange, complexificationPart_baseChange] at hr hi
    have hr' : complexificationPart Complex.reLm x = complexificationPart Complex.reLm y :=
      Subtype.ext hr
    have hi' : complexificationPart Complex.imLm x = complexificationPart Complex.imLm y :=
      Subtype.ext hi
    calc
      x = (1 : ℂ) ⊗ₜ[ℝ] complexificationPart Complex.reLm x +
          Complex.I ⊗ₜ[ℝ] complexificationPart Complex.imLm x := complexification_eq_parts x
      _ = (1 : ℂ) ⊗ₜ[ℝ] complexificationPart Complex.reLm y +
          Complex.I ⊗ₜ[ℝ] complexificationPart Complex.imLm y := by rw [hr', hi']
      _ = y := (complexification_eq_parts y).symm
  let e : (ℂ ⊗[ℝ] a) ≃ₗ[ℂ] complexifiedLieSubalgebra a := LinearEquiv.ofInjective j hj
  let F := (η.liftBaseChange ℂ).comp e.symm.toLinearMap
  let «λ» : complexifiedLieSubalgebra a →ₗ⁅ℂ⁆ ℂ :=
    { F with
      map_lie' := by
        intro X Y
        change F ⁅X, Y⁆ = ⁅F X, F Y⁆
        rw [LieModule.IsTrivial.trivial, map_zero]
        change 0 = F X * F Y - F Y * F X
        exact (sub_eq_zero.mpr (mul_comm _ _)).symm }
  have hvalue (X : a) (Z : complexifiedLieSubalgebra a)
      (hZ : (Z : ℂ ⊗[ℝ] L) = (1 : ℂ) ⊗ₜ[ℝ] (X : L)) : «λ» Z = η X := by
    have he : e ((1 : ℂ) ⊗ₜ[ℝ] X) = Z := by
      apply Subtype.ext
      change a.incl.toLinearMap.baseChange ℂ ((1 : ℂ) ⊗ₜ[ℝ] X) = (Z : ℂ ⊗[ℝ] L)
      rw [LinearMap.baseChange_tmul]
      exact hZ.symm
    change η.liftBaseChange ℂ (e.symm Z) = η X
    rw [← he, e.symm_apply_apply, LinearMap.liftBaseChange_tmul, one_smul]
  refine ⟨«λ», hvalue, ?_⟩
  intro μ hμ
  have he : μ.toLinearMap - «λ».toLinearMap = 0 := by
    apply complexifiedLieSubalgebra_linearMap_eq_zero_of_one_tmul a
    intro X hX
    change μ ⟨_, hX⟩ - «λ» ⟨_, hX⟩ = 0
    rw [hμ X ⟨_, hX⟩ rfl, hvalue X ⟨_, hX⟩ rfl, sub_self]
  apply LieHom.ext
  intro Z
  exact LinearMap.congr_fun (sub_eq_zero.mp he) Z

/-- The uniquely extended Cartan character satisfies the complex evaluation
identity whenever the original real generators satisfy that identity. -/
theorem existsUnique_complexified_cartan_character_with_evaluation
    {L V W : Type*} [LieRing L] [LieAlgebra ℝ L]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (a : LieSubalgebra ℝ L) [IsLieAbelian (complexifiedLieSubalgebra a)]
    (η : a →ₗ[ℝ] ℂ) (d : (ℂ ⊗[ℝ] L) →ₗ⁅ℂ⁆ Module.End ℂ V)
    (F : V →ₗ[ℂ] W)
    (hreal : ∀ (X : a) (v : V), F (d ((1 : ℂ) ⊗ₜ[ℝ] (X : L)) v) = η X • F v) :
    ∃! «λ» : complexifiedLieSubalgebra a →ₗ⁅ℂ⁆ ℂ,
      (∀ (X : a) (Z : complexifiedLieSubalgebra a),
        (Z : ℂ ⊗[ℝ] L) = (1 : ℂ) ⊗ₜ[ℝ] (X : L) → «λ» Z = η X) ∧
      ∀ (Z : complexifiedLieSubalgebra a) (v : V),
        F (d (Z : ℂ ⊗[ℝ] L) v) = «λ» Z • F v := by
  obtain ⟨«λ», hvalue, huniq⟩ := existsUnique_complexified_cartan_character a η
  refine ⟨«λ», ⟨hvalue, ?_⟩, ?_⟩
  · intro Z v
    let G : complexifiedLieSubalgebra a →ₗ[ℂ] W :=
      (F.comp ((d.toLinearMap.flip v).comp (complexifiedLieSubalgebra a).incl.toLinearMap)) -
        «λ».toLinearMap.smulRight (F v)
    have hG : G = 0 := by
      apply complexifiedLieSubalgebra_linearMap_eq_zero_of_one_tmul a
      intro X hX
      change F (d ((1 : ℂ) ⊗ₜ[ℝ] (X : L)) v) - «λ» ⟨_, hX⟩ • F v = 0
      rw [hreal X v, hvalue X ⟨_, hX⟩ rfl, sub_self]
    have he := LinearMap.congr_fun hG Z
    change F (d (Z : ℂ ⊗[ℝ] L) v) - «λ» Z • F v = 0 at he
    exact sub_eq_zero.mp he
  · intro μ hμ
    exact huniq μ hμ.1

/-- Vanishing of a linear Lie evaluation on every original real generator
implies vanishing on the whole actual complexified image subalgebra. -/
theorem complexified_lie_evaluation_zero_of_real
    {L V W : Type*} [LieRing L] [LieAlgebra ℝ L]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (a : LieSubalgebra ℝ L) (d : (ℂ ⊗[ℝ] L) →ₗ⁅ℂ⁆ Module.End ℂ V)
    (F : V →ₗ[ℂ] W)
    (hreal : ∀ (X : a) (v : V), F (d ((1 : ℂ) ⊗ₜ[ℝ] (X : L)) v) = 0)
    (Z : complexifiedLieSubalgebra a) (v : V) :
    F (d (Z : ℂ ⊗[ℝ] L) v) = 0 := by
  let G : complexifiedLieSubalgebra a →ₗ[ℂ] W :=
    F.comp ((d.toLinearMap.flip v).comp (complexifiedLieSubalgebra a).incl.toLinearMap)
  have hG : G = 0 := by
    apply complexifiedLieSubalgebra_linearMap_eq_zero_of_one_tmul a
    intro X hX
    exact hreal X v
  exact LinearMap.congr_fun hG Z

/-- The real Cartan weight, Cartan evaluation identity and positive-generator
vanishing construct the ordinary central parameter character and its identity
under the given linear evaluation. No central character is supplied. -/
theorem exists_real_parameter_character_with_evaluation
    {L V W : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    [LieAlgebra.IsKilling ℂ (ℂ ⊗[ℝ] L)]
    (a : LieSubalgebra ℝ L) [(complexifiedLieSubalgebra a).IsCartanSubalgebra]
    (H : complexifiedLieSubalgebra a)
    (hreg : ∀ α : (complexifiedLieSubalgebra a).root, (α.1 H).re ≠ 0)
    (η : a →ₗ[ℝ] ℂ) (d : (ℂ ⊗[ℝ] L) →ₗ⁅ℂ⁆ Module.End ℂ V)
    (F : V →ₗ[ℂ] W)
    (hreal : ∀ (X : a) (v : V), F (d ((1 : ℂ) ⊗ₜ[ℝ] (X : L)) v) = η X • F v)
    (hpositive : ∀ (X : positiveRootSubalgebra (complexifiedLieSubalgebra a) H) (v : V),
      F (d (X : ℂ ⊗[ℝ] L) v) = 0) :
    let h := complexifiedLieSubalgebra a
    let U := UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] L)
    let i := UniversalEnvelopingAlgebra.lift ℂ ((UniversalEnvelopingAlgebra.ι ℂ).comp h.incl)
    let P := Submodule.span ℂ {u : U |
      ∃ (X : positiveRootSubalgebra h H) (v : U),
        u = UniversalEnvelopingAlgebra.ι ℂ (X : ℂ ⊗[ℝ] L) * v}
    ∃ («λ» : h →ₗ⁅ℂ⁆ ℂ) (p : Subalgebra.center ℂ U →ₐ[ℂ] UniversalEnvelopingAlgebra ℂ h),
      (∀ (X : a) (Z : h), (Z : ℂ ⊗[ℝ] L) = (1 : ℂ) ⊗ₜ[ℝ] (X : L) →
        «λ» Z = η X) ∧
      (∀ z : Subalgebra.center ℂ U, (z : U) - i (p z) ∈ P) ∧
      ∃ χ : Subalgebra.center ℂ U →ₐ[ℂ] ℂ,
        χ = (UniversalEnvelopingAlgebra.lift ℂ «λ»).comp p ∧
        ∀ (z : Subalgebra.center ℂ U) (v : V),
          F (UniversalEnvelopingAlgebra.lift ℂ d (z : U) v) = χ z • F v := by
  dsimp only
  obtain ⟨«λ», ⟨hvalue, hcartan⟩, _⟩ :=
    existsUnique_complexified_cartan_character_with_evaluation a η d F hreal
  obtain ⟨p, hp, _⟩ :=
    existsUnique_opposite_harishChandra_projection_positive (complexifiedLieSubalgebra a) H hreg
  refine ⟨«λ», p, hvalue, hp,
    (UniversalEnvelopingAlgebra.lift ℂ «λ»).comp p, rfl, ?_⟩
  intro z v
  exact enveloping_evaluation_of_positive_congruence (complexifiedLieSubalgebra a)
    (positiveRootSubalgebra (complexifiedLieSubalgebra a) H) d F «λ» hpositive hcartan
      z (p z) (hp z) v


end Langlands.RealCoveringGroups
