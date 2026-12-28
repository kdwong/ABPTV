import LanglandsLean.RepresentationTheory.HarishChandra.KTypes.Isotypic
import LanglandsLean.RepresentationTheory.HarishChandra.InfinitesimalCharacters.InfinitesimalCharacters
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # The centre on a simple Harish-Chandra module

A joint endomorphism is determined by its restriction to one nonzero
irreducible rational type. Finite multiplicity therefore implies the
scalar endomorphism theorem for the full, possibly disconnected group.
-/

noncomputable section

namespace Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K g V : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup V] [Module ℂ V]

local notation "U" => UniversalEnvelopingAlgebra ℂ g

/-- If the enveloping centre acts by a character on V, it acts by
the same character on every module over the joint action algebra.

Blueprint: unitary_shimura.distinguished_factor
-/
theorem HasInfinitesimalCharacter.of_jointActionModule
    {d : g →ₗ⁅ℂ⁆ Module.End ℂ V} {χ : Subalgebra.center ℂ U →ₐ[ℂ] ℂ}
    (hχ : HasInfinitesimalCharacter d χ) (ρ : Representation ℂ K V)
    (W : Type*) [AddCommGroup W] [Module ℂ W] [Module (jointActionAlgebra ρ d) W]
    [IsScalarTower ℂ (jointActionAlgebra ρ d) W] :
    HasInfinitesimalCharacter (jointActionModuleLieHom ρ d W) χ := by
  let A := jointActionAlgebra ρ d
  intro z w
  have hz : jointActionEnvelopingHom ρ d z = algebraMap ℂ A (χ z) := by
    apply Subtype.ext
    change ((jointActionAlgebra ρ d).val.comp (jointActionEnvelopingHom ρ d)) z = _
    rw [jointActionEnvelopingHom_val]
    exact LinearMap.ext (hχ z)
  rw [← jointActionEnvelopingHom_comp, AlgHom.comp_apply, hz, AlgHom.commutes]
  rfl

variable {P : HarishChandraPair K g} {ρ : Representation ℂ K V}
  {d : g →ₗ⁅ℂ⁆ Module.End ℂ V} [hs : IsSimpleModule (jointActionAlgebra ρ d) V]

local notation "A" => jointActionAlgebra ρ d

set_option backward.isDefEq.respectTransparency false in
/-- The joint endomorphism algebra of a simple Harish-Chandra module is
finite dimensional, by evaluation on a nonzero isotypic component.

Blueprint: unitary_shimura.distinguished_factor
-/
theorem IsHarishChandraModule.finite_end (h : IsHarishChandraModule P ρ d) :
    Module.Finite ℂ (Module.End A V) := by
  have : Nontrivial ρ.asModule := IsSimpleModule.nontrivial A V
  have := (Representation.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule ρ).mp
    (h.1.1.semisimple P.reductive)
  obtain ⟨T, hT⟩ := IsSemisimpleModule.exists_simple_submodule (MonoidAlgebra ℂ K) ρ.asModule
  let C : HarishChandra.components ρ := ⟨_, T, hT, rfl⟩
  have := HarishChandra.finite_component h.1.1 h.2.1 C
  have : Nontrivial C.val := Submodule.nontrivial_iff_ne_bot.mpr
    (bot_lt_isotypicComponents C.property).ne'
  obtain ⟨v, hv⟩ := exists_ne (0 : C.val)
  let F : Module.End A V →ₗ[ℂ] ↥(C.val.restrictScalars ℂ) :=
    { toFun := fun f ↦ ⟨f v.val, by
        let i : ρ.IntertwiningMap ρ := ⟨f.restrictScalars ℂ, fun k ↦
          LinearMap.ext fun w ↦ map_smul f (jointActionCompactHom ρ d k) w⟩
        exact Submodule.IsFullyInvariant.of_mem_isotypicComponents C.property
          (Representation.IntertwiningMap.equivLinearMapAsModule _ _ i) v.property⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  apply Module.Finite.of_injective F
  apply (injective_iff_map_eq_zero F).mpr
  intro f hf
  by_contra hn
  apply hv
  apply Subtype.ext
  apply LinearMap.injective_of_ne_zero hn
  exact (show f (ρ.asModuleEquiv v.val) = 0 from congrArg Subtype.val hf).trans (map_zero f).symm

set_option backward.isDefEq.respectTransparency false in
/-- If the enveloping centre commutes with the algebraic group action,
a simple Harish-Chandra module has an infinitesimal character.

Blueprint: unitary_shimura.distinguished_factor
-/
theorem IsHarishChandraModule.exists_infinitesimalCharacter (h : IsHarishChandraModule P ρ d)
    (hc : ∀ (z : Subalgebra.center ℂ U) (k : K) (v : V),
      UniversalEnvelopingAlgebra.lift ℂ d z.val (ρ k v) =
        ρ k (UniversalEnvelopingAlgebra.lift ℂ d z.val v)) :
    ∃ χ : Subalgebra.center ℂ U →ₐ[ℂ] ℂ, HasInfinitesimalCharacter d χ := by
  classical
  let D := UniversalEnvelopingAlgebra.lift ℂ d
  have comm (z : Subalgebra.center ℂ U) (a : A) :
      D z.val * a.val = a.val * D z.val := by
    have ha : a.val ∈ Subalgebra.centralizer ℂ ({D z.val} : Set (Module.End ℂ V)) := by
      apply (Algebra.adjoin_le ?_) a.property
      intro b hb
      apply (Subalgebra.mem_centralizer_iff ℂ).mpr
      rintro _ (rfl : _ = D z.val)
      rcases hb with ⟨k, rfl⟩ | ⟨X, rfl⟩
      · exact LinearMap.ext (hc z k)
      · simpa only [D, map_mul, UniversalEnvelopingAlgebra.lift_ι_apply] using
          congrArg D ((Subalgebra.mem_center_iff.mp z.property)
            (UniversalEnvelopingAlgebra.ι ℂ X)).symm
    exact (Subalgebra.mem_centralizer_iff ℂ).mp ha _ (Set.mem_singleton _)
  let F : Subalgebra.center ℂ U →ₐ[ℂ] Module.End A V :=
    { toFun := fun z ↦ { (D z.val).toAddHom with
        map_smul' := fun a v ↦ DFunLike.congr_fun (comm z a) v }
      map_zero' := LinearMap.ext fun v ↦ DFunLike.congr_fun (map_zero D) v
      map_one' := LinearMap.ext fun v ↦ DFunLike.congr_fun (map_one D) v
      map_add' := fun z w ↦ LinearMap.ext fun v ↦ DFunLike.congr_fun (map_add D z.val w.val) v
      map_mul' := fun z w ↦ LinearMap.ext fun v ↦ DFunLike.congr_fun (map_mul D z.val w.val) v
      commutes' := fun c ↦ LinearMap.ext fun v ↦ DFunLike.congr_fun (D.commutes c) v }
  let := h.finite_end
  have : IsDomain (Module.End A V) :=
    @DivisionRing.isDomain _ (Module.End.instDivisionRing (R := A) (M := V))
  let e : ℂ ≃ₐ[ℂ] Module.End A V :=
    AlgEquiv.ofBijective (Algebra.ofId ℂ _) IsAlgClosed.algebraMap_bijective_of_isIntegral
  exact ⟨e.symm.toAlgHom.comp F, fun z v ↦ (DFunLike.congr_fun (e.apply_symm_apply (F z)) v).symm⟩

end Langlands.RealCoveringGroups
