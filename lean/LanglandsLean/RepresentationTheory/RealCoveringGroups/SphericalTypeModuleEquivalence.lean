import LanglandsLean.RepresentationTheory.RealCoveringGroups.SurjectiveSphericalType
import LanglandsLean.RepresentationTheory.RealCoveringGroups.DistinguishedSubquotientEquivalence
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SphericalCompactMultiplicity

/-!
# Distinguished spherical subquotients under a module equivalence

The actual image submodule and transported quotient map give the target
subquotient by the first isomorphism theorem. Its compact fixed space has
the original multiplicity. The original inclusion-and-surjection uniqueness
theorem compares every target spherical simple subquotient.
-/

noncomputable section

namespace Langlands.RealCoveringGroups

variable {A K V W : Type*} [Ring A] [Algebra ℂ A] [Group K]
  [AddCommGroup V] [Module ℂ V] [Module A V] [IsScalarTower ℂ A V]
  [AddCommGroup W] [Module ℂ W] [Module A W] [IsScalarTower ℂ A W]

local instance sphericalModuleSourceAddCommGroup (P : Submodule A V) : AddCommGroup P :=
  Submodule.addCommGroup (R := A) P
local instance sphericalModuleTargetAddCommGroup (P : Submodule A W) : AddCommGroup P :=
  Submodule.addCommGroup (R := A) P

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1800000 in
/-- An algebra-linear equivalence carries the distinguished spherical
property to the actual original target submodule quotients.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem hasDistinguishedTypeSubquotient_trivial_of_linearEquiv
    (κ : K →* A) (e : V ≃ₗ[A] W)
    (hD : HasDistinguishedTypeSubquotient (V := V) κ (Representation.trivial ℂ K ℂ)) :
    HasDistinguishedTypeSubquotient (V := W) κ (Representation.trivial ℂ K ℂ) := by
  classical
  have hDcopy := hD
  obtain ⟨P, N, hP, hmult, _⟩ := hDcopy
  let μ := Representation.trivial ℂ K ℂ
  let F := μ.IntertwiningMap (algebraActionRepresentation κ (P ⧸ N))
  have hF : Module.finrank ℂ F = 1 := hmult
  let sphericalModuleTypeNontrivial : Nontrivial F :=
    Module.nontrivial_of_finrank_pos (R := ℂ) (by rw [hF]; decide)
  obtain ⟨fP, hfP⟩ := exists_ne (0 : F)
  let j : P →ₗ[A] W := e.toLinearMap.comp P.subtype
  have hj : Function.Injective j := e.injective.comp Subtype.val_injective
  let eP : P ≃ₗ[A] j.range := LinearEquiv.ofInjective j hj
  let q : j.range →ₗ[A] (P ⧸ N) := N.mkQ.comp eP.symm.toLinearMap
  have hq : Function.Surjective q := N.mkQ_surjective.comp eP.symm.surjective
  let eQ : (j.range ⧸ q.ker) ≃ₗ[A] (P ⧸ N) := q.quotKerEquivOfSurjective hq
  have hQ : IsSimpleModule A (j.range ⧸ q.ker) := IsSimpleModule.congr eQ
  let eK : Representation.Equiv
      (algebraActionRepresentation κ (j.range ⧸ q.ker))
      (algebraActionRepresentation κ (P ⧸ N)) :=
    .mk (eQ.restrictScalars ℂ) (fun k ↦ by
      apply LinearMap.ext
      intro v
      exact eQ.map_smul (κ k) v)
  have hmultQ : Module.finrank ℂ
      (μ.IntertwiningMap (algebraActionRepresentation κ (j.range ⧸ q.ker))) = 1 := by
    exact (finrank_invariants_eq_finrank_intertwiningMap_trivial _).symm.trans
      ((finrank_invariants_of_equiv eK).trans
        ((finrank_invariants_eq_finrank_intertwiningMap_trivial _).trans hmult))
  refine ⟨j.range, q.ker, hQ, hmultQ, ?_⟩
  intro S T hS f hf
  let back : S →ₗ[A] V := e.symm.toLinearMap.comp S.subtype
  have hback : Function.Injective back := e.symm.injective.comp Subtype.val_injective
  obtain ⟨eS⟩ := nonempty_linearEquiv_of_distinguished_type_subquotient κ μ hD
    P N hP fP hfP back hback T.mkQ T.mkQ_surjective hS f hf
  exact ⟨eQ.trans eS.symm⟩

set_option backward.isDefEq.respectTransparency false in
/-- The distinguished trivial-type property is equivalent on the original
spaces under an algebra-linear equivalence.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem hasDistinguishedTypeSubquotient_trivial_iff_of_linearEquiv
    (κ : K →* A) (e : V ≃ₗ[A] W) :
    HasDistinguishedTypeSubquotient (V := V) κ (Representation.trivial ℂ K ℂ) ↔
      HasDistinguishedTypeSubquotient (V := W) κ (Representation.trivial ℂ K ℂ) :=
  ⟨hasDistinguishedTypeSubquotient_trivial_of_linearEquiv κ e,
    hasDistinguishedTypeSubquotient_trivial_of_linearEquiv κ e.symm⟩

end Langlands.RealCoveringGroups
