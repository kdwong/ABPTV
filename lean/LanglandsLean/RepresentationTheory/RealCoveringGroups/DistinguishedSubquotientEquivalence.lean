import LanglandsLean.RepresentationTheory.RealCoveringGroups.DistinguishedTypeSubquotient

/-!
# Uniqueness for subquotients given by an inclusion and a surjection

An injective linear map identifies its domain with its image. The first
isomorphism theorem then identifies a surjective quotient with an ordinary
submodule quotient of that image. The definition of the distinguished
subquotient is retained throughout.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Langlands.RealCoveringGroups

variable {A K U V S Q : Type*} [Ring A] [Algebra ℂ A] [Group K]
  [AddCommGroup U] [Module ℂ U]
  [AddCommGroup V] [Module ℂ V] [Module A V] [IsScalarTower ℂ A V]
  [AddCommGroup S] [Module ℂ S] [Module A S] [IsScalarTower ℂ A S]
  [AddCommGroup Q] [Module ℂ Q] [Module A Q] [IsScalarTower ℂ A Q]
  (κ : K →* A) (τ : Representation ℂ K U)

local instance (P : Submodule A V) : AddCommGroup P :=
  Submodule.addCommGroup (R := A) (M := V) P

omit [Module ℂ S] [IsScalarTower ℂ A S] in
/-- Uniqueness of the distinguished subquotient applies to a simple module
given by an injective map into the ambient module followed by a surjection,
as well as to quotients of submodules.

Blueprint: unitary_shimura.distinguished_type_subquotient
-/
theorem nonempty_linearEquiv_of_distinguished_type_subquotient
    (hD : HasDistinguishedTypeSubquotient (V := V) κ τ)
    (P : Submodule A V) (N : Submodule A P) (hP : IsSimpleModule A (P ⧸ N))
    (fP : τ.IntertwiningMap (algebraActionRepresentation κ (P ⧸ N))) (hfP : fP ≠ 0)
    (j : S →ₗ[A] V) (hj : Function.Injective j)
    (q : S →ₗ[A] Q) (hq : Function.Surjective q) (hQ : IsSimpleModule A Q)
    (fQ : τ.IntertwiningMap (algebraActionRepresentation κ Q)) (hfQ : fQ ≠ 0) :
    Nonempty (Q ≃ₗ[A] (P ⧸ N)) := by
  let := hQ
  let eS : S ≃ₗ[A] j.range := LinearEquiv.ofInjective j hj
  let r : j.range →ₗ[A] Q := q.comp eS.symm.toLinearMap
  have hr : Function.Surjective r := hq.comp eS.symm.surjective
  let eQ : (j.range ⧸ r.ker) ≃ₗ[A] Q := r.quotKerEquivOfSurjective hr
  have hR : IsSimpleModule A (j.range ⧸ r.ker) := IsSimpleModule.congr eQ
  let a : τ.IntertwiningMap (algebraActionRepresentation κ (j.range ⧸ r.ker)) :=
    (algebraActionIntertwiner κ eQ.symm.toLinearMap).comp fQ
  have ha : a ≠ 0 := by
    intro h
    apply hfQ
    apply DFunLike.ext
    intro u
    change fQ u = 0
    have he := congrArg eQ (DFunLike.congr_fun h u)
    change eQ (eQ.symm (fQ u)) = eQ 0 at he
    simpa only [eQ.apply_symm_apply, map_zero] using he
  rcases hD with ⟨P', N', _, _, huniq⟩
  obtain ⟨eR⟩ := huniq j.range r.ker hR a ha
  obtain ⟨eP⟩ := huniq P N hP fP hfP
  exact ⟨eQ.symm.trans (eR.symm.trans eP)⟩

end Langlands.RealCoveringGroups
