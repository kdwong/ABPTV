import LanglandsLean.RepresentationTheory.HarishChandra.KTypes.DistinguishedTypeSubquotient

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

section Intertwiner

open scoped Manifold ContDiff

variable {E H W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace K] [ChartedSpace H K] [IsTopologicalGroup K] [T2Space K] [CompactSpace K]
  [Module ℝ U] [IsScalarTower ℝ ℂ U] [Module.Finite ℂ U]
  [AddCommGroup W] [Module ℂ W] [Module A W] [IsScalarTower ℂ A W]
  [Module ℝ W] [IsScalarTower ℝ ℂ W]

local instance (P : Submodule A W) : AddCommGroup P :=
  Submodule.addCommGroup (R := A) (M := W) P

end Intertwiner

section Semilinear

variable {A B V W : Type*} [Ring A] [Algebra ℂ A] [Ring B] [Algebra ℂ B]
  [AddCommGroup V] [Module A V] [AddCommGroup W] [Module B W]

attribute [local instance] Submodule.addCommGroup

local instance quotientImageRingHomInvPair (E : A ≃ₐ[ℂ] B) :
    RingHomInvPair E.toRingHom E.symm.toRingHom :=
  RingHomInvPair.of_ringEquiv E.toRingEquiv

/-- Transport an ordinary subquotient across a semilinear equivalence. -/
theorem exists_original_quotient_image_semilinearEquiv
    (E : A ≃ₐ[ℂ] B) (e : V ≃ₛₗ[E.toRingHom] W)
    (P : Submodule A V) (N : Submodule A P) :
    ∃ (R : Submodule B W) (S : Submodule B R),
      Nonempty ((R ⧸ S) ≃ₛₗ[E.symm.toRingHom] (P ⧸ N)) := by
  let sourceScalarSurjective : RingHomSurjective E.toRingHom := ⟨E.surjective⟩
  let targetScalarSurjective : RingHomSurjective E.symm.toRingHom := ⟨E.symm.surjective⟩
  let j : P →ₛₗ[E.toRingHom] W := e.toLinearMap.comp P.subtype
  have hj : Function.Injective j := e.injective.comp Subtype.val_injective
  let eP : P ≃ₛₗ[E.toRingHom] j.range := LinearEquiv.ofInjective j hj
  let q : j.range →ₛₗ[E.symm.toRingHom] (P ⧸ N) :=
    N.mkQ.comp eP.symm.toLinearMap
  have hq : Function.Surjective q := N.mkQ_surjective.comp eP.symm.surjective
  let l : (j.range ⧸ q.ker) →ₛₗ[E.symm.toRingHom] (P ⧸ N) :=
    q.ker.liftQ q le_rfl
  have hl : Function.Bijective l := by
    refine ⟨LinearMap.ker_eq_bot.mp ?_, ?_⟩
    · exact Submodule.ker_liftQ_eq_bot q.ker q le_rfl le_rfl
    · intro y
      obtain ⟨x, rfl⟩ := hq y
      exact ⟨Submodule.Quotient.mk x, rfl⟩
  let eQ : (j.range ⧸ q.ker) ≃ₛₗ[E.symm.toRingHom] (P ⧸ N) :=
    { l, Equiv.ofBijective l hl with }
  exact ⟨j.range, q.ker, ⟨eQ⟩⟩

end Semilinear

end Langlands.RealCoveringGroups
