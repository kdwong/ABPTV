import LanglandsLean.RepresentationTheory.RealCoveringGroups.SphericalTypeModuleEquivalence
import Mathlib.Algebra.Module.Submodule.Map
import Mathlib.RingTheory.SimpleModule.Basic

/-!
# Distinguished spherical subquotients through an algebra equivalence

The original source and target algebras act on their own original spaces.
Semilinear image submodules and the first isomorphism theorem give the
actual target quotients. The complex algebra isomorphism fixes complex
scalars, so the resulting quotient maps identify the compact fixed spaces.
-/

noncomputable section

namespace Langlands.RealCoveringGroups

variable {A B K V W : Type*} [Ring A] [Algebra ℂ A] [Ring B] [Algebra ℂ B]
  [Group K] [AddCommGroup V] [Module ℂ V] [Module A V] [IsScalarTower ℂ A V]
  [AddCommGroup W] [Module ℂ W] [Module B W] [IsScalarTower ℂ B W]

local instance sphericalSemilinearRingHomInvPair (E : A ≃ₐ[ℂ] B) :
    RingHomInvPair E.toRingHom E.symm.toRingHom :=
  RingHomInvPair.of_ringEquiv E.toRingEquiv

local instance sphericalSemilinearSourceAddCommGroup (P : Submodule A V) : AddCommGroup P :=
  Submodule.addCommGroup (R := A) P
local instance sphericalSemilinearTargetAddCommGroup (P : Submodule B W) : AddCommGroup P :=
  Submodule.addCommGroup (R := B) P

set_option backward.isDefEq.respectTransparency false in
private theorem exists_complex_linearEquiv_of_algebra_semilinearEquiv
    (E : A ≃ₐ[ℂ] B) (e : V ≃ₛₗ[E.toRingHom] W) :
    ∃ eC : V ≃ₗ[ℂ] W, ∀ v, eC v = e v := by
  let eC : V ≃ₗ[ℂ] W := {
    e.toEquiv with
    map_add' := e.map_add
    map_smul' := fun z v ↦ by
      simpa using e.map_smulₛₗ (algebraMap ℂ A z) v }
  exact ⟨eC, fun _ ↦ rfl⟩

set_option backward.isDefEq.respectTransparency false in
private theorem exists_algebraAction_equiv_of_semilinearEquiv
    (E : A ≃ₐ[ℂ] B) (e : V ≃ₛₗ[E.toRingHom] W)
    (κA : K →* A) (κB : K →* B) (hκ : ∀ k, E (κA k) = κB k) :
    ∃ eK : Representation.Equiv (algebraActionRepresentation κA V)
        (algebraActionRepresentation κB W),
      ∀ v, eK v = e v := by
  obtain ⟨eC, heC⟩ := exists_complex_linearEquiv_of_algebra_semilinearEquiv E e
  let eK : Representation.Equiv (algebraActionRepresentation κA V)
      (algebraActionRepresentation κB W) :=
    .mk eC (fun k ↦ by
      apply LinearMap.ext
      intro v
      change eC (κA k • v) = κB k • eC v
      rw [heC, heC]
      exact (e.map_smulₛₗ (κA k) v).trans (congrArg (fun b ↦ b • e v) (hκ k)))
  exact ⟨eK, heC⟩

set_option backward.isDefEq.respectTransparency false in
private theorem exists_original_quotient_image_semilinearEquiv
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

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2400000 in
/-- An algebra isomorphism and its original ambient semilinear equivalence
carry the distinguished spherical property to the original target quotients.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem hasDistinguishedTypeSubquotient_trivial_of_semilinearEquiv
    (E : A ≃ₐ[ℂ] B) (e : V ≃ₛₗ[E.toRingHom] W)
    (κA : K →* A) (κB : K →* B) (hκ : ∀ k, E (κA k) = κB k)
    (hD : HasDistinguishedTypeSubquotient (V := V) κA (Representation.trivial ℂ K ℂ)) :
    HasDistinguishedTypeSubquotient (V := W) κB (Representation.trivial ℂ K ℂ) := by
  classical
  let sourceScalarSurjective : RingHomSurjective E.toRingHom := ⟨E.surjective⟩
  let targetScalarSurjective : RingHomSurjective E.symm.toRingHom := ⟨E.symm.surjective⟩
  obtain ⟨P, N, hP, hmult, huniq⟩ := hD
  obtain ⟨R, S, ⟨eQ⟩⟩ := exists_original_quotient_image_semilinearEquiv E e P N
  have hQ : IsSimpleModule B (R ⧸ S) :=
    (LinearMap.isSimpleModule_iff_of_bijective eQ.toLinearMap eQ.bijective).mpr hP
  have hκinv (k : K) : E.symm (κB k) = κA k := by
    rw [← hκ k, E.symm_apply_apply]
  obtain ⟨eKQ, _⟩ := exists_algebraAction_equiv_of_semilinearEquiv
    E.symm eQ κB κA hκinv
  have hmultQ : Module.finrank ℂ
      ((Representation.trivial ℂ K ℂ).IntertwiningMap
        (algebraActionRepresentation κB (R ⧸ S))) = 1 := by
    exact (finrank_invariants_eq_finrank_intertwiningMap_trivial _).symm.trans
      ((finrank_invariants_of_equiv eKQ).trans
        ((finrank_invariants_eq_finrank_intertwiningMap_trivial _).trans hmult))
  refine ⟨R, S, hQ, hmultQ, ?_⟩
  intro U T hU f hf
  obtain ⟨Pback, Nback, ⟨eback⟩⟩ :=
    exists_original_quotient_image_semilinearEquiv E.symm e.symm U T
  change (Pback ⧸ Nback) ≃ₛₗ[E.toRingHom] (U ⧸ T) at eback
  have hback : IsSimpleModule A (Pback ⧸ Nback) :=
    (LinearMap.isSimpleModule_iff_of_bijective eback.toLinearMap eback.bijective).mpr hU
  obtain ⟨eKback, _⟩ := exists_algebraAction_equiv_of_semilinearEquiv
    E eback κA κB hκ
  let fback : (Representation.trivial ℂ K ℂ).IntertwiningMap
      (algebraActionRepresentation κA (Pback ⧸ Nback)) :=
    eKback.symm.toIntertwiningMap.comp f
  have hfback : fback ≠ 0 := by
    intro hz
    apply hf
    apply DFunLike.ext
    intro z
    change f z = 0
    have hzpoint : eKback.symm (f z) = 0 := DFunLike.congr_fun hz z
    have h := congrArg (fun x ↦ eKback x) hzpoint
    simpa only [Representation.Equiv.apply_symm_apply, map_zero] using h
  obtain ⟨eA⟩ := huniq Pback Nback hback fback hfback
  let eB : (R ⧸ S) ≃ₗ[B] (U ⧸ T) := {
    toEquiv := eQ.toEquiv.trans (eA.toEquiv.trans eback.toEquiv)
    map_add' := fun v w ↦ by
      change eback (eA (eQ (v + w))) = eback (eA (eQ v)) + eback (eA (eQ w))
      rw [eQ.map_add, eA.map_add, eback.map_add]
    map_smul' := fun b v ↦ by
      change eback (eA (eQ (b • v))) = b • eback (eA (eQ v))
      rw [eQ.map_smulₛₗ, eA.map_smul, eback.map_smulₛₗ]
      exact congrArg (fun b' : B ↦ b' • eback (eA (eQ v))) (E.apply_symm_apply b) }
  exact ⟨eB⟩

set_option backward.isDefEq.respectTransparency false in
/-- The two original distinguished spherical properties are equivalent
through the original algebra and semilinear ambient equivalences.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem hasDistinguishedTypeSubquotient_trivial_iff_of_semilinearEquiv
    (E : A ≃ₐ[ℂ] B) (e : V ≃ₛₗ[E.toRingHom] W)
    (κA : K →* A) (κB : K →* B) (hκ : ∀ k, E (κA k) = κB k) :
    HasDistinguishedTypeSubquotient (V := V) κA (Representation.trivial ℂ K ℂ) ↔
      HasDistinguishedTypeSubquotient (V := W) κB (Representation.trivial ℂ K ℂ) := by
  constructor
  · exact hasDistinguishedTypeSubquotient_trivial_of_semilinearEquiv E e κA κB hκ
  · intro hD
    have hκinv (k : K) : E.symm (κB k) = κA k := by
      rw [← hκ k, E.symm_apply_apply]
    exact hasDistinguishedTypeSubquotient_trivial_of_semilinearEquiv
      E.symm e.symm κB κA hκinv hD

end Langlands.RealCoveringGroups
