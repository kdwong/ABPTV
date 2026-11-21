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

/-- An algebra-linear map that is nonzero on the specified compact type
identifies the simple subquotients containing the type, provided the target
has smooth compact action and the type has multiplicity one there.

Blueprint: unitary_shimura.distinguished_type_subquotient
-/
theorem nonempty_linearEquiv_distinguished_subquotients_of_intertwiner
    (hτ : IsSmoothFiniteRepresentation (I := I) (inferInstance : Module.Finite ℂ U) τ)
    (hW : IsSmoothLocallyFinite (I := I) (algebraActionRepresentation κ W))
    (hmult : Module.finrank ℂ (τ.IntertwiningMap (algebraActionRepresentation κ W)) = 1)
    (F : V →ₗ[A] W) (f : τ.IntertwiningMap (algebraActionRepresentation κ V))
    (hf : (algebraActionIntertwiner κ F).comp f ≠ 0)
    (hD : HasDistinguishedTypeSubquotient (V := V) κ τ)
    (P : Submodule A V) (N : Submodule A P) (hP : IsSimpleModule A (P ⧸ N))
    (fP : τ.IntertwiningMap (algebraActionRepresentation κ (P ⧸ N))) (hfP : fP ≠ 0)
    (S : Submodule A W) (T : Submodule A S) (hS : IsSimpleModule A (S ⧸ T))
    (fS : τ.IntertwiningMap (algebraActionRepresentation κ (S ⧸ T))) (hfS : fS ≠ 0) :
    Nonempty ((P ⧸ N) ≃ₗ[A] (S ⧸ T)) := by
  let g := (algebraActionIntertwiner κ F).comp f
  let W₀ := Submodule.span A (Set.range g)
  obtain ⟨N₀, hN₀, hmult₀, _, huniq₀⟩ :=
    exists_distinguished_type_subquotient κ hτ hW g hf hmult
  have hW₀ : W₀ ≤ F.range := Submodule.span_le.mpr <| by
    rintro _ ⟨u, rfl⟩
    exact ⟨f u, rfl⟩
  let V₀ := W₀.comap F
  let F₀ : V₀ →ₗ[A] W₀ := (F.comp V₀.subtype).codRestrict W₀ (fun v ↦ v.property)
  have hF₀ : Function.Surjective F₀ := by
    intro w
    obtain ⟨v, hv⟩ := hW₀ w.property
    exact ⟨⟨v, by change F v ∈ W₀; rw [hv]; exact w.property⟩, Subtype.ext hv⟩
  have hpos : 0 < Module.finrank ℂ (τ.IntertwiningMap
      (algebraActionRepresentation κ (W₀ ⧸ N₀))) := hmult₀.symm ▸ Nat.zero_lt_one
  let : Module.Finite ℂ (τ.IntertwiningMap
      (algebraActionRepresentation κ (W₀ ⧸ N₀))) := Module.finite_of_finrank_pos hpos
  obtain ⟨f₀, hf₀⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hpos
  obtain ⟨eV⟩ := nonempty_linearEquiv_of_distinguished_type_subquotient κ τ hD P N hP fP hfP
    V₀.subtype Subtype.val_injective (N₀.mkQ.comp F₀) (N₀.mkQ_surjective.comp hF₀) hN₀ f₀ hf₀
  obtain ⟨eW⟩ := huniq₀ S T hS fS hfS
  exact ⟨eV.symm.trans eW⟩

end Intertwiner

section Semilinear

variable {A B V W : Type*} [Ring A] [Algebra ℂ A] [Ring B] [Algebra ℂ B]
  [AddCommGroup V] [Module A V] [AddCommGroup W] [Module B W]

local instance quotientImageSourceAddCommGroup (P : Submodule A V) : AddCommGroup P :=
  Submodule.addCommGroup (R := A) P
local instance quotientImageTargetAddCommGroup (P : Submodule B W) : AddCommGroup P :=
  Submodule.addCommGroup (R := B) P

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
