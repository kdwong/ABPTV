import LanglandsLean.RepresentationTheory.RealCoveringGroups.FiniteSmoothSubrepresentation
import LanglandsLean.RepresentationTheory.RealCoveringGroups.FiniteSubrepresentationDifferential

/-!
# The smooth locally finite part of a representation

The vectors in finite-dimensional smooth subrepresentations form a
subrepresentation. Smoothness of the image of a finite-dimensional
smooth representation follows by factoring its orbit maps through
linear maps between finite-dimensional spaces.

Home entry: `unitary_shimura.smooth_locally_finite_part`.
-/

noncomputable section

open scoped Manifold ContDiff

namespace Langlands.RealCoveringGroups

variable {E H K V W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [Group K] [TopologicalSpace K] [ChartedSpace H K]
  [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]
  [AddCommGroup W] [Module ℂ W] [Module ℝ W] [IsScalarTower ℝ ℂ W]

/-- The smooth locally finite part is the subrepresentation consisting of
all vectors in finite-dimensional smooth subrepresentations.

Blueprint: unitary_shimura.smooth_locally_finite_part
-/
def smoothLocallyFinitePart (I : ModelWithCorners ℝ E H)
    (ρ : Representation ℂ K V) : Subrepresentation ρ where
  toSubmodule :=
    { carrier := {v | ∃ S : Subrepresentation ρ, v ∈ S ∧
        ∃ hS : Module.Finite ℂ S.toSubmodule,
          IsSmoothFiniteRepresentation (I := I) hS S.toRepresentation}
      zero_mem' := by
        let S : Subrepresentation ρ := ⊥
        let hS : Module.Finite ℂ S.toSubmodule := by
          change Module.Finite ℂ (⊥ : Submodule ℂ V)
          infer_instance
        let := hS
        refine ⟨S, S.toSubmodule.zero_mem, hS, ?_⟩
        let e := (Module.finBasis ℂ S.toSubmodule).equivFun
        apply (isSmoothFiniteRepresentation_iff_contMDiff hS S.toRepresentation e).mpr
        intro v
        have he : (fun k : K ↦ e (S.toRepresentation k v)) = fun _ : K ↦ e v := by
          funext k
          have : Subsingleton S.toSubmodule := by
            change Subsingleton (⊥ : Submodule ℂ V)
            infer_instance
          rw [Subsingleton.elim (S.toRepresentation k v) v]
        rw [he]
        exact contMDiff_const
      add_mem' := fun ⟨S, hx, hS, hs⟩ ⟨T, hy, hT, ht⟩ ↦
        ⟨S ⊔ T, Submodule.mem_sup.mpr ⟨_, hx, _, hy, rfl⟩,
          isSmoothFiniteRepresentation_sup S T hS hT hs ht⟩
      smul_mem' := fun c _ ⟨S, hx, hS, hs⟩ ↦ ⟨S, S.toSubmodule.smul_mem c hx, hS, hs⟩ }
  apply_mem_toSubmodule k _ := fun ⟨S, hx, hS, hs⟩ ↦
    ⟨S, S.apply_mem_toSubmodule k hx, hS, hs⟩

/-- The image of a finite-dimensional smooth representation under an
intertwiner is a finite-dimensional smooth subrepresentation.

Blueprint: unitary_shimura.smooth_locally_finite_part
-/
theorem isSmoothFiniteRepresentation_intertwiningMap_range
    {ρ : Representation ℂ K V} {τ : Representation ℂ K W}
    (hV : Module.Finite ℂ V) (hρ : IsSmoothFiniteRepresentation (I := I) hV ρ)
    (f : ρ.IntertwiningMap τ) :
    ∃ h : Module.Finite ℂ f.range.toSubmodule,
      IsSmoothFiniteRepresentation (I := I) h f.range.toRepresentation := by
  let := hV
  let h : Module.Finite ℂ f.range.toSubmodule := Module.Finite.range f.toLinearMap
  let := h
  let e := (Module.finBasis ℂ f.range.toSubmodule).equivFun
  refine ⟨h, (isSmoothFiniteRepresentation_iff_contMDiff h f.range.toRepresentation e).mpr ?_⟩
  rintro ⟨w, v, rfl⟩
  let q : V →ₗ[ℂ] f.range.toSubmodule := f.toLinearMap.codRestrict _ (fun u ↦ ⟨u, rfl⟩)
  have hq (k : K) : q (ρ k v) = f.range.toRepresentation k (q v) :=
    Subtype.ext (f.isIntertwining ρ τ k v)
  have hh := contMDiff_linearMap_finite_orbit hV ρ hρ (e.toLinearMap.comp q) v
  change ContMDiff I 𝓘(ℝ, _) ∞ (fun k ↦ e (q (ρ k v))) at hh
  simp_rw [hq] at hh
  exact hh

/-- An intertwiner sends the smooth locally finite part into the smooth
locally finite part of its codomain.

Blueprint: unitary_shimura.smooth_locally_finite_part
-/
theorem map_mem_smoothLocallyFinitePart
    {ρ : Representation ℂ K V} {τ : Representation ℂ K W}
    (f : ρ.IntertwiningMap τ) {v : V} (hv : v ∈ smoothLocallyFinitePart I ρ) :
    f v ∈ smoothLocallyFinitePart I τ := by
  obtain ⟨S, hvS, hS, hs⟩ := hv
  let fS : S.toRepresentation.IntertwiningMap τ :=
    ⟨f.toLinearMap.comp S.toSubmodule.subtype, fun k ↦ by
      ext w
      exact f.isIntertwining ρ τ k w.val⟩
  exact ⟨fS.range, ⟨⟨v, hvS⟩, rfl⟩, isSmoothFiniteRepresentation_intertwiningMap_range hS hs fS⟩

/-- An injective intertwiner reflects membership in the smooth locally
finite part by taking the inverse image of a finite smooth subspace.

Blueprint: unitary_shimura.smooth_locally_finite_part
-/
theorem mem_smoothLocallyFinitePart_iff_of_injective
    {ρ : Representation ℂ K V} {τ : Representation ℂ K W}
    (f : ρ.IntertwiningMap τ) (hf : Function.Injective f) (v : V) :
    f v ∈ smoothLocallyFinitePart I τ ↔ v ∈ smoothLocallyFinitePart I ρ := by
  refine ⟨?_, map_mem_smoothLocallyFinitePart f⟩
  rintro ⟨S, hv, hS, hs⟩
  let T : Subrepresentation ρ :=
    ⟨S.toSubmodule.comap f.toLinearMap, fun k v hv ↦ by
      change f (ρ k v) ∈ S
      rw [f.isIntertwining ρ τ]
      exact S.apply_mem_toSubmodule k hv⟩
  let j : T.toSubmodule →ₗ[ℂ] S.toSubmodule :=
    (f.toLinearMap.comp T.toSubmodule.subtype).codRestrict _ fun w ↦ w.property
  have hj : Function.Injective j := fun v w h ↦ Subtype.ext (hf (congrArg Subtype.val h))
  let := hS
  let hT : Module.Finite ℂ T.toSubmodule := Module.Finite.of_injective j hj
  refine ⟨T, hv, hT, isSmoothFiniteRepresentation_of_injective_intertwining
    hS hT S.toRepresentation T.toRepresentation hs j hj ?_⟩
  intro k w
  exact Subtype.ext (f.isIntertwining ρ τ k w.val)

/-- The intertwiner obtained by restricting domain and codomain to
their smooth locally finite parts.

Blueprint: unitary_shimura.smooth_locally_finite_part
-/
def smoothLocallyFinitePartMap {ρ : Representation ℂ K V} {τ : Representation ℂ K W}
    (I : ModelWithCorners ℝ E H) (f : ρ.IntertwiningMap τ) :
    (smoothLocallyFinitePart I ρ).toRepresentation.IntertwiningMap
      (smoothLocallyFinitePart I τ).toRepresentation :=
  ⟨(f.toLinearMap.comp (smoothLocallyFinitePart I ρ).toSubmodule.subtype).codRestrict _
    (fun v ↦ map_mem_smoothLocallyFinitePart f v.property), fun k ↦ by
    ext v
    exact f.isIntertwining ρ τ k v.val⟩

/-- Intertwiners out of a finite-dimensional smooth representation factor
uniquely through the smooth locally finite part of their codomain.

Blueprint: unitary_shimura.smooth_locally_finite_part
-/
def smoothLocallyFinitePartIntertwiningEquiv
    {ρ : Representation ℂ K V} (τ : Representation ℂ K W)
    (hV : Module.Finite ℂ V) (hρ : IsSmoothFiniteRepresentation (I := I) hV ρ) :
    (ρ.IntertwiningMap (smoothLocallyFinitePart I τ).toRepresentation) ≃ₗ[ℂ]
      (ρ.IntertwiningMap τ) where
  toFun f :=
    ⟨(smoothLocallyFinitePart I τ).toSubmodule.subtype.comp f.toLinearMap, fun k ↦ by
      ext v
      exact congrArg Subtype.val (f.isIntertwining ρ _ k v)⟩
  invFun f :=
    ⟨f.toLinearMap.codRestrict _
      (fun v ↦ ⟨f.range, ⟨v, rfl⟩, isSmoothFiniteRepresentation_intertwiningMap_range hV hρ f⟩),
      fun k ↦ by
        ext v
        exact f.isIntertwining ρ τ k v⟩
  left_inv f := by ext v; rfl
  right_inv f := by ext v; rfl
  map_add' f g := by ext v; rfl
  map_smul' c f := by ext v; rfl

/-- The restricted action on the smooth locally finite part is smooth
locally finite.

Blueprint: unitary_shimura.smooth_locally_finite_part
-/
theorem isSmoothLocallyFinite_smoothLocallyFinitePart (ρ : Representation ℂ K V) :
    IsSmoothLocallyFinite (I := I) (smoothLocallyFinitePart I ρ).toRepresentation := by
  rintro ⟨v, S, hv, hS, hs⟩
  let j : S.toRepresentation.IntertwiningMap (smoothLocallyFinitePart I ρ).toRepresentation :=
    ⟨S.toSubmodule.subtype.codRestrict _ (fun w ↦ ⟨S, w.property, hS, hs⟩), fun k ↦ by
      ext w
      rfl⟩
  obtain ⟨hT, hTs⟩ := isSmoothFiniteRepresentation_intertwiningMap_range hS hs j
  exact ⟨j.range, ⟨⟨v, hv⟩, rfl⟩, hT,
    smoothFiniteRepresentation_change_realScalars hT j.range.toRepresentation hTs⟩

end Langlands.RealCoveringGroups
