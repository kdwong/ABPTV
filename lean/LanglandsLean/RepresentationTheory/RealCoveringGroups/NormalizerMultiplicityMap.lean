import LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizerMultiplicity

/-! # Functoriality of normalizer multiplicity spaces

Postcomposition is the covariant tensor–Hom map in ABPTV Lemma 10.2.
-/

noncomputable section
namespace Langlands.RealCoveringGroups
open Representation
variable {k G F V W : Type*} [Field k] [Group G]
  [AddCommGroup F] [Module k F] [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W]
  (H : Subgroup G) [H.Normal] (μ : Representation k G F)
  {τ : Representation k G V} {π : Representation k G W}

/-- Postcomposition preserves the restricted intertwining condition.
Blueprint: unitary_shimura.multiplicity_weyl_action
-/
def normalizerMultiplicityMapLinear (a : IntertwiningMap τ π) :
    NormalizerMultiplicity H μ τ →ₗ[k] NormalizerMultiplicity H μ π where
  toFun f := ⟨a.toLinearMap.comp f.val, by
    intro h
    ext v
    change π (h : G) (a (f.val (μ ((h : G)⁻¹) v))) = a (f.val v)
    rw [← a.isIntertwining]
    exact congrArg a (congrArg (fun l : F →ₗ[k] V => l v) (f.property h))⟩
  map_add' f g := by ext v; simp
  map_smul' c f := by ext v; simp

/-- Postcomposition is equivariant for the quotient action.
Blueprint: unitary_shimura.multiplicity_weyl_action
-/
def normalizerMultiplicityMap (a : IntertwiningMap τ π) : IntertwiningMap
    (normalizerMultiplicityRepresentation H μ τ)
    (normalizerMultiplicityRepresentation H μ π) where
  toLinearMap := normalizerMultiplicityMapLinear H μ a
  isIntertwining' q := by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective H q
    ext f v
    change a (τ g (f.val (μ g⁻¹ v))) = π g (a (f.val (μ g⁻¹ v)))
    exact Representation.IntertwiningMap.isIntertwining τ π a g _

@[simp]
theorem normalizerMultiplicityMap_apply (a : IntertwiningMap τ π)
    (f : NormalizerMultiplicity H μ τ) (v : F) :
    (normalizerMultiplicityMap H μ a f).val v = a (f.val v) := rfl

/-- Injective maps induce injective maps on covariant multiplicity spaces.
Blueprint: unitary_shimura.multiplicity_weyl_action
-/
theorem normalizerMultiplicityMap_injective (a : IntertwiningMap τ π)
    (ha : Function.Injective a) : Function.Injective (normalizerMultiplicityMap H μ a) := by
  intro f g he
  apply Subtype.ext
  ext v
  apply ha
  exact congrArg (fun z : NormalizerMultiplicity H μ π => z.val v) he

/-- Equivalent normalizer representations have equivalent quotient multiplicity representations.
Blueprint: unitary_shimura.multiplicity_weyl_action
-/
def normalizerMultiplicityEquiv (e : Representation.Equiv τ π) : Representation.Equiv
    (normalizerMultiplicityRepresentation H μ τ)
    (normalizerMultiplicityRepresentation H μ π) :=
  (normalizerMultiplicityMap H μ e.toIntertwiningMap).ofBijective ⟨
    normalizerMultiplicityMap_injective H μ _ e.injective, by
      intro f
      refine ⟨normalizerMultiplicityMap H μ e.symm.toIntertwiningMap f, ?_⟩
      apply Subtype.ext
      ext v
      change e (e.symm (f.val v)) = f.val v
      exact e.apply_symm_apply _⟩

section Pullback

variable {N : Type*} [Group N] (D : Subgroup N) [D.Normal]
  (p : G →* N) (hp : H.map p = D)
  (α : Representation k N F) (β : Representation k N V)

set_option quotPrecheck false in
set_option backward.isDefEq.respectTransparency false in
/-- A homomorphism mapping the first normal subgroup onto the second
identifies the pulled-back multiplicity with the corresponding
pullback of quotient representations. This applies to either order
of the source and target of the intertwining maps. -/
def normalizerMultiplicityEquiv_comp_of_map_eq :
    Representation.Equiv
      ((normalizerMultiplicityRepresentation D α β).comp
        (QuotientGroup.map H D p ((Subgroup.map_le_iff_le_comap).mp hp.le)))
      (normalizerMultiplicityRepresentation H (α.comp p) (β.comp p)) := by
  let q := QuotientGroup.map H D p ((Subgroup.map_le_iff_le_comap).mp hp.le)
  let A := NormalizerMultiplicity D α β
  let B := NormalizerMultiplicity H (α.comp p) (β.comp p)
  let r : A →ₗ[k] B :=
    { toFun := fun f ↦ ⟨f.val, fun h ↦ by
        have hd : p h.val ∈ D := hp ▸ Subgroup.apply_coe_mem_map p H h
        have he := f.property ⟨p h.val, hd⟩
        apply LinearMap.ext
        intro v
        have hv := LinearMap.congr_fun he v
        change β (p h.val) (f.val (α ((p h.val)⁻¹) v)) = f.val v at hv
        change β (p h.val) (f.val (α (p (h.val⁻¹)) v)) = f.val v
        rwa [map_inv]⟩
      map_add' := fun _ _ ↦ Subtype.ext rfl
      map_smul' := fun _ _ ↦ Subtype.ext rfl }
  have hr : Function.Bijective r := by
    constructor
    · intro f g h
      exact Subtype.ext (congrArg (fun x : B ↦ x.val) h)
    · intro f
      refine ⟨⟨f.val, fun d ↦ ?_⟩, Subtype.ext rfl⟩
      have hd : (d : N) ∈ H.map p := by
        rw [hp]
        exact d.property
      obtain ⟨h, hh, hhd⟩ := Subgroup.mem_map.mp hd
      have he := f.property ⟨h, hh⟩
      apply LinearMap.ext
      intro v
      have hv := LinearMap.congr_fun he v
      change β (p h) (f.val (α (p h⁻¹) v)) = f.val v at hv
      rw [map_inv, hhd] at hv
      exact hv
  let i : IntertwiningMap ((normalizerMultiplicityRepresentation D α β).comp q)
      (normalizerMultiplicityRepresentation H (α.comp p) (β.comp p)) :=
    ⟨r, by
      intro w
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective w
      ext f v
      change (normalizerMultiplicityRepresentation D α β (QuotientGroup.mk (p g)) f).val v =
        (normalizerMultiplicityRepresentation H (α.comp p) (β.comp p) (QuotientGroup.mk g) (r f)).val v
      rw [normalizerMultiplicityRepresentation_apply, normalizerMultiplicityRepresentation_apply]
      change β (p g) (f.val (α ((p g)⁻¹) v)) = β (p g) (f.val (α (p g⁻¹) v))
      rw [map_inv p g]⟩
  exact i.ofBijective hr

end Pullback

end Langlands.RealCoveringGroups
