import LanglandsLean.RepresentationTheory.HarishChandra.KTypes.NormalizerMultiplicity

/-! # Pullback of spherical multiplicities along a normalizer homomorphism -/

noncomputable section

open Representation

namespace Langlands.RealCoveringGroups

variable {k G N V : Type*} [Field k] [Group G] [Group N] [AddCommGroup V] [Module k V]
  (H : Subgroup G) (L : Subgroup N) [H.Normal] [L.Normal]
  (p : G →* N) (hp : H.map p = L) (ρ : Representation k N V)

local notation "tG" => Representation.trivial k G k
local notation "tN" => Representation.trivial k N k
local notation "C" => NormalizerMultiplicity H (ρ.comp p) tG
local notation "D" => NormalizerMultiplicity L ρ tN
set_option quotPrecheck false in
local notation "q" => QuotientGroup.map H L p ((Subgroup.map_le_iff_le_comap).mp (le_of_eq hp))

set_option backward.isDefEq.respectTransparency false in
/-- A homomorphism that maps the first normal subgroup onto the
second identifies the spherical multiplicity for its pulled-back
representation with the pullback along the map of quotients.

Blueprint: harish_chandra.compact_multiplicities, unitary_shimura.spherical_multiplicity_dual_invariants
-/
def normalizerSphericalMultiplicityEquiv_comp_of_map_eq :
    Representation.Equiv
      ((normalizerMultiplicityRepresentation L ρ tN).comp q)
      (normalizerMultiplicityRepresentation H (ρ.comp p) tG) := by
  let r : D →ₗ[k] C :=
    { toFun := fun f ↦ ⟨f.val, fun g ↦ by
        have hg : p g.val ∈ L := hp ▸ Subgroup.apply_coe_mem_map p H g
        have h := f.property ⟨p g.val, hg⟩
        apply LinearMap.ext
        intro v
        have hv := LinearMap.congr_fun h v
        change f.val (ρ ((p g.val)⁻¹) v) = f.val v at hv
        change f.val (ρ (p (g.val⁻¹)) v) = f.val v
        rwa [map_inv]⟩
      map_add' := fun _ _ ↦ Subtype.ext rfl
      map_smul' := fun _ _ ↦ Subtype.ext rfl }
  have hr : Function.Bijective r := by
    constructor
    · intro f g h
      exact Subtype.ext (congrArg (fun x : C ↦ x.val) h)
    · intro f
      refine ⟨⟨f.val, fun n ↦ ?_⟩, Subtype.ext rfl⟩
      have hn : n.val ∈ H.map p := hp.symm ▸ n.property
      obtain ⟨g, hg, hgn⟩ := Subgroup.mem_map.mp hn
      have h := f.property ⟨g, hg⟩
      apply LinearMap.ext
      intro v
      have hv := LinearMap.congr_fun h v
      change f.val (ρ (p (g⁻¹)) v) = f.val v at hv
      rw [map_inv, hgn] at hv
      exact hv
  let i : IntertwiningMap ((normalizerMultiplicityRepresentation L ρ tN).comp q)
      (normalizerMultiplicityRepresentation H (ρ.comp p) tG) :=
    ⟨r, by
      intro w
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective w
      ext f v
      change (normalizerMultiplicityRepresentation L ρ tN (QuotientGroup.mk (p g)) f).val v =
        (normalizerMultiplicityRepresentation H (ρ.comp p) tG (QuotientGroup.mk g) (r f)).val v
      rw [normalizerMultiplicityRepresentation_apply, normalizerMultiplicityRepresentation_apply]
      change f.val (ρ ((p g)⁻¹) v) = f.val (ρ (p (g⁻¹)) v)
      rw [show p (g⁻¹) = (p g)⁻¹ from map_inv p g]⟩
  exact i.ofBijective hr

section Equivalence

variable {W : Type*} [AddCommGroup W] [Module k W]
  {α : Representation k G V} {β : Representation k G W}

set_option backward.isDefEq.respectTransparency false in
/-- A normalizer intertwiner induces a map of spherical multiplicities
by precomposition.

Blueprint: harish_chandra.compact_multiplicities, unitary_shimura.spherical_multiplicity_dual_invariants
-/
def normalizerSphericalPrecomp (i : IntertwiningMap α β) :
    IntertwiningMap (normalizerMultiplicityRepresentation H β tG)
      (normalizerMultiplicityRepresentation H α tG) where
  toLinearMap :=
    { toFun := fun f ↦ ⟨f.val.comp i.toLinearMap, fun h ↦ by
        apply LinearMap.ext
        intro v
        change f.val (i (α (h.val⁻¹) v)) = f.val (i v)
        rw [i.isIntertwining α β h.val⁻¹ v]
        exact LinearMap.congr_fun (f.property h) (i v)⟩
      map_add' := fun _ _ ↦ by ext v; rfl
      map_smul' := fun _ _ ↦ by ext v; rfl }
  isIntertwining' := by
    intro w
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective w
    ext f v
    change (normalizerMultiplicityRepresentation H β tG (QuotientGroup.mk g) f).val (i v) =
      f.val (i (α g⁻¹ v))
    rw [normalizerMultiplicityRepresentation_apply]
    change f.val (β g⁻¹ (i v)) = f.val (i (α g⁻¹ v))
    exact congrArg f.val ((i.isIntertwining α β g⁻¹ v).symm)

set_option backward.isDefEq.respectTransparency false in
/-- Precomposition with an equivalence of normalizer representations
identifies their spherical multiplicities.

Blueprint: harish_chandra.compact_multiplicities, unitary_shimura.spherical_multiplicity_dual_invariants
-/
def normalizerSphericalMultiplicityEquiv_precomp (i : Representation.Equiv α β) :
    Representation.Equiv (normalizerMultiplicityRepresentation H β tG)
      (normalizerMultiplicityRepresentation H α tG) := by
  let e := normalizerSphericalPrecomp H i.toIntertwiningMap
  let j := normalizerSphericalPrecomp H i.symm.toIntertwiningMap
  have he (f : NormalizerMultiplicity H β tG) : j (e f) = f := by
    ext v
    change f.val (i (i.symm v)) = f.val v
    rw [i.apply_symm_apply]
  have hj (f : NormalizerMultiplicity H α tG) : e (j f) = f := by
    ext v
    change f.val (i.symm (i v)) = f.val v
    rw [i.symm_apply_apply]
  exact e.ofBijective ⟨Function.LeftInverse.injective he, Function.RightInverse.surjective hj⟩

end Equivalence

end Langlands.RealCoveringGroups
