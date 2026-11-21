import LanglandsLean.RepresentationTheory.RealCoveringGroups.DoubleCoverPullback
import Mathlib.Topology.Connected.Clopen

/-! # The connected source of a Levi factor in the two covering alternatives -/

noncomputable section

open Topology

namespace Langlands.RealCoveringGroups

set_option backward.isDefEq.respectTransparency false in
/-- For a continuous splitting of a covering homomorphism over a connected
group, the section identifies the base with the identity component of the
cover. This applies to the split pullback of an original simple Levi factor.

Blueprint: unitary_shimura.imaginary_parameter_group_centralizer
-/
theorem exists_topologicalMulEquiv_connectedComponent_of_cover_section
    {H P : Type*} [Group H] [TopologicalSpace H] [ConnectedSpace H]
    [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
    (p : P →* H) (hp : IsLocalHomeomorph (p : P → H))
    (s : H →* P) (hs : Continuous s) (hproj : p.comp s = MonoidHom.id H) :
    let R := Subgroup.connectedComponentOfOne P
    ∃ e : H ≃ₜ* R, R.subtype.comp e.toMonoidHom = s ∧
      (p.comp R.subtype).comp e.toMonoidHom = MonoidHom.id H := by
  intro R
  have hps : (p : P → H) ∘ s = id := funext (DFunLike.congr_fun hproj)
  have hemb : IsOpenEmbedding (s : H → P) :=
    hp.isOpenEmbedding_of_comp (hps.symm ▸ (Homeomorph.refl H).isOpenEmbedding) hs
  have hopen : IsOpen (s.range : Set P) := hemb.isOpen_range
  have hle : s.range ≤ R := by
    rintro _ ⟨x, rfl⟩
    have hx : x ∈ connectedComponent (1 : H) := by
      rw [PreconnectedSpace.connectedComponent_eq_univ]
      exact Set.mem_univ _
    change s x ∈ connectedComponent (1 : P)
    simpa only [map_one] using hs.mapsTo_connectedComponent (1 : H) hx
  have hge : R ≤ s.range :=
    (show IsClopen (s.range : Set P) from
      ⟨s.range.isClosed_of_isOpen hopen, hopen⟩).connectedComponent_subset s.range.one_mem
  let t := s.codRestrict R (fun x ↦ hle ⟨x, rfl⟩)
  let q := p.comp R.subtype
  have hleft (x : H) : q (t x) = x := DFunLike.congr_fun hproj x
  have hright (x : R) : t (q x) = x := by
    obtain ⟨y, hy⟩ := hge x.property
    have htx : t y = x := Subtype.ext hy
    rw [← htx, hleft]
  let e : H ≃ₜ* R :=
    { toFun := t
      invFun := q
      left_inv := hleft
      right_inv := hright
      map_mul' := t.map_mul
      continuous_toFun := hs.subtype_mk _
      continuous_invFun := hp.continuous.comp continuous_subtype_val }
  refine ⟨e, rfl, ?_⟩
  exact hproj

set_option backward.isDefEq.respectTransparency false in
/-- An equivalence of the whole pullback with a connected factor cover
identifies that factor cover with the identity component of the pullback.
The inverse equivalence has its original values in the pullback.

Blueprint: unitary_shimura.imaginary_parameter_group_centralizer
-/
theorem exists_topologicalMulEquiv_connectedComponent_of_connected_equiv
    {W P : Type*} [Group W] [TopologicalSpace W] [ConnectedSpace W]
    [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
    (e : P ≃ₜ* W) :
    let R := Subgroup.connectedComponentOfOne P
    ∃ eR : W ≃ₜ* R, R.subtype.comp eR.toMonoidHom = e.symm.toMonoidHom := by
  intro R
  let : ConnectedSpace P := e.symm.surjective.connectedSpace e.symm.continuous
  have hR (x : W) : e.symm x ∈ R := by
    change e.symm x ∈ connectedComponent (1 : P)
    rw [PreconnectedSpace.connectedComponent_eq_univ]
    exact Set.mem_univ _
  let s := e.symm.toMonoidHom.codRestrict R hR
  let q := e.toMonoidHom.comp R.subtype
  let eR : W ≃ₜ* R :=
    { toFun := s
      invFun := q
      left_inv := fun x ↦ e.apply_symm_apply x
      right_inv := fun x ↦ Subtype.ext (e.symm_apply_apply (x : P))
      map_mul' := s.map_mul
      continuous_toFun := e.symm.continuous.subtype_mk _
      continuous_invFun := e.continuous.comp continuous_subtype_val }
  exact ⟨eR, rfl⟩

end Langlands.RealCoveringGroups
