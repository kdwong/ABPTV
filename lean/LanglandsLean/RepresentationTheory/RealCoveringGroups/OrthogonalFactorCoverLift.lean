import LanglandsLean.RepresentationTheory.RealCoveringGroups.DoubleCoverDifference

/-! Lifting a definite covering factor through an arbitrary covering homomorphism. -/

noncomputable section

open RealCoveringGroup

namespace Langlands.RealCoveringGroups

variable {A : Type*} [Group A] [TopologicalSpace A]
  {L : Type u} {K : Type v} {E : Type w}
  [Group L] [TopologicalSpace L] [IsTopologicalGroup L]
  [ConnectedSpace L] [LocallyPathConnectedSpace L] [T2Space L]
  [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [T2Space E]

/-- Suppose every connected covering of the base has at most two
elements above the identity. A continuous homomorphism from a connected
double cover of that base lifts through every surjective covering
homomorphism. -/
theorem exists_coverLift_of_doubleCover_of_small_covering_kernels
    (S : AlgebraicDoubleCover A L) (hS : IsCoveringMap (S.proj : L → A))
    (hsmall : ∀ {H : Type (max u w)} [Group H] [TopologicalSpace H]
      [IsTopologicalGroup H] [ConnectedSpace H] [T2Space H]
      (q : H →* A), IsCoveringMap (q : H → A) → Function.Surjective q →
      ∃ z : H, ∀ x : H, q x = 1 → x = 1 ∨ x = z)
    (p : E →* K) (hp : IsCoveringMap (p : E → K)) (hps : Function.Surjective p)
    (f : L →* K) (hf : Continuous f) :
    ∃ s : L →* E, Continuous s ∧ p.comp s = f := by
  let q := (MonoidHom.id L).prodMap p
  have hql : IsLocalHomeomorph (q : L × E → L × K) := by
    apply IsLocalHomeomorph.mk
    intro x
    obtain ⟨e, he, h⟩ := hp.isLocalHomeomorph x.2
    exact ⟨(OpenPartialHomeomorph.refl L).prod e, ⟨trivial, he⟩,
      fun y _ ↦ Prod.ext rfl (congrFun h y.2)⟩
  have hq : IsCoveringMap (q : L × E → L × K) :=
    LieGroups.isCoveringMap_hom_of_isLocalHomeomorph q hql
      (fun x ↦ let ⟨y, hy⟩ := hps x.2; ⟨(x.1, y), Prod.ext rfl hy⟩)
  let D : Subgroup (L × K) := (MonoidHom.prod (MonoidHom.id L) f).range
  let P := D.comap q
  let d : D ≃ₜ L :=
    { toFun := fun x ↦ x.val.1
      invFun := fun x ↦ ⟨(x, f x), ⟨x, rfl⟩⟩
      left_inv := fun x ↦ by
        obtain ⟨y, hy⟩ := x.property
        have he : (y, f y) = x.val := hy
        apply Subtype.ext
        change (x.val.1, f x.val.1) = x.val
        rw [← he]
      right_inv := fun _ ↦ rfl
      continuous_toFun := continuous_fst.comp continuous_subtype_val
      continuous_invFun := (continuous_id.prodMk hf).subtype_mk _ }
  let π : P →* L := (MonoidHom.fst L E).comp P.subtype
  have hπ : IsCoveringMap (π : P → L) :=
    (hq.restrictPreimage (D : Set (L × K))).homeomorph_comp d
  let : LocallyPathConnectedSpace P := DoubleCoverDifference.locallyPathConnectedSpace_of_cover hπ
  let H := Subgroup.connectedComponentOfOne P
  have hH : IsOpen (H : Set P) := isOpen_connectedComponent
  let r := π.comp H.subtype
  have hrl : IsLocalHomeomorph (r : H → L) :=
    hπ.isLocalHomeomorph.comp hH.isOpenEmbedding_subtypeVal.isLocalHomeomorph
  have hro : IsOpen (r.range : Set L) := by
    change IsOpen (Set.range r)
    rw [← Set.image_univ]
    exact hrl.isOpenMap _ isOpen_univ
  have hrall := (show IsClopen (r.range : Set L) from
    ⟨r.range.isClosed_of_isOpen hro, hro⟩).eq_univ ⟨1, r.range.one_mem⟩
  have hrs : Function.Surjective r := fun x ↦
    show x ∈ (r.range : Set L) from hrall.symm ▸ Set.mem_univ x
  let : ConnectedSpace H := isConnected_iff_connectedSpace.mp isConnected_connectedComponent
  let t := S.proj.comp r
  have ht : IsCoveringMap (t : H → _) :=
    LieGroups.isCoveringMap_hom_of_isLocalHomeomorph t (hS.isLocalHomeomorph.comp hrl)
      (S.surjective.comp hrs)
  obtain ⟨z, hker⟩ := hsmall t ht (S.surjective.comp hrs)
  obtain ⟨u, hu⟩ := hrs S.z
  have htu : t u = 1 := by change S.proj (r u) = 1; rw [hu, S.proj_z]
  have hu₁ : u ≠ 1 := fun h ↦ S.z_ne_one (hu.symm.trans ((congrArg r h).trans r.map_one))
  have huz := (hker u htu).resolve_left hu₁
  have hrz : r z = S.z := huz ▸ hu
  have hinj : Function.Injective r := by
    apply r.ker_eq_bot_iff.mp
    apply le_antisymm _ bot_le
    intro x hx
    change r x = 1 at hx
    have htx : t x = 1 := by change S.proj (r x) = 1; rw [hx, map_one]
    rcases hker x htx with h | h
    · exact Subgroup.mem_bot.mpr h
    · exact (S.z_ne_one (hrz.symm.trans ((congrArg r h).symm.trans hx))).elim
  let e := MulEquiv.ofBijective r ⟨hinj, hrs⟩
  let ε : H ≃ₜ L := e.toEquiv.toHomeomorphOfContinuousOpen hrl.continuous hrl.isOpenMap
  let v : H →* E := ((MonoidHom.snd L E).comp P.subtype).comp H.subtype
  have hv : Continuous v := continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)
  let s := v.comp e.symm.toMonoidHom
  refine ⟨s, hv.comp ε.symm.continuous, MonoidHom.ext fun x ↦ ?_⟩
  let y : H := e.symm x
  have hy : r y = x := e.apply_symm_apply x
  change p (v y) = f x
  rw [← hy]
  obtain ⟨a, ha⟩ := y.val.property
  have ha' : (a, f a) = (r y, p (v y)) := ha
  exact (congrArg Prod.snd ha').symm.trans (congrArg f (congrArg Prod.fst ha'))

end Langlands.RealCoveringGroups
