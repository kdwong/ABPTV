import LanglandsLean.RepresentationTheory.RealCoveringGroups.CentralDoubleCover
import LieGroups.CoveringGroup
import Mathlib.Topology.Homotopy.Lifting

/-! # Extending a compact double cover along a pointed deformation retraction -/

noncomputable section

open RealCoveringGroup unitInterval LieGroups

namespace Langlands.RealCoveringGroups

universe u v

variable {G : Type u} {L : Type v}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [Group L] [TopologicalSpace L] [IsTopologicalGroup L] [PathConnectedSpace L] [T2Space L]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2200000 in
/-- A connected central double cover of a subgroup extends across a
deformation retraction fixing the identity. The extension restricts
to the original topological group cover of the subgroup. -/
theorem exists_doubleCover_of_compact_retract
    (K : Subgroup G) (D : AlgebraicDoubleCover K L) (hD : IsCoveringMap (D.proj : L → K))
    (r : C(G, K)) (hr : ∀ k : K, r k.val = k)
    (H : C(unitInterval × G, G))
    (h₀ : ∀ x, H (0, x) = (r x).val)
    (h₁ : ∀ x, H (1, x) = x) (hI : ∀ t, H (t, 1) = 1) :
    ∃ (E : Type (max u v)) (gE : Group E) (tE : TopologicalSpace E),
      letI := gE
      letI := tE
      ∃ (_ : IsTopologicalGroup E) (_ : PathConnectedSpace E) (_ : T2Space E)
        (C : AlgebraicDoubleCover G E),
        IsCoveringMap (C.proj : E → G) ∧
        ∃ i : L ≃ₜ* C.preimage K,
          (∀ l, C.proj (i l).val = (D.proj l).val) ∧ (i D.z).val = C.z := by
  let P := {x : G × L // r x.1 = D.proj x.2}
  let p (x : P) := x.val.1
  let a (l : L) : P := ⟨((D.proj l).val, l), hr _⟩
  have ha : Continuous a :=
    ((continuous_subtype_val.comp hD.continuous).prodMk continuous_id).subtype_mk _
  let e : P := a 1
  have hep : p e = 1 := congrArg Subtype.val D.proj.map_one
  have hps : Function.Surjective p := by
    intro x
    obtain ⟨l, hl⟩ := D.surjective (r x)
    exact ⟨⟨(x, l), hl.symm⟩, rfl⟩
  have hp : IsCoveringMap p := by
    let f : G × L →* G × K := (MonoidHom.id G).prodMap D.proj
    have hf : IsLocalHomeomorph f := by
      apply IsLocalHomeomorph.mk
      intro x
      obtain ⟨q, hq, hEq⟩ := hD.isLocalHomeomorph x.2
      exact ⟨(OpenPartialHomeomorph.refl G).prod q, ⟨Set.mem_univ _, hq⟩,
        fun y _ ↦ Prod.ext rfl (congrFun hEq y.2)⟩
    have hfs : Function.Surjective f := fun x ↦ by
      obtain ⟨l, hl⟩ := D.surjective x.2
      exact ⟨(x.1, l), Prod.ext rfl hl⟩
    let s : Set (G × K) := {x | r x.1 = x.2}
    let g : s ≃ₜ G :=
      { toFun := fun x ↦ x.val.1
        invFun := fun x ↦ ⟨(x, r x), rfl⟩
        left_inv := fun x ↦ Subtype.ext (Prod.ext rfl x.property)
        right_inv := fun _ ↦ rfl
        continuous_toFun := continuous_fst.comp continuous_subtype_val
        continuous_invFun := (continuous_id.prodMk r.continuous).subtype_mk _ }
    exact ((isCoveringMap_hom_of_isLocalHomeomorph f hf hfs).restrictPreimage s).homeomorph_comp g
  have hjoin (x : P) : Joined e x := by
    let c : Path (p x) (r (p x)).val :=
      { toFun := fun t ↦ H (σ t, p x)
        continuous_toFun := H.continuous.comp (continuous_symm.prodMk continuous_const)
        source' := by simp [h₁]
        target' := by simp [h₀] }
    let d := hp.liftPath c x c.source
    let y := d 1
    have hy : p y = (r (p x)).val :=
      (congrFun (hp.liftPath_lifts c x c.source) 1).trans c.target
    have hya : y = a y.val.2 := by
      apply Subtype.ext
      apply Prod.ext
      · have heq : r (p y) = r (p x) := by rw [hy, hr]
        change p y = (D.proj y.val.2).val
        rw [← y.property, heq]
        exact hy
      · rfl
    have hxy : Joined x y := ⟨⟨d, hp.liftPath_zero c x c.source, rfl⟩⟩
    have hel : Joined (1 : L) y.val.2 := ⟨PathConnectedSpace.somePath 1 y.val.2⟩
    have hey : Joined e y := hya ▸ hel.map ha
    exact hey.trans hxy.symm
  letI : PathConnectedSpace P := ⟨⟨e⟩, fun x y ↦ (hjoin x).symm.trans (hjoin y)⟩
  let M : C(unitInterval × (P × P), G) :=
    ⟨fun x ↦ H (x.1, p x.2.1) * H (x.1, p x.2.2), by
      exact (H.continuous.comp (continuous_fst.prodMk
        (hp.continuous.comp (continuous_fst.comp continuous_snd)))).mul
        (H.continuous.comp (continuous_fst.prodMk
          (hp.continuous.comp (continuous_snd.comp continuous_snd))))⟩
  let M₀ : C(P × P, P) :=
    ⟨fun x ↦ a (x.1.val.2 * x.2.val.2), ha.comp
      (((continuous_snd.comp continuous_subtype_val).comp continuous_fst).mul
        ((continuous_snd.comp continuous_subtype_val).comp continuous_snd))⟩
  have hm₀ (x : P × P) : M (0, x) = p (M₀ x) := by
    change H (0, p x.1) * H (0, p x.2) = (D.proj (x.1.val.2 * x.2.val.2)).val
    rw [h₀, h₀, map_mul]
    exact congrArg₂ (· * ·) (congrArg Subtype.val x.1.property) (congrArg Subtype.val x.2.property)
  let m (x y : P) := hp.liftHomotopy M M₀ hm₀ (1, (x, y))
  have hm : Continuous (fun x : P × P ↦ m x.1 x.2) :=
    (hp.liftHomotopy M M₀ hm₀).continuous.comp (continuous_const.prodMk continuous_id)
  have hmp (x y : P) : p (m x y) = p x * p y := by
    exact (congrFun (hp.liftHomotopy_lifts M M₀ hm₀) (1, (x, y))).trans (by simp [M, h₁])
  have hmee : m e e = e := by
    let F := hp.liftHomotopy M M₀ hm₀
    let Fₑ (t : unitInterval) := F (t, (e,e))
    have hF : Continuous Fₑ := F.continuous.comp
      (continuous_id.prodMk (continuous_const (y := (e,e))))
    have hpF : p ∘ Fₑ = p ∘ fun _ ↦ e := by
      funext t
      change p (F (t, (e,e))) = p e
      have h : p (F (t, (e,e))) = M (t, (e,e)) :=
        congrFun (hp.liftHomotopy_lifts M M₀ hm₀) (t, (e,e))
      rw [h]
      change H (t, p e) * H (t, p e) = p e
      rw [hep, hI, mul_one]
    have he₀ : Fₑ 0 = e := by
      change (hp.liftHomotopy M M₀ hm₀) (0, (e,e)) = e
      rw [hp.liftHomotopy_zero M M₀ hm₀]
      change a ((1 : L) * 1) = a 1
      rw [one_mul]
    have h := hp.eq_of_comp_eq hF (continuous_const (y := e)) hpF 0 he₀
    exact congrFun h 1
  let B : C(unitInterval × P, G) :=
    ⟨fun x ↦ (H (x.1, p x.2))⁻¹,
      (H.continuous.comp (continuous_fst.prodMk (hp.continuous.comp continuous_snd))).inv⟩
  let B₀ : C(P, P) :=
    ⟨fun x ↦ a (x.val.2⁻¹), ha.comp (continuous_snd.comp continuous_subtype_val).inv⟩
  have hb₀ (x : P) : B (0, x) = p (B₀ x) := by
    change (H (0, p x))⁻¹ = (D.proj (x.val.2⁻¹)).val
    rw [h₀, map_inv]
    exact congrArg (fun k : K ↦ (k⁻¹ : K).val) x.property
  let b (x : P) := hp.liftHomotopy B B₀ hb₀ (1, x)
  have hb : Continuous b :=
    (hp.liftHomotopy B B₀ hb₀).continuous.comp (continuous_const.prodMk continuous_id)
  have hbp (x : P) : p (b x) = (p x)⁻¹ := by
    exact (congrFun (hp.liftHomotopy_lifts B B₀ hb₀) (1, x)).trans (by simp [B, h₁])
  have hbe : b e = e := by
    let F := hp.liftHomotopy B B₀ hb₀
    let Fₑ (t : unitInterval) := F (t, e)
    have hF : Continuous Fₑ := F.continuous.comp
      (continuous_id.prodMk (continuous_const (y := e)))
    have hpF : p ∘ Fₑ = p ∘ fun _ ↦ e := by
      funext t
      change p (F (t, e)) = p e
      have h : p (F (t, e)) = B (t, e) :=
        congrFun (hp.liftHomotopy_lifts B B₀ hb₀) (t,e)
      rw [h]
      change (H (t, p e))⁻¹ = p e
      rw [hep, hI, inv_one]
    have he₀ : Fₑ 0 = e := by
      change (hp.liftHomotopy B B₀ hb₀) (0, e) = e
      rw [hp.liftHomotopy_zero B B₀ hb₀]
      change a (1 : L)⁻¹ = a 1
      rw [inv_one]
    have h := hp.eq_of_comp_eq hF (continuous_const (y := e)) hpF 0 he₀
    exact congrFun h 1
  have hm_assoc (x y z : P) : m (m x y) z = m x (m y z) := by
    let F (t : P × P × P) := m (m t.1 t.2.1) t.2.2
    let F' (t : P × P × P) := m t.1 (m t.2.1 t.2.2)
    have hF : Continuous F := hm.comp ((hm.comp
      (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
      (continuous_snd.comp continuous_snd))
    have hF' : Continuous F' := hm.comp (continuous_fst.prodMk (hm.comp continuous_snd))
    have h := hp.eq_of_comp_eq hF hF' (funext fun t ↦ by simp [F, F', hmp, mul_assoc])
      (e, e, e) (by simp [F, F', hmee])
    exact congrFun h (x, y, z)
  have h_one (x : P) : m e x = x := by
    have h := hp.eq_of_comp_eq (hm.comp (continuous_const.prodMk continuous_id))
      continuous_id (funext fun y ↦ by
        change p (m e y) = p y
        rw [hmp, hep, one_mul]) e hmee
    exact congrFun h x
  have h_inv (x : P) : m (b x) x = e := by
    have h := hp.eq_of_comp_eq (hm.comp (hb.prodMk continuous_id)) (continuous_const (y := e))
      (funext fun y ↦ by
        change p (m (b y) y) = p e
        rw [hmp, hbp, inv_mul_cancel, hep]) e (by
        change m (b e) e = e
        rw [hbe, hmee])
    exact congrFun h x
  letI : Mul P := ⟨m⟩
  letI : Inv P := ⟨b⟩
  letI : One P := ⟨e⟩
  letI groupP : Group P := Group.ofLeftAxioms hm_assoc h_one h_inv
  letI : IsTopologicalGroup P := { continuous_mul := hm, continuous_inv := hb }
  let π : P →* G := { toFun := p, map_one' := hep, map_mul' := hmp }
  have hamul (l l' : L) : a (l * l') = a l * a l' := by
    have heq := hp.eq_of_comp_eq (ha.comp continuous_mul) (hm.comp
      ((ha.comp continuous_fst).prodMk (ha.comp continuous_snd)))
      (funext fun g : L × L ↦ by simp [p, a, hmp, map_mul]) (1, 1)
      (by simpa [e, hmee] using (congrArg a (one_mul (1 : L))))
    exact congrFun heq (l, l')
  let z := a D.z
  have hz : π z = 1 := congrArg Subtype.val D.proj_z
  let C : AlgebraicDoubleCover G P :=
    { proj := π
      z := z
      z_ne_one := fun h ↦ D.z_ne_one (congrArg (fun x : P ↦ x.val.2) h)
      z_mul_z := (hamul D.z D.z).symm.trans (congrArg a D.z_mul_z)
      z_central := fun x ↦ (Subgroup.mem_center_iff.mp
        (ker_le_center_of_isCoveringMap π hp hz) x).symm
      surjective := hps
      kernel_iff := by
        intro x
        constructor
        · intro hx
          have hl : D.proj x.val.2 = 1 := by
            have h := x.property
            change r (π x) = _ at h
            rw [hx] at h
            exact h.symm.trans (hr (1 : K))
          have hx' : x = a x.val.2 := Subtype.ext (Prod.ext
            (hx.trans (congrArg Subtype.val hl).symm) rfl)
          rcases (D.kernel_iff _).mp hl with h | h
          · exact Or.inl (hx'.trans (congrArg a h))
          · exact Or.inr (hx'.trans (congrArg a h))
        · rintro (rfl | rfl)
          · exact hep
          · exact hz }
  let j : L →* P := { toFun := a, map_one' := rfl, map_mul' := hamul }
  let i : L →* C.preimage K := j.codRestrict _ fun l ↦ (D.proj l).property
  have hib : Function.Bijective i := by
    constructor
    · intro l l' h
      exact congrArg (fun x : C.preimage K ↦ x.val.val.2) h
    · intro x
      let k : K := ⟨x.val.val.1, x.property⟩
      have hx : r x.val.val.1 = k := hr k
      refine ⟨x.val.val.2, Subtype.ext (Subtype.ext (Prod.ext ?_ rfl))⟩
      exact congrArg Subtype.val (x.val.property.symm.trans hx)
  let i₀ := MulEquiv.ofBijective i hib
  have hInv : (fun x : C.preimage K ↦ i₀.symm x) = fun x ↦ x.val.val.2 := by
    funext x
    exact congrArg (fun y : C.preimage K ↦ y.val.val.2) (i₀.apply_symm_apply x)
  let i₁ : L ≃ₜ* C.preimage K :=
    { toMulEquiv := i₀
      continuous_toFun := ha.subtype_mk _
      continuous_invFun := by
        change Continuous (fun x : C.preimage K ↦ i₀.symm x)
        rw [hInv]
        exact continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val) }
  exact ⟨P, groupP, inferInstance, inferInstance, inferInstance, inferInstance, C, hp,
    i₁, fun _ ↦ rfl, rfl⟩

end Langlands.RealCoveringGroups
