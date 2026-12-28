import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.CommonEigenform
import LanglandsLean.RepresentationTheory.HarishChandra.Normalization.NormalizeExtension

/-! # Lifting simultaneous weights from a subquotient -/

noncomputable section

open Module

namespace Langlands.HarishChandra.Jacquet

variable {V I : Type*} [AddCommGroup V] [Module ℂ V] (A : I → End ℂ V)
  (hc : ∀ i j v, A i (A j v) = A j (A i v)) (μ : I → ℂ)

include hc

/-- A common left weight is also a common right weight.

Blueprint: harish_chandra.joint_quotient_weight
-/
theorem vector_of_joint_form (U : Submodule ℂ V) [Module.Finite ℂ U]
    (hs : ∀ i, ∀ v ∈ U, A i v ∈ U)
    (f : Dual ℂ V) (hn : ∃ v ∈ U, f v ≠ 0)
    (he : ∀ i, ∀ v ∈ U, f (A i v) = μ i • f v) :
    ∃ v ∈ U, v ≠ 0 ∧ ∀ i, A i v = μ i • v := by
  classical
  let S : Set (Submodule ℂ V) := {W | W ≤ U ∧ (∃ v ∈ W, f v ≠ 0) ∧ ∀ i, ∀ v ∈ W, A i v ∈ W}
  obtain ⟨W,⟨hw,⟨x,hx,h₀⟩,hp⟩,hm⟩ :=
    (measure (fun W : Submodule ℂ V ↦ finrank ℂ W)).wf.has_min S ⟨U,le_rfl,hn,hs⟩
  have : Module.Finite ℂ W := Submodule.finiteDimensional_of_le hw
  obtain ⟨v,hv,hv',hχ⟩ := common_vector A hc W
    ⟨x,hx,fun e ↦ h₀ (e.symm ▸ map_zero f)⟩ hp
  refine ⟨v,hw hv,hv',fun i ↦ ?_⟩
  obtain ⟨c,hc'⟩ := hχ i
  suffices h : μ i = c from h.symm ▸ hc'
  by_contra hne
  let T := A i - c • LinearMap.id
  have ht (u) : T u = A i u - c • u := rfl
  have hT : W.map T ≤ W := by
    rintro _ ⟨w,hw,rfl⟩
    exact W.sub_mem (hp i w hw) (W.smul_mem c hw)
  have hS : W.map T ∈ S := by
    refine ⟨hT.trans hw,⟨_,⟨x,hx,rfl⟩,?_⟩,?_⟩
    · rw [ht,map_sub,he _ _ (hw hx),map_smul,← sub_smul]
      exact smul_ne_zero (sub_ne_zero.mpr hne) h₀
    rintro j _ ⟨w,hw,rfl⟩
    exact ⟨_,hp j w hw,by rw [ht,ht,map_sub,map_smul,hc]⟩
  have hsur := Submodule.eq_of_le_of_finrank_le hT (le_of_not_gt (hm _ hS))
  let T' := T.restrict (Submodule.map_le_iff_le_comap.mp hT)
  have hs' : Function.Surjective T' := by
    intro w
    obtain ⟨a,ha,he⟩ := (show w.val ∈ W.map T from hsur.symm ▸ w.property)
    exact ⟨⟨a,ha⟩,Subtype.ext he⟩
  have hv0 : T' ⟨v,hv⟩ = T' 0 := by
    rw [map_zero]
    exact Subtype.ext (show T v = 0 by rw [ht,hc',sub_self])
  exact hv' (congrArg Subtype.val ((LinearMap.injective_iff_surjective.mpr hs') hv0))

set_option maxHeartbeats 750000 in
/-- A weight on an invariant subspace occurs on the full finite quotient
through which the given form factors.

Blueprint: harish_chandra.joint_quotient_weight
-/
theorem form_of_relative_weight (U L : Submodule ℂ V) [Module.Finite ℂ (V ⧸ L)]
    (hu : ∀ i, U ≤ U.comap (A i)) (hl : ∀ i, L ≤ L.comap (A i))
    (f : Dual ℂ V) (hn : ∃ v ∈ U, f v ≠ 0)
    (he : ∀ i, ∀ v ∈ U, f (A i v) = μ i • f v)
    (hf : ∀ v ∈ U, v ∈ L → f v = 0) :
    ∃ g : Dual ℂ V, g ≠ 0 ∧ (∀ v ∈ L, g v = 0) ∧ ∀ i v, g (A i v) = μ i • g v := by
  let T := fun i ↦ A i - μ i • LinearMap.id
  let W := L.dualAnnihilator ⊓ ⨅ i, (U.map (T i)).dualAnnihilator
  have mem (g : Dual ℂ V) : g ∈ W ↔ (∀ v ∈ L, g v = 0) ∧
      ∀ i, ∀ v ∈ U, g (A i v) = μ i • g v := by
    have ht (i v) : g (T i v) = g (A i v) - μ i • g v := by
      change g (A i v - μ i • v) = _
      rw [map_sub,map_smul]
    rw [show g ∈ W ↔ g ∈ L.dualAnnihilator ∧
        g ∈ ⨅ i, (U.map (T i)).dualAnnihilator from Iff.rfl,
      L.mem_dualAnnihilator,Submodule.mem_iInf]
    refine and_congr_right fun _ ↦ forall_congr' fun i ↦ ?_
    rw [Submodule.mem_dualAnnihilator]
    constructor
    · exact fun h v hv ↦ sub_eq_zero.mp ((ht i v).symm.trans (h _ ⟨v,hv,rfl⟩))
    rintro h _ ⟨v,hv,rfl⟩
    rw [ht,h v hv,sub_self]
  have hfin : Module.Finite ℂ L.dualAnnihilator :=
    Submodule.finite_dualAnnihilator_iff.mpr inferInstance
  have : Module.Finite ℂ W := Submodule.finiteDimensional_of_le
    (show W ≤ L.dualAnnihilator from inf_le_left)
  obtain ⟨g,hg,hg',_⟩ := extend_normalized (S := ⊥) disjoint_bot_right f hf
  have hw : g ∈ W := (mem _).mpr ⟨hg',fun i v hv ↦ by
    rw [hg v hv,hg _ (hu i hv),he _ _ hv]⟩
  have hs (i) (a : Dual ℂ V) (ha : a ∈ W) : (A i).dualMap a ∈ W := by
    obtain ⟨hL,hμ⟩ := (mem a).mp ha
    refine (mem _).mpr ⟨fun v hv ↦ hL _ (hl i hv),fun j v hv ↦ ?_⟩
    change a (A i (A j v)) = μ j • a (A i v)
    rw [hc,hμ j _ (hu i hv)]
  obtain ⟨v,hv,hv'⟩ := hn
  let F : Dual ℂ (Dual ℂ V) := LinearMap.applyₗ v
  obtain ⟨a,ha,ha',hχ⟩ := vector_of_joint_form (fun i ↦ (A i).dualMap)
    (fun i j a ↦ LinearMap.ext fun x ↦ congrArg a (hc j i x)) μ W hs F
    ⟨g,hw,show g v ≠ 0 from (hg v hv).symm ▸ hv'⟩
    (fun i b hb ↦ ((mem b).mp hb).2 i v hv)
  exact ⟨a,ha',((mem a).mp ha).1,fun i v ↦ LinearMap.congr_fun (hχ i) v⟩

end Langlands.HarishChandra.Jacquet
