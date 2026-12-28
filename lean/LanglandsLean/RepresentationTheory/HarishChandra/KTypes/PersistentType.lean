import LanglandsLean.RepresentationTheory.HarishChandra.KTypes.Isotypic

/-! # A common compact type for uncountably many quotients -/

noncomputable section

open Langlands.RealCoveringGroups Representation

namespace Langlands.HarishChandra

variable {K V : Type*} [Group K] [AddCommGroup V] [Module ℂ V]
  {G : ComplexAffineGroup K} {ρ : Representation ℂ K V}

local notation "R" => MonoidAlgebra ℂ K

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
set_option maxHeartbeats 880000 in
/-- A countably spanned rational representation has a simple compact
type surviving in uncountably many members of a family of quotients.

Blueprint: harish_chandra.persistent_type
-/
theorem persistent_type (hG : G.IsReductive) (h : G.IsRational ρ)
    {S : Set V} (hS : S.Countable) (hV : Submodule.span ℂ S = ⊤)
    {D : Set ℂ} (hD : ¬D.Countable)
    (U : ℂ → Subrepresentation ρ) (hU : ∀ z ∈ D, U z ≠ ⊤) :
    ∃ (n : ℕ) (τ : Representation ℂ K (Fin n → ℂ)),
      G.IsRational τ ∧ τ.IsIrreducible ∧
      ¬{z ∈ D | ∃ p : ρ.IntertwiningMap τ, p ≠ 0 ∧ ∀ v ∈ U z, p v = 0}.Countable := by
  classical
  let A (v : V) := {z ∈ D | v ∉ U z}
  let W : Subrepresentation ρ :=
    ⟨{ carrier := {v | (A v).Countable}
       zero_mem' := Set.countable_empty.mono fun z hz ↦ (hz.2 (U z).toSubmodule.zero_mem).elim
       add_mem' := fun {v w} hv hw ↦
         ((show (A v).Countable from hv).union hw).mono fun z hz ↦ by
           by_cases h : v ∈ U z
           · exact Or.inr ⟨hz.1,fun hw ↦ hz.2 ((U z).toSubmodule.add_mem h hw)⟩
           exact Or.inl ⟨hz.1,h⟩
       smul_mem' := fun t v hv ↦ (show (A v).Countable from hv).mono fun z (hz : z ∈ A (t • v)) ↦
         show z ∈ A v from ⟨hz.1,fun hv ↦ hz.2 ((U z).toSubmodule.smul_mem t hv)⟩ },
      fun k v hv ↦ (show (A v).Countable from hv).mono fun z (hz : z ∈ A (ρ k v)) ↦
        show z ∈ A v from ⟨hz.1,fun hv ↦ hz.2 ((U z).apply_mem_toSubmodule k hv)⟩⟩
  have : IsSemisimpleModule R ρ.asModule :=
    (isSemisimpleRepresentation_iff_isSemisimpleModule_asModule ρ).mp (h.semisimple hG)
  have hex : ∃ T : Submodule R ρ.asModule, IsSimpleModule R T ∧ ¬ T ≤ W.asSubmodule := by
    by_contra! he
    have hw : (⊤ : Submodule R ρ.asModule) ≤ W.asSubmodule := by
      rw [← IsSemisimpleModule.sSup_simples_eq_top]
      exact sSup_le fun T hT ↦ he T hT
    have hall (v : V) : (A v).Countable :=
      hw (Submodule.mem_top (x := ρ.asModuleEquiv.symm v))
    apply hD
    refine (hS.biUnion (fun v _ ↦ hall v)).mono fun z hz ↦ ?_
    by_contra hn
    have hs : S ⊆ (U z).toSubmodule := fun v hv ↦ Classical.byContradiction fun h' ↦
      hn (Set.mem_biUnion hv (show z ∈ A v from ⟨hz,h'⟩))
    have ht := Submodule.span_le.mpr hs
    rw [hV] at ht
    exact hU z hz (top_unique ht)
  obtain ⟨T,hT,ht⟩ := hex
  obtain ⟨n,τ,hτ,hi,⟨e⟩⟩ := simple_rational_type h T
  refine ⟨n,τ,hτ,hi,fun hc ↦ ht ?_⟩
  intro v hv
  change (A (ρ.asModuleEquiv v)).Countable
  apply hc.mono
  intro z hz
  let N := (U z).asSubmodule
  let j := N.mkQ.comp T.subtype
  have hj : Function.Injective j := by
    refine (LinearMap.injective_or_eq_zero j).resolve_right fun h0 ↦ hz.2 ?_
    have he : N.mkQ v = 0 := LinearMap.congr_fun h0 (⟨v,hv⟩ : T)
    exact (Submodule.Quotient.mk_eq_zero N).mp he
  obtain ⟨p,hp⟩ := IsSemisimpleModule.extension_property j hj e.symm.toLinearMap
  let a := (IntertwiningMap.equivLinearMapAsModule ρ τ).symm (p.comp N.mkQ)
  refine ⟨hz.1,a,fun h0 ↦ ?_,?_⟩
  · have hv' : e.symm ⟨v,hv⟩ = 0 := by
      have he := LinearMap.congr_fun hp (⟨v,hv⟩ : T)
      exact he.symm.trans (show a (ρ.asModuleEquiv v) = 0 by rw [h0]; rfl)
    have hh : v = 0 := congrArg Subtype.val ((map_eq_zero_iff e.symm e.symm.injective).mp hv')
    exact hz.2 (by rw [hh,map_zero]; exact (U z).toSubmodule.zero_mem)
  intro x hx
  change p (N.mkQ (ρ.asModuleEquiv.symm x)) = 0
  rw [show N.mkQ (ρ.asModuleEquiv.symm x) = 0 from (Submodule.Quotient.mk_eq_zero N).mpr hx,
    map_zero]

end Langlands.HarishChandra
