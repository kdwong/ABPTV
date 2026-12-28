import LanglandsLean.RepresentationTheory.HarishChandra.Families.WallFamily
import LanglandsLean.RepresentationTheory.HarishChandra.CompactPicture.CompactInducedMap
import LanglandsLean.RepresentationTheory.HarishChandra.Normalization.GalleryValue
import LanglandsLean.RepresentationTheory.HarishChandra.CompactPicture.RegularEvaluation
import LanglandsLean.RepresentationTheory.HarishChandra.Normalization.SimpleParameter

/-! # Retaining one wall coordinate through outer induction -/

noncomputable section

open Langlands.RealCoveringGroups LieAlgebra Module
open Representation (IntertwiningMap)

namespace Langlands.HarishChandra.Parabolic

attribute [local instance 100] LieRing.ofAssociativeRing

variable {Ω H K p l g V E : Type*} [Group H] [Group K]
  [LieRing p] [LieAlgebra ℂ p] [LieRing l] [LieAlgebra ℂ l] [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup E] [Module ℂ E]
  {P : HarishChandraPair K g} {Q : HarishChandraPair H l} {e : PairEmbedding Q P}
  {A : Splitting e p} {ν : Ω → LieCharacter ℂ l}
  {ρ : Representation ℂ K V} {η : Representation ℂ H E}
  {d b : ℂ → l →ₗ⁅ℂ⁆ End ℂ E} {σ δ : Ω → g →ₗ⁅ℂ⁆ End ℂ V}
  {r q : IntertwiningMap (ρ.comp e.i) η}

  [AddCommGroup Ω] [Module ℂ Ω] {ι : Type*} {α : ι → Dual ℂ Ω} {w x : Ω}

local notation "𝓛" => Algebra.adjoin ℂ (Set.range (fun b : Dual ℂ ℂ ↦ (b : ℂ → ℂ)))

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1800000 in
/-- Lifting a one-parameter inner family to the common outer space
does not introduce any dependence on the outer character.

Blueprint: harish_chandra.induced_wall_family
-/
theorem induced_wall_family_at (i : ι) (hw : α i w = 1)
    (h : IsCompactFamily P A.j A.r ν (d ∘ α i) σ r)
    (k : IsCompactFamily P A.j A.r ν (b ∘ α i) δ q)
    (ha : P.group.FiniteMultiplicities ρ) (hd : IsGKModule Q η (d (α i x)))
    (hs : {z | ¬(joint η (d z)).IsIrreducible}.Countable)
    {T : Hom η (d (α i x)) η (b (α i x))} (hn : T ≠ 0)
    (ht : IsLineSpecialization (α i x) d b T) :
    ∃ U : Hom ρ (σ x) ρ (δ x), U ≠ 0 ∧ IsGalleryValue α w x {i} σ δ U ∧ ∀ v, q (U v) = T (r v) := by
  obtain ⟨D,F,hD,hx,hF,hf,hi,hl⟩ := ht.wall_family_at hn hs
  have hr := (h.compatible x).1
  choose B hB using fun t ↦ lift_of_sections e.i q k.separates k.full hr ((F t).comp r)
  have he (t v) : q (B t v) = F t (r v) := hB t v
  have lie (z) (hz : α i z ∈ insert (α i x) D) :=
    compact_induced_lie h k z (F (α i z)) (B (α i z)) (he _) (hl _ hz)
  let U : Hom ρ (σ x) ρ (δ x) := mkHom (B (α i x)).toLinearMap
    ((B (α i x)).isIntertwining _ _) (lie x (Set.mem_insert _ _))
  have hreg : HasOperatorValue 𝓛 D (α i x) B (B (α i x)) := by
    refine regular_of_evaluation P.reductive hr ha q.toLinearMap k.separates B (B (α i x))
      (fun v f ↦ ?_)
    change HasRegularValue 𝓛 D (α i x) (fun t ↦ f (q (B t v))) (f (q (B (α i x) v)))
    simp only [he]
    exact hF _ _
  have hn' : B (α i x) ≠ 0 := by
    intro hz
    apply hf
    refine DFunLike.ext _ _ fun u ↦ ?_
    obtain ⟨v,rfl⟩ := compact_induced_onto h x hd u
    change F (α i x) (r v) = 0
    rw [← he,hz]
    exact map_zero q
  have hb (t) (ht : t ∈ D) : Function.Bijective (B t) := by
    apply bijective_of_injective_compact P.reductive hr ha
    intro v u hu
    apply sub_eq_zero.mp
    refine h.separates _ fun a ↦ hi t ht ?_
    rw [← he,(B t).isIntertwining,map_sub,hu,sub_self,map_zero,map_zero,map_zero]
  refine ⟨U,fun h₀ ↦ hn' (DFunLike.ext _ _ fun v ↦ DFunLike.congr_fun h₀ v),
    ⟨_,IsWallProduct.single i B D hD hreg hn' hb,fun _ ↦ rfl,
      (generic_coordinate hw hD).mono fun z hz ↦ lie z (Set.mem_insert_of_mem _ hz)⟩,fun v ↦ ?_⟩
  change q (B (α i x) v) = T (r v)
  rw [he,hx]
  rfl

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1800000 in
/-- Existence of a gallery value on the full induced module.

Blueprint: harish_chandra.induced_wall_family
-/
theorem induced_wall_family (i : ι) (hw : α i w = 1)
    (h : IsCompactFamily P A.j A.r ν (d ∘ α i) σ r)
    (k : IsCompactFamily P A.j A.r ν (b ∘ α i) δ q)
    (ha : P.group.FiniteMultiplicities ρ) (hd : IsGKModule Q η (d (α i x)))
    (hs : {z | ¬(joint η (d z)).IsIrreducible}.Countable)
    {T : Hom η (d (α i x)) η (b (α i x))} (hn : T ≠ 0)
    (ht : IsLineSpecialization (α i x) d b T) :
    ∃ U : Hom ρ (σ x) ρ (δ x), IsGalleryValue α w x {i} σ δ U := by
  obtain ⟨U,_,hU,_⟩ := induced_wall_family_at i hw h k ha hd hs hn ht
  exact ⟨U,hU⟩

end Langlands.HarishChandra.Parabolic
