import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.MinimalWall
import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.LinearWeights
import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.OrdinaryType
import LanglandsLean.RepresentationTheory.HarishChandra.Induction.MinimalFrobenius
import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.ReflectedForm
import LanglandsLean.RepresentationTheory.HarishChandra.Families.TransverseParameters

/-! # Simple reflection of affine ordinary weights on transverse lines -/

noncomputable section

open Langlands.RealCoveringGroups LieAlgebra
open Representation (IntertwiningMap)

namespace Langlands.HarishChandra.Parabolic

open Jacquet

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] PairInduction.additive CompactInduction.additive

variable {K g u I V : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g]
  [LieRing u] [LieAlgebra ℂ u] [AddCommGroup V] [Module ℂ V]
  {P : HarishChandraPair K g} [HasCentralRadical ℂ g] [HasCentralRadical ℂ P.group.Lie]
  {ρ : Representation ℂ K V} {σ : ℂ → g →ₗ⁅ℂ⁆ Module.End ℂ V}
  {i : u →ₗ⁅ℂ⁆ g} {Z : I → g} {s : I → I} {r c b : I → ℂ}

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

set_option maxHeartbeats 3700000 in
/-- At uncountably many points the shifted reflection of a recurring
ordinary weight is again an ordinary weight, provided the slope changes.

Blueprint: harish_chandra.ordinary_reflection
-/
theorem MinimalWall.reflect (F : MinimalWall P i Z r s)
    (h : ∀ z, IsGKModule P ρ (σ z))
    {S : Set V} (hS : S.Countable) (hV : Submodule.span ℂ S = ⊤)
    (hb : ∃ y, b (s y) ≠ b y)
    (hD : ¬{z : ℂ | IsOrdinaryWeight (σ z) i Z (fun y ↦ c y + z * b y)}.Countable) :
    ¬{z : ℂ | IsOrdinaryWeight (σ z) i Z
      (fun y ↦ c (s y) - r (s y) + r y + z * b (s y))}.Countable := by
  classical
  rcases F with @⟨C,grp,m,ring,alg,red,M,compactRed,e,Y,hM,hZ,p,pr,pa,A,q,qr,qa,B,k,
    hk,hi,ho,hi',ht,ht',hr,hr',Ω,ag,mod,ν,L,G,hν,hν₀,htv⟩
  have h₁ (a X) : ∃ W, P.adjoint (e.i a) (i X) = i W := by
    obtain ⟨W,hW,h₀⟩ := ho X
    obtain ⟨U,hU,hu⟩ := A.stable a W
    obtain ⟨T,hT⟩ := hi U (by rw [hu,h₀,map_zero])
    exact ⟨T,by rw [hT,hU,hW]⟩
  have h₂ (a y) : P.adjoint (e.i a) (Z y) = Z y := by
    rw [← hZ,e.equivariant,hM.fixed]
  obtain ⟨a,l,ha,hl⟩ := linear_weights hD
  obtain ⟨x,w,hw,hval⟩ := htv a l (by obtain ⟨y,hy⟩ := hb; exact ⟨y,by rw [hl,hl]; exact hy⟩)
  obtain ⟨n,τ,hτ,hir,hU⟩ := ordinary_type e h hS hV h₁ h₂ (fun z y ↦ c y + z * b y) hD
  obtain ⟨had,d,hd,hs,hy⟩ := hM.trivial_extension hτ
  obtain ⟨γ,hγ⟩ := A.exists_compact_family ν (fun _ ↦ d) (fun _ ↦ hd) hν hν₀
  obtain ⟨δ,hδ⟩ := B.exists_compact_family ν (fun _ ↦ d) (fun _ ↦ hd) hν hν₀
  let κ := (CompactInduction.space P.group e.i τ).toRepresentation
  let R := {z | Nonempty (Representation.Equiv (joint κ (γ z)) (joint κ (δ z)))}
  have hR : IsGenericAlong w R := generic_transverse hw
    (fun _ hw' ↦ G.generic hw' hd had hγ hδ)
  intro hc
  apply hU
  apply ((hR x).union hc).mono
  rintro z ⟨f,hf,hu,he⟩
  refine or_iff_not_imp_left.mpr fun hz ↦ ?_
  obtain ⟨α⟩ : Nonempty (Representation.Equiv (joint κ (γ (x + z • w))) (joint κ (δ (x + z • w)))) :=
    not_not.mp hz
  obtain ⟨T,hT,_⟩ := A.minimal_frobenius hM hi ht (h z) hd hy hγ (x + z • w)
    (hν₀ _) f hf hu (by
      intro y v
      rw [hZ,he,hr,hval,ha,hl])
  let U := α.toIntertwiningMap.comp T
  have hn : U ≠ 0 := by
    intro h0
    apply hT
    refine DFunLike.ext _ _ fun v ↦ α.injective ?_
    change U v = α 0
    rw [h0,map_zero]
    rfl
  have hY (y) : P.adjoint k (e.b (Y y)) = e.b (Y (s y)) := by rw [hZ,hZ,hk]
  have hw' := IsCompactFamily.reflected_form B hδ (h z) hy k s hi' ht' hY (x + z • w) U hn
  have hf' (y) : ν (x + z • w) (Y (s y)) + halfTrace B.r (B.t (Y (s y))) =
      c (s y) - r (s y) + r y + z * b (s y) := by
    have hm := hval z (s y)
    rw [ha,hl] at hm
    rw [hr',eq_sub_of_add_eq hm]
    ring
  simp only [hZ,hf'] at hw'
  exact hw'

end Langlands.HarishChandra.Parabolic
