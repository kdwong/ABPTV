import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.MinimalWallLevi
import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.MinimalWall
import LanglandsLean.RepresentationTheory.HarishChandra.Families.MinimalTransverse
import LanglandsLean.RepresentationTheory.HarishChandra.Induction.WallLeviStage
import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.HalfTraceChange

/-! # The character identities of a simple restricted reflection -/

noncomputable section

open Langlands.RealCoveringGroups LieAlgebra

namespace Langlands.HarishChandra.Parabolic

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K g u I : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g]
  [LieRing u] [LieAlgebra ℂ u]

universe v

variable {P : HarishChandraPair K g} {i : u →ₗ⁅ℂ⁆ g}
  {Z : I → g} {r : I → ℂ} {s : I → I}

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
set_option maxHeartbeats 2700000 in
/-- Split geometry gives the complete character and trace hypotheses at a simple wall.

Blueprint: harish_chandra.minimal_wall_construction
-/
theorem MinimalWallLevi.minimal_wall [HasCentralRadical ℂ g]
    (F : MinimalWallLevi.{v} P i Z r s) (hd : ∀ y, Z y ∈ derivedSeries ℂ g 1) :
    Nonempty (MinimalWall.{v} P i Z r s) := by
  rcases F with @⟨C,grp,m,ring,alg,red,M,cred,e,Y,hY,he,p,pr,pa,A,q,qr,qa,B,k,hk,
    hn,ho,u',ht,hu,hg,hc,hr,α,W,hw⟩
  have hp (y U) : killingForm ℂ g (e.b (Y y)) (P.embedding U) = 0 := by rw [he,hc]
  have h := minimal_split_family hY hp
  have hsep := minimal_split_separation A hY hp (fun y ↦ by rw [he]; exact hd y) hg
  have hν : ∀ a X, (0 : LieCharacter ℂ m) (M.adjoint a X) =
      (0 : LieCharacter ℂ m) X := fun _ _ ↦ rfl
  have hz : ∀ U, (0 : LieCharacter ℂ m) (M.embedding U) = 0 := fun _ ↦ rfl
  obtain ⟨H⟩ := W.stage h 0 hν hz
  have h₀ (X : p) (hX : A.r X = 0) : halfTrace A.r X = 0 := by
    obtain ⟨y,hy⟩ := hg
    obtain ⟨T,hT⟩ := hy X hX
    rw [← hT,lieCharacter_apply_lie]
  have h₁ := halfTrace_change B.r A.r u' hu
  refine ⟨⟨C,m,M,e,Y,hY,he,p,A,q,B,k,hk,hn,ho,?_,h₀,?_,hr,?_,
    ↥(Submodule.span ℂ (Set.range Y)),gradingTwist h 0,α,H,
    gradingTwist_fixed h 0 hν,gradingTwist_compact h 0 hz,
    minimal_transverse W hw h he hk hr hsep⟩⟩
  · intro U
    obtain ⟨X,hX,hX'⟩ := ho U
    exact ⟨u' X,by rw [ht,hX],(hu X).mpr hX'⟩
  · intro T
    obtain ⟨X,rfl⟩ := u'.surjective T
    intro hX
    exact (h₁ X).trans (h₀ X ((hu X).mp hX))
  intro y
  have hh : B.t (Y (s y)) = u' (A.t (Y y)) := by
    apply B.injective
    rw [B.jt,ht,A.jt,he,he,hk]
  rw [hh,h₁,hr]

end Langlands.HarishChandra.Parabolic
