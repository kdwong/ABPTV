import LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.ChamberCoordinates
import LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.SplitCartan
import LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.RestrictedPerturbation

/-! # The compact summand for a minimal parabolic -/

noncomputable section

open scoped Classical
open RootPairing TauCeti Module LieAlgebra
open Representation (IntertwiningMap)

namespace Langlands.RealCoveringGroups.StandardIntegral

open HarishChandra HarishChandra.Parabolic HarishChandra.Jacquet

attribute [local instance 100] LieRing.ofAssociativeRing

universe w₀ κ γ ε

variable {ι X Y : Type*}
  [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
  {R : RootPairing ι ℝ X Y}
  {b : R.Base} {J : Set ι}
  {K : Type κ} {g : Type γ} {l : Type ε} {H p u : Type*} [Group H] [Group K]
  [LieRing p] [LieAlgebra ℂ p] [LieRing l] [LieAlgebra ℂ l] [LieRing g] [LieAlgebra ℂ g]
  [LieRing u] [LieAlgebra ℂ u]
  {P : HarishChandraPair K g} {Q : HarishChandraPair H l} {e : PairEmbedding Q P}

variable {A : Splitting e p} {a : l} {i : u →ₗ⁅ℂ⁆ g} {N : Set l}

variable (C : CartanChamber.{w₀} b J A a i N)
include C

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable [Fintype ι] [R.IsRootSystem] [R.IsCrystallographic] [R.IsReduced] [R.flip.IsReduced]

variable {I : Type*} [Fintype I] {Z : I → P.group.Lie} {S : SplitCartan P b Z}

attribute [local instance] MinimalWallLevi.grp MinimalWallLevi.ring MinimalWallLevi.alg
  MinimalWallLevi.pr MinimalWallLevi.pa

set_option maxHeartbeats 1900000 in
/-- The complex Iwasawa sum is direct along the compact subalgebra.

Blueprint: unitary_shimura.minimal_complement
-/
theorem CartanChamber.minimal_complement (hA : ∀ y, S.A y = e.b (C.H₀ (y,0)))
    (D : Set g) (hi : Submodule.span ℂ (Set.range i) = Submodule.span ℂ D)
    (roots : ∀ Y ∈ D, ∃ h : ι, ∃ c : ℝ, b.IsPos h ∧ 0 < c ∧
      ∀ x, ⁅S.A x,Y⁆ = ((c * x (R.root h) : ℝ) : ℂ) • Y) :
    IsCompl (Submodule.span ℂ D ⊔ Submodule.span ℂ (Set.range S.A))
      (Submodule.span ℂ (Set.range fun j ↦ P.embedding (Z j))) := by
  constructor
  · by_cases hb : b.support.Nonempty
    case neg =>
      have ht : Submodule.span ℂ D ≤ ⊥ := by
        refine Submodule.span_le.mpr fun V hv ↦ ?_
        obtain ⟨h,_,hh,_⟩ := roots V hv
        have hx (i) (hi : i ∈ b.support) : 0 < (0 : Dual ℝ X) (R.root i) :=
          (hb ⟨i,hi⟩).elim
        exact (lt_irrefl (0 : ℝ) (restricted_strict hx hh)).elim
      have hs : Submodule.span ℂ (Set.range S.A) ≤ ⊥ := by
        refine Submodule.span_le.mpr ?_
        rintro _ ⟨y,rfl⟩
        have hy : y = 0 := b.toWeightBasis.ext fun j ↦ (hb ⟨j,j.property⟩).elim
        rw [hy,map_zero]
        exact Submodule.zero_mem _
      exact disjoint_bot_left.mono_left (sup_le ht hs)
    obtain ⟨j,hj⟩ := hb
    obtain ⟨M⟩ := C.wallLevis ⟨j,hj⟩
    obtain ⟨π,hπ,h₀⟩ := M.split.projection
    let L := (LinearMap.ker (π.comp M.A.r.toLinearMap)).map M.A.j.toLinearMap
    have hL : Submodule.span ℂ D ⊔ Submodule.span ℂ (Set.range S.A) ≤ L := by
      rw [← hi]
      refine sup_le (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
      · rintro _ ⟨U,rfl⟩
        obtain ⟨W,hW,hw⟩ := M.onto U
        refine ⟨W,?_,hW⟩
        change π (M.A.r W) = 0
        rw [hw,map_zero]
      · rintro _ ⟨y,rfl⟩
        refine ⟨M.A.t (M.Y (y,0)),?_,?_⟩
        · change π (M.A.r (M.A.t (M.Y (y,0)))) = 0
          rw [M.A.rt,h₀]
        · exact (M.A.jt _).trans ((M.inclusion _).trans (hA y).symm)
    have hk : Submodule.span ℂ (Set.range fun j ↦ P.embedding (Z j)) ≤
        LinearMap.range P.embedding.toLinearMap := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨j,rfl⟩
      exact ⟨Z j,rfl⟩
    refine Submodule.disjoint_def.mpr fun V hv hv' ↦ ?_
    obtain ⟨W,hw,he⟩ := hL hv
    obtain ⟨U,hU⟩ := hk hv'
    obtain ⟨T,rfl,rfl⟩ := M.A.intersection W U (he.trans hU.symm)
    change π (M.A.r (M.A.t (M.M.embedding T))) = 0 at hw
    rw [M.A.rt,hπ] at hw
    rw [← hU,hw,map_zero,map_zero]
  · apply codisjoint_iff.mpr
    apply top_unique
    intro V _
    obtain ⟨⟨y,z⟩,W,U,h⟩ := C.hb V
    have hs : e.b (C.H₀ (y,z)) = S.A y + Complex.I • S.A z := by
      rw [hA,hA,← C.hZ,← C.hZ,← C.hZ,C.coordinates.2.2.1]
      change C.j ((C.Z (y,0)).val + Complex.I • (C.Z (z,0)).val) = _
      rw [map_add,map_smul]
    rw [h,hs,add_comm (_ + _) (i W)]
    refine Submodule.mem_sup.mpr ⟨_,?_,_,S.span U,rfl⟩
    refine Submodule.mem_sup.mpr ⟨_,?_,_,?_,rfl⟩
    · rw [← hi]
      exact Submodule.subset_span ⟨W,rfl⟩
    exact Submodule.add_mem _ (Submodule.subset_span ⟨y,rfl⟩)
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨z,rfl⟩))

end Langlands.RealCoveringGroups.StandardIntegral
