import LanglandsLean.RepresentationTheory.HarishChandra.Induction.InducingMetric
import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.SplitLeviFixed
import LanglandsLean.RepresentationTheory.HarishChandra.Families.ComplexSplitFamily

/-! # The split family determined by a Cartan chamber -/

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

variable {I : Type*} [Fintype I] {Z : I → P.group.Lie}
  [Fintype ι] [R.IsRootSystem] [R.IsCrystallographic] [R.IsReduced] [R.flip.IsReduced]
  [HasCentralRadical ℂ g] {S : SplitCartan P b Z}
  {N' M' : Set g} {D : Type*} {r : D → H}

variable {q : Type*} [LieRing q] [LieAlgebra ℂ q] {A' : Splitting e q}
  (ho : Opposite A A' a) (B : RestrictedIwasawa S N' M')
  (hs : ∀ y, S.A y = -e.b (C.H₀ (y,0)))
  (hd : ∀ f : Q.group.Coord, (∀ k, Q.group.point (r k) f = 0) → f = 0)
  (hk : ∀ k, ∃ l, S.compact.a l = e.i (r k))

include ho B hs hd hk

set_option maxHeartbeats 1600000 in
/-- The three properties of a real split inducing direction.

Blueprint: unitary_shimura.inducing_family
-/
theorem CartanChamber.inducing_properties :
    (∀ μ (U : l), ⁅C.inducingDirection μ,U⁆ = 0) ∧
    (∀ μ h, Q.adjoint h (C.inducingDirection μ) = C.inducingDirection μ) ∧
    (∀ μ Z, killingForm ℂ g (e.b (C.inducingDirection μ)) (P.embedding Z) = 0) := by
  refine ⟨fun μ U ↦ ?_,fun μ h ↦ ?_,fun μ Z ↦ ?_⟩
  · obtain ⟨y,hy,he⟩ := C.inducing_face μ
    rw [he]
    exact C.central ho.central hy U
  · obtain ⟨y,hy,he⟩ := C.inducing_face μ
    rw [he]
    exact C.fixed ho.fixed ho.central B hs hd hk hy h
  · obtain ⟨y,_,he⟩ := C.inducing_face μ
    have h := S.sub (S.split y)
    rw [hs,Submodule.neg_mem_iff] at h
    rw [he]
    exact S.orthogonal _ h Z

/-- The canonical complex split family for all inducing characters of this Levi.

Blueprint: unitary_shimura.inducing_family
-/
theorem CartanChamber.inducing_family :
    IsSplitFamily e (splitExtension C.inducingDirection) := by
  obtain ⟨hc,hf,hp⟩ := C.inducing_properties ho B hs hd hk
  exact splitExtension_family _ hc hf hp

end Langlands.RealCoveringGroups.StandardIntegral
