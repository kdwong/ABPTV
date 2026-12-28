import LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.ChamberGradingLine
import LanglandsLean.RepresentationTheory.HarishChandra.StandardModules.ReductiveStandardModules
import LanglandsLean.RepresentationTheory.HarishChandra.Induction.CentralInducingCharacter
import LanglandsLean.RepresentationTheory.HarishChandra.Modules.CentralDecomposition
import LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.RestrictedLong

/-! # The standard module theorem for compatible central splittings -/

noncomputable section

open scoped Classical
open RootPairing TauCeti LieAlgebra
open Representation (IntertwiningMap)

namespace Langlands.RealCoveringGroups.StandardIntegral

open HarishChandra HarishChandra.Parabolic HarishChandra.Jacquet

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] PairInduction.additive CompactInduction.additive

universe κ γ v

variable {K : Type κ} {g : Type γ} {E : Type v} {H l u u' : Type*}
  [LieRing u'] [LieAlgebra ℂ u'] [Module.Finite ℂ u'] [LieModule.IsNilpotent u' u'] [Group H] [Group K]
  [LieRing l] [LieAlgebra ℂ l] [LieRing g] [LieAlgebra ℂ g]
  [LieRing u] [LieAlgebra ℂ u] [Module.Finite ℂ u] [LieModule.IsNilpotent u u]
  [AddCommGroup E] [Module ℂ E]
  {P : HarishChandraPair K g} {Q : HarishChandraPair H l} {e : PairEmbedding Q P}
  [HasCentralRadical ℂ l] [HasCentralRadical ℂ g]
  [HasCentralRadical ℂ P.group.Lie] [HasCentralRadical ℂ Q.group.Lie]
  {τ : Representation ℂ H E}
  {Ω : Type*} [AddCommGroup Ω] [Module ℂ Ω] [Module.Finite ℂ Ω]
  {a : l} {o w : Ω}

variable {ι₀ : Type} {X Y : Type*} [Fintype ι₀]
  [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
  {P₀ : RootPairing ι₀ ℝ X Y} [P₀.IsRootSystem] [P₀.IsCrystallographic] [P₀.IsReduced] [P₀.flip.IsReduced]
  {b : P₀.Base} {R : Set ι₀} [Fintype R] {ξ ρM : X}
variable
  {p : RelativeChamber P₀ R ξ → Type*} [∀ i, LieRing (p i)] [∀ i, LieAlgebra ℂ (p i)]
  (s t : RelativeChamber P₀ R ξ) (A : ∀ i, Splitting e (p i))

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

local notation "V₀" => (CompactInduction.space P.group e.i τ).toSubmodule
local notation "ρ₀" => (CompactInduction.space P.group e.i τ).toRepresentation

universe u₀ w₀ w₁

variable {J₀ : Type} [Fintype J₀] {Z : J₀ → P.group.Lie}
variable {i : u →ₗ⁅ℂ⁆ g} {i' : u' →ₗ⁅ℂ⁆ g} {N M : Set l}

variable {g₁ l₁ : Type*} [LieRing g₁] [LieAlgebra ℂ g₁]
  [LieRing l₁] [LieAlgebra ℂ l₁]
  {P₁ : HarishChandraPair K g₁} {Q₁ : HarishChandraPair H l₁} {e₁ : PairEmbedding Q₁ P₁}
  {r : g₁ →ₗ⁅ℂ⁆ g} {m : l₁ →ₗ⁅ℂ⁆ l}
  {p₁ : RelativeChamber P₀ R ξ → Type*} [∀ i, LieRing (p₁ i)] [∀ i, LieAlgebra ℂ (p₁ i)]

  {u₁ : g →ₗ⁅ℂ⁆ g₁} {n : l →ₗ⁅ℂ⁆ l₁} {d₁ : l₁ →ₗ⁅ℂ⁆ Module.End ℂ E}
  [(joint τ d₁).IsIrreducible] {ν₁ : Ω → LieCharacter ℂ l₁}

local notation "ν₂" => (fun z ↦ (ν₁ z).comp n)

set_option maxHeartbeats 12000000 in
/-- The enlarged Levi representation and the characters are specified before restriction.

Blueprint: unitary_shimura.central_standard_modules
-/
theorem central_standard_modules [Module.Finite ℂ g]
    (B₁ : ∀ i, Splitting e₁ (p₁ i))
    (hr : IsCentralSplitting P₁ P r u₁) (hm₀ : IsCentralSplitting Q₁ Q m n) (hι : e₁.i = e.i)
    (hj : ∀ Y, e₁.b (n Y) = u₁ (e.b Y)) (hj' : ∀ X, r (e₁.b X) = e.b (m X))
    (hpp : ∀ i, ParabolicProjection r m (B₁ i) (A i))
    (hτ₁ : IsGKModule Q₁ τ d₁) (had₁ : Q₁.group.FiniteMultiplicities τ)
    (hν₁ : ∀ z h Z, ν₁ z (Q₁.adjoint h Z) = ν₁ z Z) (hν₁₀ : ∀ z U, ν₁ z (Q₁.embedding U) = 0)
    (ho : Opposite (A s) (A t) a)
    (C : CartanChamber.{w₀} b R (A s) a i N)
    (F : CartanChamber.{w₁} b R (A t) (-a) i' M)
    (hξ : IsParabolicallyPositive P₀ b R (P₀.toLinearMap ξ))
    (hd : ∀ y : Module.Dual ℝ X, (-ν₂ o (C.H₀ (y,0)) + halfTrace (A s).r ((A s).t (C.H₀ (y,0))) -
      C.r (y,0)).re = -y ξ - y ρM)
    (hd' : ∀ y : Module.Dual ℝ X, (ν₂ o (F.H₀ (y,0)) + halfTrace (A t).r ((A t).t (F.H₀ (y,0))) -
      F.r (y,0)).re = -y ξ - y ρM)
    (htPos : HasTemperedExponents P₀ R ρM (fun y ↦ dualLie (hm₀.restrict hτ₁) (C.H₀ (y,0))) (dualLie (hm₀.restrict hτ₁) '' N))
    (htNeg : HasTemperedExponents P₀ R ρM (fun y ↦ (d₁.comp n) (F.H₀ (y,0))) ((d₁.comp n) '' M))
    {negRoots posRoots : Set g} {S : SplitCartan P b Z}
    (B : RestrictedIwasawa S negRoots posRoots) (hS : S.A F.x = -e.b a)
    (hstab : ∀ k, P.adjoint k (e.b a) = e.b a → ∃ h, k = e.i h)
    (hi : Submodule.span ℂ (Set.range i) = Submodule.span ℂ posRoots)
    (hi' : Submodule.span ℂ (Set.range i') = Submodule.span ℂ negRoots)
    (hs : s.val = ∅) (ht : t.val = Finset.univ)
    (j : leviSpace P₀ R → Ω)
    (hw : j ⟨ξ,(mem_leviSpace _ _ _).mpr hξ.2.1⟩ = w)
    (α : ↥(relativeWalls P₀ R ξ) → Module.Dual ℂ Ω)
    (he : ∀ t y, α t (j y) = ((t.val y : ℝ) : ℂ))
    (hslope : ∀ Y, killingForm ℂ g (e.b a) (e.b Y) = ν₂ w Y - ν₂ 0 Y)
    (haff : ∀ Y, ∃ f : Module.Dual ℂ Ω, ∀ z, ν₂ z Y - ν₂ 0 Y = f z)
    (hop : ∀ i, ∃ j c, Opposite (A i) (A j) c)
    (hstage : ∀ (i k : RelativeChamber P₀ R ξ) r, i.val ⊆ k.val → k.val \ i.val = {r} →
      Nonempty (WallStage.{u₀} (A i) (A k) ν₂ (α r))) :
    ∃ (σ : RelativeChamber P₀ R ξ → Ω → g₁ →ₗ⁅ℂ⁆ Module.End ℂ V₀)
      (q : RelativeChamber P₀ R ξ → IntertwiningMap ((ρ₀).comp e₁.i) τ)
      (h : ∀ i, IsCompactFamily P₁ (B₁ i).j (B₁ i).r ν₁ (fun _ ↦ d₁)
        (σ i) (q i)) (D : ∀ i k, Hom ρ₀ (σ i o) ρ₀ (σ k o)),
      IsStandardSystem ρ₀ σ (fun i ↦ i.val) w o D ∧
      (∀ (n : ℕ) (u : ℕ → {g : P₀.weylGroup // ∀ i ∈ R, P₀.weylGroupToPerm g i ∈ b.support})
          (v : ℕ → P₀.weylGroup),
        (u 0).val = 1 → (∀ i < n, (u (i+1)).val = v i * (u i).val) →
        (inversions P₀ b (u n).val).ncard = ∑ i ∈ Finset.range n, (inversions P₀ b (v i)).ncard →
        let F := fun i ↦ weylChambers hξ (u i)
        D (F 0) (F n) = string D F n) ∧
      let T := D s t
      let V := ofActions ((h s).compatible o)
      let O := ofActions ((h t).compatible o)
      T.ker _ _ = V.radical ∧ T.range _ _ = O.socle ∧
      IsGreatest {S : Subrepresentation V.obj.ρ | S ≠ ⊤} (T.ker _ _) ∧
      IsLeast {S : Subrepresentation O.obj.ρ | S ≠ ⊥} (T.range _ _) ∧
      harishChandra P₁ V ∧ harishChandra P₁ V.head ∧ harishChandra P₁ (GK.submodule (X := O) O.socle) ∧
      V.head.obj.ρ.IsIrreducible ∧ O.socle.toRepresentation.IsIrreducible ∧
      (∃! f : Representation.Equiv V.head.obj.ρ O.socle.toRepresentation,
        ∀ v, (f ((GK.projection (X := V) V.radical).hom.hom v)).val = T v) ∧
      (∀ U : Hom ρ₀ (σ s o) ρ₀ (σ t o), ∃! z : ℂ, U = z • T) ∧
      ∀ {Z : Type*} [AddCommGroup Z] [Module ℂ Z]
        (π : Representation ℂ (FreeMonoid (K ⊕ g₁)) Z), π.IsIrreducible →
        ∀ f : IntertwiningMap (joint ρ₀ (σ s o)) π, Function.Surjective f →
          ∃! α : Representation.Equiv π (T.range _ _).toRepresentation,
            ∀ v, (α (f v)).val = T v := by
  obtain ⟨hτ,hIr,had,χ,hχ,hχ₀,hχs,eq⟩ := hm₀.decomposition hτ₁ had₁
  obtain ⟨c,hc,hc₀,hc'⟩ := central_inducing_character hr hj hj' hpp hop χ hχs ν₁
  have hν := fun z ↦ hm₀.restrict_character (ν₁ z) (hν₁ z) (hν₁₀ z)
  obtain ⟨b₀,hm,hn,hF⟩ := B.boundary F.hx hS hi
  have L := C.grading_line S hS hstab (ν := ν₂) w hslope haff
  have hsys := (reductive_standard_modules (ν := ν₂) (o := o) (ρM := ρM) s t A hτ
    ho (fun z ↦ (hν z).1) (fun z ↦ (hν z).2) had C F hξ hd hd' htPos htNeg hm hn hi hi'
    hF hs ht j hw α he L haff hop hstage B₁ hr.toIsPairProjection hm₀.toIsPairProjection hι hpp
    χ hχ hχ₀ ν₁ c hc hc₀ hc').2.2.2.2
  rw [← eq] at hsys
  obtain ⟨σ,q,h,D,hD,hp,hk',hi₀,_,hu,hV,hI,hq⟩ := hsys
  let V := ofActions ((h s).compatible o)
  let O := ofActions ((h t).compatible o)
  have hv : harishChandra P₁ V := ⟨_,_,hV,rfl⟩
  have hh := (O.socle_eq _ hi₀).symm
  have hj : harishChandra P₁ (GK.submodule (X := O) O.socle) := by
    rw [← hh]
    exact hI
  obtain ⟨h₁,h₂,h₃⟩ := V.head_socle O (D s t) hk' hi₀
  exact ⟨σ,q,h,D,hD,hp,(V.radical_eq _ hk').symm,hh,hk',hi₀,hv,V.harish_chandra_head hv,hj,h₁,h₂,h₃,hu,hq⟩

end Langlands.RealCoveringGroups.StandardIntegral
