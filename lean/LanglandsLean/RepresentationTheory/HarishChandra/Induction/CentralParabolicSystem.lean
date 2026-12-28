import LanglandsLean.RepresentationTheory.HarishChandra.Families.CentralParameterFamily
import LanglandsLean.RepresentationTheory.HarishChandra.Families.CentralFamily
import LanglandsLean.RepresentationTheory.HarishChandra.Modules.CentralGeneration
import LanglandsLean.RepresentationTheory.HarishChandra.StandardModules.CentralImage

/-! # Normalized inductions under a split central extension -/

noncomputable section

open Langlands.RealCoveringGroups LieAlgebra Module
open Representation (IntertwiningMap)

namespace Langlands.HarishChandra.Parabolic

attribute [local instance 100] LieRing.ofAssociativeRing

variable {H K l l₁ g g₁ : Type*} [Group H] [Group K]
  [LieRing l] [LieAlgebra ℂ l] [LieRing l₁] [LieAlgebra ℂ l₁]
  [LieRing g] [LieAlgebra ℂ g] [LieRing g₁] [LieAlgebra ℂ g₁]
  {P : HarishChandraPair K g} {Q : HarishChandraPair H l} {e : PairEmbedding Q P}
  {P₁ : HarishChandraPair K g₁} {Q₁ : HarishChandraPair H l₁} {e₁ : PairEmbedding Q₁ P₁}
  {r : g₁ →ₗ⁅ℂ⁆ g} {s : l₁ →ₗ⁅ℂ⁆ l} {j : g →ₗ⁅ℂ⁆ g₁} {n : l →ₗ⁅ℂ⁆ l₁}
  {ι Ω : Type*} {u v : ι → Type*}
  [∀ i, LieRing (u i)] [∀ i, LieAlgebra ℂ (u i)]
  [∀ i, LieRing (v i)] [∀ i, LieAlgebra ℂ (v i)]
  {A : ∀ i, Splitting e (u i)} {B : ∀ i, Splitting e₁ (v i)}

variable {V E F : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup E] [Module ℂ E]
  [AddCommGroup Ω] [Module ℂ Ω]
  {ρ : Representation ℂ K V} {τ : Representation ℂ H E}
  {σ : ι → Ω → g →ₗ⁅ℂ⁆ End ℂ V} {d : l →ₗ⁅ℂ⁆ End ℂ E}
  {d₁ : l₁ →ₗ⁅ℂ⁆ End ℂ E} {ev : IntertwiningMap (ρ.comp e.i) τ}
  {μ : Ω → LieCharacter ℂ l} {o w : Ω} {C : ι → Finset F}
  {D : ∀ i k, Hom ρ (σ i o) ρ (σ k o)}

set_option maxHeartbeats 2800000 in
/-- A fixed central twist preserves the rational family and the two extreme
submodules. The compact evaluation is the original evaluation in each chamber.

Blueprint: harish_chandra.central_parabolic_system
-/
theorem central_parabolic_system (hr : IsCentralSplitting P₁ P r j)
    (hι : e₁.i = e.i)
    (he : ∀ Y, e₁.b (n Y) = j (e.b Y)) (he' : ∀ X, r (e₁.b X) = e.b (s X))
    (hp : ∀ i, ParabolicProjection r s (B i) (A i))
    (hop : ∀ i, ∃ k a, Opposite (A i) (A k) a)
    (χ : LieCharacter ℂ l₁) (hs : ∀ X, χ (n X) = 0) (hd : d₁ = centralAction s χ d)
    (ν₁ : LieCharacter ℂ l₁) (hμ : μ o = ν₁.comp n)
    (h : ∀ i, IsCompactFamily P (A i).j (A i).r μ (fun _ ↦ d) (σ i) ev)
    (hD : IsStandardSystem ρ σ C w o D)
    (hC : ∀ i, IsHarishChandraModule P ρ (σ i o)) (a b : ι)
    (hK : IsGreatest {U : Subrepresentation (joint ρ (σ a o)) | U ≠ ⊤} ((D a b).ker _ _))
    (hR : IsLeast {U : Subrepresentation (joint ρ (σ b o)) | U ≠ ⊥} ((D a b).range _ _))
    (hu : ∀ T : Hom ρ (σ a o) ρ (σ b o), ∃! z : ℂ, T = z • (D a b)) :
    ∃ η : Ω → LieCharacter ℂ l₁, η o = ν₁ ∧
      (∀ z Y, η z Y = ν₁ Y + μ z (s Y) - ν₁ (n (s Y))) ∧
      ∃ (π : ι → Ω → g₁ →ₗ⁅ℂ⁆ End ℂ V)
        (q : ι → IntertwiningMap (ρ.comp e₁.i) τ)
        (_f : ∀ i, IsCompactFamily P₁ (B i).j (B i).r η (fun _ ↦ d₁) (π i) (q i))
        (T : ∀ i k, Hom ρ (π i o) ρ (π k o)),
        (∀ i v, q i v = ev v) ∧ (∀ i k v, T i k v = D i k v) ∧
        IsStandardSystem ρ π C w o T ∧
        (∀ i, IsHarishChandraModule P₁ ρ (π i o)) ∧
        IsGreatest {U : Subrepresentation (joint ρ (π a o)) | U ≠ ⊤} ((T a b).ker _ _) ∧
        IsLeast {U : Subrepresentation (joint ρ (π b o)) | U ≠ ⊥} ((T a b).range _ _) ∧
        ∀ U : Hom ρ (π a o) ρ (π b o), ∃! z : ℂ, U = z • (T a b) := by
  obtain ⟨η,hη,hz,c,hc,h₀,hec⟩ := central_parameter_family hr he he' hp hop χ hs ν₁ hμ
  choose q hq h₁ using fun i ↦ (h i).central hr.toIsPairProjection hι (hp i) χ η
    (fun _ ↦ c) (fun _ ↦ hc) (fun _ ↦ h₀) (hec i)
  rw [← hd] at h₁
  refine ⟨η,hη,hz,_,q,h₁,fun i k ↦ centralHom r c (D i k),
    hq,fun _ _ _ ↦ rfl,hD.central hr.onto (fun _ ↦ c),?_,
    central_greatest hr.onto c (D a b) hK,central_least hr.onto c (D a b) hR,
    fun U ↦ central_line hr.onto (D a b) U (hu _)⟩
  intro i
  refine ⟨(h₁ i).compatible o,?_,(central_generation_iff hr.onto c _).mpr (hC i).2.2⟩
  rw [hr.group]
  exact (hC i).2.1

end Langlands.HarishChandra.Parabolic
