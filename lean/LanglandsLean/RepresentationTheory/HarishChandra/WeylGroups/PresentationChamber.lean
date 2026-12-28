import LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.MinimalWallFamily
import LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.PresentationReflections
import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.MinimalPositiveSpace
import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.MinimalRelativeWeights
import LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.ChamberRegular

/-! # The initial minimal chamber from the Cartan and Iwasawa decompositions -/

noncomputable section

open scoped Classical
open RootPairing TauCeti Module LieAlgebra
open Representation (IntertwiningMap)

namespace Langlands.RealCoveringGroups.StandardIntegral

open HarishChandra HarishChandra.Parabolic HarishChandra.Jacquet

attribute [local instance 100] LieRing.ofAssociativeRing

universe κ γ ε

variable {ι X Y : Type*}
  [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
  {R : RootPairing ι ℝ X Y}
  {b : R.Base} {J : Set ι}
  {K : Type κ} {g : Type γ} {l : Type ε} {H p u : Type*} [Group H] [Group K]
  [LieRing p] [LieAlgebra ℂ p] [LieRing l] [LieAlgebra ℂ l] [LieRing g] [LieAlgebra ℂ g]
  [LieRing u] [LieAlgebra ℂ u]
  {P : HarishChandraPair K g} {Q : HarishChandraPair H l} {e : PairEmbedding Q P}

variable {A : Splitting e p} {a : l} {i : u →ₗ⁅ℂ⁆ g} {N : Set l}

variable (C : CartanPresentation b J A a i N)
include C

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable [Fintype ι] [R.IsRootSystem] [R.IsCrystallographic] [R.IsReduced] [R.flip.IsReduced]

variable {T : Type*} [Fintype T] {Z : T → P.group.Lie} [HasCentralRadical ℂ g]

set_option maxHeartbeats 6900000 in
/-- Supply the common half trace and all simple walls without changing the presentation.

Blueprint: unitary_shimura.presentation_chamber
-/
theorem CartanPresentation.chamber
    (hc : ∃ δ : Dual ℝ X, (∀ j ∈ b.support, 0 < δ (R.root j)) ∧
      ∀ V ∈ Set.range i, V ≠ 0 → ∀ z : ℂ, ⁅e.b (C.H₀ (δ,0)),V⁆ = z • V → 0 < z.re)
    (m₀ : CompactRealForm P.group Z)
    (hz : ∀ U, P.embedding U ∈ Submodule.span ℂ (Set.range fun j ↦ P.embedding (Z j)))
    (θ : g ≃ₗ⁅ℂ⁆ g) (hi : Function.Involutive θ)
    (hK : ∀ U, θ (P.embedding U) = P.embedding U)
    (ht : ∀ v, θ (e.b (C.H₀ (v,0))) = -e.b (C.H₀ (v,0)))
    {σ : g →ₗ⋆[ℂ] g} (hσ : Function.Involutive σ) (hb : ∀ X Y, σ ⁅X,Y⁆ = ⁅σ X,σ Y⁆)
    (had : ∀ v k, σ (P.adjoint (m₀.a k)⁻¹ (e.b (C.H₀ (v,0)))) =
      P.adjoint (m₀.a k)⁻¹ (e.b (C.H₀ (v,0))))
    (hz' : ∀ j, σ (P.embedding (Z j)) = P.embedding (Z j)) :
    ∃ F : CartanChamber.{γ} b J A a i N, F.toCartanPresentation = C := by
  obtain ⟨L,hL,ha⟩ := C.split_coordinates
  let D := -L
  have hD (x) : D x = e.b (C.H₀ (x,0)) := by
    change -L x = _
    rw [hL,neg_neg]
  have hθ (x) : θ (D x) = -D x := by rw [hD,ht]
  have hR (v k) : σ (P.adjoint (m₀.a k)⁻¹ (D v)) = P.adjoint (m₀.a k)⁻¹ (D v) :=
    by rw [hD,had]
  have hab (x y) : ⁅D x,D y⁆ = 0 := by
    change ⁅-L x,-L y⁆ = 0
    rw [neg_lie,lie_neg,neg_neg]
    exact ha _ (Submodule.subset_span ⟨x,rfl⟩) _ (Submodule.subset_span ⟨y,rfl⟩)
  have hd (x) : D x ∈ derivedSeries ℂ g 1 := by
    rw [hD,← C.hZ]
    exact Osborne.semisimple_image C.j _
  obtain ⟨hf,_,hreg⟩ := C.chamber_regular L hL ha θ hK ht hc
  have he (X) : θ X = X ↔ ∃ U, P.embedding U = X := by
    refine ⟨hf X,?_⟩
    rintro ⟨U,rfl⟩
    exact hK U
  obtain ⟨δ,hδ,_⟩ := id hc
  have hs (Y) (hy : ∀ v, ⁅D v,Y⁆ = 0) (hY : θ Y = -Y) :
      Y ∈ Submodule.span ℂ (Set.range D) := by
    have hl : Submodule.span ℂ (Set.range L) ≤ Submodule.span ℂ (Set.range D) := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨x,rfl⟩
      have hm : -L x ∈ Submodule.span ℂ (Set.range D) := Submodule.subset_span ⟨x,rfl⟩
      simpa using Submodule.neg_mem _ hm
    apply hl
    apply hreg δ hδ Y hY
    have h := hy δ
    change ⁅-L δ,Y⁆ = 0 at h
    rw [neg_lie,neg_eq_zero] at h
    rw [← lie_skew,h,neg_zero]
  let f := fun i : {j // b.IsPos j} ↦ Dual.eval ℝ X (R.root i.val)
  let r := fun j : b.support ↦ (⟨j.val,b.isPos_of_mem_support j.property⟩ : {t // b.IsPos t})
  let s := fun (j : b.support) (v : Dual ℝ X) ↦
    v.comp (R.weylGroupRootRep (RootPairing.weylGroup.ofIdx R j))
  have hp (x : Dual ℝ X) (hx : ∀ k, 0 < f k x) :
      LinearMap.range i.toLinearMap = positivePart (D x) := by
    rw [hD]
    exact C.minimal_positive_space θ hK ht hc
      (fun j hj ↦ hx ⟨j,b.isPos_of_mem_support hj⟩)
  have hm (j : b.support) : ∃ V : g, V ≠ 0 ∧ ∃ c : ℝ, c ≠ 0 ∧
      ∀ v, ⁅D v,V⁆ = ((c * f (r j) v : ℝ) : ℂ) • V := by
    obtain ⟨V,hV,hw⟩ := C.simple_root_space j
    exact ⟨V,hV,1,one_ne_zero,fun v ↦ by rw [hD,hw,one_mul];rfl⟩
  have hsign (j : b.support) (x) (hx : ∀ k, 0 < f k x) :
      f (r j) (s j x) = -f (r j) x ∧ ∀ i, i ≠ r j → 0 < f i (s j x) := by
    obtain ⟨h₀,h₁⟩ := (simple_reflection_coordinates j).2 x (fun i hi ↦ hx ⟨i,hi⟩)
    exact ⟨h₀,fun i hi ↦ h₁ i i.property (fun hh ↦ hi (Subtype.ext hh))⟩
  have hk (j) : ∃ k, ∀ v, P.adjoint k (D v) = D (s j v) := by
    obtain ⟨k,hk⟩ := C.simple j
    refine ⟨k,fun v ↦ ?_⟩
    rw [hD,hD,hk]
    simp only [splitPull,LinearMap.zero_comp,s]
  obtain ⟨ρ,hρ⟩ := minimal_wall_family (C.minimal_relative_weights D hD θ hθ hδ)
    δ (fun i ↦ restricted_strict hδ i.property) hab hd hp m₀ hz θ hi he hθ hs hσ hb hR hz'
    r s hm (fun j ↦ (simple_reflection_coordinates j).1) hsign hk
  have eq : (fun z : Dual ℝ X × Dual ℝ X ↦ D z.1 + Complex.I • D z.2) =
      (fun z ↦ e.b (C.H₀ z)) := by
    funext ⟨v,w⟩
    exact (by rw [hD,hD,← C.complex_coordinates])
  rw [eq] at hρ
  exact ⟨⟨C,ρ,hρ⟩,rfl⟩

end Langlands.RealCoveringGroups.StandardIntegral
