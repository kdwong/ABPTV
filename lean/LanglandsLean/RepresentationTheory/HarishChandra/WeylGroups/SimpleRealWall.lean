import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.RelativeLeviExists
import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.ExistGradedOpposite
import LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.WallFromCentralizer

/-! # One simple crossing from a compact reflection -/

noncomputable section

open scoped Classical
open Module LieAlgebra

namespace Langlands.RealCoveringGroups.StandardIntegral

open HarishChandra HarishChandra.Parabolic HarishChandra.Jacquet

universe w

variable {g : Type w} {V K C m : Type*} [Group K] [Group C] [AddCommGroup V] [Module ℝ V]
  [LieRing g] [LieAlgebra ℂ g] [LieRing m] [LieAlgebra ℂ m]
  {P : HarishChandraPair K g} {M : HarishChandraPair C m}
  {e₀ : PairEmbedding M P} {J : V →ₗ[ℝ] m}
variable {p q : Type*} [LieRing p] [LieAlgebra ℂ p] [LieRing q] [LieAlgebra ℂ q]
  {A : Splitting e₀ p} {B : Splitting e₀ q} {x y : V}
variable {I : Type*} {γ : I → Dual ℝ V} {r : I}
  {T : Type*} [Fintype T] {Z : T → P.group.Lie}

attribute [local instance] WallLevi.grp WallLevi.ring WallLevi.alg

set_option quotPrecheck false
local notation "D₀" => ((e₀.b.toLinearMap.restrictScalars ℝ).comp J)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

set_option maxHeartbeats 5300000 in
/-- A reflection fixing the wall belongs to the compact image of the constructed wall Levi.

Blueprint: unitary_shimura.simple_real_wall
-/
theorem simple_real_wall [HasCentralRadical ℂ g] [HasCentralRadical ℂ m]
    (h : HasRelativeWeights D₀ γ)
    (ha : ∀ v (X : m), ⁅J v,X⁆ = 0) (hf : ∀ v k, M.adjoint k (J v) = J v)
    (m₀ : CompactRealForm P.group Z)
    (hz : ∀ U, P.embedding U ∈ Submodule.span ℂ (Set.range fun j ↦ P.embedding (Z j)))
    (θ : g ≃ₗ⁅ℂ⁆ g) (hi : Function.Involutive θ)
    (hθ : ∀ X, θ X = X ↔ ∃ U, P.embedding U = X)
    (ht : ∀ v, θ (e₀.b (J v)) = -e₀.b (J v))
    {σ : g →ₗ⋆[ℂ] g} (hσ : Function.Involutive σ) (hb : ∀ X Y, σ ⁅X,Y⁆ = ⁅σ X,σ Y⁆)
    (had : ∀ v k, σ (P.adjoint (m₀.a k)⁻¹ (e₀.b (J v))) = P.adjoint (m₀.a k)⁻¹ (e₀.b (J v)))
    (hz' : ∀ j, σ (P.embedding (Z j)) = P.embedding (Z j))
    (hsp : ∀ X ∈ center ℂ m, θ (e₀.b X) = -e₀.b X → ∃ v w, X = J v + Complex.I • J w)
    (hcap : ∀ X U, e₀.b X = P.embedding U → ∃ Z, e₀.di Z = U)
    (hreg : ∀ v, (∀ i, γ i v ≠ 0) → ∀ X, ⁅e₀.b (J v),X⁆ = 0 → ∃ Y, e₀.b Y = X)
    (hst : ∀ k, P.adjoint k (e₀.b (J x)) = e₀.b (J x) → ∃ h, k = e₀.i h)
    (hn : ∃ X : g, X ≠ 0 ∧ ∃ c : ℝ, c ≠ 0 ∧
      ∀ v, ⁅e₀.b (J v),X⁆ = ((c * γ r v : ℝ) : ℂ) • X)
    (hx : ∀ i, 0 < γ i x) (hy : γ r y = -γ r x) (hp : ∀ i, i ≠ r → 0 < γ i y)
    (hA : A.IsGradedBy (J x)) (hB : B.IsGradedBy (J y))
    (k : K) (hk : ∀ v, γ r v = 0 → P.adjoint k (e₀.b (J v)) = e₀.b (J v)) :
    ∃ W : WallLevi.{w} A B (splitExtension J) (complexWall (γ r)), k ∈ Set.range W.e.i := by
  let o := (γ r x)⁻¹ • x
  have ho (i) : 0 < γ i o := by
    unfold o
    rw [map_smul,smul_eq_mul]
    exact mul_pos (inv_pos.mpr (hx r)) (hx i)
  have hor : γ r o = 1 := by
    unfold o
    rw [map_smul,smul_eq_mul,inv_mul_cancel₀ (hx r).ne']
  have hs (l) (hl : P.adjoint l (e₀.b (J o)) = e₀.b (J o)) : ∃ h, l = e₀.i h := by
    unfold o at hl
    rw [map_smul,← Complex.coe_smul,map_smul,map_smul] at hl
    apply hst
    rw [← sub_eq_zero,← smul_sub] at hl
    exact sub_eq_zero.mp ((smul_eq_zero.mp hl).resolve_left
      (Complex.ofReal_ne_zero.mpr (inv_ne_zero (hx r).ne')))
  obtain ⟨_,_,_,_,_,_,hop⟩ := exists_graded_opposite e₀ (hf o) (ha o)
    (hreg o fun i ↦ (ho i).ne') (h.real_spectrum o) hcap θ hi hθ (ht o)
  obtain ⟨L,hL⟩ := relative_levi_stabilizer h (γ r) ha hf m₀ hz θ hi hθ ht hb had hz'
  have hface (i) (hi : i ≠ r) :
      0 < γ i x * γ i (x+y) ∧ 0 < γ i y * γ i (x+y) := by
    have he : 0 < γ i (x+y) := by rw [map_add];exact add_pos (hx i) (hp i hi)
    exact ⟨mul_pos (hx i) he,mul_pos (hp i hi) he⟩
  obtain ⟨W,hw⟩ := wall_at_face (x := x) (y := y) (z := x+y) L h hf ha θ hi hθ ht hσ hb
    (fun v ↦ by simpa using had v 1) hsp hop hs hor hn (hx r)
    (by rw [hy];exact neg_neg_of_pos (hx r)) (by rw [map_add,hy,add_neg_cancel]) hface hA hB
  exact ⟨W,by rw [hw];exact hL k hk⟩

end Langlands.RealCoveringGroups.StandardIntegral
