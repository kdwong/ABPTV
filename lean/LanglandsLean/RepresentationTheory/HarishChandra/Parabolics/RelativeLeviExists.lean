import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.ReductiveCentralizerPair
import LanglandsLean.RepresentationTheory.HarishChandra.Modules.PairFactor
import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.RelativeLevi
import LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.StabilizerVanishing

/-! # Existence of the Levi pair of a relative hyperplane -/

noncomputable section

open Langlands.RealCoveringGroups LieAlgebra Module

namespace Langlands.HarishChandra.Parabolic

open Jacquet

universe w

variable {g : Type w} {V K C m : Type*} [Group K] [Group C] [AddCommGroup V] [Module ℝ V]
  [LieRing g] [LieAlgebra ℂ g] [LieRing m] [LieAlgebra ℂ m]
  {P : HarishChandraPair K g} {M : HarishChandraPair C m}
  {e₀ : PairEmbedding M P} {J : V →ₗ[ℝ] m}
  {I R T : Type*} [Fintype T] {Z : T → P.group.Lie} {r : R → C}
  {γ : I → Dual ℝ V} [HasCentralRadical ℂ g]

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

set_option maxHeartbeats 3400000 in
private theorem relative_levi_kernel
    (h : HasRelativeWeights ((e₀.b.toLinearMap.restrictScalars ℝ).comp J) γ)
    (f : Dual ℝ V) (ha : ∀ v (X : m), ⁅J v,X⁆ = 0)
    (m₀ : CompactRealForm P.group Z)
    (hz : ∀ U, P.embedding U ∈ Submodule.span ℂ (Set.range fun j ↦ P.embedding (Z j)))
    (θ : g ≃ₗ⁅ℂ⁆ g) (hi : Function.Involutive θ)
    (hθ : ∀ X, θ X = X ↔ ∃ U, P.embedding U = X)
    (ht : ∀ v, θ (e₀.b (J v)) = -e₀.b (J v))
    {σ : g →ₗ⋆[ℂ] g} (hb : ∀ X Y, σ ⁅X,Y⁆ = ⁅σ X,σ Y⁆)
    (hr : ∀ v, σ (e₀.b (J v)) = e₀.b (J v))
    (hz' : ∀ j, σ (P.embedding (Z j)) = P.embedding (Z j))
    (hc : ∀ a, (∀ k, (∀ v, f v = 0 → P.adjoint (m₀.a k) (e₀.b (J v)) = e₀.b (J v)) →
      P.group.point (m₀.a k) a = 0) → e₀.pull a = 0) :
    ∃ L : RelativeLevi.{w} e₀ J f, ∀ a, L.j.pull a = 0 ↔
      ∀ k, (∀ v, f v = 0 → P.adjoint (m₀.a k) (e₀.b (J v)) = e₀.b (J v)) →
        P.group.point (m₀.a k) a = 0 := by
  let D := (e₀.b.toLinearMap.restrictScalars ℝ).comp J
  let A : Set V := {v | f v = 0}
  let S : Set g := D '' A
  obtain ⟨H,grp,Q,j,hred,hcomp,hj,hcap,hfix,hker⟩ :=
    h.reductive_centralizer_pair A m₀ hz θ hi hθ ht hb hr hz'
  have he (a) : j.pull a = 0 ↔ ∀ k,
      (∀ v, f v = 0 → P.adjoint (m₀.a k) (e₀.b (J v)) = e₀.b (J v)) →
        P.group.point (m₀.a k) a = 0 := by
    rw [hker]
    refine forall_congr' fun k ↦ imp_congr ?_ Iff.rfl
    constructor
    · exact fun h v hv ↦ h _ ⟨v,hv,rfl⟩
    rintro h _ ⟨v,hv,rfl⟩
    exact h v hv
  have hk' (a) (ha : j.pull a = 0) : e₀.pull a = 0 := hc a ((he a).mp ha)
  have hl (X : m) : ∃ Y, j.b Y = e₀.b X := by
    refine ⟨⟨e₀.b X,?_⟩,by rw [hj];rfl⟩
    rw [mem_lieCentralizer]
    rintro _ ⟨v,_,rfl⟩
    change ⁅e₀.b (J v),e₀.b X⁆ = 0
    rw [← e₀.b.map_lie,ha,map_zero]
  obtain ⟨n,hg,hb'⟩ := j.factor e₀ hk' hl
  refine ⟨{
    H := H
    l := lieCentralizer S
    Q := Q
    j := j
    n := n
    group := hg
    inclusion := hb'
    centralizer := ?_
    compact := hcap
    fixed := ?_
  },he⟩
  · intro X
    rw [hj]
    constructor
    · intro hX
      refine ⟨⟨X,?_⟩,rfl⟩
      rw [mem_lieCentralizer]
      rintro _ ⟨v,hv,rfl⟩
      exact hX v hv
    · rintro ⟨Y,rfl⟩ v hv
      exact (mem_lieCentralizer S Y.val).mp Y.property (D v) ⟨v,hv,rfl⟩
  · intro k v hv
    apply j.faithful
    rw [← j.equivariant,← hb']
    exact hfix k (D v) ⟨v,hv,rfl⟩

set_option maxHeartbeats 3400000 in
/-- Real split weights and density give the wall centralizer together with both embeddings.

Blueprint: harish_chandra.relative_levi_exists
-/
theorem exists_relative_levi
    (h : HasRelativeWeights ((e₀.b.toLinearMap.restrictScalars ℝ).comp J) γ)
    (f : Dual ℝ V) (ha : ∀ v (X : m), ⁅J v,X⁆ = 0) (hf : ∀ v k, M.adjoint k (J v) = J v)
    (m₀ : CompactRealForm P.group Z)
    (hz : ∀ U, P.embedding U ∈ Submodule.span ℂ (Set.range fun j ↦ P.embedding (Z j)))
    (θ : g ≃ₗ⁅ℂ⁆ g) (hi : Function.Involutive θ)
    (hθ : ∀ X, θ X = X ↔ ∃ U, P.embedding U = X)
    (ht : ∀ v, θ (e₀.b (J v)) = -e₀.b (J v))
    {σ : g →ₗ⋆[ℂ] g} (hb : ∀ X Y, σ ⁅X,Y⁆ = ⁅σ X,σ Y⁆)
    (hr : ∀ v, σ (e₀.b (J v)) = e₀.b (J v))
    (hz' : ∀ j, σ (P.embedding (Z j)) = P.embedding (Z j))
    (hd : ∀ a : M.group.Coord, (∀ k, M.group.point (r k) a = 0) → a = 0)
    (hk : ∀ k, ∃ l, m₀.a l = e₀.i (r k)) : Nonempty (RelativeLevi.{w} e₀ J f) := by
  suffices hc : ∀ a, (∀ k, (∀ v, f v = 0 → P.adjoint (m₀.a k) (e₀.b (J v)) = e₀.b (J v)) →
      P.group.point (m₀.a k) a = 0) → e₀.pull a = 0 by
    exact ⟨(relative_levi_kernel h f ha m₀ hz θ hi hθ ht hb hr hz' hc).choose⟩
  intro a h'
  apply hd
  intro k
  obtain ⟨l,hl⟩ := hk k
  rw [e₀.point,← hl]
  exact h' l (fun v _ ↦ by rw [hl,e₀.equivariant,hf])

set_option maxHeartbeats 3400000 in
/-- If the compact orbits are real, the compact Levi is the full algebraic stabilizer.

Blueprint: harish_chandra.relative_levi_stabilizer
-/
theorem relative_levi_stabilizer
    (h : HasRelativeWeights ((e₀.b.toLinearMap.restrictScalars ℝ).comp J) γ)
    (f : Dual ℝ V) (ha : ∀ v (X : m), ⁅J v,X⁆ = 0) (hf : ∀ v k, M.adjoint k (J v) = J v)
    (m₀ : CompactRealForm P.group Z)
    (hz : ∀ U, P.embedding U ∈ Submodule.span ℂ (Set.range fun j ↦ P.embedding (Z j)))
    (θ : g ≃ₗ⁅ℂ⁆ g) (hi : Function.Involutive θ)
    (hθ : ∀ X, θ X = X ↔ ∃ U, P.embedding U = X)
    (ht : ∀ v, θ (e₀.b (J v)) = -e₀.b (J v))
    {σ : g →ₗ⋆[ℂ] g} (hb : ∀ X Y, σ ⁅X,Y⁆ = ⁅σ X,σ Y⁆)
    (had : ∀ v k, σ (P.adjoint (m₀.a k)⁻¹ (e₀.b (J v))) = P.adjoint (m₀.a k)⁻¹ (e₀.b (J v)))
    (hz' : ∀ j, σ (P.embedding (Z j)) = P.embedding (Z j)) :
    ∃ L : RelativeLevi.{w} e₀ J f, ∀ k,
      (∀ v, f v = 0 → P.adjoint k (e₀.b (J v)) = e₀.b (J v)) → k ∈ Set.range L.j.i := by
  have hv (a) (h' : ∀ k, (∀ v, f v = 0 → P.adjoint (m₀.a k) (e₀.b (J v)) = e₀.b (J v)) →
      P.group.point (m₀.a k) a = 0) (k)
      (hk : ∀ v, f v = 0 → P.adjoint k (e₀.b (J v)) = e₀.b (J v)) :
      P.group.point k a = 0 := by
    refine m₀.stabilizer_vanishing P.rational ((fun v ↦ e₀.b (J v)) '' {v | f v = 0})
      (σ := σ) ?_ a ?_ k ?_
    · rintro _ ⟨v,_,rfl⟩
      exact had v
    · intro l hl
      exact h' l (fun v h₀ ↦ hl _ ⟨v,h₀,rfl⟩)
    rintro _ ⟨v,h₀,rfl⟩
    exact hk v h₀
  have hr (v) : σ (e₀.b (J v)) = e₀.b (J v) := by simpa using had v 1
  obtain ⟨L,hL⟩ := relative_levi_kernel h f ha m₀ hz θ hi hθ ht hb hr hz' (by
    intro a h'
    apply M.group.separates
    intro k
    rw [map_zero,e₀.point]
    exact hv a h' _ (fun v _ ↦ by rw [e₀.equivariant,hf]))
  refine ⟨L,fun k hk ↦ (L.j.toGroup.mem_range _).mpr fun a ha ↦ ?_⟩
  exact hv a ((hL a).mp ha) k hk

end Langlands.HarishChandra.Parabolic
