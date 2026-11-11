import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Connected.Basic
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Connected.PathConnected

/-!
# One-parameter subgroups centralizing maximal connected abelian subgroups

Home node: unitary_shimura.maximal_connected_abelian_one_parameter.
Maximality is stated using the original connected abelian subgroups.
The proof uses their ordinary product with the real one-parameter group.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Langlands.RealCoveringGroups

/-- A continuous one-parameter subgroup centralizing a maximal connected
abelian subgroup lies in that same original subgroup.

Blueprint: unitary_shimura.maximal_connected_abelian_one_parameter
-/
theorem oneParameter_mem_of_maximal_connected_abelian
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (T : Subgroup G) (hconn : IsConnected (T : Set G))
    (hab : ∀ x ∈ T, ∀ y ∈ T, Commute x y)
    (hmax : ∀ S : Subgroup G, T ≤ S → IsConnected (S : Set G) →
      (∀ x ∈ S, ∀ y ∈ S, Commute x y) → S = T)
    (γ : ℝ → G) (hγ : Continuous γ) (h0 : γ 0 = 1)
    (hadd : ∀ s t, γ (s + t) = γ s * γ t)
    (hcomm : ∀ x ∈ T, ∀ t, Commute x (γ t)) : ∀ t, γ t ∈ T := by
  let r : Multiplicative ℝ →* G :=
    { toFun := fun t ↦ γ t.toAdd
      map_one' := h0
      map_mul' := fun s t ↦ hadd s.toAdd t.toAdd }
  let F : T × Multiplicative ℝ →* G :=
    { toFun := fun u ↦ (u.1 : G) * r u.2
      map_one' := by change (1 : G) * r 1 = 1; rw [map_one, one_mul]
      map_mul' := fun u v ↦ by
        change ((u.1 : G) * (v.1 : G)) * r (u.2 * v.2) =
          ((u.1 : G) * r u.2) * ((v.1 : G) * r v.2)
        rw [map_mul]
        exact (hcomm (v.1 : G) v.1.property u.2.toAdd).mul_mul_mul_comm _ _ }
  let g (u : T × ℝ) := (u.1 : G) * γ u.2
  have hrange : Set.range g = (F.range : Set G) := by
    ext x
    constructor
    · rintro ⟨u, rfl⟩
      exact ⟨(u.1, Multiplicative.ofAdd u.2), rfl⟩
    · rintro ⟨u, rfl⟩
      exact ⟨(u.1, u.2.toAdd), rfl⟩
  let : ConnectedSpace T := isConnected_iff_connectedSpace.mp hconn
  have hFconn : IsConnected (F.range : Set G) := hrange ▸
    isConnected_range ((continuous_subtype_val.comp continuous_fst).mul
      (hγ.comp continuous_snd))
  have hFab : ∀ x ∈ F.range, ∀ y ∈ F.range, Commute x y := by
    rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩
    change Commute ((u.1 : G) * γ u.2.toAdd) ((v.1 : G) * γ v.2.toAdd)
    have hr : Commute (γ u.2.toAdd) (γ v.2.toAdd) := by
      change γ u.2.toAdd * γ v.2.toAdd = γ v.2.toAdd * γ u.2.toAdd
      rw [← hadd, ← hadd, add_comm]
    exact ((hab _ u.1.property _ v.1.property).mul_right
      (hcomm _ u.1.property _)).mul_left
        ((hcomm _ v.1.property _).symm.mul_right hr)
  have hTF : T ≤ F.range := by
    intro x hx
    refine ⟨(⟨x, hx⟩, 1), ?_⟩
    change x * r 1 = x
    rw [map_one, mul_one]
  have heq := hmax F.range hTF hFconn hFab
  intro t
  rw [← heq]
  refine ⟨(1, Multiplicative.ofAdd t), ?_⟩
  change (1 : G) * γ t = γ t
  exact one_mul _

/-- Maximality among closed connected abelian subgroups gives the same
one-parameter containment, using the ordinary topological closure.

Blueprint: unitary_shimura.maximal_connected_abelian_one_parameter
-/
theorem oneParameter_mem_of_maximal_closed_connected_abelian
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    (T : Subgroup G) (hconn : IsConnected (T : Set G))
    (hab : ∀ x ∈ T, ∀ y ∈ T, Commute x y)
    (hmax : ∀ S : Subgroup G, T ≤ S → IsClosed (S : Set G) →
      IsConnected (S : Set G) → (∀ x ∈ S, ∀ y ∈ S, Commute x y) → S = T)
    (γ : ℝ → G) (hγ : Continuous γ) (h0 : γ 0 = 1)
    (hadd : ∀ s t, γ (s + t) = γ s * γ t)
    (hcomm : ∀ x ∈ T, ∀ t, Commute x (γ t)) : ∀ t, γ t ∈ T := by
  apply oneParameter_mem_of_maximal_connected_abelian T hconn hab ?_ γ hγ h0 hadd hcomm
  intro S hTS hSconn hSab
  have hSab' : ∀ x y : S, x * y = y * x := by
    intro x y
    exact Subtype.ext (hSab _ x.property _ y.property).eq
  let : CommGroup S.topologicalClosure := S.commGroupTopologicalClosure hSab'
  have hclosedab : ∀ x ∈ S.topologicalClosure, ∀ y ∈ S.topologicalClosure, Commute x y := by
    intro x hx y hy
    exact congrArg Subtype.val (mul_comm (⟨x, hx⟩ : S.topologicalClosure) ⟨y, hy⟩)
  have heq := hmax S.topologicalClosure (hTS.trans S.le_topologicalClosure)
    S.isClosed_topologicalClosure hSconn.closure hclosedab
  exact le_antisymm (S.le_topologicalClosure.trans heq.le) hTS

end Langlands.RealCoveringGroups
