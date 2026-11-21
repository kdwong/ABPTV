import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.Analysis.Complex.Basic

/-! # Eigenspaces of an involution exchanging two disjoint subspaces

The eigenspace in the sum of two disjoint subspaces exchanged by
an involution is the graph of the restriction of the involution,
scaled by the prescribed eigenvalue. The construction commutes
with maps preserving the two subspaces and the involution.
-/

noncomputable section

open Module LinearMap

namespace Langlands.RealCoveringGroups

variable {W : Type*} [AddCommGroup W] [Module ℂ W]
  (F : Module.End ℂ W) (U V : Submodule ℂ W)

/-- An involution exchanges two subspaces isomorphically if it
carries each subspace into the other. -/
def involutiveSubmoduleEquiv (hF : Function.Involutive F)
    (hU : ∀ x ∈ U, F x ∈ V) (hV : ∀ x ∈ V, F x ∈ U) :
    ↥U ≃ₗ[ℂ] ↥V where
  toFun := fun x ↦ ⟨F x.val, hU x.val x.property⟩
  invFun := fun y ↦ ⟨F y.val, hV y.val y.property⟩
  left_inv := fun x ↦ Subtype.ext (hF x.val)
  right_inv := fun y ↦ Subtype.ext (hF y.val)
  map_add' := fun x y ↦ Subtype.ext (map_add F x.val y.val)
  map_smul' := fun c x ↦ Subtype.ext (map_smul F c x.val)

/-- The graph map into the prescribed eigenspace in a sum of
two subspaces exchanged by the involution. -/
def involutiveGraphMap (hF : Function.Involutive F) (hU : ∀ x ∈ U, F x ∈ V)
    (ε : ℂ) (hε : ε * ε = 1) :
    ↥U →ₗ[ℂ] ↥((U ⊔ V) ⊓ F.eigenspace ε) :=
  (U.subtype + ε • (F.comp U.subtype)).codRestrict _ (fun x ↦ by
    rw [Submodule.mem_inf, Module.End.mem_eigenspace_iff]
    change (x.val + ε • F x.val ∈ U ⊔ V) ∧
      F (x.val + ε • F x.val) = ε • (x.val + ε • F x.val)
    constructor
    · exact Submodule.add_mem _
        ((le_sup_left : U ≤ U ⊔ V) x.property)
        ((le_sup_right : V ≤ U ⊔ V) (V.smul_mem ε (hU x.val x.property)))
    · rw [map_add, map_smul, hF x.val, smul_add, smul_smul, hε, one_smul]
      exact add_comm (F x.val) (ε • x.val))

private theorem involutiveGraphMap_injective (hF : Function.Involutive F)
    (hU : ∀ x ∈ U, F x ∈ V) (hd : Disjoint U V) (ε : ℂ) (hε : ε * ε = 1) :
    Function.Injective (involutiveGraphMap F U V hF hU ε hε) := by
  intro x y h
  have he : x.val + ε • F x.val = y.val + ε • F y.val := congrArg Subtype.val h
  have hh : x.val - y.val = ε • F y.val - ε • F x.val := by
    apply (sub_eq_sub_iff_add_eq_add).mpr
    simpa only [add_comm] using he
  apply Subtype.ext
  apply sub_eq_zero.mp
  apply (Submodule.disjoint_def.mp hd) (x.val - y.val)
  · exact U.sub_mem x.property y.property
  · rw [hh]
    exact V.sub_mem (V.smul_mem ε (hU y.val y.property)) (V.smul_mem ε (hU x.val x.property))

private theorem involutiveGraphMap_surjective (hF : Function.Involutive F)
    (hU : ∀ x ∈ U, F x ∈ V) (hV : ∀ x ∈ V, F x ∈ U)
    (hd : Disjoint U V) (ε : ℂ) (hε : ε * ε = 1) :
    Function.Surjective (involutiveGraphMap F U V hF hU ε hε) := by
  intro y
  have hy := y.property
  rw [Submodule.mem_inf, Module.End.mem_eigenspace_iff] at hy
  obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp hy.1
  have h : F u + F v = ε • u + ε • v := by
    simpa only [← huv, map_add, smul_add] using hy.2
  have he : F u - ε • v = ε • u - F v := (sub_eq_sub_iff_add_eq_add).mpr h
  have hz : F u - ε • v = 0 := by
    apply (Submodule.disjoint_def.mp hd.symm) (F u - ε • v)
    · exact V.sub_mem (hU u hu) (V.smul_mem ε hv)
    · rw [he]
      exact U.sub_mem (U.smul_mem ε hu) (hV v hv)
  refine ⟨⟨u, hu⟩, Subtype.ext ?_⟩
  change u + ε • F u = y.val
  rw [sub_eq_zero.mp hz, smul_smul, hε, one_smul, huv]

/-- On the sum of two disjoint complementary-degree subspaces exchanged
by an involution, projection onto either degree identifies its prescribed
eigenspace with that degree. -/
def involutiveGraphEquiv (hF : Function.Involutive F)
    (hU : ∀ x ∈ U, F x ∈ V) (hV : ∀ x ∈ V, F x ∈ U)
    (hd : Disjoint U V) (ε : ℂ) (hε : ε * ε = 1) :
    ↥U ≃ₗ[ℂ] ↥((U ⊔ V) ⊓ F.eigenspace ε) :=
  LinearEquiv.ofBijective (involutiveGraphMap F U V hF hU ε hε)
    ⟨involutiveGraphMap_injective F U V hF hU hd ε hε,
      involutiveGraphMap_surjective F U V hF hU hV hd ε hε⟩

theorem involutiveGraphEquiv_apply (hF : Function.Involutive F)
    (hU : ∀ x ∈ U, F x ∈ V) (hV : ∀ x ∈ V, F x ∈ U)
    (hd : Disjoint U V) (ε : ℂ) (hε : ε * ε = 1) (u : U) :
    (involutiveGraphEquiv F U V hF hU hV hd ε hε u).val = u.val + ε • F u.val :=
  rfl

/-- The graph identification is equivariant for every linear map
preserving the chosen degree and commuting with the involution. -/
theorem involutiveGraphEquiv_natural (hF : Function.Involutive F)
    (hU : ∀ x ∈ U, F x ∈ V) (hV : ∀ x ∈ V, F x ∈ U)
    (hd : Disjoint U V) (ε : ℂ) (hε : ε * ε = 1)
    (g : Module.End ℂ W) (hg : Commute g F) (h : ∀ x ∈ U, g x ∈ U) (u : U) :
    (involutiveGraphEquiv F U V hF hU hV hd ε hε ⟨g u.val, h u.val u.property⟩).val =
      g (involutiveGraphEquiv F U V hF hU hV hd ε hε u).val := by
  rw [involutiveGraphEquiv_apply, involutiveGraphEquiv_apply, map_add, map_smul]
  exact congrArg (fun x ↦ g u.val + ε • x) (DFunLike.congr_fun hg.eq u.val).symm

end Langlands.RealCoveringGroups
