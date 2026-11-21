import LanglandsLean.RepresentationTheory.RealCoveringGroups.LieIdealExponentialSubgroups
import Mathlib.Topology.Covering.Basic
import Mathlib.GroupTheory.NoncommCoprod

/-! # Products of exponential subgroups in a covering group -/

noncomputable section

open Filter LieAlgebra
open scoped ContDiff Manifold

namespace Langlands.RealCoveringGroups

variable {E F G H A : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [Group G] [TopologicalSpace G] [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G] [T2Space G]
  [Group H] [TopologicalSpace H] [ChartedSpace F H] [LieGroup 𝓘(ℝ, F) ∞ H] [T2Space H]
  [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

local instance : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

local notation "𝔤" => GroupLieAlgebra 𝓘(ℝ, E) G
local notation "expG" => lieGroupExp (I := 𝓘(ℝ, E)) (G := G)
local notation "expH" => lieGroupExp (I := 𝓘(ℝ, F)) (G := H)

omit [FiniteDimensional ℝ E] in
set_option backward.isDefEq.respectTransparency false in
/-- The exponential of a sum of commuting tangent vectors in a cover of a
faithfully linear group is the product of their exponentials.

Blueprint: unitary_shimura.imaginary_parameter_group_centralizer
-/
theorem lieGroupExp_add_of_lie_eq_zero_of_cover
    (p : G →* H) (hp : IsCoveringMap (p : G → H))
    (hps : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ p)
    (r : H →* Aˣ) (hr : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, A) ∞ r)
    (hri : Function.Injective r) (X Y : 𝔤) (hXY : ⁅X, Y⁆ = 0) :
    expG (X + Y) = expG X * expG Y := by
  let d := LieGroups.homLieHom p hps
  have h (t : ℝ) : p (expG (t • (X + Y))) = p (expG (t • X) * expG (t • Y)) := by
    rw [map_mul, lieGroupExp_naturality p hps, lieGroupExp_naturality p hps,
      lieGroupExp_naturality p hps]
    change expH (d (t • (X + Y))) = expH (d (t • X)) * expH (d (t • Y))
    rw [smul_add, map_add]
    apply lieGroupExp_add_of_lie_eq_zero r hr hri
    rw [← d.map_lie, lie_smul, smul_lie, hXY, smul_zero, smul_zero, map_zero]
  let : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  have he := hp.eq_of_comp_eq (contMDiff_lieGroupExp_smul (I := 𝓘(ℝ, E)) (X + Y)).continuous
    ((contMDiff_lieGroupExp_smul (I := 𝓘(ℝ, E)) X).continuous.mul
      (contMDiff_lieGroupExp_smul (I := 𝓘(ℝ, E)) Y).continuous)
    (funext h) (0 : ℝ) (by simp [lieGroupExp_zero])
  have h₁ : expG ((1 : ℝ) • (X + Y)) = expG ((1 : ℝ) • X) * expG ((1 : ℝ) • Y) :=
    congrFun he (1 : ℝ)
  simpa only [one_smul] using h₁

set_option backward.isDefEq.respectTransparency false in
/-- For two commuting tangent subspaces spanning the Lie algebra of a
cover of a faithfully linear group, the two exponential subgroups commute
and their product is the identity component.

Blueprint: unitary_shimura.imaginary_parameter_group_centralizer
-/
theorem exists_exponentialSubgroup_product_eq_identityComponent_of_cover
    (p : G →* H) (hp : IsCoveringMap (p : G → H))
    (hps : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ p)
    (r : H →* Aˣ) (hr : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, A) ∞ r)
    (hri : Function.Injective r)
    (V W : Submodule ℝ 𝔤) (hsum : V ⊔ W = ⊤)
    (hcomm : ∀ X ∈ V, ∀ Y ∈ W, ⁅X, Y⁆ = 0) :
    let U := exponentialSubgroup (M := 𝓘(ℝ, E)) (G := G) V
    let T := exponentialSubgroup (M := 𝓘(ℝ, E)) (G := G) W
    ∃ hc : ∀ u : U, ∀ v : T, Commute (u : G) (v : G),
      ((MonoidHom.noncommCoprod U.subtype T.subtype hc).range : Set G) =
        connectedComponent (1 : G) := by
  intro U T
  have hadd (X : 𝔤) (hX : X ∈ V) (Y : 𝔤) (hY : Y ∈ W) :
      expG (X + Y) = expG X * expG Y :=
    lieGroupExp_add_of_lie_eq_zero_of_cover p hp hps r hr hri X Y (hcomm X hX Y hY)
  have hexp (X : 𝔤) (hX : X ∈ V) (Y : 𝔤) (hY : Y ∈ W) :
      Commute (expG X) (expG Y) := by
    change expG X * expG Y = expG Y * expG X
    rw [← hadd X hX Y hY, add_comm,
      lieGroupExp_add_of_lie_eq_zero_of_cover p hp hps r hr hri Y X]
    rw [← lie_skew Y X, hcomm X hX Y hY, neg_zero]
  have hT (X : 𝔤) (hX : X ∈ V) : expG X ∈ Subgroup.centralizer (T : Set G) := by
    change expG X ∈ Subgroup.centralizer
      (Subgroup.closure (expG '' (W : Set 𝔤)) : Set G)
    rw [Subgroup.centralizer_closure]
    refine Subgroup.mem_centralizer_iff.mpr ?_
    rintro _ ⟨Y, hY, rfl⟩
    exact (hexp X hX Y hY).symm.eq
  have hc (u : U) (v : T) : Commute (u : G) (v : G) := by
    have hU : U ≤ Subgroup.centralizer (T : Set G) := by
      change Subgroup.closure (expG '' (V : Set 𝔤)) ≤ _
      rw [Subgroup.closure_le]
      rintro _ ⟨X, hX, rfl⟩
      exact hT X hX
    have hu : (u : G) ∈ Subgroup.centralizer (T : Set G) :=
      hU u.property
    exact ((Subgroup.mem_centralizer_iff.mp hu) v v.property).symm
  let q := MonoidHom.noncommCoprod U.subtype T.subtype hc
  let : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  have hmem (X : 𝔤) : expG X ∈ q.range := by
    have hx : X ∈ V ⊔ W := hsum.symm ▸ Submodule.mem_top
    obtain ⟨Y, hY, Z, hZ, rfl⟩ := Submodule.mem_sup.mp hx
    exact ⟨(⟨expG Y, Subgroup.subset_closure ⟨Y, hY, rfl⟩⟩,
      ⟨expG Z, Subgroup.subset_closure ⟨Z, hZ, rfl⟩⟩), (hadd Y hY Z hZ).symm⟩
  obtain ⟨Φ, hzero, hone, hΦ⟩ := exists_lieGroupExp_localHomeomorph (I := 𝓘(ℝ, E)) (G := G)
  have h₁ : (1 : G) ∈ Φ.target := hone ▸ Φ.map_source hzero
  have htarget : Φ.target ⊆ (q.range : Set G) := by
    intro y hy
    have he := (hΦ (Φ.map_target hy)).trans (Φ.right_inv hy)
    exact he ▸ hmem (Φ.symm y)
  have hopen : IsOpen (q.range : Set G) :=
    q.range.isOpen_of_mem_nhds (mem_of_superset (Φ.open_target.mem_nhds h₁) htarget)
  refine ⟨hc, Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨⟨u, v⟩, rfl⟩
    have hUc : IsConnected (U : Set G) :=
      IsPathConnected.isConnected (isPathConnected_exponentialSubgroup V)
    have hTc : IsConnected (T : Set G) :=
      IsPathConnected.isConnected (isPathConnected_exponentialSubgroup W)
    exact mul_mem_connectedComponent_one
      (hUc.subset_connectedComponent U.one_mem u.property)
      (hTc.subset_connectedComponent T.one_mem v.property)
  · exact IsClopen.connectedComponent_subset ⟨q.range.isClosed_of_isOpen hopen, hopen⟩
      q.range.one_mem

end Langlands.RealCoveringGroups
