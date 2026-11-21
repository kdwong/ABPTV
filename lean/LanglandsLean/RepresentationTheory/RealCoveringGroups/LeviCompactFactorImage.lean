import LanglandsLean.AlgebraicGroups.RootData.SplitCartanLieBasis
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ExponentialSubgroupDifferentialImage
import LanglandsLean.RepresentationTheory.RealCoveringGroups.Notation

/-! # Cartan involutions and compact images of Levi factors -/

noncomputable section

open LieAlgebra LieAlgebra.IsKilling LieModule LieSubalgebra
open scoped ContDiff Manifold

namespace Langlands.RealCoveringGroups

local notation "Chart" E:arg => 𝓘(ℝ, E)

local instance leviCompactFactorRegularity : ENat.LEInfty (minSmoothness ℝ 3) :=
  ⟨by rw [minSmoothness_of_isRCLikeNormedField]; exact ENat.LEInfty.out⟩

local instance leviCompactFactorFinite {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace G] [ChartedSpace E G] [Group G] :
    FiniteDimensional ℝ (GroupLieAlgebra (Chart E) G) :=
  inferInstanceAs (FiniteDimensional ℝ E)

set_option backward.isDefEq.respectTransparency false in
/-- Smooth homomorphisms with equal identity differentials agree on
the identity component of their source.

Blueprint: unitary_shimura.imaginary_parameter_group_centralizer
-/
theorem eqOn_identityComponent_of_homLieHom_eq
    {E F G H : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [Group G] [TopologicalSpace G] [ChartedSpace E G] [LieGroup (Chart E) ∞ G]
    [T2Space G] [Group H] [TopologicalSpace H] [ChartedSpace F H]
    [LieGroup (Chart F) ∞ H] [T2Space H]
    (p q : G →* H) (hp : ContMDiff (Chart E) (Chart F) ∞ p)
    (hq : ContMDiff (Chart E) (Chart F) ∞ q)
    (h : LieGroups.homLieHom p hp = LieGroups.homLieHom q hq) :
    Set.EqOn p q (connectedComponent (1 : G)) := by
  let : IsTopologicalGroup G := topologicalGroup_of_lieGroup (Chart E) ∞
  have hle : Subgroup.connectedComponentOfOne G ≤ p.eqLocus q := by
    rw [← exponentialSubgroup_top_eq_connectedComponentOfOne (E := E), exponentialSubgroup,
      Subgroup.closure_le]
    rintro _ ⟨v, _, rfl⟩
    change p (lieGroupExp (I := Chart E) v) = q (lieGroupExp (I := Chart E) v)
    have hv : LieGroups.homLieDifferential (I := Chart E) (J := Chart F) p v =
        LieGroups.homLieDifferential (I := Chart E) (J := Chart F) q v := DFunLike.congr_fun h v
    exact (lieGroupExp_naturality p hp v).trans
      ((congrArg (lieGroupExp (I := Chart F) (G := H)) hv).trans
        (lieGroupExp_naturality q hq v).symm)
  intro x hx
  exact hle (show x ∈ Subgroup.connectedComponentOfOne G from hx)

section CartanInvolution

variable
    {E F G H : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [Group G] [TopologicalSpace G] [ChartedSpace E G] [LieGroup (Chart E) ∞ G]
    [T2Space G] [Group H] [TopologicalSpace H] [ChartedSpace F H]
    [LieGroup (Chart F) ∞ H] [T2Space H]
    [IsKilling ℝ (GroupLieAlgebra (Chart E) G)]
    (p : G →* H) (hp : ContMDiff (Chart E) (Chart F) ∞ p)
    (θ : MulAut G) (η : MulAut H)
    (hθ : ContMDiff (Chart E) (Chart E) ∞ θ) (hη : ContMDiff (Chart F) (Chart F) ∞ η)
    (a : LieSubalgebra ℝ (GroupLieAlgebra (Chart E) G)) [a.IsCartanSubalgebra]
    [IsTriangularizable ℝ a (GroupLieAlgebra (Chart E) G)]
    (b : (rootSystem a).Base) (e f : b.support → GroupLieAlgebra (Chart E) G)
    (t : ∀ i : b.support, IsSl2Triple ((rootSystem a).coroot i : GroupLieAlgebra (Chart E) G)
      (e i) (f i))
    (he : ∀ i : b.support, e i ∈ rootSpace a (i.val.val : a → ℝ))
    (hf : ∀ i : b.support, f i ∈ rootSpace a (-i.val.val :
      LieModule.Weight ℝ a (GroupLieAlgebra (Chart E) G)))

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1400000 in
include t he hf in
/-- Compatibility of the Cartan involutions on the simple root
vectors gives compatibility on the factor identity component.

Blueprint: unitary_shimura.imaginary_parameter_group_centralizer
-/
theorem comp_cartanInvolution_eqOn_identityComponent_of_simpleRootVectors :
    let dp := LieGroups.homLieHom p hp
    let dθ := LieGroups.homLieHom θ.toMonoidHom hθ
    let dη := LieGroups.homLieHom η.toMonoidHom hη
    (∀ i, dp (dθ (e i)) = dη (dp (e i))) →
    (∀ i, dp (dθ (f i)) = dη (dp (f i))) →
    Set.EqOn (p.comp θ.toMonoidHom) (η.toMonoidHom.comp p) (connectedComponent (1 : G)) := by
  intro dp dθ dη hpos hneg
  let u := dp.comp dθ
  let v := dη.comp dp
  let S : LieSubalgebra ℝ (GroupLieAlgebra (Chart E) G) :=
    { carrier := {x | u x = v x}
      add_mem' := by
        intro x y hx hy
        change u x = v x at hx
        change u y = v y at hy
        change u (x + y) = v (x + y)
        rw [map_add, map_add, hx, hy]
      zero_mem' := by
        change u 0 = v 0
        rw [map_zero, map_zero]
      smul_mem' := by
        intro c x hx
        change u x = v x at hx
        change u (c • x) = v (c • x)
        rw [map_smul, map_smul, hx]
      lie_mem' := by
        intro x y hx hy
        change u x = v x at hx
        change u y = v y at hy
        change u ⁅x, y⁆ = v ⁅x, y⁆
        rw [u.map_lie, v.map_lie, hx, hy] }
  have hS : LieSubalgebra.lieSpan ℝ _ (Set.range e ∪ Set.range f) ≤ S := by
    apply LieSubalgebra.lieSpan_le.mpr
    rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact hpos i
    · exact hneg i
  rw [Langlands.RootData.lieSpan_simpleRootVectors_eq_top b e f t he hf] at hS
  have huv : u = v := by
    ext X
    exact hS (show X ∈ (⊤ : LieSubalgebra ℝ _) from trivial)
  apply eqOn_identityComponent_of_homLieHom_eq (p.comp θ.toMonoidHom)
    (η.toMonoidHom.comp p) (hp.comp hθ) (hη.comp hp)
  rw [LieGroups.homLieHom_comp θ.toMonoidHom p hθ hp,
    LieGroups.homLieHom_comp p η.toMonoidHom hp hη]
  exact huv

set_option backward.isDefEq.respectTransparency false in
include t he hf in
/-- For a connected source, the Cartan-involution comparison holds on
the entire group.

Blueprint: unitary_shimura.imaginary_parameter_group_centralizer
-/
theorem comp_cartanInvolution_eq_of_simpleRootVectors [ConnectedSpace G] :
    let dp := LieGroups.homLieHom p hp
    let dθ := LieGroups.homLieHom θ.toMonoidHom hθ
    let dη := LieGroups.homLieHom η.toMonoidHom hη
    (∀ i, dp (dθ (e i)) = dη (dp (e i))) →
    (∀ i, dp (dθ (f i)) = dη (dp (f i))) →
    p.comp θ.toMonoidHom = η.toMonoidHom.comp p := by
  intro dp dθ dη hpos hneg
  apply MonoidHom.ext
  intro x
  have hx : x ∈ connectedComponent (1 : G) := by
    rw [PreconnectedSpace.connectedComponent_eq_univ]
    exact Set.mem_univ _
  exact comp_cartanInvolution_eqOn_identityComponent_of_simpleRootVectors
    p hp θ η hθ hη a b e f t he hf hpos hneg hx

end CartanInvolution

/-- A lift of a homomorphism intertwining the Cartan involutions
carries the inverse image of the source fixed subgroup into the
inverse image of the target fixed subgroup.

Blueprint: unitary_shimura.imaginary_parameter_group_centralizer
-/
theorem map_compact_preimage_le_of_cartanInvolution
    {G H G' H' : Type*} [Group G] [Group H] [Group G'] [Group H']
    (θ : MulAut G) (η : MulAut H) (p : G →* H)
    (a : G' →* G) (b : H' →* H) (q : G' →* H')
    (hθ : p.comp θ.toMonoidHom = η.toMonoidHom.comp p) (hq : b.comp q = p.comp a) :
    ((cartanFixedSubgroup θ).comap a).map q ≤ (cartanFixedSubgroup η).comap b := by
  rintro _ ⟨x, hx, rfl⟩
  change θ (a x) = a x at hx
  change η (b (q x)) = b (q x)
  have hproj : b (q x) = p (a x) := DFunLike.congr_fun hq x
  have hcomm : p (θ (a x)) = η (p (a x)) := DFunLike.congr_fun hθ (a x)
  rw [hproj, ← hcomm, hx]

end Langlands.RealCoveringGroups
