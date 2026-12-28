import LanglandsLean.RepresentationTheory.HarishChandra.Induction.SmoothCoinducedPullback
import LanglandsLean.RepresentationTheory.HarishChandra.Induction.FiniteCoinducedPullback

/-!
# Surjective pullback of the original smooth finite induced representations

The original equivariant-function pullback restricts to the existing smooth
finite coinduced subrepresentations. Smoothness and finite vectors are derived
from the actual local inverse and inverse-image acting subgroup.
-/

noncomputable section

open scoped ContDiff Manifold

namespace Langlands.RealCoveringGroups

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1200000 in
/-- Literal pullback identifies the original smooth finite coinduced spaces
under a surjective smooth local diffeomorphism and intertwines the actual
inverse-image subgroup action with the pulled-back original action.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem exists_equiv_smoothFiniteCoinduced_of_surjective_localDiffeomorph
    {Ehat Hhat E H Ghat G V : Type*}
    [NormedAddCommGroup Ehat] [NormedSpace ℝ Ehat] [TopologicalSpace Hhat]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    (Ihat : ModelWithCorners ℝ Ehat Hhat) (I : ModelWithCorners ℝ E H)
    [Group Ghat] [TopologicalSpace Ghat] [ChartedSpace Hhat Ghat] [LieGroup Ihat ∞ Ghat]
    [Group G] [TopologicalSpace G] [ChartedSpace H G] [LieGroup I ∞ G]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
    [IsScalarTower ℝ ℂ V] [Module.Finite ℂ V]
    (p : Ghat →* G) (hp : Function.Surjective p)
    (hd : IsLocalDiffeomorph Ihat I ∞ p) (B K : Subgroup G)
    (σ : Representation ℂ B V) :
    let P := smoothFiniteCoinducedSubrepresentation I K.subtype B.subtype σ
    let Q := smoothFiniteCoinducedSubrepresentation Ihat (K.comap p).subtype
      (B.comap p).subtype (σ.comp (p.subgroupComap B))
    ∃ e : Representation.Equiv (P.toRepresentation.comp (p.subgroupComap K)) Q.toRepresentation,
      ∀ f x, (e f).val.val x = f.val.val (p x) := by
  dsimp only
  let P := smoothFiniteCoinducedSubrepresentation I K.subtype B.subtype σ
  let Q := smoothFiniteCoinducedSubrepresentation Ihat (K.comap p).subtype
    (B.comap p).subtype (σ.comp (p.subgroupComap B))
  obtain ⟨e0, he0, hs⟩ :=
    exists_equiv_smoothCoinduced_of_surjective_localDiffeomorph Ihat I p hp hd B σ
  have hk (f : Representation.coindV B.subtype σ) :=
    mem_kFiniteVectors_coinducedPullback_iff p hp B σ e0 K f
  let L : P.toSubmodule →ₗ[ℂ] Q.toSubmodule :=
    { toFun := fun f ↦ ⟨e0 f.val, (hs f.val).mpr f.property.1,
        (hk f.val).mpr f.property.2⟩
      map_add' := fun f g ↦ Subtype.ext (e0.toLinearEquiv.map_add f.val g.val)
      map_smul' := fun c f ↦ Subtype.ext (e0.toLinearEquiv.map_smul c f.val) }
  have hi : Function.Injective L := by
    intro f g h
    apply Subtype.ext
    apply e0.injective
    exact congrArg Subtype.val h
  have hsurj : Function.Surjective L := by
    intro u
    let f := e0.symm u.val
    have hfu : e0 f = u.val := e0.apply_symm_apply u.val
    have hfs := (hs f).mp (hfu.symm ▸ u.property.1)
    have hfk := (hk f).mp (hfu.symm ▸ u.property.2)
    exact ⟨⟨f, hfs, hfk⟩, Subtype.ext hfu⟩
  let eL := LinearEquiv.ofBijective L ⟨hi, hsurj⟩
  let q := p.subgroupComap K
  let ρ := (Representation.coind B.subtype σ).comp K.subtype
  let τ := (Representation.coind (B.comap p).subtype
    (σ.comp (p.subgroupComap B))).comp (K.comap p).subtype
  let eK : Representation.Equiv (ρ.comp q) τ :=
    Representation.Equiv.mk e0.toLinearEquiv
      (fun k ↦ e0.toIntertwiningMap.isIntertwining' (k : Ghat))
  refine ⟨Representation.Equiv.mk eL ?_, fun f x ↦ he0 f.val x⟩
  intro k
  apply LinearMap.ext
  intro f
  apply Subtype.ext
  exact LinearMap.congr_fun (eK.toIntertwiningMap.isIntertwining' k) f.val

end Langlands.RealCoveringGroups
