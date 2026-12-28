import LanglandsLean.RepresentationTheory.HarishChandra.KTypes.CompactMultiplicityWeylAction
import LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.FiniteRepresentationAction
import LanglandsLean.RepresentationTheory.HarishChandra.Induction.NormalizedPrincipalSeries
import LanglandsLean.RepresentationTheory.HarishChandra.CompactPicture.SmoothCompactRestrictionAlong

/-! # Frobenius reciprocity for the compact multiplicity space

Home entry: `unitary_shimura.compact_multiplicity_weyl_action`.
The identification in ABPTV Definition 10.5 is evaluation at the identity
in the smooth normalized principal series. `Multiplicative` writes the
additive split Cartan coordinates as the target of the split logarithm.
-/

noncomputable section

open Representation
open scoped ContDiff Manifold

namespace Langlands.RealCoveringGroups

private def postcomposeIntertwiningEquiv
    {K U V W : Type*} [Group K] [AddCommGroup U] [Module ℂ U]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (μ : Representation ℂ K U) {ρ : Representation ℂ K V} {τ : Representation ℂ K W}
    (e : ρ.Equiv τ) : μ.IntertwiningMap ρ ≃ₗ[ℂ] μ.IntertwiningMap τ where
  toFun f := e.toIntertwiningMap.comp f
  invFun f := e.symm.toIntertwiningMap.comp f
  left_inv f := by ext u; exact e.symm_apply_apply (f u)
  right_inv f := by ext u; exact e.apply_symm_apply (f u)
  map_add' f g := by ext u; exact map_add e (f u) (g u)
  map_smul' c f := by ext u; exact map_smul e c (f u)

section CompactRestriction

attribute [local instance] complexModuleReal complexModuleScalarTower

variable {EG HG EB HB EK HK G U F : Type*} [Group G] [TopologicalSpace G]
  [NormedAddCommGroup EG] [NormedSpace ℝ EG] [TopologicalSpace HG]
  {IG : ModelWithCorners ℝ EG HG} [ChartedSpace HG G] [LieGroup IG ∞ G]
  (A B K : Subgroup G)
  [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
  {IB : ModelWithCorners ℝ EB HB} [ChartedSpace HB B]
  [NormedAddCommGroup EK] [NormedSpace ℝ EK] [TopologicalSpace HK]
  {IK : ModelWithCorners ℝ EK HK} [ChartedSpace HK K] [LieGroup IK ∞ K]
  [AddCommGroup U] [Module ℂ U]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
  [IsScalarTower ℝ ℂ F] [Module.Finite ℂ F]

local notation "M" => (A ⊓ K)
local notation "i" => (Subgroup.inclusion (inf_le_right : M ≤ K))

set_option backward.isDefEq.respectTransparency false in
private theorem exists_compactMultiplicityEquiv_induction
    (r : ↥M →* B) (hr : ∀ x : ↥M, (r x : G) = (x : G))
    (hM : M = B ⊓ K) (σ : Representation ℂ B F) (δ : Representation ℂ ↥M F)
    (hres : σ.comp r = δ)
    (hu : ContMDiff IK IG ∞ (K.subtype : K → G))
    (b : G → B) (k : G → K) (hBK : ∀ g, (b g : G) * (k g : G) = g)
    (hb : ContMDiff IG IB ∞ b) (hk : ContMDiff IG IK ∞ k)
    (hσ : ContMDiff (IB.prod 𝓘(ℝ, F)) 𝓘(ℝ, F) ∞ (fun p : B × F ↦ σ p.1 p.2))
    (μ : Representation ℂ K U) (hU : Module.Finite ℂ U)
    (hμ : IsSmoothFiniteRepresentation (I := IK) hU μ) :
    let P := smoothFiniteCoinducedSubrepresentation IG K.subtype B.subtype σ
    ∃ e : μ.IntertwiningMap P.toRepresentation ≃ₗ[ℂ] CompactMultiplicity A K δ μ,
      ∀ f v, e f v = (f v).val.val 1 := by
  subst δ
  have hinter (y : B) (u : K) (h : (y : G) = (u : G)) :
      ∃ x : ↥M, r x = y ∧ i x = u := by
    let x : ↥M := ⟨y, hM.symm ▸ ⟨y.property, h.symm ▸ u.property⟩⟩
    exact ⟨x, Subtype.ext (hr x), Subtype.ext h⟩
  obtain ⟨eK, heK⟩ := exists_equiv_smoothCompactRestrictionAlong
    B.subtype K.subtype i r σ (fun x ↦ (hr x).symm) hinter hu b k hBK hb hk hσ
  let P := smoothFiniteCoinducedSubrepresentation IG K.subtype B.subtype σ
  let Q := smoothLocallyFinitePart IK (coind i (σ.comp r))
  let e₁ : μ.IntertwiningMap P.toRepresentation ≃ₗ[ℂ] μ.IntertwiningMap Q.toRepresentation :=
    postcomposeIntertwiningEquiv (V := P.toSubmodule) (W := Q.toSubmodule)
      μ (ρ := P.toRepresentation) (τ := Q.toRepresentation) eK
  let e₂ : μ.IntertwiningMap Q.toRepresentation ≃ₗ[ℂ]
      CompactMultiplicity A K (σ.comp r) μ :=
    smoothCompactCoinducedIntertwiningEquiv i μ (σ.comp r) hU hμ
  refine ⟨e₁.trans e₂, ?_⟩
  intro f v
  change (eK (f v)).val.val 1 = (f v).val.val 1
  rw [heK, map_one]

set_option backward.isDefEq.respectTransparency false in
/-- The identification in ABPTV Definition 10.5 for every complex parameter.
The Borel and compact subgroups have their prescribed compact Cartan intersection.
Evaluation of the principal-series function at the identity gives the isomorphism.

Blueprint: unitary_shimura.compact_multiplicity_weyl_action
-/
theorem exists_compactMultiplicityEquiv_normalizedPrincipalSeries
    {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [DiscreteTopology ↥M]
    (r : ↥M →* B) (hr : ∀ x : ↥M, (r x : G) = (x : G)) (hM : M = B ⊓ K)
    (m : B →* ↥M) (hmr : m.comp r = MonoidHom.id ↥M) (hm : Continuous m)
    (logA : B →* Multiplicative L) (hlogM : logA.comp r = 1)
    (hlog : ContMDiff IB 𝓘(ℝ, L) ∞ (fun y : B ↦ (logA y).toAdd))
    (hu : ContMDiff IK IG ∞ (K.subtype : K → G))
    (b : G → B) (k : G → K) (hBK : ∀ g, (b g : G) * (k g : G) = g)
    (hb : ContMDiff IG IB ∞ b) (hk : ContMDiff IG IK ∞ k)
    (δ : Representation ℂ ↥M F) (roots : Finset (L →ₗ[ℝ] ℝ))
    (μ : Representation ℂ K U) (hU : Module.Finite ℂ U)
    (hμ : IsSmoothFiniteRepresentation (I := IK) hU μ) (ν : L →ₗ[ℝ] ℂ) :
    let P := normalizedPrincipalSeries IG B K m logA δ roots ν
    let : AddCommGroup P.toSubmodule := Submodule.addCommGroup (R := ℂ) P.toSubmodule
    ∃ e : μ.IntertwiningMap P.toRepresentation ≃ₗ[ℂ] CompactMultiplicity A K δ μ,
      ∀ f v, e f v = (f v).val.val 1 := by
  let σ := normalizedInducingRepresentation m logA δ roots ν
  have hres : σ.comp r = δ := by
    rw [normalizedInducingRepresentation_comp m logA δ roots ν r hlogM, hmr]
    rfl
  exact exists_compactMultiplicityEquiv_induction A B K r hr hM σ δ hres hu b k hBK hb hk
    (contMDiff_finiteRepresentation_action σ
      (contMDiff_normalizedInducingRepresentation IB m logA δ roots ν hm hlog)) μ hU hμ

end CompactRestriction

end Langlands.RealCoveringGroups
