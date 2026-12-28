import LanglandsLean.RepresentationTheory.HarishChandra.CompactPicture.CompactInductionMultiplicity
import LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.FiniteRepresentationAction
import LanglandsLean.RepresentationTheory.HarishChandra.Induction.CoinducedRestriction
import LanglandsLean.RepresentationTheory.HarishChandra.CompactPicture.SmoothInducedCompactAction
import LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.SmoothLocallyFiniteSubrepresentations

/-!
# The smooth compact realization of induction

Restriction gives the compact realization of the smooth compact-finite
induced space when the group admits smooth factor maps into the inducing
subgroup and the compact subgroup. The proof transports compact finiteness
along equivariant maps and checks smoothness of the inverse by its actual
pointwise formula.
-/

noncomputable section

open scoped Manifold ContDiff

namespace Langlands.RealCoveringGroups

variable {EG HG EB HB EK HK G V : Type*} [Group G] [TopologicalSpace G]
  [NormedAddCommGroup EG] [NormedSpace ℝ EG] [TopologicalSpace HG]
  (IG : ModelWithCorners ℝ EG HG) [ChartedSpace HG G] [LieGroup IG ∞ G]
  (B K : Subgroup G)
  [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
  (IB : ModelWithCorners ℝ EB HB) [ChartedSpace HB B]
  [NormedAddCommGroup EK] [NormedSpace ℝ EK] [TopologicalSpace HK]
  (IK : ModelWithCorners ℝ EK HK) [ChartedSpace HK K] [LieGroup IK ∞ K]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
  [IsScalarTower ℝ ℂ V] [Module.Finite ℂ V]
  (σ : Representation ℂ B V)

set_option quotPrecheck false
local notation "M" => B.comap K.subtype
local notation "σM" => σ.comp (K.subtype.subgroupComap B)
local notation "F" => smoothFiniteCoinducedSubrepresentation IG K.subtype B.subtype σ
local notation "U" => smoothFiniteCoinducedSubrepresentation IK (MonoidHom.id K) (M).subtype σM

private def restrictSmoothFiniteCoinduced
    (hi : ContMDiff IK IG ∞ (K.subtype : K → G)) :
    Representation.IntertwiningMap (F).toRepresentation (U).toRepresentation where
  toLinearMap :=
    { toFun := fun f ↦ ⟨restrictCoinduced B K σ f.val,
        ⟨f.property.1.comp hi, map_mem_kFiniteVectors (restrictCoinduced B K σ) f.property.2⟩⟩
      map_add' := fun f g ↦ Subtype.ext (map_add (restrictCoinduced B K σ) f.val g.val)
      map_smul' := fun c f ↦ Subtype.ext (map_smul (restrictCoinduced B K σ) c f.val) }
  isIntertwining' k := by
    ext f
    rfl

/-- Restricting smooth compact-finite induced functions to the second
subgroup gives the compact realization if both product factors can be
chosen smoothly and the inducing action is smooth.

Blueprint: unitary_shimura.smooth_compact_realization
-/
theorem exists_equiv_smoothFiniteCoinduced_restriction
    (hi : ContMDiff IK IG ∞ (K.subtype : K → G))
    (b : G → B) (k : G → K) (hBK : ∀ g, (b g : G) * (k g : G) = g)
    (hb : ContMDiff IG IB ∞ b) (hk : ContMDiff IG IK ∞ k)
    (hσ : ContMDiff (IB.prod 𝓘(ℝ, V)) 𝓘(ℝ, V) ∞ (fun p : B × V ↦ σ p.1 p.2)) :
    ∃ e : Representation.Equiv (F).toRepresentation (U).toRepresentation,
      ∀ f u, (e f).val.val u = f.val.val (u : G) := by
  let r := restrictCoinduced B K σ
  have hr : Function.Injective r :=
    restrictCoinduced_injective B K σ (fun g ↦ ⟨b g, k g, hBK g⟩)
  have hr' (f) : r (extendCoinduced B K σ b k hBK f) = f :=
    restrictCoinduced_extendCoinduced B K σ b k hBK f
  let e := r.ofBijective ⟨hr, fun f ↦ ⟨_, hr' f⟩⟩
  let R := restrictSmoothFiniteCoinduced IG B K IK σ hi
  have hR : Function.Bijective R := by
    constructor
    · intro f f' h
      apply Subtype.ext
      exact hr (congrArg Subtype.val h)
    · intro f
      let g := extendCoinduced B K σ b k hBK f.val
      have hrg : r g = f.val := hr' f.val
      have hg : g ∈ F := by
        refine ⟨hσ.comp (hb.prodMk (f.property.1.comp hk)), ?_⟩
        have he : e.symm f.val = g := by
          apply e.injective
          exact (e.apply_symm_apply f.val).trans hrg.symm
        exact he ▸ map_mem_kFiniteVectors e.symm.toIntertwiningMap f.property.2
      exact ⟨⟨g, hg⟩, Subtype.ext hrg⟩
  exact ⟨R.ofBijective hR, fun _ _ ↦ rfl⟩


/-- If the inducing representation restricts to the irreducible restriction
of a smooth compact type, that type has multiplicity one in the smooth
compact-finite induced representation.

Blueprint: unitary_shimura.smooth_compact_realization
-/
theorem finrank_intertwiningMap_smoothFiniteCoinduced
    (hi : ContMDiff IK IG ∞ (K.subtype : K → G))
    (b : G → B) (k : G → K) (hBK : ∀ g, (b g : G) * (k g : G) = g)
    (hb : ContMDiff IG IB ∞ b) (hk : ContMDiff IG IK ∞ k)
    (hσ : ∀ v : V, ContMDiff IB 𝓘(ℝ, V) ∞ (fun p : B ↦ σ p v))
    (μ : Representation ℂ K V) [Representation.IsIrreducible (μ.comp (M).subtype)]
    (hμ : ∀ v : V, ContMDiff IK 𝓘(ℝ, V) ∞ (fun u ↦ μ u v))
    (hres : σM = μ.comp (M).subtype) :
    Module.finrank ℂ (Representation.IntertwiningMap μ (F).toRepresentation) = 1 := by
  obtain ⟨e, _⟩ := exists_equiv_smoothFiniteCoinduced_restriction IG B K IB IK σ
    hi b k hBK hb hk (contMDiff_finiteRepresentation_action σ hσ)
  let L : Representation.IntertwiningMap μ (F).toRepresentation ≃ₗ[ℂ]
      Representation.IntertwiningMap μ (U).toRepresentation :=
    { toFun := fun f ↦ e.toIntertwiningMap.comp f
      invFun := fun f ↦ e.symm.toIntertwiningMap.comp f
      left_inv := fun f ↦ DFunLike.ext _ _ fun v ↦ e.symm_apply_apply (f v)
      right_inv := fun f ↦ DFunLike.ext _ _ fun v ↦ e.apply_symm_apply (f v)
      map_add' := fun f g ↦ DFunLike.ext _ _ fun v ↦ map_add e (f v) (g v)
      map_smul' := fun c f ↦ DFunLike.ext _ _ fun v ↦ map_smul e c (f v) }
  rw [L.finrank_eq]
  change Module.finrank ℂ (Representation.IntertwiningMap μ
    (smoothFiniteCoinducedSubrepresentation IK (MonoidHom.id K) (M).subtype σM).toRepresentation) = 1
  rw [hres]
  exact finrank_intertwiningMap_smoothFiniteCoinduced_compact M μ hμ

set_option backward.isDefEq.respectTransparency false in
/-- A compact type occurring in a subquotient of the smooth induction
determines the inducing type on the intersection, when both restrictions
to that intersection are irreducible.

Blueprint: unitary_shimura.smooth_compact_realization
-/
theorem nonempty_equiv_restriction_of_smoothFiniteCoinduced_subquotient
    (hi : ContMDiff IK IG ∞ (K.subtype : K → G))
    (b : G → B) (k : G → K) (hBK : ∀ g, (b g : G) * (k g : G) = g)
    (hb : ContMDiff IG IB ∞ b) (hk : ContMDiff IG IK ∞ k)
    (hσ : ∀ v : V, ContMDiff IB 𝓘(ℝ, V) ∞ (fun p : B ↦ σ p v))
    [IsTopologicalGroup K] [T2Space K] [CompactSpace K]
    {U₀ S Q : Type*} [AddCommGroup U₀] [Module ℂ U₀] [Module ℝ U₀] [IsScalarTower ℝ ℂ U₀]
    [Module.Finite ℂ U₀] [AddCommGroup S] [Module ℂ S] [Module ℝ S] [IsScalarTower ℝ ℂ S]
    [AddCommGroup Q] [Module ℂ Q]
    (μ : Representation ℂ K U₀) [Representation.IsIrreducible (μ.comp (M).subtype)]
    [Representation.IsIrreducible σM]
    (hμ : IsSmoothFiniteRepresentation (I := IK) (inferInstance : Module.Finite ℂ U₀) μ)
    (τ : Representation ℂ K S) (η : Representation ℂ K Q)
    (j : τ.IntertwiningMap (F).toRepresentation) (hj : Function.Injective j)
    (q : τ.IntertwiningMap η) (hq : Function.Surjective q)
    (f : μ.IntertwiningMap η) (hf : f ≠ 0) :
    Nonempty (Representation.Equiv (μ.comp (M).subtype) σM) := by
  have hF := isSmoothLocallyFinite_smoothFiniteCoinduced IG IK K.subtype B.subtype σ hi
  have hτ := hF.of_injective j hj
  obtain ⟨a, ha⟩ := exists_intertwining_lift_of_semisimple
    (isSemisimpleRepresentation_of_smoothLocallyFinite _ hτ) q hq f
  obtain ⟨e, _⟩ := exists_equiv_smoothFiniteCoinduced_restriction IG B K IB IK σ
    hi b k hBK hb hk (contMDiff_finiteRepresentation_action σ hσ)
  let g := e.toIntertwiningMap.comp (j.comp a)
  have hg : g ≠ 0 := by
    intro he
    apply hf
    apply DFunLike.ext
    intro u
    have hu : a u = 0 := by
      apply hj
      apply e.injective
      rw [map_zero, map_zero]
      exact DFunLike.congr_fun he u
    change f u = 0
    rw [← ha u, hu, map_zero]
  exact nonempty_equiv_restriction_of_coind_occurrence (M) μ σM (U) g hg

end Langlands.RealCoveringGroups
