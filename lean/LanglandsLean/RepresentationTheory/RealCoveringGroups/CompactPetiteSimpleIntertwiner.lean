import LanglandsLean.RepresentationTheory.RealCoveringGroups.PetiteRankOneFormula
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactMultiplicityWeylAction
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PseudosphericalRankOneWeights

/-!
# Proposition 13.18 on the actual compact multiplicity space

The home entry is `unitary_shimura.petite_simple_intertwiner`.
The Weyl action is the existing `compactMultiplicityRepresentation`.
The simple reflection is represented by the original quarter rotation.
The two alternatives for the two-pi action are the usual nonmetaplectic
and genuine metaplectic alternatives. The inducing weight decomposition
is derived from the pseudospherical level bound.
-/

noncomputable section

open Set Filter
open scoped Topology ContDiff Manifold

namespace Langlands.RealCoveringGroups

variable {G E H V W : Type*} [Group G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (A K : Subgroup G) [TopologicalSpace K] {I : ModelWithCorners ℝ E H}
  [ChartedSpace H K]
  [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [NormedSpace ℝ W]
  [IsScalarTower ℝ ℂ W] [CompleteSpace W]
  (μ : Representation ℂ K V) (μ₀ : Representation ℂ K W)

local notation "iM" => Subgroup.inclusion (inf_le_right : A ⊓ K ≤ K)
local notation "iN" => Subgroup.inclusion (inf_le_left : K ⊓ Subgroup.normalizer A ≤ K)
local notation "M" => CompactMultiplicity A K (μ₀.comp iM) μ

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1800000 in
/-- Proposition 13.18: the actual standard simple operator on petite compact
multiplicities is the normalized factor for the actual Weyl reflection.
The pseudospherical weight decomposition is a conclusion of the level condition.
The parameter `κ` is zero in the nonmetaplectic case and one half in the genuine
metaplectic case, as specified by the literal two-pi action.

Blueprint: unitary_shimura.petite_simple_intertwiner
-/
theorem compact_petite_simple_intertwiner
    (hV : Module.Finite ℂ V) (hμ : IsSmoothFiniteRepresentation (I := I) hV μ)
    (hW : Module.Finite ℂ W) (hμ₀ : IsSmoothFiniteRepresentation (I := I) hW μ₀)
    (r : ℝ → K) (hr : ContMDiff 𝓘(ℝ, ℝ) I ∞ r) (h0 : r 0 = 1)
    (hadd : ∀ s t, r (s + t) = r s * r t) (h4 : r (4 * Real.pi) = 1)
    (hπ : (r Real.pi : G) ∈ A)
    (hlevel : ∀ z, (imaginaryFiniteRepresentationDifferential hV μ hμ
      (rootCompactGenerator (I := I) r h0)).HasEigenvalue z → ‖z‖ ≤ 2)
    (hlevel₀ : ∀ z, (imaginaryFiniteRepresentationDifferential hW μ₀ hμ₀
      (rootCompactGenerator (I := I) r h0)).HasEigenvalue z → ‖z‖ ≤ 1 / 2)
    (κ : ℝ)
    (hTwo : (κ = 0 ∧ r (2 * Real.pi) = 1) ∨
      (κ = 1 / 2 ∧ ∀ w : W, μ₀ (r (2 * Real.pi)) w = -w))
    (n : ↥(K ⊓ Subgroup.normalizer A)) (hn : iN n = r (Real.pi / 2))
    (S : ℂ → Module.End ℂ M)
    (hmer : ∀ φ v, MeromorphicOn (fun z ↦ (S z φ) v) univ)
    (hreal : ∀ (s : ℝ), 0 < s → ∀ φ v, (S (s : ℂ) φ) v =
      rankOneMultiplicityIntegral r μ μ₀ κ s φ.toLinearMap v) :
    let Q := compactMultiplicityRepresentation (μ := μ) (μ₀ := μ₀) rfl
      (QuotientGroup.mk n)
    (∀ (φ : M) (v : V) (z : ℂ),
      (fun w ↦ (S w φ) v) =ᶠ[𝓝[≠] z]
        (fun w ↦ (normalizedWeylFactor Q (w / ((1 - κ : ℝ) : ℂ)) φ) v)) ∧
    (∀ z : ℂ, 1 + z / ((1 - κ : ℝ) : ℂ) ≠ 0 →
      (∀ φ v, ContinuousAt (fun w ↦ (S w φ) v) z) →
      S z = normalizedWeylFactor Q (z / ((1 - κ : ℝ) : ℂ))) := by
  intro Q
  let C : Subgroup K := A.comap K.subtype
  let T := Representation.IntertwiningMap (μ.comp C.subtype) (μ₀.comp C.subtype)
  let e : M ≃ₗ[ℂ] T :=
    { toFun := fun φ ↦
        { toLinearMap := φ.toLinearMap
          isIntertwining' := fun c ↦ φ.isIntertwining' ⟨c.val, c.property, c.val.property⟩ }
      invFun := fun φ ↦
        { toLinearMap := φ.toLinearMap
          isIntertwining' := fun m ↦ φ.isIntertwining' ⟨⟨m.val, m.property.2⟩, m.property.1⟩ }
      left_inv := fun φ ↦ by ext v; rfl
      right_inv := fun φ ↦ by ext v; rfl
      map_add' := fun φ ψ ↦ by ext v; rfl
      map_smul' := fun c φ ↦ by ext v; rfl }
  let Q' := e.conjRingEquiv Q
  let S' (z : ℂ) := e.conjRingEquiv (S z)
  have hκ : κ = 0 ∨ κ = 1 / 2 := hTwo.imp And.left And.left
  have hweights := exists_pseudospherical_rotation_weight_decomposition hW μ₀ hμ₀
    r hr h0 hadd h4 hlevel₀ κ hTwo
  have hQ' (φ : T) (v : V) : (Q' φ) v =
      μ₀ (r (Real.pi / 2)) (φ (μ (r (-(Real.pi / 2))) v)) := by
    change (Q (e.symm φ)) v = _
    rw [compactMultiplicityRepresentation_apply]
    have hneg : iN n⁻¹ = r (-(Real.pi / 2)) := by
      rw [map_inv, hn]
      symm
      apply eq_inv_of_mul_eq_one_left
      rw [← hadd, neg_add_cancel, h0]
    rw [hn, hneg]
    rfl
  have hS' : IsNormalizedRankOneMultiplicityFamily C r μ μ₀ κ S' := by
    refine ⟨fun φ v ↦ ?_, fun s hs φ v ↦ ?_⟩
    · change MeromorphicOn (fun z ↦ (S z (e.symm φ)) v) univ
      exact hmer (e.symm φ) v
    · change (S (s : ℂ) (e.symm φ)) v = _
      exact hreal s hs (e.symm φ) v
  have hformula := petite_rankOne_meromorphic_formula C r hπ μ μ₀ Q' hQ' hV hμ
    hr h0 hadd h4 hlevel hκ hweights S' hS'
  have hevent (φ : M) (v : V) (z : ℂ) :
      (fun w ↦ (S w φ) v) =ᶠ[𝓝[≠] z]
        (fun w ↦ (normalizedWeylFactor Q (w / ((1 - κ : ℝ) : ℂ)) φ) v) := by
    have hh := hformula (e φ) v z
    have hconj (L : Module.End ℂ M) : e.conjRingEquiv L (e φ) = e (L φ) := by
      change e (L (e.symm (e φ))) = e (L φ)
      rw [e.symm_apply_apply]
    change (fun w ↦ ((e.conjRingEquiv (S w)) (e φ)) v) =ᶠ[𝓝[≠] z]
      (fun w ↦ (1 + w / ((1 - κ : ℝ) : ℂ))⁻¹ •
        ((e φ) v + (w / ((1 - κ : ℝ) : ℂ)) • ((e.conjRingEquiv Q) (e φ)) v)) at hh
    simp_rw [hconj] at hh
    exact hh
  refine ⟨hevent, ?_⟩
  intro z hden hcont
  ext φ v
  have hfactor : ContinuousAt
      (fun w : ℂ ↦ (normalizedWeylFactor Q (w / ((1 - κ : ℝ) : ℂ)) φ) v) z := by
    change ContinuousAt (fun w : ℂ ↦ (1 + w / ((1 - κ : ℝ) : ℂ))⁻¹ •
      (φ v + (w / ((1 - κ : ℝ) : ℂ)) • (Q φ) v)) z
    exact ((continuousAt_const.add (continuousAt_id.div_const _)).inv₀ hden).smul
      (continuousAt_const.add ((continuousAt_id.div_const _).smul continuousAt_const))
  exact tendsto_nhds_unique_of_eventuallyEq
    ((hcont φ v).tendsto.mono_left nhdsWithin_le_nhds)
    (hfactor.tendsto.mono_left nhdsWithin_le_nhds) (hevent φ v z)

/-- The three ordinary eigenvalue formulas in Proposition 13.18.
The metaplectic scalar is written with the original coroot parameter.

Blueprint: unitary_shimura.petite_simple_intertwiner
-/
theorem petite_simple_factor_eigenvalues {F : Type*} [AddCommGroup F] [Module ℂ F]
    (Q : Module.End ℂ F) (z : ℂ) (φ : F) :
    (1 + z ≠ 0 → Q φ = φ → normalizedWeylFactor Q z φ = φ) ∧
    (Q φ = -φ → normalizedWeylFactor Q z φ = ((1 - z) / (1 + z)) • φ) ∧
    (Q φ = -φ → normalizedWeylFactor Q (2 * z) φ =
      (((1 / 2 : ℂ) - z) / ((1 / 2 : ℂ) + z)) • φ) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hden hφ
    have hh := normalizedWeylFactor_apply_eigenvector Q z 1 φ (by simpa using hφ)
    simpa [hden] using hh
  · intro hφ
    have hh := normalizedWeylFactor_apply_eigenvector Q z (-1) φ (by simpa using hφ)
    simpa [sub_eq_add_neg] using hh
  · intro hφ
    have hh := normalizedWeylFactor_apply_eigenvector Q (2 * z) (-1) φ
      (by simpa using hφ)
    rw [hh]
    congr 1
    by_cases hden : (1 / 2 : ℂ) + z = 0
    · have hz : z = -(1 / 2 : ℂ) := by linear_combination hden
      rw [hz]
      norm_num
    · have hden' : (1 : ℂ) + 2 * z ≠ 0 := by
        intro he
        apply hden
        linear_combination (1 / 2 : ℂ) * he
      field_simp
      <;> ring

end Langlands.RealCoveringGroups
