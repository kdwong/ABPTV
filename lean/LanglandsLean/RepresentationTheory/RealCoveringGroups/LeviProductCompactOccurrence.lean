import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactCoinductionExactness
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PseudosphericalRestrictionClasses
import LanglandsLean.RepresentationTheory.RealCoveringGroups.DistinguishedInducedConstituent
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RepresentationTheory.Maschke

/-!
# The compact type selected by a Levi Cartan summand

Home entry: `unitary_shimura.tensor_product_irreducibility`.
-/

noncomputable section

open Representation
open scoped ContDiff Manifold

namespace Langlands.RealCoveringGroups

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2100000 in
/-- Every finite Cartan summand of a smooth compact representation
of level at most one half extends on its given carrier. The
extension is a subrepresentation of the given compact action.

Blueprint: unitary_shimura.tensor_product_irreducibility
-/
theorem exists_compactExtension_of_cartanEmbedding
    {E H K M U V J : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H}
    [Group K] [TopologicalSpace K] [ChartedSpace H K] [Group M] [Finite M]
    [AddCommGroup U] [Module ℂ U] [Module ℝ U] [IsScalarTower ℝ ℂ U] [Module.Finite ℂ U]
    [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V] [Module.Finite ℂ V]
    (i : M →* K) (κ : Representation ℂ K V)
    (hκ : IsSmoothFiniteRepresentation (I := I) inferInstance κ)
    (rot : J → ℝ → K) (hs : ∀ j, ContMDiff 𝓘(ℝ, ℝ) I ∞ (rot j))
    (h₀ : ∀ j, rot j 0 = 1) (hmul : ∀ j s t, rot j (s + t) = rot j s * rot j t)
    (hper : ∀ j, rot j (4 * Real.pi) = 1)
    (hgen : Subgroup.closure (Set.range fun z : J × ℝ ↦ rot z.1 z.2) = ⊤)
    (hκlevel : HasRepresentationLevelAtMost inferInstance κ hκ
      (fun j ↦ rootCompactGenerator (I := I) (rot j) (h₀ j)) (1 / 2))
    (m : J → M) (hm : ∀ j, i (m j) = rot j Real.pi)
    (τ : Representation ℂ M U) (a : IntertwiningMap τ (κ.comp i)) (ha : Function.Injective a) :
    ∃ (μ : Representation ℂ K U) (hμ : IsSmoothFiniteRepresentation (I := I) inferInstance μ),
      μ.comp i = τ ∧
      HasRepresentationLevelAtMost inferInstance μ hμ
        (fun j ↦ rootCompactGenerator (I := I) (rot j) (h₀ j)) (1 / 2) ∧
      ∃ b : IntertwiningMap μ κ, b.toLinearMap = a.toLinearMap := by
  let a₀ := IntertwiningMap.equivLinearMapAsModule τ (κ.comp i) a
  have ha₀ : Function.Injective a₀ := ha
  obtain ⟨r₀, hr₀⟩ := MonoidAlgebra.exists_leftInverse_of_injective a₀
    (LinearMap.ker_eq_bot.mpr ha₀)
  let r := (IntertwiningMap.equivLinearMapAsModule (κ.comp i) τ).symm r₀
  have hr (u : U) : r (a u) = u := DFunLike.congr_fun hr₀ u
  let F := a.toLinearMap.comp r.toLinearMap
  have hends (j : J) (v : V) : F (κ (rot j Real.pi) v) = κ (rot j Real.pi) (F v) := by
    rw [← hm]
    change a (r ((κ.comp i) (m j) v)) = (κ.comp i) (m j) (a (r v))
    rw [r.isIntertwining, a.isIntertwining]
  have hF := intertwines_of_pseudospherical_rotation_endpoints
    inferInstance inferInstance κ κ hκ hκ rot hs h₀ hmul hper hκlevel.2 hκlevel.2 hgen F hends
  let T (k : K) : Module.End ℂ U := r.toLinearMap.comp ((κ k).comp a.toLinearMap)
  have hT (k : K) (u : U) : a (T k u) = κ k (a u) := by
    have h := hF k (a u)
    change a (r (κ k (a u))) = κ k (a (r (a u))) at h
    rw [hr] at h
    exact h
  let μ : Representation ℂ K U :=
    { toFun := T
      map_one' := by
        ext u
        apply ha
        simp only [hT, map_one, Module.End.one_apply]
      map_mul' := fun k l ↦ by
        ext u
        apply ha
        rw [Module.End.mul_apply, hT, hT, hT, map_mul, Module.End.mul_apply] }
  have hμa (k : K) (u : U) : a (μ k u) = κ k (a u) := hT k u
  let b : IntertwiningMap μ κ := ⟨a.toLinearMap, fun k ↦ LinearMap.ext (hμa k)⟩
  let hμ := isSmoothFiniteRepresentation_of_injective_intertwiner b ha
    inferInstance inferInstance hκ
  refine ⟨μ, hμ, ?_, hκlevel.of_injective_intertwining b ha, b, rfl⟩
  apply MonoidHom.ext
  intro x
  apply LinearMap.ext
  intro u
  apply ha
  rw [show (μ.comp i) x = μ (i x) from rfl, hμa]
  exact (a.isIntertwining τ (κ.comp i) x u).symm

/-- A prescribed compact occurrence of multiplicity one lifts through
the numerator of any quotient containing the type. Its image in the
quotient is an injective occurrence of the same irreducible type.

Blueprint: unitary_shimura.tensor_product_irreducibility
-/
theorem exists_injective_compact_lift_of_multiplicity_one
    {E H K U V S Q : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [Group K] [TopologicalSpace K] [ChartedSpace H K] [IsTopologicalGroup K]
    [T2Space K] [CompactSpace K]
    [AddCommGroup U] [Module ℂ U] [Module ℝ U] [IsScalarTower ℝ ℂ U] [Module.Finite ℂ U]
    [AddCommGroup S] [Module ℂ S] [Module ℝ S] [IsScalarTower ℝ ℂ S]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup Q] [Module ℂ Q]
    {μ : Representation ℂ K U} [IsIrreducible μ]
    {ρ : Representation ℂ K V} {η : Representation ℂ K S} {τ : Representation ℂ K Q}
    (hμ : IsSmoothFiniteRepresentation (I := I) inferInstance μ)
    (hη : IsSmoothLocallyFinite (I := I) η)
    (j : η.IntertwiningMap ρ) (hj : Function.Injective j)
    (q : η.IntertwiningMap τ) (hq : Function.Surjective q)
    (f : μ.IntertwiningMap ρ) (hf : f ≠ 0)
    (hdim : Module.finrank ℂ (μ.IntertwiningMap ρ) = 1)
    (b : μ.IntertwiningMap τ) (hb : b ≠ 0) :
    ∃ a : μ.IntertwiningMap η, j.comp a = f ∧ Function.Injective (q.comp a) := by
  obtain ⟨a, ha⟩ := exists_intertwining_lift_of_smoothLocallyFinite hμ hη q hq b
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' f hf).mp hdim (j.comp a)
  have hca (u : U) : c • f u = j (a u) := DFunLike.congr_fun hc u
  have hc₀ : c ≠ 0 := by
    intro hz
    apply hb
    ext u
    have hu := hca u
    rw [hz, zero_smul] at hu
    change b u = 0
    rw [← ha u, hj (hu.symm.trans (map_zero j).symm), map_zero]
  refine ⟨c⁻¹ • a, ?_, ?_⟩
  · ext u
    change j (c⁻¹ • a u) = f u
    rw [map_smul, ← hca u,
      smul_smul, inv_mul_cancel₀ hc₀, one_smul]
  · have he : q.comp (c⁻¹ • a) = c⁻¹ • b := by
      ext u
      change q (c⁻¹ • a u) = c⁻¹ • b u
      rw [map_smul, ha]
    rw [he]
    exact (IsIrreducible.injective_or_eq_zero _).resolve_right (smul_ne_zero (inv_ne_zero hc₀) hb)

attribute [local instance 100] LieRing.ofAssociativeRing

local instance orbitNumeratorAddCommGroup
    {K g V : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g]
    [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ K V}
    {d : g →ₗ⁅ℂ⁆ Module.End ℂ V} (S : Submodule (jointActionAlgebra ρ d) V) :
    AddCommGroup S := Submodule.addCommGroup (R := jointActionAlgebra ρ d) S

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
/-- A compact orbit of multiplicity one lifts to a distinguished
numerator and remains injective in the simple quotient.

Blueprint: unitary_shimura.tensor_product_irreducibility
-/
theorem exists_distinguishedJointNumerator_lift_of_occurrence
    {E H K g U V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [Group K] [TopologicalSpace K] [ChartedSpace H K] [IsTopologicalGroup K]
    [T2Space K] [CompactSpace K] [LieRing g] [LieAlgebra ℂ g]
    [AddCommGroup U] [Module ℂ U] [Module ℝ U] [IsScalarTower ℝ ℂ U] [Module.Finite ℂ U]
    [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]
    (ρ : Representation ℂ K V) (d : g →ₗ⁅ℂ⁆ Module.End ℂ V)
    (μ : Representation ℂ K U) [IsIrreducible μ]
    (hμ : IsSmoothFiniteRepresentation (I := I) inferInstance μ)
    (hρ : IsSmoothLocallyFinite (I := I) ρ)
    (hD : HasDistinguishedJointTypeSubquotient μ ρ d)
    (A : μ.IntertwiningMap ρ) (hA : A ≠ 0)
    (hm : Module.finrank ℂ (μ.IntertwiningMap ρ) = 1) :
    let R := jointActionAlgebra ρ d
    let κ := jointActionCompactHom ρ d
    ∃ (S : Submodule R V) (N : Submodule R S)
      (f : μ.IntertwiningMap (algebraActionRepresentation κ S)),
      IsSimpleModule R (S ⧸ N) ∧ (∀ v, (f v : V) = A v) ∧
      Function.Injective (fun v ↦ N.mkQ (f v)) := by
  intro R κ
  obtain ⟨S, N, hS, hQ, _⟩ := hD
  let η := algebraActionRepresentation κ S
  let π := algebraActionRepresentation κ (S ⧸ N)
  have hpos : 0 < Module.finrank ℂ (μ.IntertwiningMap π) := hQ.symm ▸ Nat.zero_lt_one
  let : Module.Finite ℂ (μ.IntertwiningMap π) := Module.finite_of_finrank_pos hpos
  obtain ⟨b, hb⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hpos
  let j : η.IntertwiningMap ρ := ⟨S.subtype.restrictScalars ℂ, fun _ ↦ rfl⟩
  let q : η.IntertwiningMap π := algebraActionIntertwiner κ N.mkQ
  have hj : Function.Injective j := Subtype.val_injective
  have hq : Function.Surjective q := N.mkQ_surjective
  obtain ⟨f, hf, hfi⟩ := exists_injective_compact_lift_of_multiplicity_one hμ
    (hρ.of_injective j hj) j hj q hq A hA hm b hb
  exact ⟨S, N, f, hS, fun v ↦ DFunLike.congr_fun hf v, hfi⟩

attribute [local instance] complexModuleReal complexModuleScalarTower

end Langlands.RealCoveringGroups
