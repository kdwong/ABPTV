import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeATwoBlockLeviSubgroups
import TauCeti.Geometry.Lie.AutomaticSmoothness

/-! # The Borel and orthogonal Lie subgroups of the two-block Levi -/

noncomputable section

open Matrix Topology
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

attribute [local instance] LieRing.ofAssociativeRing
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

private theorem lieGroup_prod_modelWithCornersSelf
    {U V H K : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [Group H] [Group K]
    [TopologicalSpace H] [TopologicalSpace K] [ChartedSpace U H] [ChartedSpace V K]
    [LieGroup 𝓘(ℝ, U) ∞ H] [LieGroup 𝓘(ℝ, V) ∞ K] :
    let _ : ChartedSpace (U × V) (H × K) := prodChartedSpace U H V K
    LieGroup 𝓘(ℝ, U × V) ∞ (H × K) := by
  intro _
  rw [modelWithCornersSelf_prod]
  exact Prod.instLieGroup (I := 𝓘(ℝ, U)) (I' := 𝓘(ℝ, V))

variable {J A D : Type*} [Fintype J] [LinearOrder J]
  [Fintype A] [LinearOrder A] [Fintype D] [LinearOrder D]

local notation "m[" e "]" => typeATwoBlockWeights (e)
local notation "Levi[" e "]" => typeAParabolicLeviSubgroup m[e]
local notation "K[" X "]" => typeAGeneralLinearOrthogonalSubgroup (X)
local notation "B[" X "]" => typeAUpperTriangularSubgroup (X)
local notation "Kₗ[" e "]" => ((K[J]).comap (Levi[e]).subtype)
local notation "Bₗ[" e "]" => ((B[J]).comap (Levi[e]).subtype)
local notation "Tₖ[" X "]" => ↥(LieSubalgebra.toSubmodule (LieAlgebra.Orthogonal.so (X) ℝ))
local notation "Tᵦ[" X "]" => ↥(Matrix.blockTriangularSubalgebra ℝ ℝ (id : (X) → (X)))
local notation "Tₗ[" e "]" => ↥(Matrix.blockTriangularSubalgebra ℝ ℝ (fun i : J ↦ -m[e] i) ⊓
  Matrix.blockTriangularSubalgebra ℝ ℝ (fun i : J ↦ -(-m[e] i)))
local notation "Iₗ[" e "]" => 𝓘(ℝ, Tₗ[e])
local notation "Iₖ" => 𝓘(ℝ, Tₖ[A] × Tₖ[D])
local notation "Iᵦ" => 𝓘(ℝ, Tᵦ[A] × Tᵦ[D])

/-- The matrix Levi and the original product are diffeomorphic.

Blueprint: unitary_shimura.type_a_two_block_levi_charts
-/
theorem contMDiff_typeATwoBlockLeviMulEquiv (e : J ≃ A ⊕ D) :
    let _ : ChartedSpace Tₗ[e] Levi[e] := typeAParabolicLeviChartedSpace m[e]
    ContMDiff (𝓘(ℝ, Matrix A A ℝ).prod 𝓘(ℝ, Matrix D D ℝ)) Iₗ[e] ∞
      (typeATwoBlockLeviMulEquiv e) ∧
    ContMDiff Iₗ[e] (𝓘(ℝ, Matrix A A ℝ).prod 𝓘(ℝ, Matrix D D ℝ)) ∞
      (typeATwoBlockLeviMulEquiv e).symm := by
  intro _
  let := lieGroup_typeAParabolicLevi m[e]
  exact ⟨TauCeti.Lie.contMDiff_of_continuous_monoidHom (typeATwoBlockLeviMulEquiv e)
      (typeATwoBlockLeviHomeomorph e).continuous,
    TauCeti.Lie.contMDiff_of_continuous_monoidHom (typeATwoBlockLeviMulEquiv e).symm
      (typeATwoBlockLeviHomeomorph e).symm.continuous⟩

/-- The compact Levi atlas is the product of the two original Cayley
atlases transported to the original intersection.

Blueprint: unitary_shimura.type_a_two_block_levi_charts
-/
@[instance_reducible]
def typeATwoBlockLeviCompactChartedSpace (e : J ≃ A ⊕ D) (a : A) (d : D) :
    ChartedSpace (Tₖ[A] × Tₖ[D]) Kₗ[e] := by
  let _ : ChartedSpace Tₖ[A] K[A] := typeAOrthogonalChartedSpace a
  let _ : ChartedSpace Tₖ[D] K[D] := typeAOrthogonalChartedSpace d
  let _ : ChartedSpace (Tₖ[A] × Tₖ[D]) (K[A] × K[D]) :=
    prodChartedSpace Tₖ[A] K[A] Tₖ[D] K[D]
  exact localHomeomorphPullbackChartedSpace (V := Tₖ[A] × Tₖ[D])
    (typeATwoBlockLeviCompactEquiv e).symm.toHomeomorph.isLocalHomeomorph

/-- The transported compact atlas is a Lie group atlas.

Blueprint: unitary_shimura.type_a_two_block_levi_charts
-/
theorem lieGroup_typeATwoBlockLeviCompact (e : J ≃ A ⊕ D) (a : A) (d : D) :
    let _ : ChartedSpace (Tₖ[A] × Tₖ[D]) Kₗ[e] := typeATwoBlockLeviCompactChartedSpace e a d
    LieGroup Iₖ ∞ Kₗ[e] := by
  let _ : ChartedSpace Tₖ[A] K[A] := typeAOrthogonalChartedSpace a
  let _ : ChartedSpace Tₖ[D] K[D] := typeAOrthogonalChartedSpace d
  let _ : ChartedSpace (Tₖ[A] × Tₖ[D]) (K[A] × K[D]) :=
    prodChartedSpace Tₖ[A] K[A] Tₖ[D] K[D]
  let := lieGroup_typeAOrthogonal a
  let := lieGroup_typeAOrthogonal d
  let _ : LieGroup Iₖ ∞ (K[A] × K[D]) := lieGroup_prod_modelWithCornersSelf
  exact localHomeomorphPullback_lieGroup (V := Tₖ[A] × Tₖ[D])
    (typeATwoBlockLeviCompactEquiv e).symm.toMulEquiv.toMonoidHom
    (typeATwoBlockLeviCompactEquiv e).symm.toHomeomorph.isLocalHomeomorph

/-- The orthogonal subgroup of the matrix Levi is compact.

Blueprint: unitary_shimura.type_a_two_block_levi_charts
-/
theorem compactSpace_typeATwoBlockLeviCompact (e : J ≃ A ⊕ D) (a : A) (d : D) :
    CompactSpace Kₗ[e] := by
  let := compactSpace_typeAGeneralLinearOrthogonalSubgroup a
  let := compactSpace_typeAGeneralLinearOrthogonalSubgroup d
  exact (typeATwoBlockLeviCompactEquiv e).surjective.compactSpace
    (typeATwoBlockLeviCompactEquiv e).continuous

/-- The inclusions of the actual compact Levi into the Levi and into
the ambient orthogonal group are smooth.

Blueprint: unitary_shimura.type_a_two_block_levi_charts
-/
theorem contMDiff_typeATwoBlockLeviCompact_subtypes
    (e : J ≃ A ⊕ D) (o : J) (a : A) (d : D) :
    let _ : ChartedSpace Tₗ[e] Levi[e] := typeAParabolicLeviChartedSpace m[e]
    let _ : ChartedSpace Tₖ[J] K[J] := typeAOrthogonalChartedSpace o
    let _ : ChartedSpace (Tₖ[A] × Tₖ[D]) Kₗ[e] := typeATwoBlockLeviCompactChartedSpace e a d
    ContMDiff Iₖ Iₗ[e] ∞ (Kₗ[e]).subtype ∧
      ContMDiff Iₖ 𝓘(ℝ, Tₖ[J]) ∞ ((Levi[e]).subtype.subgroupComap K[J]) := by
  intro _ _ _
  let := lieGroup_typeAParabolicLevi m[e]
  let := lieGroup_typeAOrthogonal o
  let := lieGroup_typeATwoBlockLeviCompact e a d
  exact ⟨TauCeti.Lie.contMDiff_of_continuous_monoidHom (Kₗ[e]).subtype continuous_subtype_val,
    TauCeti.Lie.contMDiff_of_continuous_monoidHom ((Levi[e]).subtype.subgroupComap K[J])
      ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)⟩

variable (e : J ≃ A ⊕ D)
  (heA : StrictMono (fun a : A ↦ e.symm (.inl a)))
  (heD : StrictMono (fun d : D ↦ e.symm (.inr d)))

/-- The Levi Borel atlas is the product of the two original upper
triangular atlases transported to the original intersection.

Blueprint: unitary_shimura.type_a_two_block_levi_charts
-/
@[instance_reducible]
def typeATwoBlockLeviBorelChartedSpace
    (e : J ≃ A ⊕ D) (heA : StrictMono (fun a : A ↦ e.symm (.inl a)))
    (heD : StrictMono (fun d : D ↦ e.symm (.inr d))) :
    ChartedSpace (Tᵦ[A] × Tᵦ[D]) Bₗ[e] := by
  let _ : ChartedSpace Tᵦ[A] B[A] := typeAUpperTriangularChartedSpace (J := A)
  let _ : ChartedSpace Tᵦ[D] B[D] := typeAUpperTriangularChartedSpace (J := D)
  let _ : ChartedSpace (Tᵦ[A] × Tᵦ[D]) (B[A] × B[D]) :=
    prodChartedSpace Tᵦ[A] B[A] Tᵦ[D] B[D]
  exact localHomeomorphPullbackChartedSpace (V := Tᵦ[A] × Tᵦ[D])
    (typeATwoBlockLeviBorelEquiv e heA heD).symm.toHomeomorph.isLocalHomeomorph

/-- The transported Borel atlas is a Lie group atlas.

Blueprint: unitary_shimura.type_a_two_block_levi_charts
-/
theorem lieGroup_typeATwoBlockLeviBorel :
    let _ : ChartedSpace (Tᵦ[A] × Tᵦ[D]) Bₗ[e] := typeATwoBlockLeviBorelChartedSpace e heA heD
    LieGroup Iᵦ ∞ Bₗ[e] := by
  let _ : ChartedSpace Tᵦ[A] B[A] := typeAUpperTriangularChartedSpace (J := A)
  let _ : ChartedSpace Tᵦ[D] B[D] := typeAUpperTriangularChartedSpace (J := D)
  let _ : ChartedSpace (Tᵦ[A] × Tᵦ[D]) (B[A] × B[D]) :=
    prodChartedSpace Tᵦ[A] B[A] Tᵦ[D] B[D]
  let := lieGroup_typeAUpperTriangular (J := A)
  let := lieGroup_typeAUpperTriangular (J := D)
  let _ : LieGroup Iᵦ ∞ (B[A] × B[D]) := lieGroup_prod_modelWithCornersSelf
  exact localHomeomorphPullback_lieGroup (V := Tᵦ[A] × Tᵦ[D])
    (typeATwoBlockLeviBorelEquiv e heA heD).symm.toMulEquiv.toMonoidHom
    (typeATwoBlockLeviBorelEquiv e heA heD).symm.toHomeomorph.isLocalHomeomorph

/-- The inclusion of the actual Levi Borel into the Levi is smooth.

Blueprint: unitary_shimura.type_a_two_block_levi_charts
-/
theorem contMDiff_typeATwoBlockLeviBorel_subtype :
    let _ : ChartedSpace Tₗ[e] Levi[e] := typeAParabolicLeviChartedSpace m[e]
    let _ : ChartedSpace (Tᵦ[A] × Tᵦ[D]) Bₗ[e] := typeATwoBlockLeviBorelChartedSpace e heA heD
    ContMDiff Iᵦ Iₗ[e] ∞ (Bₗ[e]).subtype := by
  intro _ _
  let := lieGroup_typeAParabolicLevi m[e]
  let := lieGroup_typeATwoBlockLeviBorel e heA heD
  exact TauCeti.Lie.contMDiff_of_continuous_monoidHom (Bₗ[e]).subtype continuous_subtype_val

/-- The original Levi admits smooth triangular and orthogonal factors.

Blueprint: unitary_shimura.type_a_two_block_levi_charts
-/
theorem exists_typeATwoBlockLeviSmoothFactors (a : A) (d : D) :
    let _ : ChartedSpace Tₗ[e] Levi[e] := typeAParabolicLeviChartedSpace m[e]
    let _ : ChartedSpace (Tᵦ[A] × Tᵦ[D]) Bₗ[e] := typeATwoBlockLeviBorelChartedSpace e heA heD
    let _ : ChartedSpace (Tₖ[A] × Tₖ[D]) Kₗ[e] := typeATwoBlockLeviCompactChartedSpace e a d
    ∃ (b : Levi[e] → Bₗ[e]) (k : Levi[e] → Kₗ[e]),
      ContMDiff Iₗ[e] Iᵦ ∞ b ∧ ContMDiff Iₗ[e] Iₖ ∞ k ∧
        ∀ l, (b l).val * (k l).val = l := by
  intro _ _ _
  let _ : ChartedSpace Tᵦ[A] B[A] := typeAUpperTriangularChartedSpace (J := A)
  let _ : ChartedSpace Tᵦ[D] B[D] := typeAUpperTriangularChartedSpace (J := D)
  let _ : ChartedSpace Tₖ[A] K[A] := typeAOrthogonalChartedSpace a
  let _ : ChartedSpace Tₖ[D] K[D] := typeAOrthogonalChartedSpace d
  let _ : ChartedSpace (Tᵦ[A] × Tᵦ[D]) (B[A] × B[D]) :=
    prodChartedSpace Tᵦ[A] B[A] Tᵦ[D] B[D]
  let _ : ChartedSpace (Tₖ[A] × Tₖ[D]) (K[A] × K[D]) :=
    prodChartedSpace Tₖ[A] K[A] Tₖ[D] K[D]
  let := lieGroup_typeAUpperTriangular (J := A)
  let := lieGroup_typeAUpperTriangular (J := D)
  let := lieGroup_typeAOrthogonal a
  let := lieGroup_typeAOrthogonal d
  let _ : LieGroup Iᵦ ∞ (B[A] × B[D]) := lieGroup_prod_modelWithCornersSelf
  let _ : LieGroup Iₖ ∞ (K[A] × K[D]) := lieGroup_prod_modelWithCornersSelf
  let := lieGroup_typeATwoBlockLeviBorel e heA heD
  let := lieGroup_typeATwoBlockLeviCompact e a d
  obtain ⟨bA, kA, hbA, hkA, hfA⟩ := exists_typeASmoothTriangularOrthogonalFactors a
  obtain ⟨bD, kD, hbD, hkD, hfD⟩ := exists_typeASmoothTriangularOrthogonalFactors d
  let E := typeATwoBlockLeviMulEquiv e
  let B := typeATwoBlockLeviBorelEquiv e heA heD
  let K := typeATwoBlockLeviCompactEquiv e
  let I := 𝓘(ℝ, Matrix A A ℝ).prod 𝓘(ℝ, Matrix D D ℝ)
  have hE : ContMDiff Iₗ[e] I ∞ E.symm := (contMDiff_typeATwoBlockLeviMulEquiv e).2
  have hB : ContMDiff Iᵦ Iᵦ ∞ B :=
    TauCeti.Lie.contMDiff_of_continuous_monoidHom B.toMulEquiv B.continuous
  have hK : ContMDiff Iₖ Iₖ ∞ K :=
    TauCeti.Lie.contMDiff_of_continuous_monoidHom K.toMulEquiv K.continuous
  let b (q : GL A ℝ × GL D ℝ) := (bA q.1, bD q.2)
  let k (q : GL A ℝ × GL D ℝ) := (kA q.1, kD q.2)
  have hb : ContMDiff I Iᵦ ∞ b := by
    rw [modelWithCornersSelf_prod]
    exact (hbA.comp contMDiff_fst).prodMk (hbD.comp contMDiff_snd)
  have hk : ContMDiff I Iₖ ∞ k := by
    rw [modelWithCornersSelf_prod]
    exact (hkA.comp contMDiff_fst).prodMk (hkD.comp contMDiff_snd)
  refine ⟨B ∘ b ∘ E.symm, K ∘ k ∘ E.symm, hB.comp (hb.comp hE), hK.comp (hk.comp hE), ?_⟩
  intro l
  let q := E.symm l
  change E ((bA q.1).val, (bD q.2).val) * E ((kA q.1).val, (kD q.2).val) = l
  rw [← map_mul, Prod.mk_mul_mk, hfA, hfD]
  exact E.apply_symm_apply l

end Langlands.RealCoveringGroups
