import LanglandsLean.RepresentationTheory.RealCoveringGroups.ActualPositiveCartanImage

/-! Home: `unitary_shimura.associated_root_datum_and_cartan_image`. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Scheme Opposite Module
open Langlands.AlgebraicGeometry Langlands.Tori
open scoped CategoryTheory.MonObj ContDiff Manifold
namespace Langlands.RealCoveringGroups
local notation "R" => CommRingCat.of ℝ
local notation "S" => Spec R
local notation "pt" => specOver ℝ ℝ
local notation "Model" Q:arg => (Fin (realPointsDimension (Over.left (Grp.X Q))) → ℝ)
local notation "Chart" Q:arg => 𝓘(ℝ, Model Q)
local instance actualCorootPosOver (A : Grp (Over S)) : A.X.left.Over S := ⟨A.X.hom⟩
local instance actualCorootPosGrp (A : Grp (Over S)) : GrpObj (A.X.left.asOver S) := A.grp
local instance actualCorootPosTopology (A : Grp (Over S)) : TopologicalSpace (pt ⟶ A.X) := realPointsTopology A.X.left
local instance actualCorootPosCharts (A : Grp (Over S)) [IsAffine A.X.left] [Smooth (A.X.left ↘ S)] :
    ChartedSpace (Model A) (pt ⟶ A.X) := realPointsChartedSpace A.X.left
local instance actualCorootPosLie (A : Grp (Over S)) [IsAffine A.X.left] [Smooth (A.X.left ↘ S)] :
    LieGroup (Chart A) ∞ (pt ⟶ A.X) := realPoints_lieGroup A.X.left
local instance actualCorootPosComm (A : Grp (Over S)) [IsCommMonObj A.X] : CommGroup (CocharacterGroup R A) :=
  inferInstanceAs (CommGroup (𝔾ₘ R ⟶ A))
local instance actualCorootPosTopGroup (A : Grp (Over S)) [IsAffine A.X.left] :
    IsTopologicalGroup (pt ⟶ A.X) := realPoints_isTopologicalGroup (G := A.X.left)
/-- A linear equivalence detecting a spanning family proves the original
family spans, without assuming the conclusion on the original space. -/
theorem span_eq_top_of_equiv_spanning_family
    {V W I : Type*} [AddCommGroup V] [AddCommGroup W] [Module ℝ V] [Module ℝ W]
    (e : V ≃ₗ[ℝ] W) (v : I → V) (w : I → W)
    (hw : Submodule.span ℝ (Set.range w) = ⊤) (he : ∀ i, e (v i) = w i) :
    Submodule.span ℝ (Set.range v) = ⊤ := by
  have hm : (Submodule.span ℝ (Set.range v)).map e.toLinearMap = ⊤ := by
    rw [Submodule.map_span]
    have hr : e.toLinearMap '' Set.range v = Set.range w := by
      ext x
      constructor
      · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
        exact ⟨i, (he i).symm⟩
      · rintro ⟨i, rfl⟩
        exact ⟨v i, ⟨i, rfl⟩, he i⟩
    rw [hr, hw]
  apply top_unique
  intro x _
  have hx : e x ∈ (Submodule.span ℝ (Set.range v)).map e.toLinearMap := hm ▸ trivial
  obtain ⟨y, hy, hxy⟩ := hx
  rwa [e.injective hxy] at hy

variable {I' X' Y' L I V : Type*} [AddCommGroup X'] [AddCommGroup Y']
  [AddCommGroup L] [AddCommGroup V] [Module ℝ V]
  {D' : RootDatum I' X' Y'} {G' : Grp (Over S)} {T' : Subobject G'}
  {A : Grp (Over S)}
local notation "Torus" T:arg => Subobject.underlying.obj T

set_option backward.isDefEq.respectTransparency false in
/-- Positive surjectivity follows from the actual coroot tangent comparison,
the even-pairing lattice image and the prescribed source cocharacters. -/
theorem actual_positiveCartan_image_of_coroot_comparison
    [IsAffine A.X.left] [Smooth (A.X.left ↘ S)] [IsCommMonObj A.X]
    [IsAffine (Torus T').X.left] [Smooth ((Torus T').X.left ↘ S)]
    (d' : SplitRealRootDatum D' G' T') (hA : IsSplitTorus ℝ A)
    (f : Torus T' ⟶ A) (κ : L →ₗ[ℤ] Additive (CocharacterGroup R A))
    (ψ : Y' →ₗ[ℤ] L) (B : LinearMap.BilinForm ℤ L)
    (hψ : ∀ x, x ∈ ψ.range ↔ ∀ y, (2 : ℤ) ∣ B x y)
    (hf : ∀ y, d'.cocharacter y ≫ f = (κ (ψ y)).toMul)
    (v : I → L) (w : I → V) (eA : Model A ≃ₗ[ℝ] V)
    (hw : Submodule.span ℝ (Set.range w) = ⊤)
    (he : ∀ i, eA (cocharacterTangent (κ (v i)).toMul) = w i) :
    (Subgroup.connectedComponentOfOne (pt ⟶ (Torus T').X)).map
      ((yonedaGrp.map f).app (op pt)).hom = Subgroup.connectedComponentOfOne (pt ⟶ A.X) := by
  apply actual_positiveCartan_image_of_twice_lifts d'.split hA f κ v
  · exact span_eq_top_of_equiv_spanning_family eA _ w hw he
  · intro i
    obtain ⟨y, hy⟩ := two_smul_mem_range_of_even_pairing_range ψ B hψ (v i)
    refine ⟨d'.cocharacter y, ?_⟩
    rw [hf, hy]
end Langlands.RealCoveringGroups
