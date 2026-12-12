import LanglandsLean.RepresentationTheory.RealCoveringGroups.RootBaseRegularDirection
import LanglandsLean.AlgebraicGroups.RootData.SplitCartanLieBasis
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ExponentialSubgroupDifferentialImage
import LieGroups.HomomorphismUniqueness
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OpenSubgroupInductionRestriction
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SemisimpleRootNormalization
import LanglandsLean.RepresentationTheory.RealCoveringGroups.Sl2LieAlgebra

/-! # Subgroup images for the original Levi factor homomorphisms -/

noncomputable section

open LieAlgebra LieAlgebra.IsKilling LieGroups LieModule RealCoveringGroup
open scoped ContDiff Manifold

namespace Langlands.RealCoveringGroups

local notation "Chart" E:arg => 𝓘(ℝ, E)
local notation "sl" => SpecialLinear.sl (Fin 2) ℝ


local instance originalLeviSubgroupImageFinite {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace G] [ChartedSpace E G] [Group G] :
    FiniteDimensional ℝ (GroupLieAlgebra (Chart E) G) :=
  inferInstanceAs (FiniteDimensional ℝ E)

section RankOne

variable
    {E F J T G H C : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup J] [NormedSpace ℝ J] [CompleteSpace J] [FiniteDimensional ℝ J]
    [NormedAddCommGroup T] [NormedSpace ℝ T] [CompleteSpace T]
    [Group G] [TopologicalSpace G] [T2Space G] [IsTopologicalGroup G]
    [ChartedSpace E G] [LieGroup (Chart E) ∞ G] [IsKilling ℝ (GroupLieAlgebra (Chart E) G)]
    [Group H] [TopologicalSpace H] [T2Space H] [ChartedSpace F H] [LieGroup (Chart F) ∞ H]
    [IsKilling ℝ (GroupLieAlgebra (Chart F) H)]
    [Group C] [TopologicalSpace C] [DiscreteTopology C]
    (A : Subgroup G) [ChartedSpace J A] [LieGroup (Chart J) ∞ A]
    (m : A →* C) (hm : Continuous m) [ConnectedSpace m.ker]
    (B : Subgroup H) [ChartedSpace T B] [LieGroup (Chart T) ∞ B]
    (hAs : ContMDiff (Chart J) (Chart E) ∞ A.subtype)
    (hBs : ContMDiff (Chart T) (Chart F) ∞ B.subtype)
    (p : G →* H) (hp : ContMDiff (Chart E) (Chart F) ∞ p)
    (θ : MulAut G) (η : MulAut H)
    (hθ : ContMDiff (Chart E) (Chart E) ∞ θ) (hθi : ContMDiff (Chart E) (Chart E) ∞ θ.symm)
    (hη : ContMDiff (Chart F) (Chart F) ∞ η) (hηi : ContMDiff (Chart F) (Chart F) ∞ η.symm)
    (a : LieSubalgebra ℝ (GroupLieAlgebra (Chart E) G)) [a.IsCartanSubalgebra]
    [IsTriangularizable ℝ a (GroupLieAlgebra (Chart E) G)]
    (Δ : (rootSystem a).Base) (Y : a) (hY : ∀ i : Δ.support, 0 < i.val.val Y)
    (b : LieSubalgebra ℝ (GroupLieAlgebra (Chart F) H)) [b.IsCartanSubalgebra]
    (Z : b) (j : Δ.support → b.root) (hZ : ∀ i, 0 < (j i).val Z)
    (ψ : Δ.support → sl →ₗ⁅ℝ⁆ GroupLieAlgebra (Chart E) G)
    (φ : b.root → sl →ₗ⁅ℝ⁆ GroupLieAlgebra (Chart F) H)
    (hψ : ∀ i, ψ i ≠ 0)
    (hψE : ∀ i, ψ i sl2E ∈ rootSpace a (i.val.val : a → ℝ))
    (hψF : ∀ i, ψ i sl2F ∈ rootSpace a (-i.val.val : Weight ℝ a (GroupLieAlgebra (Chart E) G)))
    (hφH : ∀ i, φ i sl2H = (IsKilling.coroot i.val : GroupLieAlgebra (Chart F) H))
    (hφE : ∀ i, φ i sl2E ∈ weightSpace (GroupLieAlgebra (Chart F) H) (i.val : b → ℝ))
    (hψτ : ∀ i X, ψ i (sl2NegativeTranspose X) =
      mulAutDifferential θ hθ hθi (ψ i X))
    (hφτ : ∀ i X, φ i (sl2NegativeTranspose X) =
      mulAutDifferential η hη hηi (φ i X))
    (hdiff : ∀ i X, homLieHom p hp (ψ i X) = φ (j i) X)
    (hA : (homLieHom A.subtype hAs).toLinearMap.range ≤ a.toSubmodule ⊔
      (⨆ α : {α : a.root // 0 < α.val Y}, (rootSpace a α.val.val).toSubmodule))
    (hB : b.toSubmodule ⊔
      (⨆ β : {β : b.root // 0 < β.val Z}, (rootSpace b β.val.val).toSubmodule) ≤
      (homLieHom B.subtype hBs).toLinearMap.range)

include hm hY hZ hψ hψE hψF hφH hφE hψτ hφτ hdiff hA hB in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1800000 in
/-- The rank-one identities compare the coroots and the inducing
subgroups. For a connected source they identify the composites with
the two Cartan involutions on the whole group.

Blueprint: unitary_shimura.imaginary_parameter_group_centralizer
-/
theorem originalLeviFactor_subgroup_images_and_coroots_of_rankOne [ConnectedSpace G] :
    a ≤ b.comap (homLieHom p hp) ∧ (m.ker.map A.subtype).map p ≤ B ∧
      p.comp θ.toMonoidHom = η.toMonoidHom.comp p ∧
      (∀ i : Δ.support,
        homLieHom p hp ((rootSystem a).coroot i : GroupLieAlgebra (Chart E) G) =
          (IsKilling.coroot (j i).val : GroupLieAlgebra (Chart F) H)) ∧
      ∀ i X, homLieHom p hp (ψ i X) = φ (j i) X := by
  let dB := homLieHom B.subtype hBs
  let dp := homLieHom p hp
  have hH (i : Δ.support) : ψ i sl2H = ((rootSystem a).coroot i : GroupLieAlgebra (Chart E) G) :=
    (sl2Hom_imageTriple (ψ i) (hψ i)).h_eq_coroot (a.isNonZero_coe_root i.val) (hψE i) (hψF i)
  have hcoroot (i : Δ.support) :
      dp ((rootSystem a).coroot i : GroupLieAlgebra (Chart E) G) =
        (IsKilling.coroot (j i).val : GroupLieAlgebra (Chart F) H) := by
    rw [← hH i, hdiff, hφH]
  have htr (i : Δ.support) : IsSl2Triple
      ((rootSystem a).coroot i : GroupLieAlgebra (Chart E) G) (ψ i sl2E) (ψ i sl2F) :=
    hH i ▸ sl2Hom_imageTriple (ψ i) (hψ i)
  have hcartan : a ≤ b.comap dp := by
    let S := b.toSubmodule.comap (dp.toLinearMap.comp a.toSubmodule.subtype)
    have hs : Submodule.span ℝ (Set.range Δ.toCoweightBasis) ≤ S := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      change dp ((Δ.toCoweightBasis i : a) : GroupLieAlgebra (Chart E) G) ∈ b
      rw [Δ.toCoweightBasis_apply, hcoroot]
      exact (IsKilling.coroot (j i).val).property
    rw [Module.Basis.span_eq] at hs
    exact fun x hx ↦ hs (show (⟨x, hx⟩ : a) ∈ (⊤ : Submodule ℝ a) from Submodule.mem_top)
  have hcartanB : a ≤ dB.range.comap dp := by
    intro x hx
    change dp x ∈ dB.toLinearMap.range
    exact hB (Submodule.mem_sup_left (hcartan hx))
  have hsimple (i : Δ.support) : dp (ψ i sl2E) ∈ dB.range := by
    rw [hdiff]
    have hi : (rootSpace b (j i).val).toSubmodule ≤ dB.toLinearMap.range :=
      (le_iSup (fun β : {β : b.root // 0 < β.val Z} ↦
        (rootSpace b β.val.val).toSubmodule) ⟨j i, hZ i⟩).trans (le_sup_right.trans hB)
    exact hi (weightSpace_le_genWeightSpace _ _ (hφE (j i)))
  have hτ (i : Δ.support) (X : sl) :
      dp (homLieHom θ.toMonoidHom hθ (ψ i X)) = homLieHom η.toMonoidHom hη (dp (ψ i X)) := by
    change dp (mulAutDifferential θ hθ hθi (ψ i X)) = mulAutDifferential η hη hηi (dp (ψ i X))
    rw [← hψτ i X, hdiff i (sl2NegativeTranspose X), hdiff i X, hφτ]
  refine ⟨hcartan, ?_, ?_, hcoroot, hdiff⟩
  · let : Fact (IsOpen (m.ker : Set A)) := ⟨(isOpen_discrete {1}).preimage hm⟩
    let : ChartedSpace J m.ker := openSubgroupChartedSpace m.ker
    let : LieGroup (Chart J) ∞ m.ker := openSubgroupLieGroup (Chart J) m.ker
    let u := A.subtype.comp m.ker.subtype
    let O : TopologicalSpace.Opens A := ⟨(m.ker : Set A), Fact.out⟩
    have hi : ContMDiff (Chart J) (Chart J) ∞ (m.ker.subtype : m.ker → A) :=
      contMDiff_subtype_val (U := O)
    have hu : ContMDiff (Chart J) (Chart E) ∞ u := hAs.comp hi
    have hU : (homLieHom u hu).toLinearMap.range ≤ a.toSubmodule ⊔
        (⨆ α : {α : a.root // 0 < α.val Y}, (rootSpace a α.val.val).toSubmodule) :=
      (by
        rw [homLieHom_comp m.ker.subtype A.subtype hi hAs]
        exact (LinearMap.range_comp_le_range _ _).trans hA)
    let S := dB.range.comap dp
    have hpos (α : {α : a.root // 0 < α.val Y}) :
        (rootSpace a α.val.val).toSubmodule ≤ S.toSubmodule :=
      Langlands.RootData.positive_rootSpace_le_of_simpleRootVectors_mem Δ S
        (fun i ↦ ψ i sl2E) (fun i ↦ ψ i sl2F) htr hψE hψF hsimple
        ((rootBase_isPos_iff_of_positive_on_support (rootSystem a) Δ
          (Module.Dual.eval ℝ a Y) (fun i hi ↦ hY ⟨i, hi⟩) α.val).mpr α.property)
    have hUS : (homLieHom u hu).toLinearMap.range ≤ S.toSubmodule :=
      hU.trans (sup_le hcartanB (iSup_le hpos))
    have hR : (p.comp u).range ≤ B := by
      apply range_le_subgroup_of_differential_of_connected B hBs (p.comp u) (hp.comp hu)
      rw [LieGroups.homLieHom_comp u p hu hp]
      rintro _ ⟨X, rfl⟩
      exact hUS ⟨X, rfl⟩
    rintro _ ⟨x, ⟨z, hz, rfl⟩, rfl⟩
    exact hR ⟨⟨z, hz⟩, rfl⟩
  · apply hom_eq_of_homLieHom_eq (p.comp θ.toMonoidHom)
      (η.toMonoidHom.comp p) (hp.comp hθ) (hη.comp hp)
    rw [homLieHom_comp θ.toMonoidHom p hθ hp, homLieHom_comp p η.toMonoidHom hp hη]
    let U := dp.comp (homLieHom θ.toMonoidHom hθ)
    let V := (homLieHom η.toMonoidHom hη).comp dp
    change U = V
    apply LieHom.ext
    intro X
    have hX : X ∈ LieSubalgebra.lieSpan ℝ _
        (Set.range (fun i ↦ ψ i sl2E) ∪ Set.range (fun i ↦ ψ i sl2F)) := by
      rw [Langlands.RootData.lieSpan_simpleRootVectors_eq_top Δ
        (fun i ↦ ψ i sl2E) (fun i ↦ ψ i sl2F) htr hψE hψF]
      trivial
    induction hX using LieSubalgebra.lieSpan_induction with
    | mem x hx =>
      rcases hx with ⟨i, rfl⟩ | ⟨i, rfl⟩
      · exact hτ i sl2E
      · exact hτ i sl2F
    | zero => simp only [map_zero]
    | add _ _ _ _ hx hy => simp only [map_add, hx, hy]
    | smul _ _ _ hx => simp only [map_smul, hx]
    | lie _ _ _ _ hx hy => simp only [U.map_lie, V.map_lie, hx, hy]

end RankOne

end Langlands.RealCoveringGroups
