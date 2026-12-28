import LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.AdaptedScaling
import LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.LiftCompactBasis
import LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.PairedCoefficients
import LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.PairedDirections
import LanglandsLean.RepresentationTheory.HarishChandra.JacquetModules.RegularFrameAction

/-! # Adapted compact and noncompact directions from the Cartan metric -/

noncomputable section

open Langlands.RealCoveringGroups Module LieAlgebra
open scoped Classical InnerProductSpace

namespace Langlands.HarishChandra.Casimir

open Jacquet

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K g : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g]
  {P : HarishChandraPair K g}

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {J : Type*} [Fintype J] {z : J → P.group.Lie}

set_option maxHeartbeats 3300000 in
/-- Construction of the adapted directions by the spectrum of the square on the compact algebra.

Blueprint: harish_chandra.adapted_directions
-/
theorem adapted_directions (M : CompactRealForm P.group z)
    (U W : Submodule ℝ g) (H : g) (hH : H ∈ W)
    (hU : U = Submodule.span ℝ (Set.range fun j ↦ P.embedding (z j)))
    (hk : ∀ k, ∀ v ∈ U, P.adjoint (M.a k) v ∈ U)
    (hu : ∀ x ∈ U, ∀ y ∈ U, ⁅x,y⁆ ∈ U)
    (hv : ∀ x ∈ U, ∀ y ∈ W, ⁅x,y⁆ ∈ W)
    (hw : ∀ y ∈ W, ⁅H,y⁆ ∈ U)
    (B : InnerProductSpace.Core ℝ g)
    (hd : ∀ x y : g, B.inner ⁅H,x⁆ y = B.inner x ⁅H,y⁆)
    (hi : ∀ k, ∀ x ∈ U, ∀ y ∈ U, B.inner (P.adjoint (M.a k) x) (P.adjoint (M.a k) y) =
      B.inner x y)
    (ha : ∀ v ∈ U, ∀ x ∈ W, ∀ y ∈ W, B.inner x ⁅v,y⁆ = -B.inner ⁅v,x⁆ y) :
    ∃ (I : Type) (_ : Fintype I) (u : I → P.group.Lie) (X : I → g)
      (d a : I → I → I → ℝ) (h : I) (N : CompactRealForm P.group u),
      Set.range N.a = Set.range M.a ∧
      (∀ k : K, ∃ c : I → I → ℂ, (∀ j l, (∑ i, c i j * c i l) = if j = l then 1 else 0) ∧
        ∀ i, P.adjoint k (P.embedding (u i)) = ∑ j, c i j • P.embedding (u j)) ∧
      IsAdapted P u X d a h ∧ (∀ i, X i ∈ W) ∧
      ∀ i, ∃ r : ℝ, 0 ≤ r ∧
        ⁅H,X i - P.embedding (u i)⁆ = (r : ℂ) • (X i - P.embedding (u i)) := by
  let : InnerProductSpace.Core ℝ g := B
  let := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ) (F := g)
  let := InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℝ g)
  have := P.finite
  have : Module.Finite ℝ g := Module.Finite.trans ℂ g
  let D := (ad ℂ g H).restrictScalars ℝ
  have hs : D.IsSymmetric := hd
  have h₁ (v) (h : v ∈ U) : D v ∈ W := by
    change ⁅H,v⁆ ∈ W
    rw [← lie_skew]
    exact W.neg_mem (hv v h H hH)
  have h₂ : D H = 0 := lie_self H
  obtain ⟨I,f,h,Z,X,s,hZ,ho,he,hX,hx,hs₀,h₃,h₄,h₅,hh⟩ :=
    paired_directions U W D hs h₁ hw hH h₂
  let A (i : I) (v : g) := ⁅Z i,v⁆
  have hD (h : H = 0) : D = 0 := by unfold D;rw [h,map_zero];rfl
  have ht (i) : A i (X h) = ‖H‖⁻¹ • -D (Z i) := by
    unfold A
    rw [hh,NormedSpace.normalize,← Complex.coe_smul,lie_smul,Complex.coe_smul,← lie_skew]
    rfl
  obtain ⟨a,t,ht₀,hm,hsk,hdiag,hg⟩ :=
    paired_coefficients W D Z X s h H hs hD ho hX hx hs₀ h₄ h₅ A
      (fun i ↦ hv _ (hZ i)) (fun i ↦ ha _ (hZ i)) ht
  have hl : Submodule.span ℝ (Set.range Z) =
      Submodule.span ℝ (Set.range fun j ↦ P.embedding (z j)) := by
    rw [← hU]
    refine le_antisymm (Submodule.span_le.mpr ?_) (fun v hv ↦ ?_)
    · rintro _ ⟨i,rfl⟩
      exact hZ i
    rw [← he v hv]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _
      (Submodule.subset_span (Set.mem_range_self i))
  obtain ⟨u,he',hN⟩ := M.lift_compact_basis Z hl
  obtain ⟨N,hN⟩ := hN t ht₀
  let d (i j k : I) := ⟪Z k,⁅Z i,Z j⁆⟫_ℝ
  have hc (i j) : ⁅P.embedding (u i),P.embedding (u j)⁆ =
      ∑ k, d i j k • P.embedding (u k) := by
    simp only [he']
    exact (he _ (hu _ (hZ i) _ (hZ j))).symm
  obtain ⟨hA,hp⟩ := adapted_scaling (P := P) u X d a h H s t hc
    (fun i j ↦ by rw [he'];exact hm i j) hsk hdiag
    (fun i ↦ (hg i).imp_right fun ⟨h₆,h₇⟩ ↦ ⟨h₆,h₇.imp_left fun hz ↦
      P.injective (by rw [he',hz,map_zero])⟩)
    hs₀ (fun i ↦ by rw [he'];exact h₃ i) (fun i ↦ by rw [he'];exact h₄ i)
  refine ⟨I,f,_,_,_,_,h,N,hN,fun k ↦ ?_,hA,fun i ↦ W.smul_mem _ (hX i),hp⟩
  exact CompactRealForm.scaled_orthogonal (P := P) u Z he' t k
    (M.orthogonal_directions P.rational U Z hZ ho he hk hi k)

end Langlands.HarishChandra.Casimir
