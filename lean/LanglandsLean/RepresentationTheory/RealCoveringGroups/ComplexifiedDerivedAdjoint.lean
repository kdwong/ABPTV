import LanglandsLean.RepresentationTheory.RealCoveringGroups.ComplexifiedGroupAdjoint
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ReductiveRootNormalization
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ComplexCartanRootSpaces

/-! # The adjoint action on the complexified derived Lie algebra

The action is the restriction of the differential of actual group
conjugation to the derived Lie algebra, followed by complexification.
Its bracket preservation and fixed vectors on a centralised torus tangent
space are consequences of that construction. No independent adjoint action
or bracket-preservation assumption is supplied.

The derived Lie algebra is the existing `derivedSeries` ideal at index one.
Tensor products denote ordinary extension of real scalars to complex scalars.
-/

noncomputable section

open LieAlgebra LieModule
open scoped ContDiff Manifold TensorProduct

namespace Langlands.RealCoveringGroups

variable {E H G K : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [Group G] [TopologicalSpace G] [ChartedSpace H G] [LieGroup I ∞ G]
  [Group K]

local instance complexifiedDerivedRegularity : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

local notation "D" => derivedSeries ℝ (GroupLieAlgebra I G) 1

/-- The actual compact adjoint representation on the complexification of
the derived tangent Lie algebra. -/
def complexifiedDerivedAdjoint (i : K →* G) : Representation ℂ K (ℂ ⊗[ℝ] D) where
  toFun k := (complexificationLieEquiv
    (derivedLieEquiv (LieGroups.lieAdjointEquiv (I := I) (i k)))).toLinearMap
  map_one' := by
    apply TensorProduct.AlgebraTensorModule.ext
    intro z X
    change z ⊗ₜ[ℝ] derivedLieEquiv (LieGroups.lieAdjointEquiv (I := I) (i 1)) X = z ⊗ₜ[ℝ] X
    congr 1
    apply Subtype.ext
    change LieGroups.lieAdjoint (I := I) (i 1) (X : GroupLieAlgebra I G) = _
    rw [map_one, LieGroups.lieAdjoint_one]
    rfl
  map_mul' k l := by
    apply TensorProduct.AlgebraTensorModule.ext
    intro z X
    change z ⊗ₜ[ℝ] derivedLieEquiv (LieGroups.lieAdjointEquiv (I := I) (i (k * l))) X =
      z ⊗ₜ[ℝ] derivedLieEquiv (LieGroups.lieAdjointEquiv (I := I) (i k))
        (derivedLieEquiv (LieGroups.lieAdjointEquiv (I := I) (i l)) X)
    congr 1
    apply Subtype.ext
    change LieGroups.lieAdjoint (I := I) (i (k * l)) (X : GroupLieAlgebra I G) =
      LieGroups.lieAdjoint (I := I) (i k)
        (LieGroups.lieAdjoint (I := I) (i l) (X : GroupLieAlgebra I G))
    rw [map_mul, LieGroups.lieAdjoint_mul]
    rfl

@[simp]
theorem complexifiedDerivedAdjoint_tmul (i : K →* G) (k : K) (z : ℂ) (X : D) :
    complexifiedDerivedAdjoint (I := I) i k (z ⊗ₜ[ℝ] X) =
      z ⊗ₜ[ℝ] derivedLieEquiv (LieGroups.lieAdjointEquiv (I := I) (i k)) X := rfl

/-- The derived adjoint action preserves the actual complex Lie bracket. -/
theorem complexifiedDerivedAdjoint_map_lie (i : K →* G) (k : K)
    (X Y : ℂ ⊗[ℝ] D) :
    complexifiedDerivedAdjoint (I := I) i k ⁅X, Y⁆ =
      ⁅complexifiedDerivedAdjoint (I := I) i k X,
        complexifiedDerivedAdjoint (I := I) i k Y⁆ :=
  (complexificationLieEquiv
    (derivedLieEquiv (LieGroups.lieAdjointEquiv (I := I) (i k)))).map_lie X Y

section Torus

variable {EA HA A : Type*}
  [NormedAddCommGroup EA] [NormedSpace ℝ EA] [TopologicalSpace HA]
  (IA : ModelWithCorners ℝ EA HA)
  [Group A] [TopologicalSpace A] [ChartedSpace HA A] [LieGroup IA ∞ A]

set_option backward.isDefEq.respectTransparency false in
omit [CompleteSpace E] [LieGroup IA ∞ A] in
/-- Centralising a smooth group image fixes every actual tangent vector
of that image. This is the differential of the literal conjugation identity. -/
theorem lieAdjoint_tangent_eq_of_centralizes
    (j : A →* G) (hj : ContMDiff IA I ∞ j) (g : G)
    (hcomm : ∀ t, g * j t = j t * g) (X : GroupLieAlgebra IA A) :
    LieGroups.lieAdjoint (I := I) g
      (LieGroups.homLieDifferential (I := IA) (J := I) j X) =
      LieGroups.homLieDifferential (I := IA) (J := I) j X := by
  let c := (MulAut.conj g).toMonoidHom
  have hc : c.comp j = j := by
    ext t
    change g * j t * g⁻¹ = j t
    rw [hcomm, mul_assoc, mul_inv_cancel, mul_one]
  have hd := LieGroups.homLieDifferential_comp (I := IA) (J := I) (L := I)
    j c hj (LieGroups.contMDiff_conjugation (I := I) g)
  rw [hc] at hd
  exact (congrArg (fun d : GroupLieAlgebra IA A →L[ℝ] GroupLieAlgebra I G ↦ d X) hd).symm

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1200000 in
/-- The actual derived adjoint action fixes the complexified derived
Cartan whenever the group element centralises the original torus. -/
theorem complexifiedDerivedAdjoint_fixes_cartan_of_centralizes
    (j : A →* G) (hj : ContMDiff IA I ∞ j)
    (a : LieSubalgebra ℝ (GroupLieAlgebra I G))
    (hrange : (LieGroups.homLieDifferential (I := IA) (J := I) j).toLinearMap.range =
      a.toSubmodule)
    (i : K →* G) (k : K) (hcomm : ∀ t, i k * j t = j t * i k)
    (Z : complexifiedLieSubalgebra (a.comap (D).incl)) :
    complexifiedDerivedAdjoint (I := I) i k (Z : ℂ ⊗[ℝ] D) = (Z : ℂ ⊗[ℝ] D) := by
  have hreal (X : a.comap (D).incl) :
      derivedLieEquiv (LieGroups.lieAdjointEquiv (I := I) (i k)) (X : D) = (X : D) := by
    apply Subtype.ext
    have hX : ((X : D) : GroupLieAlgebra I G) ∈ a.toSubmodule := X.property
    rw [← hrange] at hX
    obtain ⟨Y, hY⟩ := hX
    change LieGroups.lieAdjoint (I := I) (i k) ((X : D) : GroupLieAlgebra I G) = _
    rw [← hY]
    exact lieAdjoint_tangent_eq_of_centralizes IA j hj (i k) hcomm Y
  obtain ⟨W, hW⟩ := Z.property
  change (a.comap (D).incl).incl.toLinearMap.baseChange ℂ W = (Z : ℂ ⊗[ℝ] D) at hW
  have hfixed : ∀ W : ℂ ⊗[ℝ] (a.comap (D).incl),
      complexifiedDerivedAdjoint (I := I) i k
        ((a.comap (D).incl).incl.toLinearMap.baseChange ℂ W) =
      (a.comap (D).incl).incl.toLinearMap.baseChange ℂ W := by
    intro W
    induction W using TensorProduct.induction_on with
    | zero => simp
    | tmul z X =>
      simp only [LinearMap.baseChange_tmul, complexifiedDerivedAdjoint_tmul]
      change z ⊗ₜ[ℝ] derivedLieEquiv (LieGroups.lieAdjointEquiv (I := I) (i k))
        (X : D) = z ⊗ₜ[ℝ] (X : D)
      rw [hreal]
    | add X Y hX hY => simp only [map_add, hX, hY]
  simpa only [hW] using hfixed W

set_option backward.isDefEq.respectTransparency false in
/-- The compact intersection with an actual commutative torus image fixes
the complexified derived Cartan. Its fixed-vector condition is a consequence
of membership in that intersection. -/
theorem complexifiedDerivedAdjoint_fixes_torus_cartan
    (j : A →* G) (hj : ContMDiff IA I ∞ j)
    (hcommA : ∀ s t : A, Commute s t)
    (a : LieSubalgebra ℝ (GroupLieAlgebra I G))
    (hrange : (LieGroups.homLieDifferential (I := IA) (J := I) j).toLinearMap.range =
      a.toSubmodule) (C : Subgroup G) :
    ∀ (m : ↥(j.range ⊓ C)) (Z : complexifiedLieSubalgebra (a.comap (D).incl)),
      complexifiedDerivedAdjoint (I := I) C.subtype
        (Subgroup.inclusion (inf_le_right : j.range ⊓ C ≤ C) m) (Z : ℂ ⊗[ℝ] D) =
      (Z : ℂ ⊗[ℝ] D) := by
  intro m Z
  obtain ⟨t, ht⟩ := m.property.1
  have hcentral (u : A) :
      C.subtype (Subgroup.inclusion (inf_le_right : j.range ⊓ C ≤ C) m) * j u =
      j u * C.subtype (Subgroup.inclusion (inf_le_right : j.range ⊓ C ≤ C) m) := by
    change (m : G) * j u = j u * (m : G)
    rw [← ht]
    exact ((hcommA t u).map j).eq
  exact complexifiedDerivedAdjoint_fixes_cartan_of_centralizes IA j hj a hrange
    C.subtype (Subgroup.inclusion (inf_le_right : j.range ⊓ C ≤ C) m) hcentral Z

end Torus

end Langlands.RealCoveringGroups

#print axioms Langlands.RealCoveringGroups.complexifiedDerivedAdjoint_map_lie
#print axioms Langlands.RealCoveringGroups.complexifiedDerivedAdjoint_fixes_cartan_of_centralizes
#print axioms Langlands.RealCoveringGroups.complexifiedDerivedAdjoint_fixes_torus_cartan
