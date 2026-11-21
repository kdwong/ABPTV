import LanglandsLean.RepresentationTheory.RealCoveringGroups.ImaginaryParameterCentralizer
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ParabolicComplementTrace
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CartanInvolution
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Projection

/-! # Orthogonal decompositions for the parabolic and compact Lie algebras -/

noncomputable section

namespace Langlands.RealCoveringGroups

/-- An endomorphism skew with respect to a nondegenerate bilinear form on a
finite-dimensional real vector space has trace zero.

Blueprint: unitary_shimura.compact_induction_haar_pairing
-/
theorem trace_eq_zero_of_bilinForm_skew
    {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (B : LinearMap.BilinForm ℝ V) (hB : B.Nondegenerate)
    (A : Module.End ℝ V) (hA : ∀ x y, B (A x) y = -B x (A y)) :
    LinearMap.trace ℝ V A = 0 := by
  let d := B.toDual hB
  have hc : d.conj A = -(Module.Dual.transpose (R := ℝ) A) := by
    ext f y
    change B (A (d.symm f)) y = -(f (A y))
    rw [hA, LinearMap.BilinForm.apply_toDual_symm_apply]
  have ht := LinearMap.trace_conj' A d
  rw [hc, map_neg (LinearMap.trace ℝ (Module.Dual ℝ V)), LinearMap.trace_transpose'] at ht
  linarith only [ht]

set_option backward.isDefEq.respectTransparency false in
/-- An invariant positive definite symmetric form on the compact Lie
algebra gives compatible projections for a parabolic tangent sum.
The adjoint action of a vector in the compact orthogonal complement
has zero diagonal block on the intersection.

Blueprint: unitary_shimura.compact_induction_haar_pairing
-/
theorem exists_parabolicCompactSplittings_of_invariant_form
    {G K : Type*} [LieRing G] [LieAlgebra ℝ G] [LieRing K] [LieAlgebra ℝ K]
    [FiniteDimensional ℝ K]
    (P : LieSubalgebra ℝ G) (u : K →ₗ⁅ℝ⁆ G) (hu : Function.Injective u)
    (hspan : P.toSubmodule ⊔ u.toLinearMap.range = ⊤)
    (B : LinearMap.BilinForm ℝ K) (hSymm : B.IsSymm)
    (hPos : ∀ X ≠ 0, 0 < B X X)
    (hInv : ∀ X Y Z : K, B ⁅X, Y⁆ Z = -B Y ⁅X, Z⁆) :
    let C := (P.comap u).toSubmodule
    let W := B.orthogonal C
    ∃ (rP : G →ₗ[ℝ] P) (rW : G →ₗ[ℝ] W)
      (rC : K →ₗ[ℝ] C) (sW : K →ₗ[ℝ] W),
      P.incl.toLinearMap.comp rP + (u.toLinearMap.comp W.subtype).comp rW = LinearMap.id ∧
      C.subtype.comp rC + W.subtype.comp sW = LinearMap.id ∧
      rP.comp P.incl.toLinearMap = LinearMap.id ∧
      rW.comp u.toLinearMap = sW ∧
      ∀ Z : W, rC.comp ((LieAlgebra.ad ℝ K (Z : K)).comp C.subtype) = 0 := by
  intro C W
  have hK : IsCompl C W := (B.isCompl_orthogonal_iff_disjoint hSymm.isRefl).mpr
    (Submodule.disjoint_def.mpr fun x hxC hxW ↦ by
      by_contra h
      exact (ne_of_gt (hPos x h)) ((B.mem_orthogonal_iff.mp hxW) x hxC))
  let i : W →ₗ[ℝ] G := u.toLinearMap.comp W.subtype
  have hi : Function.Injective i := hu.comp Subtype.val_injective
  have hGC : IsCompl P.toSubmodule i.range := by
    refine ⟨Submodule.disjoint_def.mpr ?_, codisjoint_iff.mpr ?_⟩
    · rintro x hx ⟨z, rfl⟩
      have hz : (z : K) ∈ C := hx
      have hzero := Submodule.disjoint_def.mp hK.disjoint (z : K) hz z.property
      change u (z : K) = 0
      rw [hzero, map_zero]
    · rw [← top_le_iff, ← hspan]
      refine sup_le le_sup_left ?_
      rintro _ ⟨z, rfl⟩
      let c := C.projectionOnto W hK z
      let w := W.projectionOnto C hK.symm z
      have hz : (c : K) + (w : K) = z := Submodule.projection_add_projection_eq_self hK z
      rw [← hz, map_add]
      exact Submodule.add_mem_sup (show u (c : K) ∈ P.toSubmodule from c.property)
        (show u (w : K) ∈ i.range from ⟨w, rfl⟩)
  let rP : G →ₗ[ℝ] P := P.toSubmodule.projectionOnto i.range hGC
  let rW : G →ₗ[ℝ] W := LinearMap.linearProjOfIsCompl P.toSubmodule i hi hGC.symm
  let rC := C.projectionOnto W hK
  let sW := W.projectionOnto C hK.symm
  refine ⟨rP, rW, rC, sW, ?_, ?_, ?_, ?_, ?_⟩
  · ext x
    have hw : i (rW x) = (i.range.projectionOnto P.toSubmodule hGC.symm x : G) := by
      change i ((LinearEquiv.ofInjective i hi).symm _) = _
      exact congrArg Subtype.val ((LinearEquiv.ofInjective i hi).apply_symm_apply _)
    change (rP x : G) + i (rW x) = x
    rw [hw]
    exact Submodule.projection_add_projection_eq_self hGC x
  · exact LinearMap.ext (Submodule.projection_add_projection_eq_self hK)
  · apply LinearMap.ext
    intro x
    exact Submodule.projectionOnto_apply_left hGC x
  · apply LinearMap.ext
    intro z
    change rW (u z) = sW z
    have hz : (rC z : K) + (sW z : K) = z :=
      Submodule.projection_add_projection_eq_self hK z
    have hp : u (rC z : K) ∈ P.toSubmodule := (rC z).property
    have hzero : rW (u (rC z : K)) = 0 :=
      LinearMap.linearProjOfIsCompl_apply_right' P.toSubmodule i hi hGC.symm _ hp
    have hleft : rW (i (sW z)) = sW z :=
      LinearMap.linearProjOfIsCompl_apply_left P.toSubmodule i hi hGC.symm (sW z)
    conv_lhs => rw [← hz, map_add, map_add]
    exact (congrArg₂ (· + ·) hzero hleft).trans (zero_add _)
  · intro Z
    apply LinearMap.ext
    intro c
    have hW : ⁅(Z : K), (c : K)⁆ ∈ W := by
      apply B.mem_orthogonal_iff.mpr
      intro n hn
      have hcn : ⁅(c : K), n⁆ ∈ C := (P.comap u).lie_mem c.property hn
      have h := hInv (c : K) n (Z : K)
      rw [(B.mem_orthogonal_iff.mp Z.property) _ hcn] at h
      rw [← lie_skew (x := (Z : K)) (y := (c : K)), map_neg,
        neg_eq_zero.mp h.symm, neg_zero]
    exact Submodule.projectionOnto_apply_of_mem_right hK hW

set_option backward.isDefEq.respectTransparency false in
/-- The negative Killing form restricted to an injected subalgebra of
Cartan-fixed vectors is positive definite and infinitesimally invariant.
The adjoint traces vanish on the ambient and the injected Lie algebras.

Blueprint: unitary_shimura.compact_induction_haar_pairing
-/
theorem exists_cartanFixed_invariant_form_and_adjoint_traces
    {G K : Type*} [LieRing G] [LieAlgebra ℝ G] [FiniteDimensional ℝ G]
    [LieAlgebra.IsKilling ℝ G] [LieRing K] [LieAlgebra ℝ K] [FiniteDimensional ℝ K]
    (θ : G ≃ₗ⁅ℝ⁆ G) (hθ : IsCartanInvolution θ)
    (u : K →ₗ⁅ℝ⁆ G) (hu : Function.Injective u) (hfix : ∀ X, θ (u X) = u X) :
    (∀ X, LinearMap.trace ℝ G (LieAlgebra.ad ℝ G X) = 0) ∧
      (∀ X, LinearMap.trace ℝ K (LieAlgebra.ad ℝ K X) = 0) ∧
      ∃ B : LinearMap.BilinForm ℝ K, B.IsSymm ∧ (∀ X ≠ 0, 0 < B X X) ∧
        ∀ X Y Z : K, B ⁅X, Y⁆ Z = -B Y ⁅X, Z⁆ := by
  let κ := killingForm ℝ G
  have hκ (X Y Z : G) : κ ⁅X, Y⁆ Z = -κ Y ⁅X, Z⁆ :=
    LieModule.traceForm_apply_lie_apply' ℝ G G X Y Z
  let B : LinearMap.BilinForm ℝ K := -κ.compl₁₂ u.toLinearMap u.toLinearMap
  have hSymm : B.IsSymm := ⟨fun X Y ↦ congrArg Neg.neg
    (LieModule.traceForm_comm ℝ G G (u X) (u Y))⟩
  have hPos (X : K) (hX : X ≠ 0) : 0 < B X X := by
    have hn : u X ≠ 0 := fun hx ↦ hX (hu (hx.trans u.map_zero.symm))
    have hp := hθ.2 (u X) hn
    change 0 < -κ (u X) (θ (u X)) at hp
    rw [hfix] at hp
    exact hp
  have hInv (X Y Z : K) : B ⁅X, Y⁆ Z = -B Y ⁅X, Z⁆ := by
    change -κ (u ⁅X, Y⁆) (u Z) = -(-κ (u Y) (u ⁅X, Z⁆))
    rw [u.map_lie, u.map_lie, hκ]
  have hBn : B.Nondegenerate := hSymm.isRefl.nondegenerate_iff_separatingLeft.mpr
    (fun X hX ↦ by
      by_contra hn
      exact (ne_of_gt (hPos X hn)) (hX X))
  exact ⟨fun X ↦ trace_eq_zero_of_bilinForm_skew κ
    (LieAlgebra.IsKilling.killingForm_nondegenerate ℝ G) (LieAlgebra.ad ℝ G X) (hκ X),
    fun X ↦ trace_eq_zero_of_bilinForm_skew B hBn (LieAlgebra.ad ℝ K X) (hInv X),
    B, hSymm, hPos, hInv⟩


section ImaginaryLevi

open LieAlgebra

variable {L K : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
  [IsKilling ℝ L] [LieRing K] [LieAlgebra ℝ K] [FiniteDimensional ℝ K]
  (a : LieSubalgebra ℝ L) [a.IsCartanSubalgebra]
  (ν : a →ₗ[ℝ] ℂ)

set_option backward.isDefEq.respectTransparency false in
/-- The imaginary-parameter Levi has trace-zero adjoint operators. Its compact
subalgebra has a positive definite invariant form obtained from the negative
restriction of the ambient Killing form.

Blueprint: unitary_shimura.compact_induction_haar_pairing
-/
theorem imaginaryLevi_adjoint_trace_and_compact_invariant_form
    (θ : L ≃ₗ⁅ℝ⁆ L) (hθ : IsCartanInvolution θ)
    (hθa : ∀ X : a, θ (X : L) = -(X : L))
    (u : K →ₗ⁅ℝ⁆ imaginaryParameterCentralizer a ν) (hu : Function.Injective u)
    (hfix : ∀ X, θ (u X : L) = (u X : L)) :
    let Q := imaginaryParameterCentralizer a ν
    (∀ X : Q, LinearMap.trace ℝ Q (LieAlgebra.ad ℝ Q X) = 0) ∧
    ∃ B : LinearMap.BilinForm ℝ K, B.IsSymm ∧ (∀ X ≠ 0, 0 < B X X) ∧
      ∀ X Y Z : K, B ⁅X, Y⁆ Z = -B Y ⁅X, Z⁆ := by
  intro Q
  let κ := killingForm ℝ L
  let κQ : LinearMap.BilinForm ℝ Q := κ.compl₁₂ Q.incl.toLinearMap Q.incl.toLinearMap
  let H := imaginaryParameterElement a ν
  have hQ (X : Q) : θ (X : L) ∈ Q := by
    have h := X.property
    change ⁅(H : L), (X : L)⁆ = 0 at h
    have he := congrArg θ h
    rw [θ.map_lie, hθa H, neg_lie] at he
    rw [show θ (0 : L) = 0 from map_zero θ] at he
    exact neg_eq_zero.mp he
  have hκ (X Y Z : L) : κ ⁅X, Y⁆ Z = -κ Y ⁅X, Z⁆ :=
    LieModule.traceForm_apply_lie_apply' ℝ L L X Y Z
  have hκSymm : κQ.IsSymm := ⟨fun X Y ↦ LieModule.traceForm_comm ℝ L L (X : L) (Y : L)⟩
  have hκNondeg : κQ.Nondegenerate := hκSymm.isRefl.nondegenerate_iff_separatingLeft.mpr
    (fun X hX ↦ by
      by_contra hn
      have hn' : (X : L) ≠ 0 := fun hz ↦ hn (Subtype.ext hz)
      have hp := hθ.2 (X : L) hn'
      change 0 < -κ (X : L) (θ (X : L)) at hp
      exact (ne_of_gt hp) (neg_eq_zero.mpr (hX (⟨θ (X : L), hQ X⟩ : Q))))
  have hQt (X : Q) : LinearMap.trace ℝ Q (LieAlgebra.ad ℝ Q X) = 0 := by
    apply trace_eq_zero_of_bilinForm_skew κQ hκNondeg
    intro Y Z
    exact hκ X Y Z
  let i := Q.incl.comp u
  obtain ⟨_, _, B, hBsymm, hBpos, hBinv⟩ :=
    exists_cartanFixed_invariant_form_and_adjoint_traces θ hθ i
      (Subtype.val_injective.comp hu) hfix
  exact ⟨hQt, B, hBsymm, hBpos, hBinv⟩

end ImaginaryLevi

end Langlands.RealCoveringGroups
