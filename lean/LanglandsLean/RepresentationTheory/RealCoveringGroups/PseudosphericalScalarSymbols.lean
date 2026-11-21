import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactCartanComponents
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PseudosphericalTypes
import Mathlib.RepresentationTheory.Irreducible
import Mathlib.LinearAlgebra.Trace

/-!
# Scalar symbols for a compact type with irreducible Cartan restriction

The finite Cartan fixes the split Cartan pointwise. Schur's lemma and
compact conjugacy then force any equivariant endomorphism-valued
function on the negative eigenspace to have scalar values there.
-/

noncomputable section

open LieAlgebra
open scoped ContDiff Manifold Matrix Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

local instance symbolCartanRegularity : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2800000 in
/-- An endomorphism-valued equivariant function on the negative eigenspace
of a split Cartan involution is scalar-valued if the compact type restricts
irreducibly to the covering finite Cartan. Normalized trace then gives an
invariant scalar function, by a linear operation on the values.

Blueprint: unitary_shimura.distinguished_factor
-/
theorem exists_scalarFunction_of_pseudospherical_cartan_restriction
    {G Ghat E ET W : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]
    [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G] [Group Ghat]
    (C : RealCoveringGroup.AlgebraicDoubleCover G Ghat)
    (B : Subgroup G) (θ : MulAut G)
    (hs : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ θ)
    (hi : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ θ.symm)
    [CompactSpace (cartanFixedSubgroup θ)]
    [NormedAddCommGroup ET] [NormedSpace ℝ ET] [CompleteSpace ET]
    [ChartedSpace ET (borelThetaIntersection θ B)]
    [LieGroup 𝓘(ℝ, ET) ∞ (borelThetaIntersection θ B)]
    (a : LieSubalgebra ℝ (GroupLieAlgebra 𝓘(ℝ, E) G))
    (hA : IsSubgroupLieAlgebra (I := 𝓘(ℝ, E)) (IS := 𝓘(ℝ, ET))
      (borelThetaIntersection θ B) a)
    (hcomm : ∀ u v : borelThetaIntersection θ B, Commute (u : G) (v : G))
    (ha : ∀ X : a, mulAutDifferential θ hs hi (X : GroupLieAlgebra 𝓘(ℝ, E) G) = -X)
    (H : a) (hH : ∀ X : GroupLieAlgebra 𝓘(ℝ, E) G, ⁅(H : GroupLieAlgebra 𝓘(ℝ, E) G), X⁆ = 0 ↔ X ∈ a)
    {n : ℕ} (ρ : G →* (Matrix (Fin n) (Fin n) ℝ)ˣ)
    (hρ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ) ∞ ρ)
    (hρi : Function.Injective ρ)
    (hρθ : ∀ g, (ρ (θ g) : Matrix (Fin n) (Fin n) ℝ) =
      (↑((ρ g)⁻¹) : Matrix (Fin n) (Fin n) ℝ)ᵀ)
    [AddCommGroup W] [Module ℂ W] [Module.Finite ℂ W]
    (μ : Representation ℂ (C.preimage (cartanFixedSubgroup θ)) W)
    (hμ : Representation.IsIrreducible (μ.comp (Subgroup.inclusion
      (Subgroup.comap_mono ((compactCartanIntersection_eq θ B).le.trans inf_le_right)))))
    (F : GroupLieAlgebra 𝓘(ℝ, E) G → Module.End ℂ W)
    (hF : ∀ (k : C.preimage (cartanFixedSubgroup θ)) (X : GroupLieAlgebra 𝓘(ℝ, E) G),
      mulAutDifferential θ hs hi X = -X →
      F (LieGroups.lieAdjoint (I := 𝓘(ℝ, E)) (C.proj (k : Ghat)) X) * μ k = μ k * F X) :
    ∃ s : Module.End ℂ W →ₗ[ℂ] ℂ, s 1 = 1 ∧
      (∀ (X : GroupLieAlgebra 𝓘(ℝ, E) G), mulAutDifferential θ hs hi X = -X →
        F X = (s (F X)) • 1) ∧
      ∀ (k : C.preimage (cartanFixedSubgroup θ)) (X : GroupLieAlgebra 𝓘(ℝ, E) G),
        mulAutDifferential θ hs hi X = -X →
        s (F (LieGroups.lieAdjoint (I := 𝓘(ℝ, E)) (C.proj (k : Ghat)) X)) = s (F X) := by
  let I := 𝓘(ℝ, E)
  let IA := 𝓘(ℝ, ET)
  let L := GroupLieAlgebra I G
  let S := borelThetaIntersection θ B
  let M := C.preimage (compactCartanIntersection θ B)
  let K := C.preimage (cartanFixedSubgroup θ)
  let j : M →* K :=
    Subgroup.inclusion (Subgroup.comap_mono ((compactCartanIntersection_eq θ B).le.trans inf_le_right))
  let δ : Representation ℂ M W := μ.comp j
  let : Representation.IsIrreducible δ := hμ
  let : IsSimpleModule (MonoidAlgebra ℂ M) δ.asModule :=
    (Representation.irreducible_iff_isSimpleModule_asModule δ).mp hμ
  let : Nontrivial W := IsSimpleModule.nontrivial (MonoidAlgebra ℂ M) δ.asModule
  have hfix (m : M) (X : a) :
      LieGroups.lieAdjoint (I := I) (C.proj (m : Ghat)) (X : L) = X := by
    let g := C.proj (m : Ghat)
    have hg : g ∈ S := m.property.1
    have hrange : (mfderiv IA I S.subtype (1 : S)).toLinearMap.range = a.toSubmodule := hA.2.2
    have hr : (X : L) ∈ (mfderiv IA I S.subtype (1 : S)).toLinearMap.range :=
      hrange.symm ▸ X.property
    obtain ⟨Y, hY⟩ := hr
    let c := (MulAut.conj g).toMonoidHom
    have hc : ContMDiff I I ∞ c := LieGroups.contMDiff_conjugation (I := I) g
    have he : c.comp S.subtype = S.subtype := by
      apply MonoidHom.ext
      intro x
      change g * (x : G) * g⁻¹ = x
      rw [(hcomm ⟨g, hg⟩ x).eq, mul_assoc, mul_inv_cancel, mul_one]
    have hd := LieGroups.homLieDifferential_comp S.subtype c hA.1 hc
    rw [he] at hd
    rw [← hY]
    exact (congrArg (fun d ↦ d Y) hd).symm
  have hscalarA (X : a) : ∃ z : ℂ, F X = z • 1 := by
    let T : δ.IntertwiningMap δ := ⟨F X, fun m ↦ by
      have h := hF (j m) (X : L) (ha X)
      change F (LieGroups.lieAdjoint (I := I) (C.proj (m : Ghat)) (X : L)) * δ m =
        δ m * F X at h
      rw [hfix m X] at h
      exact h⟩
    obtain ⟨z, hz⟩ :=
      Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed.2 T
    exact ⟨z, (congrArg Representation.IntertwiningMap.toLinearMap hz).symm⟩
  have hscalar (X : L) (hX : mulAutDifferential θ hs hi X = -X) :
      ∃ z : ℂ, F X = z • 1 := by
    obtain ⟨k, _, hk⟩ := exists_compactIdentity_lieAdjoint_mem_of_splitCartan
      θ hs hi ρ hρ hρi hρθ a ha H hH X hX
    obtain ⟨u, hu⟩ := C.surjective (k : G)
    let v : K := ⟨u, by
      change C.proj u ∈ cartanFixedSubgroup θ
      rw [hu]
      exact k.property⟩
    let Y : a := ⟨LieGroups.lieAdjoint (I := I) (k : G) X, hk⟩
    obtain ⟨z, hz⟩ := hscalarA Y
    have h := hF v X hX
    change F (LieGroups.lieAdjoint (I := I) (C.proj u) X) * μ v = μ v * F X at h
    rw [hu, show LieGroups.lieAdjoint (I := I) (k : G) X = (Y : L) from rfl, hz] at h
    have hInv : μ v⁻¹ * μ v = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
    refine ⟨z, ?_⟩
    calc
      F X = (μ v⁻¹ * μ v) * F X := by rw [hInv, one_mul]
      _ = μ v⁻¹ * ((z • 1) * μ v) := by rw [mul_assoc, ← h]
      _ = z • 1 := by rw [smul_mul_assoc, one_mul, mul_smul_comm, hInv]
  let s : Module.End ℂ W →ₗ[ℂ] ℂ :=
    (Module.finrank ℂ W : ℂ)⁻¹ • LinearMap.trace ℂ W
  have hs₁ : s 1 = 1 := by
    change (Module.finrank ℂ W : ℂ)⁻¹ * LinearMap.trace ℂ W 1 = 1
    rw [LinearMap.trace_one]
    exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Module.finrank_pos.ne')
  have hsScalar (z : ℂ) : s (z • 1) = z := by rw [map_smul, hs₁, smul_eq_mul, mul_one]
  refine ⟨s, hs₁, ?_, ?_⟩
  · intro X hX
    obtain ⟨z, hz⟩ := hscalar X hX
    rw [hz, hsScalar]
  · intro k X hX
    obtain ⟨z, hz⟩ := hscalar X hX
    have h := hF k X hX
    rw [hz] at h
    have hInv : μ k * μ k⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
    have hY : F (LieGroups.lieAdjoint (I := I) (C.proj (k : Ghat)) X) = z • 1 := by
      calc
        _ = F (LieGroups.lieAdjoint (I := I) (C.proj (k : Ghat)) X) * (μ k * μ k⁻¹) := by
          rw [hInv, mul_one]
        _ = (μ k * (z • 1)) * μ k⁻¹ := by rw [← mul_assoc, h]
        _ = z • 1 := by rw [mul_smul_comm, mul_one, smul_mul_assoc, hInv]
    rw [hY, hz]

end Langlands.RealCoveringGroups
