import LanglandsLean.RepresentationTheory.RealCoveringGroups.SplitEvenSpinCompactProduct
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CoveringCompactProductLift

/-! # The connected covering compact subgroup of the split even spin group -/

noncomputable section

open Langlands.ClassicalAndExceptionalGroups Matrix RealCoveringGroup

namespace Langlands.RealCoveringGroups

set_option quotPrecheck false

variable {n : ℕ} {L R E : Type*}
  [Group L] [TopologicalSpace L] [IsTopologicalGroup L] [T2Space L]
  [PathConnectedSpace L] [LocallyPathConnectedSpace L] [CompactSpace L]
  [Group R] [TopologicalSpace R] [IsTopologicalGroup R] [T2Space R]
  [PathConnectedSpace R] [LocallyPathConnectedSpace R] [CompactSpace R]
  [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [T2Space E]

local notation "J" => Fin (n + 1)
local notation "Q₊" => QuadraticMap.weightedSumSquares ℝ (fun _ : J ↦ (1 : ℝ))
local notation "Q₋" => QuadraticMap.weightedSumSquares ℝ (fun _ : J ↦ (-1 : ℝ))
local notation "Q" => QuadraticMap.weightedSumSquares ℝ
  (Sum.elim (fun _ : J ↦ (1 : ℝ)) (fun _ : J ↦ (-1 : ℝ)))
local notation "SO" => Matrix.specialOrthogonalGroup J ℝ
local notation "K" => (@splitEvenSpinBlockCompact (Fin (n + 1)) inferInstance inferInstance)

variable
  [TopologicalSpace (CliffordAlgebra (QuadraticMap.weightedSumSquares ℝ (fun _ : Fin (n + 1) ↦ (1 : ℝ))))]
  [IsModuleTopology ℝ (CliffordAlgebra (QuadraticMap.weightedSumSquares ℝ (fun _ : Fin (n + 1) ↦ (1 : ℝ))))]
  [TopologicalSpace (CliffordAlgebra (QuadraticMap.weightedSumSquares ℝ (fun _ : Fin (n + 1) ↦ (-1 : ℝ))))]
  [IsModuleTopology ℝ (CliffordAlgebra (QuadraticMap.weightedSumSquares ℝ (fun _ : Fin (n + 1) ↦ (-1 : ℝ))))]
  [TopologicalSpace (CliffordAlgebra (QuadraticMap.weightedSumSquares ℝ
    (Sum.elim (fun _ : Fin (n + 1) ↦ (1 : ℝ)) (fun _ : Fin (n + 1) ↦ (-1 : ℝ)))))]
  [IsModuleTopology ℝ (CliffordAlgebra (QuadraticMap.weightedSumSquares ℝ
    (Sum.elim (fun _ : Fin (n + 1) ↦ (1 : ℝ)) (fun _ : Fin (n + 1) ↦ (-1 : ℝ)))))]
  [IsTopologicalGroup (spinGroup (QuadraticMap.weightedSumSquares ℝ
    (Sum.elim (fun _ : Fin (n + 1) ↦ (1 : ℝ)) (fun _ : Fin (n + 1) ↦ (-1 : ℝ)))))]
  [T2Space (spinGroup (QuadraticMap.weightedSumSquares ℝ
    (Sum.elim (fun _ : Fin (n + 1) ↦ (1 : ℝ)) (fun _ : Fin (n + 1) ↦ (-1 : ℝ)))))]

set_option backward.isDefEq.respectTransparency false in
/-- The compact inverse image in the connected double cover is the product
of the two definite spin factors. The equivalence retains the matrix
projection and identifies the distinguished scalar with the diagonal scalar. -/
theorem exists_splitEvenSpin_coveredCompactProduct (hn : 2 ≤ n)
    (C : AlgebraicDoubleCover (spinGroup Q) E) (hC : IsTopologicalDoubleCover C)
    [ConnectedSpace (C.preimage K)]
    (CPos : AlgebraicDoubleCover SO L) (CNeg : AlgebraicDoubleCover SO R)
    (hPos : IsCoveringMap CPos.proj) (hNeg : IsCoveringMap CNeg.proj)
    (ePos : L ≃ₜ* spinGroup Q₊) (eNeg : R ≃ₜ* spinGroup Q₋)
    (hzPos : (ePos CPos.z : CliffordAlgebra Q₊) = -1)
    (hzNeg : (eNeg CNeg.z : CliffordAlgebra Q₋) = -1)
    (hpPos : ∀ g, (CPos.proj g).val =
      LinearMap.toMatrixAlgEquiv' (spinVectorAction Q₊ (ePos g) : Module.End ℝ (J → ℝ)))
    (hpNeg : ∀ g, (CNeg.proj g).val =
      LinearMap.toMatrixAlgEquiv' (spinVectorAction Q₋ (eNeg g) : Module.End ℝ (J → ℝ))) :
    ∃ e : (L × R) ≃ₜ* C.preimage K,
      e (CPos.z, CNeg.z) = (preimageCover C K).z ∧
      (∀ u v, C.proj (e (u, v)).val = splitEvenSpinCompactProductHom (ePos u, eNeg v)) ∧
      ∀ u v, splitEvenSpinBlockProjection ((preimageCover C K).proj (e (u, v))) =
        (CPos.proj u, CNeg.proj v) := by
  obtain ⟨D, hz, hd⟩ := exists_splitEvenSpin_linearCompactProduct CPos CNeg
    ePos.toMulEquiv eNeg.toMulEquiv hzPos hzNeg hpPos hpNeg
  have hD : Continuous D.proj := by
    have he : (fun uv : L × R ↦ (D.proj uv).val) =
        fun uv : L × R ↦ splitEvenSpinCompactProductHom (ePos uv.1, eNeg uv.2) := by
      funext uv
      exact congrArg Subtype.val (hd uv.1 uv.2)
    apply continuous_induced_rng.mpr
    change Continuous (fun uv : L × R ↦ (D.proj uv).val)
    rw [he]
    exact continuous_splitEvenSpinCompactProductHom.comp
      ((ePos.continuous.comp continuous_fst).prodMk (eNeg.continuous.comp continuous_snd))
  obtain ⟨e, he, hz'⟩ := exists_compactProductCover_equiv_of_connected (E := C.preimage K)
    hn CPos CNeg hPos hNeg D (preimageCover C K) hD (hC.preimageCover K)
  refine ⟨e, hz ▸ hz', fun u v ↦ ?_, fun u v ↦ ?_⟩
  · exact congrArg Subtype.val ((he (u,v)).trans (hd u v))
  · rw [he (u,v)]
    apply orthogonalProductBlockUnits_injective
    rw [splitEvenSpinBlockProjection_block]
    apply Units.ext
    rw [hd u v, splitEvenSpinMatrixAction_product]
    change Matrix.fromBlocks
        (LinearMap.toMatrixAlgEquiv' (spinVectorAction Q₊ (ePos u) : Module.End ℝ (J → ℝ)))
        0 0
        (LinearMap.toMatrixAlgEquiv' (spinVectorAction Q₋ (eNeg v) : Module.End ℝ (J → ℝ))) =
      Matrix.fromBlocks (CPos.proj u).val 0 0 (CNeg.proj v).val
    exact congrArg₂ (fun A B : Matrix J J ℝ ↦ Matrix.fromBlocks A 0 0 B)
      (hpPos u).symm (hpNeg v).symm

end Langlands.RealCoveringGroups
