import LanglandsLean.RepresentationTheory.RealCoveringGroups.MatrixReferenceCompact
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalGraphCompactImage
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalSplitCartanRealization
import LanglandsLean.RepresentationTheory.RealCoveringGroups.LieIdealExponentialSubgroups

/-! # The actual split Cartan of the orthogonal reference group -/

noncomputable section

open LieGroups Matrix LieAlgebra.Orthogonal
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

section

open scoped SpecialOrthogonalCayley

variable {T J : Type*} [Fintype T] [DecidableEq T] [Fintype J] [DecidableEq J]

local notation "M" => Matrix (T ⊕ J) (T ⊕ J) ℝ
local notation "Iₘ" => 𝓘(ℝ, M)
local notation "B" => indefiniteDiagonal T J ℝ
local notation "𝔬" => so' T J ℝ
local notation "SO" X:arg => (Matrix.specialOrthogonalGroup X ℝ : Type _)
set_option quotPrecheck false in
local notation "V" X:arg => ↥(so X ℝ).toSubmodule
set_option quotPrecheck false in
local notation "Eₖ" => V T × V J

attribute [local instance] LieRing.ofAssociativeRing
local instance (priority := 2000) orthogonalReferenceMatrixTopology : TopologicalSpace M :=
  let n : NormedAddCommGroup M := inferInstance
  n.toSeminormedAddCommGroup.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
local instance orthogonalReferenceMatrixComplete : CompleteSpace M := FiniteDimensional.complete ℝ _
local instance orthogonalReferenceCompactCharts : ChartedSpace Eₖ (SO T × SO J) :=
  inferInstanceAs (ChartedSpace (ModelProd (V T) (V J)) (SO T × SO J))

private theorem negTranspose_mem (X : 𝔬) : -(X : M)ᵀ ∈ 𝔬 := by
  have hB : B * B = 1 := by
    rw [indefiniteDiagonal_eq_fromBlocks, fromBlocks_multiply, ← fromBlocks_one]
    simp
  have hx : (X : M)ᵀ * B = B * -(X : M) := by
    have h := X.property
    change (X : M) ∈ skewAdjointMatricesLieSubalgebra B at h
    rw [mem_skewAdjointMatricesLieSubalgebra, mem_skewAdjointMatricesSubmodule] at h
    exact h
  have ht : B * (X : M)ᵀ = -(X : M) * B := by
    calc
      B * (X : M)ᵀ = (B * ((X : M)ᵀ * B)) * B := by
        rw [Matrix.mul_assoc B ((X : M)ᵀ * B), Matrix.mul_assoc (X : M)ᵀ, hB, Matrix.mul_one]
      _ = -(X : M) * B := by
        rw [hx, ← Matrix.mul_assoc B B, hB, Matrix.one_mul]
  change -(X : M)ᵀ ∈ skewAdjointMatricesLieSubalgebra B
  rw [mem_skewAdjointMatricesLieSubalgebra, mem_skewAdjointMatricesSubmodule]
  change (-(X : M)ᵀ)ᵀ * B = B * -(-(X : M)ᵀ)
  simpa only [transpose_neg, transpose_transpose, neg_neg] using ht.symm

private def orthogonalReferenceNegTranspose : 𝔬 ≃ₗ⁅ℝ⁆ 𝔬 where
  toFun X := ⟨-(X : M)ᵀ, negTranspose_mem X⟩
  invFun X := ⟨-(X : M)ᵀ, negTranspose_mem X⟩
  left_inv X := Subtype.ext (by simp)
  right_inv X := Subtype.ext (by simp)
  map_add' X Y := Subtype.ext (by simp [add_comm])
  map_smul' t X := Subtype.ext (by simp)
  map_lie' {X Y} := by
    apply Subtype.ext
    change -(((X : M) * (Y : M) - (Y : M) * (X : M))ᵀ) =
      (-(X : M)ᵀ) * (-(Y : M)ᵀ) - (-(Y : M)ᵀ) * (-(X : M)ᵀ)
    simp [transpose_mul, neg_sub]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 5500000 in
/-- The connected signature-orthogonal reference group has the prescribed
negative-transpose involution and the standard block compact subgroup.

Blueprint: unitary_shimura.reductive_split_cartan_product
-/
theorem exists_orthogonalReferenceIntegration (hn : 2 < Fintype.card (T ⊕ J)) :
    let s := (𝔬).comap (unitsLieAlgebraEquiv (A := M)).toLieHom
    ∃ C : LieSubalgebraIntegration s,
      let I := 𝓘(ℝ, lieSubalgebraModelSubmodule s)
      let R := C.presentation.toMonoidHom
      ∃ (d : GroupLieAlgebra I C.Carrier ≃ₗ⁅ℝ⁆ 𝔬) (θ : MulAut C.Carrier)
        (hs : ContMDiff I I ∞ θ) (hi : ContMDiff I I ∞ θ.symm),
        (∀ X, (d X : M) = matrixGroupLieDifferential R C.presentation.contMDiff X) ∧
        (∀ X, (d (mulAutDifferential θ hs hi X) : M) = -(d X : M)ᵀ) ∧
        Function.Involutive θ ∧
        (∀ x, (R (θ x) : M) = (↑((R x)⁻¹) : M)ᵀ) ∧
        (∀ x, (R x : M)ᵀ * B * (R x : M) = B ∧ (R x : M).det = 1) ∧
        let L := cartanFixedSubgroup θ
        CompactSpace L ∧ ConnectedSpace L ∧
          ∃ (c : ChartedSpace Eₖ L) (e : (SO T × SO J) ≃* L),
            letI := c
            LieGroup 𝓘(ℝ, Eₖ) ∞ L ∧
            ContMDiff 𝓘(ℝ, Eₖ) 𝓘(ℝ, Eₖ) ∞ e ∧
            ContMDiff 𝓘(ℝ, Eₖ) 𝓘(ℝ, Eₖ) ∞ e.symm ∧
            ContMDiff 𝓘(ℝ, Eₖ) I ∞ L.subtype ∧
            ∀ x, R (e x).val = orthogonalProductBlockUnits x := by
  intro s
  obtain ⟨C, d, θ, hd, hs, hinv, hθ, hθd⟩ :=
    exists_matrixReferenceIntegration 𝔬 orthogonalReferenceNegTranspose (fun _ ↦ rfl)
  let I := 𝓘(ℝ, lieSubalgebraModelSubmodule s)
  let R := C.presentation.toMonoidHom
  let : CompleteSpace (lieSubalgebraModelSubmodule s) := FiniteDimensional.complete ℝ _
  have hR : ContMDiff I Iₘ ∞ R := C.presentation.contMDiff
  have he : θ.symm = θ := by
    ext x
    exact θ.injective ((θ.apply_symm_apply x).trans (hinv x).symm)
  have hi : ContMDiff I I ∞ θ.symm := he.symm ▸ hs
  have hD (X : GroupLieAlgebra I C.Carrier) :
      (d (mulAutDifferential θ hs hi X) : M) = -(d X : M)ᵀ :=
    congrArg Subtype.val (hθd X)
  have hBdet : Matrix.det B ≠ 0 := by
    rw [indefiniteDiagonal_eq_fromBlocks, Matrix.det_fromBlocks_zero₂₁]
    simp [Matrix.det_neg]
  have hform := matrixGroupHom_preserves_form_and_det_of_skewAdjoint R hR B hBdet
    (fun X ↦ (hd X) ▸ (d X).property)
  refine ⟨C, d, θ, hs, hi, hd, hD, hinv, hθ, hform, ?_⟩
  let L := cartanFixedSubgroup θ
  let P := MonoidHom.id C.Carrier
  let Q := orthogonalProductBlockUnits (T := T) (J := J)
  have hP (X : GroupLieAlgebra I C.Carrier) : homLieDifferential (I := I) (J := I) P X = X := by
    exact DFunLike.congr_fun (homLieDifferential_id (I := I) (G := C.Carrier)) X
  have hiP : Function.Surjective (homLieDifferential (I := I) (J := I) P) :=
    fun X ↦ ⟨X, hP X⟩
  have hExp (X : GroupLieAlgebra I C.Carrier) : ∃ x : C.Carrier,
      P x = lieGroupExp (I := I) X ∧ (R x : M) = NormedSpace.exp (d X : M) := by
    refine ⟨lieGroupExp (I := I) X, rfl, ?_⟩
    rw [lieGroupExp_naturality R hR, units_val_lieGroupExp]
    exact congrArg NormedSpace.exp (hd X).symm
  have hN : L.map R = Q.range := by
    have hh := orthogonalGraph_image_fixed_eq_compactProduct (T := T) (J := J)
      hn P contMDiff_id hiP R hR (fun x ↦ (hform x).1) (fun x ↦ (hform x).2)
      d (fun X ↦ (hd X).symm.trans (congrArg (fun v ↦ (d v : M)) (hP X).symm))
      θ hs hi hD hExp
    simpa only [P, Subgroup.comap_id] using hh
  let : LieGroup 𝓘(ℝ, Eₖ) ∞ (SO T × SO J) := by
    rw [modelWithCornersSelf_prod]
    exact Prod.instLieGroup (I := 𝓘(ℝ, V T)) (I' := 𝓘(ℝ, V J))
      (G := SO T) (G' := SO J)
  let : CompleteSpace Eₖ := FiniteDimensional.complete ℝ _
  have hQ : ContMDiff 𝓘(ℝ, Eₖ) Iₘ ∞ Q := by
    rw [modelWithCornersSelf_prod]
    exact contMDiff_orthogonalProductBlockUnits
  have hformQ (x : SO T × SO J) : (Q x : M)ᵀ * B * (Q x : M) = B := by
    have hp := (Matrix.mem_orthogonalGroup_iff' T ℝ).mp
      (Matrix.mem_specialOrthogonalGroup_iff.mp x.1.property).1
    have hq := (Matrix.mem_orthogonalGroup_iff' J ℝ).mp
      (Matrix.mem_specialOrthogonalGroup_iff.mp x.2.property).1
    change (orthogonalProductBlockMatrix x)ᵀ * B * orthogonalProductBlockMatrix x = B
    rw [indefiniteDiagonal_eq_fromBlocks]
    simp [orthogonalProductBlockMatrix, fromBlocks_transpose, fromBlocks_multiply, hp, hq,
      mul_neg, neg_mul, Matrix.mul_assoc]
  exact exists_referenceCompact_lieStructure 𝔬 R hR C.presentation.injective d hd L Q hQ
    orthogonalProductBlockUnits_injective hN (matrixGroupLieDifferential_mem_skewAdjoint Q hQ B hformQ)

end

variable {T J E G : Type*} [Fintype T] [DecidableEq T] [Fintype J] [DecidableEq J]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]
  [Group G] [TopologicalSpace G] [T2Space G]
  [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]

local notation "M" => Matrix (T ⊕ J) (T ⊕ J) ℝ
local notation "I" => 𝓘(ℝ, E)
local notation "𝔤" => GroupLieAlgebra I G
local notation "B" => indefiniteDiagonal T J ℝ
local notation "SO" X:arg => (Matrix.specialOrthogonalGroup X ℝ : Type _)

local instance (priority := 2000) orthogonalReferenceCartanMatrixTopology : TopologicalSpace M :=
  let n : NormedAddCommGroup M := inferInstance
  n.toSeminormedAddCommGroup.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
attribute [local instance] LieRing.ofAssociativeRing

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2800000 in
/-- In the faithful signature realization, the exponential Cartan
centralizer is the inverse image of the paired Cartan matrices.
All paired upper-right directions occur, and the compact intersection
is finite.

Blueprint: unitary_shimura.reductive_split_cartan_product
-/
theorem orthogonalReferenceCartan_preimage_and_finite
    (e : J ↪ T) [Subsingleton {i : T // i ∉ Set.range e}]
    (f : G →* Mˣ) (hf : ContMDiff I 𝓘(ℝ, M) ∞ f) (hfi : Function.Injective f)
    (hform : ∀ g, (f g : M)ᵀ * B * (f g : M) = B)
    (hdet : ∀ g, (f g : M).det = 1)
    (d : 𝔤 ≃ₗ⁅ℝ⁆ so' T J ℝ)
    (hd : ∀ v, (d v : M) = matrixGroupLieDifferential f hf v)
    (a : LieSubalgebra ℝ 𝔤) (x : a ≃ₗ[ℝ] (J → ℝ))
    (hx : ∀ H : a, (d (H : 𝔤) : M) =
      Matrix.fromBlocks 0 (orthogonalProductSplitDiagonal e (x H))
        (orthogonalProductSplitDiagonal e (x H))ᵀ 0)
    (K : Subgroup G) (c : K →* (SO T × SO J))
    (hblock : ∀ k : K, (f k.val : M) = orthogonalProductBlockMatrix (c k)) :
    let A := Subgroup.centralizer (exponentialSubgroup («M» := I) a.toSubmodule : Set G)
    (∀ g, g ∈ A ↔ (f g : M) ∈ orthogonalSplitCartanMatrices e) ∧
      (∀ t : J → ℝ, ∃ g : A, (f g.val : M).toBlocks₁₂ = orthogonalProductSplitDiagonal e t) ∧
      Finite ↥(A ⊓ K) := by
  classical
  intro A
  let D := matrixGroupLieDifferential f hf
  have hDi : Function.Injective D := by
    intro v w h
    apply d.injective
    exact Subtype.ext ((hd v).trans (h.trans (hd w).symm))
  have hA : A = Subgroup.centralizer (lieGroupExp («I» := I) '' (a : Set 𝔤)) := by
    have ha : (a.toSubmodule : Set 𝔤) = (a : Set 𝔤) := rfl
    simpa only [A, exponentialSubgroup, ha] using
      Subgroup.centralizer_closure (lieGroupExp («I» := I) '' (a : Set 𝔤))
  have hDRange : Set.range (fun H : a ↦ D (H : 𝔤)) =
      Set.range (fun t : J → ℝ ↦ Matrix.fromBlocks 0 (orthogonalProductSplitDiagonal e t)
        (orthogonalProductSplitDiagonal e t)ᵀ 0) := by
    ext X
    constructor
    · rintro ⟨H, rfl⟩
      exact ⟨x H, (hx H).symm.trans (hd H)⟩
    · rintro ⟨t, rfl⟩
      obtain ⟨H, rfl⟩ := x.surjective t
      exact ⟨H, (hd H).symm.trans (hx H)⟩
  obtain ⟨hm, hdir⟩ :=
    orthogonalSplitCartan_preimage_and_directions e A a hA f hf hform hdet hDi hDRange
  refine ⟨hm, hdir, ?_⟩
  let k (m : ↥(A ⊓ K)) : K := ⟨m.val, m.property.2⟩
  have hsign (m : ↥(A ⊓ K)) : ∃ s : J → ℝ, (∀ j, s j ^ 2 = 1) ∧
      (c (k m)).1.val = Matrix.diagonal (Function.extend e s (fun _ ↦ 1)) ∧
      (c (k m)).2.val = Matrix.diagonal s := by
    apply (orthogonalProductBlockMatrix_mem_splitCartanMatrices_iff e _).mp
    rw [← hblock]
    exact (hm m.val).mp m.property.1
  choose s hs hs₁ hs₂ using hsign
  let U : Finset ℝ := {1, -1}
  have hU (m : ↥(A ⊓ K)) (j : J) : s m j ∈ U := by
    have h := hs m j
    have hh : (s m j - 1) * (s m j + 1) = 0 := by nlinarith
    rcases mul_eq_zero.mp hh with he | he
    · simp [U, sub_eq_zero.mp he]
    · have hn : s m j = -1 := by linarith
      simp [U, hn]
  let signs (m : ↥(A ⊓ K)) : J → ↥U := fun j ↦ ⟨s m j, hU m j⟩
  apply Finite.of_injective signs
  intro m n he
  have hsigns : s m = s n := funext fun j ↦ congrArg Subtype.val (congrFun he j)
  have hk : c (k m) = c (k n) := by
    apply Prod.ext
    · apply Subtype.ext
      rw [hs₁ m, hs₁ n, hsigns]
    · apply Subtype.ext
      rw [hs₂ m, hs₂ n, hsigns]
  apply Subtype.ext
  apply hfi
  apply Units.ext
  exact (hblock (k m)).trans ((congrArg orthogonalProductBlockMatrix hk).trans (hblock (k n)).symm)

end Langlands.RealCoveringGroups
