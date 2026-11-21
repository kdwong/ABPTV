import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAOrthogonalExteriorBlockInvariants
import LanglandsLean.RepresentationTheory.RealCoveringGroups.FiniteSmoothSubrepresentation
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactFiniteOrbitAveraging
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SmoothFiniteCoinduction
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ExteriorTensorSmooth

/-! # Occurrence of the paired exterior orbit at its exterior degree -/

noncomputable section

open Matrix Module Set Representation
open scoped BigOperators TensorProduct ContDiff Manifold Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

attribute [local instance] LieRing.ofAssociativeRing

set_option quotPrecheck false

variable {J : Type*} [Fintype J] [LinearOrder J]

local notation "K" => typeAGeneralLinearOrthogonalSubgroup J
local notation "M" => Matrix J J ℝ
local notation "Iₒ" => 𝓘(ℝ, ↥(LieSubalgebra.toSubmodule (LieAlgebra.Orthogonal.so J ℝ)))
local notation "W[" k "]" => (⋀[ℂ]^k (J → ℂ))
local notation "V[" k "]" => (W[k] ⊗[ℂ] W[k])
local notation "E[" k "]" => typeAOrthogonalExteriorTensorRepresentation (J := J) k

/-- The span of the orbit of a tensor for the orthogonal action.

Blueprint: unitary_shimura.type_a_orthogonal_exterior_block_occurrence
-/
def typeAOrthogonalExteriorOrbit (k : ℕ) (x : V[k]) : Subrepresentation E[k] where
  toSubmodule := Submodule.span ℂ (Set.range fun g : K ↦ E[k] g x)
  apply_mem_toSubmodule := by
    intro g y hy
    induction hy using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨h, rfl⟩ := hz
      refine Submodule.subset_span ⟨g * h, ?_⟩
      change E[k] (g * h) x = E[k] g (E[k] h x)
      rw [map_mul, Module.End.mul_apply]
    | zero => simp
    | add u v _ _ hu hv => rw [map_add]; exact Submodule.add_mem _ hu hv
    | smul a u _ hu => rw [map_smul]; exact Submodule.smul_mem _ a hu

private theorem block_sum {k : ℕ} (A : powersetCard J k)
    (f : J → ℂ) (hf : ∀ t ∉ A.val, f t = 0) :
    ∑ t : J, f t = ∑ i : Fin k, f (powersetCard.ofFinEmbEquiv.symm A i) := by
  let e : Fin k ↪ J := (powersetCard.ofFinEmbEquiv.symm A).toEmbedding
  have he : Finset.univ.map e = A.val := by
    rw [← powersetCard.val_ofFinEmb]
    exact congrArg Subtype.val (powersetCard.ofFinEmbEquiv.apply_symm_apply A)
  change ∑ t : J, f t = ∑ i : Fin k, f (e i)
  rw [← Finset.sum_map, he]
  exact (Finset.sum_subset (Finset.subset_univ _) (fun t _ ht ↦ hf t ht)).symm

private theorem orthogonal_complex_rows (g : K) :
    let Q := g.val.val.map (algebraMap ℝ ℂ)
    Q * Qᵀ = 1 := by
  intro Q
  let C : Matrix J J ℝ →+* Matrix J J ℂ := (algebraMap ℝ ℂ).mapMatrix
  have hg := (mem_typeAGeneralLinearOrthogonalSubgroup g.val).mp g.property
  have he := (Matrix.mem_orthogonalGroup_iff J ℝ).mp hg
  change C g.val.val * C (g.val.val)ᵀ = 1
  rw [← map_mul, he, map_one]

set_option backward.isDefEq.respectTransparency false in
/-- The diagonal tensor coefficient indexed by a block of the exterior
degree is invariant under the orthogonal block subgroup.

Blueprint: unitary_shimura.type_a_orthogonal_exterior_block_occurrence
-/
theorem typeAExteriorBlockCoefficient_invariant {k : ℕ} (A : powersetCard J k)
    (g : K) (hg : g ∈ typeAOrthogonalBlockSubgroup A.val) (x : V[k]) :
    exteriorTensorDiagonal k (E[k] g x) A = exteriorTensorDiagonal k x A := by
  let e : Fin k ↪ J := (powersetCard.ofFinEmbEquiv.symm A).toEmbedding
  let Q : Matrix J J ℂ := g.val.val.map (algebraMap ℝ ℂ)
  let B : Matrix (Fin k) (Fin k) ℂ := Q.submatrix e e
  let T := exteriorPower.map k Q.toLin'
  let D := (Pi.basisFun ℂ J).exteriorPower k
  let l := D.coord A
  have he (i : Fin k) : e i ∈ A.val :=
    (powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem A (e i)).mp ⟨i, rfl⟩
  have hQ : Q * Qᵀ = 1 := orthogonal_complex_rows g
  have hoff (i : Fin k) (t : J) (ht : t ∉ A.val) : Q (e i) t = 0 := by
    have h := (mem_typeAOrthogonalBlockSubgroup_iff _ _).mp hg (e i) t
      (fun h ↦ ht (h.mp (he i)))
    change algebraMap ℝ ℂ (g.val.val (e i) t) = 0
    rw [h, map_zero]
  have hB : B * Bᵀ = 1 := by
    ext i j
    have hsum := block_sum A (fun t ↦ Q (e i) t * Q (e j) t)
      (fun t ht ↦ by rw [hoff i t ht, zero_mul])
    change (∑ t : J, Q (e i) t * Q (e j) t) =
      ∑ t : Fin k, Q (e i) (e t) * Q (e j) (e t) at hsum
    change (∑ t : Fin k, Q (e i) (e t) * Q (e j) (e t)) = (1 : Matrix (Fin k) (Fin k) ℂ) i j
    rw [← hsum]
    change (Q * Qᵀ) (e i) (e j) = _
    rw [hQ]
    simp only [Matrix.one_apply, e.injective.eq_iff]
  have hdet : B.det * B.det = 1 := by
    have h := congrArg Matrix.det hB
    rwa [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
  have hcoeff : l.comp T = B.det • l := by
    apply LinearMap.ext_on (exteriorPower.ιMulti_span ℂ k (J → ℂ))
    rintro _ ⟨v, rfl⟩
    let C : Matrix (Fin k) (Fin k) ℂ := Matrix.of (fun i j ↦ v i (e j))
    have hmat : Matrix.of (fun i j ↦ (Q.toLin' (v i)) (e j)) = C * Bᵀ := by
      ext i j
      simp only [Matrix.of_apply, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply,
        Matrix.transpose_apply, C, B, Matrix.submatrix_apply]
      rw [block_sum A _ (fun t ht ↦ by rw [hoff j t ht, zero_mul])]
      exact Finset.sum_congr rfl (fun _ _ ↦ mul_comm _ _)
    change l (exteriorPower.map k Q.toLin' (exteriorPower.ιMulti ℂ k v)) =
      B.det * l (exteriorPower.ιMulti ℂ k v)
    rw [exteriorPower.map_apply_ιMulti]
    simp only [l, D, exteriorPower.basis_coord, exteriorPower.ιMultiDual_apply_ιMulti,
      Basis.coord_apply, Pi.basisFun_repr, Function.comp_apply]
    change (Matrix.of (fun i j ↦ (Q.toLin' (v i)) (e j))).det = B.det * C.det
    rw [hmat, Matrix.det_mul, Matrix.det_transpose, mul_comm]
  let δ : V[k] →ₗ[ℂ] ℂ := (LinearMap.proj A).comp (exteriorTensorDiagonal k)
  have hδ (u v : W[k]) : δ (u ⊗ₜ[ℂ] v) = l u * l v := by
    change (exteriorTensorDiagonal k (u ⊗ₜ[ℂ] v)) A = _
    simp only [exteriorTensorDiagonal, LinearMap.pi_apply, Basis.coord_apply,
      Basis.tensorProduct_repr_tmul_apply, l, D, smul_eq_mul]
    exact mul_comm _ _
  change δ (TensorProduct.map T T x) = δ x
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add u v hu hv => simp only [map_add, hu, hv]
  | tmul u v =>
    rw [TensorProduct.map_tmul, hδ, hδ]
    have hu : l (T u) = B.det * l u := LinearMap.congr_fun hcoeff u
    have hv : l (T v) = B.det * l v := LinearMap.congr_fun hcoeff v
    rw [hu, hv, mul_mul_mul_comm, hdet, one_mul]

set_option backward.isDefEq.respectTransparency false in
/-- The paired exterior orbit has a nonzero map into the orthogonal
representation coinduced from the block of its first entries.

Blueprint: unitary_shimura.type_a_orthogonal_exterior_block_occurrence
-/
theorem exists_typeAOrthogonalExteriorOrbit_intertwiner_coind_block (k : ℕ)
    (p : Fin k × Bool ↪ J) (c : Fin k → ℂ) (hc : ∀ i, c i * c i = -1) :
    let A := powersetCard.ofFinEmb k J
      ⟨fun i ↦ p (i, false), fun _ _ h ↦ congrArg Prod.fst (p.injective h)⟩
    let H := typeAOrthogonalBlockSubgroup A.val
    let x := coordinatePairWedge p c ⊗ₜ[ℂ] coordinatePairWedge p c
    let P := typeAOrthogonalExteriorOrbit k x
    ∃ f : P.toRepresentation.IntertwiningMap
      (coind H.subtype (Representation.trivial ℂ H ℂ)), f ≠ 0 ∧
        ∀ (y : P.toSubmodule) (g : K), (f y).val g = exteriorTensorDiagonal k (E[k] g y.val) A := by
  intro A H x P
  let χ := Representation.trivial ℂ H ℂ
  let δ : V[k] →ₗ[ℂ] ℂ := (LinearMap.proj A).comp (exteriorTensorDiagonal k)
  let L : V[k] →ₗ[ℂ] (K → ℂ) := LinearMap.pi (fun g ↦ δ.comp (E[k] g))
  let f : P.toRepresentation.IntertwiningMap (coind H.subtype χ) :=
    ⟨(L.comp P.toSubmodule.subtype).codRestrict (coindV H.subtype χ) (fun y h g ↦ by
      change δ (E[k] ((h : K) * g) y.val) = δ (E[k] g y.val)
      rw [map_mul, Module.End.mul_apply]
      exact typeAExteriorBlockCoefficient_invariant A h h.property _), fun g ↦ by
      apply LinearMap.ext
      intro y
      apply Subtype.ext
      funext t
      change δ (E[k] t (E[k] g y.val)) = δ (E[k] (t * g) y.val)
      rw [map_mul, Module.End.mul_apply]⟩
  have hx : x ∈ P.toSubmodule := Submodule.subset_span ⟨1, by simp⟩
  let y : P.toSubmodule := ⟨x, hx⟩
  have hδ : δ x = 1 := by
    change (exteriorTensorDiagonal k (coordinatePairWedge p c ⊗ₜ[ℂ] coordinatePairWedge p c)) A = 1
    exact (congrFun (exteriorTensorDiagonal_isotropicWedgeSquare p c hc) A).trans
      (twoRowPolytabloid_first_entries p)
  refine ⟨f, ?_, fun _ _ ↦ rfl⟩
  intro h
  have he := congrArg (fun F : coindV H.subtype χ ↦ F.val 1) (DFunLike.congr_fun h y)
  change δ (E[k] 1 x) = 0 at he
  rw [map_one, Module.End.one_apply, hδ] at he
  exact one_ne_zero he

set_option backward.isDefEq.respectTransparency false in
/-- A linear image of an orthogonal exterior tensor orbit is smooth.

Blueprint: unitary_shimura.type_a_orthogonal_exterior_block_occurrence
-/
theorem contMDiff_typeAOrthogonalExteriorTensor_linearMap
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F]
    [IsScalarTower ℝ ℂ F] (j : J) (k : ℕ) (δ : V[k] →ₗ[ℂ] F) (x : V[k]) :
    let := typeAOrthogonalChartedSpace j
    ContMDiff Iₒ 𝓘(ℝ, F) ∞ (fun g : K ↦ δ (E[k] g x)) := by
  let := typeAOrthogonalChartedSpace j
  change ContMDiff Iₒ 𝓘(ℝ, F) ∞ (fun g : K ↦ δ (E[k] g x))
  let Q : K →* Matrix J J ℂ :=
    (algebraMap ℝ ℂ).mapMatrix.toMonoidHom.comp ((Units.coeHom M).comp (K).subtype)
  let : Module ℝ V[k] := Module.restrictScalars ℝ ℂ _
  let : IsScalarTower ℝ ℂ V[k] := IsScalarTower.restrictScalars ℝ ℂ _
  have hV : Module.Finite ℂ V[k] := inferInstance
  have hm : ContMDiff Iₒ 𝓘(ℝ, M) ∞ (fun g : K ↦ g.val.val) :=
    Units.contMDiff_val.comp (contMDiff_typeAOrthogonal_subtype j)
  have hQ (u v : J) : ContMDiff Iₒ 𝓘(ℝ, ℂ) ∞ (fun g : K ↦ Q g u v) := by
    let L : M →ₗ[ℝ] ℝ :=
      ⟨⟨fun A ↦ A u v, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
    exact Complex.ofRealCLM.contDiff.contMDiff.comp (L.toContinuousLinearMap.contDiff.contMDiff.comp hm)
  have hsm : IsSmoothFiniteRepresentation (W := V[k]) (I := Iₒ) hV E[k] := by
    change IsSmoothFiniteRepresentation (W := V[k]) (I := Iₒ) hV
      (matrixExteriorTensorRepresentation Q k)
    exact isSmoothFiniteRepresentation_matrixExteriorTensor (I := Iₒ) Q k hV hQ
  exact contMDiff_linearMap_finite_orbit hV E[k] hsm δ x

set_option backward.isDefEq.respectTransparency false in
/-- The occurrence in the orthogonal homogeneous-space functions is
realized by smooth compact-finite functions.

Blueprint: unitary_shimura.type_a_orthogonal_exterior_block_occurrence
-/
theorem exists_typeAOrthogonalExteriorOrbit_smooth_intertwiner_coind_block (j : J) (k : ℕ)
    (p : Fin k × Bool ↪ J) (c : Fin k → ℂ) (hc : ∀ i, c i * c i = -1) :
    let := typeAOrthogonalChartedSpace j
    let A := powersetCard.ofFinEmb k J
      ⟨fun i ↦ p (i, false), fun _ _ h ↦ congrArg Prod.fst (p.injective h)⟩
    let H := typeAOrthogonalBlockSubgroup A.val
    let x := coordinatePairWedge p c ⊗ₜ[ℂ] coordinatePairWedge p c
    let P := typeAOrthogonalExteriorOrbit k x
    let ρ := coind H.subtype (Representation.trivial ℂ H ℂ)
    ∃ f : P.toRepresentation.IntertwiningMap ρ, f ≠ 0 ∧
      ∀ y : P.toSubmodule,
        ContMDiff Iₒ 𝓘(ℝ, ℂ) ∞ (f y).val ∧ f y ∈ kFiniteVectors ρ := by
  intro atlas A H x P ρ
  let := atlas
  obtain ⟨f, hf, hval⟩ := exists_typeAOrthogonalExteriorOrbit_intertwiner_coind_block k p c hc
  let δ : V[k] →ₗ[ℂ] ℂ := (LinearMap.proj A).comp (exteriorTensorDiagonal k)
  let : IsNoetherian ℂ V[k] := isNoetherian_of_isNoetherianRing_of_finite ℂ V[k]
  let : Module.Finite ℂ P.toSubmodule :=
    Module.Finite.of_injective P.toSubmodule.subtype Subtype.val_injective
  refine ⟨f, hf, fun y ↦ ⟨?_, ?_⟩⟩
  · have he : (f y).val = fun g ↦ δ (E[k] g y.val) := funext (hval y)
    rw [he]
    exact contMDiff_typeAOrthogonalExteriorTensor_linearMap j k δ y.val
  · exact ⟨f.range, ⟨y, rfl⟩, Module.Finite.range f.toLinearMap⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1200000 in
/-- All intertwiners into the homogeneous-space functions of a smaller
coordinate block vanish.

Blueprint: unitary_shimura.type_a_orthogonal_exterior_block_occurrence
-/
theorem typeAOrthogonalExteriorOrbit_coind_eq_zero_of_smaller
    (j : J) (A : Finset J) (k : ℕ) (hA : A.card < k + 1)
    (hcard : 2 * (k + 1) ≤ Fintype.card J)
    (p : Fin (k + 1) × Bool ↪ J) (c : Fin (k + 1) → ℂ) (hc : ∀ i, c i * c i = -1) :
    let x := coordinatePairWedge p c ⊗ₜ[ℂ] coordinatePairWedge p c
    let P := typeAOrthogonalExteriorOrbit (k + 1) x
    let H := typeAOrthogonalBlockSubgroup A
    ∀ f : P.toRepresentation.IntertwiningMap (coind H.subtype (Representation.trivial ℂ H ℂ)),
      f = 0 := by
  intro x P H f
  let := typeAOrthogonalChartedSpace j
  let : CompactSpace (K : Type _) := compactSpace_typeAGeneralLinearOrthogonalSubgroup j
  have hclosed : IsClosed (H : Set K) := by
    unfold H typeAOrthogonalBlockSubgroup
    exact Set.isClosed_centralizer _
  let : CompactSpace (H : Type _) := isCompact_iff_compactSpace.mp hclosed.isCompact
  let : AddCommGroup V[k + 1] := Module.addCommMonoidToAddCommGroup ℂ
  let : AddCommGroup P.toSubmodule := Submodule.addCommGroup (R := ℂ) P.toSubmodule
  let : IsNoetherian ℂ V[k + 1] := isNoetherian_of_isNoetherianRing_of_finite ℂ V[k + 1]
  let : Module.Finite ℂ P.toSubmodule :=
    Module.Finite.of_injective P.toSubmodule.subtype Subtype.val_injective
  let π : Representation ℂ H P.toSubmodule := P.toRepresentation.comp H.subtype
  let χ := Representation.trivial ℂ H ℂ
  let ρ := coind H.subtype χ
  let l : P.toSubmodule →ₗ[ℂ] ℂ :=
    ((LinearMap.proj 1).comp (coindV H.subtype χ).subtype).comp f.toLinearMap
  have hval (g : K) (y : P.toSubmodule) : l (P.toRepresentation g y) = (f y).val g := by
    have he := congrArg (fun z : coindV H.subtype χ ↦ z.val 1)
      (f.isIntertwining P.toRepresentation ρ g y)
    change l (P.toRepresentation g y) = (f y).val (1 * g) at he
    simpa only [one_mul] using he
  have hl (g : H) (y : P.toSubmodule) : l (π g y) = l y := by
    have he := (f y).property g 1
    change (f y).val ((g : K) * 1) = l y at he
    change l (P.toRepresentation (g : K) y) = l y
    rw [hval]
    simpa only [mul_one] using he
  let : Module.Free ℂ P.toSubmodule := Module.Free.of_divisionRing ℂ P.toSubmodule
  let e := (Module.finBasis ℂ P.toSubmodule).equivFun
  have hleft : ∃ r : V[k + 1] →ₗ[ℂ] P.toSubmodule,
      r.comp P.toSubmodule.subtype = LinearMap.id :=
    LinearMap.exists_leftInverse_of_injective P.toSubmodule.subtype P.toSubmodule.ker_subtype
  obtain ⟨r, hr⟩ := hleft
  let L := e.toLinearMap.comp r
  have hL (g : H) (y : P.toSubmodule) : L (E[k + 1] (g : K) y.val) = e (π g y) := by
    change e (r (π g y).val) = _
    exact congrArg e (LinearMap.congr_fun hr (π g y))
  have hlzero (y : P.toSubmodule) : l y = 0 := by
    have hcont : Continuous (fun g : H ↦ e (π g y)) := by
      have hs := (contMDiff_typeAOrthogonalExteriorTensor_linearMap j (k + 1) L y.val).continuous
      simpa only [Function.comp_def, hL] using hs.comp (continuous_subtype_val : Continuous ((↑) : H → K))
    obtain ⟨a, ha⟩ := exists_compact_fixed_mean_of_continuous_orbit π e y hcont
    have hz : a.val = 0 := by
      apply Subtype.ext
      exact eq_zero_of_typeAOrthogonalExteriorOrbit_blockFixed A k hA hcard p c hc
        a.val.val a.val.property (fun g hg ↦ congrArg Subtype.val (a.property ⟨g, hg⟩))
    exact (ha l hl).symm.trans (by rw [hz, map_zero])
  apply DFunLike.ext
  intro y
  apply Subtype.ext
  funext g
  exact (hval g y).symm.trans (hlzero _)

end Langlands.RealCoveringGroups
