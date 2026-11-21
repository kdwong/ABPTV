import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactSphericalJointEigenweights
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAGrassmannColumnWeights
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAOrthogonalBlockExteriorPairing
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeACayleyRotations
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalExteriorCompactRealization

/-! # Real Grassmannian occurrence for even dominant orthogonal weights -/

noncomputable section

open Matrix Module Representation Set
open scoped ContDiff Manifold Matrix.Norms.Operator TensorProduct

namespace Langlands.RealCoveringGroups

attribute [local instance] LieRing.ofAssociativeRing
open scoped SpecialOrthogonalCayley
set_option quotPrecheck false

variable {J : Type} {β : Type*} [Fintype J] [LinearOrder J] [Fintype β] [DecidableEq β]

local notation "SO" => ↥(Matrix.specialOrthogonalGroup J ℝ)
local notation "K" => typeAGeneralLinearOrthogonalSubgroup J
local notation "S" => LieSubalgebra.toSubmodule (LieAlgebra.Orthogonal.so J ℝ)
local notation "Iₛ" => 𝓘(ℝ, ↥S)
local notation "𝔨" => GroupLieAlgebra Iₛ SO
local notation "ιₛ" => ((GeneralLinearGroup.det.comp (K).subtype).ker.subtype.comp
  (typeASpecialOrthogonalToDeterminantKernel (J := J)))
local notation "L[" opp "]" => skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix opp)
local notation "W[" d "]" => (⋀[ℂ]^d (J → ℂ))
local notation "V[" d "]" => (W[d] ⊗[ℂ] W[d])
local notation "D" => complexifiedFiniteRepresentationDifferential

local instance grassmannOccurrenceTensorAddCommGroup (d : ℕ) : AddCommGroup V[d] := Module.addCommMonoidToAddCommGroup ℂ
local instance grassmannOccurrenceRealModule (V : Type*) [AddCommGroup V] [Module ℂ V] : Module ℝ V :=
  Module.restrictScalars ℝ ℂ V
local instance grassmannOccurrenceScalarTower (V : Type*) [AddCommGroup V] [Module ℂ V] : IsScalarTower ℝ ℂ V :=
  IsScalarTower.restrictScalars ℝ ℂ V

local instance grassmannOccurrenceRegularity : LieGroup Iₛ (minSmoothness ℝ 3) SO :=
  LieGroup.of_le (n := ∞) (by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact ENat.LEInfty.out)

local instance grassmannOccurrenceTopologicalGroup : IsTopologicalGroup SO :=
  topologicalGroup_of_lieGroup Iₛ ∞

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2500000 in
/-- Every even dominant weight supported on the split planes is realized in
the actual smooth compact-finite real Grassmannian representation.

Blueprint: unitary_shimura.type_a_grassmann_highest_weight_occurrence
-/
theorem exists_typeAGrassmannOccurrence_of_evenDominantWeight {r q : ℕ} (hq : q ≤ r)
    (opp : J → J) (ho : Function.Involutive opp) (p : Fin r ↪ J) (h : J → ℝ)
    (hh : ∀ x, h (opp x) = -h x) (hinj : Function.Injective h)
    (hpos : ∀ i, 0 < h (p i)) (hsurj : ∀ x, 0 < h x → ∃ i, p i = x)
    (horder : StrictAnti (h ∘ p))
    (e : Fin r → (Fin 2 ⊕ β) ≃ J)
    (he₀ : ∀ i, e i (.inl 0) = opp (p i)) (he₁ : ∀ i, e i (.inl 1) = p i)
    (F : LieAlgebra.Orthogonal.so J ℂ ≃ₗ⁅ℂ⁆ L[opp])
    (hF : ∀ i, (F.symm (orthogonalPairingRootVector opp ho (p i) (p i)) : Matrix J J ℂ) =
      Complex.I • (Matrix.single (opp (p i)) (p i) 1 - Matrix.single (p i) (opp (p i)) 1))
    (b : Basis J ℂ (J → ℂ))
    (hb : ∀ i x, (x = p i ∨ x = opp (p i)) → ∃ a c : ℂ, c * c = -1 ∧
      b x = a • (Pi.basisFun ℂ J (p i) + c • Pi.basisFun ℂ J (opp (p i))))
    (heig : ∀ i x,
      (F.symm (orthogonalPairingRootVector opp ho (p i) (p i)) : Matrix J J ℂ).toLin' (b x) =
        (((if x = p i then (1 : ℤ) else 0) - (if x = opp (p i) then 1 else 0) : ℤ) : ℂ) • b x)
    (A : Finset J) (hA₀ : ∀ i, p i ∉ A) (hA₁ : ∀ i, i.val < q → opp (p i) ∈ A)
    (m : Fin r → ℤ) (hm : ∀ i, Even (m i)) (hdom : ∀ i j, i < j → |m j| ≤ m i)
    (hz : ∀ i, q ≤ i.val → m i = 0) (hε : (∃ x, opp x = x) → ∀ i, 0 ≤ m i) :
    let C := (typeAOrthogonalBlockSubgroup A).comap ιₛ
    let G := smoothLocallyFinitePart Iₛ (coind C.subtype (Representation.trivial ℂ C ℂ))
    ∃ (φ : (ℂ ⊗[ℝ] 𝔨) ≃ₗ⁅ℂ⁆ L[opp])
      (T : FDRep ℂ SO) (hs : IsSmoothFiniteRepresentation (I := Iₛ) inferInstance T.ρ),
      IsIrreducible T.ρ ∧
      (∀ (z : ℂ) (X : 𝔨) (i j : J), (F.symm (φ (z ⊗ₜ[ℝ] X)) : Matrix J J ℂ) i j =
        z * (((2 : ℝ) • ((show ↥S from X) : Matrix J J ℝ)) i j : ℝ)) ∧
      (∀ i, φ (Complex.I ⊗ₜ[ℝ] rootCompactGenerator (I := Iₛ) (typeACompactPlaneRotation (e i))
        (typeACompactPlaneRotation_zero (e i))) = orthogonalPairingRootVector opp ho (p i) (p i)) ∧
      ∃ (f : IntertwiningMap T.ρ G.toRepresentation) (v : T), Function.Injective f ∧
        (f v).val.val 1 ≠ 0 ∧
        (∀ i, D inferInstance T.ρ hs (φ.symm (orthogonalPairingRootVector opp ho (p i) (p i))) v =
          (m i : ℂ) • v) ∧
        ∀ i j, h j < h i →
          D inferInstance T.ρ hs (φ.symm (orthogonalPairingRootVector opp ho i j)) v = 0 := by
  classical
  intro C G
  obtain ⟨_, _, hrot⟩ :=
    exists_specialOrthogonalCayleyPairedRotations opp ho p e he₀ he₁ F hF b heig
  obtain ⟨d₀, hd₀⟩ := exists_specialOrthogonalCayleyLieEquiv_so (J := J)
  obtain ⟨C₀, hC₀⟩ := exists_complexification_orthogonal_so_equiv_of_lieEquiv d₀
  let φ := C₀.trans F
  have hactual (z : ℂ) (X : 𝔨) (i j : J) :
      (F.symm (φ (z ⊗ₜ[ℝ] X)) : Matrix J J ℂ) i j =
        z * (((2 : ℝ) • ((show ↥S from X) : Matrix J J ℝ)) i j : ℝ) := by
    change (F.symm (F (C₀ (z ⊗ₜ[ℝ] X))) : Matrix J J ℂ) i j = _
    rw [F.symm_apply_apply, hC₀, hd₀]
  have hφ (i : Fin r) : φ (Complex.I ⊗ₜ[ℝ] rootCompactGenerator (I := Iₛ)
      (typeACompactPlaneRotation (e i)) (typeACompactPlaneRotation_zero (e i))) =
      orthogonalPairingRootVector opp ho (p i) (p i) := by
    let X := rootCompactGenerator (I := Iₛ) (typeACompactPlaneRotation (e i))
      (typeACompactPlaneRotation_zero (e i))
    apply F.symm.injective
    apply Subtype.ext
    change (F.symm (φ (Complex.I ⊗ₜ[ℝ] X)) : Matrix J J ℂ) =
      (F.symm (orthogonalPairingRootVector opp ho (p i) (p i)) : Matrix J J ℂ)
    rw [hF i]
    have hv := specialOrthogonalCayleyLieEquiv_so_plane d₀ hd₀ (e i)
    change (d₀ X : Matrix J J ℝ) = _ at hv
    ext a b
    rw [hactual, ← hd₀, hv, he₀, he₁]
    simp [Matrix.single_apply]
    split_ifs <;> norm_num
  let R := orthogonalPairingRootVector opp ho
  let P := {ij : J × J // h ij.2 < h ij.1}
  let X : Fin r ⊕ P → ℂ ⊗[ℝ] 𝔨 :=
    Sum.elim (fun i ↦ φ.symm (R (p i) (p i))) (fun ij ↦ φ.symm (R ij.val.1 ij.val.2))
  let Ω : (Fin r → ℤ) →+ (Fin r ⊕ P → ℂ) :=
    { toFun := fun u ↦ Sum.elim (fun i ↦ (u i : ℂ)) (fun _ ↦ 0)
      map_zero' := by
        funext t
        cases t <;> simp
      map_add' := fun u v ↦ by
        funext t
        cases t <;> simp }
  let B := compactSphericalJointEigenweights C.subtype X
  let Q : SO →* Matrix J J ℂ :=
    (algebraMap ℝ ℂ).mapMatrix.toMonoidHom.comp (Matrix.specialOrthogonalGroup J ℝ).subtype
  have hentry (i j : J) : ContMDiff Iₛ 𝓘(ℝ, ℂ) ∞ (fun g : SO ↦ Q g i j) :=
    Complex.ofRealCLM.contDiff.contMDiff.comp (contMDiff_specialOrthogonalCayley_entry i j)
  have hpq (i j : Fin r) : p i ≠ opp (p j) := by
    intro he
    have he' := congrArg h he
    rw [hh] at he'
    linarith [hpos i, hpos j]
  let neg := decide (∃ i : Fin r, m i < 0)
  have hneg (hx : ∃ x, opp x = x) : neg = false :=
    decide_eq_false (fun ⟨i, hi⟩ ↦ (not_lt_of_ge (hε hx i)) hi)
  have hcol (d : ℕ) (hd : d ≤ q) : Ω (typeAExteriorHighestWeight d neg) ∈ B := by
    let ρ := compactExteriorTensorRepresentation (ι := J) d
    let hV : Module.Finite ℂ V[d] := inferInstance
    have hρeq : matrixExteriorTensorOfDegrees Q Q d d = ρ := rfl
    let hQ := isSmoothFiniteRepresentation_matrixExteriorTensorOfDegrees (I := Iₛ)
      Q Q d d hV hentry hentry
    have hρ : IsSmoothFiniteRepresentation (I := Iₛ) hV ρ := hρeq ▸ hQ
    let bT := Basis.tensorProduct (b.exteriorPower d) (b.exteriorPower d)
    have hD (i : Fin r) (ST : powersetCard J d × powersetCard J d) :
        complexifiedFiniteRepresentationLieHom hV ρ hρ (φ.symm (R (p i) (p i))) (bT ST) =
          (orthogonalExteriorPairWeight p (opp ∘ p) ST.1.val ST.2.val i : ℂ) • bT ST := by
      dsimp only [R]
      rw [← hφ i, φ.symm_apply_apply, complexifiedFiniteRepresentationLieHom_apply]
      have hE := imaginaryDifferential_matrixExteriorTensorOfDegrees_apply_pairedBasis
        Q d d hV hQ (typeACompactPlaneRotation (e i))
        (contMDiff_typeACompactPlaneRotation_cayley (e i))
        (typeACompactPlaneRotation_zero (e i)) b p (opp ∘ p) i (hrot i) ST
      exact hE
    obtain ⟨ST, _, hw, hr⟩ := exists_typeAExteriorOrbit_prescribedHighestWeight
      ho p h hh hinj hpos hsurj horder d (hd.trans hq) neg hneg b φ hV hρ hD
    let w := typeAExteriorHighestWeight (l := r) d neg
    obtain ⟨hbnd, _, _, hcount, hcount'⟩ := typeAExteriorHighestWeight_properties (hd.trans hq) neg
    have hST (i : Fin r) :
        orthogonalExteriorPairWeight p (opp ∘ p) ST.1.val ST.2.val i = w i :=
      Int.cast_injective (smul_left_injective ℂ (m := bT ST) (bT.ne_zero ST)
        ((hD i ST).symm.trans (hw i)))
    obtain ⟨s, a, c, j, hc, hs, hvec⟩ :=
      exists_coordinatePairWedge_of_equal_exterior_degrees_with_support
        p (opp ∘ p) p.injective (ho.injective.comp p.injective) hpq b hb w hbnd d
        hcount hcount' ST.1 ST.2 hST
    have hs₀ (i : Fin d) : s (i, false) ∉ A := by
      rw [(hs i).2.1]
      exact hA₀ (j i)
    have hs₁ (i : Fin d) : s (i, true) ∈ A := by
      rw [(hs i).2.2]
      apply hA₁
      have hi : (j i).val < d := by
        by_contra! hz
        exact (hs i).1 (by simp [w, typeAExteriorHighestWeight, not_lt.mpr hz])
      exact hi.trans_le hd
    let l := typeAExteriorBlockPairing A d
    have hpair : l (coordinatePairWedge s c ⊗ₜ[ℂ] coordinatePairWedge s c) ≠ 0 :=
      typeAExteriorBlockPairing_coordinatePairWedge_ne_zero_of_second A s c hc hs₀ hs₁
    have ha : a * a ≠ 0 := fun hn ↦ bT.ne_zero ST (by simpa only [hn, zero_smul] using hvec)
    have hl : l (bT ST) ≠ 0 := by
      rw [hvec, map_smul, smul_eq_mul]
      exact mul_ne_zero ha hpair
    let T := FDRep.of ρ
    refine ⟨T, hρ, bT ST, l, hl, ?_, ?_⟩
    · intro g y
      change l (ρ (g : SO) y) = l y
      rw [← typeAOrthogonalExteriorTensor_apply_specialOrthogonal d g.val]
      exact typeAExteriorBlockPairing_invariant A d (ιₛ g.val) g.property y
    · rintro (i | ⟨⟨i, j⟩, hij⟩)
      · exact hw i
      · exact (hr i j hij).trans (zero_smul ℂ (bT ST)).symm
  obtain ⟨N, d, hd, hm⟩ := exists_typeAGrassmannColumnSum m hm hdom hz
  have hmem : Ω m ∈ B := by
    rw [← hm, map_sum]
    exact B.sum_mem (fun t _ ↦ hcol (d t) (hd t))
  obtain ⟨T, hs, hir, f, v, hf, hv, hw⟩ :=
    exists_smoothIrreducibleCoinduced_of_mem_compactSphericalJointEigenweights C.subtype X (Ω m) hmem
  exact ⟨φ, T, hs, hir, hactual, hφ, f, v, hf, hv, fun i ↦ hw (.inl i),
    fun i j hij ↦ (hw (.inr ⟨(i, j), hij⟩)).trans (zero_smul ℂ v)⟩

end Langlands.RealCoveringGroups
