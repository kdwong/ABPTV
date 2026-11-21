import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAHighestWeightPairing
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAEvenGrassmannReflectedSummand
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAOrthogonalGrassmannRestriction

/-! # The two restriction cases for even orthogonal Grassmannian types -/

noncomputable section

open Matrix Module Representation LieAlgebra.Orthogonal
open scoped ContDiff Manifold Matrix.Norms.Operator MonoidAlgebra TensorProduct

namespace Langlands.RealCoveringGroups

open scoped SpecialOrthogonalCayley
attribute [local instance] LieRing.ofAssociativeRing
set_option quotPrecheck false

local notation "T[" r "]" => (Fin (r + 1) ⊕ Fin (r + 1))
local notation "K[" J "]" => typeAGeneralLinearOrthogonalSubgroup J
local notation "SO[" J "]" => ↥(Matrix.specialOrthogonalGroup J ℝ)
local notation "S[" J "]" => LieSubalgebra.toSubmodule (so J ℝ)
local notation "Iₛ[" J "]" => 𝓘(ℝ, ↥S[J])
local notation "𝔨[" J "]" => GroupLieAlgebra Iₛ[J] SO[J]
local notation "L[" op "]" => skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix op)
local notation "N[" J "]" => (GeneralLinearGroup.det.comp (K[J]).subtype).ker
local notation "ιₛ[" U "]" => (N[U].subtype.comp
  (typeASpecialOrthogonalToDeterminantKernel (J := U)))

local instance {J : Type*} [Fintype J] [DecidableEq J] :
    LieGroup Iₛ[J] (minSmoothness ℝ 3) SO[J] :=
  LieGroup.of_le (n := ∞) (by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact ENat.LEInfty.out)

private theorem intertwining_range_le_or_disjoint
    {H U W V : Type*} [Group H]
    [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W]
    [AddCommGroup V] [Module ℂ V]
    {τ : Representation ℂ H U} [IsIrreducible τ]
    {σ : Representation ℂ H W} {ρ : Representation ℂ H V}
    (j : τ.IntertwiningMap ρ) (k : σ.IntertwiningMap ρ) :
    LinearMap.range j.toLinearMap ≤ LinearMap.range k.toLinearMap ∨
      Disjoint (LinearMap.range j.toLinearMap) (LinearMap.range k.toLinearMap) := by
  let P : Subrepresentation τ :=
    { toSubmodule := (LinearMap.range k.toLinearMap).comap j.toLinearMap
      apply_mem_toSubmodule := by
        intro s x hx
        obtain ⟨y, hy⟩ := hx
        refine ⟨σ s y, ?_⟩
        change k (σ s y) = j (τ s x)
        change k y = j x at hy
        rw [k.isIntertwining σ ρ, j.isIntertwining τ ρ, hy] }
  rcases eq_bot_or_eq_top P with hbot | htop
  · right
    apply Submodule.disjoint_def.mpr
    intro x hxj hxk
    obtain ⟨w, hw⟩ := hxj
    change j w = x at hw
    have hm : w ∈ P.toSubmodule := by
      change j w ∈ LinearMap.range k.toLinearMap
      rwa [hw]
    rw [hbot] at hm
    have hw₀ : w = 0 := (Submodule.mem_bot (R := ℂ)).mp hm
    simpa only [hw₀, map_zero] using hw.symm
  · left
    rintro x ⟨w, rfl⟩
    have hm : w ∈ P.toSubmodule := by rw [htop]; exact Submodule.mem_top
    exact hm

set_option backward.isDefEq.respectTransparency false in
private theorem orthogonal_surjective_of_reflection_stable_range
    {J V W : Type*} [Fintype J] [DecidableEq J]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (ρ : Representation ℂ K[J] V) [IsIrreducible ρ]
    (τ : Representation ℂ SO[J] W)
    (j : τ.IntertwiningMap (ρ.comp ιₛ[J])) (hj : Function.Injective j)
    (w : W) (hw : w ≠ 0) (b : J)
    (hstable : ∀ x ∈ j.range.toSubmodule,
      ρ (typeAOrthogonalReflection b) x ∈ j.range.toSubmodule) : Function.Surjective j := by
  let g := typeAOrthogonalReflection b
  have hso (s : SO[J]) (x : V) (hx : x ∈ j.range.toSubmodule) :
      ρ (ιₛ[J] s) x ∈ j.range.toSubmodule := j.range.apply_mem_toSubmodule s hx
  have hpre (k : K[J]) (hk : k ∈ N[J]) : ∃ s : SO[J], ιₛ[J] s = k := by
    obtain ⟨s, hs⟩ := typeASpecialOrthogonalToDeterminantKernel_surjective (J := J) ⟨k, hk⟩
    exact ⟨s, congrArg Subtype.val hs⟩
  let A : Subrepresentation ρ :=
    { toSubmodule := j.range.toSubmodule
      apply_mem_toSubmodule := by
        intro k x hx
        rcases typeAOrthogonal_mem_kernel_or_translate b k with hk | hk
        · obtain ⟨s, hs⟩ := hpre k hk
          rw [← hs]
          exact hso s x hx
        · obtain ⟨s, hs⟩ := hpre (g⁻¹ * k) hk
          have he : g * ιₛ[J] s = k := by rw [hs]; exact mul_inv_cancel_left g k
          rw [← he, map_mul, Module.End.mul_apply]
          exact hstable _ (hso s x hx) }
  have hA : A ≠ ⊥ := by
    intro h
    have hm : j w ∈ A.toSubmodule := ⟨w, rfl⟩
    rw [h] at hm
    exact hw (hj (((Submodule.mem_bot (R := ℂ)).mp hm).trans (map_zero j).symm))
  have ht : A = ⊤ := (eq_bot_or_eq_top A).resolve_left hA
  intro x
  have hm : x ∈ A.toSubmodule := by rw [ht]; exact Submodule.mem_top
  exact hm

local notation "op[" r "]" => (orthogonalEvenOpposite (ι := Fin (r + 1)))
local notation "ho[" r "]" => (orthogonalEvenOpposite_involutive (ι := Fin (r + 1)))

private theorem evenHeight_opp (r : ℕ) (x : T[r]) :
    evenDecreasingPairHeight (r + 1) (op[r] x) = -evenDecreasingPairHeight (r + 1) x := by
  rcases x with i | i <;> simp [evenDecreasingPairHeight, orthogonalEvenOpposite]

private def evenPairedGrade (r : ℕ) : L[op[r]] :=
  orthogonalPairingDiagonal op[r] ho[r]
    (fun i ↦ (evenDecreasingPairHeight (r + 1) i : ℂ)) (by
      intro i
      rw [evenHeight_opp, Complex.ofReal_neg])

private def evenPairedGradeWeight (r : ℕ) (m : Fin (r + 1) → ℤ) : ℂ :=
  ∑ i, (evenDecreasingPairHeight (r + 1) (.inr i) : ℂ) * (m i : ℂ)

set_option backward.isDefEq.respectTransparency false in
private theorem evenPaired_grade_maximal (r : ℕ)
    {W : Type*} [AddCommGroup W] [Module ℂ W] [Module ℝ W] [IsScalarTower ℝ ℂ W]
    (hW : Module.Finite ℂ W) (τ : Representation ℂ SO[T[r]] W) [IsIrreducible τ]
    (hτ : IsSmoothFiniteRepresentation (I := Iₛ[T[r]]) hW τ)
    (e : (ℂ ⊗[ℝ] 𝔨[T[r]]) ≃ₗ⁅ℂ⁆ L[op[r]])
    (v : W) (hv : v ≠ 0) (m : Fin (r + 1) → ℤ) :
    let d := (complexifiedFiniteRepresentationLieHom hW τ hτ).comp e.symm.toLieHom
    let h := evenDecreasingPairHeight (r + 1)
    let Q := orthogonalPairingRootVector op[r] ho[r]
    (∀ i, d (Q (.inr i) (.inr i)) v = (m i : ℂ) • v) →
    (∀ i j, h j < h i → d (Q i j) v = 0) →
    d (evenPairedGrade r) v = evenPairedGradeWeight r m • v ∧
      (∀ (z : ℂ) (w : W), w ≠ 0 → d (evenPairedGrade r) w = z • w →
        z.re ≤ (evenPairedGradeWeight r m).re) ∧
      (d (evenPairedGrade r)).eigenspace (evenPairedGradeWeight r m) = ℂ ∙ v := by
  intro d h Q hw hp
  let : ConnectedSpace SO[T[r]] :=
    (pathConnectedSpace_standardSpecialOrthogonal (J := T[r])).connectedSpace
  let : LieRingModule L[op[r]] W := LieRingModule.compLieHom W d
  let : LieModule ℂ L[op[r]] W := LieModule.compLieHom W d
  let : LieModule.IsIrreducible ℂ L[op[r]] W := isIrreducible_orthogonal_differential hW τ hτ e
  let y : Fin (r + 1) ↪ T[r] := ⟨Sum.inr, Sum.inr_injective⟩
  have hsep (i j : Fin (r + 1)) : y i ≠ op[r] (y j) := Sum.inr_ne_inl
  have hcov (x : T[r]) : (∃ i, y i = x) ∨ (∃ i, op[r] (y i) = x) ∨ op[r] x = x := by
    rcases x with i | i
    · exact Or.inr (Or.inl ⟨i, rfl⟩)
    · exact Or.inl ⟨i, rfl⟩
  have hd (a : T[r] → ℂ) (ha : ∀ i, a (op[r] i) = -a i) :
      ⁅orthogonalPairingDiagonal op[r] ho[r] a ha, v⁆ =
        (∑ i, a (y i) * (m i : ℂ)) • v := by
    rw [orthogonalPairingDiagonal_eq_sum_coordinates ho[r] y hsep hcov a ha]
    exact lie_eq_sum_smul_of_jointEigenvector
      (fun i ↦ Q (y i) (y i)) (a ∘ y) (fun i ↦ (m i : ℂ)) v hw
  have he : d (evenPairedGrade r) v = evenPairedGradeWeight r m • v := hd _ _
  exact ⟨he, (orthogonalPairing_grading_maximality_and_line ho[r] h (evenHeight_opp r)
    (evenDecreasingPairHeight_injective (r + 1)) _ v hv
    (fun a ha ↦ ⟨_, hd a ha⟩) hp he)⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1900000 in
/-- Two canonical paired highest-weight realizations of the same
connected type have the same integral weight and highest-weight line.

Blueprint: unitary_shimura.type_a_even_paired_highest_weight_uniqueness
-/
theorem typeAEvenPairedHighestWeights_agree (r : ℕ)
    {W : Type*} [AddCommGroup W] [Module ℂ W] [Module ℝ W] [IsScalarTower ℝ ℂ W]
    (hW : Module.Finite ℂ W) (τ : Representation ℂ SO[T[r]] W) [IsIrreducible τ]
    (hτ : IsSmoothFiniteRepresentation (I := Iₛ[T[r]]) hW τ)
    (e e' : (ℂ ⊗[ℝ] 𝔨[T[r]]) ≃ₗ⁅ℂ⁆ L[op[r]])
    (Z : Fin (r + 1) → ℂ ⊗[ℝ] 𝔨[T[r]])
    (he : ∀ i, e (Z i) = orthogonalPairingRootVector op[r] ho[r] (.inr i) (.inr i))
    (he' : ∀ i, e' (Z i) = orthogonalPairingRootVector op[r] ho[r] (.inr i) (.inr i))
    (v w : W) (hv : v ≠ 0) (hw : w ≠ 0) (m n : Fin (r + 1) → ℤ) :
    let d := (complexifiedFiniteRepresentationLieHom hW τ hτ).comp e.symm.toLieHom
    let d' := (complexifiedFiniteRepresentationLieHom hW τ hτ).comp e'.symm.toLieHom
    let h := evenDecreasingPairHeight (r + 1)
    let Q := orthogonalPairingRootVector op[r] ho[r]
    (∀ i, d (Q (.inr i) (.inr i)) v = (m i : ℂ) • v) →
    (∀ i, d' (Q (.inr i) (.inr i)) w = (n i : ℂ) • w) →
    (∀ i j, h j < h i → d (Q i j) v = 0) →
    (∀ i j, h j < h i → d' (Q i j) w = 0) →
    m = n ∧ w ∈ ℂ ∙ v := by
  intro d d' h Q hvD hwD hvR hwR
  let y : Fin (r + 1) ↪ T[r] := ⟨Sum.inr, Sum.inr_injective⟩
  have hsep (i j : Fin (r + 1)) : y i ≠ op[r] (y j) := Sum.inr_ne_inl
  have hcov (x : T[r]) : (∃ i, y i = x) ∨ (∃ i, op[r] (y i) = x) ∨ op[r] x = x := by
    rcases x with i | i
    · exact Or.inr (Or.inl ⟨i, rfl⟩)
    · exact Or.inl ⟨i, rfl⟩
  have hh (i : T[r]) : (h (op[r] i) : ℂ) = -(h i : ℂ) := by
    change (evenDecreasingPairHeight (r + 1) (op[r] i) : ℂ) =
      -(evenDecreasingPairHeight (r + 1) i : ℂ)
    rw [evenHeight_opp r i, Complex.ofReal_neg]
  have hH : evenPairedGrade r = ∑ i, (h (y i) : ℂ) • Q (y i) (y i) :=
    orthogonalPairingDiagonal_eq_sum_coordinates ho[r] y hsep hcov _ hh
  have hI (i : Fin (r + 1)) : e.symm (Q (y i) (y i)) = Z i :=
    e.symm_apply_eq.mpr (he i).symm
  have hI' (i : Fin (r + 1)) : e'.symm (Q (y i) (y i)) = Z i :=
    e'.symm_apply_eq.mpr (he' i).symm
  have hInv : e.symm (evenPairedGrade r) = e'.symm (evenPairedGrade r) := by
    rw [hH, map_sum, map_sum]
    simp only [map_smul, hI, hI']
  have hG : d (evenPairedGrade r) = d' (evenPairedGrade r) := by
    change complexifiedFiniteRepresentationLieHom hW τ hτ (e.symm (evenPairedGrade r)) =
      complexifiedFiniteRepresentationLieHom hW τ hτ (e'.symm (evenPairedGrade r))
    rw [hInv]
  obtain ⟨hvG, hvMax, hline⟩ := evenPaired_grade_maximal r hW τ hτ e v hv m hvD hvR
  obtain ⟨hwG, hwMax, _⟩ := evenPaired_grade_maximal r hW τ hτ e' w hw n hwD hwR
  have hvG' : d' (evenPairedGrade r) v = evenPairedGradeWeight r m • v := hG ▸ hvG
  have hwG' : d (evenPairedGrade r) w = evenPairedGradeWeight r n • w := hG.symm ▸ hwG
  have hzR := le_antisymm (hvMax _ w hw hwG') (hwMax _ v hv hvG')
  have hz : evenPairedGradeWeight r n = evenPairedGradeWeight r m := by
    apply Complex.ext hzR
    simp [evenPairedGradeWeight, Complex.mul_im]
  have hs : w ∈ ℂ ∙ v := by
    rw [← hline]
    apply Module.End.mem_eigenspace_iff.mpr
    simpa only [hz] using hwG'
  refine ⟨funext fun i ↦ ?_, hs⟩
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hs
  have hM : d (Q (.inr i) (.inr i)) w = (m i : ℂ) • w := by
    rw [← ha, map_smul, hvD]
    exact smul_comm _ _ _
  have hD : d (Q (.inr i) (.inr i)) = d' (Q (.inr i) (.inr i)) := by
    change complexifiedFiniteRepresentationLieHom hW τ hτ (e.symm (Q (y i) (y i))) =
      complexifiedFiniteRepresentationLieHom hW τ hτ (e'.symm (Q (y i) (y i)))
    rw [hI, hI']
  have hN : d (Q (.inr i) (.inr i)) w = (n i : ℂ) • w := hD.symm ▸ hwD i
  have hi : (m i : ℂ) = (n i : ℂ) := smul_left_injective ℂ hw (hM.symm.trans hN)
  exact_mod_cast hi

private theorem evenPairedGradeWeight_reflection (r : ℕ) (m : Fin (r + 1) → ℤ) :
    evenPairedGradeWeight r m -
      evenPairedGradeWeight r (fun i ↦ if i = Fin.last r then -m i else m i) =
        2 * (m (Fin.last r) : ℂ) := by
  classical
  have h : evenDecreasingPairHeight (r + 1) (.inr (Fin.last r)) = 1 := by
    change (((r + 1 : ℕ) : ℝ) - (r : ℝ)) = 1
    push_cast
    ring
  unfold evenPairedGradeWeight
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single (Fin.last r)]
  · simp [h, two_mul]
  · intro i _ hi
    simp [hi]
  · simp

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 4400000 in
/-- The final coordinate gives the two restriction cases for an irreducible
orthogonal type occurring in an even-dimensional Grassmannian.

Blueprint: unitary_shimura.type_a_even_grassmann_restriction_cases
-/
theorem exists_typeAEvenGrassmannRestriction_cases (r q : ℕ) (hq : q ≤ r + 1)
    {V W : Type*}
    [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]
    [AddCommGroup W] [Module ℂ W] [Module ℝ W] [IsScalarTower ℝ ℂ W]
    (hV : Module.Finite ℂ V) (hW : Module.Finite ℂ W)
    (ρ : Representation ℂ K[T[r]] V) [IsIrreducible ρ]
    (hρ : IsSmoothFiniteRepresentation (I := Iₛ[T[r]]) hV (ρ.comp ιₛ[T[r]]))
    (τ : Representation ℂ SO[T[r]] W) [IsIrreducible τ]
    (j : τ.IntertwiningMap (ρ.comp ιₛ[T[r]])) (hj : Function.Injective j) :
    let A := typeAGrassmannCoordinateBlock (⟨Sum.inl, Sum.inl_injective⟩ : Fin (r + 1) ↪ T[r]) hq
    let B := typeAOrthogonalBlockSubgroup A
    let P := coind B.subtype (Representation.trivial ℂ B ℂ)
    ∀ f : ρ.IntertwiningMap P, f ≠ 0 →
      ∃ (hτ : IsSmoothFiniteRepresentation (I := Iₛ[T[r]]) hW τ)
        (e : Fin (r + 1) → (Fin 2 ⊕ Fin (Fintype.card T[r] - 2)) ≃ T[r])
        (φ : (ℂ ⊗[ℝ] 𝔨[T[r]]) ≃ₗ⁅ℂ⁆ so T[r] ℂ)
        (F : so T[r] ℂ ≃ₗ⁅ℂ⁆ L[op[r]]),
        (∀ (z : ℂ) (X : 𝔨[T[r]]) (a b : T[r]), (φ (z ⊗ₜ[ℝ] X) : Matrix T[r] T[r] ℂ) a b =
          z * (((2 : ℝ) • ((show ↥S[T[r]] from X) : Matrix T[r] T[r] ℝ)) a b : ℝ)) ∧
        (∀ X : so T[r] ℂ, (X : Matrix T[r] T[r] ℂ) * orthogonalIsotropicChange =
          orthogonalIsotropicChange * (F X : Matrix T[r] T[r] ℂ)) ∧
        (∀ i, e i (.inl 0) = .inl i ∧ e i (.inl 1) = .inr i ∧
          (φ.trans F) (Complex.I ⊗ₜ[ℝ] rootCompactGenerator (I := Iₛ[T[r]])
            (typeACompactPlaneRotation (e i)) (typeACompactPlaneRotation_zero (e i))) =
              orthogonalPairingRootVector op[r] ho[r] (.inr i) (.inr i)) ∧
        let d := (complexifiedFiniteRepresentationLieHom hW τ hτ).comp (φ.trans F).symm.toLieHom
        let g := typeAOrthogonalReflection (.inr (Fin.last r) : T[r])
        ∃ (v : W) (m : Fin (r + 1) → ℤ), v ≠ 0 ∧ (f (j v)).val 1 ≠ 0 ∧
          (∀ i, d (orthogonalPairingRootVector op[r] ho[r] (.inr i) (.inr i)) v = (m i : ℂ) • v) ∧
          (∀ i k, evenDecreasingPairHeight (r + 1) k < evenDecreasingPairHeight (r + 1) i →
            d (orthogonalPairingRootVector op[r] ho[r] i k) v = 0) ∧
          (∀ i, Even (m i)) ∧ (∀ i, q ≤ i.val → m i = 0) ∧ (∀ i k, i < k → |m k| ≤ m i) ∧
          (m (Fin.last r) = 0 → Function.Surjective j ∧ ρ g (j v) = j v) ∧
          (m (Fin.last r) ≠ 0 →
            Disjoint (LinearMap.range j.toLinearMap) (LinearMap.range ((ρ g).comp j.toLinearMap))) := by
  classical
  intro A B P f hf
  let a := Fin.last r
  let b : T[r] := .inr a
  let g := typeAOrthogonalReflection b
  let θ := typeASpecialOrthogonalCoordinateConjugation b
  let ρ₀ : Representation ℂ SO[T[r]] V := ρ.comp ιₛ[T[r]]
  let τ' : Representation ℂ SO[T[r]] W := τ.comp θ.toMonoidHom
  let H := B.comap ιₛ[T[r]]
  let C := coind H.subtype (Representation.trivial ℂ H ℂ)
  let f₀ : ρ₀.IntertwiningMap (P.comp ιₛ[T[r]]) :=
    ⟨f.toLinearMap, fun s ↦ f.isIntertwining' (ιₛ[T[r]] s)⟩
  let G : ρ₀.IntertwiningMap C := (typeARestrictOrthogonalGrassmannFunctions A).comp f₀
  let c := G.comp j
  have hG : Function.Injective G :=
    (typeARestrictOrthogonalGrassmannFunctions_injective A b).comp
      ((IsIrreducible.injective_or_eq_zero f).resolve_right hf)
  let : Nontrivial W := IsSimpleModule.nontrivial ℂ[SO[T[r]]] τ.asModule
  have hc : c ≠ 0 := by
    obtain ⟨w, hw⟩ := exists_ne (0 : W)
    intro hz
    apply hw
    apply hG.comp hj
    change c w = c 0
    simp only [hz, IntertwiningMap.coe_zero, Pi.zero_apply]
  have hτ := isSmoothFiniteRepresentation_of_injective_intertwining hV hW ρ₀ τ
    hρ j.toLinearMap hj (j.isIntertwining τ ρ₀)
  obtain ⟨e, φ, F, hφ, hF, he, v, m, hv, hw, hp, hm, hz, hdom, hcv, hzero⟩ :=
    exists_typeAEvenGrassmannHighestWeight_with_matrix (r + 1) q hq hW τ hτ c hc
  obtain ⟨hτ', j', hI, hj', hjv, hw', hp'⟩ :=
    typeAEvenPairedHighestWeight_reflected_summand r hV hW ρ hρ τ hτ j hj φ hφ F hF m v hv hw hp
  let : IsIrreducible τ' := hI
  let E := φ.trans F
  let h := evenDecreasingPairHeight (r + 1)
  let d := (complexifiedFiniteRepresentationLieHom hW τ hτ).comp E.symm.toLieHom
  let d' := (complexifiedFiniteRepresentationLieHom hW τ' hτ').comp E.symm.toLieHom
  let D := (complexifiedFiniteRepresentationLieHom hV ρ₀ hρ).comp E.symm.toLieHom
  let m' (i : Fin (r + 1)) := if i = a then -m i else m i
  have heval : (f (j v)).val 1 ≠ 0 := by
    change (f (j v)).val (ιₛ[T[r]] 1) ≠ 0 at hcv
    simpa only [map_one] using hcv
  refine ⟨hτ, e, φ, F, hφ, hF, he, v, m, hv, heval, hw, hp, hm, hz, hdom, ?_, ?_⟩
  · intro hma
    let : ConnectedSpace SO[T[r]] :=
      (pathConnectedSpace_standardSpecialOrthogonal (J := T[r])).connectedSpace
    let y : Fin (r + 1) ↪ T[r] := ⟨Sum.inr, Sum.inr_injective⟩
    have hsep (i k : Fin (r + 1)) : y i ≠ op[r] (y k) := Sum.inr_ne_inl
    have hcov (x : T[r]) : (∃ i, y i = x) ∨ (∃ i, op[r] (y i) = x) ∨ op[r] x = x := by
      rcases x with i | i
      · exact Or.inr (Or.inl ⟨i, rfl⟩)
      · exact Or.inl ⟨i, rfl⟩
    let Z (i : Fin (r + 1)) := Complex.I ⊗ₜ[ℝ] rootCompactGenerator (I := Iₛ[T[r]])
      (typeACompactPlaneRotation (e i)) (typeACompactPlaneRotation_zero (e i))
    have hZ (i : Fin (r + 1)) : E (Z i) = orthogonalPairingRootVector op[r] ho[r] (y i) (y i) :=
      (he i).2.2
    have hsame (i : Fin (r + 1)) : m' i = m i := by
      by_cases hi : i = a
      · subst i
        simp [m', show m a = 0 from hma]
      · simp [m', hi]
    have hw'' (i : Fin (r + 1)) : d' (orthogonalPairingRootVector op[r] ho[r] (y i) (y i)) v =
        (m i : ℂ) • v := by
      have he' := hw' i
      change d' (orthogonalPairingRootVector op[r] ho[r] (y i) (y i)) v = (m' i : ℂ) • v at he'
      rwa [hsame i] at he'
    obtain ⟨u, hu⟩ := exists_orthogonalCompactEquiv_of_same_pairedHighestWeight ho[r] h
      (evenHeight_opp r) (evenDecreasingPairHeight_injective (r + 1)) y hsep hcov
      hW hW τ τ' hτ hτ' E E Z hZ hZ v v hv hv (fun i ↦ (m i : ℂ)) hw hw'' hp hp'
    let c' := G.comp (j'.comp u.toIntertwiningMap)
    have heq : (c' v).val 1 = (c v).val 1 := by
      change (f (j' (u v))).val (ιₛ[T[r]] 1) = (f (j v)).val (ιₛ[T[r]] 1)
      rw [hu, hjv, map_one]
      exact typeAOrthogonalGrassmann_evaluation_reflection A b ρ f (j v)
    let : AddCommGroup (coindV H.subtype (Representation.trivial ℂ H ℂ)) :=
      Submodule.addCommGroup (R := ℂ) (M := SO[T[r]] → ℂ) _
    have hce : c' - c = 0 := hzero (c' - c) (by
      change (c' v).val 1 - (c v).val 1 = 0
      exact sub_eq_zero.mpr heq)
    have ha (w : W) : j' (u w) = j w := by
      apply hG
      change c' w = c w
      have he' := DFunLike.congr_fun hce w
      change c' w - c w = 0 at he'
      exact sub_eq_zero.mp he'
    have hfix : ρ g (j v) = j v := by
      have h' := ha v
      rwa [hu, hjv] at h'
    refine ⟨orthogonal_surjective_of_reflection_stable_range ρ τ j hj v hv b ?_, hfix⟩
    rintro x ⟨w, rfl⟩
    obtain ⟨z, hz⟩ := u.surjective w
    refine ⟨z, ?_⟩
    change j z = ρ g (j w)
    have hz' : u z = w := hz
    exact (ha z).symm.trans ((hjv (u z)).trans (congrArg (fun t : W ↦ ρ g (j t)) hz'))
  · intro hma
    have hjr : j'.toLinearMap = (ρ g).comp j.toLinearMap := LinearMap.ext hjv
    change Disjoint (LinearMap.range j.toLinearMap) (LinearMap.range ((ρ g).comp j.toLinearMap))
    rw [← hjr]
    by_contra hn
    have h₁ := (intertwining_range_le_or_disjoint j' j).resolve_right (fun hd ↦ hn hd.symm)
    have h₂ := (intertwining_range_le_or_disjoint j j').resolve_right hn
    have hn₁ (X : L[op[r]]) (w : W) : j (d X w) = D X (j w) :=
      complexifiedFiniteRepresentationDifferential_natural_of_intertwining hV hW ρ₀ τ hρ hτ
        j.toLinearMap (j.isIntertwining τ ρ₀) (E.symm X) w
    have hn₂ (X : L[op[r]]) (w : W) : j' (d' X w) = D X (j' w) :=
      complexifiedFiniteRepresentationDifferential_natural_of_intertwining hV hW ρ₀ τ' hρ hτ'
        j'.toLinearMap (j'.isIntertwining τ' ρ₀) (E.symm X) w
    obtain ⟨hm₁, hmax₁, _⟩ := evenPaired_grade_maximal r hW τ hτ E v hv m hw hp
    obtain ⟨hm₂, hmax₂, _⟩ := evenPaired_grade_maximal r hW τ' hτ' E v hv m' hw' hp'
    have hr₁ : j' v ∈ LinearMap.range j.toLinearMap := h₁ ⟨v, rfl⟩
    have hr₂ : j v ∈ LinearMap.range j'.toLinearMap := h₂ ⟨v, rfl⟩
    obtain ⟨w₁, hw₁⟩ := hr₁
    obtain ⟨w₂, hw₂⟩ := hr₂
    change j w₁ = j' v at hw₁
    change j' w₂ = j v at hw₂
    have hW₁ : w₁ ≠ 0 := fun h' ↦ hv (hj' (by
      rw [h', map_zero] at hw₁
      exact hw₁.symm.trans (map_zero j').symm))
    have hW₂ : w₂ ≠ 0 := fun h' ↦ hv (hj (by
      rw [h', map_zero] at hw₂
      exact hw₂.symm.trans (map_zero j).symm))
    have hZ₁ : d (evenPairedGrade r) w₁ = evenPairedGradeWeight r m' • w₁ := by
      apply hj
      rw [hn₁, map_smul, hw₁, ← hn₂, hm₂, map_smul]
    have hZ₂ : d' (evenPairedGrade r) w₂ = evenPairedGradeWeight r m • w₂ := by
      apply hj'
      rw [hn₂, map_smul, hw₂, ← hn₁, hm₁, map_smul]
    have hreal := le_antisymm (hmax₂ _ w₂ hW₂ hZ₂) (hmax₁ _ w₁ hW₁ hZ₁)
    have hzero : (evenPairedGradeWeight r m - evenPairedGradeWeight r m').re = 0 := by
      rw [Complex.sub_re, hreal, sub_self]
    change (evenPairedGradeWeight r m - evenPairedGradeWeight r
      (fun i ↦ if i = Fin.last r then -m i else m i)).re = 0 at hzero
    rw [evenPairedGradeWeight_reflection] at hzero
    simp [Complex.mul_re] at hzero
    exact hma (by exact_mod_cast hzero)

end Langlands.RealCoveringGroups
