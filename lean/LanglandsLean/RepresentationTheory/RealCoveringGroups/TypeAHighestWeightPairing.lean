import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalPairedCompactEquivalence
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAGrassmannHighestWeightOccurrence
import Mathlib.Data.Sum.Order
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalPairedPlaneCoordinates
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalIsotropicReindex
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAConsecutivePairing
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAOrthogonalGrassmannHighestWeights
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactCoinductionExactness

noncomputable section

open Matrix Module LieAlgebra.Orthogonal

namespace Langlands.RealCoveringGroups

attribute [local instance] LieRing.ofAssociativeRing

variable {n : ℕ}
local notation "J" => Fin (n + 1)
local notation "P" => Fin ((n + 1) / 2)
local notation "a" => typeAConsecutivePairIndex (n := n)

private def decreasingPairHeight (l : ℕ) (i : Fin l) : ℝ := (l : ℝ) - i.val

private theorem decreasingPairHeight_pos (l : ℕ) (i : Fin l) :
    0 < decreasingPairHeight l i := by
  have hi : (i.val : ℝ) < (l : ℝ) := by exact_mod_cast i.isLt
  exact sub_pos.mpr hi

private theorem decreasingPairHeight_strictAnti (l : ℕ) :
    StrictAnti (decreasingPairHeight l) := by
  intro i j hij
  have ht : (i.val : ℝ) < (j.val : ℝ) := by exact_mod_cast (show i.val < j.val from hij)
  exact sub_lt_sub_left ht _

/-- The signed decreasing heights of the canonical even paired basis. -/
def evenDecreasingPairHeight (l : ℕ) : Fin l ⊕ Fin l → ℝ :=
  Sum.elim (fun i ↦ -decreasingPairHeight l i) (decreasingPairHeight l)

private theorem evenDecreasingPairHeight_ne_zero (l : ℕ) (x : Fin l ⊕ Fin l) :
    evenDecreasingPairHeight l x ≠ 0 := by
  rcases x with i | i
  · exact neg_ne_zero.mpr (decreasingPairHeight_pos l i).ne'
  · exact (decreasingPairHeight_pos l i).ne'

theorem evenDecreasingPairHeight_injective (l : ℕ) :
    Function.Injective (evenDecreasingPairHeight l) := by
  rintro (i | i) (j | j) hij
  · exact congrArg Sum.inl ((decreasingPairHeight_strictAnti l).injective (neg_injective hij))
  · change -decreasingPairHeight l i = decreasingPairHeight l j at hij
    linarith [decreasingPairHeight_pos l i, decreasingPairHeight_pos l j]
  · change decreasingPairHeight l i = -decreasingPairHeight l j at hij
    linarith [decreasingPairHeight_pos l i, decreasingPairHeight_pos l j]
  · exact congrArg Sum.inr ((decreasingPairHeight_strictAnti l).injective hij)

/-- The consecutive standard coordinate planes admit paired isotropic
coordinates and a strictly decreasing choice of positive heights.

Blueprint: unitary_shimura.orthogonal_exterior_weights
-/
theorem exists_typeA_consecutivePairing_height_comparison :
    ∃ (opp : J → J) (ho : Function.Involutive opp) (p : P ↪ J) (h : J → ℝ)
      (F : so J ℂ ≃ₗ⁅ℂ⁆ skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix opp))
      (b : Basis J ℂ (J → ℂ)),
      (∀ i, opp (p i) = (a i).castSucc ∧ p i = (a i).succ) ∧
      ((∃ x, opp x = x) → 2 * ((n+1)/2) + 1 = n+1) ∧
      (∀ x, h (opp x) = -h x) ∧ Function.Injective h ∧
      (∀ i, 0 < h (p i)) ∧ (∀ x, 0 < h x → ∃ i, p i = x) ∧ StrictAnti (h ∘ p) ∧
      (∀ i, (F.symm (orthogonalPairingRootVector opp ho (p i) (p i)) : Matrix J J ℂ) =
        Complex.I • (Matrix.single (opp (p i)) (p i) 1 - Matrix.single (p i) (opp (p i)) 1)) ∧
      (∀ i x, (x = p i ∨ x = opp (p i)) → ∃ u c : ℂ, c * c = -1 ∧
        b x = u • (Pi.basisFun ℂ J (p i) + c • Pi.basisFun ℂ J (opp (p i)))) ∧
      ∀ i x, (F.symm (orthogonalPairingRootVector opp ho (p i) (p i)) : Matrix J J ℂ).toLin' (b x) =
        (((if x = p i then (1 : ℤ) else 0) - (if x = opp (p i) then 1 else 0) : ℤ) : ℂ) • b x := by
  let l := (n+1)/2
  suffices aux : ∀ {T : Type} [Fintype T] [DecidableEq T] (f : T ≃ J)
      (opp : T → T) (ho : Function.Involutive opp) (p : P ↪ T)
      (h : T → ℝ) (hpair : ∀ i, f (opp (p i)) = (a i).castSucc ∧ f (p i) = (a i).succ)
      (hfix : (∃ x, opp x = x) → 2 * l + 1 = n+1)
      (hh : ∀ x, h (opp x) = -h x) (hi : Function.Injective h)
      (hpos : ∀ i, 0 < h (p i)) (hsurj : ∀ x, 0 < h x → ∃ i, p i = x)
      (hanti : StrictAnti (h ∘ p))
      (F : so T ℂ ≃ₗ⁅ℂ⁆ skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix opp))
      (b : Basis T ℂ (T → ℂ))
      (hF : ∀ i, (F.symm (orthogonalPairingRootVector opp ho (p i) (p i)) : Matrix T T ℂ) =
        Complex.I • (Matrix.single (opp (p i)) (p i) 1 - Matrix.single (p i) (opp (p i)) 1))
      (hb : ∀ i x, (x = p i ∨ x = opp (p i)) → ∃ u c : ℂ, c * c = -1 ∧
        b x = u • (Pi.basisFun ℂ T (p i) + c • Pi.basisFun ℂ T (opp (p i))))
      (heig : ∀ i x,
        (F.symm (orthogonalPairingRootVector opp ho (p i) (p i)) : Matrix T T ℂ).toLin' (b x) =
          (((if x = p i then (1 : ℤ) else 0) - (if x = opp (p i) then 1 else 0) : ℤ) : ℂ) • b x),
      _ by
    by_cases hn : 2 * l = n+1
    · obtain ⟨f, hL, hR⟩ := exists_typeAEvenPairingEquiv n hn
      let p : P ↪ (Fin l ⊕ Fin l) := ⟨Sum.inr, Sum.inr_injective⟩
      obtain ⟨F, b, hF, hb, heig⟩ := exists_orthogonalEvenPairedPlaneCoordinates (κ := P)
      refine aux f orthogonalEvenOpposite orthogonalEvenOpposite_involutive p
        (evenDecreasingPairHeight l) (fun i ↦ ⟨hL i, hR i⟩) ?_ ?_
        (evenDecreasingPairHeight_injective l) (decreasingPairHeight_pos l) ?_
        (decreasingPairHeight_strictAnti l) F b hF hb heig
      · rintro ⟨(i | i), hi⟩ <;> cases hi
      · rintro (i | i) <;> simp [evenDecreasingPairHeight, orthogonalEvenOpposite]
      · rintro (i | i) hi
        · exact (not_lt_of_ge (neg_nonpos.mpr (decreasingPairHeight_pos l i).le) hi).elim
        · exact ⟨i, rfl⟩
    · have hn' : 2 * l + 1 = n+1 := by dsimp only [l] at *; omega
      obtain ⟨f, hL, hR⟩ := exists_typeAOddPairingEquiv n hn'
      let T := Unit ⊕ (Fin l ⊕ Fin l)
      let p : P ↪ T := ⟨fun i ↦ .inr (.inr i), fun _ _ hi ↦ Sum.inr.inj (Sum.inr.inj hi)⟩
      let h : T → ℝ := Sum.elim (fun _ ↦ 0) (evenDecreasingPairHeight l)
      obtain ⟨F, b, hF, hb, heig⟩ := exists_orthogonalOddPairedPlaneCoordinates (κ := P)
      refine aux f orthogonalOddOpposite orthogonalOddOpposite_involutive p h
        (fun i ↦ ⟨hL i, hR i⟩) (fun _ ↦ hn') ?_ ?_ (decreasingPairHeight_pos l) ?_
        (decreasingPairHeight_strictAnti l) F b hF hb heig
      · rintro (u | (i | i)) <;>
          simp [h, evenDecreasingPairHeight, orthogonalOddOpposite, orthogonalEvenOpposite]
      · rintro (u | x) (v | y) he
        · exact congrArg Sum.inl (Subsingleton.elim u v)
        · exact (evenDecreasingPairHeight_ne_zero l y he.symm).elim
        · exact (evenDecreasingPairHeight_ne_zero l x he).elim
        · exact congrArg Sum.inr (evenDecreasingPairHeight_injective l he)
      · rintro (u | (i | i)) hi
        · exact (lt_irrefl (0 : ℝ) hi).elim
        · exact (not_lt_of_ge (neg_nonpos.mpr (decreasingPairHeight_pos l i).le) hi).elim
        · exact ⟨i, rfl⟩
  intro T _ _ f opp ho p h hpair hfix hh hi hpos hsurj hanti F b hF hb heig
  let opp' := f ∘ opp ∘ f.symm
  let ho' : Function.Involutive opp' := fun x ↦ by
    simp only [opp', Function.comp_apply, Equiv.symm_apply_apply, ho _, Equiv.apply_symm_apply]
  let p' := p.trans f.toEmbedding
  let h' := h ∘ f.symm
  obtain ⟨F', b', hF', hb', heig'⟩ := exists_orthogonalPairedPlanes_reindex f opp ho p F hF b hb heig
  have hp' (i : P) : h' (p' i) = h (p i) := by
    change h (f.symm (f (p i))) = h (p i)
    rw [Equiv.symm_apply_apply]
  refine ⟨opp', ho', p', h', F', b', ?_, ?_, ?_, hi.comp f.symm.injective, ?_, ?_, ?_,
    hF', hb', heig'⟩
  · intro i
    change f (opp (f.symm (f (p i)))) = _ ∧ f (p i) = _
    rw [Equiv.symm_apply_apply]
    exact hpair i
  · rintro ⟨x, hx⟩
    apply hfix
    refine ⟨f.symm x, ?_⟩
    exact f.injective (hx.trans (f.apply_symm_apply x).symm)
  · intro x
    simp only [h', opp', Function.comp_apply, Equiv.symm_apply_apply, hh]
  · intro i
    rw [hp']
    exact hpos i
  · intro x hx
    obtain ⟨i, he⟩ := hsurj (f.symm x) hx
    exact ⟨i, (congrArg f he).trans (f.apply_symm_apply x)⟩
  · intro i j hij
    change h' (p' j) < h' (p' i)
    rw [hp', hp']
    exact hanti hij

end Langlands.RealCoveringGroups

namespace Langlands.RealCoveringGroups

open scoped ContDiff Manifold Matrix Matrix.Norms.Operator TensorProduct Topology
open scoped SpecialOrthogonalCayley
attribute [local instance] LieRing.ofAssociativeRing
set_option quotPrecheck false

local notation "T₀[" r "]" => (Fin r ⊕ Fin r)
local notation "T₁[" r "]" => (Unit ⊕ (Fin r ⊕ Fin r))
local notation "SO[" T "]" => ↥(Matrix.specialOrthogonalGroup T ℝ)
local notation "K[" T "]" => typeAGeneralLinearOrthogonalSubgroup T
local notation "Iₛ[" T "]" => 𝓘(ℝ, ↥(LieSubalgebra.toSubmodule (so T ℝ)))
local notation "𝔨[" T "]" => GroupLieAlgebra Iₛ[T] SO[T]
local notation "j[" T "]" => ((GeneralLinearGroup.det.comp (K[T]).subtype).ker.subtype.comp
  (typeASpecialOrthogonalToDeterminantKernel (J := T)))
local notation "L[" opp "]" => skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix opp)

/-- The first $q$ coordinates in a family of first coordinates of real
planes.

Blueprint: unitary_shimura.type_a_orthogonal_grassmann_highest_weights
-/
def typeAGrassmannCoordinateBlock {r q : ℕ} {T : Type*} (x : Fin r ↪ T) (hq : q ≤ r) : Finset T :=
  Finset.univ.map ((Fin.castLEEmb hq).trans x)

/-- The selected coordinate block has dimension $q$.

Blueprint: unitary_shimura.type_a_orthogonal_grassmann_highest_weights
-/
theorem card_typeAGrassmannCoordinateBlock {r q : ℕ} {T : Type*} (x : Fin r ↪ T) (hq : q ≤ r) :
    (typeAGrassmannCoordinateBlock x hq).card = q := by
  simp [typeAGrassmannCoordinateBlock]

private theorem mem_grassmannBlock {r q : ℕ} {T : Type*} (x : Fin r ↪ T) (hq : q ≤ r) (i : Fin r) :
    x i ∈ typeAGrassmannCoordinateBlock x hq ↔ i.val < q := by
  rw [typeAGrassmannCoordinateBlock, Finset.mem_map]
  constructor
  · rintro ⟨a, _, ha⟩
    have he : Fin.castLE hq a = i := x.injective ha
    exact (congrArg Fin.val he) ▸ a.isLt
  · exact fun hi ↦ ⟨⟨i.val, hi⟩, Finset.mem_univ _, congrArg x (Fin.ext rfl)⟩

private theorem not_mem_grassmannBlock {r q : ℕ} {T : Type*} (x : Fin r ↪ T) (hq : q ≤ r)
    {a : T} (ha : ∀ i, x i ≠ a) : a ∉ typeAGrassmannCoordinateBlock x hq := by
  intro hm
  obtain ⟨i, _, he⟩ := Finset.mem_map.mp hm
  exact ha (Fin.castLE hq i) he

private theorem lt_abs_decreasingPairHeight_iff {r q : ℕ} (i : Fin r) :
    (r : ℝ) - q < |decreasingPairHeight r i| ↔ i.val < q := by
  rw [abs_of_pos (decreasingPairHeight_pos r i), decreasingPairHeight, sub_lt_sub_iff_left]
  exact_mod_cast (Iff.rfl : i.val < q ↔ i.val < q)

private theorem imaginary_skewPlane_mem {T : Type*} [Fintype T] [DecidableEq T] (a b : T) :
    Complex.I • (Matrix.single a b (1 : ℂ) - Matrix.single b a 1) ∈ so T ℂ := by
  rw [mem_so, Matrix.transpose_smul, Matrix.transpose_sub, Matrix.transpose_single,
    Matrix.transpose_single, ← smul_neg, neg_sub]

private theorem exists_grassmann_blockFunctional {T V : Type*} [Fintype T] [DecidableEq T]
    [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ SO[T] V) (A : Finset T) :
    let H := (typeAOrthogonalBlockSubgroup A).comap j[T]
    ∀ f : ρ.IntertwiningMap (Representation.coind H.subtype (Representation.trivial ℂ H ℂ)),
      f ≠ 0 → ∃ l : V →ₗ[ℂ] ℂ, l ≠ 0 ∧
        (∀ k : SO[T], j[T] k ∈ typeAOrthogonalBlockSubgroup A → ∀ v, l (ρ k v) = l v) ∧
        ∀ v, l v = (f v).val 1 := by
  intro H f hf
  let τ := Representation.trivial ℂ H ℂ
  let E := coinducedIntertwiningEquiv H.subtype ρ τ
  let l := E f
  have hl : l.toLinearMap ≠ 0 := by
    intro h
    apply hf
    apply E.injective
    rw [map_zero]
    exact Representation.IntertwiningMap.toLinearMap_injective (ρ.comp H.subtype) τ h
  refine ⟨l.toLinearMap, hl, (fun k hk v ↦ ?_), fun _ ↦ rfl⟩
  exact l.isIntertwining (ρ.comp H.subtype) τ ⟨k, hk⟩ v

local instance grassmannCoordinatesRegularity {T : Type*} [Fintype T] [DecidableEq T] :
    LieGroup Iₛ[T] (minSmoothness ℝ 3) SO[T] :=
  LieGroup.of_le (n := ∞) (by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact ENat.LEInfty.out)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1500000 in
/-- A smooth irreducible representation occurring in the real
Grassmannian in even dimension has an even dominant highest weight
whose entries after the first $q$ planes vanish.

Blueprint: unitary_shimura.type_a_even_grassmann_matrix_highest_weight
-/
theorem exists_typeAEvenGrassmannHighestWeight_with_matrix (r q : ℕ) (hq : q ≤ r)
    {V : Type*} [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]
    (hV : Module.Finite ℂ V) (ρ : Representation ℂ SO[T₀[r]] V) [Representation.IsIrreducible ρ]
    (hρ : IsSmoothFiniteRepresentation (I := Iₛ[T₀[r]]) hV ρ) :
    let x : Fin r ↪ T₀[r] := ⟨Sum.inl, Sum.inl_injective⟩
    let A := typeAGrassmannCoordinateBlock x hq
    let H := (typeAOrthogonalBlockSubgroup A).comap j[T₀[r]]
    ∀ f : ρ.IntertwiningMap (Representation.coind H.subtype (Representation.trivial ℂ H ℂ)), f ≠ 0 →
      let op := orthogonalEvenOpposite (ι := Fin r)
      let ho := orthogonalEvenOpposite_involutive (ι := Fin r)
      let h := evenDecreasingPairHeight r
      ∃ (e : Fin r → (Fin 2 ⊕ Fin (Fintype.card T₀[r] - 2)) ≃ T₀[r])
        (φ : (ℂ ⊗[ℝ] 𝔨[T₀[r]]) ≃ₗ⁅ℂ⁆ so T₀[r] ℂ)
        (F : so T₀[r] ℂ ≃ₗ⁅ℂ⁆ L[op]),
        (∀ (z : ℂ) (X : 𝔨[T₀[r]]) (a b : T₀[r]), (φ (z ⊗ₜ[ℝ] X) : Matrix T₀[r] T₀[r] ℂ) a b =
          z * (((2 : ℝ) • ((show ↥(LieSubalgebra.toSubmodule (so T₀[r] ℝ)) from X) :
            Matrix T₀[r] T₀[r] ℝ)) a b : ℝ)) ∧
        (∀ Y : so T₀[r] ℂ, (Y : Matrix T₀[r] T₀[r] ℂ) * orthogonalIsotropicChange =
          orthogonalIsotropicChange * (F Y : Matrix T₀[r] T₀[r] ℂ)) ∧
        (∀ i, e i (.inl 0) = .inl i ∧ e i (.inl 1) = .inr i ∧
          (φ.trans F) (Complex.I ⊗ₜ[ℝ] rootCompactGenerator (I := Iₛ[T₀[r]])
            (typeACompactPlaneRotation (e i)) (typeACompactPlaneRotation_zero (e i))) =
              orthogonalPairingRootVector op ho (.inr i) (.inr i)) ∧
        let d := (complexifiedFiniteRepresentationLieHom hV ρ hρ).comp (φ.trans F).symm.toLieHom
        ∃ (v : V) (m : Fin r → ℤ), v ≠ 0 ∧
          (∀ i, d (orthogonalPairingRootVector op ho (.inr i) (.inr i)) v = (m i : ℂ) • v) ∧
          (∀ i j, h j < h i → d (orthogonalPairingRootVector op ho i j) v = 0) ∧
          (∀ i, Even (m i)) ∧ (∀ i, q ≤ i.val → m i = 0) ∧ (∀ i j, i < j → |m j| ≤ m i) ∧
          (f v).val 1 ≠ 0 ∧
          ∀ f' : ρ.IntertwiningMap (Representation.coind H.subtype (Representation.trivial ℂ H ℂ)),
            (f' v).val 1 = 0 → f' = 0 := by
  classical
  intro x A H f hf op ho h
  let y : Fin r ↪ T₀[r] := ⟨Sum.inr, Sum.inr_injective⟩
  let t := (r : ℝ) - q
  have hcut (i : Fin r) : t < |decreasingPairHeight r i| ↔ i.val < q :=
    lt_abs_decreasingPairHeight_iff i
  have hright (i : Fin r) : y i ∉ A := not_mem_grassmannBlock x hq (fun _ ↦ Sum.inl_ne_inr)
  have hsign : Sum.elim (fun i ↦ if t < |decreasingPairHeight r i| then (1 : ℂ) else -1) (fun _ ↦ -1) =
      fun i : T₀[r] ↦ if i ∈ A then 1 else -1 := by
    funext j
    rcases j with i | i
    · change (if t < |decreasingPairHeight r i| then (1 : ℂ) else -1) = if x i ∈ A then 1 else -1
      exact if_congr ((hcut i).trans (mem_grassmannBlock x hq i).symm) rfl rfl
    · exact (if_neg (hright i)).symm
  obtain ⟨F, C, hFm, hC, hs, hF⟩ :=
    exists_orthogonalIsotropicEvenBlockMatrixLieEquiv (decreasingPairHeight r) t
  simp only [hsign] at hC
  have hxy (i : Fin r) : x i ≠ y i := Sum.inl_ne_inr
  choose e he₀ he₁ using fun i ↦ exists_typeA_planeIndexEquiv (x i) (y i) (hxy i)
  have hF' (i : Fin r) : (F.symm (orthogonalPairingRootVector op ho (y i) (y i)) : Matrix T₀[r] T₀[r] ℂ) =
      Complex.I • (Matrix.single (e i (.inl 0)) (e i (.inl 1)) 1 -
        Matrix.single (e i (.inl 1)) (e i (.inl 0)) 1) := by
    rw [he₀, he₁]
    let Y : so T₀[r] ℂ := ⟨_, imaginary_skewPlane_mem (x i) (y i)⟩
    have hY : (Y : Matrix T₀[r] T₀[r] ℂ) = Complex.I • orthogonalEvenPlane (Pi.single i 1) := by
      rw [orthogonalEvenPlane_single]
      rfl
    have hR : orthogonalOppositeDiagonal (Pi.single i 1) =
        (orthogonalPairingRootVector op ho (y i) (y i) : Matrix T₀[r] T₀[r] ℂ) := by
      rw [orthogonalPairingRootVector_eq_diagonal]
      ext (a | a) (b | b) <;> by_cases hab : a = b <;> by_cases hai : a = i <;>
        simp [op, y, orthogonalOppositeDiagonal, orthogonalEvenOpposite, Matrix.diagonal_apply,
          Pi.single_apply, hab, hai]
    have hFY : F Y = orthogonalPairingRootVector op ho (y i) (y i) :=
      Subtype.ext ((hF _ Y hY).trans hR)
    rw [← hFY, F.symm_apply_apply]
  obtain ⟨l, hl₀, hl, hlval⟩ := exists_grassmann_blockFunctional ρ A f hf
  have hh (a : T₀[r]) : h (op a) = -h a := by
    rcases a with i | i <;> simp [op, h, evenDecreasingPairHeight, orthogonalEvenOpposite]
  have hsurj (a : T₀[r]) (ha : 0 < h a) : ∃ i, y i = a := by
    rcases a with i | i
    · exact (not_lt_of_ge (neg_nonpos.mpr (decreasingPairHeight_pos r i).le) ha).elim
    · exact ⟨i, rfl⟩
  obtain ⟨φ, hrot, hφ, v, m, hv, hm, hpos, heven, hzero, hdom, _, hkernel⟩ :=
    exists_typeABlockInvariant_pairedHighestWeight_with_matrix hV ρ hρ A op ho h hh
      (evenDecreasingPairHeight_injective r) y (decreasingPairHeight_pos r) hsurj
      (decreasingPairHeight_strictAnti r) F C hC hs e hF' l hl₀ hl
  refine ⟨e, φ, F, hφ, hFm, (fun i ↦ ⟨he₀ i, he₁ i, hrot i⟩), v, m, ?_, hm, hpos,
    heven, ?_, hdom, (hlval v) ▸ hv, ?_⟩
  · intro hv₀
    exact hv (hv₀ ▸ map_zero l)
  · intro i hi
    apply hzero i
    rw [he₀, he₁]
    exact iff_of_false (fun hx ↦ (not_lt.mpr hi) ((mem_grassmannBlock x hq i).mp hx)) (hright i)
  · intro f' hf'
    let τ := Representation.trivial ℂ H ℂ
    let E := coinducedIntertwiningEquiv H.subtype ρ τ
    let u := E f'
    apply E.injective
    rw [map_zero]
    apply Representation.IntertwiningMap.toLinearMap_injective (ρ.comp H.subtype) τ
    exact hkernel u.toLinearMap
      (fun k hk w ↦ u.isIntertwining (ρ.comp H.subtype) τ ⟨k, hk⟩ w) hf'

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1500000 in
/-- A smooth irreducible representation occurring in the real
Grassmannian in even dimension has an even dominant highest weight
whose entries after the first $q$ planes vanish.

Blueprint: unitary_shimura.type_a_orthogonal_grassmann_highest_weights
-/
theorem exists_typeAEvenGrassmannHighestWeight (r q : ℕ) (hq : q ≤ r)
    {V : Type*} [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]
    (hV : Module.Finite ℂ V) (ρ : Representation ℂ SO[T₀[r]] V) [Representation.IsIrreducible ρ]
    (hρ : IsSmoothFiniteRepresentation (I := Iₛ[T₀[r]]) hV ρ) :
    let x : Fin r ↪ T₀[r] := ⟨Sum.inl, Sum.inl_injective⟩
    let A := typeAGrassmannCoordinateBlock x hq
    let H := (typeAOrthogonalBlockSubgroup A).comap j[T₀[r]]
    ∀ f : ρ.IntertwiningMap (Representation.coind H.subtype (Representation.trivial ℂ H ℂ)), f ≠ 0 →
      let op := orthogonalEvenOpposite (ι := Fin r)
      let ho := orthogonalEvenOpposite_involutive (ι := Fin r)
      let h := evenDecreasingPairHeight r
      ∃ (e : Fin r → (Fin 2 ⊕ Fin (Fintype.card T₀[r] - 2)) ≃ T₀[r])
        (φ : (ℂ ⊗[ℝ] 𝔨[T₀[r]]) ≃ₗ⁅ℂ⁆ L[op]),
        (∀ i, e i (.inl 0) = .inl i ∧ e i (.inl 1) = .inr i ∧
          φ (Complex.I ⊗ₜ[ℝ] rootCompactGenerator (I := Iₛ[T₀[r]])
            (typeACompactPlaneRotation (e i)) (typeACompactPlaneRotation_zero (e i))) =
              orthogonalPairingRootVector op ho (.inr i) (.inr i)) ∧
        let d := (complexifiedFiniteRepresentationLieHom hV ρ hρ).comp φ.symm.toLieHom
        ∃ (v : V) (m : Fin r → ℤ), v ≠ 0 ∧
          (∀ i, d (orthogonalPairingRootVector op ho (.inr i) (.inr i)) v = (m i : ℂ) • v) ∧
          (∀ i j, h j < h i → d (orthogonalPairingRootVector op ho i j) v = 0) ∧
          (∀ i, Even (m i)) ∧ (∀ i, q ≤ i.val → m i = 0) ∧ (∀ i j, i < j → |m j| ≤ m i) := by
  intro x A H f hf op ho h
  obtain ⟨e, φ, F, _, _, hrot, v, m, hv, hw, hp, hm, hz, hd, _, _⟩ :=
    exists_typeAEvenGrassmannHighestWeight_with_matrix r q hq hV ρ hρ f hf
  exact ⟨e, φ.trans F, hrot, v, m, hv, hw, hp, hm, hz, hd⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
/-- The space of equivariant maps into the even-dimensional real
Grassmannian functions has dimension at most one.

Blueprint: unitary_shimura.type_a_even_grassmann_multiplicity_one
-/
theorem finrank_typeAEvenGrassmannIntertwiningMap_le_one (r q : ℕ) (hq : q ≤ r)
    {V : Type*} [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]
    (hV : Module.Finite ℂ V) (ρ : Representation ℂ SO[T₀[r]] V) [Representation.IsIrreducible ρ]
    (hρ : IsSmoothFiniteRepresentation (I := Iₛ[T₀[r]]) hV ρ) :
    let x : Fin r ↪ T₀[r] := ⟨Sum.inl, Sum.inl_injective⟩
    let A := typeAGrassmannCoordinateBlock x hq
    let H := (typeAOrthogonalBlockSubgroup A).comap j[T₀[r]]
    let σ := Representation.coind H.subtype (Representation.trivial ℂ H ℂ)
    Module.Finite ℂ (ρ.IntertwiningMap σ) ∧ Module.finrank ℂ (ρ.IntertwiningMap σ) ≤ 1 := by
  classical
  intro x A H σ
  by_cases h : ∃ f : ρ.IntertwiningMap σ, f ≠ 0
  · obtain ⟨f, hf⟩ := h
    obtain ⟨_, _, _, _, _, _, v, _, _, _, _, _, _, _, _, hzero⟩ :=
      exists_typeAEvenGrassmannHighestWeight_with_matrix r q hq hV ρ hρ f hf
    let ev : ρ.IntertwiningMap σ →ₗ[ℂ] ℂ :=
      { toFun := fun g ↦ (g v).val 1
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    let : AddCommGroup (ρ.IntertwiningMap σ) := Module.addCommMonoidToAddCommGroup ℂ
    have hker : LinearMap.ker ev = ⊥ := by
      apply bot_unique
      intro g hg
      exact (Submodule.mem_bot (R := ℂ)).mpr (hzero g ((LinearMap.mem_ker (f := ev)).mp hg))
    have hinj : Function.Injective ev := (LinearMap.ker_eq_bot (f := ev)).mp hker
    refine ⟨Module.Finite.of_injective ev hinj, ?_⟩
    calc
      Module.finrank ℂ (ρ.IntertwiningMap σ) ≤ Module.finrank ℂ ℂ :=
        LinearMap.finrank_le_finrank_of_injective (f := ev) hinj
      _ = 1 := Module.finrank_self ℂ
  · have hz (f : ρ.IntertwiningMap σ) : f = 0 :=
      not_ne_iff.mp (fun hf ↦ h ⟨f, hf⟩)
    let : Subsingleton (ρ.IntertwiningMap σ) := ⟨fun a b ↦ (hz a).trans (hz b).symm⟩
    have hfinite : Module.Finite ℂ (ρ.IntertwiningMap σ) :=
      Module.Finite.of_injective (0 : ρ.IntertwiningMap σ →ₗ[ℂ] ℂ) (fun a b _ ↦ Subsingleton.elim a b)
    refine ⟨hfinite, ?_⟩
    rw [Module.finrank_zero_of_subsingleton]
    exact Nat.zero_le 1

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1700000 in
/-- A canonical paired highest-weight vector determines the intertwiners
of an odd Grassmannian type by identity evaluation.

Blueprint: unitary_shimura.type_a_odd_grassmann_evaluation
-/
theorem exists_typeAOddGrassmannHighestWeight_with_evaluation (r q : ℕ) (hq : q ≤ r)
    {V : Type*} [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]
    (hV : Module.Finite ℂ V) (ρ : Representation ℂ SO[T₁[r]] V) [Representation.IsIrreducible ρ]
    (hρ : IsSmoothFiniteRepresentation (I := Iₛ[T₁[r]]) hV ρ) :
    let x : Fin r ↪ T₁[r] := ⟨fun i ↦ .inr (.inl i), fun _ _ he ↦ Sum.inl.inj (Sum.inr.inj he)⟩
    let A := typeAGrassmannCoordinateBlock x hq
    let H := (typeAOrthogonalBlockSubgroup A).comap j[T₁[r]]
    ∀ f : ρ.IntertwiningMap (Representation.coind H.subtype (Representation.trivial ℂ H ℂ)), f ≠ 0 →
      let op := orthogonalOddOpposite (ι := Fin r)
      let ho := orthogonalOddOpposite_involutive (ι := Fin r)
      let h : T₁[r] → ℝ := Sum.elim (fun _ ↦ 0) (evenDecreasingPairHeight r)
      ∃ (e : Fin r → (Fin 2 ⊕ Fin (Fintype.card T₁[r] - 2)) ≃ T₁[r])
        (φ : (ℂ ⊗[ℝ] 𝔨[T₁[r]]) ≃ₗ⁅ℂ⁆ L[op]),
        (∀ i, e i (.inl 0) = .inr (.inl i) ∧ e i (.inl 1) = .inr (.inr i) ∧
          φ (Complex.I ⊗ₜ[ℝ] rootCompactGenerator (I := Iₛ[T₁[r]])
            (typeACompactPlaneRotation (e i)) (typeACompactPlaneRotation_zero (e i))) =
              orthogonalPairingRootVector op ho (.inr (.inr i)) (.inr (.inr i))) ∧
        let d := (complexifiedFiniteRepresentationLieHom hV ρ hρ).comp φ.symm.toLieHom
        ∃ (v : V) (m : Fin r → ℤ), v ≠ 0 ∧
          (∀ i, d (orthogonalPairingRootVector op ho (.inr (.inr i)) (.inr (.inr i))) v = (m i : ℂ) • v) ∧
          (∀ i j, h j < h i → d (orthogonalPairingRootVector op ho i j) v = 0) ∧
          (∀ i, Even (m i)) ∧ (∀ i, q ≤ i.val → m i = 0) ∧
          (∀ i j, i < j → |m j| ≤ m i) ∧ (∀ i, 0 ≤ m i) ∧
          (f v).val 1 ≠ 0 ∧
          ∀ g : ρ.IntertwiningMap (Representation.coind H.subtype (Representation.trivial ℂ H ℂ)),
            (g v).val 1 = 0 → g = 0 := by
  classical
  intro x A H f hf op ho h
  let y : Fin r ↪ T₁[r] := ⟨fun i ↦ .inr (.inr i), fun _ _ he ↦ Sum.inr.inj (Sum.inr.inj he)⟩
  let t := (r : ℝ) - q
  have hcut (i : Fin r) : t < |decreasingPairHeight r i| ↔ i.val < q :=
    lt_abs_decreasingPairHeight_iff i
  have hright (i : Fin r) : y i ∉ A :=
    not_mem_grassmannBlock x hq (fun _ he ↦ Sum.inl_ne_inr (Sum.inr.inj he))
  have hunpaired (u : Unit) : (.inl u : T₁[r]) ∉ A :=
    not_mem_grassmannBlock x hq (fun _ ↦ Sum.inr_ne_inl)
  have hsign₀ : Sum.elim (fun i ↦ if t < |decreasingPairHeight r i| then (1 : ℂ) else -1) (fun _ ↦ -1) =
      fun i : T₀[r] ↦ if (.inr i : T₁[r]) ∈ A then 1 else -1 := by
    funext j
    rcases j with i | i
    · change (if t < |decreasingPairHeight r i| then (1 : ℂ) else -1) = if x i ∈ A then 1 else -1
      exact if_congr ((hcut i).trans (mem_grassmannBlock x hq i).symm) rfl rfl
    · exact (if_neg (hright i)).symm
  have hsign : Matrix.fromBlocks (-1 : Matrix Unit Unit ℂ) 0 0
      (Matrix.diagonal (Sum.elim (fun i ↦ if t < |decreasingPairHeight r i| then (1 : ℂ) else -1)
        (fun _ : Fin r ↦ -1))) = Matrix.diagonal (fun i : T₁[r] ↦ if i ∈ A then 1 else -1) := by
    rw [hsign₀]
    ext (a | a) (b | b) <;> simp [Matrix.diagonal_apply, hunpaired]
  obtain ⟨F, C, hC, hs, hF⟩ := exists_orthogonalIsotropicOddBlockLieEquiv (decreasingPairHeight r) t
  simp only [hsign] at hC
  have hxy (i : Fin r) : x i ≠ y i := fun he ↦ Sum.inl_ne_inr (Sum.inr.inj he)
  choose e he₀ he₁ using fun i ↦ exists_typeA_planeIndexEquiv (x i) (y i) (hxy i)
  have hF' (i : Fin r) : (F.symm (orthogonalPairingRootVector op ho (y i) (y i)) : Matrix T₁[r] T₁[r] ℂ) =
      Complex.I • (Matrix.single (e i (.inl 0)) (e i (.inl 1)) 1 -
        Matrix.single (e i (.inl 1)) (e i (.inl 0)) 1) := by
    rw [he₀, he₁]
    let Y : so T₁[r] ℂ := ⟨_, imaginary_skewPlane_mem (x i) (y i)⟩
    have hY : (Y : Matrix T₁[r] T₁[r] ℂ) = Matrix.fromBlocks (0 : Matrix Unit Unit ℂ) 0 0
        (Complex.I • orthogonalEvenPlane (Pi.single i 1)) := by
      rw [orthogonalEvenPlane_single]
      ext (a | a) (b | b) <;> simp [Y, x, y, Matrix.single_apply, Matrix.smul_apply, Matrix.sub_apply]
    have hR : Matrix.fromBlocks (0 : Matrix Unit Unit ℂ) 0 0 (orthogonalOppositeDiagonal (Pi.single i 1)) =
        (orthogonalPairingRootVector op ho (y i) (y i) : Matrix T₁[r] T₁[r] ℂ) := by
      rw [orthogonalPairingRootVector_eq_diagonal]
      ext (a | a) (b | b)
      · simp [op, y, orthogonalOddOpposite]
      · simp
      · simp
      · cases a <;> cases b <;>
          simp [op, y, orthogonalOppositeDiagonal, orthogonalOddOpposite,
            orthogonalEvenOpposite, Matrix.diagonal_apply, Pi.single_apply]
    have hFY : F Y = orthogonalPairingRootVector op ho (y i) (y i) :=
      Subtype.ext ((hF _ Y hY).trans hR)
    rw [← hFY, F.symm_apply_apply]
  obtain ⟨l, hl₀, hl, hlval⟩ := exists_grassmann_blockFunctional ρ A f hf
  have hh (a : T₁[r]) : h (op a) = -h a := by
    rcases a with u | (i | i) <;>
      simp [op, h, evenDecreasingPairHeight, orthogonalOddOpposite, orthogonalEvenOpposite]
  have hinj : Function.Injective h := by
    rintro (u | a) (v | b) he
    · exact congrArg Sum.inl (Subsingleton.elim u v)
    · exact (evenDecreasingPairHeight_ne_zero r b he.symm).elim
    · exact (evenDecreasingPairHeight_ne_zero r a he).elim
    · exact congrArg Sum.inr (evenDecreasingPairHeight_injective r he)
  have hsurj (a : T₁[r]) (ha : 0 < h a) : ∃ i, y i = a := by
    rcases a with u | (i | i)
    · exact (lt_irrefl (0 : ℝ) ha).elim
    · exact (not_lt_of_ge (neg_nonpos.mpr (decreasingPairHeight_pos r i).le) ha).elim
    · exact ⟨i, rfl⟩
  obtain ⟨φ, hrot, _, v, m, hv, hm, hpos, heven, hzero, hdom, hodd, hkernel⟩ :=
    exists_typeABlockInvariant_pairedHighestWeight_with_matrix hV ρ hρ A op ho h hh hinj y
      (decreasingPairHeight_pos r) hsurj (decreasingPairHeight_strictAnti r) F C hC hs e hF' l hl₀ hl
  refine ⟨e, φ.trans F, fun i ↦ ⟨he₀ i, he₁ i, hrot i⟩, v, m, ?_, hm, hpos, heven, ?_, hdom,
    hodd (.inl ()) rfl, (hlval v) ▸ hv, ?_⟩
  · intro hv₀
    exact hv (hv₀ ▸ map_zero l)
  · intro i hi
    apply hzero i
    rw [he₀, he₁]
    exact iff_of_false (fun hx ↦ (not_lt.mpr hi) ((mem_grassmannBlock x hq i).mp hx)) (hright i)
  · intro g hg
    let τ := Representation.trivial ℂ H ℂ
    let E := coinducedIntertwiningEquiv H.subtype ρ τ
    let u := E g
    apply E.injective
    rw [map_zero]
    apply Representation.IntertwiningMap.toLinearMap_injective (ρ.comp H.subtype) τ
    exact hkernel u.toLinearMap
      (fun k hk w ↦ u.isIntertwining (ρ.comp H.subtype) τ ⟨k, hk⟩ w) hg

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1700000 in
/-- A smooth irreducible representation occurring in the real
Grassmannian in odd dimension has an even, nonnegative dominant
highest weight whose entries after the first $q$ planes vanish.

Blueprint: unitary_shimura.type_a_orthogonal_grassmann_highest_weights
-/
theorem exists_typeAOddGrassmannHighestWeight (r q : ℕ) (hq : q ≤ r)
    {V : Type*} [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]
    (hV : Module.Finite ℂ V) (ρ : Representation ℂ SO[T₁[r]] V) [Representation.IsIrreducible ρ]
    (hρ : IsSmoothFiniteRepresentation (I := Iₛ[T₁[r]]) hV ρ) :
    let x : Fin r ↪ T₁[r] := ⟨fun i ↦ .inr (.inl i), fun _ _ he ↦ Sum.inl.inj (Sum.inr.inj he)⟩
    let A := typeAGrassmannCoordinateBlock x hq
    let H := (typeAOrthogonalBlockSubgroup A).comap j[T₁[r]]
    ∀ f : ρ.IntertwiningMap (Representation.coind H.subtype (Representation.trivial ℂ H ℂ)), f ≠ 0 →
      let op := orthogonalOddOpposite (ι := Fin r)
      let ho := orthogonalOddOpposite_involutive (ι := Fin r)
      let h : T₁[r] → ℝ := Sum.elim (fun _ ↦ 0) (evenDecreasingPairHeight r)
      ∃ (e : Fin r → (Fin 2 ⊕ Fin (Fintype.card T₁[r] - 2)) ≃ T₁[r])
        (φ : (ℂ ⊗[ℝ] 𝔨[T₁[r]]) ≃ₗ⁅ℂ⁆ L[op]),
        (∀ i, e i (.inl 0) = .inr (.inl i) ∧ e i (.inl 1) = .inr (.inr i) ∧
          φ (Complex.I ⊗ₜ[ℝ] rootCompactGenerator (I := Iₛ[T₁[r]])
            (typeACompactPlaneRotation (e i)) (typeACompactPlaneRotation_zero (e i))) =
              orthogonalPairingRootVector op ho (.inr (.inr i)) (.inr (.inr i))) ∧
        let d := (complexifiedFiniteRepresentationLieHom hV ρ hρ).comp φ.symm.toLieHom
        ∃ (v : V) (m : Fin r → ℤ), v ≠ 0 ∧
          (∀ i, d (orthogonalPairingRootVector op ho (.inr (.inr i)) (.inr (.inr i))) v = (m i : ℂ) • v) ∧
          (∀ i j, h j < h i → d (orthogonalPairingRootVector op ho i j) v = 0) ∧
          (∀ i, Even (m i)) ∧ (∀ i, q ≤ i.val → m i = 0) ∧
          (∀ i j, i < j → |m j| ≤ m i) ∧ (∀ i, 0 ≤ m i) := by
  intro x A H f hf op ho h
  obtain ⟨e, φ, hrot, v, m, hv, hw, hp, he, hz, hd, hn, _, _⟩ :=
    exists_typeAOddGrassmannHighestWeight_with_evaluation r q hq hV ρ hρ f hf
  exact ⟨e, φ, hrot, v, m, hv, hw, hp, he, hz, hd, hn⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1300000 in
/-- Every even dominant weight with the stated support occurs on the
canonical real Grassmannian in even dimension.

Blueprint: unitary_shimura.type_a_grassmann_highest_weight_occurrence
-/
theorem exists_typeAEvenGrassmannOccurrence (r q : ℕ) (hq : q ≤ r) (m : Fin r → ℤ)
    (hm : ∀ i, Even (m i)) (hdom : ∀ i j, i < j → |m j| ≤ m i)
    (hz : ∀ i, q ≤ i.val → m i = 0) :
    let x : Fin r ↪ T₀[r] := ⟨Sum.inl, Sum.inl_injective⟩
    let A := typeAGrassmannCoordinateBlock x hq
    let H := (typeAOrthogonalBlockSubgroup A).comap j[T₀[r]]
    let G := smoothLocallyFinitePart Iₛ[T₀[r]]
      (Representation.coind H.subtype (Representation.trivial ℂ H ℂ))
    let op := orthogonalEvenOpposite (ι := Fin r)
    let ho := orthogonalEvenOpposite_involutive (ι := Fin r)
    let h := evenDecreasingPairHeight r
    ∃ (e : Fin r → (Fin 2 ⊕ Fin (Fintype.card T₀[r] - 2)) ≃ T₀[r])
      (φ : (ℂ ⊗[ℝ] 𝔨[T₀[r]]) ≃ₗ⁅ℂ⁆ L[op]) (T : FDRep ℂ SO[T₀[r]])
      (hs : IsSmoothFiniteRepresentation (I := Iₛ[T₀[r]]) inferInstance T.ρ),
      Representation.IsIrreducible T.ρ ∧
        (∀ i, e i (.inl 0) = .inl i ∧ e i (.inl 1) = .inr i ∧
          φ (Complex.I ⊗ₜ[ℝ] rootCompactGenerator (I := Iₛ[T₀[r]])
            (typeACompactPlaneRotation (e i)) (typeACompactPlaneRotation_zero (e i))) =
              orthogonalPairingRootVector op ho (.inr i) (.inr i)) ∧
        ∃ (f : Representation.IntertwiningMap T.ρ G.toRepresentation) (v : T),
          Function.Injective f ∧ (f v).val.val 1 ≠ 0 ∧
          (∀ i, complexifiedFiniteRepresentationDifferential inferInstance T.ρ hs
            (φ.symm (orthogonalPairingRootVector op ho (.inr i) (.inr i))) v = (m i : ℂ) • v) ∧
          ∀ i j, h j < h i → complexifiedFiniteRepresentationDifferential inferInstance T.ρ hs
            (φ.symm (orthogonalPairingRootVector op ho i j)) v = 0 := by
  classical
  intro x A H G op ho h
  let : LinearOrder T₀[r] := inferInstanceAs (LinearOrder (Fin r ⊕ₗ Fin r))
  let y : Fin r ↪ T₀[r] := ⟨Sum.inr, Sum.inr_injective⟩
  obtain ⟨F, b, hF, hb, heig⟩ := exists_orthogonalEvenPairedPlaneCoordinates (κ := Fin r)
  choose e he₀ he₁ using fun i : Fin r ↦
    exists_typeA_planeIndexEquiv (x i) (y i) (show x i ≠ y i from Sum.inl_ne_inr)
  have hh (a : T₀[r]) : h (op a) = -h a := by
    rcases a with i | i <;> simp [op, h, evenDecreasingPairHeight, orthogonalEvenOpposite]
  have hsurj (a : T₀[r]) (ha : 0 < h a) : ∃ i, y i = a := by
    rcases a with i | i
    · exact (not_lt_of_ge (neg_nonpos.mpr (decreasingPairHeight_pos r i).le) ha).elim
    · exact ⟨i, rfl⟩
  have hA₀ (i : Fin r) : y i ∉ A := not_mem_grassmannBlock x hq (fun _ ↦ Sum.inl_ne_inr)
  have hA₁ (i : Fin r) (hi : i.val < q) : op (y i) ∈ A := (mem_grassmannBlock x hq i).mpr hi
  have hε : (∃ a, op a = a) → ∀ i, 0 ≤ m i := by
    rintro ⟨(a | a), ha⟩ <;> cases ha
  obtain ⟨φ, T, hs, hi, _, hrot, f, v, hf, hv, hw, hr⟩ :=
    exists_typeAGrassmannOccurrence_of_evenDominantWeight hq op ho y h hh
      (evenDecreasingPairHeight_injective r) (decreasingPairHeight_pos r) hsurj
      (decreasingPairHeight_strictAnti r) e he₀ he₁ F hF b hb heig A hA₀ hA₁ m hm hdom hz hε
  exact ⟨e, φ, T, hs, hi, fun i ↦ ⟨he₀ i, he₁ i, hrot i⟩, f, v, hf, hv, hw, hr⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1700000 in
/-- Every nonnegative even dominant weight with the stated support
occurs on the canonical real Grassmannian in odd dimension.

Blueprint: unitary_shimura.type_a_grassmann_highest_weight_occurrence
-/
theorem exists_typeAOddGrassmannOccurrence (r q : ℕ) (hq : q ≤ r) (m : Fin r → ℤ)
    (hm : ∀ i, Even (m i)) (hdom : ∀ i j, i < j → |m j| ≤ m i)
    (hz : ∀ i, q ≤ i.val → m i = 0) (hε : ∀ i, 0 ≤ m i) :
    let x : Fin r ↪ T₁[r] := ⟨fun i ↦ .inr (.inl i), fun _ _ he ↦ Sum.inl.inj (Sum.inr.inj he)⟩
    let A := typeAGrassmannCoordinateBlock x hq
    let H := (typeAOrthogonalBlockSubgroup A).comap j[T₁[r]]
    let G := smoothLocallyFinitePart Iₛ[T₁[r]]
      (Representation.coind H.subtype (Representation.trivial ℂ H ℂ))
    let op := orthogonalOddOpposite (ι := Fin r)
    let ho := orthogonalOddOpposite_involutive (ι := Fin r)
    let h : T₁[r] → ℝ := Sum.elim (fun _ ↦ 0) (evenDecreasingPairHeight r)
    ∃ (e : Fin r → (Fin 2 ⊕ Fin (Fintype.card T₁[r] - 2)) ≃ T₁[r])
      (φ : (ℂ ⊗[ℝ] 𝔨[T₁[r]]) ≃ₗ⁅ℂ⁆ L[op]) (T : FDRep ℂ SO[T₁[r]])
      (hs : IsSmoothFiniteRepresentation (I := Iₛ[T₁[r]]) inferInstance T.ρ),
      Representation.IsIrreducible T.ρ ∧
        (∀ i, e i (.inl 0) = .inr (.inl i) ∧ e i (.inl 1) = .inr (.inr i) ∧
          φ (Complex.I ⊗ₜ[ℝ] rootCompactGenerator (I := Iₛ[T₁[r]])
            (typeACompactPlaneRotation (e i)) (typeACompactPlaneRotation_zero (e i))) =
              orthogonalPairingRootVector op ho (.inr (.inr i)) (.inr (.inr i))) ∧
        ∃ (f : Representation.IntertwiningMap T.ρ G.toRepresentation) (v : T),
          Function.Injective f ∧ (f v).val.val 1 ≠ 0 ∧
          (∀ i, complexifiedFiniteRepresentationDifferential inferInstance T.ρ hs
            (φ.symm (orthogonalPairingRootVector op ho (.inr (.inr i)) (.inr (.inr i)))) v =
              (m i : ℂ) • v) ∧
          ∀ i j, h j < h i → complexifiedFiniteRepresentationDifferential inferInstance T.ρ hs
            (φ.symm (orthogonalPairingRootVector op ho i j)) v = 0 := by
  classical
  intro x A H G op ho h
  let : LinearOrder T₀[r] := inferInstanceAs (LinearOrder (Fin r ⊕ₗ Fin r))
  let : LinearOrder Unit := LinearOrder.ofSubsingleton
  let : LinearOrder T₁[r] := inferInstanceAs (LinearOrder (Unit ⊕ₗ T₀[r]))
  let y : Fin r ↪ T₁[r] := ⟨fun i ↦ .inr (.inr i), fun _ _ he ↦ Sum.inr.inj (Sum.inr.inj he)⟩
  obtain ⟨F, b, hF, hb, heig⟩ := exists_orthogonalOddPairedPlaneCoordinates (κ := Fin r)
  have hxy (i : Fin r) : x i ≠ y i := fun he ↦ Sum.inl_ne_inr (Sum.inr.inj he)
  choose e he₀ he₁ using fun i : Fin r ↦ exists_typeA_planeIndexEquiv (x i) (y i) (hxy i)
  have hh (a : T₁[r]) : h (op a) = -h a := by
    rcases a with u | (i | i) <;>
      simp [op, h, evenDecreasingPairHeight, orthogonalOddOpposite, orthogonalEvenOpposite]
  have hinj : Function.Injective h := by
    rintro (u | a) (v | b) he
    · exact congrArg Sum.inl (Subsingleton.elim u v)
    · exact (evenDecreasingPairHeight_ne_zero r b he.symm).elim
    · exact (evenDecreasingPairHeight_ne_zero r a he).elim
    · exact congrArg Sum.inr (evenDecreasingPairHeight_injective r he)
  have hsurj (a : T₁[r]) (ha : 0 < h a) : ∃ i, y i = a := by
    rcases a with u | (i | i)
    · exact (lt_irrefl (0 : ℝ) ha).elim
    · exact (not_lt_of_ge (neg_nonpos.mpr (decreasingPairHeight_pos r i).le) ha).elim
    · exact ⟨i, rfl⟩
  have hA₀ (i : Fin r) : y i ∉ A :=
    not_mem_grassmannBlock x hq (fun _ he ↦ Sum.inl_ne_inr (Sum.inr.inj he))
  have hA₁ (i : Fin r) (hi : i.val < q) : op (y i) ∈ A := (mem_grassmannBlock x hq i).mpr hi
  obtain ⟨φ, T, hs, hi, _, hrot, f, v, hf, hv, hw, hr⟩ :=
    exists_typeAGrassmannOccurrence_of_evenDominantWeight hq op ho y h hh hinj
      (decreasingPairHeight_pos r) hsurj (decreasingPairHeight_strictAnti r) e he₀ he₁
      F hF b hb heig A hA₀ hA₁ m hm hdom hz (fun _ ↦ hε)
  exact ⟨e, φ, T, hs, hi, fun i ↦ ⟨he₀ i, he₁ i, hrot i⟩, f, v, hf, hv, hw, hr⟩


local instance (priority := 50) grassmannTransferReal (V : Type*) [AddCommGroup V] [Module ℂ V] :
    Module ℝ V := Module.restrictScalars ℝ ℂ V

local instance (priority := 50) grassmannTransferScalarTower (V : Type*)
    [AddCommGroup V] [Module ℂ V] : IsScalarTower ℝ ℂ V := IsScalarTower.restrictScalars ℝ ℂ V

/-- The ordered coordinate axes determine the compact plane generator. -/
theorem eq_grassmann_planeGenerator_of_endpoints
    {T β : Type*} [Fintype T] [DecidableEq T] [Fintype β] [DecidableEq β]
    (e e' : (Fin 2 ⊕ β) ≃ T) (h₀ : e (.inl 0) = e' (.inl 0))
    (h₁ : e (.inl 1) = e' (.inl 1)) :
    rootCompactGenerator (I := Iₛ[T]) (typeACompactPlaneRotation e)
        (typeACompactPlaneRotation_zero e) =
      rootCompactGenerator (I := Iₛ[T]) (typeACompactPlaneRotation e')
        (typeACompactPlaneRotation_zero e') := by
  obtain ⟨d, hd⟩ := exists_specialOrthogonalCayleyLieEquiv_so (J := T)
  apply d.injective
  apply Subtype.ext
  change (d (rootCompactGenerator (I := Iₛ[T]) (typeACompactPlaneRotation e)
      (typeACompactPlaneRotation_zero e)) : Matrix T T ℝ) =
    (d (rootCompactGenerator (I := Iₛ[T]) (typeACompactPlaneRotation e')
      (typeACompactPlaneRotation_zero e')) : Matrix T T ℝ)
  rw [specialOrthogonalCayleyLieEquiv_so_plane d hd e,
    specialOrthogonalCayleyLieEquiv_so_plane d hd e', h₀, h₁]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1700000 in
/-- A smooth irreducible special orthogonal type in the even-dimensional
Grassmannian occurs at every allowed dimension containing its highest-weight support.

Blueprint: unitary_shimura.type_a_grassmann_smaller_occurrence
-/
theorem exists_typeAEvenGrassmannWeight_with_smallerOccurrence
    (r q : ℕ) (hq : q ≤ r)
    {V : Type*} [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]
    (hV : Module.Finite ℂ V) (ρ : Representation ℂ SO[T₀[r]] V)
    [Representation.IsIrreducible ρ]
    (hρ : IsSmoothFiniteRepresentation (I := Iₛ[T₀[r]]) hV ρ) :
    let x : Fin r ↪ T₀[r] := ⟨Sum.inl, Sum.inl_injective⟩
    let H (a : ℕ) (ha : a ≤ r) := (typeAOrthogonalBlockSubgroup
      (typeAGrassmannCoordinateBlock x ha)).comap j[T₀[r]]
    let C (a : ℕ) (ha : a ≤ r) := Representation.coind (H a ha).subtype
      (Representation.trivial ℂ (H a ha) ℂ)
    ∀ g : ρ.IntertwiningMap (C q hq), g ≠ 0 →
      let op := orthogonalEvenOpposite (ι := Fin r)
      let ho := orthogonalEvenOpposite_involutive (ι := Fin r)
      let h : T₀[r] → ℝ := evenDecreasingPairHeight r
      ∃ (e : Fin r → (Fin 2 ⊕ Fin (Fintype.card T₀[r] - 2)) ≃ T₀[r])
        (φ : (ℂ ⊗[ℝ] 𝔨[T₀[r]]) ≃ₗ⁅ℂ⁆ L[op]) (v : V) (m : Fin r → ℤ),
        (∀ i, e i (.inl 0) = .inl i ∧ e i (.inl 1) = .inr i ∧
          φ (Complex.I ⊗ₜ[ℝ] rootCompactGenerator (I := Iₛ[T₀[r]])
            (typeACompactPlaneRotation (e i)) (typeACompactPlaneRotation_zero (e i))) =
              orthogonalPairingRootVector op ho (.inr i) (.inr i)) ∧
        v ≠ 0 ∧
        (∀ i, complexifiedFiniteRepresentationDifferential hV ρ hρ
          (φ.symm (orthogonalPairingRootVector op ho (.inr i) (.inr i))) v = (m i : ℂ) • v) ∧
        (∀ i j, h j < h i → complexifiedFiniteRepresentationDifferential hV ρ hρ
          (φ.symm (orthogonalPairingRootVector op ho i j)) v = 0) ∧
        (∀ i, Even (m i)) ∧ (∀ i, q ≤ i.val → m i = 0) ∧
        (∀ i j, i < j → |m j| ≤ m i) ∧
        (∀ (q' : ℕ) (hq' : q' ≤ r), (∀ i, q' ≤ i.val → m i = 0) →
          ∃ f : ρ.IntertwiningMap (smoothLocallyFinitePart Iₛ[T₀[r]] (C q' hq')).toRepresentation,
            Function.Injective f) := by
  classical
  intro x H C g hg op ho h
  obtain ⟨e, φ, hφ, v, m, hv, hw, hr, hm, hz, hdom⟩ :=
    exists_typeAEvenGrassmannHighestWeight r q hq hV ρ hρ g hg
  refine ⟨e, φ, v, m, hφ, hv, hw, hr, hm, hz, hdom, ?_⟩
  intro q' hq' hz'
  obtain ⟨e', φ', T, hT, hTirr, hφ', f, w, hf, hfw, hw', hr'⟩ :=
    exists_typeAEvenGrassmannOccurrence r q' hq' m hm hdom hz'
  let : Representation.IsIrreducible T.ρ := hTirr
  let : ConnectedSpace SO[T₀[r]] := (pathConnectedSpace_standardSpecialOrthogonal
    (J := T₀[r])).connectedSpace
  let y : Fin r ↪ T₀[r] := ⟨Sum.inr, Sum.inr_injective⟩
  have hh (a : T₀[r]) : h (op a) = -h a := by
    rcases a with i | i <;> simp [op, h, evenDecreasingPairHeight, orthogonalEvenOpposite]
  have hinj : Function.Injective h := evenDecreasingPairHeight_injective r
  have hp (i j : Fin r) : y i ≠ op (y j) := Sum.inr_ne_inl
  have hc (a : T₀[r]) : (∃ i, y i = a) ∨ (∃ i, op (y i) = a) ∨ op a = a := by
    rcases a with i | i
    · exact Or.inr (Or.inl ⟨i, rfl⟩)
    · exact Or.inl ⟨i, rfl⟩
  let Z (i : Fin r) : ℂ ⊗[ℝ] 𝔨[T₀[r]] :=
    Complex.I ⊗ₜ[ℝ] rootCompactGenerator (I := Iₛ[T₀[r]])
      (typeACompactPlaneRotation (e i)) (typeACompactPlaneRotation_zero (e i))
  have he' (i : Fin r) : φ' (Z i) = orthogonalPairingRootVector op ho (y i) (y i) := by
    have he := eq_grassmann_planeGenerator_of_endpoints (e i) (e' i)
      ((hφ i).1.trans (hφ' i).1.symm) ((hφ i).2.1.trans (hφ' i).2.1.symm)
    dsimp only [Z]
    rw [he]
    exact (hφ' i).2.2
  obtain ⟨a, _⟩ := exists_orthogonalCompactEquiv_of_same_pairedHighestWeight
    ho h hh hinj y hp hc hV (inferInstance : Module.Finite ℂ T) ρ T.ρ hρ hT φ φ' Z
    (fun i ↦ (hφ i).2.2) he' v w hv (fun he ↦ hfw (by rw [he, map_zero]; rfl))
    (fun i ↦ (m i : ℂ)) hw hw' hr hr'
  exact ⟨f.comp a.toIntertwiningMap, hf.comp a.injective⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1700000 in
/-- A smooth irreducible special orthogonal type in the odd-dimensional
Grassmannian occurs at every allowed dimension containing its highest-weight support.

Blueprint: unitary_shimura.type_a_grassmann_smaller_occurrence
-/
theorem exists_typeAOddGrassmannWeight_with_smallerOccurrence
    (r q : ℕ) (hq : q ≤ r)
    {V : Type*} [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]
    (hV : Module.Finite ℂ V) (ρ : Representation ℂ SO[T₁[r]] V)
    [Representation.IsIrreducible ρ]
    (hρ : IsSmoothFiniteRepresentation (I := Iₛ[T₁[r]]) hV ρ) :
    let x : Fin r ↪ T₁[r] := ⟨fun i ↦ .inr (.inl i), fun _ _ he ↦ Sum.inl.inj (Sum.inr.inj he)⟩
    let H (a : ℕ) (ha : a ≤ r) := (typeAOrthogonalBlockSubgroup
      (typeAGrassmannCoordinateBlock x ha)).comap j[T₁[r]]
    let C (a : ℕ) (ha : a ≤ r) := Representation.coind (H a ha).subtype
      (Representation.trivial ℂ (H a ha) ℂ)
    ∀ g : ρ.IntertwiningMap (C q hq), g ≠ 0 →
      let op := orthogonalOddOpposite (ι := Fin r)
      let ho := orthogonalOddOpposite_involutive (ι := Fin r)
      let h : T₁[r] → ℝ := Sum.elim (fun _ ↦ 0) (evenDecreasingPairHeight r)
      ∃ (e : Fin r → (Fin 2 ⊕ Fin (Fintype.card T₁[r] - 2)) ≃ T₁[r])
        (φ : (ℂ ⊗[ℝ] 𝔨[T₁[r]]) ≃ₗ⁅ℂ⁆ L[op]) (v : V) (m : Fin r → ℤ),
        (∀ i, e i (.inl 0) = .inr (.inl i) ∧ e i (.inl 1) = .inr (.inr i) ∧
          φ (Complex.I ⊗ₜ[ℝ] rootCompactGenerator (I := Iₛ[T₁[r]])
            (typeACompactPlaneRotation (e i)) (typeACompactPlaneRotation_zero (e i))) =
              orthogonalPairingRootVector op ho (.inr (.inr i)) (.inr (.inr i))) ∧
        v ≠ 0 ∧
        (∀ i, complexifiedFiniteRepresentationDifferential hV ρ hρ
          (φ.symm (orthogonalPairingRootVector op ho (.inr (.inr i)) (.inr (.inr i)))) v = (m i : ℂ) • v) ∧
        (∀ i j, h j < h i → complexifiedFiniteRepresentationDifferential hV ρ hρ
          (φ.symm (orthogonalPairingRootVector op ho i j)) v = 0) ∧
        (∀ i, Even (m i)) ∧ (∀ i, q ≤ i.val → m i = 0) ∧
        (∀ i j, i < j → |m j| ≤ m i) ∧
        (∀ i, 0 ≤ m i) ∧
        (∀ (q' : ℕ) (hq' : q' ≤ r), (∀ i, q' ≤ i.val → m i = 0) →
          ∃ f : ρ.IntertwiningMap (smoothLocallyFinitePart Iₛ[T₁[r]] (C q' hq')).toRepresentation,
            Function.Injective f) := by
  classical
  intro x H C g hg op ho h
  obtain ⟨e, φ, hφ, v, m, hv, hw, hr, hm, hz, hdom, hn⟩ :=
    exists_typeAOddGrassmannHighestWeight r q hq hV ρ hρ g hg
  refine ⟨e, φ, v, m, hφ, hv, hw, hr, hm, hz, hdom, hn, ?_⟩
  intro q' hq' hz'
  obtain ⟨e', φ', T, hT, hTirr, hφ', f, w, hf, hfw, hw', hr'⟩ :=
    exists_typeAOddGrassmannOccurrence r q' hq' m hm hdom hz' hn
  let : Representation.IsIrreducible T.ρ := hTirr
  let : ConnectedSpace SO[T₁[r]] := (pathConnectedSpace_standardSpecialOrthogonal
    (J := T₁[r])).connectedSpace
  let y : Fin r ↪ T₁[r] := ⟨fun i ↦ .inr (.inr i), fun _ _ he ↦ Sum.inr.inj (Sum.inr.inj he)⟩
  have hh (a : T₁[r]) : h (op a) = -h a := by
    rcases a with u | (i | i) <;>
      simp [op, h, evenDecreasingPairHeight, orthogonalOddOpposite, orthogonalEvenOpposite]
  have hinj : Function.Injective h := by
    rintro (u | a) (v | b) he
    · exact congrArg Sum.inl (Subsingleton.elim u v)
    · exact (evenDecreasingPairHeight_ne_zero r b he.symm).elim
    · exact (evenDecreasingPairHeight_ne_zero r a he).elim
    · exact congrArg Sum.inr (evenDecreasingPairHeight_injective r he)
  have hp (i j : Fin r) : y i ≠ op (y j) := fun he ↦ Sum.inr_ne_inl (Sum.inr.inj he)
  have hc (a : T₁[r]) : (∃ i, y i = a) ∨ (∃ i, op (y i) = a) ∨ op a = a := by
    rcases a with u | (i | i)
    · exact Or.inr (Or.inr rfl)
    · exact Or.inr (Or.inl ⟨i, rfl⟩)
    · exact Or.inl ⟨i, rfl⟩
  let Z (i : Fin r) : ℂ ⊗[ℝ] 𝔨[T₁[r]] :=
    Complex.I ⊗ₜ[ℝ] rootCompactGenerator (I := Iₛ[T₁[r]])
      (typeACompactPlaneRotation (e i)) (typeACompactPlaneRotation_zero (e i))
  have he' (i : Fin r) : φ' (Z i) = orthogonalPairingRootVector op ho (y i) (y i) := by
    have he := eq_grassmann_planeGenerator_of_endpoints (e i) (e' i)
      ((hφ i).1.trans (hφ' i).1.symm) ((hφ i).2.1.trans (hφ' i).2.1.symm)
    dsimp only [Z]
    rw [he]
    exact (hφ' i).2.2
  obtain ⟨a, _⟩ := exists_orthogonalCompactEquiv_of_same_pairedHighestWeight
    ho h hh hinj y hp hc hV (inferInstance : Module.Finite ℂ T) ρ T.ρ hρ hT φ φ' Z
    (fun i ↦ (hφ i).2.2) he' v w hv (fun he ↦ hfw (by rw [he, map_zero]; rfl))
    (fun i ↦ (m i : ℂ)) hw hw' hr hr'
  exact ⟨f.comp a.toIntertwiningMap, hf.comp a.injective⟩


end Langlands.RealCoveringGroups
