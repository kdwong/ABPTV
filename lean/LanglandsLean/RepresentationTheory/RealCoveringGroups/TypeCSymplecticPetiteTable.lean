import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeCMixedExteriorHighestWeight
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeCTwoRowPetiteRealization
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeCCompactRootWeights
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SphericalHermitianUniqueness
import LanglandsLean.RepresentationTheory.RealCoveringGroups.DifferentiatedFiniteRepresentation
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactUnitarityDetection
import LanglandsLean.RepresentationTheory.RealCoveringGroups.FiniteSubrepresentationDifferential

/-! # The compact types in ABPTV Lemma 12.4

Home node: unitary_shimura.type_c_symplectic_petite_table.

Let $K=\operatorname{Sp}(2n,\mathbb R)\cap\operatorname O(2n)$ and let
$M$ be the diagonal sign subgroup of $K$. The spherical Weyl
multiplicity of a compact type $\tau$ is $\operatorname{Hom}_M(\tau,1)$
with the contragredient normalizer action. We use the upper triangular
positive roots of the complexification of $\mathfrak k$, with the
imaginary coordinate phase tangents corresponding to the diagonal
matrix units.
-/

noncomputable section

open Matrix Module Representation Set
open scoped BigOperators ContDiff Manifold Matrix.Norms.Operator MonoidAlgebra TensorProduct

namespace Langlands.RealCoveringGroups

attribute [local instance] LieRing.ofAssociativeRing

set_option quotPrecheck false

section Lowering

variable {ι V : Type*} [Fintype ι] [LinearOrder ι]
  [AddCommGroup V] [Module ℂ V] [LieRingModule (Matrix ι ι ℂ) V]
  [LieModule ℂ (Matrix ι ι ℂ) V]

local notation "E[" i "," j "]" => Matrix.single i j (1 : ℂ)

omit [Module ℂ V] [LieModule ℂ (Matrix ι ι ℂ) V] in
private theorem matrixUnit_leibniz_disjoint
    (i j l m : ι) (hj : j ≠ l) (hi : m ≠ i) (v : V) :
    ⁅E[i,j], ⁅E[l,m], v⁆⁆ = ⁅E[l,m], ⁅E[i,j], v⁆⁆ := by
  have h : ⁅E[i,j], E[l,m]⁆ = 0 := by
    change E[i,j] * E[l,m] - E[l,m] * E[i,j] = 0
    simp [hj, hi]
  rw [leibniz_lie, h, zero_lie, zero_add]

/-- Lowering once along each disjoint pair of positive and negative
coordinates produces a nonzero vector of weight zero. The lowering
operators preserve every Lie submodule containing the highest vector. -/
private theorem exists_zeroWeight_in_submodule_of_balanced_highestWeight
    (P Q : Finset ι) (f : P ≃ Q) (hPQ : ∀ i ∈ P, ∀ j ∈ Q, i < j)
    (U : LieSubmodule ℂ (Matrix ι ι ℂ) V) (v : V) (hv : v ≠ 0) (hvU : v ∈ U)
    (hD : ∀ i, ⁅E[i,i], v⁆ =
      (((if i ∈ P then 1 else 0) - (if i ∈ Q then 1 else 0) : ℤ) : ℂ) • v)
    (hE : ∀ i j : ι, i < j → ⁅E[i,j], v⁆ = 0) :
    ∃ u : V, u ∈ U ∧ u ≠ 0 ∧ ∀ i : ι, ⁅E[i,i], u⁆ = 0 := by
  classical
  have hdis : Disjoint P Q :=
    Finset.disjoint_left.mpr fun i hi hj ↦ (lt_irrefl i) (hPQ i hi i hj)
  let a : P ↪ ι := ⟨Subtype.val, Subtype.val_injective⟩
  let b : P ↪ ι := ⟨fun x ↦ (f x).val, Subtype.val_injective.comp f.injective⟩
  let w (S : Finset P) (i : ι) : ℤ :=
    (if i ∈ S.map a then 1 else 0) - (if i ∈ S.map b then 1 else 0)
  have ha (S : Finset P) : S.map a ⊆ P := by
    rintro i hi
    obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp hi
    exact x.property
  have hb (S : Finset P) : S.map b ⊆ Q := by
    rintro i hi
    obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp hi
    exact (f x).property
  have hab (s t : P) : a s ≠ b t := by
    intro h
    have ht : b t ∈ Q := (f t).property
    rw [← h] at ht
    exact Finset.disjoint_left.mp hdis s.property ht
  have hpartial (S : Finset P) : ∀ x ∈ U, x ≠ 0 →
      (∀ i, ⁅E[i,i], x⁆ = (w S i : ℂ) • x) →
      (∀ s ∈ S, ⁅E[a s,b s], x⁆ = 0) →
      ∃ u : V, u ∈ U ∧ u ≠ 0 ∧ ∀ i : ι, ⁅E[i,i], u⁆ = 0 := by
    induction S using Finset.induction_on with
    | empty =>
      intro x hxU hx hdiag _
      exact ⟨x, hxU, hx, fun i ↦ by simpa [w] using hdiag i⟩
    | insert s S hs ih =>
      intro x hxU hx hdiag hu
      let y := ⁅E[b s,a s], x⁆
      have hyU : y ∈ U := U.lie_mem hxU
      have hsplus : a s ∈ (insert s S).map a :=
        Finset.mem_map.mpr ⟨s, Finset.mem_insert_self _ _, rfl⟩
      have hsminus : b s ∈ (insert s S).map b :=
        Finset.mem_map.mpr ⟨s, Finset.mem_insert_self _ _, rfl⟩
      have hcross₁ (T : Finset P) : a s ∉ T.map b :=
        fun h ↦ Finset.disjoint_left.mp hdis s.property (hb _ h)
      have hcross₂ (T : Finset P) : b s ∉ T.map a :=
        fun h ↦ Finset.disjoint_left.mp hdis (ha _ h) (f s).property
      have hplus : w (insert s S) (a s) = 1 := by
        simp only [w, if_pos hsplus, if_neg (hcross₁ _), sub_zero]
      have hminus : w (insert s S) (b s) = -1 := by
        simp only [w, if_pos hsminus, if_neg (hcross₂ _), zero_sub]
      have hy : y ≠ 0 := by
        intro hy0
        have hbr : ⁅E[a s,b s], E[b s,a s]⁆ = E[a s,a s] - E[b s,b s] := by
          change E[a s,b s] * E[b s,a s] - E[b s,a s] * E[a s,b s] = _
          simp [Matrix.single_mul_single_same]
        have he := leibniz_lie (E[a s,b s]) (E[b s,a s]) x
        change ⁅E[a s,b s], y⁆ = _ at he
        rw [hy0, lie_zero, hbr, sub_lie, hdiag, hdiag, hplus, hminus,
          hu s (Finset.mem_insert_self _ _), lie_zero, add_zero] at he
        have hz : (2 : ℂ) • x = 0 := by
          rw [two_smul]
          simpa only [Int.cast_one, Int.cast_neg, one_smul, neg_smul, sub_neg_eq_add]
            using he.symm
        exact hx ((smul_eq_zero.mp hz).resolve_left (by norm_num))
      apply ih y hyU hy
      · intro i
        have hshift : (w (insert s S) + Pi.single (b s) (1 : ℤ) -
            Pi.single (a s) (1 : ℤ) : ι → ℤ) i = w S i := by
          have hsa : a s ∉ S.map a := by simpa using hs
          have hsb : b s ∉ S.map b := by simpa using hs
          by_cases hia : i = a s
          · subst i
            simp only [Pi.sub_apply, Pi.add_apply, hplus, Pi.single_eq_of_ne (hab s s),
              Pi.single_eq_same, add_zero, sub_self]
            simp only [w, if_neg hsa, if_neg (hcross₁ _), sub_zero]
          by_cases hib : i = b s
          · subst i
            simp only [Pi.sub_apply, Pi.add_apply, hminus, Pi.single_eq_of_ne (hab s s).symm,
              Pi.single_eq_same]
            simp only [w, if_neg hsb, if_neg (hcross₂ _)]
            norm_num
          simp only [Pi.sub_apply, Pi.add_apply, Pi.single_eq_of_ne hia, Pi.single_eq_of_ne hib,
            add_zero, sub_zero, w, Finset.map_insert, Finset.mem_insert, hia, hib, false_or]
        simpa only [y, hshift] using
          matrixSingle_lie_of_diagonalWeight (w (insert s S)) x hdiag (b s) (a s) i
      · intro t ht
        have hts : t ≠ s := fun h ↦ hs (h ▸ ht)
        change ⁅E[a t,b t], ⁅E[b s,a s], x⁆⁆ = 0
        rw [matrixUnit_leibniz_disjoint _ _ _ _ (fun h ↦ hts (b.injective h))
          (fun h ↦ hts (a.injective h.symm)), hu t (Finset.mem_insert_of_mem ht), lie_zero]
  have hPa : (Finset.univ : Finset P).map a = P := by
    refine Finset.Subset.antisymm (ha _) ?_
    exact fun i hi ↦ Finset.mem_map.mpr ⟨⟨i, hi⟩, Finset.mem_univ _, rfl⟩
  have hQb : (Finset.univ : Finset P).map b = Q := by
    refine Finset.Subset.antisymm (hb _) ?_
    intro i hi
    obtain ⟨s, hs⟩ := f.surjective ⟨i, hi⟩
    exact Finset.mem_map.mpr ⟨s, Finset.mem_univ _, congrArg Subtype.val hs⟩
  exact hpartial Finset.univ v hvU hv (fun i ↦ by simpa only [w, hPa, hQb] using hD i)
    (fun s _ ↦ hE _ _ (hPQ _ s.property _ (f s).property))

end Lowering

section CompactTypes

variable {n : ℕ} {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless]

local notation "J" => Fin n
local notation "Sp" => (Matrix.symplecticGroup J ℝ : Type _)
local notation "A" => symplecticDiagonalMatrixSubgroup (Fin n)
local notation "K" => symplecticOrthogonalSubgroup (Fin n)
local notation "M" => (A ⊓ K)
local notation "N" => (show Subgroup Sp from K ⊓ Subgroup.normalizer (A : Set Sp))
set_option quotPrecheck false in
local notation "W" => (↥N ⧸ (A).subgroupOf N)
local notation "L" => Matrix J J ℂ
local notation "β" => (typeCCompactCoordinatePhase (ι := J))
local notation "Z" => (fun i : J ↦ rootCompactGenerator (I := I) (β i)
  (typeCCompactCoordinatePhase_zero i))
local notation "δ" => Representation.trivial ℂ ↥M ℂ
local notation "F[" r "]" => compactMultiplicityRepresentation (μ := r)
  (trivial_comp_cartan_inclusion A K)

variable [TopologicalSpace ↥(symplecticOrthogonalSubgroup (Fin n))]
  [ChartedSpace H ↥(symplecticOrthogonalSubgroup (Fin n))]
  [LieGroup I ∞ ↥(symplecticOrthogonalSubgroup (Fin n))]
  [CompactSpace ↥(symplecticOrthogonalSubgroup (Fin n))]
  [T2Space ↥(symplecticOrthogonalSubgroup (Fin n))]

local instance : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

local instance : LieGroup I (minSmoothness ℝ 3) ↥(symplecticOrthogonalSubgroup (Fin n)) :=
  LieGroup.of_le (n := ∞) ENat.LEInfty.out

local notation "𝔨" => GroupLieAlgebra I K
local instance compactTypeRealModule (V : Type*) [AddCommGroup V] [Module ℂ V] : Module ℝ V :=
  Module.restrictScalars ℝ ℂ V
local instance compactTypeScalarTower (V : Type*) [AddCommGroup V] [Module ℂ V] :
    IsScalarTower ℝ ℂ V := IsScalarTower.restrictScalars ℝ ℂ V

private abbrev matrixDifferential
    (e : (ℂ ⊗[ℝ] 𝔨) ≃ₗ⁅ℂ⁆ L) {V : Type*} [AddCommGroup V] [Module ℂ V]
    (hV : Module.Finite ℂ V) (ρ : Representation ℂ K V)
    (hρ : IsSmoothFiniteRepresentation (I := I) hV ρ) :
    L →ₗ⁅ℂ⁆ Module.End ℂ V :=
  (complexifiedFiniteRepresentationLieHom hV ρ hρ).comp e.symm.toLieHom

/-- A smooth compact representation has highest weight $m$ if it
contains a nonzero vector of diagonal weight $m$ annihilated by the
strictly upper triangular matrix units. -/
def HasSymplecticCompactHighestWeight
    (e : (ℂ ⊗[ℝ] 𝔨) ≃ₗ⁅ℂ⁆ L) (τ : FDRep ℂ K)
    (hτ : IsSmoothFiniteRepresentation (I := I) inferInstance τ.ρ)
    (m : J → ℤ) : Prop :=
  ∃ v : τ, v ≠ 0 ∧
    (∀ i, matrixDifferential e _ τ.ρ hτ (Matrix.single i i 1) v = (m i : ℂ) • v) ∧
    (∀ i j, i < j → matrixDifferential e _ τ.ρ hτ (Matrix.single i j 1) v = 0)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1800000 in
private theorem exists_petite_of_highestWeight_and_sphericalMultiplicity
    {V X : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup X] [Module ℂ X]
    {η : Type*} (R : η → 𝔨)
    (e : (ℂ ⊗[ℝ] 𝔨) ≃ₗ⁅ℂ⁆ L)
    (ρ : Representation ℂ K V) (hV : Module.Finite ℂ V)
    (hρ : IsSmoothFiniteRepresentation (I := I) hV ρ)
    (hlevel : HasRepresentationLevelAtMost hV ρ hρ R 2)
    (t : Representation ℂ W X) (ht : Representation.IsIrreducible t) (f : (F[ρ]).Equiv t)
    (m : J → ℤ) (v : V)
    (hD : ∀ i, matrixDifferential e hV ρ hρ (Matrix.single i i 1) v = (m i : ℂ) • v)
    (hU : ∀ i j, i < j → matrixDifferential e hV ρ hρ (Matrix.single i j 1) v = 0)
    (hfixed : let d := matrixDifferential e hV ρ hρ
      letI : LieRingModule L V := LieRingModule.compLieHom _ d
      letI : LieModule ℂ L V := LieModule.compLieHom _ d
      ∀ S : LieSubmodule ℂ L V, v ∈ S →
        ∃ u ∈ S, u ≠ 0 ∧ u ∈ Representation.invariants
          (ρ.comp (Subgroup.inclusion (inf_le_right : M ≤ K)))) :
    ∃ (τ : FDRep ℂ K)
      (hτ : IsSmoothFiniteRepresentation (I := I) inferInstance τ.ρ)
      (hirr : Representation.IsIrreducible τ.ρ),
      HasSymplecticCompactHighestWeight (I := I) e τ hτ m ∧
      compactTypeMk τ hτ hirr ∈ petiteCompactTypes A K R δ ∧
      Nonempty ((F[τ.ρ]).Equiv t) := by
  classical
  letI := hV
  let : IsTopologicalGroup ↥K := topologicalGroup_of_lieGroup (I := I) (n := ∞)
  let : IsSemisimpleRepresentation ρ := isSemisimpleRepresentation_of_smoothFinite hV ρ hρ
  let eF := LinearEquiv.ofBijective
    (IntertwiningMap.equivLinearMapAsModule (F[ρ]) t f.toIntertwiningMap) f.bijective
  let : IsSimpleModule ℂ[W] t.asModule := (irreducible_iff_isSimpleModule_asModule _).mp ht
  let : Representation.IsIrreducible (F[ρ]) :=
    (irreducible_iff_isSimpleModule_asModule _).mpr
      (IsSimpleModule.congr eF)
  obtain ⟨P, hP, j, p, hp, ⟨s⟩⟩ :=
    exists_sphericalMultiplicity_equiv_irreducible_summand A K (μ := ρ)
  let σ := Representation.ofModule (k := ℂ) (G := K) P
  have hj : Function.Injective j := (show Function.LeftInverse p j from hp).injective
  letI hτ : Module.Finite ℂ (RestrictScalars ℂ ℂ[↥K] (↥P)) :=
    Module.Finite.of_injective j.toLinearMap hj
  let τ := FDRep.of σ
  let hsτ := isSmoothFiniteRepresentation_of_injective_intertwining hV hτ ρ τ.ρ hρ
    j.toLinearMap hj (j.isIntertwining τ.ρ ρ)
  have hlev := hlevel.of_injective_intertwining j hj (hW := hτ) (hτ := hsτ)
  let d := matrixDifferential e hV ρ hρ
  let dτ := matrixDifferential e hτ τ.ρ hsτ
  have hnat (X : L) (x : V) : p (d X x) = dτ X (p x) :=
    complexifiedFiniteRepresentationDifferential_natural_of_intertwining hτ hV τ.ρ ρ
      hsτ hρ p.toLinearMap (p.isIntertwining ρ τ.ρ) (e.symm X) x
  let : LieRingModule L V := LieRingModule.compLieHom _ d
  let : LieModule ℂ L V := LieModule.compLieHom _ d
  let S : LieSubmodule ℂ L V :=
    { p.toLinearMap.ker with
      lie_mem := fun {X x} hx ↦ by
        change p x = 0 at hx
        change p (d X x) = 0
        rw [hnat, hx, map_zero] }
  let : Finite ↥M := finite_typeCCompactCartanIntersection
  let : Fintype ↥M := Fintype.ofFinite _
  let r := compactMultiplicityPrecomp A K (trivial_comp_cartan_inclusion A K) p
  let : Nontrivial (CompactMultiplicity A K δ ρ) :=
    IsSimpleModule.nontrivial ℂ[W] (Representation.asModule (F[ρ]))
  let : Nontrivial (CompactMultiplicity A K δ τ.ρ) := by
    obtain ⟨x, hx⟩ := exists_ne (0 : CompactMultiplicity A K δ ρ)
    exact ⟨s x, s 0, fun h ↦ hx (s.injective h)⟩
  have hr : Function.Surjective r := by
    have hne : r ≠ 0 := by
      obtain ⟨a, ha⟩ := exists_ne (0 : CompactMultiplicity A K δ τ.ρ)
      intro he
      apply ha
      ext x
      have hz := congrArg (fun q ↦ q a (j x)) he
      change a (p (j x)) = 0 at hz
      change a x = 0
      simpa only [hp] using hz
    exact (Representation.IsIrreducible.surjective_or_eq_zero r).resolve_right hne
  have hpv : p v ≠ 0 := by
    intro hv
    obtain ⟨u, huS, hu, huM⟩ := hfixed S hv
    let R : Representation ℂ ↥M V := ρ.comp (Subgroup.inclusion (inf_le_right : M ≤ K))
    let : Invertible (Fintype.card ↥M : ℂ) :=
      invertibleOfNonzero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    obtain ⟨l, hl⟩ := Module.Projective.exists_dual_eq_one ℂ hu
    let a : CompactMultiplicity A K δ ρ :=
      ⟨l.comp R.averageMap, fun g ↦ LinearMap.ext fun y ↦ by
        change l (R.averageMap (R g y)) = l (R.averageMap y)
        congr 1
        rw [Representation.averageMap, ← Representation.asAlgebraHom_single_one R g,
          ← Module.End.mul_apply, ← map_mul, GroupAlgebra.mul_average_right]⟩
    have ha : a u = 1 := by
      change l (R.averageMap u) = 1
      rw [R.averageMap_id u huM, hl]
    obtain ⟨a', ha'⟩ := hr a
    have hzero : a u = 0 := by
      rw [← ha']
      change a' (p u) = 0
      exact (congrArg a' (show p u = 0 from huS)).trans (map_zero a')
    exact one_ne_zero (ha.symm.trans hzero)
  let g : (F[τ.ρ]).Equiv t := s.symm.trans f
  obtain ⟨a, ha⟩ := exists_ne (0 : CompactMultiplicity A K δ τ.ρ)
  obtain ⟨l, hl⟩ := exists_trivial_intertwiner_of_invariant_functional ↥M _ a ha
  refine ⟨τ, hsτ, hP, ⟨p v, hpv, ?_, ?_⟩, ?_, ⟨g⟩⟩
  · intro i
    rw [← hnat, hD, map_smul]
  · intro i j hij
    rw [← hnat, hU i j hij, map_zero]
  · exact (compactTypeMk_mem_petiteCompactTypes_iff A K R δ τ hsτ hP).mpr
      ⟨(hasCompactTypeLevelAtMost_mk R 2 τ hsτ hP).mpr hlev, l, hl⟩

local notation "C" => symplecticOrthogonalComplexMatrix (ι := J)
local notation "C̄" => typeCConjugateComplexMatrix (ι := J)
local notation "V[" k "]" => (⋀[ℂ]^k (J → ℂ)) ⊗[ℂ] (⋀[ℂ]^k (J → ℂ))
local instance exteriorSquareModule (k : ℕ) : Module ℂ V[k] := TensorProduct.instModule
local instance exteriorSquareAddCommGroup (k : ℕ) : AddCommGroup V[k] :=
  Module.addCommMonoidToAddCommGroup ℂ
local notation "b[" k "]" => Basis.tensorProduct
  ((Pi.basisFun ℂ J).exteriorPower k) ((Pi.basisFun ℂ J).exteriorPower k)
local notation "T[" k "]" => (signedSubsetRepresentation (ι := J) k).comp
  (typeCCompactWeylEquiv (ι := J)).toMonoidHom
local notation "D" => (A).subgroupOf N
local notation "iN" => Subgroup.inclusion (show N ≤ K from inf_le_left)

private def squareMatrix (positive : Bool) : K →* L := if positive then C̄ else C

private abbrev squareRepresentation (positive : Bool) (k : ℕ) :=
  matrixExteriorTensorRepresentation (squareMatrix (n := n) positive) k

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1500000 in
private def squareFixedEquiv (positive : Bool) (k : ℕ) :
    ((compactNormalizerTypeRestriction A K
      (squareRepresentation (n := n) positive k)).quotientToInvariants D).Equiv T[k] := by
  let B := squareMatrix (n := n) positive
  let r := squareRepresentation (n := n) positive k
  have hdiag (g : K) (hg : g.val.val.IsDiag) : B g = C g := by
    have hg' : C g ∈ Set.range (fun d : J → ℤˣ ↦ diagonal (fun i ↦ ((d i : ℤ) : ℂ))) := by
      rw [← symplecticOrthogonalComplexMatrix_diagonal_range]
      exact ⟨g, hg, rfl⟩
    obtain ⟨d, hd⟩ := hg'
    cases positive
    · rfl
    · change (C g).map (starRingEnd ℂ) = C g
      rw [← hd]
      ext i j
      by_cases hij : i = j <;> simp [Matrix.diagonal_apply, hij]
  let U := exteriorTensorDiagonalSubspace (ι := J) k
  let J₀ := Representation.invariants ((compactNormalizerTypeRestriction A K r).comp (D).subtype)
  have hfixed (x : V[k]) : x ∈ J₀ ↔ x ∈ U := by
    rw [← symplecticCompactExteriorTensor_fixed_diagonal_iff]
    constructor
    · intro hx g hg
      let s : ↥N := ⟨g.val, g.property, (A).le_normalizer hg⟩
      let d : ↥D := ⟨s, hg⟩
      have he := hx d
      change TensorProduct.map (exteriorPower.map k (B g).toLin')
        (exteriorPower.map k (B g).toLin') x = x at he
      rw [hdiag g hg] at he
      exact he
    · intro hx d
      have hg : (iN d.val).val.val.IsDiag := d.property
      change TensorProduct.map (exteriorPower.map k (B (iN d.val)).toLin')
        (exteriorPower.map k (B (iN d.val)).toLin') x = x
      rw [hdiag _ hg]
      exact hx (iN d.val) hg
  let e : J₀ ≃ₗ[ℂ] U :=
    { toFun := fun x ↦ ⟨x.val, (hfixed x.val).mp x.property⟩
      invFun := fun x ↦ ⟨x.val, (hfixed x.val).mpr x.property⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ Subtype.ext rfl
      map_add' := fun _ _ ↦ Subtype.ext rfl
      map_smul' := fun _ _ ↦ Subtype.ext rfl }
  refine Representation.Equiv.mk (e.trans (exteriorTensorDiagonalFixedEquiv k)) ?_
  intro q
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  apply LinearMap.ext
  intro x
  let s := typeCCompactNormalizerSignedPermutation g
  obtain ⟨d, hd, hC⟩ := typeCCompactNormalizerSignedPermutation_entries g
  let d' (i : J) : ℂ := if positive then star (d i) else d i
  have hd' (i : J) : d' i * d' i = ((s.left (s.right i) : ℤ) : ℂ) := by
    cases positive
    · exact hd i
    · simpa [d', map_mul] using congrArg (starRingEnd ℂ) (hd i)
  have hB (i j : J) : B (iN g) i j = if i = s.right j then d' j else 0 := by
    cases positive
    · exact hC i j
    · change star (C (iN g) i j) = _
      have h : C (iN g) i j = if i = s.right j then d j else 0 := hC i j
      rw [h]
      by_cases hij : i = s.right j <;> simp [hij, d']
  have hcol (j : J) : (B (iN g)).toLin' (Pi.basisFun ℂ J j) =
      d' j • Pi.basisFun ℂ J (s.right j) := by
    funext i
    rw [Pi.basisFun_apply, Matrix.toLin'_apply, Matrix.mulVec_single_one, Matrix.col_apply, hB]
    by_cases hij : i = s.right j <;> simp [hij, Pi.basisFun_apply]
  change exteriorTensorDiagonal k
      (TensorProduct.map (exteriorPower.map k (B (iN g)).toLin')
        (exteriorPower.map k (B (iN g)).toLin') x.val) =
    signedSubsetRepresentation k (typeCCompactWeylEquiv (QuotientGroup.mk g))
      (exteriorTensorDiagonal k x.val)
  rw [typeCCompactWeylEquiv_mk]
  exact LinearMap.congr_fun
    (exteriorTensorDiagonal_intertwines_signedSubset k s d' (B (iN g)).toLin' hcol hd') x.val

private def squareSphericalEquiv (positive : Bool) (k : ℕ) :
    (F[squareRepresentation (n := n) positive k]).Equiv T[k] := by
  let : Finite ↥M := finite_typeCCompactCartanIntersection
  let e := (normalizerCartanIntersectionEquiv A K).trans (MulEquiv.subgroupCongr (inf_comm K A))
  let : Finite ↥D := Finite.of_equiv ↥M e.symm.toEquiv
  let : Fintype ↥D := Fintype.ofFinite _
  let : Invertible (Fintype.card ↥D : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  let r := squareRepresentation (n := n) positive k
  let r₀ := symplecticCompactExteriorTensorRepresentation (ι := J) k
  let a := sphericalCompactMultiplicityEquivDualInvariants A K r
  let a₀ := sphericalCompactMultiplicityEquivDualInvariants A K r₀
  let b := (squareFixedEquiv (n := n) positive k).trans
    (typeCCompactExteriorTensorFixedEquiv (ι := J) k).symm
  exact a.trans ((representationContragredientEquiv b).trans
    (a₀.symm.trans (typeCCompactExteriorTensorSphericalEquiv (ι := J) k)))

/-- The initial $k$ coordinates, or their images under reversal. -/
private def endCoordinates (positive : Bool) {k : ℕ} (hk : k ≤ n) : powersetCard J k :=
  let e := Fin.castLEEmb hk
  ⟨Finset.univ.map (if positive then e else e.trans Fin.revPerm.toEmbedding), by simp⟩

private theorem mem_endCoordinates (positive : Bool) {k : ℕ} (hk : k ≤ n) (i : J) :
    i ∈ (endCoordinates positive hk).val ↔ if positive then i.val < k else n - k ≤ i.val := by
  cases positive
  · change i ∈ Finset.univ.map ((Fin.castLEEmb hk).trans Fin.revPerm.toEmbedding) ↔ _
    rw [Finset.mem_map]
    constructor
    · rintro ⟨a, _, ha⟩
      have h := congrArg Fin.val ha
      change n - (a.val + 1) = i.val at h
      simp only [Bool.false_eq_true, ↓reduceIte]
      omega
    · intro h
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      let a : Fin k := ⟨n - (i.val + 1), by omega⟩
      refine ⟨a, Finset.mem_univ _, Fin.ext ?_⟩
      change n - (n - (i.val + 1) + 1) = i.val
      omega
  · change i ∈ Finset.univ.map (Fin.castLEEmb hk) ↔ _
    rw [Finset.mem_map]
    constructor
    · rintro ⟨a, _, rfl⟩
      exact a.isLt
    · intro hi
      exact ⟨⟨i.val, hi⟩, Finset.mem_univ _, Fin.ext rfl⟩

/-- The highest weights of the first two rows of Lemma 12.4. -/
def symplecticEvenHighestWeight (positive : Bool) (k : ℕ) (i : J) : ℤ :=
  if positive then (if i.val < k then 2 else 0) else (if n - k ≤ i.val then -2 else 0)

/-- The highest weight of the third row of Lemma 12.4. -/
def symplecticBalancedHighestWeight (k : ℕ) (i : J) : ℤ :=
  (if i.val < k then 1 else 0) - (if n - k ≤ i.val then 1 else 0)

local notation "rootTangents[" rot "," hz "]" =>
  (fun a ↦ rootCompactGenerator (I := I) (rot a) (hz a))
local notation "E[" i "," j "]" => Matrix.single i j (1 : ℂ)

private theorem matrixDifferential_diagonal
    (f : (ℂ ⊗[ℝ] 𝔨) ≃ₗ⁅ℂ⁆ L)
    (hf : ∀ i : J, f (Complex.I ⊗ₜ[ℝ] Z i) = Matrix.single i i 1)
    {V : Type*} [AddCommGroup V] [Module ℂ V] (hV : Module.Finite ℂ V)
    (ρ : Representation ℂ K V) (hρ : IsSmoothFiniteRepresentation (I := I) hV ρ)
    (i : J) (x : V) :
    matrixDifferential f hV ρ hρ E[i,i] x =
      imaginaryFiniteRepresentationDifferential hV ρ hρ (Z i) x := by
  change complexifiedFiniteRepresentationLieHom hV ρ hρ (f.symm E[i,i]) x = _
  rw [← hf i, f.symm_apply_apply]
  rfl

private def squarePhaseWeight (positive : Bool) {k : ℕ}
    (i : J) (S : powersetCard J k × powersetCard J k) : ℤ :=
  (if positive then 1 else -1) *
    ((if i ∈ S.1.val then 1 else 0) + (if i ∈ S.2.val then 1 else 0))

private theorem squarePhaseWeight_bounds (positive : Bool) {k : ℕ} (i : J)
    (S : powersetCard J k × powersetCard J k) :
    if positive then 0 ≤ squarePhaseWeight positive i S ∧ squarePhaseWeight positive i S ≤ 2
    else -2 ≤ squarePhaseWeight positive i S ∧ squarePhaseWeight positive i S ≤ 0 := by
  cases positive <;> simp only [squarePhaseWeight, Bool.false_eq_true, ↓reduceIte, one_mul,
    neg_one_mul] <;> split_ifs <;> omega

set_option backward.isDefEq.respectTransparency false in
private theorem squareDiagonal_eigenbasis
    (e : (ℂ ⊗[ℝ] 𝔨) ≃ₗ⁅ℂ⁆ L)
    (he : ∀ i : J, e (Complex.I ⊗ₜ[ℝ] Z i) = Matrix.single i i 1)
    (hβ : ∀ i : J, ContMDiff 𝓘(ℝ, ℝ) I ∞ (β i))
    (positive : Bool) (k : ℕ)
    (hV : Module.Finite ℂ V[k])
    (hρ : IsSmoothFiniteRepresentation (I := I) hV (squareRepresentation positive k))
    (i : J) (S : powersetCard J k × powersetCard J k) :
    matrixDifferential e hV (squareRepresentation positive k) hρ E[i,i] (b[k] S) =
      (squarePhaseWeight positive i S : ℂ) • b[k] S := by
  rw [matrixDifferential_diagonal e he]
  have hphase (t : ℝ) (s : powersetCard J k × powersetCard J k) :
      squareRepresentation positive k (β i t) (b[k] s) =
        Complex.exp (((-squarePhaseWeight positive i s : ℤ) : ℂ) * Complex.I * (t : ℂ)) •
          b[k] s := by
    let u (j : J) : ℤ := if j = i then 1 else 0
    have h₁ : ∀ j, ((squareMatrix positive) (β i t)).toLin' (Pi.basisFun ℂ J j) =
        Complex.exp (((if positive then -u j else u j : ℤ) : ℂ) * Complex.I * (t : ℂ)) •
          Pi.basisFun ℂ J j := by
      intro j
      cases positive
      · exact typeCCoordinateRotation_weights i t j
      · exact typeC_conjugateCoordinatePhase_weight i t j
    have hsum (s : powersetCard J k) :
        (∑ a, if positive then -u (powersetCard.ofFinEmbEquiv.symm s a)
          else u (powersetCard.ofFinEmbEquiv.symm s a)) =
        (if positive then -1 else 1 : ℤ) * (if i ∈ s.val then 1 else 0) := by
      cases positive
      · simpa only [Bool.false_eq_true, if_false, u, one_mul] using
          typeC_sum_coordinateIndicator k i s
      · simp only [if_true, Finset.sum_neg_distrib, neg_one_mul, u]
        rw [typeC_sum_coordinateIndicator]
    have h := exteriorTensorProduct_eigenbasis_of_diagonal_curves k (Pi.basisFun ℂ J)
      (Pi.basisFun ℂ J) ((squareMatrix positive) (β i t)).toLin'
      ((squareMatrix positive) (β i t)).toLin' (fun j ↦ if positive then -u j else u j)
      (fun j ↦ if positive then -u j else u j) t h₁ h₁ s
    change TensorProduct.map (exteriorPower.map k ((squareMatrix positive) (β i t)).toLin')
      (exteriorPower.map k ((squareMatrix positive) (β i t)).toLin') (b[k] s) = _
    simp only [hsum] at h
    rw [h]
    congr 3
    cases positive <;> simp [squarePhaseWeight] <;> split_ifs <;> norm_num
  simpa only [Int.cast_neg, neg_neg] using imaginaryDifferential_apply_of_exponential_basis
    hV (squareRepresentation positive k) hρ (β i) (hβ i) (typeCCompactCoordinatePhase_zero i)
    b[k] (fun s ↦ -squarePhaseWeight positive i s) hphase S

private theorem squareWeight_eq_coordinate_of_eigenvector
    (e : (ℂ ⊗[ℝ] 𝔨) ≃ₗ⁅ℂ⁆ L)
    (he : ∀ i : J, e (Complex.I ⊗ₜ[ℝ] Z i) = Matrix.single i i 1)
    (hβ : ∀ i : J, ContMDiff 𝓘(ℝ, ℝ) I ∞ (β i))
    (positive : Bool) (k : ℕ)
    (hV : Module.Finite ℂ V[k])
    (hρ : IsSmoothFiniteRepresentation (I := I) hV (squareRepresentation positive k))
    (i : J) (u : V[k]) (hu : u ≠ 0) (z : ℤ)
    (hz : matrixDifferential e hV (squareRepresentation positive k) hρ E[i,i] u =
      (z : ℂ) • u) :
    ∃ S : powersetCard J k × powersetCard J k, z = squarePhaseWeight positive i S := by
  classical
  let d := matrixDifferential e hV (squareRepresentation positive k) hρ
  obtain ⟨S, hS⟩ : ∃ S, b[k].repr u S ≠ 0 := by
    by_contra! h
    apply hu
    apply b[k].repr.injective
    ext a
    simp [h a]
  have hcoord : (b[k].coord S).comp (d E[i,i]) =
      (squarePhaseWeight positive i S : ℂ) • b[k].coord S := by
    apply b[k].ext
    intro a
    rw [LinearMap.comp_apply, show d E[i,i] (b[k] a) = _ from
      squareDiagonal_eigenbasis e he hβ positive k hV hρ i a,
      map_smul, LinearMap.smul_apply]
    by_cases ha : S = a
    · subst a
      rfl
    · simp [Basis.coord_apply, Ne.symm ha, ha]
  have h := congrArg (b[k].coord S) hz
  change ((b[k].coord S).comp (d E[i,i])) u = _ at h
  rw [hcoord, LinearMap.smul_apply, map_smul] at h
  exact ⟨S, Int.cast_injective (mul_right_cancel₀ hS h.symm)⟩

private theorem evenHighestWeight_antitone (positive : Bool) (k : ℕ) :
    Antitone (symplecticEvenHighestWeight (n := n) positive k) := by
  intro i j hij
  have h : i.val ≤ j.val := hij
  cases positive <;> simp only [symplecticEvenHighestWeight, Bool.false_eq_true, ↓reduceIte] <;>
    split_ifs <;> omega

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3000000 in
/-- The two signed rows are realized by the highest diagonal tensors in
the exterior square tensors of the defining and conjugate defining actions. -/
theorem exists_symplecticEven_petite_with_signedSubset
    (e : (ℂ ⊗[ℝ] 𝔨) ≃ₗ⁅ℂ⁆ L)
    (he : ∀ i : J, e (Complex.I ⊗ₜ[ℝ] Z i) = Matrix.single i i 1)
    (hEntry : ∀ i j, ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun g : K ↦ g.val.val i j))
    (hβ : ∀ i, ContMDiff 𝓘(ℝ, ℝ) I ∞ (β i))
    {η : Type*} (γ : η → ℝ → K) (hγ : ∀ a, ContMDiff 𝓘(ℝ, ℝ) I ∞ (γ a))
    (h₀ : ∀ a, γ a 0 = 1)
    (p q : η → J ⊕ J) (hpq : ∀ a, p a ≠ q a) (c : η → ℝ) (hc : ∀ a, c a ≠ 0)
    (hExp : ∀ a t, (γ a t).val.val = NormedSpace.exp (t •
      (c a • symplecticMatrixRootVector (p a) (q a) -
        (c a)⁻¹ • symplecticMatrixRootVector (q a) (p a))))
    (positive : Bool) (k : ℕ) (hk : k ≤ n) :
    ∃ (τ : FDRep ℂ K)
      (hτ : IsSmoothFiniteRepresentation (I := I) inferInstance τ.ρ)
      (hirr : Representation.IsIrreducible τ.ρ),
      HasSymplecticCompactHighestWeight (I := I) e τ hτ (symplecticEvenHighestWeight positive k) ∧
      compactTypeMk τ hτ hirr ∈ petiteCompactTypes A K (IK := I) rootTangents[γ,h₀] δ ∧
      Nonempty ((F[τ.ρ]).Equiv T[k]) := by
  classical
  let B := squareMatrix (n := n) positive
  let ρ := squareRepresentation (n := n) positive k
  let hV : Module.Finite ℂ V[k] := Module.Finite.of_basis b[k]
  have hC (i j : J) : ContMDiff I 𝓘(ℝ, ℂ) ∞ (fun g : K ↦ C g i j) := by
    let : ContMDiffMul 𝓘(ℝ, ℂ) ∞ ℂ := ⟨by
      rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
      exact contDiff_mul.contMDiff⟩
    simp_rw [symplecticOrthogonalComplexMatrix_entry]
    exact (Complex.ofRealCLM.contMDiff.comp (hEntry (.inl i) (.inl j))).add
      (contMDiff_const.mul (Complex.ofRealCLM.contMDiff.comp (hEntry (.inr i) (.inl j))))
  have hB (i j : J) : ContMDiff I 𝓘(ℝ, ℂ) ∞ (fun g : K ↦ B g i j) := by
    cases positive
    · exact hC i j
    · exact Complex.conjCLE.toContinuousLinearMap.contMDiff.comp (hC i j)
  let hρ : IsSmoothFiniteRepresentation (I := I) hV ρ :=
    isSmoothFiniteRepresentation_matrixExteriorTensor B k hV hB
  have hlevel : HasRepresentationLevelAtMost hV ρ hρ rootTangents[γ,h₀] 2 := by
    apply hasRepresentationLevelAtMost_matrixExteriorTensor_of_weights B k hV hρ γ hγ h₀
    intro a
    have h := typeCCompactRootRotation_exteriorWeights k (p a) (q a) (hpq a)
      (γ a) (c a) (hc a) (hExp a)
    cases positive
    · exact h
    · exact conjugateRotation_exteriorWeights k (γ a) h
  let m := symplecticEvenHighestWeight (n := n) positive k
  let S := endCoordinates positive hk
  let v := b[k] (S, S)
  let d := matrixDifferential e hV ρ hρ
  have hv : v ≠ 0 := b[k].ne_zero _
  have hm (i : J) : squarePhaseWeight positive i (S, S) = m i := by
    have hi := mem_endCoordinates positive hk i
    cases positive <;> simp [S, m, squarePhaseWeight, symplecticEvenHighestWeight, hi] <;>
      split_ifs <;> norm_num
  have hD (i : J) : d E[i,i] v = (m i : ℂ) • v := by
    rw [show d E[i,i] v = (squarePhaseWeight positive i (S,S) : ℂ) • v from
      squareDiagonal_eigenbasis e he hβ positive k hV hρ i (S,S), hm]
  have hU (i j : J) (hij : i < j) : d E[i,j] v = 0 := by
    by_contra hv'
    let w := m + Pi.single i (1 : ℤ) - Pi.single j (1 : ℤ)
    let : LieRingModule L V[k] := LieRingModule.compLieHom _ d
    let : LieModule ℂ L V[k] := LieModule.compLieHom _ d
    have hw (l : J) : d E[l,l] (d E[i,j] v) = (w l : ℂ) • d E[i,j] v :=
      matrixSingle_lie_of_diagonalWeight m v hD i j l
    obtain ⟨S₁, h₁⟩ := squareWeight_eq_coordinate_of_eigenvector e he hβ positive k hV hρ
      i (d E[i,j] v) hv' (w i) (hw i)
    obtain ⟨S₂, h₂⟩ := squareWeight_eq_coordinate_of_eigenvector e he hβ positive k hV hρ
      j (d E[i,j] v) hv' (w j) (hw j)
    have hb₁ := squarePhaseWeight_bounds positive i S₁
    have hb₂ := squarePhaseWeight_bounds positive j S₂
    rw [← h₁] at hb₁
    rw [← h₂] at hb₂
    have hwi : w i = m i + 1 := by simp [w, hij.ne, hij.ne']
    have hwj : w j = m j - 1 := by simp [w, hij.ne, hij.ne']
    rw [hwi] at hb₁
    rw [hwj] at hb₂
    have hmij := evenHighestWeight_antitone positive k hij.le
    cases positive <;>
      simp only [m, symplecticEvenHighestWeight, Bool.false_eq_true, ↓reduceIte] at * <;>
      split_ifs at hb₁ hb₂ hmij <;> omega
  have hM : v ∈ Representation.invariants
      (ρ.comp (Subgroup.inclusion (inf_le_right : M ≤ K))) := by
    intro g
    let g₀ : K := ⟨g.val, g.property.2⟩
    have hg : C g₀ ∈ Set.range (fun d : J → ℤˣ ↦ diagonal (fun i ↦ ((d i : ℤ) : ℂ))) := by
      rw [← symplecticOrthogonalComplexMatrix_diagonal_range]
      exact ⟨g₀, g.property.1, rfl⟩
    obtain ⟨a, ha⟩ := hg
    have hBg : B g₀ = C g₀ := by
      cases positive
      · rfl
      · change (C g₀).map (starRingEnd ℂ) = C g₀
        rw [← ha]
        ext i j
        by_cases hij : i = j <;> simp [Matrix.diagonal_apply, hij]
    change TensorProduct.map (exteriorPower.map k (B g₀).toLin')
      (exteriorPower.map k (B g₀).toLin') v = v
    rw [hBg]
    exact (symplecticCompactExteriorTensor_fixed_diagonal_iff k v).mpr
      (by
        rw [exteriorTensorDiagonalSubspace, Submodule.mem_iInf]
        intro a
        have hne : a.val ≠ (S, S) := fun h ↦ a.property (by rw [h])
        change b[k].coord a.val (b[k] (S, S)) = 0
        rw [Basis.coord_apply, Basis.repr_self, Finsupp.single_eq_of_ne hne])
      g₀ g.property.1
  let w := typeCCompactWeylEquiv (ι := J)
  have ht : Representation.IsIrreducible T[k] :=
    (irreducible_comp_surjective_iff w.toMonoidHom w.surjective _).mpr
      (signedSubsetRepresentation_irreducible k (by simpa using hk))
  exact exists_petite_of_highestWeight_and_sphericalMultiplicity rootTangents[γ,h₀] e ρ hV hρ hlevel
    T[k] ht (squareSphericalEquiv positive k) m v hD hU
    (fun U hvU ↦ ⟨v, hvU, hv, hM⟩)

local notation "qW" => SemidirectProduct.rightHom.comp
  (typeCCompactWeylEquiv (ι := J)).toMonoidHom
local notation "T₂[" k "]" => (twoRowDeletionKernel (ι := J) k).toRepresentation.comp qW

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3500000 in
/-- The positive-degree balanced row is realized in the kernel of mixed
exterior contraction. Its full spherical multiplicity is the inflated
two-row representation. -/
theorem exists_symplecticBalanced_petite_with_twoRow
    (e : (ℂ ⊗[ℝ] 𝔨) ≃ₗ⁅ℂ⁆ L)
    (he : ∀ i : J, e (Complex.I ⊗ₜ[ℝ] Z i) = Matrix.single i i 1)
    (hEntry : ∀ i j, ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun g : K ↦ g.val.val i j))
    (hβ : ∀ i, ContMDiff 𝓘(ℝ, ℝ) I ∞ (β i))
    {η : Type*} (γ : η → ℝ → K) (hγ : ∀ a, ContMDiff 𝓘(ℝ, ℝ) I ∞ (γ a))
    (h₀ : ∀ a, γ a 0 = 1)
    (p q : η → J ⊕ J) (hpq : ∀ a, p a ≠ q a) (c : η → ℝ) (hc : ∀ a, c a ≠ 0)
    (hExp : ∀ a t, (γ a t).val.val = NormedSpace.exp (t •
      (c a • symplecticMatrixRootVector (p a) (q a) -
        (c a)⁻¹ • symplecticMatrixRootVector (q a) (p a))))
    (k : ℕ) (hk : 2 * (k + 1) ≤ n) :
    ∃ (τ : FDRep ℂ K)
      (hτ : IsSmoothFiniteRepresentation (I := I) inferInstance τ.ρ)
      (hirr : Representation.IsIrreducible τ.ρ),
      HasSymplecticCompactHighestWeight (I := I) e τ hτ (symplecticBalancedHighestWeight (k + 1)) ∧
      compactTypeMk τ hτ hirr ∈ petiteCompactTypes A K (IK := I) rootTangents[γ,h₀] δ ∧
      Nonempty ((F[τ.ρ]).Equiv T₂[k]) := by
  classical
  let m := symplecticBalancedHighestWeight (n := n) (k + 1)
  have hj : k + 1 ≤ n := by omega
  let P := (endCoordinates true hj).val
  let Q := (endCoordinates false hj).val
  have hP (i : J) : i ∈ P ↔ i.val < k + 1 := mem_endCoordinates true hj i
  have hQ (i : J) : i ∈ Q ↔ n - (k + 1) ≤ i.val := mem_endCoordinates false hj i
  have hPQ (i : J) (hi : i ∈ P) (j : J) (hj' : j ∈ Q) : i < j := by
    have hi' := (hP i).mp hi
    have hj'' := (hQ j).mp hj'
    change i.val < j.val
    omega
  have hm (i : J) : m i = (if i ∈ P then 1 else 0) - (if i ∈ Q then 1 else 0) := by
    simp [m, symplecticBalancedHighestWeight, hP, hQ]
  have hpos : Finset.univ.filter (fun i : J ↦ m i = 1) = P := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hm]
    by_cases hi : i ∈ P
    · have hn : i ∉ Q := fun h ↦ (lt_irrefl i) (hPQ i hi i h)
      simp [hi, hn]
    · by_cases hn : i ∈ Q <;> norm_num [hi, hn]
  have hneg : Finset.univ.filter (fun i : J ↦ m i = -1) = Q := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hm]
    by_cases hn : i ∈ Q
    · have hi : i ∉ P := fun h ↦ (lt_irrefl i) (hPQ i h i hn)
      simp [hi, hn]
    · by_cases hi : i ∈ P <;> norm_num [hi, hn]
  have hcardP : P.card = k + 1 := (endCoordinates true hj).property
  have hcardQ : Q.card = k + 1 := (endCoordinates false hj).property
  have hm_bound (i : J) : m i = -1 ∨ m i = 0 ∨ m i = 1 := by
    rw [hm]
    split_ifs <;> norm_num
  have hm_dom : Antitone m := by
    intro i j h
    have h' : i.val ≤ j.val := h
    dsimp [m, symplecticBalancedHighestWeight]
    split_ifs <;> omega
  let ρ := symplecticCompactMixedExteriorTensorRepresentation (ι := J) (k + 1)
  let V := V[k + 1]
  letI hV : Module.Finite ℂ V := Module.Finite.of_basis b[k + 1]
  obtain ⟨hρ, hl⟩ := exists_smooth_level_two_symplecticCompactMixedExteriorTensor (k + 1)
    hV hEntry γ hγ h₀ (fun a ↦
      typeCCompactRootRotation_exteriorWeights (k + 1) (p a) (q a) (hpq a)
        (γ a) (c a) (hc a) (hExp a))
  let d := matrixDifferential e hV ρ hρ
  have hdiag (i : J) (x : V) : d E[i,i] x = Complex.I •
      finiteRepresentationDifferential hV ρ hρ (Z i) x :=
    matrixDifferential_diagonal e he hV ρ hρ i x
  obtain ⟨v, hv, hvker, hvD, hvU⟩ :=
    exists_typeC_mixedExterior_highestWeight_basis k hV hρ hβ d hdiag m hm_bound hm_dom
      (hpos.symm ▸ hcardP) (hneg.symm ▸ hcardQ)
  let B := (typeC_mixedExteriorTensorContraction (ι := J) k).ker
  let τ := B.toRepresentation
  let j : Representation.IntertwiningMap τ ρ :=
    ⟨B.toSubmodule.subtype, fun _ ↦ LinearMap.ext fun _ ↦ rfl⟩
  have hj' : Function.Injective j := Subtype.val_injective
  let hB : Module.Finite ℂ B.toSubmodule := Module.Finite.of_injective j.toLinearMap hj'
  let hτ := isSmoothFiniteRepresentation_of_injective_intertwining hV hB ρ τ hρ
    j.toLinearMap hj' (j.isIntertwining τ ρ)
  have hlτ := hl.of_injective_intertwining j hj' (hW := hB) (hτ := hτ)
  let dτ := matrixDifferential e hB τ hτ
  have hnat (X : L) (x : B.toSubmodule) : j (dτ X x) = d X (j x) :=
    complexifiedFiniteRepresentationDifferential_natural_of_intertwining hV hB ρ τ hρ hτ
      j.toLinearMap (j.isIntertwining τ ρ) (e.symm X) x
  let w : B.toSubmodule := ⟨v, hvker⟩
  have hw : w ≠ 0 := fun h ↦ hv (congrArg Subtype.val h)
  have hwD (i : J) : dτ E[i,i] w = (m i : ℂ) • w := by
    apply hj'
    rw [hnat, map_smul]
    exact hvD i
  have hwU (i j' : J) (hij : i < j') : dτ E[i,j'] w = 0 := by
    apply hj'
    rw [hnat, map_zero]
    exact hvU i j' hij
  have hq : Function.Surjective qW :=
    SemidirectProduct.rightHom_surjective.comp (typeCCompactWeylEquiv (ι := J)).surjective
  have ht : Representation.IsIrreducible T₂[k] :=
    (irreducible_comp_surjective_iff qW hq _).mpr (twoRowDeletionKernel_irreducible
      (by simpa using hk))
  refine exists_petite_of_highestWeight_and_sphericalMultiplicity rootTangents[γ,h₀] e τ hB hτ hlτ
    T₂[k] ht (typeCCompactMixedContractionKernelSphericalEquiv k) m w hwD hwU ?_
  let : LieRingModule L B.toSubmodule := LieRingModule.compLieHom _ dτ
  let : LieModule ℂ L B.toSubmodule := LieModule.compLieHom _ dτ
  change ∀ U : LieSubmodule ℂ L B.toSubmodule, w ∈ U →
    ∃ u ∈ U, u ≠ 0 ∧ u ∈ Representation.invariants
      (τ.comp (Subgroup.inclusion (inf_le_right : M ≤ K)))
  intro U hwU'
  obtain ⟨u, huU, hu, hD⟩ := exists_zeroWeight_in_submodule_of_balanced_highestWeight P Q
    (Finset.equivOfCardEq (hcardP.trans hcardQ.symm)) hPQ U w hw hwU'
    (fun i ↦ by rw [← hm]; exact hwD i) hwU
  refine ⟨u, huU, hu, typeC_cartanFixed_of_zeroPhaseWeight hB τ hτ hβ u (fun i ↦ ?_)⟩
  have hi : dτ E[i,i] u = 0 := hD i
  rw [matrixDifferential_diagonal e he, imaginaryFiniteRepresentationDifferential_apply] at hi
  exact (smul_eq_zero.mp hi).resolve_left Complex.I_ne_zero

private def signedSubsetZeroEquiv :
    Representation.Equiv (T[0] : Representation ℂ W (powersetCard J 0 → ℂ))
      (Representation.trivial ℂ W ℂ) := by
  let S : powersetCard J 0 := ⟨∅, Finset.card_empty⟩
  have hS (T : powersetCard J 0) : T = S :=
    Subtype.ext (Finset.card_eq_zero.mp T.property)
  let e : (powersetCard J 0 → ℂ) ≃ₗ[ℂ] ℂ :=
    { toFun := fun f ↦ f S
      invFun := fun x _ ↦ x
      left_inv := fun f ↦ funext fun T ↦ congrArg f (hS T).symm
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  apply Representation.Equiv.mk e
  intro w
  apply LinearMap.ext
  intro f
  let g := typeCCompactWeylEquiv (ι := J) w
  change subsetSign g.left S.val * f ((subsetPermutation 0 g.right).symm S) = f S
  rw [hS ((subsetPermutation 0 g.right).symm S)]
  simp [S, subsetSign]

/-- The degree-zero row gives the trivial compact type and the trivial
representation of the Weyl group. -/
theorem exists_symplecticZero_petite_with_trivialWeyl
    (e : (ℂ ⊗[ℝ] 𝔨) ≃ₗ⁅ℂ⁆ L)
    (he : ∀ i : J, e (Complex.I ⊗ₜ[ℝ] Z i) = Matrix.single i i 1)
    (hEntry : ∀ i j, ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun g : K ↦ g.val.val i j))
    (hβ : ∀ i, ContMDiff 𝓘(ℝ, ℝ) I ∞ (β i))
    {η : Type*} (γ : η → ℝ → K) (hγ : ∀ a, ContMDiff 𝓘(ℝ, ℝ) I ∞ (γ a))
    (h₀ : ∀ a, γ a 0 = 1)
    (p q : η → J ⊕ J) (hpq : ∀ a, p a ≠ q a) (c : η → ℝ) (hc : ∀ a, c a ≠ 0)
    (hExp : ∀ a t, (γ a t).val.val = NormedSpace.exp (t •
      (c a • symplecticMatrixRootVector (p a) (q a) -
        (c a)⁻¹ • symplecticMatrixRootVector (q a) (p a)))) :
    ∃ (τ : FDRep ℂ K)
      (hτ : IsSmoothFiniteRepresentation (I := I) inferInstance τ.ρ)
      (hirr : Representation.IsIrreducible τ.ρ),
      HasSymplecticCompactHighestWeight (I := I) e τ hτ (symplecticBalancedHighestWeight 0) ∧
      compactTypeMk τ hτ hirr ∈ petiteCompactTypes A K (IK := I) rootTangents[γ,h₀] δ ∧
      Nonempty ((F[τ.ρ]).Equiv (Representation.trivial ℂ W ℂ)) := by
  obtain ⟨τ, hτ, hi, hm, hp, ⟨f⟩⟩ := exists_symplecticEven_petite_with_signedSubset
    e he hEntry hβ γ hγ h₀ p q hpq c hc hExp true 0 (Nat.zero_le n)
  have h : symplecticEvenHighestWeight (n := n) true 0 = symplecticBalancedHighestWeight 0 := by
    funext i
    simp [symplecticEvenHighestWeight, symplecticBalancedHighestWeight, i.isLt.not_ge]
  exact ⟨τ, hτ, hi, h ▸ hm, hp, ⟨f.trans signedSubsetZeroEquiv⟩⟩

/-- A row specifies a highest weight, a petite compact type containing the
trivial character of $M$, and an equivalence of the entire multiplicity
representation with the indicated Weyl module. -/
def IsSymplecticPetiteTableEntry {X : Type} [AddCommGroup X] [Module ℂ X]
    (e : (ℂ ⊗[ℝ] 𝔨) ≃ₗ⁅ℂ⁆ L) {η : Type*} (rootTangents : η → 𝔨) (m : J → ℤ) (t : Representation ℂ W X) : Prop :=
  ∃ (τ : FDRep ℂ K)
    (hτ : IsSmoothFiniteRepresentation (I := I) inferInstance τ.ρ)
    (hi : Representation.IsIrreducible τ.ρ),
    HasSymplecticCompactHighestWeight (I := I) e τ hτ m ∧
    compactTypeMk τ hτ hi ∈ petiteCompactTypes A K (IK := I) rootTangents δ ∧
    Nonempty ((F[τ.ρ]).Equiv t)

/-- The weight of a compact type in the table is one of the two signed
weights in degree at most $n$ or the balanced weight in degree at most $n/2$. -/
def IsSymplecticRelevantWeight (m : J → ℤ) : Prop :=
  (∃ (positive : Bool) (k : ℕ), k ≤ n ∧ m = symplecticEvenHighestWeight positive k) ∨
  (∃ k, 2 * k ≤ n ∧ m = symplecticBalancedHighestWeight k)

/-- Nonnegativity on the family in Lemma 12.4 means nonnegativity
on each of its compact isotypic subspaces. The isotypic subspace of
$\tau$ is the sum of the images of all compact intertwiners from $\tau$. -/
def IsNonnegativeOnSymplecticPetiteFamily {V : Type*} [AddCommGroup V] [Module ℂ V]
    (e : (ℂ ⊗[ℝ] 𝔨) ≃ₗ⁅ℂ⁆ L) (ρ : Representation ℂ K V) (B : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) : Prop :=
  ∀ (τ : FDRep ℂ K) (hτ : IsSmoothFiniteRepresentation (I := I) inferInstance τ.ρ),
    Representation.IsIrreducible τ.ρ →
    (∃ m, IsSymplecticRelevantWeight m ∧ HasSymplecticCompactHighestWeight (I := I) e τ hτ m) →
    ∀ v ∈ (⨆ j : Representation.IntertwiningMap τ.ρ ρ, j.toLinearMap.range), 0 ≤ (B v v).re

set_option backward.isDefEq.respectTransparency false in
/-- ABPTV Lemma 12.4 for the linear split symplectic group. The signed
rows have Weyl modules indexed by $((n-k),(k))$. The balanced rows have
inflated two-row modules indexed by $(n-k,k)$, including the trivial
module in degree zero. Detection uses the admitted Theorem 13.23 on the
full spherical petite family. Its comparison with the displayed family
is a separate prerequisite, not an additional detection assumption.

Blueprint: unitary_shimura.type_c_symplectic_petite_table
-/
theorem symplectic_petite_table_and_spherical_detection
    (e : (ℂ ⊗[ℝ] 𝔨) ≃ₗ⁅ℂ⁆ L)
    (he : ∀ i : J, e (Complex.I ⊗ₜ[ℝ] Z i) = Matrix.single i i 1)
    (hEntry : ∀ i j, ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun g : K ↦ g.val.val i j))
    (hβ : ∀ i, ContMDiff 𝓘(ℝ, ℝ) I ∞ (β i))
    {η : Type*} (γ : η → ℝ → K) (hγ : ∀ a, ContMDiff 𝓘(ℝ, ℝ) I ∞ (γ a))
    (h₀ : ∀ a, γ a 0 = 1)
    (p q : η → J ⊕ J) (hpq : ∀ a, p a ≠ q a) (c : η → ℝ) (hc : ∀ a, c a ≠ 0)
    (hExp : ∀ a t, (γ a t).val.val = NormedSpace.exp (t •
      (c a • symplecticMatrixRootVector (p a) (q a) -
        (c a)⁻¹ • symplecticMatrixRootVector (q a) (p a))))
    {L₀ V : Type*} [LieRing L₀] [LieAlgebra ℝ L₀] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ K V) (σ : L₀ →ₗ⁅ℝ⁆ Module.End ℂ V)
    (hρ : IsSmoothLocallyFinite (I := I) ρ)
    (hirr : ∀ S : Submodule ℂ V, (∀ k v, v ∈ S → ρ k v ∈ S) →
      (∀ X v, v ∈ S → σ X v ∈ S) → S = ⊥ ∨ S = ⊤)
    (hsph : Module.finrank ℂ ρ.invariants = 1) (v : ρ.invariants) (hv : v ≠ 0)
    (B : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) (hB : IsInvariantHermitianForm ρ σ B)
    (hpos : 0 < (B (v : V) (v : V)).re)
    (P : Set (FDRep ℂ K))
    (_hP : ∀ τ, τ ∈ P ↔ ∃ hτ hi,
      compactTypeMk τ hτ hi ∈ petiteCompactTypes A K (IK := I) rootTangents[γ,h₀] δ)
    (h13_23 : IsNonnegativeOnCompactFamily P ρ B → IsUnitarizable ρ σ)
    (hcomparison : IsNonnegativeOnSymplecticPetiteFamily (I := I) e ρ B →
      IsNonnegativeOnCompactFamily P ρ B) :
    (∀ positive k, k ≤ n →
      IsSymplecticPetiteTableEntry (I := I) e rootTangents[γ,h₀] (symplecticEvenHighestWeight positive k) T[k]) ∧
    (∀ k, 2 * (k + 1) ≤ n →
      IsSymplecticPetiteTableEntry (I := I) e rootTangents[γ,h₀] (symplecticBalancedHighestWeight (k + 1)) T₂[k]) ∧
    IsSymplecticPetiteTableEntry (I := I) e rootTangents[γ,h₀] (symplecticBalancedHighestWeight 0)
      (Representation.trivial ℂ W ℂ) ∧
    (IsUnitarizable ρ σ ↔ IsNonnegativeOnSymplecticPetiteFamily (I := I) e ρ B) := by
  refine ⟨exists_symplecticEven_petite_with_signedSubset e he hEntry hβ γ hγ h₀ p q hpq c hc hExp,
    exists_symplecticBalanced_petite_with_twoRow e he hEntry hβ γ hγ h₀ p q hpq c hc hExp,
    exists_symplecticZero_petite_with_trivialWeyl e he hEntry hβ γ hγ h₀ p q hpq c hc hExp, ?_⟩
  refine ⟨?_, fun h ↦ h13_23 (hcomparison h)⟩
  intro hunit τ hτ hi hm x hx
  by_cases hx₀ : x = 0
  · simp [hx₀]
  · let : IsTopologicalGroup ↥K := topologicalGroup_of_lieGroup (I := I) (n := ∞)
    exact (sphericalHermitianForm_pos_def_of_isUnitarizable ρ σ hρ hirr hsph v hv B hB hpos
      hunit x hx₀).le

end CompactTypes

end Langlands.RealCoveringGroups
