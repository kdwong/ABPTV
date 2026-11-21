import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeCCoordinateReflections
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SignedPetiteConstituents
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeCMetaplecticTableStatement
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeCCompactRootDeterminant

/-! # The Weyl constituents for a fixed metaplectic inducing character -/

noncomputable section

open RootPairing Representation RealCoveringGroup Matrix
open scoped ContDiff Manifold MonoidAlgebra TensorProduct Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

attribute [local instance] LieRing.ofAssociativeRing

variable {n : ℕ} {E V H : Type*} [Group E] [TopologicalSpace E] [T2Space E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] [FiniteDimensional ℝ V]
  [TopologicalSpace H] {I : ModelWithCorners ℝ V H} [I.Boundaryless]

local notation "J" => Fin (n + 1)
local notation "A" => symplecticDiagonalMatrixSubgroup J
local notation "K" => symplecticOrthogonalSubgroup J
variable (D : AlgebraicDoubleCover (Matrix.symplecticGroup (Fin (n + 1)) ℝ) E)
local notation "Ac" => Subgroup.comap D.proj A
local notation "Kc" => Subgroup.comap D.proj K
local notation "M" => (Ac ⊓ Kc)
local notation "iM" => Subgroup.inclusion (inf_le_right : Ac ⊓ Kc ≤ Kc)
local notation "N" => Kc ⊓ Subgroup.normalizer (Ac : Set E)
set_option quotPrecheck false
local notation "W" => ↥N ⧸ Subgroup.subgroupOf Ac N
local notation "u" => (normalizerQuotientComapEquiv D.proj D.surjective A K).trans
  (typeCCompactWeylEquiv (ι := J))

variable [ChartedSpace H ↥(Subgroup.comap D.proj (symplecticOrthogonalSubgroup (Fin (n + 1))))]
  [LieGroup I ∞ ↥(Subgroup.comap D.proj (symplecticOrthogonalSubgroup (Fin (n + 1))))]
  [CompactSpace ↥(Subgroup.comap D.proj (symplecticOrthogonalSubgroup (Fin (n + 1))))]
  [Finite ↥(Subgroup.comap D.proj (symplecticDiagonalMatrixSubgroup (Fin (n + 1))) ⊓
    Subgroup.comap D.proj (symplecticOrthogonalSubgroup (Fin (n + 1))))]
  {R : Type*} (Z : R → GroupLieAlgebra I ↥(Subgroup.comap D.proj
    (symplecticOrthogonalSubgroup (Fin (n + 1)))))

private local instance (X : Type*) [AddCommGroup X] [Module ℂ X] : Module ℝ X :=
  Module.restrictScalars ℝ ℂ X
private local instance (X : Type*) [AddCommGroup X] [Module ℂ X] : IsScalarTower ℝ ℂ X :=
  IsScalarTower.restrictScalars ℝ ℂ X
private local instance : LieGroup I (minSmoothness ℝ 3) Kc :=
  LieGroup.of_le (n := ∞) (by rw [minSmoothness_of_isRCLikeNormedField]; exact ENat.LEInfty.out)

private theorem evenWeight_injective (ε : Bool) {k l : ℕ} (hk : k ≤ n + 1) (hl : l ≤ n + 1)
    (h : symplecticEvenHighestWeight (n := n + 1) ε k = symplecticEvenHighestWeight ε l) : k = l := by
  wlog hkl : k ≤ l generalizing k l
  · exact (this hl hk h.symm (by omega)).symm
  by_contra hne
  cases ε
  · let i : J := ⟨n + 1 - l, by omega⟩
    have hz := congrFun h i
    simp only [symplecticEvenHighestWeight, Bool.false_eq_true, if_false] at hz
    rw [if_neg (by simp only [i]; omega), if_pos (by simp only [i]; omega)] at hz
    norm_num at hz
  · let i : J := ⟨k, by omega⟩
    have hz := congrFun h i
    simp only [symplecticEvenHighestWeight, ite_true] at hz
    rw [if_neg (by simp only [i]; omega), if_pos (by simp only [i]; omega)] at hz
    norm_num at hz

private theorem balancedWeight_injective {k l : ℕ} (hk : 2*k ≤ n+1) (hl : 2*l ≤ n+1)
    (h : symplecticBalancedHighestWeight (n := n + 1) k = symplecticBalancedHighestWeight l) : k = l := by
  wlog hkl : k ≤ l generalizing k l
  · exact (this hl hk h.symm (by omega)).symm
  by_contra hne
  let i : J := ⟨k, by omega⟩
  have hz := congrFun h i
  simp only [symplecticBalancedHighestWeight] at hz
  rw [if_neg (by simp only [i]; omega), if_neg (by simp only [i]; omega),
    if_pos (by simp only [i]; omega), if_neg (by simp only [i]; omega)] at hz
  norm_num at hz

private theorem evenWeight_ne_positiveBalanced (ε : Bool) (k l : ℕ) (hl : 0 < l ∧ 2*l ≤ n+1) :
    symplecticEvenHighestWeight (n := n + 1) ε k ≠ symplecticBalancedHighestWeight l := by
  intro h
  have hz := congrFun h (0 : J)
  have hb : symplecticBalancedHighestWeight l (0 : J) = 1 := by
    change (if 0 < l then (1 : ℤ) else 0) - (if n+1-l ≤ 0 then 1 else 0) = 1
    rw [if_pos hl.1, if_neg (by omega), sub_zero]
  rw [hb] at hz
  cases ε
  · change (if n+1-k ≤ 0 then (-2 : ℤ) else 0) = 1 at hz
    split at hz <;> omega
  · change (if 0 < k then (2 : ℤ) else 0) = 1 at hz
    split at hz <;> omega

variable (χ : Bool → (↥(Subgroup.comap D.proj
  (symplecticOrthogonalSubgroup (Fin (n + 1)))) →* ℂˣ)) (ε : Bool)
local notation "δ" => scalarCharacterTwist ((χ ε).comp iM) (Representation.trivial ℂ ↥M ℂ)
local notation "μ₀" => scalarCharacterTwist (χ ε) (Representation.trivial ℂ Kc ℂ)
local notation "hδ" => (show MonoidHom.comp (μ₀) iM = δ from rfl)
local notation "Fμ" => fun (μ : FDRep ℂ Kc) ↦ compactMultiplicityRepresentation (μ := μ.ρ) hδ

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3500000 in
/-- Lemma 12.5 implies the metaplectic case for either of its inducing
characters under the based coordinate identification. -/
theorem typeC_petiteWeylConstituents_eq_of_metaplecticTable
    {ι X Y : Type*} [Fintype ι] [AddCommGroup X] [Module ℝ X]
    [FiniteDimensional ℝ X] [AddCommGroup Y] [Module ℝ Y]
    (P : RootPairing ι ℝ X Y) [P.IsRootSystem] [P.IsCrystallographic] [P.IsReduced]
    (b : P.Base) (a : b.support ≃ J)
    (ha : ∀ i j, b.cartanMatrix i j = CartanMatrix.C (n + 1) (a i) (a j))
    (q : SignedPermutation J ≃* P.weylGroup)
    (hq : ∀ i : b.support, q (typeBStandardSimpleReflection n (a i)) = weylGroup.ofIdx P i)
    (hG₂ : IsEmpty P.EmbeddedG2)
    (hδi : Representation.IsIrreducible δ)
    (hχ : ∀ ε, χ ε (preimageCover D K).z = -1)
    (e : (ℂ ⊗[ℝ] GroupLieAlgebra I Kc) ≃ₗ⁅ℂ⁆ Matrix J J ℂ)
    (hT : IsTypeCMetaplecticPetiteTable D Z e χ) :
    petiteWeylConstituents Ac Kc Z δ hδ = petiteIrreducibleWeylTypes Ac Kc P b ((u).trans q) := by
  letI := hδi
  obtain ⟨hfwd, hbwd⟩ := hT ε
  apply petiteWeylConstituents_eq_of_signed_multiplicities Z δ hδ u P b
    (t := .C (n+1)) (Or.inr rfl) a ha q hq hG₂
  · rintro μ hs hi hp σ hσ ⟨f, hf⟩
    letI := hi
    letI := hσ
    letI : Nontrivial (Representation.asModule σ.ρ) := IsSimpleModule.nontrivial (MonoidAlgebra ℂ W) (Representation.asModule σ.ρ)
    letI : Nontrivial σ := (Representation.asModuleEquiv σ.ρ).symm.toEquiv.nontrivial
    have ho : Nontrivial (CompactMultiplicity Ac Kc δ μ.ρ) := hf.nontrivial (f := f)
    obtain ⟨j, hj⟩ := (nontrivial_compactMultiplicity_iff_contains Ac Kc).mp ho
    have hg : (preimageCover D K).IsGenuine μ.ρ := by
      let z := (preimageCover D K).z
      let L : IntertwiningMap μ.ρ μ.ρ :=
        ⟨μ.ρ z + 1, fun g ↦ by
          have h : μ.ρ z * μ.ρ g = μ.ρ g * μ.ρ z := by
            rw [← map_mul, ← map_mul, (preimageCover D K).z_central]
          change (μ.ρ z + 1) * μ.ρ g = μ.ρ g * (μ.ρ z + 1)
          rw [add_mul, mul_add, one_mul, mul_one, h]⟩
      have hz (v : ℂ) : μ.ρ z (j v) = -j v := by
        let m : ↥M := ⟨D.z, by change D.proj D.z ∈ A ∧ D.proj D.z ∈ K; simp⟩
        have h := j.isIntertwining δ (μ.ρ.comp iM) m v
        change j ((χ ε z : ℂ) • v) = μ.ρ z (j v) at h
        simpa [z, hχ ε] using h.symm
      have hL : L = 0 := (Representation.IsIrreducible.injective_or_eq_zero L).resolve_left (fun h ↦ by
        have h1 : L (j 1) = L (j 0) := by
          change μ.ρ z (j 1) + j 1 = μ.ρ z (j 0) + j 0
          simp only [hz, neg_add_cancel]
        exact one_ne_zero (hj (h h1)))
      intro v
      exact eq_neg_of_add_eq_zero_left (DFunLike.congr_fun hL v)
    obtain ⟨m, _, hrow⟩ := hfwd μ hs ⟨hi, hg, hp⟩ ho
    rcases hrow with ⟨d, hd, _, ⟨g⟩⟩ | ⟨k, hk, _, ⟨g⟩⟩
    · letI := signedSubsetRepresentation_irreducible (ι := J) d (by simpa using hd)
      letI := (irreducible_comp_surjective_iff (u).toMonoidHom (u).surjective
        (signedSubsetRepresentation (ι := J) d)).mpr inferInstance
      exact Or.inl ⟨d, hd, irreducible_embedding_iff_equiv.mp
        ((embedding_iff_of_equiv g).mp ⟨f, hf⟩)⟩
    · letI := signedTwoRow_irreducible (n := n) (k+1) hk
      letI := (irreducible_comp_surjective_iff (u).toMonoidHom (u).surjective
        (signedTwoRow n (k+1))).mpr inferInstance
      exact Or.inr ⟨k+1, hk, irreducible_embedding_iff_equiv.mp
        ((embedding_iff_of_equiv g).mp ⟨f, hf⟩)⟩
  · intro d hd
    obtain ⟨μ, hs, ⟨hi, _, hp⟩, _, _, hrow⟩ :=
      hbwd (symplecticEvenHighestWeight (!ε) d) (Or.inl ⟨d, hd, rfl⟩)
    rcases hrow with ⟨k, hk, hm, ⟨g⟩⟩ | ⟨k, hk, hm, _⟩
    · cases evenWeight_injective (!ε) hd hk hm
      exact ⟨μ, hs, hi, hp, g.symm.toIntertwiningMap, g.symm.injective⟩
    · exact (evenWeight_ne_positiveBalanced (!ε) d (k+1) ⟨by omega, hk⟩ hm).elim
  · intro k hk
    cases k with
    | zero =>
      obtain ⟨μ, hs, ⟨hi, _, hp⟩, _, _, hrow⟩ :=
        hbwd (symplecticEvenHighestWeight (!ε) 0) (Or.inl ⟨0, by omega, rfl⟩)
      rcases hrow with ⟨d, hd, hm, ⟨g⟩⟩ | ⟨l, hl, hm, _⟩
      · cases evenWeight_injective (!ε) (by omega) hd hm
        let z := signedSubsetZeroEquivTrivial (n := n)
        let z' : Representation.Equiv ((signedTwoRow n 0).comp (u).toMonoidHom)
            ((signedSubsetRepresentation (ι := J) 0).comp (u).toMonoidHom) :=
          Representation.Equiv.mk z.symm.toLinearEquiv (fun w ↦ z.symm.isIntertwining' (u w))
        let f := z'.trans g.symm
        exact ⟨μ, hs, hi, hp, f.toIntertwiningMap, f.injective⟩
      · exact (evenWeight_ne_positiveBalanced (!ε) 0 (l+1) ⟨by omega, hl⟩ hm).elim
    | succ k =>
      obtain ⟨μ, hs, ⟨hi, _, hp⟩, _, _, hrow⟩ :=
        hbwd (symplecticBalancedHighestWeight (k+1)) (Or.inr ⟨k, hk, rfl⟩)
      rcases hrow with ⟨d, hd, hm, _⟩ | ⟨l, hl, hm, ⟨g⟩⟩
      · exact (evenWeight_ne_positiveBalanced (!ε) d (k+1) ⟨by omega, hk⟩ hm.symm).elim
      · have hkl : k = l := by
          have h := balancedWeight_injective hk hl hm
          omega
        subst l
        exact ⟨μ, hs, hi, hp, g.symm.toIntertwiningMap, g.symm.injective⟩

end Langlands.RealCoveringGroups
