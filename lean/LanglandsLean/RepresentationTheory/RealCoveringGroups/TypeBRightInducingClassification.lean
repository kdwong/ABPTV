import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBRightCartanCliffordSpan
import LanglandsLean.RepresentationTheory.RealCoveringGroups.NegativeCoordinateCliffordRealizations
import LanglandsLean.RepresentationTheory.HarishChandra.Modules.FiniteSpanningAlgebraClassification
import LanglandsLean.RepresentationTheory.RealCoveringGroups.FiniteCoveringSubgroups

/-! The spin and half-spin classification of all genuine right Cartan types. -/

noncomputable section

namespace Langlands.RealCoveringGroups

section

open CliffordAlgebra Matrix Module RealCoveringGroup Representation
open Langlands.ClassicalAndExceptionalGroups

set_option quotPrecheck false

variable {J L X : Type*} [Fintype J] [LinearOrder J] [Group L]
  [AddCommGroup X] [Module ℂ X] [Module ℝ X] [IsScalarTower ℝ ℂ X]

local notation "w" => fun _ : J ↦ (-1 : ℝ)
local notation "Qᵣ" => QuadraticMap.weightedSumSquares ℝ w
local notation "Q꜀" => QuadraticMap.weightedSumSquares ℂ (fun j ↦ (w j : ℂ))
local notation "b꜀" => Pi.basisFun ℂ J
local notation "D" => (diagonalSignsToSpecialOrthogonal (ι := J)).range

variable (C : AlgebraicDoubleCover (Matrix.specialOrthogonalGroup J ℝ) L)
  (e : L ≃* spinGroup (QuadraticMap.weightedSumSquares ℝ (fun _ : J ↦ (-1 : ℝ))))
  (hz : (e C.z : CliffordAlgebra
    (QuadraticMap.weightedSumSquares ℝ (fun _ : J ↦ (-1 : ℝ)))) = -1)
  (hp : ∀ g, (C.proj g).val = LinearMap.toMatrixAlgEquiv'
    (spinVectorAction (QuadraticMap.weightedSumSquares ℝ (fun _ : J ↦ (-1 : ℝ)))
      (e g) : Module.End ℝ (J → ℝ)))

local notation "Γ" => C.preimage D

include hz hp in
/-- Every genuine representation of the right covering Cartan is the
restriction of a unique complex even Clifford action. -/
theorem existsUnique_typeBRightCartan_complexCliffordAction
    (hComplex : ∀ i j, i ≠ j → (Q꜀).IsOrtho (b꜀ i) (b꜀ j))
    (δ : Representation ℂ Γ X) (hg : (preimageCover C D).IsGenuine δ) :
    ∃! F : CliffordAlgebra.even Q꜀ →ₐ[ℂ] Module.End ℂ X,
      ∀ g : Γ, F (typeBRightComplexCliffordHom e g.val) = δ g := by
  obtain ⟨R, hR, _⟩ :=
    existsUnique_spinCartanCliffordAction (-1) C e hz hp (Or.inr rfl) δ hg
  obtain ⟨F, hF, _⟩ :=
    existsUnique_complexEvenCliffordAction_of_coordinateAction (X := X) w
      (typeDCliffordCoordinate_ortho (-1)) hComplex R
  have hext (g : Γ) : F (typeBRightComplexCliffordHom e g.val) = δ g := by
    change F (complexifyCoordinateEvenClifford w
      ⟨e g.val, spinGroup.mem_even (e g.val).property⟩) = δ g
    exact (hF _).trans (hR g)
  refine ⟨F, hext, fun T hT ↦ ?_⟩
  have hlin : T.toLinearMap = F.toLinearMap :=
    LinearMap.ext_on_range (span_typeBRightCartan_complexClifford_eq_top C e hp hComplex)
      (fun g ↦ (hT g).trans (hext g).symm)
  exact AlgHom.ext (fun x ↦ DFunLike.congr_fun hlin x)

end

section
open Module Representation

/-- If a finite subgroup spans an algebra identified with all endomorphisms
of a nonzero complex vector space, every algebra action irreducible on
that subgroup gives the same full group representation. -/
theorem nonempty_equiv_of_finite_spanning_fullEnd_action
    {A G H M V : Type*} [Ring A] [Algebra ℂ A] [Group G] [Group H] [Finite H]
    [AddCommGroup M] [Module ℂ M] [AddCommGroup V] [Module ℂ V] [Nontrivial V]
    (j : H →* G) (a : G →* A)
    (ha : Submodule.span ℂ (Set.range (a.comp j)) = ⊤)
    (F : A →ₐ[ℂ] Module.End ℂ M) (E : A ≃ₐ[ℂ] Module.End ℂ V)
    [IsIrreducible ((F.toMonoidHom.comp a).comp j)] :
    Nonempty (Representation.Equiv (F.toMonoidHom.comp a)
      (E.toAlgHom.toMonoidHom.comp a)) := by
  classical
  letI : Fintype H := Fintype.ofFinite H
  letI : NeZero (Nat.card H : ℂ) := ⟨by
    rw [Nat.card_eq_fintype_card]
    exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero⟩
  letI : Module A M := Module.compHom M F.toRingHom
  letI : IsScalarTower ℂ A M := ⟨fun c x v ↦ by
    change F (c • x) v = c • F x v
    rw [map_smul, LinearMap.smul_apply]⟩
  letI : Module A V := Module.compHom V E.toRingHom
  letI : IsScalarTower ℂ A V := ⟨fun c x v ↦ by
    change E (c • x) v = c • E x v
    rw [map_smul, LinearMap.smul_apply]⟩
  letI : FaithfulSMul A V := ⟨fun {x y} h ↦ E.injective (LinearMap.ext h)⟩
  let ρ : Representation ℂ G M := F.toMonoidHom.comp a
  let σ : Representation ℂ G V := E.toAlgHom.toMonoidHom.comp a
  letI : IsIrreducible (σ.comp j) :=
    irreducible_of_spanning_algebraAction (a.comp j) E.toAlgHom ha E.surjective
  obtain ⟨u, hu⟩ := exists_representationEquiv_of_finite_spanning_algebra
    (V := V) (W := fun _ : Unit ↦ V) j a ha ρ (fun _ ↦ σ)
    (fun _ _ ↦ rfl) (fun _ _ _ ↦ rfl) (fun _ ↦ LinearMap.id)
    (fun v hv ↦ hv ())
  exact hu
end

section
open CliffordAlgebra Matrix Module RealCoveringGroup Representation
open Langlands.ClassicalAndExceptionalGroups
set_option quotPrecheck false
variable {J L X V : Type*} [Fintype J] [LinearOrder J] [Group L]
  [AddCommGroup X] [Module ℂ X] [Module ℝ X] [IsScalarTower ℝ ℂ X]
  [AddCommGroup V] [Module ℂ V] [Nontrivial V]
local notation "w" => fun _ : J ↦ (-1 : ℝ)
local notation "Q꜀" => QuadraticMap.weightedSumSquares ℂ (fun j ↦ (w j : ℂ))
local notation "b꜀" => Pi.basisFun ℂ J
local notation "D" => (diagonalSignsToSpecialOrthogonal (ι := J)).range
variable (C : AlgebraicDoubleCover (Matrix.specialOrthogonalGroup J ℝ) L)
  (e : L ≃* spinGroup (QuadraticMap.weightedSumSquares ℝ (fun _ : J ↦ (-1 : ℝ))))
  (hz : (e C.z : CliffordAlgebra
    (QuadraticMap.weightedSumSquares ℝ (fun _ : J ↦ (-1 : ℝ)))) = -1)
  (hp : ∀ g, (C.proj g).val = LinearMap.toMatrixAlgEquiv'
    (spinVectorAction (QuadraticMap.weightedSumSquares ℝ (fun _ : J ↦ (-1 : ℝ)))
      (e g) : Module.End ℝ (J → ℝ)))
local notation "Γ" => C.preimage D

include hz hp in
/-- If the explicit even Clifford action is the full spin endomorphism
algebra, every genuine irreducible representation of the actual right
Cartan extends to an equivalent full compact spin representation. -/
theorem typeBRightCartan_equiv_spin_of_evenCliffordEquiv
    (hComplex : ∀ i j, i ≠ j → (Q꜀).IsOrtho (b꜀ i) (b꜀ j))
    (E : CliffordAlgebra.even Q꜀ ≃ₐ[ℂ] Module.End ℂ V)
    (δ : Representation ℂ Γ X) [IsIrreducible δ]
    (hg : (preimageCover C D).IsGenuine δ) :
    ∃ T : CliffordAlgebra.even Q꜀ →ₐ[ℂ] Module.End ℂ X,
      (T.toMonoidHom.comp (typeBRightComplexCliffordHom e)).comp (Γ).subtype = δ ∧
      Nonempty (Representation.Equiv
        (T.toMonoidHom.comp (typeBRightComplexCliffordHom e))
        (E.toAlgHom.toMonoidHom.comp (typeBRightComplexCliffordHom e))) := by
  letI : Finite D :=
    Finite.of_surjective _ (diagonalSignsToSpecialOrthogonal (ι := J)).rangeRestrict_surjective
  letI : Finite C.proj.ker := proj_ker_finite C
  letI : Finite Γ := finite_comap_of_finite_ker C.proj D
  obtain ⟨T, hT, _⟩ :=
    existsUnique_typeBRightCartan_complexCliffordAction C e hz hp hComplex δ hg
  have hrestr :
      (T.toMonoidHom.comp (typeBRightComplexCliffordHom e)).comp (Γ).subtype = δ := by
    apply MonoidHom.ext
    intro g
    exact hT g
  letI : IsIrreducible
      ((T.toMonoidHom.comp (typeBRightComplexCliffordHom e)).comp (Γ).subtype) :=
    hrestr.symm ▸ inferInstance
  refine ⟨T, hrestr, ?_⟩
  exact nonempty_equiv_of_finite_spanning_fullEnd_action (Γ).subtype
    (typeBRightComplexCliffordHom e)
    (span_typeBRightCartan_complexClifford_eq_top C e hp hComplex) T E
end

section
open CliffordAlgebra Matrix Module RealCoveringGroup Representation
open Langlands.ClassicalAndExceptionalGroups
set_option quotPrecheck false
variable {J L X V : Type*} [Fintype J] [LinearOrder J] [Nonempty J] [Group L]
  [AddCommGroup X] [Module ℂ X] [Module ℝ X] [IsScalarTower ℝ ℂ X]
  [AddCommGroup V] [Module ℂ V]
local notation "w" => fun _ : J ↦ (-1 : ℝ)
local notation "Qᵣ" => QuadraticMap.weightedSumSquares ℝ w
local notation "Q꜀" => QuadraticMap.weightedSumSquares ℂ (fun j ↦ (w j : ℂ))
local notation "b꜀" => Pi.basisFun ℂ J
local notation "A" => CliffordAlgebra.even Q꜀
local notation "Ω" => normalizedCoordinateCliffordVolume Q꜀ b꜀
local notation "D" => (diagonalSignsToSpecialOrthogonal (ι := J)).range
variable (C : AlgebraicDoubleCover (Matrix.specialOrthogonalGroup J ℝ) L)
  (e : L ≃* spinGroup (QuadraticMap.weightedSumSquares ℝ (fun _ : J ↦ (-1 : ℝ))))
  (hz : (e C.z : CliffordAlgebra
    (QuadraticMap.weightedSumSquares ℝ (fun _ : J ↦ (-1 : ℝ)))) = -1)
  (hp : ∀ g, (C.proj g).val = LinearMap.toMatrixAlgEquiv'
    (spinVectorAction (QuadraticMap.weightedSumSquares ℝ (fun _ : J ↦ (-1 : ℝ)))
      (e g) : Module.End ℝ (J → ℝ)))
local notation "Γ" => C.preimage D

include hz hp in
/-- In positive even dimension, every genuine irreducible type of the
actual right covering Cartan extends to one of the two full half-spin
representations defined by the normalized volume. -/
theorem typeBRightCartan_equiv_halfSpin_of_cliffordEquiv
    (hComplex : ∀ i j, i ≠ j → (Q꜀).IsOrtho (b꜀ i) (b꜀ j))
    (he : Even (Fintype.card J))
    (F : CliffordAlgebra Q꜀ ≃ₐ[ℂ] Module.End ℂ V) (hΩ : Ω * Ω = 1)
    (δ : Representation ℂ Γ X) [IsIrreducible δ]
    (hg : (preimageCover C D).IsGenuine δ) :
    ∃ T : A →ₐ[ℂ] Module.End ℂ X,
      (T.toMonoidHom.comp (typeBRightComplexCliffordHom e)).comp (Γ).subtype = δ ∧
      ∃ ε : ℂ, ε * ε = 1 ∧ Nonempty (Representation.Equiv
        (T.toMonoidHom.comp (typeBRightComplexCliffordHom e))
        ((evenCliffordVolumeAction Q꜀ b꜀ hComplex F ε).toMonoidHom.comp
          (typeBRightComplexCliffordHom e))) := by
  classical
  letI : Finite D :=
    Finite.of_surjective _ (diagonalSignsToSpecialOrthogonal (ι := J)).rangeRestrict_surjective
  letI : Finite C.proj.ker := proj_ker_finite C
  letI : Finite Γ := finite_comap_of_finite_ker C.proj D
  letI : Fintype Γ := Fintype.ofFinite Γ
  letI : NeZero (Nat.card Γ : ℂ) := ⟨by
    rw [Nat.card_eq_fintype_card]
    exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero⟩
  obtain ⟨T, hT, _⟩ :=
    existsUnique_typeBRightCartan_complexCliffordAction C e hz hp hComplex δ hg
  let a := typeBRightComplexCliffordHom e
  have hrestr : (T.toMonoidHom.comp a).comp (Γ).subtype = δ := by
    apply MonoidHom.ext
    intro g
    exact hT g
  let ρ : Representation ℂ L X := T.toMonoidHom.comp a
  letI : IsIrreducible (ρ.comp (Γ).subtype) := hrestr.symm ▸ inferInstance
  let s (b : Bool) : ℂ := if b then 1 else -1
  have hs (b : Bool) : s b * s b = 1 := by cases b <;> norm_num [s]
  let P : Module.End ℂ V := F Ω
  have hP (v : V) : P (P v) = v := by
    have h : P * P = 1 := by
      rw [← map_mul, hΩ, map_one]
    exact LinearMap.congr_fun h v
  let S (b : Bool) : Submodule ℂ V := P.eigenspace (s b)
  let B (b : Bool) := evenCliffordVolumeAction Q꜀ b꜀ hComplex F (s b)
  let σ (b : Bool) : Representation ℂ L (S b) := (B b).toMonoidHom.comp a
  let F₀ : A →ₐ[ℂ] Module.End ℂ V := F.toAlgHom.comp (CliffordAlgebra.even Q꜀).val
  letI : Module A X := Module.compHom X T.toRingHom
  letI : IsScalarTower ℂ A X := ⟨fun c x v ↦ by
    change T (c • x) v = c • T x v
    rw [map_smul, LinearMap.smul_apply]⟩
  letI : Module A V := Module.compHom V F₀.toRingHom
  letI : FaithfulSMul A V := ⟨fun {x y} h ↦
    Subtype.ext (F.injective (LinearMap.ext h))⟩
  letI (b : Bool) : Module A (S b) := Module.compHom (S b) (B b).toRingHom
  letI (b : Bool) : IsScalarTower ℂ A (S b) := ⟨fun c x v ↦ by
    change B b (c • x) v = c • B b x v
    rw [map_smul, LinearMap.smul_apply]⟩
  letI (b : Bool) : IsIrreducible ((σ b).comp (Γ).subtype) :=
    (typeBRightCartan_explicit_halfSpin C e hp hComplex hz he F hΩ (s b) (hs b)).1
  let pℂ (b : Bool) : V →ₗ[ℂ] S b :=
    ((1 / 2 : ℂ) • (1 + s b • P)).codRestrict _ (fun v ↦ by
      apply Module.End.mem_eigenspace_iff.mpr
      change P ((1 / 2 : ℂ) • (v + s b • P v)) =
        s b • ((1 / 2 : ℂ) • (v + s b • P v))
      have h : s b • (v + s b • P v) = P v + s b • v := by
        rw [smul_add, smul_smul, hs b, one_smul, add_comm]
      simp only [map_smul, map_add, hP]
      rw [smul_comm (s b) (1 / 2 : ℂ), h])
  have hcomm (x : A) (v : V) : P (F x.val v) = F x.val (P v) := by
    have h := (normalizedCoordinateCliffordVolume_commute_even Q꜀ b꜀ hComplex
      x.val x.property).map F
    exact congrArg (fun U : Module.End ℂ V ↦ U v) h.eq
  let p (b : Bool) : V →ₗ[A] S b :=
    { toFun := pℂ b
      map_add' := (pℂ b).map_add
      map_smul' := fun x v ↦ by
        apply Subtype.ext
        change (1 / 2 : ℂ) • (F x.val v + s b • P (F x.val v)) =
          F x.val ((1 / 2 : ℂ) • (v + s b • P v))
        rw [hcomm, map_smul, map_add, map_smul] }
  have hp₀ (v : V) (hv : ∀ b, p b v = 0) : v = 0 := by
    have hm : (1 / 2 : ℂ) • (v + (-1 : ℂ) • P v) = 0 :=
      congrArg Subtype.val (hv false)
    have ht : (1 / 2 : ℂ) • (v + (1 : ℂ) • P v) = 0 :=
      congrArg Subtype.val (hv true)
    have hm' := (smul_eq_zero.mp hm).resolve_left (by norm_num)
    have ht' := (smul_eq_zero.mp ht).resolve_left (by norm_num)
    simp only [neg_one_smul, one_smul] at hm' ht'
    have hvP : v = P v := sub_eq_zero.mp (by simpa only [sub_eq_add_neg] using hm')
    rw [← hvP, ← two_smul ℂ v] at ht'
    exact (smul_eq_zero.mp ht').resolve_left (by norm_num)
  obtain ⟨b, hb⟩ := exists_representationEquiv_of_finite_spanning_algebra
    (V := V) (W := fun b : Bool ↦ S b) (Γ).subtype a
    (span_typeBRightCartan_complexClifford_eq_top C e hp hComplex) ρ σ
    (fun _ _ ↦ rfl) (fun _ _ _ ↦ rfl) p hp₀
  exact ⟨T, hrestr, s b, hs b, hb⟩
end
open CliffordAlgebra Matrix Module RealCoveringGroup Representation
open Langlands.ClassicalAndExceptionalGroups
set_option quotPrecheck false
variable {J : Type} {L X : Type*} [Fintype J] [LinearOrder J] [Group L]
  [AddCommGroup X] [Module ℂ X] [Module ℝ X] [IsScalarTower ℝ ℂ X]
local notation "w" => fun _ : J ↦ (-1 : ℝ)
local notation "Q꜀" => QuadraticMap.weightedSumSquares ℂ (fun j ↦ (w j : ℂ))
local notation "b꜀" => Pi.basisFun ℂ J
local notation "D" => (diagonalSignsToSpecialOrthogonal (ι := J)).range
local notation "S" => ExteriorAlgebra ℂ (Fin (Fintype.card J / 2) → ℂ)

theorem realNegativeOne_complex : ((-1 : ℝ) : ℂ) = (-1 : ℂ) := by norm_num

/-- The explicit spin endomorphism identification for the original negative coordinate form. -/
def typeBRightOddCliffordExteriorEquiv (ho : Odd (Fintype.card J)) :
    CliffordAlgebra.even Q꜀ ≃ₐ[ℂ] Module.End ℂ S := by
  have hQ : Q꜀ = QuadraticMap.weightedSumSquares ℂ (fun _ : J ↦ (-1 : ℂ)) := by
    congr 1
    funext j
    exact realNegativeOne_complex
  rw [hQ]
  exact negativeOddCoordinateEvenCliffordExteriorEquiv (J := J) ho

/-- The explicit full spin endomorphism identification in even dimension. -/
def typeBRightEvenCliffordExteriorEquiv (he : Even (Fintype.card J)) :
    CliffordAlgebra Q꜀ ≃ₐ[ℂ] Module.End ℂ S := by
  have hQ : Q꜀ = QuadraticMap.weightedSumSquares ℂ (fun _ : J ↦ (-1 : ℂ)) := by
    congr 1
    funext j
    exact realNegativeOne_complex
  rw [hQ]
  exact negativeEvenCoordinateCliffordExteriorEquiv (J := J) he

variable (C : AlgebraicDoubleCover (Matrix.specialOrthogonalGroup J ℝ) L)
  (e : L ≃* spinGroup (QuadraticMap.weightedSumSquares ℝ (fun _ : J ↦ (-1 : ℝ))))
  (hz : (e C.z : CliffordAlgebra
    (QuadraticMap.weightedSumSquares ℝ (fun _ : J ↦ (-1 : ℝ)))) = -1)
  (hp : ∀ g, (C.proj g).val = LinearMap.toMatrixAlgEquiv'
    (spinVectorAction (QuadraticMap.weightedSumSquares ℝ (fun _ : J ↦ (-1 : ℝ)))
      (e g) : Module.End ℝ (J → ℝ)))

local notation "Γ" => C.preimage D

include hz hp in
/-- In odd dimension every genuine irreducible right Cartan type is
the restriction of the explicit spin representation. -/
theorem typeBRightCartan_genuine_irreducible_equiv_spin
    (ho : Odd (Fintype.card J)) (δ : Representation ℂ Γ X) [IsIrreducible δ]
    (hg : (preimageCover C D).IsGenuine δ) :
    Nonempty (Representation.Equiv δ
      (((typeBRightOddCliffordExteriorEquiv (J := J) ho).toAlgHom.toMonoidHom.comp
        (typeBRightComplexCliffordHom e)).comp (Γ).subtype)) := by
  have hComplex (i j : J) (hij : i ≠ j) : (Q꜀).IsOrtho (b꜀ i) (b꜀ j) := by
    simpa only [realNegativeOne_complex] using
      negativeComplexCoordinate_ortho i j hij
  obtain ⟨T, hT, ⟨E⟩⟩ := typeBRightCartan_equiv_spin_of_evenCliffordEquiv C e hz hp
    hComplex (typeBRightOddCliffordExteriorEquiv (J := J) ho) δ hg
  rw [← hT]
  exact ⟨Representation.Equiv.mk E.toLinearEquiv
    (fun g ↦ E.toIntertwiningMap.isIntertwining' g.val)⟩

include hz hp in
/-- In positive even dimension every genuine irreducible right Cartan
type is the restriction of one of the two explicit half-spin representations. -/
theorem typeBRightCartan_genuine_irreducible_equiv_halfSpin [Nonempty J]
    (he : Even (Fintype.card J)) (δ : Representation ℂ Γ X) [IsIrreducible δ]
    (hg : (preimageCover C D).IsGenuine δ) :
    ∃ ε : ℂ, ε * ε = 1 ∧ Nonempty (Representation.Equiv δ
      (((evenCliffordVolumeAction Q꜀ b꜀ (by
          intro i j hij
          simpa only [realNegativeOne_complex] using
            negativeComplexCoordinate_ortho i j hij)
          (typeBRightEvenCliffordExteriorEquiv (J := J) he) ε).toMonoidHom.comp
        (typeBRightComplexCliffordHom e)).comp (Γ).subtype)) := by
  have hComplex (i j : J) (hij : i ≠ j) : (Q꜀).IsOrtho (b꜀ i) (b꜀ j) := by
    simpa only [realNegativeOne_complex] using
      negativeComplexCoordinate_ortho i j hij
  have hnorm (i : J) : Q꜀ (b꜀ i) = -1 := by
    simpa only [realNegativeOne_complex] using negativeComplexCoordinate_sq i
  obtain ⟨T, hT, ε, hε, ⟨E⟩⟩ := typeBRightCartan_equiv_halfSpin_of_cliffordEquiv C e hz hp
    hComplex he (typeBRightEvenCliffordExteriorEquiv (J := J) he)
    (normalizedCoordinateCliffordVolume_sq Q꜀ b꜀ hComplex hnorm) δ hg
  refine ⟨ε, hε, ?_⟩
  rw [← hT]
  exact ⟨Representation.Equiv.mk E.toLinearEquiv
    (fun g ↦ E.toIntertwiningMap.isIntertwining' g.val)⟩

end Langlands.RealCoveringGroups
