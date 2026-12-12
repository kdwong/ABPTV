import LanglandsLean.RepresentationTheory.RealCoveringGroups.ThetaParameterComparison
import LanglandsLean.RepresentationTheory.RealCoveringGroups.JointRepresentationClasses
import LanglandsLean.RepresentationTheory.RealCoveringGroups.JointActionGenerators
import LanglandsLean.RepresentationTheory.RealCoveringGroups.InvariantFormEquivalence

/-!
# Theorem 14.2 relative to its explicitly admitted prerequisites

Home entry: `unitary_shimura.theta_unitarity_equivalence`.
The orthogonal and metaplectic families consist of the specified distinguished
isomorphism classes. Their invariance under signed permutations is part of
their parametrization by compact type and infinitesimal character.

Lemma 14.1 and Facts 1 and 2 retain their admitted status. The induction
principle, Li's stable-range and low-rank results, the joint-harmonics
comparison following (14.4), and Przebinda's character correspondence are
also admitted hypotheses, as explicitly authorized by the owner. The
coordinate-bound arguments `h146` and `h148` are prerequisites to be supplied
by Lemmas 14.6 and 14.8; they are not independent admitted facts. This
general theta deduction retains those arguments explicitly.

`hLi_harmonics` is Li's conclusion after joint harmonics has removed the
orthogonal character twist and made the unitary source pseudospherical.
The larger theta relation denotes a nonzero lift, so zero lifts do not
occur in `hstable` or `hPrzebinda`. The same-rank theta map is defined only
on the ranges of the distinguished families.

## Conversion glossary

`ℂ ⊗[ℝ] L` is the usual complexification of the real Lie algebra `L`.
`realLieAction` restricts its action along `X ↦ 1 ⊗ X`.
Real scalar actions on complex representation spaces are restrictions of
scalars. The quotient by joint isomorphism is the existing
`JointRepresentation.IsomorphismClasses`, with the property `True`.
-/

noncomputable section

open scoped TensorProduct

namespace Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing

private local instance thetaUnitaryRealModule (V : Type*) [AddCommGroup V] [Module ℂ V] : Module ℝ V :=
  Module.restrictScalars ℝ ℂ V
private local instance thetaUnitaryScalarTower (V : Type*) [AddCommGroup V] [Module ℂ V] : IsScalarTower ℝ ℂ V :=
  IsScalarTower.restrictScalars ℝ ℂ V

namespace JointRepresentation

variable {K L : Type*} [Group K] [LieRing L] [LieAlgebra ℝ L]

/-- A joint representation of a compact group and a complexified real Lie
algebra is unitarizable when its compact and underlying real Lie actions
admit the invariant positive definite form of `IsUnitarizable`.

Blueprint: unitary_shimura.theta_unitarity_equivalence
-/
def IsUnitarizable (X : JointRepresentation.{0} K (ℂ ⊗[ℝ] L)) : Prop :=
  RealCoveringGroups.IsUnitarizable X.compactAction (realLieAction X.lieAction)

theorem IsIsomorphic.isUnitarizable_iff
    {X Y : JointRepresentation.{0} K (ℂ ⊗[ℝ] L)} (h : X.IsIsomorphic Y) :
    X.IsUnitarizable ↔ Y.IsUnitarizable := by
  obtain ⟨e, hK, hL⟩ := h
  let f : Representation.Equiv X.compactAction Y.compactAction :=
    Representation.Equiv.mk e (fun k ↦ LinearMap.ext (hK k))
  exact isUnitarizable_iff_of_intertwining_equiv f (fun Z v ↦ hL (1 ⊗ₜ[ℝ] Z) v)

/-- An isomorphism class is unitarizable if one, equivalently every,
representative admits an invariant positive definite Hermitian form.

Blueprint: unitary_shimura.theta_unitarity_equivalence
-/
def IsUnitarizableClass :
    IsomorphismClasses (fun _ : JointRepresentation.{0} K (ℂ ⊗[ℝ] L) ↦ True) → Prop :=
  Quotient.lift (fun X ↦ X.val.IsUnitarizable)
    (fun _ _ h ↦ propext h.isUnitarizable_iff)

end JointRepresentation

section ThetaFamilies

variable (KO KM LO LM : ℕ → Type*)
  [∀ n, Group (KO n)] [∀ n, Group (KM n)]
  [∀ n, LieRing (LO n)] [∀ n, LieAlgebra ℝ (LO n)]
  [∀ n, LieRing (LM n)] [∀ n, LieAlgebra ℝ (LM n)]

local notation "U" => JointRepresentation.IsUnitarizableClass

variable
  (JO : ∀ n, (Fin n → ℂ) → JointRepresentation.IsomorphismClasses
    (fun _ : JointRepresentation.{0} (KO n) (ℂ ⊗[ℝ] LO n) ↦ True))
  (JM : ∀ n, (Fin n → ℂ) → JointRepresentation.IsomorphismClasses
    (fun _ : JointRepresentation.{0} (KM n) (ℂ ⊗[ℝ] LM n) ↦ True))
  (hJM : ∀ n (ν lam : Fin n → ℂ), SignedCoordinateEquivalent ν lam → JM n ν = JM n lam)
  (lowRank : ∀ N, JointRepresentation.IsomorphismClasses
    (fun _ : JointRepresentation.{0} (KO N) (ℂ ⊗[ℝ] LO N) ↦ True) → Prop)
  (thetaLift : ∀ l N, JointRepresentation.IsomorphismClasses
    (fun _ : JointRepresentation.{0} (KM l) (ℂ ⊗[ℝ] LM l) ↦ True) →
    JointRepresentation.IsomorphismClasses
      (fun _ : JointRepresentation.{0} (KO N) (ℂ ⊗[ℝ] LO N) ↦ True) → Prop)
  (h146 : ∀ n (ν : Fin n → ℂ), U (JO n ν) →
    ∀ i, (ν i).im = 0 → |(ν i).re| ≤ (n : ℝ) - 1 / 2)
  (h148 : ∀ l (lam : Fin l → ℂ), U (JM l lam) →
    ∀ i, (lam i).im = 0 → |(lam i).re| ≤ (l : ℝ) - 1 / 2)
  (h1 : ∀ n m (ν : Fin n → ℂ), n ≤ m →
    (U (JO (n + m) (Fin.append ν (rhoCoordinates m))) ↔ U (JO n ν)))
  (h2 : ∀ n m (ν : Fin n → ℂ), n + 2 ≤ m →
    lowRank (n + m) (JO (n + m) (Fin.append ν (rhoCoordinates m))))
  (hinduction : ∀ n m (ν : Fin n → ℂ),
    thetaLift n (n + m) (JM n ν) (JO (n + m) (Fin.append ν (rhoCoordinates m))))
  (hstable : ∀ n m
    (τ : JointRepresentation.IsomorphismClasses
      (fun _ : JointRepresentation.{0} (KM n) (ℂ ⊗[ℝ] LM n) ↦ True))
    (π : JointRepresentation.IsomorphismClasses
      (fun _ : JointRepresentation.{0} (KO (n + m)) (ℂ ⊗[ℝ] LO (n + m)) ↦ True)),
    n ≤ m → thetaLift n (n + m) τ π → U τ → U π)
  (hLi_harmonics : ∀ N (α : Fin N → ℂ),
    lowRank N (JO N α) → U (JO N α) →
    ∃ l, 2 * l ≤ N ∧ ∃ lam : Fin l → ℂ,
      U (JM l lam) ∧ thetaLift l N (JM l lam) (JO N α))
  (hPrzebinda : ∀ l N (lam : Fin l → ℂ) (α : Fin N → ℂ),
    2 * l ≤ N → thetaLift l N (JM l lam) (JO N α) →
    coordinateSquares lam + coordinateSquares (rhoCoordinates (N - l)) = coordinateSquares α)

/- The following two coordinate-bound variants are retained as auxiliary
implications. The corrected deduction from Lemma 14.8 is in
ThetaMetaplecticUnitarity. -/

include hJM h146 h148 h1 h2 hinduction hstable hLi_harmonics hPrzebinda in
/-- The pointwise assertion of Theorem 14.2 for all complex parameters.
All admitted paper facts and external theta theorems remain visible hypotheses.
The distinguished families carry their specified compact types and their
usual signed-permutation parametrization.

-/
theorem theorem142_unitarizable (n : ℕ) (ν : Fin n → ℂ) :
    U (JO n ν) ↔ U (JM n ν) := by
  constructor
  · intro hν
    let m := n + 2
    have hm : n + 2 ≤ m := le_rfl
    have hnm : n ≤ m := by omega
    have hπ := (h1 n m ν hnm).mpr hν
    obtain ⟨l, hl, lam, hlam, hθ⟩ := hLi_harmonics (n + m)
      (Fin.append ν (rhoCoordinates m)) (h2 n m ν hm) hπ
    have hchar := hPrzebinda l (n + m) lam (Fin.append ν (rhoCoordinates m)) hl hθ
    rw [coordinateSquares_append] at hchar
    have hln : l = n := theta_auxiliary_rank_eq hm hl ν lam
      (h146 n ν hν) (h148 l lam hlam) hchar
    subst l
    have hsub : n + m - n = m := by omega
    rw [hsub] at hchar
    have heq : coordinateSquares lam = coordinateSquares ν := add_right_cancel hchar
    have hclass := hJM n lam ν ((coordinateSquares_eq_iff lam ν).mp heq)
    rwa [hclass] at hlam
  · intro hν
    have hnm : n ≤ n + 2 := by omega
    have hπ := hstable n (n + 2) (JM n ν)
      (JO (n + (n + 2)) (Fin.append ν (rhoCoordinates (n + 2)))) hnm
      (hinduction n (n + 2) ν) hν
    exact (h1 n (n + 2) ν hnm).mp hπ

include hJM h146 h148 h1 h2 hinduction hstable hLi_harmonics hPrzebinda in
/-- Theorem 14.2: the same-rank theta map restricts to a bijection of the
unitarizable spherical and specified pseudospherical isomorphism classes.
The identification and injectivity in `h14_1` and `h14_1_inj` are the
admitted same-rank theta comparison and its inverse.

-/
theorem theorem142 (n : ℕ)
    (theta : Set.range (JO n) → Set.range (JM n))
    (h14_1 : ∀ ν, (theta ⟨JO n ν, ⟨ν, rfl⟩⟩).val = JM n ν)
    (h14_1_inj : Function.Injective theta) :
    Set.BijOn theta {π | U π.val} {τ | U τ.val} := by
  have hunit := theorem142_unitarizable KO KM LO LM JO JM hJM lowRank thetaLift
    h146 h148 h1 h2 hinduction hstable hLi_harmonics hPrzebinda n
  refine ⟨?_, h14_1_inj.injOn, ?_⟩
  · rintro ⟨π, ⟨ν, rfl⟩⟩ hπ
    change U (theta ⟨JO n ν, ⟨ν, rfl⟩⟩).val
    rw [h14_1]
    exact (hunit ν).mp hπ
  · rintro ⟨τ, ⟨ν, rfl⟩⟩ hτ
    refine ⟨⟨JO n ν, ⟨ν, rfl⟩⟩, (hunit ν).mpr hτ, ?_⟩
    exact Subtype.ext (h14_1 ν)

end ThetaFamilies

end Langlands.RealCoveringGroups
