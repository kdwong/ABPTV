import LanglandsLean.RepresentationTheory.RealCoveringGroups.ThetaUnitarity
import LanglandsLean.RepresentationTheory.RealCoveringGroups.RealCoordinateNormalization

/-! # Theta unitarity from Lemma 14.8 and a large auxiliary rank

Home entry: `unitary_shimura.theta_unitarity_equivalence`.
The ordered-coordinate bound is the previously proved Lemma 14.8 for the
supplied original distinguished metaplectic family. Signed normalization
proves its absolute real-coordinate consequence. The auxiliary rank may
be chosen above the fixed original parameter, so the orthogonal coordinate
bound is not required. Facts 1–2 and the existing external theta hypotheses
retain their agreed admitted status.

Tensor products are complexifications of real Lie algebras. Real actions
on complex spaces are restrictions of scalars. The isomorphism classes
are the existing joint-representation classes; no new unitarity notion
or new representation family is defined here.
-/

noncomputable section
open scoped TensorProduct
namespace Langlands.RealCoveringGroups
attribute [local instance 100] LieRing.ofAssociativeRing
private local instance thetaMetaplecticRealModule (V : Type*) [AddCommGroup V] [Module ℂ V] : Module ℝ V :=
  Module.restrictScalars ℝ ℂ V
private local instance thetaMetaplecticScalarTower (V : Type*) [AddCommGroup V] [Module ℂ V] : IsScalarTower ℝ ℂ V :=
  IsScalarTower.restrictScalars ℝ ℂ V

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
  (h0b : ∀ l (lam : Fin l → ℂ), U (JM l lam) →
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

include hJM h0b h1 h2 hinduction hstable hLi_harmonics hPrzebinda in
/-- The pointwise theta unitarity equivalence using only the metaplectic
coordinate bound. The auxiliary rank is chosen above the fixed original
parameter. The orthogonal coordinate bound is not a premise.

-/
theorem theorem142_unitarizable_of_metaplectic_bound (n : ℕ) (ν : Fin n → ℂ) :
    U (JO n ν) ↔ U (JM n ν) := by
  constructor
  · intro hν
    obtain ⟨m, hm, hνbound⟩ := exists_auxiliary_rank_real_bound ν
    have hnm : n ≤ m := by omega
    have hπ := (h1 n m ν hnm).mpr hν
    obtain ⟨l, hl, lam, hlam, hθ⟩ := hLi_harmonics (n + m)
      (Fin.append ν (rhoCoordinates m)) (h2 n m ν hm) hπ
    have hchar := hPrzebinda l (n + m) lam (Fin.append ν (rhoCoordinates m)) hl hθ
    rw [coordinateSquares_append] at hchar
    have hln : l = n := theta_auxiliary_rank_eq_of_real_bound hm hl ν lam
      hνbound (h0b l lam hlam) hchar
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

include hJM h0b h1 h2 hinduction hstable hLi_harmonics hPrzebinda in
/-- The same-rank theta bijection using the metaplectic coordinate bound
and an auxiliary rank chosen above each finite parameter.
The identification and injectivity in `h14_1` and `h14_1_inj` are the
admitted same-rank theta comparison and its inverse.

-/
theorem theorem142_of_metaplectic_bound (n : ℕ)
    (theta : Set.range (JO n) → Set.range (JM n))
    (h14_1 : ∀ ν, (theta ⟨JO n ν, ⟨ν, rfl⟩⟩).val = JM n ν)
    (h14_1_inj : Function.Injective theta) :
    Set.BijOn theta {π | U π.val} {τ | U τ.val} := by
  have hunit := theorem142_unitarizable_of_metaplectic_bound KO KM LO LM JO JM hJM lowRank thetaLift
    h0b h1 h2 hinduction hstable hLi_harmonics hPrzebinda n
  refine ⟨?_, h14_1_inj.injOn, ?_⟩
  · rintro ⟨π, ⟨ν, rfl⟩⟩ hπ
    change U (theta ⟨JO n ν, ⟨ν, rfl⟩⟩).val
    rw [h14_1]
    exact (hunit ν).mp hπ
  · rintro ⟨τ, ⟨ν, rfl⟩⟩ hτ
    refine ⟨⟨JO n ν, ⟨ν, rfl⟩⟩, (hunit ν).mpr hτ, ?_⟩
    exact Subtype.ext (h14_1 ν)


variable
  (h148 : ∀ (r s : ℕ) (x : Fin (r + 1) → ℝ) (z : Fin s → ℂ),
    (∀ i : Fin r, x i.succ ≤ x i.castSucc) → 0 ≤ x (Fin.last r) →
    (∀ i, (z i).im ≠ 0) →
    U (JM (r + 1 + s) (Fin.append (fun i ↦ (x i : ℂ)) z)) →
    x 0 ≤ (r + 1 : ℕ) - (1 / 2 : ℝ))

include hJM h148 h1 h2 hinduction hstable hLi_harmonics hPrzebinda in
/-- The pointwise Theorem 14.2 from the ordered-coordinate conclusion of
Lemma 14.8. Signed normalization and the large auxiliary rank comparison
are proved; no orthogonal or absolute real-coordinate bound is assumed.

Blueprint: unitary_shimura.theta_unitarity_equivalence
-/
theorem theorem142_unitarizable_of_lemma148 (n : ℕ) (ν : Fin n → ℂ) :
    U (JO n ν) ↔ U (JM n ν) := by
  have hb := real_coordinate_bound_of_signed_ordered_blocks
    (fun l lam ↦ U (JM l lam))
    (fun l lam eta h hu ↦ by simpa only [hJM l lam eta h] using hu) h148
  exact theorem142_unitarizable_of_metaplectic_bound KO KM LO LM JO JM hJM
    lowRank thetaLift hb h1 h2 hinduction hstable hLi_harmonics hPrzebinda n ν

include hJM h148 h1 h2 hinduction hstable hLi_harmonics hPrzebinda in
/-- The same-rank theta bijection from Lemma 14.8, with the same admitted
theta and infinitesimal-character comparisons as Theorem 14.2.

Blueprint: unitary_shimura.theta_unitarity_equivalence
-/
theorem theorem142_of_lemma148 (n : ℕ)
    (theta : Set.range (JO n) → Set.range (JM n))
    (h14_1 : ∀ ν, (theta ⟨JO n ν, ⟨ν, rfl⟩⟩).val = JM n ν)
    (h14_1_inj : Function.Injective theta) :
    Set.BijOn theta {π | U π.val} {τ | U τ.val} := by
  have hb := real_coordinate_bound_of_signed_ordered_blocks
    (fun l lam ↦ U (JM l lam))
    (fun l lam eta h hu ↦ by simpa only [hJM l lam eta h] using hu) h148
  exact theorem142_of_metaplectic_bound KO KM LO LM JO JM hJM lowRank thetaLift
    hb h1 h2 hinduction hstable hLi_harmonics hPrzebinda n theta h14_1 h14_1_inj

end Langlands.RealCoveringGroups

#print axioms Langlands.RealCoveringGroups.theorem142_unitarizable_of_metaplectic_bound
#print axioms Langlands.RealCoveringGroups.theorem142_of_metaplectic_bound
#print axioms Langlands.RealCoveringGroups.theorem142_unitarizable_of_lemma148
#print axioms Langlands.RealCoveringGroups.theorem142_of_lemma148
