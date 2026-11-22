import LanglandsLean.RepresentationTheory.RealCoveringGroups.ThetaMetaplecticUnitarity
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PetitePositivityTransfer

/-! # Corollary 14.12: metaplectic petite unitarity detection

The compact families and normalized Hermitian forms are the original ones.
The orthogonal family is the full spherical petite family of Theorem 13.23;
the metaplectic family is the family used in Theorem 13.24. Their comparison
is proved by `petite_positivity_transfer`, from its explicit original-form,
ordinary-operator, and Weyl-constituent hypotheses. The pointwise theta
unitarity equivalence is proved by `theorem142_unitarizable_of_lemma148`.
Its ordered-coordinate prerequisite is the previously proved Lemma 14.8
for the supplied original distinguished family. Signed normalization and
the larger auxiliary rank are proved, so no orthogonal coordinate bound
is needed. Facts 1–2 and the existing admitted theta hypotheses are retained. Detection on the metaplectic family
is a conclusion. The parameter domain is precisely the common domain of
the supplied original normalized-form and ordinary-operator comparisons.

The tensor products are complexifications of real Lie algebras. Real scalar
actions on complex spaces are restrictions along ℝ → ℂ. Quotients denote
the existing isomorphism classes of the original joint representations.
-/

noncomputable section

open Representation
open scoped TensorProduct Topology

namespace Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing

private local instance metaplecticDetectionRealModule (V : Type*) [AddCommGroup V] [Module ℂ V] : Module ℝ V :=
  Module.restrictScalars ℝ ℂ V
private local instance metaplecticDetectionScalarTower (V : Type*) [AddCommGroup V] [Module ℂ V] : IsScalarTower ℝ ℂ V :=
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
  (h148 : ∀ (r s : ℕ) (x : Fin (r + 1) → ℝ) (z : Fin s → ℂ),
    (∀ i : Fin r, x i.succ ≤ x i.castSucc) → 0 ≤ x (Fin.last r) →
    (∀ i, (z i).im ≠ 0) →
    U (JM (r + 1 + s) (Fin.append (fun i ↦ (x i : ℂ)) z)) →
    x 0 ≤ (r + 1 : ℕ) - (1 / 2 : ℝ))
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


variable {Γ ι X₁ Y₁ X₂ Y₂ VM VO : Type*} [Group Γ] [Finite Γ]
  [AddCommGroup X₁] [Module ℚ X₁] [AddCommGroup Y₁] [Module ℚ Y₁]
  [AddCommGroup X₂] [Module ℚ X₂] [AddCommGroup Y₂] [Module ℚ Y₂]
  [AddCommGroup VM] [Module ℂ VM] [AddCommGroup VO] [Module ℂ VO]
  (n : ℕ) (α : Fin n → ℂ)
  (XM : JointRepresentation.{0} (KM n) (ℂ ⊗[ℝ] LM n))
  (XO : JointRepresentation.{0} (KO n) (ℂ ⊗[ℝ] LO n))
  (hXM : JM n α = Quotient.mk _ ⟨XM, trivial⟩)
  (hXO : JO n α = Quotient.mk _ ⟨XO, trivial⟩)
  (μM : Representation ℂ (KM n) VM) (μO : Representation ℂ (KO n) VO)
  (CM : Set (FDRep ℂ (KM n))) (PO : Set (FDRep ℂ (KO n)))
  (BM : XM.V →ₗ⋆[ℂ] XM.V →ₗ[ℂ] ℂ) (BO : XO.V →ₗ⋆[ℂ] XO.V →ₗ[ℂ] ℂ)
  (hBM : IsNormalizedHermitianForm μM XM.compactAction (realLieAction XM.lieAction) BM)
  (hBO : IsNormalizedHermitianForm μO XO.compactAction (realLieAction XO.lieAction) BO)
  (h13_10 : IsNormalizedHermitianForm μM XM.compactAction (realLieAction XM.lieAction) BM →
    IsUnitarizable XM.compactAction (realLieAction XM.lieAction) →
    IsNonnegativeOnCompactFamily Set.univ XM.compactAction BM)
  (h13_23 : IsNormalizedHermitianForm μO XO.compactAction (realLieAction XO.lieAction) BO →
    IsNonnegativeOnCompactFamily PO XO.compactAction BO →
    IsUnitarizable XO.compactAction (realLieAction XO.lieAction))

variable
    (E : CM → Type) (E' : PO → Type)
    [∀ μ, AddCommGroup (E μ)] [∀ μ, Module ℂ (E μ)] [∀ μ, Module.Finite ℂ (E μ)]
    [∀ μ, AddCommGroup (E' μ)] [∀ μ, Module ℂ (E' μ)] [∀ μ, Module.Finite ℂ (E' μ)]
    (ρ : ∀ μ, Representation ℂ Γ (E μ)) (ρ' : ∀ μ, Representation ℂ Γ (E' μ))
    (c : ∀ μ, InnerProductSpace.Core ℂ (E μ))
    (c' : ∀ μ, InnerProductSpace.Core ℂ (E' μ))
    (T : ∀ μ, (Y₁ →ₗ[ℚ] ℂ) → Module.End ℂ (E μ))
    (T' : ∀ μ, (Y₂ →ₗ[ℚ] ℂ) → Module.End ℂ (E' μ))
    (P : RootPairing ι ℚ X₁ Y₁) (Q : RootPairing ι ℚ X₂ Y₂)
    (s : ι → Γ) (τ : ι → ℚ) (D : Y₂ →ₗ[ℚ] Y₁)
    (hcoroot : ∀ i, D (Q.coroot i) = τ i • P.coroot i)
    (hreflection : ∀ i y, D (Q.coreflection i y) = P.coreflection i (D y))
    (word : List ι) (q : Y₁ →ₗ[ℚ] ℂ)
    (h19 : ∀ μ η, WeylWordRegular P τ word η →
      T μ η = weylWordOperator P (ρ μ) s τ word η)
    (h19' : ∀ μ η, WeylWordRegular Q (fun _ ↦ 1) word η →
      T' μ η = weylWordOperator Q (ρ' μ) s (fun _ ↦ 1) word η)
    (hc : ∀ μ x (l : E μ →ₗ[ℂ] ℂ),
      ContinuousAt (fun t : ℂ ↦ l (T μ (t • q) x)) 1)
    (hc' : ∀ μ x (l : E' μ →ₗ[ℂ] ℂ),
      ContinuousAt (fun t : ℂ ↦ l (T' μ (t • (q.comp D)) x)) 1)
    (h10 : (∀ μ x y, (c μ).inner (T μ q x) y = (c μ).inner x (T μ q y)) ∧
      (IsNonnegativeOnCompactFamily CM XM.compactAction BM ↔
        ∀ μ x, 0 ≤ ((c μ).inner x (T μ q x)).re))
    (h10' : (∀ μ x y, (c' μ).inner (T' μ (q.comp D) x) y =
        (c' μ).inner x (T' μ (q.comp D) y)) ∧
      (IsNonnegativeOnCompactFamily PO XO.compactAction BO ↔
        ∀ μ x, 0 ≤ ((c' μ).inner x (T' μ (q.comp D) x)).re))
    (hconst : ∀ (σ : FDRep ℂ Γ) (_ : IsIrreducible σ.ρ),
      (∃ μ, ∃ f : IntertwiningMap σ.ρ (ρ μ), Function.Injective f) ↔
      (∃ μ, ∃ f : IntertwiningMap σ.ρ (ρ' μ), Function.Injective f))

include hJM h148 h1 h2 hinduction hstable hLi_harmonics hPrzebinda
  hXM hXO hBM hBO h13_10 h13_23 hcoroot hreflection h19 h19' hc hc' h10 h10' hconst in
/-- Corollary 14.12 on the prescribed original normalized forms and compact
families. The proof invokes Proposition 13.21 and Theorem 14.2, rather than
assuming their conclusions. Theorem 14.2 uses the proved Lemma 14.8
ordered-coordinate bound; its global real-coordinate consequence is derived
by signed normalization. Theorem 13.23 is admitted on the full spherical
petite family. No metaplectic detection hypothesis is used.

Blueprint: unitary_shimura.metaplectic_unitarity_detection
-/
theorem corollary1412 :
    IsUnitarizable XM.compactAction (realLieAction XM.lieAction) ↔
      IsNonnegativeOnCompactFamily CM XM.compactAction BM := by
  have htransfer := petite_positivity_transfer CM PO XM.compactAction XO.compactAction
    BM BO E E' ρ ρ' c c' T T' P Q s τ D hcoroot hreflection word q
    h19 h19' hc hc' h10 h10' hconst
  have htheta := theorem142_unitarizable_of_lemma148
    (KO := KO) (KM := KM) (LO := LO) (LM := LM) (JO := JO) (JM := JM)
    (hJM := hJM) (lowRank := lowRank) (thetaLift := thetaLift) (h148 := h148)
    (h1 := h1) (h2 := h2) (hinduction := hinduction) (hstable := hstable)
    (hLi_harmonics := hLi_harmonics) (hPrzebinda := hPrzebinda) (n := n) (ν := α)
  rw [hXO, hXM] at htheta
  change IsUnitarizable XO.compactAction (realLieAction XO.lieAction) ↔
    IsUnitarizable XM.compactAction (realLieAction XM.lieAction) at htheta
  constructor
  · intro hu
    exact (h13_10 hBM hu).mono (Set.subset_univ CM)
  · intro hn
    exact htheta.mp (h13_23 hBO (htransfer.mp hn))

end Langlands.RealCoveringGroups

#print axioms Langlands.RealCoveringGroups.corollary1412
