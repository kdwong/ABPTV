import LanglandsLean.AlgebraicGeometry.RealPoints
import Mathlib.Algebra.Category.Ring.Constructions
import Mathlib.AlgebraicGeometry.Morphisms.Affine

/-! # Continuity on real points of affine products -/

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme

namespace Langlands.AlgebraicGeometry

local notation "R" => CommRingCat.of ℝ

variable {P G H : Scheme} [P.Over (Spec R)] [G.Over (Spec R)] [H.Over (Spec R)]
  [GrpObj (P.asOver (Spec R))] [GrpObj (G.asOver (Spec R))] [GrpObj (H.asOver (Spec R))]

local instance productRealPointsTopology (X : Scheme) [X.Over (Spec R)]
    [GrpObj (X.asOver (Spec R))] : TopologicalSpace (points ℝ X ℝ) :=
  realPointsTopology X

set_option backward.isDefEq.respectTransparency false in
/-- A map to the real points of an affine product is continuous if and
only if its two compositions with the projections are continuous.

Blueprint: affine_group_schemes.real_points_affine_product
-/
theorem continuous_realPoints_iff_of_isPullback [IsAffine G] [IsAffine H]
    (f : P.asOver (Spec R) ⟶ G.asOver (Spec R))
    (g : P.asOver (Spec R) ⟶ H.asOver (Spec R))
    (hp : IsPullback f.left g.left (G ↘ Spec R) (H ↘ Spec R))
    {X : Type*} [TopologicalSpace X] (u : X → points ℝ P ℝ) :
    Continuous u ↔
      Continuous (fun x ↦ u x ≫ f) ∧ Continuous (fun x ↦ u x ≫ g) := by
  constructor
  · intro hu
    exact ⟨(continuous_realPoints_postcomp f).comp hu, (continuous_realPoints_postcomp g).comp hu⟩
  · rintro ⟨hf, hg⟩
    let ev (x : X) : Γ(P, ⊤) →+* ℝ :=
      (Scheme.ΓSpecIso R).hom.hom.comp (u x).left.appTop.hom
    let C : Subring Γ(P, ⊤) := {
      carrier := {a | Continuous (fun x ↦ ev x a)}
      zero_mem' := by simpa only [Set.mem_ofPred_eq, map_zero] using
        (continuous_const : Continuous (fun _ : X ↦ (0 : ℝ)))
      one_mem' := by simpa only [Set.mem_ofPred_eq, map_one] using
        (continuous_const : Continuous (fun _ : X ↦ (1 : ℝ)))
      add_mem' := fun {a b} ha hb ↦ by
        change Continuous (fun x ↦ ev x (a + b))
        rw [show (fun x ↦ ev x (a + b)) = (fun x ↦ ev x a) + (fun x ↦ ev x b)
          from funext (fun x ↦ map_add (ev x) a b)]
        exact (show Continuous (fun x ↦ ev x a) from ha).add hb
      mul_mem' := fun {a b} ha hb ↦ by
        change Continuous (fun x ↦ ev x (a * b))
        rw [show (fun x ↦ ev x (a * b)) = (fun x ↦ ev x a) * (fun x ↦ ev x b)
          from funext (fun x ↦ map_mul (ev x) a b)]
        exact (show Continuous (fun x ↦ ev x a) from ha).mul hb
      neg_mem' := fun {a} ha ↦ by
        change Continuous (fun x ↦ ev x (-a))
        rw [show (fun x ↦ ev x (-a)) = -(fun x ↦ ev x a)
          from funext (fun x ↦ map_neg (ev x) a)]
        exact (show Continuous (fun x ↦ ev x a) from ha).neg }
    have hpush := isPushout_appTop_of_isPullback (X := G) (Y := H) (P := P)
      (Z := Spec R) hp
    have htop : (⊤ : Subring Γ(P, ⊤)) ≤ C := by
      rw [← CommRingCat.closure_range_union_range_eq_top_of_isPushout hpush]
      apply Subring.closure_le.mpr
      rintro _ (⟨a, rfl⟩ | ⟨a, rfl⟩)
      · change Continuous (fun x ↦ realPointsEvaluation P (u x) (f.left.appTop a))
        simpa only [realPointsEvaluation_postcomp] using
          (continuous_realPoints_iff G _).mp hf a
      · change Continuous (fun x ↦ realPointsEvaluation P (u x) (g.left.appTop a))
        simpa only [realPointsEvaluation_postcomp] using
          (continuous_realPoints_iff H _).mp hg a
    apply (continuous_realPoints_iff P _).mpr
    intro a
    exact htop (show a ∈ (⊤ : Subring Γ(P, ⊤)) from trivial)

end Langlands.AlgebraicGeometry
