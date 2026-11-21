import LanglandsLean.RepresentationTheory.RealCoveringGroups.LeviProductLieStructure
import LieGroups.HomomorphismDifferential

/-! # Tangent coordinates on the finite product of Levi factors -/

noncomputable section

open scoped ContDiff Manifold

namespace Langlands.RealCoveringGroups

private theorem mfderiv_mul_maps_at_identity
    {E H G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [Group G] [TopologicalSpace G] [ChartedSpace H G] [LieGroup I ∞ G]
    {f g : G → G} (hf : ContMDiff I I ∞ f) (hg : ContMDiff I I ∞ g)
    (hf₁ : f 1 = 1) (hg₁ : g 1 = 1) (X : GroupLieAlgebra I G) :
    mfderiv I I (fun x ↦ f x * g x) 1 X =
      @Add.add E _ (mfderiv I I f 1 X) (mfderiv I I g 1 X) := by
  let m (p : G × G) := p.1 * p.2
  have hm : MDifferentiableAt (I.prod I) I m ((1, 1) : G × G) :=
    (contMDiff_mul I ∞).mdifferentiableAt (by simp)
  have hfg := (hf.prodMk hg).mdifferentiableAt (by simp) (x := (1 : G))
  let M : (E × E) →L[ℝ] E := mfderiv (I.prod I) I m ((1, 1) : G × G)
  let v : E × E := (mfderiv I I f 1 X, mfderiv I I g 1 X)
  have h := mfderiv_comp_apply_of_eq (I := I) (I' := I.prod I) (I'' := I)
    (x := (1 : G)) (g := m) (f := fun x : G ↦ (f x, g x))
    hm hfg (Prod.ext hf₁ hg₁) X
  have hPair : mfderiv I (I.prod I) (fun x : G ↦ (f x, g x)) 1 X = v :=
    congrArg (fun D : E →L[ℝ] E × E ↦ D X)
      (mfderiv_prodMk (hf.mdifferentiableAt (by simp)) (hg.mdifferentiableAt (by simp)))
  have hM : M v = v.1 + v.2 := by
    have hs := mfderiv_prod_eq_add_apply (v := v) hm
    have hRight : (fun z : G ↦ m (z, 1)) = id := funext mul_one
    have hLeft : (fun z : G ↦ m (1, z)) = id := funext one_mul
    change M v = @Add.add E _ (mfderiv I I (fun z : G ↦ m (z, 1)) 1 v.1)
      (mfderiv I I (fun z : G ↦ m (1, z)) 1 v.2) at hs
    rw [hRight, hLeft, mfderiv_id] at hs
    exact hs
  exact h.trans ((congrArg M hPair).trans hM)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1500000 in
/-- On the finite product with smooth coordinate projections and inclusions,
the tangent vector is the sum of its separate coordinate contributions.

Blueprint: unitary_shimura.imaginary_parameter_group_centralizer
-/
theorem sum_factorLieDifferential_eq_self
    {ι E H : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H)
    {E' H' G : ι → Type*}
    [∀ i, NormedAddCommGroup (E' i)] [∀ i, NormedSpace ℝ (E' i)] [∀ i, TopologicalSpace (H' i)]
    (I' : ∀ i, ModelWithCorners ℝ (E' i) (H' i))
    [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)] [∀ i, ChartedSpace (H' i) (G i)]
    [∀ i, LieGroup (I' i) ∞ (G i)] [ChartedSpace H (∀ i, G i)] [LieGroup I ∞ (∀ i, G i)]
    (hp : ∀ i, ContMDiff I (I' i) ∞ (Pi.evalMonoidHom G i))
    (hj : ∀ i, ContMDiff (I' i) I ∞ (MonoidHom.mulSingle G i))
    (X : GroupLieAlgebra I (∀ i, G i)) :
    (∑ i, LieGroups.homLieDifferential (I := I' i) (J := I) (MonoidHom.mulSingle G i)
      (LieGroups.homLieDifferential (I := I) (J := I' i) (Pi.evalMonoidHom G i) X)) = X := by
  let P := ∀ i, G i
  let u (i : ι) : P →* P := (MonoidHom.mulSingle G i).comp (Pi.evalMonoidHom G i)
  have hu (i : ι) : ContMDiff I I ∞ (u i) := (hj i).comp (hp i)
  let F (s : Finset ι) (x : P) := s.noncommProd (fun i ↦ u i x)
    (fun i _ j _ _ ↦ Pi.mulSingle_apply_commute x i j)
  have hF (s : Finset ι) :
      ContMDiff I I ∞ (F s) ∧ F s 1 = 1 ∧
        mfderiv I I (F s) 1 X = ∑ i ∈ s, LieGroups.homLieDifferential (I := I) (J := I) (u i) X := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [F, Finset.noncommProd_empty, Finset.sum_empty, mfderiv_const]
      exact ⟨contMDiff_const, trivial, rfl⟩
    | insert i s his ih =>
      obtain ⟨hs, hs₁, hsD⟩ := ih
      have he : F (insert i s) = fun x ↦ u i x * F s x := by
        funext x
        exact Finset.noncommProd_insert_of_notMem _ _ _ _ his
      refine ⟨he ▸ (hu i).mul hs, ?_, ?_⟩
      · rw [he]
        change u i 1 * F s 1 = 1
        rw [map_one, hs₁, mul_one]
      · rw [he, mfderiv_mul_maps_at_identity (hu i) hs (u i).map_one hs₁,
          hsD, Finset.sum_insert his]
        rfl
  have he : F Finset.univ = (id : P → P) := funext Finset.noncommProd_mulSingle
  have h := (hF Finset.univ).2.2
  rw [he, mfderiv_id] at h
  change X = _ at h
  calc
    _ = ∑ i, LieGroups.homLieDifferential (I := I) (J := I) (u i) X := by
      apply Finset.sum_congr rfl
      intro i _
      exact (congrArg (fun D : GroupLieAlgebra I P →L[ℝ] GroupLieAlgebra I P ↦ D X)
        (LieGroups.homLieDifferential_comp (Pi.evalMonoidHom G i) (MonoidHom.mulSingle G i)
          (hp i) (hj i))).symm
    _ = X := h.symm

end Langlands.RealCoveringGroups
