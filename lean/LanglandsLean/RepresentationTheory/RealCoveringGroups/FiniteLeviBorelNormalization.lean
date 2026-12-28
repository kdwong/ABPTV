import LanglandsLean.RepresentationTheory.RealCoveringGroups.CoveringExponentialFactors
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CoveringLieEquivalence
import LanglandsLean.RepresentationTheory.RealCoveringGroups.LeviProductLieProjections
import LanglandsLean.RepresentationTheory.HarishChandra.LieGroups.LieGroupExponential
import LanglandsLean.RepresentationTheory.HarishChandra.TensorProducts.NormalizedInducingPiProduct
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalBorelLogarithmComparison

/-! # Normalization for multiplication of the Levi inducing subgroups -/

noncomputable section

open scoped ContDiff Manifold LieGroup

namespace Langlands.RealCoveringGroups


/-- A vector character on a finite product is the sum of its coordinate restrictions. -/
theorem vectorCharacter_pi_toAdd
    {ι V : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup V]
    {B : ι → Type*} [∀ i, Group (B i)]
    (ℓ : (∀ i, B i) →* Multiplicative V) (b : ∀ i, B i) :
    (ℓ b).toAdd = ∑ i, (ℓ (Pi.mulSingle i (b i))).toAdd := by
  let c := MonoidHom.noncommPiCoprodEquiv.symm ℓ
  have h := vectorCharacter_noncommPiCoprod_toAdd c.1 c.2 (MonoidHom.id _) b
  rw [show MonoidHom.noncommPiCoprod c.1 c.2 = ℓ from
    MonoidHom.noncommPiCoprodEquiv.apply_symm_apply ℓ] at h
  exact h

private theorem mfderiv_logarithm_comp_eq
    {E E' B B' A A' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [Group B] [TopologicalSpace B] [ChartedSpace E B]
    [Group B'] [TopologicalSpace B'] [ChartedSpace E' B']
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup A'] [NormedSpace ℝ A']
    (p : B' →* B) (hp : ContMDiff 𝓘(ℝ, E') 𝓘(ℝ, E) ∞ p)
    (a : B → A) (a' : B' → A')
    (ha : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, A) ∞ a)
    (ha' : ContMDiff 𝓘(ℝ, E') 𝓘(ℝ, A') ∞ a')
    (d : A' →L[ℝ] A) (h : ∀ b, a (p b) = d (a' b)) (X : E') :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, A) a 1 (mfderiv 𝓘(ℝ, E') 𝓘(ℝ, E) p 1 X) =
      d (mfderiv 𝓘(ℝ, E') 𝓘(ℝ, A') a' 1 X) := by
  have hp₁ := hp.mdifferentiableAt (by simp) (x := (1 : B'))
  have ha₁ := ha.mdifferentiableAt (by simp) (x := (1 : B))
  have ha'₁ := ha'.mdifferentiableAt (by simp) (x := (1 : B'))
  have hl := mfderiv_comp_apply_of_eq _ ha₁ hp₁ p.map_one X
  have hr := d.hasFDerivAt.hasMFDerivAt.comp (1 : B') ha'₁.hasMFDerivAt
  have he := congrArg (fun z : E' →L[ℝ] A ↦ z X) (mfderiv_congr
    (I := 𝓘(ℝ, E')) (I' := 𝓘(ℝ, A)) (x := (1 : B')) (funext h))
  exact hl.symm.trans (he.trans (congrArg (fun z : E' →L[ℝ] A ↦ z X) hr.mfderiv))

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1800000 in
/-- On a finite product covering of inducing subgroups, the Borel
adjoint trace formulas identify the restriction of the positive-root
sum to each Cartan with the positive-root sum of that factor.

Blueprint: unitary_shimura.tensor_product_irreducibility
-/
theorem positiveRootSum_restrict_of_product_covering_logarithmic_traces
    {ι B E A : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group B] [TopologicalSpace B] [ChartedSpace E B] [LieGroup 𝓘(ℝ, E) ∞ B]
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    {B' E' A' : ι → Type*} [∀ i, Group (B' i)] [∀ i, TopologicalSpace (B' i)]
    [∀ i, NormedAddCommGroup (E' i)] [∀ i, NormedSpace ℝ (E' i)]
    [∀ i, FiniteDimensional ℝ (E' i)] [∀ i, ChartedSpace (E' i) (B' i)]
    [∀ i, LieGroup 𝓘(ℝ, E' i) ∞ (B' i)]
    [ChartedSpace E (∀ i, B' i)] [LieGroup 𝓘(ℝ, E) ∞ (∀ i, B' i)]
    [∀ i, NormedAddCommGroup (A' i)] [∀ i, NormedSpace ℝ (A' i)]
    (p : (∀ i, B' i) →* B) (hp : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ p)
    (hproj : ∀ i, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E' i) ∞ (Pi.evalMonoidHom B' i))
    (hinc : ∀ i, ContMDiff 𝓘(ℝ, E' i) 𝓘(ℝ, E) ∞ (MonoidHom.mulSingle B' i))
    (a : B → A) (a' : ∀ i, B' i → A' i)
    (ha : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, A) ∞ a)
    (ha' : ∀ i, ContMDiff 𝓘(ℝ, E' i) 𝓘(ℝ, A' i) ∞ (a' i))
    (d : ∀ i, A' i →L[ℝ] A)
    (hlog : ∀ i b, a (p (MonoidHom.mulSingle B' i b)) = d i (a' i b))
    (r : Finset (A →ₗ[ℝ] ℝ)) (r' : ∀ i, Finset (A' i →ₗ[ℝ] ℝ)) :
    let L := GroupLieAlgebra 𝓘(ℝ, E) B
    let L' (i : ι) := GroupLieAlgebra 𝓘(ℝ, E' i) (B' i)
    let D := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, A) a 1
    let D' (i : ι) := mfderiv 𝓘(ℝ, E' i) 𝓘(ℝ, A' i) (a' i) 1
    (∀ i, Function.Surjective (D' i)) →
    (∀ X : L, (∑ α ∈ r, α) (D X) = LinearMap.trace ℝ L (LieAlgebra.ad ℝ L X)) →
    (∀ i (X : L' i), (∑ α ∈ r' i, α) (D' i X) =
      LinearMap.trace ℝ (L' i) (LieAlgebra.ad ℝ (L' i) X)) →
    ∀ i x, (∑ α ∈ r, α) (d i x) = (∑ α ∈ r' i, α) x := by
  intro L L' D D' hsurj htrace htrace' i x
  let : FiniteDimensional ℝ L := inferInstanceAs (FiniteDimensional ℝ E)
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let (j : ι) : CompleteSpace (E' j) := FiniteDimensional.complete ℝ (E' j)
  let (j : ι) : FiniteDimensional ℝ (L' j) := inferInstanceAs (FiniteDimensional ℝ (E' j))
  obtain ⟨X, rfl⟩ := hsurj i x
  let Lₚ := GroupLieAlgebra 𝓘(ℝ, E) (∀ j, B' j)
  let η (j : ι) := LieGroups.homLieHom (Pi.evalMonoidHom B' j) (hproj j)
  have hη (U V : Lₚ) (hUV : ∀ j, η j U = η j V) : U = V := by
    let (j : ι) : T2Space (B' j) := by
      let : T1Space (B' j) := ChartedSpace.t1Space (E' j) (B' j)
      let : IsTopologicalGroup (B' j) := topologicalGroup_of_lieGroup 𝓘(ℝ, E' j) ∞
      exact IsTopologicalGroup.t2Space_iff_one_closed.mpr isClosed_singleton
    let : T2Space (∀ j, B' j) := inferInstance
    have h (t : ℝ) : lieGroupExp (I := 𝓘(ℝ, E)) (t • U) =
        lieGroupExp (I := 𝓘(ℝ, E)) (t • V) := by
      funext j
      change (Pi.evalMonoidHom B' j) (lieGroupExp (I := 𝓘(ℝ, E)) (t • U)) =
        (Pi.evalMonoidHom B' j) (lieGroupExp (I := 𝓘(ℝ, E)) (t • V))
      rw [lieGroupExp_naturality _ (hproj j), lieGroupExp_naturality _ (hproj j)]
      change lieGroupExp (I := 𝓘(ℝ, E' j)) (η j (t • U)) =
        lieGroupExp (I := 𝓘(ℝ, E' j)) (η j (t • V))
      simp only [map_smul, hUV j]
    have hderiv := congrArg (fun f : ℝ → (∀ j, B' j) ↦
      mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) f 0 (1 : ℝ)) (funext h)
    exact (mfderiv_lieGroupExp_smul_zero (I := 𝓘(ℝ, E)) U).symm.trans
      (hderiv.trans (mfderiv_lieGroupExp_smul_zero (I := 𝓘(ℝ, E)) V))
  obtain ⟨g, _, hg, _, _⟩ := exists_real_complex_lieEquiv_of_localDiffeomorph
    𝓘(ℝ, E) 𝓘(ℝ, E) p hp
  obtain ⟨hdiag, hoff⟩ := factorProjectionDifferential_compositions
    𝓘(ℝ, E) (fun j ↦ 𝓘(ℝ, E' j)) hproj hinc
  let C := LieGroups.homLieHom (MonoidHom.mulSingle B' i) (hinc i)
  have hbr (Y : Lₚ) : ⁅C X, Y⁆ = C ⁅X, η i Y⁆ := by
    apply hη
    intro j
    rw [(η j).map_lie]
    by_cases hji : j = i
    · subst j
      rw [show η i (C X) = X from hdiag i X]
      exact (hdiag i _).symm
    · rw [show η j (C X) = 0 from hoff i j hji X, zero_lie]
      exact (hoff i j hji _).symm
  let F := g.toLinearEquiv.toLinearMap.comp C.toLinearMap
  let P := (η i).toLinearMap.comp g.symm.toLinearEquiv.toLinearMap
  let ad := LieAlgebra.ad ℝ (L' i) X
  have hPF : P.comp F = LinearMap.id := by
    apply LinearMap.ext
    intro Y
    change η i (g.symm (g (C Y))) = Y
    rw [g.symm_apply_apply]
    exact hdiag i Y
  have hAd : LieAlgebra.ad ℝ L (g (C X)) = F.comp (ad.comp P) := by
    apply LinearMap.ext
    intro Y
    change ⁅g (C X), Y⁆ = g (C ⁅X, η i (g.symm Y)⁆)
    rw [← hbr, g.map_lie, g.apply_symm_apply]
  have hTraceAd : LinearMap.trace ℝ L (LieAlgebra.ad ℝ L (g (C X))) =
      LinearMap.trace ℝ (L' i) ad := by
    rw [hAd, LinearMap.trace_comp_comm', LinearMap.comp_assoc, hPF, LinearMap.comp_id]
  have hcoord : g (C X) = LieGroups.homLieDifferential (I := 𝓘(ℝ, E' i)) (J := 𝓘(ℝ, E))
      (p.comp (MonoidHom.mulSingle B' i)) X :=
    (hg (C X)).trans (DFunLike.congr_fun (LieGroups.homLieDifferential_comp
      (MonoidHom.mulSingle B' i) p (hinc i) hp.contMDiff) X).symm
  have hD : D (g (C X)) = d i (D' i X) := by
    rw [hcoord]
    exact mfderiv_logarithm_comp_eq (p.comp (MonoidHom.mulSingle B' i))
      (hp.contMDiff.comp (hinc i)) a (a' i) ha (ha' i) (d i) (hlog i) X
  rw [← hD, htrace, htrace', hTraceAd] <;> rfl

end Langlands.RealCoveringGroups
