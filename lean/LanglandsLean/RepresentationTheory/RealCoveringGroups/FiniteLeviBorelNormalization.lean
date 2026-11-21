import LanglandsLean.RepresentationTheory.RealCoveringGroups.CoveringLieEquivalence
import LanglandsLean.RepresentationTheory.RealCoveringGroups.LeviProductLieProjections
import LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizedInducingPiProduct

/-! # Normalization for multiplication of the Levi inducing subgroups -/

noncomputable section

open scoped ContDiff Manifold LieGroup

namespace Langlands.RealCoveringGroups

local instance finiteLeviBorelRegularity : ENat.LEInfty (minSmoothness ℝ 3) :=
  ⟨by rw [minSmoothness_of_isRCLikeNormedField]; exact ENat.LEInfty.out⟩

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
  intro L L' D D' hsurj htrace htrace'
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let (i : ι) : CompleteSpace (E' i) := FiniteDimensional.complete ℝ (E' i)
  let (i : ι) : FiniteDimensional ℝ (L' i) := inferInstanceAs (FiniteDimensional ℝ (E' i))
  obtain ⟨c, hc, hcLie⟩ := exists_realLinearEquiv_piFactorProjections
    𝓘(ℝ, E) (fun i ↦ 𝓘(ℝ, E' i)) hproj hinc
  obtain ⟨g, _, hg, _, _⟩ := exists_real_complex_lieEquiv_of_localDiffeomorph
    𝓘(ℝ, E) 𝓘(ℝ, E) p hp
  let e : (∀ i, L' i) ≃ₗ[ℝ] L := c.symm.trans g.toLinearEquiv
  have heLie (X Y : ∀ i, L' i) : ⁅e X, e Y⁆ = e (fun i ↦ ⁅X i, Y i⁆) := by
    change ⁅g (c.symm X), g (c.symm Y)⁆ = g (c.symm (fun i ↦ ⁅X i, Y i⁆))
    rw [← g.map_lie]
    apply congrArg g
    apply c.injective
    rw [c.apply_symm_apply]
    funext i
    rw [hcLie, c.apply_symm_apply, c.apply_symm_apply]
  let C (i : ι) : L' i →L[ℝ] GroupLieAlgebra 𝓘(ℝ, E) (∀ j, B' j) :=
    LieGroups.homLieDifferential (I := 𝓘(ℝ, E' i)) (J := 𝓘(ℝ, E)) (MonoidHom.mulSingle B' i)
  have hD (i : ι) (X : L' i) : D (g (C i X)) = d i (D' i X) := by
    have hcomp := LieGroups.homLieDifferential_comp (MonoidHom.mulSingle B' i) p
      (hinc i) hp.contMDiff
    have hX : g (C i X) = LieGroups.homLieDifferential (I := 𝓘(ℝ, E' i))
        (J := 𝓘(ℝ, E)) (p.comp (MonoidHom.mulSingle B' i)) X :=
      (hg (C i X)).trans (DFunLike.congr_fun hcomp X).symm
    rw [hX]
    exact mfderiv_logarithm_comp_eq (p.comp (MonoidHom.mulSingle B' i))
      (hp.contMDiff.comp (hinc i)) a (a' i) ha (ha' i) (d i) (hlog i) X
  have heSum (X : ∀ i, L' i) : e X = ∑ i, g (C i (X i)) := by
    change g (c.symm X) = _
    rw [← map_sum]
    apply congrArg g
    have h := sum_factorLieDifferential_eq_self 𝓘(ℝ, E) (fun i ↦ 𝓘(ℝ, E' i))
      hproj hinc (c.symm X)
    simpa only [← hc, c.apply_symm_apply, C] using h.symm
  have hlogD (X : ∀ i, L' i) : D (e X) = ∑ i, d i (D' i (X i)) := by
    rw [heSum, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ hD i (X i)
  exact positiveRootSum_restrict_of_pi_logarithmic_traces e heLie D.toLinearMap
    (fun i ↦ (D' i).toLinearMap) (fun i ↦ (d i).toLinearMap) r r' hlogD hsurj htrace htrace'

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1800000 in
/-- For multiplication of the factor inducing subgroups, the factorwise
Cartan and logarithm comparisons and the Borel adjoint traces give
the corresponding product identities. They make the same split Cartan
maps intertwine the normalized inducing representations.

Blueprint: unitary_shimura.tensor_product_irreducibility
-/
theorem exists_normalizedInducingRepresentation_piProduct_split_of_factor_maps
    {ι B M E A V : Type*} [Fintype ι] [Group B] [Group M]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace B] [ChartedSpace E B] [LieGroup 𝓘(ℝ, E) ∞ B]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [AddCommGroup V] [Module ℂ V]
    {B' M' E' A' V' : ι → Type*} [∀ i, Group (B' i)] [∀ i, Group (M' i)]
    [∀ i, NormedAddCommGroup (E' i)] [∀ i, NormedSpace ℝ (E' i)]
    [∀ i, FiniteDimensional ℝ (E' i)] [∀ i, TopologicalSpace (B' i)]
    [∀ i, ChartedSpace (E' i) (B' i)] [∀ i, LieGroup 𝓘(ℝ, E' i) ∞ (B' i)]
    [∀ i, NormedAddCommGroup (A' i)] [∀ i, NormedSpace ℝ (A' i)]
    [∀ i, AddCommGroup (V' i)] [∀ i, Module ℂ (V' i)]
    (p : ∀ i, B' i →* B) (hp : ∀ i, ContMDiff 𝓘(ℝ, E' i) 𝓘(ℝ, E) ∞ (p i))
    (hc : Pairwise fun i j ↦ ∀ x y, Commute (p i x) (p j y))
    (q : ∀ i, M' i →* M) (hq : Pairwise fun i j ↦ ∀ x y, Commute (q i x) (q j y))
    (m : B →* M) (m' : ∀ i, B' i →* M' i)
    (hm : ∀ i b, m (p i b) = q i (m' i b))
    (logA : B →* Multiplicative A) (logA' : ∀ i, B' i →* Multiplicative (A' i))
    (hlogA : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, A) ∞ (fun b ↦ (logA b).toAdd))
    (hlogA' : ∀ i, ContMDiff 𝓘(ℝ, E' i) 𝓘(ℝ, A' i) ∞ (fun b ↦ (logA' i b).toAdd))
    (d : ∀ i, A' i →L[ℝ] A) (hlog : ∀ i b, (logA (p i b)).toAdd = d i (logA' i b).toAdd)
    (δ : Representation ℂ M V) (δ' : ∀ i, Representation ℂ (M' i) (V' i))
    (r : Finset (A →ₗ[ℝ] ℝ)) (r' : ∀ i, Finset (A' i →ₗ[ℝ] ℝ))
    (ν : A →ₗ[ℝ] ℂ) :
    let j := MonoidHom.noncommPiCoprod p hc
    let Q := MonoidHom.noncommPiCoprod q hq
    let f (i : ι) := LieGroups.homLieHom (p i) (hp i)
    let D := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, A) (fun b ↦ (logA b).toAdd) (1 : B)
    let D' (i : ι) := mfderiv 𝓘(ℝ, E' i) 𝓘(ℝ, A' i) (fun b ↦ (logA' i b).toAdd) (1 : B' i)
    let L := GroupLieAlgebra 𝓘(ℝ, E) B
    let L' (i : ι) := GroupLieAlgebra 𝓘(ℝ, E' i) (B' i)
    let σ := externalPiTensorProduct (fun i ↦
      normalizedInducingRepresentation (m' i) (logA' i) (δ' i) (r' i) (ν.comp (d i).toLinearMap))
    let τ := (normalizedInducingRepresentation m logA δ r ν).comp j
    (∀ i, Function.Injective (f i)) →
    (Pairwise fun i k ↦ ∀ X Y, ⁅f i X, f k Y⁆ = 0) →
    (iSupIndep fun i ↦ (f i).toLinearMap.range) →
    ((⨆ i, (f i).toLinearMap.range) = ⊤) →
    (∀ i, Function.Surjective (D' i)) →
    (∀ X : L, (∑ α ∈ r, α) (D X) = LinearMap.trace ℝ L (LieAlgebra.ad ℝ L X)) →
    (∀ i (X : L' i), (∑ α ∈ r' i, α) (D' i X) =
      LinearMap.trace ℝ (L' i) (LieAlgebra.ad ℝ (L' i) X)) →
    (∀ b, m (j b) = Q (fun i ↦ m' i (b i))) ∧
    (∀ b, (logA (j b)).toAdd = ∑ i, d i (logA' i (b i)).toAdd) ∧
    (∀ i x, (∑ α ∈ r, α) (d i x) = (∑ α ∈ r' i, α) x) ∧
    (∀ (u : (externalPiTensorProduct δ').IntertwiningMap (δ.comp Q))
        (v : Representation.IntertwiningMap (δ.comp Q) (externalPiTensorProduct δ')),
        Function.LeftInverse v u →
        ∃ (U : σ.IntertwiningMap τ) (R : Representation.IntertwiningMap τ σ),
          U.toLinearMap = u.toLinearMap ∧ R.toLinearMap = v.toLinearMap ∧ Function.LeftInverse R U) := by
  intro j Q f D D' L L' σ τ hf hcL hind hsup hD' htrace htrace'
  classical
  obtain ⟨a, ha, haLie⟩ := exists_factorLieLinearEquiv_of_independent_ranges f hf hcL hind hsup
  have hlog' (i : ι) (X : L' i) : D (f i X) = d i (D' i X) :=
    mfderiv_logarithm_comp_eq (p i) (hp i) _ _ hlogA (hlogA' i) (d i) (hlog i) X
  have hD (X : ∀ i, L' i) : D (a X) = ∑ i, d i (D' i (X i)) := by
    rw [ha, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ hlog' i (X i)
  let (i : ι) : FiniteDimensional ℝ (L' i) := inferInstanceAs (FiniteDimensional ℝ (E' i))
  have hroot := positiveRootSum_restrict_of_pi_logarithmic_traces a haLie
    D.toLinearMap (fun i ↦ (D' i).toLinearMap) (fun i ↦ (d i).toLinearMap)
    r r' hD hD' htrace htrace'
  have hmj (b : ∀ i, B' i) : m (j b) = Q (fun i ↦ m' i (b i)) := by
    simp only [j, Q, MonoidHom.noncommPiCoprod_apply, Finset.map_noncommProd, hm]
  have hlogj (b : ∀ i, B' i) : (logA (j b)).toAdd = ∑ i, d i (logA' i (b i)).toAdd := by
    simp only [j, MonoidHom.noncommPiCoprod_apply, Finset.map_noncommProd, Finset.noncommProd_eq_prod,
      toAdd_prod, hlog]
  exact ⟨hmj, hlogj, hroot,
    exists_normalizedInducingRepresentation_piProduct_split_of_cartan_maps
      m m' logA logA' δ δ' r r' ν j Q (fun i ↦ (d i).toLinearMap) hmj hlogj hroot⟩

end Langlands.RealCoveringGroups
