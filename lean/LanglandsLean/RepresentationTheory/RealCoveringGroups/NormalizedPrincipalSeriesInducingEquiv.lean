import LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizedPrincipalSeries

/-!
# Isomorphisms of inducing representations

Postcomposition of the equivariant functions by an isomorphism of the
inducing representations preserves smoothness and compact finiteness.
The differential of right translation commutes with this postcomposition.
-/

noncomputable section

open scoped ContDiff Manifold TensorProduct

namespace Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing

local instance inducingCoefficientRegularity : ENat.LEInfty (minSmoothness ℝ 3) :=
  ⟨by rw [minSmoothness_of_isRCLikeNormedField]; exact ENat.LEInfty.out⟩

section Coefficients

variable {E H G B K V W : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  [Group G] [TopologicalSpace G] [ChartedSpace H G] [LieGroup I ∞ G]
  [Monoid B] [Monoid K]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V]
  [IsScalarTower ℝ ℂ V] [Module.Finite ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedSpace ℂ W]
  [IsScalarTower ℝ ℂ W] [Module.Finite ℂ W]
  (i : K →* G) (j : B →* G) {σ : Representation ℂ B V} {τ : Representation ℂ B W}

private def coindMapCompact (F : σ.IntertwiningMap τ) :
    Representation.IntertwiningMap ((Representation.coind j σ).comp i)
      ((Representation.coind j τ).comp i) :=
  ⟨(Representation.coindMap j F).toLinearMap, fun k ↦
    (Representation.coindMap j F).isIntertwining' (i k)⟩

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
set_option backward.isDefEq.respectTransparency false in
private theorem coindMapCompact_mem (F : σ.IntertwiningMap τ)
    (f : (smoothFiniteCoinducedSubrepresentation I i j σ).toSubmodule) :
    coindMapCompact i j F f.val ∈ (smoothFiniteCoinducedSubrepresentation I i j τ).toSubmodule := by
  let : FiniteDimensional ℝ V := FiniteDimensional.trans ℝ ℂ V
  let T : V →L[ℝ] W := (F.toLinearMap.restrictScalars ℝ).toContinuousLinearMap
  exact ⟨T.contMDiff.comp f.property.1, map_mem_kFiniteVectors (coindMapCompact i j F) f.property.2⟩

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
private def smoothFiniteCoindMap (F : σ.IntertwiningMap τ) :
    (smoothFiniteCoinducedSubrepresentation I i j σ).toRepresentation.IntertwiningMap
      (smoothFiniteCoinducedSubrepresentation I i j τ).toRepresentation :=
  let P := smoothFiniteCoinducedSubrepresentation I i j σ
  let Q := smoothFiniteCoinducedSubrepresentation I i j τ
  let C := coindMapCompact i j F
  ⟨(C.toLinearMap.comp P.toSubmodule.subtype).codRestrict Q.toSubmodule
      (fun f ↦ coindMapCompact_mem I i j F f),
    fun k ↦ by
      apply LinearMap.ext
      intro f
      apply Subtype.ext
      exact C.isIntertwining _ _ k f.val⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
private theorem smoothFiniteCoindMap_differentiated (F : σ.IntertwiningMap τ) :
    let P := smoothFiniteCoinducedSubrepresentation I i j σ
    let T := smoothFiniteCoindMap I i j F
    ∀ (X : ℂ ⊗[ℝ] GroupLieAlgebra I G) (f : P.toSubmodule),
      T (differentiatedInducedAction (I := I) i j σ X f) =
        differentiatedInducedAction (I := I) i j τ X (T f) := by
  intro P T X f
  have hT (f : P.toSubmodule) (g : G) : (T f).val.val g = F (f.val.val g) := rfl
  induction X using TensorProduct.induction_on with
  | zero => simp only [map_zero, LinearMap.zero_apply]
  | add X Y hX hY => simp only [map_add, LinearMap.add_apply, hX, hY]
  | tmul z X =>
    apply Subtype.ext
    apply Subtype.ext
    funext g
    rw [hT, differentiatedInducedAction_tmul_apply, differentiatedInducedAction_tmul_apply]
    change F (z • rightTranslationDerivative I X f.val.val g) = _
    rw [map_smul]
    congr 1
    let : FiniteDimensional ℝ V := FiniteDimensional.trans ℝ ℂ V
    let A : V →L[ℝ] W := (F.toLinearMap.restrictScalars ℝ).toContinuousLinearMap
    let Fg : G → V := fun x ↦ f.val.val (g * x)
    have hFg : ContMDiff I 𝓘(ℝ, V) ∞ Fg := f.property.1.comp contMDiff_mul_left
    have hval : (fun x ↦ (T f).val.val (g * x)) = A ∘ Fg := funext fun x ↦ hT f (g * x)
    unfold rightTranslationDerivative
    rw [hval]
    have hd := mfderiv_comp (I := I) (I' := 𝓘(ℝ, V)) (I'' := 𝓘(ℝ, W))
      (1 : G) A.mdifferentiableAt (hFg.mdifferentiableAt (by simp))
    rw [A.hasFDerivAt.hasMFDerivAt.mfderiv] at hd
    exact (congrArg (fun l : GroupLieAlgebra I G →L[ℝ] W ↦ l X) hd).symm

set_option backward.isDefEq.respectTransparency false in
/-- A split inclusion of inducing modules gives a split inclusion on
smooth compact-finite coinduction, compatible with right differentiation.

Blueprint: unitary_shimura.normalized_principal_series
-/
theorem exists_differentiatedInduction_inducing_maps_of_split
    (F : σ.IntertwiningMap τ) (F' : τ.IntertwiningMap σ) (hF : Function.LeftInverse F' F) :
    let P := smoothFiniteCoinducedSubrepresentation I i j σ
    let Q := smoothFiniteCoinducedSubrepresentation I i j τ
    let dP := differentiatedInducedAction (I := I) i j σ
    let dQ := differentiatedInducedAction (I := I) i j τ
    ∃ (u : P.toRepresentation.IntertwiningMap Q.toRepresentation)
      (v : Q.toRepresentation.IntertwiningMap P.toRepresentation),
      Function.LeftInverse v u ∧ (∀ f g, (u f).val.val g = F (f.val.val g)) ∧
      (∀ f g, (v f).val.val g = F' (f.val.val g)) ∧
      (∀ X f, u (dP X f) = dQ X (u f)) ∧ (∀ X f, v (dQ X f) = dP X (v f)) := by
  refine ⟨smoothFiniteCoindMap I i j F, smoothFiniteCoindMap I i j F', ?_, fun _ _ ↦ rfl,
    fun _ _ ↦ rfl, smoothFiniteCoindMap_differentiated I i j F,
    smoothFiniteCoindMap_differentiated I i j F'⟩
  intro f
  apply Subtype.ext
  apply Subtype.ext
  exact funext (fun g ↦ hF (f.val.val g))

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- An isomorphism of the inducing representations gives a joint
isomorphism by postcomposition of the original equivariant functions.

Blueprint: unitary_shimura.normalized_principal_series
-/
theorem exists_equiv_differentiatedInduction_of_inducing_equiv
    (e : Representation.Equiv σ τ) :
    let P := smoothFiniteCoinducedSubrepresentation I i j σ
    let Q := smoothFiniteCoinducedSubrepresentation I i j τ
    ∃ T : Representation.Equiv P.toRepresentation Q.toRepresentation,
      (∀ f g, (T f).val.val g = e (f.val.val g)) ∧
      ∀ (X : ℂ ⊗[ℝ] GroupLieAlgebra I G) f,
        T (differentiatedInducedAction (I := I) i j σ X f) =
          differentiatedInducedAction (I := I) i j τ X (T f) := by
  intro P Q
  let f := e.toIntertwiningMap
  let g := e.symm.toIntertwiningMap
  obtain ⟨u, v, hvu, hu, hv, hL, _⟩ :=
    exists_differentiatedInduction_inducing_maps_of_split I i j f g e.symm_apply_apply
  have huv : Function.RightInverse v u := by
    intro w
    apply Subtype.ext
    apply Subtype.ext
    funext x
    rw [hu, hv]
    exact e.apply_symm_apply (w.val.val x)
  exact ⟨u.ofBijective ⟨hvu.injective, huv.surjective⟩, hu, hL⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2000000 in
/-- Split coefficient maps transport through a joint equivalence
with the full pulled-back induced representation. In the pulled-back
realization both maps are the original pointwise coefficient maps.

Blueprint: unitary_shimura.normalized_principal_series
-/
theorem exists_split_differentiatedInduction_over_equiv
    {K₀ L A : Type*} [Monoid K₀] [LieRing L] [LieAlgebra ℂ L]
    [AddCommGroup A] [Module ℂ A]
    (ρ : Representation ℂ K₀ A) (d : L →ₗ⁅ℂ⁆ Module.End ℂ A)
    (q : K →* K₀) (t : (ℂ ⊗[ℝ] GroupLieAlgebra I G) →ₗ⁅ℂ⁆ L)
    (F : σ.IntertwiningMap τ) (R : τ.IntertwiningMap σ) (hRF : Function.LeftInverse R F) :
    let P := smoothFiniteCoinducedSubrepresentation I i j σ
    let Q := smoothFiniteCoinducedSubrepresentation I i j τ
    let dP := differentiatedInducedAction (I := I) i j σ
    let dQ := differentiatedInducedAction (I := I) i j τ
    ∀ e : Representation.Equiv (ρ.comp q) Q.toRepresentation,
      (∀ X x, e (d (t X) x) = dQ X (e x)) →
      ∃ (u : Representation.IntertwiningMap P.toRepresentation (ρ.comp q))
        (v : Representation.IntertwiningMap (ρ.comp q) P.toRepresentation),
        Function.LeftInverse v u ∧
        (∀ f g, (e (u f)).val.val g = F (f.val.val g)) ∧
        (∀ f g, (v f).val.val g = R ((e f).val.val g)) ∧
        (∀ X f, u (dP X f) = d (t X) (u f)) ∧
        (∀ X f, v (d (t X) f) = dP X (v f)) := by
  intro P Q dP dQ e he
  obtain ⟨U, V', hVU, hU, hV, hUL, hVL⟩ :=
    exists_differentiatedInduction_inducing_maps_of_split I i j F R hRF
  let u := e.symm.toIntertwiningMap.comp U
  let v := V'.comp e.toIntertwiningMap
  refine ⟨u, v, ?_, ?_, fun f g ↦ hV (e f) g, ?_, ?_⟩
  · intro f
    change V' (e (e.symm (U f))) = f
    rw [e.apply_symm_apply]
    exact hVU f
  · intro f g
    change (e (e.symm (U f))).val.val g = F (f.val.val g)
    rw [e.apply_symm_apply]
    exact hU f g
  · intro X f
    apply e.injective
    change e (e.symm (U (dP X f))) = e (d (t X) (e.symm (U f)))
    rw [e.apply_symm_apply, hUL, he, e.apply_symm_apply]
  · intro X f
    change V' (e (d (t X) f)) = dP X (V' (e f))
    rw [he, hVL]


end Coefficients

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1800000 in
/-- The normalized principal series and its differentiated action depend
only on the isomorphism class of the given inducing type.

Blueprint: unitary_shimura.normalized_principal_series
-/
theorem exists_equiv_normalizedPrincipalSeries_of_inducing_equiv
    {E G A V W : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [AddCommGroup A] [Module ℝ A]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V]
    [IsScalarTower ℝ ℂ V] [Module.Finite ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedSpace ℂ W]
    [IsScalarTower ℝ ℂ W] [Module.Finite ℂ W]
    (B K M : Subgroup G) (m : B →* M) (logA : B →* Multiplicative A)
    (δ : Representation ℂ M V) (δ' : Representation ℂ M W) (e : Representation.Equiv δ δ')
    (roots : Finset (A →ₗ[ℝ] ℝ)) (ν : A →ₗ[ℝ] ℂ) :
    let P := normalizedPrincipalSeries 𝓘(ℝ, E) B K m logA δ roots ν
    let Q := normalizedPrincipalSeries 𝓘(ℝ, E) B K m logA δ' roots ν
    ∃ T : Representation.Equiv P.toRepresentation Q.toRepresentation,
      (∀ f g, (T f).val.val g = e (f.val.val g)) ∧
      ∀ (X : ℂ ⊗[ℝ] GroupLieAlgebra 𝓘(ℝ, E) G) f,
        T (normalizedPrincipalSeriesLieAction 𝓘(ℝ, E) B K m logA δ roots ν X f) =
          normalizedPrincipalSeriesLieAction 𝓘(ℝ, E) B K m logA δ' roots ν X (T f) := by
  let σ := normalizedInducingRepresentation m logA δ roots ν
  let τ := normalizedInducingRepresentation m logA δ' roots ν
  let e' : Representation.Equiv σ τ := .mk e.toLinearEquiv (fun b ↦ by
    apply LinearMap.ext
    intro v
    let s := Complex.exp ((ν + (1 / 2 : ℝ) • (Algebra.linearMap ℝ ℂ).comp
      (∑ α ∈ roots, α)) (logA b).toAdd)
    change e.toLinearEquiv (s • δ (m b) v) = s • δ' (m b) (e v)
    rw [map_smul]
    exact congrArg (s • ·) (e.toIntertwiningMap.isIntertwining δ δ' (m b) v))
  exact exists_equiv_differentiatedInduction_of_inducing_equiv 𝓘(ℝ, E) K.subtype B.subtype e'

end Langlands.RealCoveringGroups
