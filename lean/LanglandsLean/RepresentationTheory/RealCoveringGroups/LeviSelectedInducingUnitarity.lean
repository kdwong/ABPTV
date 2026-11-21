import LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizedPrincipalSeriesInducingEquiv
import LanglandsLean.RepresentationTheory.RealCoveringGroups.DistinguishedFiniteIndexEmbedding
import LanglandsLean.RepresentationTheory.RealCoveringGroups.LeviDistinguishedProductUnitarity
import LanglandsLean.RepresentationTheory.RealCoveringGroups.LeviProductCompactOccurrence
import LanglandsLean.RepresentationTheory.RealCoveringGroups.DistinguishedCompactRealization
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SmoothCompactRestrictionAlong

/-! # The distinguished Levi constituent selected by an inducing summand -/

noncomputable section

open Representation
open scoped ContDiff Manifold LieGroup TensorProduct

namespace Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing

local instance selectedInducingNumeratorAddCommGroup
    {K g V : Type*} [Group K] [LieRing g] [LieAlgebra ℂ g]
    [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ K V}
    {d : g →ₗ⁅ℂ⁆ Module.End ℂ V} (S : Submodule (jointActionAlgebra ρ d) V) :
    AddCommGroup S := Submodule.addCommGroup (R := jointActionAlgebra ρ d) S

local instance selectedInducingRegularity : ENat.LEInfty (minSmoothness ℝ 3) :=
  ⟨by rw [minSmoothness_of_isRCLikeNormedField]; exact ENat.LEInfty.out⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3100000 in
/-- A distinguished product constituent in a split inducing summand decides
unitarizability of the original distinguished Levi constituent. The compact
lift is identified with the chosen summand by evaluation at the identity.

Blueprint: unitary_shimura.tensor_product_unitarity
-/
theorem isUnitarizableDistinguishedConstituent_iff_of_selected_inducing_summand
    {E F G B K K' L V U U' W : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]
    [TopologicalSpace F] (I : ModelWithCorners ℝ E F)
    [Group G] [TopologicalSpace G] [ChartedSpace F G] [LieGroup I ∞ G]
    [Group B] [Group K] [Group K'] [LieRing L] [LieAlgebra ℝ L]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] [Nontrivial W]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedSpace ℂ U]
    [IsScalarTower ℝ ℂ U] [Module.Finite ℂ U]
    [NormedAddCommGroup U'] [NormedSpace ℝ U'] [NormedSpace ℂ U']
    [IsScalarTower ℝ ℂ U'] [Module.Finite ℂ U'] [Nontrivial U']
    (iG : K' →* G) (jG : B →* G)
    (hBK : ∀ g : G, ∃ b k, jG b * iG k = g)
    (τ : Representation ℂ B U) (σ : Representation ℂ B U')
    (F₁ : σ.IntertwiningMap τ) (R : τ.IntertwiningMap σ)
    (hRF : Function.LeftInverse R F₁)
    (ρ : Representation ℂ K V) (d : (ℂ ⊗[ℝ] L) →ₗ⁅ℂ⁆ Module.End ℂ V)
    (adj : K → L →ₗ[ℝ] L)
    (hcov : ∀ k X v, ρ k (d X v) =
      d (TensorProduct.map (LinearMap.id : ℂ →ₗ[ℝ] ℂ) (adj k) X) (ρ k v))
    (H : Subgroup K) [H.FiniteIndex] (p : K' →* H) (hp : Function.Surjective p)
    (r : GroupLieAlgebra I G ≃ₗ⁅ℝ⁆ L)
    (t : (ℂ ⊗[ℝ] GroupLieAlgebra I G) ≃ₗ⁅ℂ⁆ (ℂ ⊗[ℝ] L))
    (ht : ∀ X, t (1 ⊗ₜ[ℝ] X) = 1 ⊗ₜ[ℝ] r X)
    (κ : Representation ℂ K U) (hD : HasDistinguishedJointTypeSubquotient κ ρ d)
    (μ : Representation ℂ K' U')
    (b : μ.IntertwiningMap (κ.comp (H.subtype.comp p))) (hb : Function.Injective b)
    (S : Submodule (jointActionAlgebra ρ d) V)
    (N : Submodule (jointActionAlgebra ρ d) S)
    (hs : IsSimpleModule (jointActionAlgebra ρ d) (S ⧸ N))
    (f : κ.IntertwiningMap (algebraActionRepresentation (jointActionCompactHom ρ d) S))
    (hf : Function.Injective (fun v ↦ N.mkQ (f v)))
    (π : Representation ℂ K' W)
    (s : (ℂ ⊗[ℝ] GroupLieAlgebra I G) →ₗ⁅ℂ⁆ Module.End ℂ W) :
    let P := smoothFiniteCoinducedSubrepresentation I iG jG σ
    let Q := smoothFiniteCoinducedSubrepresentation I iG jG τ
    let : AddCommGroup P.toSubmodule := Submodule.addCommGroup (R := ℂ) P.toSubmodule
    let dP := differentiatedInducedAction (I := I) iG jG σ
    let dQ := differentiatedInducedAction (I := I) iG jG τ
    ∀ (e : Representation.Equiv (ρ.comp (H.subtype.comp p)) Q.toRepresentation)
      (F' : μ.IntertwiningMap P.toRepresentation),
      (∀ X v, e (d (t X) v) = dQ X (e v)) →
      (∀ v, (e ((f v : S) : V)).val.val 1 = v) →
      (∀ v, F₁ ((F' v).val.val 1) = b v) →
      HasDistinguishedJointTypeSubquotient μ P.toRepresentation dP →
      IsSimpleJointTypeSubquotient P.toRepresentation dP μ π s →
      (IsUnitarizableDistinguishedConstituent ρ d κ ↔ IsUnitarizable π (realLieAction s)) := by
  intro P Q instP dP dQ e F' he hfEval hF' hDP hW
  obtain ⟨i, R', hRi, hi, _, hiL, hRL⟩ := exists_split_differentiatedInduction_over_equiv
    I iG jG ρ d (H.subtype.comp p) t.toLieHom F₁ R hRF e he
  let κS := algebraActionRepresentation (jointActionCompactHom ρ d) S
  let f' : IntertwiningMap (κ.comp (H.subtype.comp p)) (κS.comp (H.subtype.comp p)) :=
    ⟨f.toLinearMap, fun k ↦ f.isIntertwining' (H.subtype (p k))⟩
  let a := f'.comp b
  let n : IntertwiningMap (κS.comp (H.subtype.comp p)) (ρ.comp (H.subtype.comp p)) :=
    ⟨S.subtype.restrictScalars ℂ, fun _ ↦ rfl⟩
  let u := e.toIntertwiningMap.comp (n.comp a)
  let v := e.toIntertwiningMap.comp (i.comp F')
  have h₁ (x : U') : (u x).val.val 1 = (v x).val.val 1 :=
    (hfEval (b x)).trans ((hi (F' x) 1).trans (hF' x)).symm
  have eval (A : μ.IntertwiningMap Q.toRepresentation) (x : U') (k : K') :
      (A (μ k x)).val.val 1 = (A x).val.val (iG k) := by
    have h := congrArg (fun y : Q.toSubmodule ↦ y.val.val 1) (A.isIntertwining _ _ k x)
    change (A (μ k x)).val.val 1 = (A x).val.val (1 * iG k) at h
    simpa only [one_mul] using h
  have hEq (x : U') : u x = v x := by
    apply Subtype.ext
    apply Subtype.ext
    funext g
    obtain ⟨c, k, rfl⟩ := hBK g
    rw [(u x).val.property c (iG k), (v x).val.property c (iG k),
      ← eval u x k, ← eval v x k, h₁]
  have hmem (x : U') : ((a x : S) : V) ∈ i.toLinearMap.range := by
    exact ⟨F' x, (e.injective (hEq x)).symm⟩
  have ha : ∃ x, N.mkQ (a x) ≠ 0 := by
    obtain ⟨x, hx⟩ := exists_ne (0 : U')
    have hinj : Function.Injective (fun y ↦ N.mkQ (a y)) := hf.comp hb
    have hzero : N.mkQ (a 0) = 0 := by rw [map_zero, map_zero]
    exact ⟨x, fun hz ↦ hx (hinj (hz.trans hzero.symm))⟩
  obtain ⟨j, hj, hjL⟩ := exists_jointEmbedding_of_selected_summand_finiteIndex
    ρ d H (fun k ↦ TensorProduct.map (LinearMap.id : ℂ →ₗ[ℝ] ℂ) (adj k)) hcov S N hs
    p hp t.toLieHom t.surjective P.toRepresentation dP i R' hRi hiL hRL μ a ha hmem hDP π s hW
  let fQ : κ.IntertwiningMap
      (algebraActionRepresentation (jointActionCompactHom ρ d) (S ⧸ N)) :=
    ⟨(N.mkQ.restrictScalars ℂ).comp f.toLinearMap, fun k ↦ LinearMap.ext fun x ↦ by
      change N.mkQ (f (κ k x)) = jointActionCompactHom ρ d k • N.mkQ (f x)
      rw [← (N.mkQ.map_smul (jointActionCompactHom ρ d k) (f x))]
      exact congrArg N.mkQ (f.isIntertwining _ _ k x)⟩
  have hfQ : fQ ≠ 0 := by
    obtain ⟨x, hx⟩ := ha
    intro h
    exact hx (DFunLike.congr_fun h (b x))
  apply isUnitarizableDistinguishedConstituent_iff_of_finiteIndex_embedding ρ d H p hp
    r.toLieHom r.surjective adj hcov κ hD S N hs fQ hfQ π (realLieAction s) j hj
  intro X x
  change j (s (1 ⊗ₜ[ℝ] X) x) =
    jointActionModuleLieHom ρ d (S ⧸ N) (1 ⊗ₜ[ℝ] r X) (j x)
  exact (hjL (1 ⊗ₜ[ℝ] X) x).trans
    (congrArg (fun Y ↦ jointActionModuleLieHom ρ d (S ⧸ N) Y (j x)) (ht X))

attribute [local instance] complexModuleReal complexModuleScalarTower

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2800000 in
/-- A normalized ambient compact orbit and the compact realization of
the selected product give the two compatible occurrences in the
finite-index comparison. The product multiplicity follows from
irreducibility on the product Cartan.

Blueprint: unitary_shimura.tensor_product_unitarity
-/
theorem isUnitarizableDistinguishedConstituent_iff_of_compatible_compact_orbits
    {E F G B K K' M' L V U U' W : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]
    [TopologicalSpace F] (I : ModelWithCorners ℝ E F)
    [Group G] [TopologicalSpace G] [ChartedSpace F G] [LieGroup I ∞ G]
    [Group B] [Group K] [Group K'] [Group M'] [LieRing L] [LieAlgebra ℝ L]
    {E₀ F₀ E' F' : Type*}
    [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [TopologicalSpace F₀]
    (I₀ : ModelWithCorners ℝ E₀ F₀)
    [TopologicalSpace K] [ChartedSpace F₀ K] [IsTopologicalGroup K] [T2Space K] [CompactSpace K]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace F']
    (I' : ModelWithCorners ℝ E' F')
    [TopologicalSpace K'] [ChartedSpace F' K'] [IsTopologicalGroup K'] [T2Space K'] [CompactSpace K']
    [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]
    [AddCommGroup W] [Module ℂ W] [Nontrivial W]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedSpace ℂ U]
    [IsScalarTower ℝ ℂ U] [Module.Finite ℂ U]
    [NormedAddCommGroup U'] [NormedSpace ℝ U'] [NormedSpace ℂ U']
    [IsScalarTower ℝ ℂ U'] [Module.Finite ℂ U'] [Nontrivial U']
    (iG : K' →* G) (jG : B →* G)
    (hBK : ∀ g : G, ∃ b k, jG b * iG k = g)
    (mK : M' →* K') (mB : M' →* B)
    (τ : Representation ℂ B U) (σ : Representation ℂ B U')
    (F₁ : σ.IntertwiningMap τ) (R : τ.IntertwiningMap σ)
    (hRF : Function.LeftInverse R F₁)
    (ρ : Representation ℂ K V) (d : (ℂ ⊗[ℝ] L) →ₗ⁅ℂ⁆ Module.End ℂ V)
    (adj : K → L →ₗ[ℝ] L)
    (hcov : ∀ k X v, ρ k (d X v) =
      d (TensorProduct.map (LinearMap.id : ℂ →ₗ[ℝ] ℂ) (adj k) X) (ρ k v))
    (H : Subgroup K) [H.FiniteIndex] (p : K' →* H) (hp : Function.Surjective p)
    (r : GroupLieAlgebra I G ≃ₗ⁅ℝ⁆ L)
    (t : (ℂ ⊗[ℝ] GroupLieAlgebra I G) ≃ₗ⁅ℂ⁆ (ℂ ⊗[ℝ] L))
    (ht : ∀ X, t (1 ⊗ₜ[ℝ] X) = 1 ⊗ₜ[ℝ] r X)
    (κ : Representation ℂ K U) [IsIrreducible κ]
    (hκ : IsSmoothFiniteRepresentation (I := I₀) inferInstance κ)
    (hρ : IsSmoothLocallyFinite (I := I₀) ρ)
    (hD : HasDistinguishedJointTypeSubquotient κ ρ d)
    (A : κ.IntertwiningMap ρ)
    (hm : Module.finrank ℂ (κ.IntertwiningMap ρ) = 1)
    (μ : Representation ℂ K' U') [IsIrreducible (μ.comp mK)]
    (hμ : IsSmoothFiniteRepresentation (I := I') inferInstance μ)
    (hC : σ.comp mB = μ.comp mK)
    (b : μ.IntertwiningMap (κ.comp (H.subtype.comp p))) (hb : Function.Injective b)
    (hFb : F₁.toLinearMap = b.toLinearMap)
    (π : Representation ℂ K' W)
    (s : (ℂ ⊗[ℝ] GroupLieAlgebra I G) →ₗ⁅ℂ⁆ Module.End ℂ W) :
    let P := smoothFiniteCoinducedSubrepresentation I iG jG σ
    let Q := smoothFiniteCoinducedSubrepresentation I iG jG τ
    let C := smoothLocallyFinitePart I' (coind mK (σ.comp mB))
    let : AddCommGroup P.toSubmodule := Submodule.addCommGroup (R := ℂ) P.toSubmodule
    let dP := differentiatedInducedAction (I := I) iG jG σ
    let dQ := differentiatedInducedAction (I := I) iG jG τ
    ∀ (e : Representation.Equiv (ρ.comp (H.subtype.comp p)) Q.toRepresentation)
      (eC : Representation.Equiv P.toRepresentation C.toRepresentation),
      (∀ X v, e (d (t X) v) = dQ X (e v)) →
      (∀ v, (e (A v)).val.val 1 = v) →
      (∀ w k', (eC w).val.val k' = w.val.val (iG k')) →
      IsSimpleJointTypeSubquotient P.toRepresentation dP μ π s →
      (IsUnitarizableDistinguishedConstituent ρ d κ ↔ IsUnitarizable π (realLieAction s)) := by
  intro P Q C instP dP dQ e eC he hAeval heC hW
  let : Nontrivial κ.asModule := IsSimpleModule.nontrivial (MonoidAlgebra ℂ K) κ.asModule
  let : Nontrivial U := κ.asModuleEquiv.symm.toEquiv.nontrivial
  have hA : A ≠ 0 := by
    intro hz
    obtain ⟨v, hv⟩ := exists_ne (0 : U)
    have hzv : A v = 0 := DFunLike.congr_fun hz v
    have hz' : (e (A v)).val.val 1 = 0 := by rw [hzv, map_zero]; rfl
    exact hv ((hAeval v).symm.trans hz')
  obtain ⟨S, N, f, hs, hfA, hf⟩ :=
    exists_distinguishedJointNumerator_lift_of_occurrence ρ d κ hκ hρ hD A hA hm
  let T := smoothCompactCoinducedIntertwiningEquiv mK μ (σ.comp mB) inferInstance hμ
  have hfin : Module.finrank ℂ (μ.IntertwiningMap C.toRepresentation) = 1 := by
    refine T.finrank_eq.trans ?_
    rw [hC]
    exact IsIrreducible.finrank_intertwiningMap_self _
  have hDP : HasDistinguishedJointTypeSubquotient μ P.toRepresentation dP :=
    hasDistinguishedJointTypeSubquotient_of_compact_equiv dP eC.symm hμ
      (isSmoothLocallyFinite_smoothLocallyFinitePart _) hfin
  let c : IntertwiningMap (μ.comp mK) (σ.comp mB) :=
    ⟨LinearMap.id, fun x ↦ by rw [hC, LinearMap.id_comp, LinearMap.comp_id]⟩
  obtain ⟨A', _, hA'⟩ := exists_inducedCompactOrbit_of_restriction_equiv
    (IG := I) (IK := I') jG iG mK mB σ μ hμ c eC heC
  exact isUnitarizableDistinguishedConstituent_iff_of_selected_inducing_summand
    I iG jG hBK τ σ F₁ R hRF ρ d adj hcov H p hp r t ht κ hD μ b hb
    S N hs f hf π s e A' he (fun v ↦ by rw [hfA]; exact hAeval v)
    (fun v ↦ by rw [hA']; exact LinearMap.congr_fun hFb v) hDP hW

end Langlands.RealCoveringGroups
