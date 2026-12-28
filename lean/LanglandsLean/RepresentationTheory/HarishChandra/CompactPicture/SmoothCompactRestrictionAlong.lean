import LanglandsLean.RepresentationTheory.HarishChandra.Induction.CompactCoinductionExactness

/-! # Smooth compact restriction along the original subgroup maps -/

noncomputable section

open Representation
open scoped ContDiff Manifold

namespace Langlands.RealCoveringGroups

attribute [local instance] complexModuleReal complexModuleScalarTower

section Restriction

variable {B C K G V : Type*} [Group B] [Group C] [Group K] [Group G]
  [AddCommGroup V] [Module ℂ V]
  (j : B →* G) (u : K →* G) (i : C →* K) (r : C →* B) (σ : Representation ℂ B V)

local notation "τ" => (σ.comp r)

private def restrictCoinducedAlong (hcomm : ∀ c : C, u (i c) = j (r c)) :
    IntertwiningMap ((coind j σ).comp u) (coind i τ) where
  toLinearMap :=
    { toFun := fun f ↦ ⟨fun k ↦ f.val (u k), fun c k ↦ by
        change f.val (u (i c * k)) = σ (r c) (f.val (u k))
        rw [map_mul, hcomm]
        exact f.property (r c) (u k)⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  isIntertwining' k := by
    apply LinearMap.ext
    intro f
    apply Subtype.ext
    funext l
    change f.val (u l * u k) = f.val (u (l * k))
    rw [map_mul]

section Smooth

variable {EG HG EB HB EK HK : Type*}
  [TopologicalSpace G] [NormedAddCommGroup EG] [NormedSpace ℝ EG] [TopologicalSpace HG]
  {IG : ModelWithCorners ℝ EG HG} [ChartedSpace HG G] [LieGroup IG ∞ G]
  [TopologicalSpace B] [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
  {IB : ModelWithCorners ℝ EB HB} [ChartedSpace HB B]
  [TopologicalSpace K] [NormedAddCommGroup EK] [NormedSpace ℝ EK] [TopologicalSpace HK]
  {IK : ModelWithCorners ℝ EK HK} [ChartedSpace HK K] [LieGroup IK ∞ K]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1650000 in
/-- Smooth factor maps and the exact compact intersection give the literal
compact restriction isomorphism for the specified subgroup homomorphisms.

Blueprint: unitary_shimura.normalized_induction_stages
-/
theorem exists_equiv_smoothCompactRestrictionAlong
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V]
    [IsScalarTower ℝ ℂ V] [Module.Finite ℂ V]
    (σ : Representation ℂ B V)
    (hcomm : ∀ c : C, u (i c) = j (r c))
    (hinter : ∀ b k, j b = u k → ∃ c : C, r c = b ∧ i c = k)
    (hu : ContMDiff IK IG ∞ u)
    (b : G → B) (k : G → K) (hBK : ∀ g, j (b g) * u (k g) = g)
    (hb : ContMDiff IG IB ∞ b) (hk : ContMDiff IG IK ∞ k)
    (hσ : ContMDiff (IB.prod 𝓘(ℝ, V)) 𝓘(ℝ, V) ∞ (fun p : B × V ↦ σ p.1 p.2)) :
    let F := smoothFiniteCoinducedSubrepresentation IG u j σ
    let U := smoothLocallyFinitePart IK (coind i (σ.comp r))
    ∃ e : Representation.Equiv F.toRepresentation U.toRepresentation,
      ∀ (f : F.toSubmodule) (v : K), (e f).val.val v = f.val.val (u v) := by
  intro F U
  let R := restrictCoinducedAlong j u i r σ hcomm
  have hRi : Function.Injective R := by
    intro f f' h
    apply Subtype.ext
    funext g
    rw [← hBK g, f.property, f'.property]
    exact congrArg (fun z : coindV i (σ.comp r) ↦ σ (b g) (z.val (k g))) h
  have hval (w : coindV i (σ.comp r)) (d : B) (v : K) (g : G) (hg : j d * u v = g) :
      σ (b g) (w.val (k g)) = σ d (w.val v) := by
    have he := congrArg (fun x : G ↦ (j d)⁻¹ * x * (u (k g))⁻¹) ((hBK g).trans hg.symm)
    have h : j (d⁻¹ * b g) = u (v * (k g)⁻¹) := by
      simp only [map_mul, map_inv]
      simpa only [mul_assoc, mul_inv_cancel, mul_one, inv_mul_cancel_left] using he
    obtain ⟨c, hc, hc'⟩ := hinter _ _ h
    have hbc : d * r c = b g := by rw [hc, mul_inv_cancel_left]
    have hkc : i c * k g = v := by rw [hc', inv_mul_cancel_right]
    calc
      σ (b g) (w.val (k g)) = σ d (σ (r c) (w.val (k g))) := by
        rw [← Module.End.mul_apply, ← map_mul, hbc]
      _ = σ d (w.val (i c * k g)) := congrArg (σ d) (w.property c (k g)).symm
      _ = _ := by rw [hkc]
  let L (w : coindV i (σ.comp r)) : coindV j σ :=
    ⟨fun g ↦ σ (b g) (w.val (k g)), fun d g ↦ by
      have he : j (d * b g) * u (k g) = j d * g := by rw [map_mul, mul_assoc, hBK]
      change σ (b (j d * g)) (w.val (k (j d * g))) = σ d (σ (b g) (w.val (k g)))
      rw [hval w (d * b g) (k g) _ he, map_mul, Module.End.mul_apply]⟩
  have hRL (w : coindV i (σ.comp r)) : R (L w) = w := by
    apply Subtype.ext
    funext v
    change σ (b (u v)) (w.val (k (u v))) = w.val v
    have he : j 1 * u v = u v := by rw [map_one, one_mul]
    rw [hval w 1 v _ he, map_one, Module.End.one_apply]
  have hU := smoothLocallyFinitePart_coind_eq_smoothFiniteCoinduced IK i (σ.comp r)
  have hRU (f : F.toSubmodule) : R f.val ∈ U := by
    change R f.val ∈ smoothLocallyFinitePart IK (coind i (σ.comp r))
    rw [hU]
    exact ⟨f.property.1.comp hu, map_mem_kFiniteVectors R f.property.2⟩
  let A : F.toRepresentation.IntertwiningMap U.toRepresentation :=
    ⟨{ toFun := fun f ↦ ⟨R f.val, hRU f⟩
       map_add' := fun f f' ↦ Subtype.ext (map_add R f.val f'.val)
       map_smul' := fun c f ↦ Subtype.ext (map_smul R c f.val) },
      fun k₀ ↦ LinearMap.ext fun f ↦ Subtype.ext (R.isIntertwining _ _ k₀ f.val)⟩
  have hAi : Function.Injective A := fun f f' h ↦ Subtype.ext (hRi (congrArg Subtype.val h))
  have hAs : Function.Surjective A := by
    intro w
    have hw : w.val ∈ smoothFiniteCoinducedSubrepresentation IK (MonoidHom.id K) i (σ.comp r) := by
      rw [← hU]
      exact w.property
    let e := R.ofBijective ⟨hRi, fun w₀ ↦ ⟨L w₀, hRL w₀⟩⟩
    have he : e.symm w.val = L w.val :=
      e.injective ((e.apply_symm_apply w.val).trans (hRL w.val).symm)
    have hL : L w.val ∈ F :=
      ⟨hσ.comp (hb.prodMk (hw.1.comp hk)), he ▸ map_mem_kFiniteVectors e.symm.toIntertwiningMap hw.2⟩
    exact ⟨⟨L w.val, hL⟩, Subtype.ext (hRL w.val)⟩
  exact ⟨A.ofBijective ⟨hAi, hAs⟩, fun _ _ ↦ rfl⟩

omit [TopologicalSpace B] [LieGroup IK ∞ K] in
/-- A compact restriction equivalence realizes a Cartan intertwiner
as an orbit map in the original smooth induction.

Blueprint: unitary_shimura.normalized_induction_stages
-/
theorem exists_inducedCompactOrbit_of_restriction_equiv
    {U W : Type*} [AddCommGroup U] [Module ℂ U] [Module.Finite ℂ U]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedSpace ℂ W]
    [IsScalarTower ℝ ℂ W] [Module.Finite ℂ W]
    (σ : Representation ℂ B W)
    (μ : Representation ℂ K U) (hμ : IsSmoothFiniteRepresentation (I := IK) inferInstance μ)
    (a : IntertwiningMap (μ.comp i) (σ.comp r)) :
    let F := smoothFiniteCoinducedSubrepresentation IG u j σ
    let Q := smoothLocallyFinitePart IK (coind i (σ.comp r))
    ∀ e : Representation.Equiv F.toRepresentation Q.toRepresentation,
      (∀ f k, (e f).val.val k = f.val.val (u k)) →
      ∃ A : μ.IntertwiningMap F.toRepresentation,
        (∀ v k, (A v).val.val (u k) = a (μ k v)) ∧
        (∀ v, (A v).val.val 1 = a v) := by
  intro F Q e he
  let T := smoothCompactCoinducedIntertwiningEquiv i μ (σ.comp r) inferInstance hμ
  let D := T.symm a
  have hD (v : U) : (D v).val.val 1 = a v :=
    DFunLike.congr_fun (T.apply_symm_apply a) v
  let A := e.symm.toIntertwiningMap.comp D
  have horbit (v : U) (k : K) : (A v).val.val (u k) = a (μ k v) := by
    have h := congrArg (fun f : Q.toSubmodule ↦ f.val.val 1)
      (D.isIntertwining μ Q.toRepresentation k v)
    change (D (μ k v)).val.val 1 = (D v).val.val (1 * k) at h
    rw [one_mul, hD] at h
    have he' : e (A v) = D v := e.apply_symm_apply (D v)
    rw [← he, he', ← h]
  refine ⟨A, horbit, fun v ↦ ?_⟩
  simpa only [map_one, Module.End.one_apply] using horbit v 1

end Smooth

end Restriction

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1400000 in
/-- The smooth compact realization on a product of actual subgroup
pairs uses the product of their Cartan intersections.

Blueprint: unitary_shimura.normalized_induction_stages
-/
theorem exists_equiv_smoothCompactRestriction_piSubgroups
    {ι E F EB FB EK FK V : Type*} {G : ι → Type*} [∀ i, Group (G i)]
    [∀ i, TopologicalSpace (G i)]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace F]
    (I : ModelWithCorners ℝ E F) [ChartedSpace F (∀ i, G i)] [LieGroup I ∞ (∀ i, G i)]
    [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace FB]
    (IB : ModelWithCorners ℝ EB FB)
    [NormedAddCommGroup EK] [NormedSpace ℝ EK] [TopologicalSpace FK]
    (IK : ModelWithCorners ℝ EK FK)
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V]
    [IsScalarTower ℝ ℂ V] [Module.Finite ℂ V]
    (B K M : ∀ i, Subgroup (G i)) (hM : ∀ i, M i = B i ⊓ K i)
    [ChartedSpace FB (∀ i, B i)] [ChartedSpace FK (∀ i, K i)]
    [LieGroup IK ∞ (∀ i, K i)]
    (σ : Representation ℂ (∀ i, B i) V)
    (b : (∀ i, G i) → (∀ i, B i)) (k : (∀ i, G i) → (∀ i, K i))
    (hBK : ∀ g i, (b g i : G i) * (k g i : G i) = g i)
    (hb : ContMDiff I IB ∞ b) (hk : ContMDiff I IK ∞ k)
    (hσ : ContMDiff (IB.prod 𝓘(ℝ, V)) 𝓘(ℝ, V) ∞
      (fun p : (∀ i, B i) × V ↦ σ p.1 p.2)) :
    let j := MonoidHom.piMap (fun i ↦ (B i).subtype)
    let u := MonoidHom.piMap (fun i ↦ (K i).subtype)
    let mB := MonoidHom.piMap (fun i ↦ Subgroup.inclusion
      (show M i ≤ B i by rw [hM i]; exact inf_le_left))
    let mK := MonoidHom.piMap (fun i ↦ Subgroup.inclusion
      (show M i ≤ K i by rw [hM i]; exact inf_le_right))
    let P := smoothFiniteCoinducedSubrepresentation I u j σ
    let C := smoothLocallyFinitePart IK (coind mK (σ.comp mB))
    ContMDiff IK I ∞ u →
    ∃ e : Representation.Equiv P.toRepresentation C.toRepresentation,
      ∀ f v, (e f).val.val v = f.val.val (u v) := by
  intro j u mB mK P C hu
  apply exists_equiv_smoothCompactRestrictionAlong j u mK mB σ _ _ hu
    b k (fun g ↦ funext (hBK g)) hb hk hσ
  · intro c
    rfl
  · intro x y hxy
    have he (i : ι) : (x i : G i) = y i := congrFun hxy i
    let z (i : ι) : M i := ⟨x i, by
      rw [hM i]
      exact ⟨(x i).property, (he i).symm ▸ (y i).property⟩⟩
    exact ⟨z, funext fun i ↦ Subtype.ext rfl, funext fun i ↦ Subtype.ext (he i)⟩

end Langlands.RealCoveringGroups
