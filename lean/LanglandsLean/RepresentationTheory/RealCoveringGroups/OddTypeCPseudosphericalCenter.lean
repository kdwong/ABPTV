import LanglandsLean.AlgebraicGroups.RootData.TypeCShortRootTransport
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PseudosphericalNormalizedTransport
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ProjectedCartanSignGeneration
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CentralCharacterExtensionCount

/-!
# The short-root endpoint complement in odd symplectic rank

The home node is `unitary_shimura.odd_type_c_pseudospherical_center_complement`.
-/

noncomputable section

open scoped BigOperators

namespace Langlands.RealCoveringGroups

private def addSumToCoordinates {I : Type*} [Fintype I] :
    (I → ZMod 2) →ₗ[ZMod 2] (I → ZMod 2) where
  toFun x i := (∑ j, x j) + x i
  map_add' x y := by
    ext i
    simp only [Pi.add_apply, Finset.sum_add_distrib]
    ac_rfl
  map_smul' c x := by
    ext i
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [← Finset.mul_sum, mul_add]

private theorem addSumToCoordinates_involutive {I : Type*} [Fintype I]
    (hI : Even (Fintype.card I)) :
    Function.Involutive (addSumToCoordinates (I := I)) := by
  intro x
  ext i
  have hz : ∀ y : ZMod 2, y + y = 0 := by decide
  change (∑ j : I, ((∑ k : I, x k) + x j)) + ((∑ k : I, x k) + x i) = x i
  have hcard : (Fintype.card I : ZMod 2) = 0 := hI.natCast_zmod_two
  simp [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hcard, ← add_assoc, hz]

/-- An even family of involutions whose sign vectors have zero diagonal
and all other entries equal to one complements the common sign kernel,
provided the involutions generate the specified subgroup.

Blueprint: unitary_shimura.odd_type_c_pseudospherical_center_complement
-/
theorem isCompl_ker_of_even_offDiagonal_signs
    {I H : Type*} [Fintype I] [DecidableEq I] [CommGroup H]
    (hI : Even (Fintype.card I)) (q : H →* Multiplicative (I → ZMod 2))
    (g : I → H) (hsq : ∀ i, g i ^ 2 = 1)
    (hentry : ∀ i j, (q (g i)).toAdd j = if j = i then 0 else 1) :
    IsCompl q.ker (Subgroup.closure (Set.range g)) := by
  let T : (I → ZMod 2) →ₗ[ZMod 2] (I → ZMod 2) := addSumToCoordinates
  have hT : Function.Involutive T := addSumToCoordinates_involutive hI
  let q' := T.toAddMonoidHom.toMultiplicative.comp q
  have hker : q'.ker = q.ker := by
    ext x
    change T (q x).toAdd = 0 ↔ (q x).toAdd = 0
    constructor
    · intro h
      exact hT.injective (h.trans T.map_zero.symm)
    · intro h
      rw [h, T.map_zero]
  have hunit (i : I) : (q' (g i)).toAdd = Pi.single i 1 := by
    apply hT.injective
    change T (T (q (g i)).toAdd) = T (Pi.single i 1)
    rw [hT]
    ext j
    let v : I → ZMod 2 := Pi.single i 1
    change (q (g i)).toAdd j = (∑ k, v k) + v j
    have hv : ∑ k, v k = 1 := Fintype.sum_pi_single' i 1
    rw [hv, hentry]
    by_cases h : j = i
    · subst j
      simp [v, show (1 : ZMod 2) + 1 = 0 by decide]
    · simp [v, h]
  let L := Subgroup.closure (Set.range g)
  have hlin : LinearIndependent (ZMod 2) (fun i ↦ (q' (g i)).toAdd) := by
    have he (i : I) : (q' (g i)).toAdd = Pi.basisFun (ZMod 2) I i := by
      rw [Pi.basisFun_apply, hunit]
    simp only [he]
    exact (Pi.basisFun (ZMod 2) I).linearIndependent
  have hdis : Disjoint L q'.ker :=
    disjoint_closure_ker_of_independent_involutions g hsq q' hlin
  have hmap : L.map q' = ⊤ := by
    rw [MonoidHom.map_closure, ← Set.range_comp]
    have hr : Set.range ((q' : H → Multiplicative (I → ZMod 2)) ∘ g) =
        Set.range (fun i ↦ Multiplicative.ofAdd (Pi.single i 1)) := by
      congr 1
      funext i
      exact hunit i
    rw [hr]
    apply top_unique
    intro x _
    let U := Subgroup.closure (Set.range (fun i : I ↦ Multiplicative.ofAdd (Pi.single i (1 : ZMod 2))))
    have hx : (∏ i : I, Multiplicative.ofAdd (Pi.single i (x.toAdd i))) = x := by
      change Multiplicative.ofAdd (∑ i, Pi.single i (x.toAdd i)) = x
      apply congrArg Multiplicative.ofAdd
      ext j
      rw [Finset.sum_apply, Fintype.sum_pi_single]
      rfl
    rw [← hx]
    apply U.prod_mem
    intro i _
    have hvalues : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
    rcases hvalues (x.toAdd i) with h | h
    · rw [h, Pi.single_zero]
      exact U.one_mem
    · rw [h]
      exact Subgroup.subset_closure ⟨i, rfl⟩
  have hrange : q'.range = ⊤ := top_unique (hmap ▸ Subgroup.map_le_range q' L)
  have hzero : q'.ker.map q' = ⊥ := (Subgroup.map_eq_bot_iff q'.ker).mpr le_rfl
  rw [← hker]
  exact isCompl_of_projected_complement q' q'.ker L le_rfl hdis
    (by rw [hzero, bot_sup_eq, hmap, hrange]) (by rw [hzero]; exact disjoint_bot_left)

end Langlands.RealCoveringGroups


open Langlands.RootData TauCeti.DynkinType

namespace Langlands.RealCoveringGroups

section NormalizedFamily

open LieAlgebra LieModule Matrix
open scoped ContDiff Manifold BigOperators Classical

variable {EG HG G E : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  [CompleteSpace EG] [FiniteDimensional ℝ EG] [TopologicalSpace HG]
  {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G]
  [BoundarylessManifold IG G] [T2Space G]
  [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {C : RealCoveringGroup.AlgebraicDoubleCover G E} {B M : Subgroup G}
  {θ : MulAut G} {hθ : ContMDiff IG IG ∞ θ} {hθi : ContMDiff IG IG ∞ θ.symm}

local notation "K̃[" c "," t "]" =>
  RealCoveringGroup.AlgebraicDoubleCover.preimage c (cartanFixedSubgroup t)

variable {EK HK : Type*} [NormedAddCommGroup EK] [NormedSpace ℝ EK]
  [TopologicalSpace HK] {IK : ModelWithCorners ℝ EK HK}
  [ChartedSpace HK K̃[C, θ]] [LieGroup IK ∞ K̃[C, θ]] [CompactSpace K̃[C, θ]]
  {EA HA : Type*} [NormedAddCommGroup EA] [NormedSpace ℝ EA] [CompleteSpace EA]
  [TopologicalSpace HA] {IA : ModelWithCorners ℝ EA HA}
  [ChartedSpace HA (borelThetaIntersection θ B)] [LieGroup IA ∞ (borelThetaIntersection θ B)]

local instance : LieGroup IG (minSmoothness ℝ 3) G :=
  LieGroup.of_le (n := ∞) (by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact ENat.LEInfty.out)

local instance : FiniteDimensional ℝ (GroupLieAlgebra IG G) := by
  change FiniteDimensional ℝ EG
  infer_instance

variable {a : LieSubalgebra ℝ (GroupLieAlgebra IG G)} [a.IsCartanSubalgebra]
  {φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ GroupLieAlgebra IG G}
  {γ : a.root → ℝ → K̃[C, θ]}
  (hR : IsNormalizedRootFamily (IG := IG) (IK := IK) (IA := IA)
    C B (cartanFixedSubgroup θ) M θ hθ hθi a φ γ)
  (f : a.root → RealCoveringGroup.RealSL 2 →* G)
  (hf : ∀ α, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) IG ∞ (f α))
  (hdf : ∀ α (X : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ × ℝ) (RealCoveringGroup.RealSL 2)),
    mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) IG (f α) 1 X = φ α (sl2TangentLieEquiv X))

variable [IsKilling ℝ (GroupLieAlgebra IG G)]
  [IsTriangularizable ℝ a (GroupLieAlgebra IG G)]
  (hp : IsCoveringMap (C.proj : E → G))
  (ha : ∀ h : a, mulAutDifferential θ hθ hθi (h : GroupLieAlgebra IG G) = -h)
  {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
  (ρ : G →* Aˣ) (hρ : ContMDiff IG 𝓘(ℝ, A) ∞ ρ) (hρi : Function.Injective ρ)

local instance : HasCentralRadical ℝ (GroupLieAlgebra IG G) :=
  hasCentralRadical_of_radical_le ℝ _ (by rw [radical_eq_bot]; exact bot_le)

include f hf hdf hp ha ρ hρ hρi

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 5500000 in
/-- In odd symplectic rank, the involutive endpoints generate a
complement to the global center in the covering Cartan center.

Blueprint: unitary_shimura.odd_type_c_pseudospherical_center_complement
-/
theorem isCompl_globalCenter_odd_typeC_shortEndpoints
    [T2Space E] [ConnectedSpace E]
    (hi : ContMDiff IK IG ∞ (C.proj.comp (K̃[C, θ]).subtype))
    (hAcomm : ∀ u v : borelThetaIntersection θ B, Commute (u : G) (v : G))
    (hEM : Subgroup.center E ≤ C.preimage M)
    (hgen : Subgroup.closure (Set.range (prescribedRootElements hR)) = ⊤)
    {n : ℕ} (hn : Even n)
    (e : a.root ≃ TypeCIndex (n + 1))
    (href : ∀ α β, e ((IsKilling.rootSystem a).reflectionPerm α β) =
      typeCReflection (e α) (e β))
    (hparity : ∀ α β : a.root,
      LieGroups.lieAdjoint (I := IG) (C.proj (prescribedRootElements hR β : E))
        (normalizedRootGenerator (φ α)) =
          if Even (typeCPair (e α) (e β))
          then normalizedRootGenerator (φ α) else -normalizedRootGenerator (φ α))
    (hsq : ∀ α, (prescribedRootElements hR α : E) ^ 2 = 1 ↔ (e α).1 ≠ (e α).2.1) :
    let D := C.preimage M
    let j := (Subgroup.inclusion hEM).codRestrict (Subgroup.center D) (fun x ↦ by
      rw [Subgroup.mem_center_iff]
      intro y
      exact Subtype.ext ((Subgroup.mem_center_iff.mp x.property) (y : E)))
    let m := fun α : {α : a.root // (prescribedRootElements hR α : E) ^ 2 = 1} ↦
      (⟨prescribedRootElements hR α.val, Subgroup.mem_center_iff.mpr fun y ↦
        (commute_prescribedRootElements_iff_lieAdjoint hR hp hi ha hAcomm y α.val).mpr
          (Or.inl α.property)⟩ : Subgroup.center D)
    IsCompl j.range (Subgroup.closure (Set.range m)) := by
  classical
  intro D j m
  let Z := Subgroup.center D
  let : CommGroup Z :=
    { (inferInstance : Group Z) with
      mul_comm x y := Subtype.ext ((Subgroup.mem_center_iff.mp y.property) (x : D)) }
  let p := (preimageCover C M).proj
  let s (i : TypeCIndex (n + 1)) := e.symm i
  have hσ' (i : TypeCIndex (n + 1)) :=
    exists_normalizedRootGenerator_signHom hR ha hAcomm (s i)
  let σ (i : TypeCIndex (n + 1)) : D →* Multiplicative (ZMod 2) :=
    (Classical.choose (hσ' i)).comp p
  have hσ (i : TypeCIndex (n + 1)) (x : D) :
      σ i x = 1 ↔ LieGroups.lieAdjoint (I := IG) (C.proj (x : E))
        (normalizedRootGenerator (φ (s i))) = normalizedRootGenerator (φ (s i)) :=
    Classical.choose_spec (hσ' i) (p x)
  have hsign (i : TypeCIndex (n + 1)) (β : a.root) :
      (σ i (prescribedRootElements hR β)).toAdd = (typeCPair i (e β) : ZMod 2) := by
    have heq : ∀ a b : ZMod 2, (a = 0 ↔ b = 0) → a = b := by decide
    have hne : -normalizedRootGenerator (φ (s i)) ≠ normalizedRootGenerator (φ (s i)) := by
      let v := normalizedRootGenerator (φ (s i))
      intro h
      change -v = v at h
      have hv : (2 : ℝ) • v = 0 := by
        simpa only [neg_add_cancel, two_smul] using (congrArg (fun w ↦ w + v) h).symm
      exact (normalizedRootGenerator_ne_zero (φ (s i)) (hR.2.2.2.2.2 (s i)).1.2.1)
        ((smul_eq_zero.mp hv).resolve_left (by norm_num))
    apply heq
    change σ i (prescribedRootElements hR β) = 1 ↔ _
    rw [hσ, hparity, show e (s i) = i from e.apply_symm_apply i,
      ZMod.intCast_eq_zero_iff_even]
    by_cases he : Even (typeCPair i (e β))
    · simp [he]
    · simpa only [if_neg he] using (iff_of_false hne he)
  have hsum (a b : Fin (n + 1)) (t : Bool) :
      σ (a, b, t) = σ (0, a, false) * σ (0, b, false) := by
    apply MonoidHom.eq_of_eqOn_dense hgen
    rintro _ ⟨β, rfl⟩
    change (σ (a, b, t) (prescribedRootElements hR β)).toAdd =
      (σ (0, a, false) (prescribedRootElements hR β)).toAdd +
        (σ (0, b, false) (prescribedRootElements hR β)).toAdd
    rw [hsign, hsign, hsign]
    obtain ⟨c, d, u⟩ := e β
    exact typeC_pairing_mod_two_add 0 a b c d t u
  have hzero : σ (0, 0, false) = 1 := by
    apply MonoidHom.eq_of_eqOn_dense hgen
    rintro _ ⟨β, rfl⟩
    change (σ (0, 0, false) (prescribedRootElements hR β)).toAdd = 0
    rw [hsign]
    obtain ⟨c, d, u⟩ := e β
    exact typeC_long_pairing_mod_two 0 c d false u
  let q : Z →* Multiplicative (Fin n → ZMod 2) :=
    { toFun := fun x ↦ Multiplicative.ofAdd fun i : Fin n ↦ (σ (0, i.succ, false) (x : D)).toAdd
      map_one' := by
        change Multiplicative.ofAdd (fun i : Fin n ↦ (σ (0, i.succ, false) (1 : D)).toAdd) = 1
        simp only [map_one]
        rfl
      map_mul' := fun x y ↦ by
        change Multiplicative.ofAdd (fun i : Fin n ↦ (σ (0, i.succ, false) ((x : D) * (y : D))).toAdd) = _
        simp only [map_mul]
        rfl }
  have hker (x : Z) : ((x : D) : E) ∈ Subgroup.center E ↔ x ∈ q.ker := by
    rw [mem_global_center_iff_fixes_normalized_generators hR hp hAcomm]
    have hx : (∀ α : a.root, LieGroups.lieAdjoint (I := IG) (C.proj ((x : D) : E))
        (normalizedRootGenerator (φ α)) = normalizedRootGenerator (φ α)) ↔
        ∀ i : TypeCIndex (n + 1), σ i (x : D) = 1 := by
      constructor
      · exact fun h i ↦ (hσ i _).mpr (h (s i))
      · intro h α
        simpa only [s, e.symm_apply_apply] using (hσ (e α) _).mp (h (e α))
    rw [hx]
    change (∀ i, σ i (x : D) = 1) ↔ (q x).toAdd = 0
    constructor
    · intro h
      funext i
      exact congrArg Multiplicative.toAdd (h (0, i.succ, false))
    · intro h i
      obtain ⟨a, b, t⟩ := i
      have hstar (a : Fin (n + 1)) : σ (0, a, false) (x : D) = 1 := by
        refine Fin.cases ?_ (fun j ↦ ?_) a
        · rw [hzero]
          rfl
        · exact congrFun h j
      rw [hsum]
      change σ (0, a, false) (x : D) * σ (0, b, false) (x : D) = 1
      rw [hstar, hstar, mul_one]
  have hH : j.range = q.ker := by
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      exact (hker (j z)).mp z.property
    · intro hx
      refine ⟨⟨((x : D) : E), (hker x).mpr hx⟩, ?_⟩
      exact Subtype.ext (Subtype.ext rfl)
  have hshort (i : TypeCIndex (n + 1)) (h : i.1 ≠ i.2.1) :
      (prescribedRootElements hR (s i) : E) ^ 2 = 1 :=
    (hsq _).mpr (by simpa only [s, e.apply_symm_apply] using h)
  let m' (i : TypeCIndex (n + 1)) : Z := if h : i.1 ≠ i.2.1 then m ⟨s i, hshort i h⟩ else 1
  have hm' (i : TypeCIndex (n + 1)) (h : i.1 ≠ i.2.1) :
      (((m' i : Z) : D) : E) = (prescribedRootElements hR (s i) : E) := by
    simp only [m', dif_pos h]
    rfl
  have hm'D (i : TypeCIndex (n + 1)) (h : i.1 ≠ i.2.1) :
      (m' i : D) = prescribedRootElements hR (s i) := Subtype.ext (hm' i h)
  have hrotate (i k : TypeCIndex (n + 1)) (hk : k.1 ≠ k.2.1) :
      let l := typeCReflection i k
      l.1 ≠ l.2.1 ∧
        ((m' l : D) : E) = ((γ (s i) (Real.pi / 2) : K̃[C, θ]) : E) *
          ((m' k : D) : E) * ((γ (s i) (Real.pi / 2) : K̃[C, θ]) : E)⁻¹ := by
    intro l
    let r := (IsKilling.rootSystem a).reflectionPerm (s i) (s k)
    have hr : e r = l := by simp only [r, l, href, s, e.apply_symm_apply]
    have hk' : prescribedRootElements hR (s k) ^ 2 = 1 := Subtype.ext (hshort k hk)
    have hr' := (prescribedRootElements_sq_reflectionPerm
      hR f hf hdf hp ha ρ hρ hρi (s k) (s i)).trans hk'
    have hl : l.1 ≠ l.2.1 := hr ▸ (hsq r).mp (congrArg (fun y : D ↦ (y : E)) hr')
    refine ⟨hl, ?_⟩
    rw [hm' l hl, hm' k hk]
    have he : s l = r := by rw [← hr]; exact e.symm_apply_apply _
    rw [he]
    exact prescribedRootElements_reflectionPerm_of_involutive
      hR f hf hdf hp ha ρ hρ hρi (s k) (s i) hk'
  have hinv (a b c : Fin (n + 1)) (t : Bool) (hk : b ≠ c) :
      m' (typeCReflection (a, a, false) (b, c, t)) = m' (b, c, t) := by
    obtain ⟨_, h⟩ := hrotate (a, a, false) (b, c, t) hk
    have hc := commute_rootRotation_of_mem_coveringCartan_center
      hR hp hi ha hAcomm (m' (b, c, t) : D) (m' (b, c, t)).property (s (a, a, false))
      (by intro hs; exact ((hsq _).mp hs) (by simp [s])) (Real.pi / 2)
    apply Subtype.ext
    apply Subtype.ext
    rw [h, ← hc.eq, mul_assoc, mul_inv_cancel, mul_one]
  let g (i : Fin n) := m' (0, i.succ, false)
  let L := Subgroup.closure (Set.range g)
  have hL : Subgroup.closure (Set.range m) = L := by
    apply le_antisymm
    · apply (Subgroup.closure_le _).mpr
      rintro _ ⟨⟨α, hα⟩, rfl⟩
      rcases heα : e α with ⟨a, b, t⟩
      have hab : a ≠ b := by simpa only [heα] using (hsq α).mp hα
      have he : m ⟨α, hα⟩ = m' (e α) := by
        apply Subtype.ext
        apply Subtype.ext
        rw [hm' _ ((hsq α).mp hα)]
        change (prescribedRootElements hR α : E) = prescribedRootElements hR (e.symm (e α))
        rw [e.symm_apply_apply]
      rw [he, heα]
      obtain ⟨i, j, hij, hvalue⟩ := typeC_shortRoot_value_eq_difference m' hinv a b t hab
      rw [hvalue]
      obtain ⟨j₀, rfl⟩ := Fin.exists_succ_eq_of_ne_zero (Fin.ne_of_gt (lt_of_le_of_lt (Fin.zero_le i) hij))
      refine Fin.cases ?_ (fun i₀ hlt ↦ ?_) i hij
      · intro _
        exact Subgroup.subset_closure ⟨j₀, rfl⟩
      · have hi₀ : (0 : Fin (n + 1)) < i₀.succ := Fin.succ_pos _
        obtain ⟨hr, hpair⟩ := typeC_reflect_between_star_roots hi₀ hlt
        have hj₀ : (0 : Fin (n + 1)) ≠ j₀.succ := Fin.ne_of_lt (Fin.succ_pos _)
        obtain ⟨_, heq⟩ := hrotate (0, i₀.succ, false) (0, j₀.succ, false) hj₀
        rw [hr] at heq
        have hneg : LieGroups.lieAdjoint (I := IG)
            (C.proj (prescribedRootElements hR (s (0, j₀.succ, false)) : E))
            (normalizedRootGenerator (φ (s (0, i₀.succ, false)))) =
            -normalizedRootGenerator (φ (s (0, i₀.succ, false))) := by
          rw [hparity]
          simp only [s, e.apply_symm_apply, hpair, if_neg (by decide : ¬ Even (1 : ℤ))]
        have hc := quarterRotation_conj_eq_endpoint_mul_of_neg_lieAdjoint
          hR hp hi (prescribedRootElements hR (s (0, j₀.succ, false))) (s (0, i₀.succ, false)) hneg
        rw [hm' (0, j₀.succ, false) hj₀] at heq
        have hmprod : m' (i₀.succ, j₀.succ, false) = g i₀ * g j₀ := by
          apply Subtype.ext
          apply Subtype.ext
          change ((m' (i₀.succ, j₀.succ, false) : D) : E) =
            ((g i₀ : D) : E) * ((g j₀ : D) : E)
          change ((m' (i₀.succ, j₀.succ, false) : D) : E) =
            ((m' (0, i₀.succ, false) : D) : E) * ((m' (0, j₀.succ, false) : D) : E)
          rw [heq, hc, hm' (0, i₀.succ, false) (Fin.ne_of_lt hi₀), hm' (0, j₀.succ, false) hj₀]
        rw [hmprod]
        exact L.mul_mem (Subgroup.subset_closure ⟨i₀, rfl⟩) (Subgroup.subset_closure ⟨j₀, rfl⟩)
    · apply (Subgroup.closure_le _).mpr
      rintro _ ⟨i, rfl⟩
      have h : (0 : Fin (n + 1)) ≠ i.succ := Fin.ne_of_lt (Fin.succ_pos _)
      exact Subgroup.subset_closure ⟨⟨s (0, i.succ, false), hshort _ h⟩, by simp only [g, m', dif_pos h]⟩
  rw [hH, hL]
  apply isCompl_ker_of_even_offDiagonal_signs (by simpa only [Fintype.card_fin] using hn) q g
  · intro i
    have h : (0 : Fin (n + 1)) ≠ i.succ := Fin.ne_of_lt (Fin.succ_pos _)
    apply Subtype.ext
    apply Subtype.ext
    change ((g i : D) : E) ^ 2 = 1
    rw [hm' _ h]
    exact hshort _ h
  · intro i j
    have h : (0 : Fin (n + 1)) ≠ i.succ := Fin.ne_of_lt (Fin.succ_pos _)
    change (σ (0, j.succ, false) (g i : D)).toAdd = _
    rw [hm'D _ h, hsign]
    simp only [s, e.apply_symm_apply]
    exact typeC_star_pairing_mod_two i j

end NormalizedFamily

end Langlands.RealCoveringGroups
