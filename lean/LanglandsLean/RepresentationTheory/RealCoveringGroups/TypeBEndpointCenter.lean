import LanglandsLean.RepresentationTheory.RealCoveringGroups.PseudosphericalWeylInvariance
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PseudosphericalNormalizedTransport
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ProjectedCartanSignGeneration
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBLongPathParity
import Mathlib.GroupTheory.Index
import TauCeti.LinearAlgebra.RootSystem.Weyl.Orbit.Basic

/-!
# The covering Cartan center in type B simple-endpoint coordinates

The sign of the action on a compact root generator is a Cartan matrix row
reduced modulo two. In the covering Cartan, the involutive short endpoint
commutes with all elements. Thus the long rows determine its center.
-/

noncomputable section

open LieAlgebra LieModule Matrix
open scoped ContDiff Manifold Matrix

namespace Langlands.RealCoveringGroups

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
local notation "D[" c "," m "]" => RealCoveringGroup.AlgebraicDoubleCover.preimage c m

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
  [HasCentralRadical ℝ (GroupLieAlgebra IG G)]
  {φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ GroupLieAlgebra IG G}
  {γ : a.root → ℝ → K̃[C, θ]}
  (hR : IsNormalizedRootFamily (IG := IG) (IK := IK) (IA := IA)
    C B (cartanFixedSubgroup θ) M θ hθ hθi a φ γ)
  (ha : ∀ h : a, mulAutDifferential θ hθ hθi (h : GroupLieAlgebra IG G) = -h)
  (hAcomm : ∀ u v : borelThetaIntersection θ B, Commute (u : G) (v : G))

variable {n : ℕ} (s : Fin (n + 1) → a.root)
  (u : Multiplicative (Fin (n + 1) → ZMod 2) ≃* M)
  (hu : ∀ i, u (Multiplicative.ofAdd (Pi.single i 1)) =
    (preimageCover C M).proj (prescribedRootElements hR (s i)))
  (hparity : ∀ i j, LieGroups.lieAdjoint (I := IG) (C.proj (prescribedRootElements hR (s j) : E))
    (normalizedRootGenerator (φ (s i))) = if Even (CartanMatrix.B (n + 1) i j)
      then normalizedRootGenerator (φ (s i)) else -normalizedRootGenerator (φ (s i)))

include hR ha hAcomm hu hparity in
/-- The sign on a normalized simple compact root generator is the
corresponding type B Cartan row modulo two.

Blueprint: unitary_shimura.type_b_endpoint_center
-/
theorem normalizedRootGenerator_fixed_iff_typeB_cartan_row (i : Fin (n + 1)) (x : M) :
    LieGroups.lieAdjoint (I := IG) (x : G) (normalizedRootGenerator (φ (s i))) =
      normalizedRootGenerator (φ (s i)) ↔
    ((CartanMatrix.B (n + 1)).map (Int.castRingHom (ZMod 2)) *ᵥ (u.symm x).toAdd) i = 0 := by
  let Z := normalizedRootGenerator (φ (s i))
  have hZ : Z ≠ 0 := normalizedRootGenerator_ne_zero (φ (s i)) (hR.2.2.2.2.2 (s i)).1.2.1
  have hne : -Z ≠ Z := by
    intro h
    have hz : (2 : ℝ) • Z = 0 := by
      simpa only [neg_add_cancel, two_smul] using (congrArg (fun Y ↦ Y + Z) h).symm
    exact hZ ((smul_eq_zero.mp hz).resolve_left (by norm_num))
  obtain ⟨σ, hσ⟩ := exists_normalizedRootGenerator_signHom hR ha hAcomm (s i)
  have heq : ∀ a b : ZMod 2, (a = 0 ↔ b = 0) → a = b := by decide
  have hs (j : Fin (n + 1)) :
      (σ (u (Multiplicative.ofAdd (Pi.single j 1)))).toAdd = (CartanMatrix.B (n + 1) i j : ℤ) := by
    apply heq
    rw [hu j]
    change σ ((preimageCover C M).proj (prescribedRootElements hR (s j))) = 1 ↔ _
    rw [hσ]
    change LieGroups.lieAdjoint (I := IG) (C.proj (prescribedRootElements hR (s j) : E)) Z = Z ↔ _
    rw [hparity, ZMod.intCast_eq_zero_iff_even]
    by_cases h : Even (CartanMatrix.B (n + 1) i j)
    · simp [h, Z]
    · exact iff_of_false (by simpa only [if_neg h, Z] using hne) h
  have hv := signHom_eq_sum_of_basis_values u.toMonoidHom σ _ hs (u.symm x).toAdd
  change (σ (u (u.symm x))).toAdd = _ at hv
  rw [u.apply_symm_apply] at hv
  rw [← hσ x]
  change (σ x).toAdd = 0 ↔
    (∑ j, (↑(CartanMatrix.B (n + 1) i j) : ZMod 2) * (u.symm x).toAdd j) = 0
  rw [hv]
  simp only [mul_comm]

variable (hp : IsCoveringMap (C.proj : E → G))
  (hi : ContMDiff IK IG ∞ (C.proj.comp (K̃[C, θ]).subtype))
  (hgen : Subgroup.closure (Set.range fun i ↦ prescribedRootElements hR (s i)) = ⊤)
  (hsq : ∀ i, (prescribedRootElements hR (s i) : E) ^ 2 = 1 ↔ i = Fin.last n)

include hR ha hAcomm hu hparity hp hi hgen hsq in
/-- A covering Cartan element is central precisely when its projected
coordinates annihilate the long type B Cartan rows.

Blueprint: unitary_shimura.type_b_endpoint_center
-/
theorem mem_center_coveringCartan_iff_typeB_long_rows (x : D[C, M]) :
    x ∈ Subgroup.center D[C, M] ↔
      ∀ i : Fin n, ((CartanMatrix.B (n + 1)).map (Int.castRingHom (ZMod 2)) *ᵥ
        (u.symm ((preimageCover C M).proj x)).toAdd) i.castSucc = 0 := by
  have hcentral : x ∈ Subgroup.center D[C, M] ↔ ∀ i, Commute x (prescribedRootElements hR (s i)) := by
    rw [Subgroup.center_eq_iInf hgen]
    simp only [Subgroup.mem_iInf, Set.forall_mem_range, Subgroup.mem_centralizer_singleton_iff]
    exact ⟨fun h i ↦ h i, fun h i ↦ (h i).eq⟩
  have hfix (i : Fin (n + 1)) : Commute x (prescribedRootElements hR (s i)) ↔
      i = Fin.last n ∨ ((CartanMatrix.B (n + 1)).map (Int.castRingHom (ZMod 2)) *ᵥ
        (u.symm ((preimageCover C M).proj x)).toAdd) i = 0 := by
    rw [commute_prescribedRootElements_iff_lieAdjoint hR hp hi ha hAcomm, hsq]
    exact or_congr Iff.rfl
      (normalizedRootGenerator_fixed_iff_typeB_cartan_row hR ha hAcomm s u hu hparity i
        ((preimageCover C M).proj x))
  rw [hcentral]
  constructor
  · intro h i
    exact ((hfix i.castSucc).mp (h _)).resolve_left (Fin.castSucc_ne_last i)
  · intro h i
    apply (hfix i).mpr
    refine Fin.lastCases (Or.inl rfl) (fun j ↦ Or.inr (h j)) i

include hR ha hAcomm hu hparity hp hi hgen hsq in
/-- The image of the covering Cartan center has order four in even type B
rank and order two in odd type B rank.

Blueprint: unitary_shimura.type_b_endpoint_center
-/
theorem natCard_projected_coveringCartan_center_typeB :
    Nat.card ((Subgroup.center D[C, M]).map (preimageCover C M).proj) =
      (if n % 2 = 1 then 2 else 1) * 2 := by
  let p := (preimageCover C M).proj
  let e : M ≃ (Fin (n + 1) → ZMod 2) :=
    { toFun := fun x ↦ (u.symm x).toAdd
      invFun := fun v ↦ u (Multiplicative.ofAdd v)
      left_inv := u.apply_symm_apply
      right_inv := fun v ↦ congrArg Multiplicative.toAdd (u.symm_apply_apply _) }
  have he (x : M) : x ∈ (Subgroup.center D[C, M]).map p ↔
      ∀ i : Fin n, ((CartanMatrix.B (n + 1)).map (Int.castRingHom (ZMod 2)) *ᵥ e x) i.castSucc = 0 := by
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact (mem_center_coveringCartan_iff_typeB_long_rows hR ha hAcomm s u hu hparity
        hp hi hgen hsq y).mp hy
    · intro h
      obtain ⟨y, rfl⟩ := (preimageCover C M).surjective x
      exact ⟨y, (mem_center_coveringCartan_iff_typeB_long_rows hR ha hAcomm s u hu hparity
        hp hi hgen hsq y).mpr h, rfl⟩
  exact (Nat.card_congr (e.subtypeEquiv he)).trans (natCard_typeBLongCartanKernel n)

include hR ha hAcomm hu hparity hp in
/-- Every global central element is either the identity or the projected
short simple endpoint in type B.

Blueprint: unitary_shimura.type_b_endpoint_center
-/
theorem eq_one_or_eq_typeB_short_projection_of_mem_global_center
    [T2Space E] [ConnectedSpace E] (hGM : Subgroup.center G ≤ M)
    {x : G} (hx : x ∈ Subgroup.center G) :
    x = 1 ∨ x = C.proj (prescribedRootElements hR (s (Fin.last n)) : E) := by
  let xM : M := ⟨x, hGM hx⟩
  obtain ⟨y, hy⟩ := (preimageCover C M).surjective xM
  have hy' : C.proj (y : E) = x := congrArg Subtype.val hy
  have hyc : (y : E) ∈ Subgroup.center E := by
    rw [center_eq_preimage_center_of_preconnected C]
    change C.proj (y : E) ∈ Subgroup.center G
    rwa [hy']
  let v := (u.symm xM).toAdd
  have hzero : ((CartanMatrix.B (n + 1)).map (Int.castRingHom (ZMod 2)) *ᵥ v) = 0 := by
    funext i
    have hfix := (mem_global_center_iff_fixes_normalized_generators hR hp hAcomm y).mp hyc (s i)
    rw [hy'] at hfix
    exact (normalizedRootGenerator_fixed_iff_typeB_cartan_row hR ha hAcomm s u hu hparity i xM).mp hfix
  have hlong := (typeBCartan_mulVec_mod_two_eq_zero_iff v).mp hzero
  have hv : v = Pi.single (Fin.last n) (v (Fin.last n)) := by
    funext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp
    · simp [Fin.castSucc_ne_last, hlong j]
  have hvbits : ∀ b : ZMod 2, b = 0 ∨ b = 1 := by decide
  have he : u (Multiplicative.ofAdd v) = xM := u.apply_symm_apply xM
  rw [hv] at he
  rcases hvbits (v (Fin.last n)) with h | h
  · left
    rw [h, Pi.single_zero] at he
    have hx₁ : xM = 1 := he.symm.trans u.map_one
    exact congrArg Subtype.val hx₁
  · right
    rw [h, hu] at he
    exact congrArg Subtype.val he.symm

include hu in
omit [BoundarylessManifold IG G] [T2Space G] [IsTopologicalGroup E]
  [HasCentralRadical ℝ (GroupLieAlgebra IG G)] in
/-- The projected short simple endpoint is a nonidentity basis element.

Blueprint: unitary_shimura.type_b_endpoint_center
-/
theorem typeB_projected_short_ne_one :
    C.proj (prescribedRootElements hR (s (Fin.last n)) : E) ≠ 1 := by
  intro h
  have hM : (preimageCover C M).proj (prescribedRootElements hR (s (Fin.last n))) = 1 :=
    Subtype.ext h
  have he : Multiplicative.ofAdd (Pi.single (Fin.last n) (1 : ZMod 2)) = 1 :=
    u.injective ((hu (Fin.last n)).trans (hM.trans u.map_one.symm))
  have hzero := congrArg (fun v : Multiplicative (Fin (n + 1) → ZMod 2) ↦
    v.toAdd (Fin.last n)) he
  simp at hzero

include hR ha hAcomm hu hparity hp hi hgen hsq in
/-- The projected short simple endpoint generates a subgroup of index two
in even type B rank and index one in odd type B rank in the projected
covering Cartan center.

Blueprint: unitary_shimura.type_b_endpoint_center
-/
theorem exists_typeB_projected_short_index :
    let p := (preimageCover C M).proj
    let Z := (Subgroup.center D[C, M]).map p
    ∃ v : Z, (v : M) = p (prescribedRootElements hR (s (Fin.last n))) ∧
      (Subgroup.zpowers v).index = if n % 2 = 1 then 2 else 1 := by
  let p := (preimageCover C M).proj
  let Z := (Subgroup.center D[C, M]).map p
  let m := prescribedRootElements hR (s (Fin.last n))
  have hmsq : (m : E) ^ 2 = 1 := (hsq (Fin.last n)).mpr rfl
  have hmc : m ∈ Subgroup.center D[C, M] := by
    rw [Subgroup.mem_center_iff]
    intro x
    exact ((commute_prescribedRootElements_iff_lieAdjoint hR hp hi ha hAcomm x
      (s (Fin.last n))).mpr (Or.inl hmsq)).eq
  let v : Z := ⟨p m, ⟨m, hmc, rfl⟩⟩
  have hv₂ : v ^ 2 = 1 := by
    apply Subtype.ext
    change (p m) ^ 2 = 1
    have hm₂ : m ^ 2 = 1 := Subtype.ext hmsq
    rw [← map_pow, hm₂, map_one]
  have hvne : v ≠ 1 := by
    intro h
    exact typeB_projected_short_ne_one hR s u hu
      (congrArg (fun z : Z ↦ ((z : M) : G)) h)
  have hc : Nat.card (Subgroup.zpowers v) = 2 := by
    rw [Nat.card_zpowers, orderOf_eq_prime hv₂ hvne]
  have hz : Nat.card Z = (if n % 2 = 1 then 2 else 1) * 2 :=
    natCard_projected_coveringCartan_center_typeB hR ha hAcomm s u hu hparity hp hi hgen hsq
  have h := (Subgroup.zpowers v).index_mul_card
  rw [hc, hz] at h
  exact ⟨v, rfl, Nat.eq_of_mul_eq_mul_right (by decide) h⟩

include hR hp ha in
/-- When a base has a single involutive simple endpoint and that endpoint
is globally central, every involutive endpoint equals it.

Blueprint: unitary_shimura.type_b_endpoint_center
-/
theorem prescribedRootElements_eq_of_unique_involutive_simple
    [IsKilling ℝ (GroupLieAlgebra IG G)] [IsTriangularizable ℝ a (GroupLieAlgebra IG G)]
    (f : a.root → RealCoveringGroup.RealSL 2 →* G)
    (hf : ∀ α, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) IG ∞ (f α))
    (hdf : ∀ α (X : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ × ℝ) (RealCoveringGroup.RealSL 2)),
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) IG (f α) 1 X = φ α (sl2TangentLieEquiv X))
    {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
    (ρ : G →* Aˣ) (hρ : ContMDiff IG 𝓘(ℝ, A) ∞ ρ) (hρi : Function.Injective ρ)
    (b : (IsKilling.rootSystem a).Base) (i₀ : b.support)
    (hsimple : ∀ i : b.support, (prescribedRootElements hR i.val : E) ^ 2 = 1 ↔ i = i₀)
    (hc : (prescribedRootElements hR i₀.val : E) ∈ Subgroup.center E)
    (α : a.root) (hα : (prescribedRootElements hR α : E) ^ 2 = 1) :
    (prescribedRootElements hR α : E) = (prescribedRootElements hR i₀.val : E) := by
  let P := IsKilling.rootSystem a
  let m (i : a.root) : E := prescribedRootElements hR i
  change m α = m i₀.val
  refine (b.induction_simple_reflect α (p := fun i ↦ m i ^ 2 = 1 → m i = m i₀.val) ?_ ?_) hα
  · intro i hi hsq
    exact congrArg (fun j : b.support ↦ m j.val) ((hsimple ⟨i, hi⟩).mp hsq)
  · intro i j hi _ hsq
    have hsq' : prescribedRootElements hR (P.reflectionPerm j i) ^ 2 = 1 := Subtype.ext hsq
    have hsqi := (prescribedRootElements_sq_reflectionPerm hR f hf hdf hp ha ρ hρ hρi i j).symm.trans hsq'
    have he := hi (congrArg (fun x : D[C, M] ↦ (x : E)) hsqi)
    have htrans := prescribedRootElements_reflectionPerm_of_involutive
      hR f hf hdf hp ha ρ hρ hρi i j hsqi
    let u := (γ j (Real.pi / 2) : E)
    change m (P.reflectionPerm j i) = u * m i * u⁻¹ at htrans
    rw [htrans, he, (Subgroup.mem_center_iff.mp hc) u, mul_assoc, mul_inv_cancel, mul_one]

end Langlands.RealCoveringGroups
