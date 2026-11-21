import LanglandsLean.RepresentationTheory.RealCoveringGroups.CliffordNormalizerHom
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CliffordVolumeDegrees
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ExteriorCliffordGrading

/-! The even Clifford action on the two half-spin spaces. -/

noncomputable section

open CliffordAlgebra Module Representation

namespace Langlands.RealCoveringGroups

set_option quotPrecheck false

variable {I V X : Type*} [Fintype I] [LinearOrder I]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup X] [Module ℂ X]
  (Q : QuadraticForm ℂ V) (b : Basis I ℂ V)
  (hb : ∀ i j, i ≠ j → Q.IsOrtho (b i) (b j))

local notation "Cl" => CliffordAlgebra Q
local notation "Ω" => normalizedCoordinateCliffordVolume Q b

include hb in
set_option backward.isDefEq.respectTransparency false in
/-- In even dimension, conjugation by normalized volume is the Clifford
grade involution. -/
theorem normalizedVolume_conjugation_eq_involute
    (he : Even (Fintype.card I)) (hΩ : Ω * Ω = 1) (x : Cl) :
    Ω * x * Ω = CliffordAlgebra.involute x := by
  let H : Cl →ₗ[ℂ] Cl := (LinearMap.mulRight ℂ Ω).comp (LinearMap.mulLeft ℂ Ω)
  have h : H = (CliffordAlgebra.involute (Q := Q)).toLinearMap := by
    apply (complexCliffordOrderedBasis Q b).ext
    intro s
    let u := complexCliffordOrderedBasis Q b s
    change Ω * u * Ω = CliffordAlgebra.involute u
    rw [show Ω * u = (-1 : ℂ)^s.card • (u * Ω) from
        normalizedVolume_mul_cliffordBasis_evenRank Q b hb he s,
      Algebra.smul_mul_assoc, mul_assoc, hΩ, mul_one]
    exact (complexCliffordOrderedBasis_involute Q b hb s).symm
  exact DFunLike.congr_fun h x

include hb in
/-- In even dimension, an element is even precisely when it commutes
with normalized volume. -/
theorem mem_even_iff_commute_normalizedVolume
    (he : Even (Fintype.card I)) (hΩ : Ω * Ω = 1) (x : Cl) :
    x ∈ CliffordAlgebra.even Q ↔ Commute Ω x := by
  rw [← cliffordInvolute_eq_self_iff_mem_even, ← normalizedVolume_conjugation_eq_involute Q b hb he hΩ]
  constructor
  · intro hx
    have h := congrArg (fun y : Cl ↦ y * Ω) hx
    rwa [mul_assoc (Ω * x), hΩ, mul_one] at h
  · intro hx
    rw [hx.eq, mul_assoc, hΩ, mul_one]

variable (F : CliffordAlgebra Q ≃ₐ[ℂ] Module.End ℂ X)
local notation "P" => (F (normalizedCoordinateCliffordVolume Q b) : Module.End ℂ X)
local notation "S[" ε "]" =>
  Module.End.eigenspace (F (normalizedCoordinateCliffordVolume Q b)) ε

include hb in
private theorem evenCliffordAction_mem_volumeEigenspace (ε : ℂ)
    (a : CliffordAlgebra.even Q) {x : X} (hx : x ∈ S[ε]) :
    (F a.val) x ∈ S[ε] := by
  have hc : (F Ω) * (F a.val) = (F a.val) * (F Ω) := by
    calc
      F Ω * F a.val = F (Ω * a.val) := (F.toAlgHom.map_mul _ _).symm
      _ = F (a.val * Ω) := congrArg F
        (normalizedCoordinateCliffordVolume_commute_even Q b hb a.val a.property).eq
      _ = F a.val * F Ω := F.toAlgHom.map_mul _ _
  rw [Module.End.mem_eigenspace_iff] at hx ⊢
  calc
    (F Ω) ((F a.val) x) = (F a.val) ((F Ω) x) :=
      congrArg (fun L : Module.End ℂ X ↦ L x) hc
    _ = ε • (F a.val) x :=
      (congrArg (fun v : X ↦ (F a.val) v) hx).trans ((F a.val).map_smul ε x)

set_option backward.isDefEq.respectTransparency false in
/-- Elements of the even algebra act on each volume eigenspace. -/
def evenCliffordVolumeAction (ε : ℂ) :
    CliffordAlgebra.even Q →ₐ[ℂ] Module.End ℂ ↥S[ε] := by
  let W : Submodule ℂ X := (F (normalizedCoordinateCliffordVolume Q b)).eigenspace ε
  let G (a : CliffordAlgebra.even Q) : Module.End ℂ W :=
    ((F a.val).comp W.subtype).codRestrict W (fun x : W ↦
      evenCliffordAction_mem_volumeEigenspace Q b hb F ε a x.property)
  refine
    { toFun := G
      map_one' := LinearMap.ext fun v ↦ Subtype.ext (LinearMap.congr_fun F.map_one v.val)
      map_zero' := LinearMap.ext fun v ↦ Subtype.ext (LinearMap.congr_fun F.map_zero v.val)
      map_add' := fun x y ↦
        LinearMap.ext fun v ↦ Subtype.ext (LinearMap.congr_fun (F.map_add x.val y.val) v.val)
      map_mul' := fun x y ↦
        LinearMap.ext fun v ↦ Subtype.ext (LinearMap.congr_fun (F.map_mul x.val y.val) v.val)
      commutes' := fun c ↦ LinearMap.ext fun v ↦
        Subtype.ext (congrArg (fun L : Module.End ℂ X ↦ L v.val) (F.commutes c)) }

@[simp] theorem evenCliffordVolumeAction_apply_val (ε : ℂ) (a : CliffordAlgebra.even Q)
    (x : ↥S[ε]) : ((evenCliffordVolumeAction Q b hb F ε a) x).val = F a.val x.val := rfl

set_option backward.isDefEq.respectTransparency false in
/-- Every endomorphism of a half-spin space is the restriction of an
even Clifford element. -/
theorem evenCliffordVolumeAction_surjective (he : Even (Fintype.card I)) (hΩ : Ω * Ω = 1)
    (ε : ℂ) (hε : ε * ε = 1) :
    Function.Surjective (evenCliffordVolumeAction Q b hb F ε) := by
  let hP : P * P = 1 :=
    (F.toAlgHom.map_mul _ _).symm.trans ((congrArg F hΩ).trans F.toAlgHom.map_one)
  let E := volumeEndHomEquiv P hP ε ε hε
  intro T
  let A := E.symm T
  have hc : Commute P A.val := by
    obtain ⟨h₁, h₂⟩ := (mem_volumeHomSubmodule P ε ε A.val).mp A.property
    exact h₂.trans h₁.symm
  have ha : Commute Ω (F.symm A.val) := by
    change Ω * F.symm A.val = F.symm A.val * Ω
    apply F.injective
    simpa only [map_mul, F.apply_symm_apply] using hc.eq
  let x : CliffordAlgebra.even Q :=
    ⟨F.symm A.val, (mem_even_iff_commute_normalizedVolume Q b hb he hΩ _).mpr ha⟩
  refine ⟨x, LinearMap.ext fun v ↦ Subtype.ext ?_⟩
  rw [evenCliffordVolumeAction_apply_val]
  change F (F.symm A.val) v.val = (T v).val
  rw [F.apply_symm_apply]
  exact congrArg Subtype.val (DFunLike.congr_fun (E.apply_symm_apply T) v)

include hb in
set_option backward.isDefEq.respectTransparency false in
/-- In positive even dimension the normalized volume is not a
nonzero scalar, since it anticommutes with a degree-one monomial. -/
theorem normalizedVolume_ne_smul_one [Nonempty I] (he : Even (Fintype.card I))
    (a : ℂ) (ha : a ≠ 0) : Ω ≠ a • (1 : Cl) := by
  classical
  intro hΩ
  let i : I := Classical.arbitrary I
  let u := complexCliffordOrderedBasis Q b ({i} : Finset I)
  have ht := normalizedVolume_mul_cliffordBasis_evenRank Q b hb he ({i} : Finset I)
  change Ω * u = (-1 : ℂ)^({i} : Finset I).card • (u * Ω) at ht
  rw [Finset.card_singleton, pow_one, neg_one_smul, hΩ, Algebra.smul_mul_assoc, one_mul,
    Algebra.mul_smul_comm, mul_one] at ht
  have h₂ : (2 : ℂ) • (a • u) = 0 := by
    rw [two_smul]
    exact (congrArg (· + a • u) ht).trans (neg_add_cancel _)
  have hzero := (smul_eq_zero.mp h₂).resolve_left (by norm_num)
  exact (complexCliffordOrderedBasis Q b).ne_zero _ ((smul_eq_zero.mp hzero).resolve_left ha)

include hb in
set_option backward.isDefEq.respectTransparency false in
/-- Both half-spin spaces are nonzero in positive even dimension. -/
theorem nontrivial_evenCliffordVolumeEigenspace [Nonempty I]
    (he : Even (Fintype.card I)) (hΩ : Ω * Ω = 1) (ε : ℂ) (hε : ε * ε = 1) :
    Nontrivial ↥S[ε] := by
  classical
  by_contra h
  letI : Subsingleton ↥S[ε] := not_nontrivial_iff_subsingleton.mp h
  have hP : P * P = 1 :=
    (F.toAlgHom.map_mul _ _).symm.trans ((congrArg F hΩ).trans F.toAlgHom.map_one)
  let T : Module.End ℂ X := F (normalizedCoordinateCliffordVolume Q b)
  have hP₂ (x : X) : T (T x) = x :=
    congrArg (fun L : Module.End ℂ X ↦ L x) hP
  have hx (x : X) : T x + ε • x ∈ T.eigenspace ε := by
    rw [Module.End.mem_eigenspace_iff]
    simp only [map_add, map_smul, hP₂, smul_add, smul_smul, hε, one_smul]
    exact add_comm _ _
  have hEq : P = (-ε) • (1 : Module.End ℂ X) := by
    apply LinearMap.ext
    intro x
    have ht : P x + ε • x = 0 :=
      congrArg Subtype.val (Subsingleton.elim (⟨P x + ε • x, hx x⟩ : S[ε]) 0)
    change P x = (-ε) • x
    rw [neg_smul]
    exact eq_neg_of_add_eq_zero_left ht
  have hε₀ : ε ≠ 0 := by
    intro hz
    simp [hz] at hε
  have hscalar : F ((-ε) • (1 : Cl)) = (-ε) • (1 : Module.End ℂ X) :=
    (F.toLinearMap.map_smul (-ε) 1).trans
      (congrArg (fun L : Module.End ℂ X ↦ (-ε) • L) F.toAlgHom.map_one)
  have hF : F (normalizedCoordinateCliffordVolume Q b) = F ((-ε) • (1 : Cl)) :=
    hEq.trans hscalar.symm
  exact normalizedVolume_ne_smul_one Q b hb he (-ε) (neg_ne_zero.mpr hε₀) (F.injective hF)

section Irreducibility

variable {G A W : Type*} [Group G] [Ring A] [Algebra ℂ A] [AddCommGroup W] [Module ℂ W]

set_option backward.isDefEq.respectTransparency false in
/-- If the group operators span the full endomorphism algebra, their
action on a nonzero space is irreducible. -/
theorem irreducible_of_span_endomorphisms_eq_top [Nontrivial W]
    (ρ : Representation ℂ G W)
    (h : Submodule.span ℂ (Set.range ρ) = ⊤) : IsIrreducible ρ := by
  let : Nontrivial (Subrepresentation ρ) :=
    nontrivial_of_ne ⊥ ⊤ (fun he ↦ by
      obtain ⟨v, hv⟩ := exists_ne (0 : W)
      have hm : v ∈ (⊤ : Subrepresentation ρ).toSubmodule := Submodule.mem_top
      rw [← he] at hm
      exact hv hm)
  apply IsSimpleOrder.of_forall_eq_top
  intro U hU
  have hU₀ : U.toSubmodule ≠ ⊥ := fun he ↦ hU (Subrepresentation.toSubmodule_injective he)
  obtain ⟨v, hv, hv₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU₀
  obtain ⟨l, hl⟩ := Module.Projective.exists_dual_eq_one ℂ hv₀
  let ev := (LinearMap.applyₗ (R := ℂ) (M := W) v : Module.End ℂ W →ₗ[ℂ] W)
  have hstable : Submodule.span ℂ (Set.range ρ) ≤ U.toSubmodule.comap ev := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨g, rfl⟩
    exact U.apply_mem_toSubmodule g hv
  rw [h] at hstable
  apply Subrepresentation.toSubmodule_injective
  apply top_unique
  intro x _
  let T := LinearMap.smulRight l x
  have hT : ev T ∈ U.toSubmodule := hstable Submodule.mem_top
  change l v • x ∈ U.toSubmodule at hT
  simpa only [hl, one_smul] using hT

/-- A group whose image spans an algebra acts irreducibly on every
nonzero module on which that algebra acts by all endomorphisms. -/
theorem irreducible_of_spanning_algebraAction [Nontrivial W]
    (a : G →* A) (F : A →ₐ[ℂ] Module.End ℂ W)
    (ha : Submodule.span ℂ (Set.range a) = ⊤) (hF : Function.Surjective F) :
    IsIrreducible (F.toMonoidHom.comp a : Representation ℂ G W) := by
  apply irreducible_of_span_endomorphisms_eq_top
  have he : Set.range (F.toMonoidHom.comp a) = F.toLinearMap '' Set.range a := by
    rw [← Set.range_comp]
    rfl
  rw [he, ← Submodule.map_span F.toLinearMap, ha, Submodule.map_top]
  exact LinearMap.range_eq_top.mpr hF

end Irreducibility

end Langlands.RealCoveringGroups

