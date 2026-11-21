import LanglandsLean.RepresentationTheory.RealCoveringGroups.SmoothLocallyFinitePart
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SmoothLocallyFiniteIntertwinerLifting
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SmoothRepresentationRestriction
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SmoothInducedCompactAction
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CoinducedRestriction
import Mathlib.RepresentationTheory.Coinduced

/-!
# Compact coinduction with smooth locally finite coefficients

Evaluation at the identity gives Frobenius reciprocity for the original
equivariant functions. On their smooth locally finite part, a surjective
map of the inducing representations remains surjective by compact averaging.

Home entry: `unitary_shimura.compact_coinduction_exactness`.
-/

noncomputable section

open Representation
open scoped Manifold ContDiff

namespace Langlands.RealCoveringGroups

section FrobeniusReciprocity

variable {C K U V : Type*} [Group C] [Group K]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]

/-- Frobenius reciprocity for equivariant functions is evaluation at the
identity. Its inverse sends an intertwiner to the corresponding orbit
functions.

Blueprint: unitary_shimura.compact_coinduction_exactness
-/
def coinducedIntertwiningEquiv (i : C →* K)
    (μ : Representation ℂ K U) (ρ : Representation ℂ C V) :
    (μ.IntertwiningMap (coind i ρ)) ≃ₗ[ℂ] (IntertwiningMap (μ.comp i) ρ) where
  toFun f :=
    ⟨(LinearMap.proj (1 : K)).comp ((coindV i ρ).subtype.comp f.toLinearMap), fun c ↦ by
      ext u
      have h := congrArg (fun w : coindV i ρ ↦ w.val 1)
        (f.isIntertwining μ (coind i ρ) (i c) u)
      change (f (μ (i c) u)).val 1 = (f u).val (1 * i c) at h
      change (f (μ (i c) u)).val 1 = ρ c ((f u).val 1)
      rw [h, one_mul]
      simpa only [mul_one] using (f u).property c 1⟩
  invFun f :=
    ⟨{ toFun := fun u ↦ ⟨fun k ↦ f (μ k u), fun c k ↦ by
          change f (μ (i c * k) u) = ρ c (f (μ k u))
          rw [map_mul, Module.End.mul_apply]
          exact f.isIntertwining (μ.comp i) ρ c (μ k u)⟩
       map_add' := fun u v ↦ Subtype.ext (funext fun k ↦ by
          change f (μ k (u + v)) = f (μ k u) + f (μ k v)
          rw [map_add, map_add])
       map_smul' := fun r u ↦ Subtype.ext (funext fun k ↦ by
          change f (μ k (r • u)) = r • f (μ k u)
          rw [map_smul, map_smul]) }, fun k ↦ by
      ext u l
      change f (μ l (μ k u)) = f (μ (l * k) u)
      rw [map_mul, Module.End.mul_apply]⟩
  left_inv f := by
    ext u k
    change (f (μ k u)).val 1 = (f u).val k
    have h := congrArg (fun w : coindV i ρ ↦ w.val 1)
      (f.isIntertwining μ (coind i ρ) k u)
    change (f (μ k u)).val 1 = (f u).val (1 * k) at h
    simpa only [one_mul] using h
  right_inv f := by
    ext u
    change f (μ 1 u) = f u
    rw [map_one, Module.End.one_apply]
  map_add' f g := by ext u; rfl
  map_smul' c f := by ext u; rfl

end FrobeniusReciprocity

local instance complexModuleReal (X : Type*) [AddCommGroup X] [Module ℂ X] :
    Module ℝ X := Module.restrictScalars ℝ ℂ X

local instance complexModuleScalarTower (X : Type*) [AddCommGroup X] [Module ℂ X] :
    IsScalarTower ℝ ℂ X := IsScalarTower.restrictScalars ℝ ℂ X

/-- Frobenius reciprocity on the smooth locally finite part identifies
compact-type multiplicity spaces for arbitrary inducing coefficients.

Blueprint: unitary_shimura.compact_coinduction_exactness
-/
def smoothCompactCoinducedIntertwiningEquiv
    {E H C K U V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [Group C] [Group K] [TopologicalSpace K] [ChartedSpace H K]
    [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    (i : C →* K) (μ : Representation ℂ K U) (ρ : Representation ℂ C V)
    (hU : Module.Finite ℂ U) (hμ : IsSmoothFiniteRepresentation (I := I) hU μ) :
    (μ.IntertwiningMap (smoothLocallyFinitePart I (coind i ρ)).toRepresentation) ≃ₗ[ℂ]
      (IntertwiningMap (μ.comp i) ρ) :=
  (smoothLocallyFinitePartIntertwiningEquiv (coind i ρ) hU hμ).trans
    (coinducedIntertwiningEquiv i μ ρ)

section Smooth

variable {EC HC EK HK C K V W : Type*}
  [NormedAddCommGroup EC] [NormedSpace ℝ EC] [TopologicalSpace HC]
  {IC : ModelWithCorners ℝ EC HC}
  [Group C] [TopologicalSpace C] [ChartedSpace HC C] [IsTopologicalGroup C]
  [T2Space C] [CompactSpace C]
  [NormedAddCommGroup EK] [NormedSpace ℝ EK] [TopologicalSpace HK]
  {IK : ModelWithCorners ℝ EK HK}
  [Group K] [TopologicalSpace K] [ChartedSpace HK K]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

/-- A surjective intertwiner from smooth locally finite compact inducing
coefficients lifts every smooth compact-finite equivariant function.

Blueprint: unitary_shimura.compact_coinduction_exactness
-/
theorem coindMap_surjective_on_smoothLocallyFinitePart
    (i : C →* K) (hi : ContMDiff IC IK ∞ i)
    {ρ : Representation ℂ C V} {τ : Representation ℂ C W}
    (hρ : IsSmoothLocallyFinite (I := IC) ρ)
    (q : ρ.IntertwiningMap τ) (hq : Function.Surjective q)
    {f : coindV i τ} (hf : f ∈ smoothLocallyFinitePart IK (coind i τ)) :
    ∃ g ∈ smoothLocallyFinitePart IK (coind i ρ), coindMap i q g = f := by
  obtain ⟨S, hfS, hS, hs⟩ := hf
  let := hS
  let j : S.toRepresentation.IntertwiningMap (coind i τ) :=
    ⟨S.toSubmodule.subtype, fun k ↦ by ext u; rfl⟩
  let a := coinducedIntertwiningEquiv (U := S.toSubmodule) (V := W) i S.toRepresentation τ j
  obtain ⟨b, hb⟩ := exists_intertwining_lift_of_smoothLocallyFinite
    (hs.comp i hi) hρ q hq a
  let B := (coinducedIntertwiningEquiv (U := S.toSubmodule) (V := V) i S.toRepresentation ρ).symm b
  let w : S.toSubmodule := ⟨f, hfS⟩
  refine ⟨B w, ⟨B.range, ⟨w, rfl⟩,
    isSmoothFiniteRepresentation_intertwiningMap_range hS hs B⟩, ?_⟩
  apply Subtype.ext
  funext k
  change q (b (S.toRepresentation k w)) = f.val k
  rw [hb]
  change ((S.toRepresentation k w : S.toSubmodule) : coindV i τ).val 1 = f.val k
  change f.val (1 * k) = f.val k
  rw [one_mul]

/-- The map on smooth locally finite compact coinduction is surjective
when the inducing map is surjective and its domain is smooth locally finite.

Blueprint: unitary_shimura.compact_coinduction_exactness
-/
theorem smoothLocallyFinitePartMap_coind_surjective
    (i : C →* K) (hi : ContMDiff IC IK ∞ i)
    {ρ : Representation ℂ C V} {τ : Representation ℂ C W}
    (hρ : IsSmoothLocallyFinite (I := IC) ρ)
    (q : ρ.IntertwiningMap τ) (hq : Function.Surjective q) :
    Function.Surjective (smoothLocallyFinitePartMap IK (coindMap i q)) := by
  rintro ⟨f, hf⟩
  obtain ⟨g, hg, he⟩ := coindMap_surjective_on_smoothLocallyFinitePart i hi hρ q hq hf
  exact ⟨⟨g, hg⟩, Subtype.ext he⟩

omit [TopologicalSpace C] [ChartedSpace HC C] [IsTopologicalGroup C] [T2Space C] [CompactSpace C] in
/-- Smooth locally finite compact coinduction preserves the kernel of
an inducing intertwiner, via the pointwise inclusion of its kernel.

Blueprint: unitary_shimura.compact_coinduction_exactness
-/
theorem smoothLocallyFinitePartMap_coind_range_ker
    (i : C →* K) {ρ : Representation ℂ C V} {τ : Representation ℂ C W}
    (q : ρ.IntertwiningMap τ) :
    let j : q.ker.toRepresentation.IntertwiningMap ρ :=
      ⟨q.ker.toSubmodule.subtype, fun k ↦ by ext; rfl⟩
    let A := smoothLocallyFinitePartMap IK (coindMap i j)
    let Q := smoothLocallyFinitePartMap IK (coindMap i q)
    Function.Injective A ∧ A.range = Q.ker := by
  let j : q.ker.toRepresentation.IntertwiningMap ρ :=
    ⟨q.ker.toSubmodule.subtype, fun k ↦ by ext; rfl⟩
  let A := smoothLocallyFinitePartMap IK (coindMap i j)
  let Q := smoothLocallyFinitePartMap IK (coindMap i q)
  change Function.Injective A ∧ A.range = Q.ker
  have hj : Function.Injective (coindMap i j) := by
    intro f g h
    apply Subtype.ext
    funext k
    exact Subtype.ext (congrArg (fun x : coindV i ρ ↦ x.val k) h)
  refine ⟨fun f g h ↦ Subtype.ext (hj (congrArg Subtype.val h)), ?_⟩
  ext f
  change (∃ g, A g = f) ↔ Q f = 0
  constructor
  · rintro ⟨g, rfl⟩
    apply Subtype.ext
    apply Subtype.ext
    funext k
    exact (g.val.val k).property
  · intro hf
    have hz (k : K) : f.val.val k ∈ q.ker.toSubmodule :=
      congrArg (fun w : (smoothLocallyFinitePart IK (coind i τ)).toSubmodule ↦
        w.val.val k) hf
    let g : coindV i q.ker.toRepresentation :=
      ⟨fun k ↦ ⟨f.val.val k, hz k⟩, fun c k ↦ Subtype.ext (f.val.property c k)⟩
    have hgf : coindMap i j g = f.val := Subtype.ext (funext fun _ ↦ rfl)
    have hg : g ∈ smoothLocallyFinitePart IK (coind i q.ker.toRepresentation) :=
      (mem_smoothLocallyFinitePart_iff_of_injective (I := IK) _ hj g).mp (hgf.symm ▸ f.property)
    exact ⟨⟨g, hg⟩, Subtype.ext hgf⟩

end Smooth

section FiniteCoefficients

/-- For finite-dimensional normed coefficients the smooth locally finite
part of compact coinduction is precisely the smooth compact-finite
equivariant functions.

Blueprint: unitary_shimura.compact_coinduction_exactness
-/
theorem smoothLocallyFinitePart_coind_eq_smoothFiniteCoinduced
    {E H C K V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    [Group C] [Group K] [TopologicalSpace K] [ChartedSpace H K] [LieGroup I ∞ K]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
    [IsScalarTower ℝ ℂ V] [Module.Finite ℂ V]
    (i : C →* K) (ρ : Representation ℂ C V) :
    smoothLocallyFinitePart I (coind i ρ) =
      smoothFiniteCoinducedSubrepresentation I (MonoidHom.id K) i ρ := by
  ext f
  constructor
  · rintro ⟨S, hf, hS, hs⟩
    refine ⟨?_, ⟨S, hf, hS⟩⟩
    let ev : S.toSubmodule →ₗ[ℂ] V :=
      (LinearMap.proj (1 : K)).comp ((coindV i ρ).subtype.comp S.toSubmodule.subtype)
    have h := contMDiff_linearMap_finite_orbit (W := S.toSubmodule) (F := V)
      hS S.toRepresentation hs ev ⟨f, hf⟩
    change ContMDiff I 𝓘(ℝ, V) ∞ (fun k ↦ f.val (1 * k)) at h
    simpa only [one_mul] using h
  · intro hf
    let S := smoothFiniteCoinducedSubrepresentation I (MonoidHom.id K) i ρ
    let : AddCommGroup S.toSubmodule :=
      Submodule.addCommGroup (R := ℂ) (M := coindV i ρ) S.toSubmodule
    let j : S.toRepresentation.IntertwiningMap (coind i ρ) :=
      ⟨S.toSubmodule.subtype, fun k ↦ by ext; rfl⟩
    have hS := isSmoothLocallyFinite_smoothFiniteCoinduced
      I I (MonoidHom.id K) i ρ contMDiff_id
    obtain ⟨T, hw, hT, ht⟩ := hS ⟨f, hf⟩
    let : AddCommGroup T.toSubmodule :=
      Submodule.addCommGroup (R := ℂ) (M := S.toSubmodule) T.toSubmodule
    have hm : (⟨f, hf⟩ : S.toSubmodule) ∈ smoothLocallyFinitePart I S.toRepresentation := by
      refine ⟨T, hw, hT, ?_⟩
      exact smoothFiniteRepresentation_change_realScalars (I := I) (K := K)
        (V := T.toSubmodule) hT T.toRepresentation ht
    exact map_mem_smoothLocallyFinitePart j hm

end FiniteCoefficients

section Parabolic

variable {E H G V W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  [Group G] (P K : Subgroup G) [TopologicalSpace K] [ChartedSpace H K]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

private abbrev parabolicCompactPart (σ : Representation ℂ P V) :=
  smoothLocallyFinitePart I ((coind P.subtype σ).comp K.subtype)

private abbrev intersectionCompactPart (σ : Representation ℂ P V) :=
  smoothLocallyFinitePart I
    (coind (P.comap K.subtype).subtype (σ.comp (K.subtype.subgroupComap P)))

/-- When the parabolic and compact subgroups multiply onto the group,
restriction identifies the smooth compact-finite parts of the two
equivariant-function realizations for arbitrary inducing coefficients.

Blueprint: unitary_shimura.compact_coinduction_exactness
-/
def restrictSmoothLocallyFiniteCoinducedEquiv (σ : Representation ℂ P V)
    (hPK : ∀ g : G, ∃ p : P, ∃ k : K, (p : G) * (k : G) = g) :
    Representation.Equiv (parabolicCompactPart I P K σ).toRepresentation
      (intersectionCompactPart I P K σ).toRepresentation := by
  classical
  let r := restrictCoinduced P K σ
  have hr := restrictCoinduced_injective P K σ hPK
  have h := hPK
  choose p k hp using h
  let R := smoothLocallyFinitePartMap I r
  apply R.ofBijective
  refine ⟨fun f g h ↦ Subtype.ext (hr (congrArg Subtype.val h)), ?_⟩
  intro f
  let g := extendCoinduced P K σ p k hp f.val
  have hg : r g = f.val := restrictCoinduced_extendCoinduced P K σ p k hp f.val
  have hmem : g ∈ parabolicCompactPart I P K σ :=
    (mem_smoothLocallyFinitePart_iff_of_injective (I := I) r hr g).mp (hg.symm ▸ f.property)
  exact ⟨⟨g, hmem⟩, Subtype.ext hg⟩

/-- The compact realization intertwiner is restriction of functions. -/
@[simp]
theorem restrictSmoothLocallyFiniteCoinducedEquiv_apply (σ : Representation ℂ P V)
    (hPK : ∀ g : G, ∃ p : P, ∃ k : K, (p : G) * (k : G) = g)
    (f : (parabolicCompactPart I P K σ).toSubmodule) (k : K) :
    (restrictSmoothLocallyFiniteCoinducedEquiv I P K σ hPK f).val.val k =
      f.val.val (k : G) := rfl

variable {EC HC : Type*} [NormedAddCommGroup EC] [NormedSpace ℝ EC] [TopologicalSpace HC]
  {IC : ModelWithCorners ℝ EC HC}
  [TopologicalSpace (P.comap K.subtype)] [ChartedSpace HC (P.comap K.subtype)]
  [IsTopologicalGroup (P.comap K.subtype)] [T2Space (P.comap K.subtype)]
  [CompactSpace (P.comap K.subtype)]

/-- A surjective map of parabolic inducing representations lifts every
smooth compact-finite equivariant function on the ambient group when
the source has smooth locally finite restriction to the compact
intersection.

Blueprint: unitary_shimura.compact_coinduction_exactness
-/
theorem smoothLocallyFinitePartMap_coind_parabolic_surjective
    (hi : ContMDiff IC I ∞ ((P.comap K.subtype).subtype : P.comap K.subtype → K))
    (hPK : ∀ g : G, ∃ p : P, ∃ k : K, (p : G) * (k : G) = g)
    {ρ : Representation ℂ P V} {τ : Representation ℂ P W}
    (hρ : IsSmoothLocallyFinite (I := IC) (ρ.comp (K.subtype.subgroupComap P)))
    (q : ρ.IntertwiningMap τ) (hq : Function.Surjective q) :
    Function.Surjective (smoothLocallyFinitePartMap I
      (IntertwiningMap.mk (coindMap P.subtype q).toLinearMap
        (fun k : K ↦ (coindMap P.subtype q).isIntertwining' (k : G)) :
        IntertwiningMap ((coind P.subtype ρ).comp K.subtype)
          ((coind P.subtype τ).comp K.subtype))) := by
  let j := K.subtype.subgroupComap P
  let qc : IntertwiningMap (ρ.comp j) (τ.comp j) :=
    ⟨q.toLinearMap, fun c ↦ q.isIntertwining' (j c)⟩
  let eρ := restrictSmoothLocallyFiniteCoinducedEquiv I P K ρ hPK
  let eτ := restrictSmoothLocallyFiniteCoinducedEquiv I P K τ hPK
  intro f
  obtain ⟨g, hg⟩ := smoothLocallyFinitePartMap_coind_surjective
    (P.comap K.subtype).subtype hi hρ qc hq (eτ f)
  refine ⟨eρ.symm g, ?_⟩
  apply Subtype.ext
  apply restrictCoinduced_injective P K τ hPK
  apply Subtype.ext
  funext k
  change q ((eρ.symm g).val.val (k : G)) = f.val.val (k : G)
  have he : (eρ.symm g).val.val (k : G) = g.val.val k :=
    congrArg (fun x : (intersectionCompactPart I P K ρ).toSubmodule ↦ x.val.val k)
      (eρ.apply_symm_apply g)
  rw [he]
  exact congrArg (fun x : (intersectionCompactPart I P K τ).toSubmodule ↦ x.val.val k) hg

end Parabolic

end Langlands.RealCoveringGroups
