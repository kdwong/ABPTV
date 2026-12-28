import LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.SmoothLocallyFinitePart
import LanglandsLean.RepresentationTheory.HarishChandra.KTypes.FiniteCompactIntertwinerLifting
import LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.SmoothRepresentationRestriction
import LanglandsLean.RepresentationTheory.HarishChandra.CompactPicture.SmoothInducedCompactAction
import LanglandsLean.RepresentationTheory.HarishChandra.Induction.CoinducedRestriction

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

attribute [local instance] complexModuleReal complexModuleScalarTower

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

end Langlands.RealCoveringGroups
