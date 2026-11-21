import LanglandsLean.RepresentationTheory.RealCoveringGroups.SmoothFiniteCoinduction
import Mathlib.RepresentationTheory.Coinduced
import Mathlib.RepresentationTheory.Irreducible
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Multiplicity one in the compact realization

The home node is `unitary_shimura.compact_induction_multiplicity_one`.
Mathlib's coinduced representation consists of the equivariant functions
with right translation. The indicated subrepresentation is allowed to impose
further conditions, such as smoothness and compact finiteness.
-/

noncomputable section

namespace Langlands.RealCoveringGroups

section Algebraic

variable {K V : Type*} [Group K] [AddCommGroup V] [Module ℂ V]
  (M : Subgroup K) (μ : Representation ℂ K V)
  (W : Subrepresentation (Representation.coind M.subtype (μ.comp M.subtype)))

private def orbitFunction (v : V) : Representation.coindV M.subtype (μ.comp M.subtype) :=
  ⟨fun k ↦ μ k v, fun m k ↦ by simp [map_mul, Module.End.mul_apply]⟩


private def orbitCoinducedMap :
    Representation.IntertwiningMap μ (Representation.coind M.subtype (μ.comp M.subtype)) where
  toLinearMap :=
    { toFun := orbitFunction M μ
      map_add' := fun v w ↦ Subtype.ext (funext fun k ↦ map_add (μ k) v w)
      map_smul' := fun c v ↦ Subtype.ext (funext fun k ↦ map_smul (μ k) c v) }
  isIntertwining' k := by
    ext v l
    change μ l (μ k v) = μ (l * k) v
    rw [map_mul, Module.End.mul_apply]

private def evaluateIntertwiner :
    Representation.IntertwiningMap μ W.toRepresentation →ₗ[ℂ]
      Representation.IntertwiningMap (μ.comp M.subtype) (μ.comp M.subtype) where
  toFun f :=
    ⟨(LinearMap.proj 1).comp
      (((Representation.coindV M.subtype (μ.comp M.subtype)).subtype).comp
        (W.toSubmodule.subtype.comp f.toLinearMap)), fun m ↦ by
      ext v
      have hf := Representation.IntertwiningMap.isIntertwining μ W.toRepresentation f (m : K) v
      have h := congrArg (fun w : W.toSubmodule ↦ w.val.val (1 : K)) hf
      change (f (μ (m : K) v)).val.val 1 = (f v).val.val (1 * (m : K)) at h
      change (f (μ (m : K) v)).val.val 1 = μ (m : K) ((f v).val.val 1)
      rw [h, one_mul]
      simpa using (f v).val.property m (1 : K)⟩
  map_add' f g := by ext v; rfl
  map_smul' c f := by ext v; rfl

private theorem evaluateIntertwiner_injective :
    Function.Injective (evaluateIntertwiner M μ W) := by
  intro f g h
  ext v k
  have eval (a : Representation.IntertwiningMap μ W.toRepresentation) :
      (a (μ k v)).val.val 1 = (a v).val.val k := by
    have he := congrArg (fun w : W.toSubmodule ↦ w.val.val (1 : K))
      (Representation.IntertwiningMap.isIntertwining μ W.toRepresentation a k v)
    change (a (μ k v)).val.val 1 = (a v).val.val (1 * k) at he
    simpa only [one_mul] using he
  change (f v).val.val k = (g v).val.val k
  rw [← eval f, ← eval g]
  exact DFunLike.congr_fun h (μ k v)

/-- An irreducible inducing type has multiplicity one in any compact
realization containing the orbit functions of its extension.

Blueprint: unitary_shimura.compact_induction_multiplicity_one
-/
theorem finrank_intertwiningMap_coind_subrepresentation [FiniteDimensional ℂ V]
    [Representation.IsIrreducible (μ.comp M.subtype)]
    (hW : ∀ v : V, ∃ f : W.toSubmodule, ∀ k : K, f.val.val k = μ k v) :
    Module.finrank ℂ (Representation.IntertwiningMap μ W.toRepresentation) = 1 := by
  have hmem (v : V) : orbitFunction M μ v ∈ W.toSubmodule := by
    obtain ⟨f, hf⟩ := hW v
    have heq : f.val = orbitFunction M μ v := Subtype.ext (funext hf)
    exact heq ▸ f.property
  let f : Representation.IntertwiningMap μ W.toRepresentation :=
    ⟨(orbitCoinducedMap M μ).toLinearMap.codRestrict W.toSubmodule hmem, fun k ↦ by
      ext v l
      exact congrArg (fun w : Representation.coindV M.subtype (μ.comp M.subtype) ↦ w.val l)
        ((orbitCoinducedMap M μ).isIntertwining _ _ k v)⟩
  have hf : evaluateIntertwiner M μ W f = 1 := by
    ext v
    change μ 1 v = v
    simp
  have hsurj : Function.Surjective (evaluateIntertwiner M μ W) := by
    intro g
    obtain ⟨c, hc⟩ := (Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed
      (ρ := μ.comp M.subtype)).surjective g
    refine ⟨c • f, ?_⟩
    rw [map_smul, hf, ← Algebra.algebraMap_eq_smul_one, hc]
  rw [LinearEquiv.finrank_eq
    (LinearEquiv.ofBijective (evaluateIntertwiner M μ W)
      ⟨evaluateIntertwiner_injective M μ W, hsurj⟩)]
  exact Representation.IsIrreducible.finrank_intertwiningMap_self _


end Algebraic

/-- If a compact type has irreducible restriction to the inducing subgroup,
its occurrence in a subrepresentation of coinduction determines the
irreducible inducing type.

Blueprint: unitary_shimura.compact_induction_multiplicity_one
-/
theorem nonempty_equiv_restriction_of_coind_occurrence
    {K U V : Type*} [Group K] [AddCommGroup U] [Module ℂ U]
    [AddCommGroup V] [Module ℂ V] (M : Subgroup K)
    (μ : Representation ℂ K U) (δ : Representation ℂ M V)
    [Representation.IsIrreducible (μ.comp M.subtype)] [Representation.IsIrreducible δ]
    (W : Subrepresentation (Representation.coind M.subtype δ))
    (f : μ.IntertwiningMap W.toRepresentation) (hf : f ≠ 0) :
    Nonempty (Representation.Equiv (μ.comp M.subtype) δ) := by
  have eval_translate (u : U) (k : K) :
      (f (μ k u)).val.val 1 = (f u).val.val k := by
    have h := congrArg (fun w : W.toSubmodule ↦ w.val.val (1 : K))
      (f.isIntertwining μ W.toRepresentation k u)
    change (f (μ k u)).val.val 1 = (f u).val.val (1 * k) at h
    simpa only [one_mul] using h
  let T : Representation.IntertwiningMap (μ.comp M.subtype) δ :=
    ⟨(LinearMap.proj (1 : K)).comp
        ((Representation.coindV M.subtype δ).subtype.comp
          (W.toSubmodule.subtype.comp f.toLinearMap)), by
      intro m
      ext u
      change (f (μ (m : K) u)).val.val 1 = δ m ((f u).val.val 1)
      rw [eval_translate]
      simpa only [mul_one, Subgroup.subtype_apply] using (f u).val.property m (1 : K)⟩
  have hT : T ≠ 0 := by
    intro h
    apply hf
    ext u k
    change (f u).val.val k = 0
    rw [← eval_translate]
    exact DFunLike.congr_fun h (μ k u)
  exact ⟨T.ofBijective ((Representation.IsIrreducible.bijective_or_eq_zero T).resolve_right hT)⟩

section Smooth

open scoped Manifold ContDiff

variable {EK HK K V : Type*} [Group K] [NormedAddCommGroup EK] [NormedSpace ℝ EK]
  [TopologicalSpace HK] [TopologicalSpace K] {IK : ModelWithCorners ℝ EK HK}
  [ChartedSpace HK K] [LieGroup IK ∞ K]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V]
  (M : Subgroup K) (μ : Representation ℂ K V)

/-- The original orbit functions of a smooth finite-dimensional compact type
belong to the smooth compact-finite induced representation.

Blueprint: unitary_shimura.smooth_compact_realization
-/
theorem exists_orbitFunction_smoothFiniteCoinduced_compact
    [Module.Finite ℂ V]
    (hμ : ∀ v : V, ContMDiff IK 𝓘(ℝ, V) ∞ (fun k ↦ μ k v)) (v : V) :
    ∃ f : (smoothFiniteCoinducedSubrepresentation IK (MonoidHom.id K) M.subtype
        (μ.comp M.subtype)).toSubmodule,
      ∀ k : K, f.val.val k = μ k v := by
  let f := orbitCoinducedMap M μ
  have hf : f v ∈ smoothFiniteCoinducedSubrepresentation IK (MonoidHom.id K) M.subtype
      (μ.comp M.subtype) :=
    ⟨hμ v, f.range, ⟨v, rfl⟩, Module.Finite.range f.toLinearMap⟩
  exact ⟨⟨f v, hf⟩, fun _ ↦ rfl⟩

/-- The orbit functions of a smooth compact type belong to the smooth
compact-finite induced representation. Hence the compact type has
multiplicity one if its restriction to the inducing subgroup is irreducible.

Blueprint: unitary_shimura.smooth_compact_realization
-/
theorem finrank_intertwiningMap_smoothFiniteCoinduced_compact
    [Module.Finite ℂ V] [Representation.IsIrreducible (μ.comp M.subtype)]
    (hμ : ∀ v : V, ContMDiff IK 𝓘(ℝ, V) ∞ (fun k ↦ μ k v)) :
    Module.finrank ℂ (Representation.IntertwiningMap μ
      (smoothFiniteCoinducedSubrepresentation IK (MonoidHom.id K) M.subtype
        (μ.comp M.subtype)).toRepresentation) = 1 := by
  let W := smoothFiniteCoinducedSubrepresentation IK (MonoidHom.id K) M.subtype
    (μ.comp M.subtype)
  apply finrank_intertwiningMap_coind_subrepresentation M μ W
  intro v
  let f := orbitCoinducedMap M μ
  have hf : f v ∈ W :=
    ⟨hμ v, f.range, ⟨v, rfl⟩, Module.Finite.range f.toLinearMap⟩
  exact ⟨⟨f v, hf⟩, fun _ ↦ rfl⟩

end Smooth

end Langlands.RealCoveringGroups
