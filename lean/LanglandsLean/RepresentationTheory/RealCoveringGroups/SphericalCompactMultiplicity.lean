import LanglandsLean.RepresentationTheory.RealCoveringGroups.SmoothCompactRealization
import Mathlib.RepresentationTheory.Invariants

/-! # The one-dimensional fixed space of the spherical principal series -/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open scoped Manifold ContDiff

namespace Langlands.RealCoveringGroups

/-- Covariant functions fixed under a subgroup are determined by their value
at the identity when the inducing subgroup and that subgroup cover the group.

Blueprint: unitary_shimura.smooth_compact_realization
-/
theorem injective_eval_one_invariants_coind_subrepresentation
    {G K V : Type*} [Group G] [Group K] [AddCommGroup V] [Module ℂ V]
    (i : K →* G) (B : Subgroup G) (σ : Representation ℂ B V)
    (W : Subrepresentation ((Representation.coind B.subtype σ).comp i))
    (L : Subgroup K)
    (hBL : ∀ g : G, ∃ b : B, ∃ l : L, (b : G) * i (l : K) = g) :
    Function.Injective (fun f : Representation.invariants
        (k := ℂ) (G := L) (V := W.toSubmodule) (W.toRepresentation.comp L.subtype) ↦
      f.val.val.val (1 : G)) := by
  have hfixed (f : Representation.invariants
      (k := ℂ) (G := L) (V := W.toSubmodule) (W.toRepresentation.comp L.subtype)) (l : L) :
      f.val.val.val (i (l : K)) = f.val.val.val (1 : G) := by
    have h := congrArg (fun v : W.toSubmodule ↦ v.val.val (1 : G)) (f.property l)
    change f.val.val.val (1 * i (l : K)) = f.val.val.val (1 : G) at h
    simpa only [one_mul] using h
  intro f g hfg
  apply Subtype.ext
  apply Subtype.ext
  apply Subtype.ext
  funext x
  obtain ⟨b, l, rfl⟩ := hBL x
  calc
    _ = σ b (f.val.val.val (i (l : K))) := f.val.val.property b _
    _ = σ b (f.val.val.val (1 : G)) := congrArg (σ b) (hfixed f l)
    _ = σ b (g.val.val.val (1 : G)) := congrArg (σ b) hfg
    _ = σ b (g.val.val.val (i (l : K))) := congrArg (σ b) (hfixed g l).symm
    _ = _ := (g.val.val.property b _).symm

/-- For a smooth scalar compact character trivial on `L`, the compact
realization has a one-dimensional `L`-fixed space if `K = M L`.

Blueprint: unitary_shimura.smooth_compact_realization
-/
theorem finrank_invariants_smoothFiniteCoinduced_compact_comp_eq_one
    {E H K : Type*} [Group K] [TopologicalSpace K]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) [ChartedSpace H K] [LieGroup I ∞ K]
    (M L : Subgroup K) (μ : Representation ℂ K ℂ)
    (hML : ∀ k : K, ∃ m : M, ∃ l : L, (m : K) * (l : K) = k)
    (hμL : ∀ l : L, μ (l : K) = 1)
    (hμ : ∀ v : ℂ, ContMDiff I 𝓘(ℝ, ℂ) ∞ (fun k : K ↦ μ k v)) :
    let W := smoothFiniteCoinducedSubrepresentation I (MonoidHom.id K) M.subtype
      (μ.comp M.subtype)
    Module.finrank ℂ (Representation.invariants
      (k := ℂ) (G := L) (V := W.toSubmodule) (W.toRepresentation.comp L.subtype)) = 1 := by
  dsimp only
  let W := smoothFiniteCoinducedSubrepresentation I (MonoidHom.id K) M.subtype
    (μ.comp M.subtype)
  let R := Representation.invariants
    (k := ℂ) (G := L) (V := W.toSubmodule) (W.toRepresentation.comp L.subtype)
  let ev : R →ₗ[ℂ] ℂ :=
    (LinearMap.proj (1 : K)).comp
      ((Representation.coindV M.subtype (μ.comp M.subtype)).subtype.comp
        (W.toSubmodule.subtype.comp R.subtype))
  have hev : Function.Injective ev :=
    injective_eval_one_invariants_coind_subrepresentation
      (MonoidHom.id K) M (μ.comp M.subtype) W L hML
  obtain ⟨f, hf⟩ := exists_orbitFunction_smoothFiniteCoinduced_compact M μ hμ (1 : ℂ)
  have hfL : ∀ l : L, (W.toRepresentation.comp L.subtype) l f = f := by
    intro l
    apply Subtype.ext
    apply Subtype.ext
    funext k
    change f.val.val (k * (l : K)) = f.val.val k
    rw [hf, hf, map_mul, Module.End.mul_apply, hμL l, Module.End.one_apply]
  let w : R := ⟨f, hfL⟩
  have hw : ev w = 1 := by
    change f.val.val (1 : K) = 1
    simpa only [map_one, Module.End.one_apply] using hf (1 : K)
  have hsurj : Function.Surjective ev := by
    intro c
    refine ⟨c • w, ?_⟩
    rw [map_smul, hw, smul_eq_mul, mul_one]
  simpa only [Module.finrank_self] using (LinearEquiv.ofBijective ev ⟨hev, hsurj⟩).finrank_eq

/-- Equivalent complex representations have invariant subspaces of equal
complex dimension.

Blueprint: unitary_shimura.smooth_compact_realization
-/
theorem finrank_invariants_of_equiv
    {H V W : Type*} [Group H] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ H V} {π : Representation ℂ H W} (e : Representation.Equiv ρ π) :
    Module.finrank ℂ ρ.invariants = Module.finrank ℂ π.invariants := by
  let eF : ρ.invariants ≃ₗ[ℂ] π.invariants :=
    { toFun := fun v ↦ ⟨e v, fun k ↦
        (e.toIntertwiningMap.isIntertwining ρ π k v).symm.trans (congrArg e (v.property k))⟩
      invFun := fun w ↦ ⟨e.symm w, fun k ↦
        (e.symm.toIntertwiningMap.isIntertwining π ρ k w).symm.trans
          (congrArg e.symm (w.property k))⟩
      left_inv := fun v ↦ Subtype.ext (e.symm_apply_apply v)
      right_inv := fun w ↦ Subtype.ext (e.apply_symm_apply w)
      map_add' := fun v w ↦ Subtype.ext (e.map_add v w)
      map_smul' := fun c v ↦ Subtype.ext (e.map_smul c v) }
  exact eF.finrank_eq

/-- The multiplicity of the trivial complex line is the dimension of the
space of fixed vectors.

Blueprint: unitary_shimura.smooth_compact_realization
-/
theorem finrank_invariants_eq_finrank_intertwiningMap_trivial
    {K V : Type*} [Group K] [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ K V) :
    Module.finrank ℂ ρ.invariants =
      Module.finrank ℂ (Representation.IntertwiningMap (Representation.trivial ℂ K ℂ) ρ) := by
  let μ := Representation.trivial ℂ K ℂ
  let e : μ.IntertwiningMap ρ ≃ₗ[ℂ] ρ.invariants :=
    { toFun := fun f ↦ ⟨f 1, fun k ↦ by
        simpa only [μ, Representation.trivial_apply, Module.End.one_apply] using
          (f.isIntertwining μ ρ k 1).symm⟩
      invFun := fun w ↦
        ⟨(LinearMap.id : ℂ →ₗ[ℂ] ℂ).smulRight (w : V), fun k ↦ by
          apply LinearMap.ext
          intro c
          change c • (w : V) = ρ k (c • (w : V))
          rw [map_smul, w.property k]⟩
      left_inv := fun f ↦ by
        apply DFunLike.ext
        intro c
        change c • f 1 = f c
        have hc := f.toLinearMap.map_smul c (1 : ℂ)
        change f (c * 1) = c • f 1 at hc
        simpa only [mul_one] using hc.symm
      right_inv := fun w ↦ Subtype.ext (one_smul ℂ (w : V))
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  exact e.finrank_eq.symm

/-- Every representation on the complex line is irreducible.

Blueprint: unitary_shimura.smooth_compact_realization
-/
theorem irreducible_complex_line {K : Type*} [Group K]
    (ρ : Representation ℂ K ℂ) : Representation.IsIrreducible ρ := by
  refine { exists_pair_ne := ⟨⊥, ⊤, ?_⟩, eq_bot_or_eq_top := ?_ }
  · intro h
    have he : (⊥ : Submodule ℂ ℂ) = ⊤ := congrArg Subrepresentation.toSubmodule h
    exact bot_ne_top he
  · intro S
    rcases eq_bot_or_eq_top S.toSubmodule with hS | hS
    · left
      apply Subrepresentation.toSubmodule_injective
      change S.toSubmodule = (⊥ : Submodule ℂ ℂ)
      exact hS
    · right
      apply Subrepresentation.toSubmodule_injective
      change S.toSubmodule = (⊤ : Submodule ℂ ℂ)
      exact hS

variable {EG HG EB HB EK HK G : Type*} [Group G] [TopologicalSpace G]
  [NormedAddCommGroup EG] [NormedSpace ℝ EG] [TopologicalSpace HG]
  (IG : ModelWithCorners ℝ EG HG) [ChartedSpace HG G] [LieGroup IG ∞ G]
  (B K : Subgroup G)
  [NormedAddCommGroup EB] [NormedSpace ℝ EB] [TopologicalSpace HB]
  (IB : ModelWithCorners ℝ EB HB) [ChartedSpace HB B]
  [NormedAddCommGroup EK] [NormedSpace ℝ EK] [TopologicalSpace HK]
  (IK : ModelWithCorners ℝ EK HK) [ChartedSpace HK K] [LieGroup IK ∞ K]
  (σ : Representation ℂ B ℂ)

set_option quotPrecheck false
local notation "M" => B.comap K.subtype
local notation "F" => smoothFiniteCoinducedSubrepresentation IG K.subtype B.subtype σ

local instance : AddCommGroup ((F).toSubmodule) :=
  Submodule.addCommGroup (R := ℂ) (F).toSubmodule

/-- A scalar induced representation with smooth compact realization has a
one-dimensional fixed space when its inducing action is trivial on the
intersection with the compact subgroup.

Blueprint: unitary_shimura.smooth_compact_realization
-/
theorem finrank_invariants_smoothFiniteCoinduced_eq_one
    (hi : ContMDiff IK IG ∞ (K.subtype : K → G))
    (b : G → B) (k : G → K) (hBK : ∀ g, (b g : G) * (k g : G) = g)
    (hb : ContMDiff IG IB ∞ b) (hk : ContMDiff IG IK ∞ k)
    (hσ : ∀ v : ℂ, ContMDiff IB 𝓘(ℝ, ℂ) ∞ (fun p : B ↦ σ p v))
    (hres : σ.comp (K.subtype.subgroupComap B) = Representation.trivial ℂ M ℂ) :
    Module.finrank ℂ (Representation.invariants (F).toRepresentation) = 1 := by
  let μ := Representation.trivial ℂ K ℂ
  let : Representation.IsIrreducible (μ.comp (M).subtype) :=
    irreducible_complex_line (μ.comp (M).subtype)
  rw [finrank_invariants_eq_finrank_intertwiningMap_trivial]
  apply finrank_intertwiningMap_smoothFiniteCoinduced IG B K IB IK σ hi b k hBK hb hk hσ μ
  · intro v
    exact contMDiff_const
  · exact hres

end Langlands.RealCoveringGroups
