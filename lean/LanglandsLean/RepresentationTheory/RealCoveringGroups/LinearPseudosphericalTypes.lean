import LanglandsLean.RepresentationTheory.RealCoveringGroups.PeriodicCompactSpectrum
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactTypeLevel
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactRotationGeneration
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactRootSpan
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CartanFixedDifferential
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.RepresentationTheory.Irreducible

/-!
# Pseudospherical types for linear groups

The home entry is `unitary_shimura.linear_pseudospherical_types`.
The first result proves the spectral criterion of ABPTV Lemma 4.19 on the
original smooth rotations, given their period and generation of the identity
component. The second proves the character descent from the prescribed
endpoints once they generate the kernel of the component homomorphism.
-/

noncomputable section

open scoped Manifold ContDiff

namespace Langlands.RealCoveringGroups

variable {E H K V ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [ChartedSpace H K]
  [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]

omit [IsTopologicalGroup K] in
private theorem two_pi_period_imaginary_eigenvalue_eq_zero
    (hV : Module.Finite ℂ V) (ρ : Representation ℂ K V)
    (hρ : IsSmoothFiniteRepresentation (I := I) hV ρ)
    (γ : ℝ → K) (hs : ContMDiff 𝓘(ℝ, ℝ) I ∞ γ) (h0 : γ 0 = 1)
    (hmul : ∀ s t, γ (s + t) = γ s * γ t) (hperiod : γ (2 * Real.pi) = 1)
    (z : ℂ) (hz : (imaginaryFiniteRepresentationDifferential hV ρ hρ
      (rootCompactGenerator (I := I) γ h0)).HasEigenvalue z) (hb : ‖z‖ ≤ 1 / 2) :
    z = 0 := by
  obtain ⟨n, hn⟩ := two_pi_period_imaginary_eigenvalue hV ρ hρ γ hs h0 hmul hperiod z hz
  rw [hn, Complex.norm_intCast] at hb
  have hlt : (|n| : ℝ) < 1 := by linarith
  have hlt' : |n| < 1 := by exact_mod_cast hlt
  obtain ⟨hl, hu⟩ := abs_lt.mp hlt'
  have : n = 0 := by omega
  simp [hn, this]

/-- For rotations of period two pi that generate the identity component, a
smooth finite-dimensional representation has level at most one half exactly
when it is trivial on the identity component.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem hasRepresentationLevelAtMost_half_iff_trivial_on_identityComponent
    (hV : Module.Finite ℂ V) (ρ : Representation ℂ K V)
    (hρ : IsSmoothFiniteRepresentation (I := I) hV ρ)
    (γ : ι → ℝ → K) (hs : ∀ i, ContMDiff 𝓘(ℝ, ℝ) I ∞ (γ i))
    (h0 : ∀ i, γ i 0 = 1) (hmul : ∀ i s t, γ i (s + t) = γ i s * γ i t)
    (hperiod : ∀ i, γ i (2 * Real.pi) = 1)
    (hgen : Subgroup.closure (Set.range fun p : ι × ℝ ↦ γ p.1 p.2) =
      Subgroup.connectedComponentOfOne K) :
    HasRepresentationLevelAtMost hV ρ hρ
      (fun i ↦ rootCompactGenerator (I := I) (γ i) (h0 i)) (1 / 2) ↔
      ∀ k ∈ Subgroup.connectedComponentOfOne K, ρ k = 1 := by
  constructor
  · intro h
    have hcurve (i : ι) (t : ℝ) : ρ (γ i t) = 1 := by
      let Z := rootCompactGenerator (I := I) (γ i) (h0 i)
      let D := finiteRepresentationDifferential hV ρ hρ Z
      have hspan : ⨆ b : ℂ, D.eigenspace b = ⊤ :=
        iSup_eigenspace_finiteRepresentationDifferential_eq_top_of_period hV ρ hρ
          (γ i) (hs i) (h0 i) (hmul i) (2 * Real.pi) (by positivity) (hperiod i)
      have hker : (⨆ b : ℂ, D.eigenspace b) ≤ LinearMap.ker (ρ (γ i t) - 1) := by
        refine iSup_le fun b v hv ↦ ?_
        rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero, Module.End.one_apply]
        by_cases hv0 : v = 0
        · simp [hv0]
        have he := Module.End.mem_eigenspace_iff.mp hv
        have hz : (imaginaryFiniteRepresentationDifferential hV ρ hρ Z).HasEigenvalue
            (Complex.I * b) := by
          apply Module.End.hasEigenvalue_of_hasEigenvector (x := v)
          refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, hv0⟩
          change Complex.I • D v = (Complex.I * b) • v
          rw [he, smul_smul]
        have hb := two_pi_period_imaginary_eigenvalue_eq_zero hV ρ hρ
          (γ i) (hs i) (h0 i) (hmul i) (hperiod i) (Complex.I * b) hz (h.2 i _ hz)
        have hb0 : b = 0 := (mul_eq_zero.mp hb).resolve_left Complex.I_ne_zero
        rw [oneParameter_apply_of_eigenvector hV ρ hρ (γ i) (hs i) (h0 i)
          (hmul i) v b he t, hb0, zero_mul, Complex.exp_zero, one_smul]
      ext v
      have hv : v ∈ LinearMap.ker (ρ (γ i t) - 1) := hker (by simp [hspan])
      simpa only [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero] using hv
    have hk : Subgroup.connectedComponentOfOne K ≤ ρ.toHomUnits.ker := by
      rw [← hgen]
      apply (Subgroup.closure_le _).mpr
      rintro _ ⟨⟨i, t⟩, rfl⟩
      exact Units.ext (hcurve i t)
    intro k hmem
    exact congrArg Units.val (hk hmem)
  · intro h
    refine ⟨by norm_num, fun i z hz ↦ ?_⟩
    have hγ (t : ℝ) : ρ (γ i t) = 1 := h _ (hgen ▸ Subgroup.subset_closure ⟨(i, t), rfl⟩)
    have hD := finiteRepresentationDifferential_eq_zero_of_trivial_curve
      hV ρ hρ (γ i) (hs i) (h0 i) hγ
    have hzero : imaginaryFiniteRepresentationDifferential hV ρ hρ
        (rootCompactGenerator (I := I) (γ i) (h0 i)) = 0 := by
      ext v
      rw [imaginaryFiniteRepresentationDifferential_apply,
        ← finiteRepresentationDifferential_apply hV ρ hρ, hD]
      simp
    obtain ⟨v, hv⟩ := hz.exists_hasEigenvector
    have hz0 : z = 0 := (smul_eq_zero.mp (by
      simpa only [hzero, LinearMap.zero_apply] using hv.apply_eq_smul.symm)).resolve_right hv.2
    simp [hz0]

/-- A spanning family of two-pi-periodic rotations detects triviality on
the identity component. The spanning hypothesis is on the actual compact
tangent generators.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem hasRepresentationLevelAtMost_half_iff_of_span
    [FiniteDimensional ℝ E] [LieGroup I ∞ K] [Fintype ι]
    (hV : Module.Finite ℂ V) (ρ : Representation ℂ K V)
    (hρ : IsSmoothFiniteRepresentation (I := I) hV ρ)
    (γ : ι → ℝ → K) (hs : ∀ i, ContMDiff 𝓘(ℝ, ℝ) I ∞ (γ i))
    (h0 : ∀ i, γ i 0 = 1) (hmul : ∀ i s t, γ i (s + t) = γ i s * γ i t)
    (hperiod : ∀ i, γ i (2 * Real.pi) = 1)
    (hspan : Submodule.span ℝ (Set.range fun i ↦ rootCompactGenerator (I := I) (γ i) (h0 i)) =
      ⊤) :
    HasRepresentationLevelAtMost hV ρ hρ
      (fun i ↦ rootCompactGenerator (I := I) (γ i) (h0 i)) (1 / 2) ↔
      ∀ k ∈ Subgroup.connectedComponentOfOne K, ρ k = 1 :=
  hasRepresentationLevelAtMost_half_iff_trivial_on_identityComponent hV ρ hρ γ hs h0 hmul
    hperiod (closure_curves_eq_connectedComponentOfOne γ hs h0 hspan)

/-- A character factors uniquely through a surjection whose kernel is
generated by the prescribed endpoints exactly when it is trivial on each
endpoint. This applies to the homomorphism from the compact part of a
split Cartan to the component group.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem existsUnique_character_comp_iff_trivial_on_generators
    {M C ι : Type*} [Group M] [Group C] (p : M →* C) (hp : Function.Surjective p)
    (m : ι → M) (hm : Subgroup.closure (Set.range m) = p.ker) (δ : M →* ℂˣ) :
    (∃! χ : C →* ℂˣ, χ.comp p = δ) ↔ ∀ i, δ (m i) = 1 := by
  constructor
  · rintro ⟨χ, rfl, _⟩ i
    have hi : m i ∈ p.ker := hm ▸ Subgroup.subset_closure ⟨i, rfl⟩
    change χ (p (m i)) = 1
    rw [MonoidHom.mem_ker.mp hi, map_one]
  · intro h
    have hk : p.ker ≤ δ.ker := by
      rw [← hm]
      exact (Subgroup.closure_le _).mpr (by rintro _ ⟨i, rfl⟩; exact h i)
    let q := QuotientGroup.quotientKerEquivOfSurjective p hp
    let χ := (QuotientGroup.lift p.ker δ hk).comp q.symm.toMonoidHom
    have hχ : χ.comp p = δ := by
      apply MonoidHom.ext
      intro x
      have hx : q.symm (p x) = (x : M ⧸ p.ker) := q.symm_apply_eq.mpr rfl
      change QuotientGroup.lift p.ker δ hk (q.symm (p x)) = δ x
      rw [hx]
      rfl
    refine ⟨χ, hχ, fun η hη ↦ ?_⟩
    apply MonoidHom.ext
    intro y
    obtain ⟨x, rfl⟩ := hp y
    exact DFunLike.congr_fun (hη.trans hχ.symm) x

/-- For involutive endpoints, the condition defining a pseudospherical
character is exactly the condition for descent to the component quotient.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem existsUnique_character_comp_iff_no_neg_one
    {M C ι : Type*} [Group M] [Group C] (p : M →* C) (hp : Function.Surjective p)
    (m : ι → M) (hm : Subgroup.closure (Set.range m) = p.ker)
    (horder : ∀ i, m i ^ 2 = 1) (δ : M →* ℂˣ) :
    (∃! χ : C →* ℂˣ, χ.comp p = δ) ↔ ∀ i, (δ (m i) : ℂ) ≠ -1 := by
  rw [existsUnique_character_comp_iff_trivial_on_generators p hp m hm δ]
  apply forall_congr'
  intro i
  have hs : (δ (m i) : ℂ) ^ 2 = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← map_pow, horder, map_one, Units.val_one]
  constructor
  · intro h
    rw [h, Units.val_one]
    norm_num
  · intro h
    apply Units.ext
    exact (sq_eq_one_iff.mp hs).resolve_right h

set_option backward.isDefEq.respectTransparency false in
/-- An irreducible finite-dimensional complex representation trivial on
the kernel of an abelian quotient acts by a unique character of that
quotient.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem existsUnique_componentCharacter_of_irreducible
    {K C V : Type*} [Group K] [Group C] [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    (q : K →* C) (hq : Function.Surjective q) (hC : ∀ x y : C, Commute x y)
    (ρ : Representation ℂ K V) [Representation.IsIrreducible ρ]
    (htriv : ∀ k ∈ q.ker, ρ k = 1) :
    Module.finrank ℂ V = 1 ∧ ∃! χ : C →* ℂˣ, ∀ k v, ρ k v = (χ (q k) : ℂ) • v := by
  have hfib (x y : K) (h : q x = q y) : ρ x = ρ y := by
    have hxy : x * y⁻¹ ∈ q.ker := MonoidHom.mem_ker.mpr (by rw [map_mul, map_inv, h, mul_inv_cancel])
    calc
      ρ x = ρ (x * y⁻¹ * y) := by rw [inv_mul_cancel_right]
      _ = ρ (x * y⁻¹) * ρ y := map_mul _ _ _
      _ = ρ y := by rw [htriv _ hxy, one_mul]
  have hcomm (x y : K) : ρ (x * y) = ρ (y * x) :=
    hfib _ _ (by rw [map_mul, map_mul, (hC (q x) (q y)).eq])
  let e : ℂ ≃ₐ[ℂ] ρ.IntertwiningMap ρ :=
    AlgEquiv.ofBijective (Algebra.ofId ℂ (ρ.IntertwiningMap ρ))
      Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed
  let c : K →* ρ.IntertwiningMap ρ :=
    { toFun := fun k ↦ ⟨ρ k, fun l ↦ by
        change ρ k * ρ l = ρ l * ρ k
        rw [← map_mul, ← map_mul, hcomm]⟩
      map_one' := by
        apply Representation.IntertwiningMap.ext
        exact ρ.map_one
      map_mul' := fun k l ↦ by
        apply Representation.IntertwiningMap.ext
        exact ρ.map_mul k l }
  let η : K →* ℂˣ := (Units.map e.symm.toMonoidHom).comp c.toHomUnits
  have hη (k : K) (v : V) : ρ k v = (η k : ℂ) • v :=
    (congrArg (fun f : ρ.IntertwiningMap ρ ↦ f v) (e.apply_symm_apply (c k))).symm
  let : Nontrivial V := by
    by_contra h
    let : Subsingleton V := not_nontrivial_iff_subsingleton.mp h
    exact (bot_ne_top : (⊥ : Subrepresentation ρ) ≠ ⊤)
      (Subrepresentation.toSubmodule_injective (Subsingleton.elim _ _))
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
  let W : Subrepresentation ρ :=
    { toSubmodule := ℂ ∙ v₀
      apply_mem_toSubmodule := fun k v hv ↦ by
        rw [hη]
        exact (ℂ ∙ v₀ : Submodule ℂ V).smul_mem _ hv }
  have hW₀ : W ≠ ⊥ := by
    intro h
    have he : (ℂ ∙ v₀ : Submodule ℂ V) = ⊥ := congrArg Subrepresentation.toSubmodule h
    have hv : v₀ ∈ (ℂ ∙ v₀ : Submodule ℂ V) := Submodule.subset_span (Set.mem_singleton _)
    rw [he, Submodule.mem_bot] at hv
    exact hv₀ hv
  have hW : (ℂ ∙ v₀ : Submodule ℂ V) = ⊤ :=
    congrArg Subrepresentation.toSubmodule ((eq_bot_or_eq_top W).resolve_left hW₀)
  have hdim := finrank_span_singleton (K := ℂ) hv₀
  rw [hW, finrank_top] at hdim
  have hker : q.ker ≤ η.ker := by
    intro k hk
    apply MonoidHom.mem_ker.mpr
    apply Units.ext
    apply smul_left_injective ℂ hv₀
    change (η k : ℂ) • v₀ = (1 : ℂ) • v₀
    rw [← hη k v₀, htriv k hk, one_smul, Module.End.one_apply]
  let p := QuotientGroup.quotientKerEquivOfSurjective q hq
  let χ := (QuotientGroup.lift q.ker η hker).comp p.symm.toMonoidHom
  have hχ (k : K) : χ (q k) = η k := by
    change QuotientGroup.lift q.ker η hker (p.symm (q k)) = η k
    rw [show p.symm (q k) = (k : K ⧸ q.ker) from p.symm_apply_eq.mpr rfl]
    rfl
  refine ⟨hdim, χ, fun k v ↦ by rw [hχ]; exact hη k v, fun ψ hψ ↦ ?_⟩
  apply MonoidHom.ext
  intro y
  obtain ⟨k, rfl⟩ := hq y
  apply Units.ext
  exact smul_left_injective ℂ hv₀ ((hψ k v₀).symm.trans (by rw [hχ]; exact hη k v₀))

end Langlands.RealCoveringGroups

namespace Langlands.RealCoveringGroups

open LieAlgebra LieModule

section FixedCompactSubgroup

variable {EG HG G EK HK V : Type*}
  [NormedAddCommGroup EG] [NormedSpace ℝ EG] [CompleteSpace EG] [FiniteDimensional ℝ EG]
  [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [ChartedSpace HG G] [LieGroup IG ∞ G] [BoundarylessManifold IG G]
  (θ : MulAut G)
  [NormedAddCommGroup EK] [NormedSpace ℝ EK] [FiniteDimensional ℝ EK]
  [TopologicalSpace HK] {IK : ModelWithCorners ℝ EK HK}
  [ChartedSpace HK (cartanFixedSubgroup θ)] [LieGroup IK ∞ (cartanFixedSubgroup θ)]
  [BoundarylessManifold IK (cartanFixedSubgroup θ)]
  [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]

local instance : LieGroup IG (minSmoothness ℝ 3) G :=
  LieGroup.of_le (n := ∞) (by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact ENat.LEInfty.out)

local instance : FiniteDimensional ℝ (GroupLieAlgebra IG G) := by
  change FiniteDimensional ℝ EG
  infer_instance

local notation "K" => cartanFixedSubgroup θ
local notation "g" => GroupLieAlgebra IG G

/-- For the actual fixed compact subgroup, the normalized rotations of a
linear group detect triviality on its identity component. Their spanning
property follows from the split Cartan and fixed-subgroup differential
comparisons.

Blueprint: unitary_shimura.linear_pseudospherical_criteria
-/
theorem hasRepresentationLevelAtMost_half_iff_trivial_on_fixedCompactIdentityComponent
    [HasCentralRadical ℝ g] (a : LieSubalgebra ℝ g)
    [a.IsCartanSubalgebra] [IsTriangularizable ℝ a g]
    (hθ : ContMDiff IG IG ∞ θ) (hθi : ContMDiff IG IG ∞ θ.symm)
    (hi : ContMDiff IK IG ∞ (K).subtype)
    (hdi : Function.Injective (mfderiv IK IG (K).subtype (1 : K)))
    (ha : ∀ h : a, mulAutDifferential θ hθ hθi (h : g) = -(h : g))
    (φ : a.root → (SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ g))
    (hφ : ∀ α, φ α ≠ 0)
    (hE : ∀ α : a.root, φ α sl2E ∈ weightSpace g (α.1 : a → ℝ))
    (hτ : ∀ α X, φ α (sl2NegativeTranspose X) = mulAutDifferential θ hθ hθi (φ α X))
    (γ : a.root → ℝ → K) (hs : ∀ α, ContMDiff 𝓘(ℝ, ℝ) IK ∞ (γ α))
    (h0 : ∀ α, γ α 0 = 1) (hmul : ∀ α s t, γ α (s + t) = γ α s * γ α t)
    (hperiod : ∀ α, γ α (2 * Real.pi) = 1)
    (hgen : ∀ α, (mfderiv IK IG (K).subtype (1 : K))
        (rootCompactGenerator (I := IK) (γ α) (h0 α)) = normalizedRootGenerator (φ α))
    (hV : Module.Finite ℂ V) (ρ : Representation ℂ K V)
    (hρ : IsSmoothFiniteRepresentation (I := IK) hV ρ) :
    HasRepresentationLevelAtMost hV ρ hρ
      (fun α ↦ rootCompactGenerator (I := IK) (γ α) (h0 α)) (1 / 2) ↔
      ∀ k ∈ Subgroup.connectedComponentOfOne K, ρ k = 1 := by
  apply hasRepresentationLevelAtMost_half_iff_of_span hV ρ hρ γ hs h0 hmul hperiod
  let d := (mfderiv IK IG (K).subtype (1 : K)).toLinearMap
  have hinj : Function.Injective d := hdi
  apply Submodule.map_injective_of_injective hinj
  rw [Submodule.map_span, ← Set.range_comp, Submodule.map_top]
  change Submodule.span ℝ (Set.range (d ∘ _)) = d.range
  rw [show d.range = (fixedLieSubalgebra (mulAutDifferential θ hθ hθi)).toSubmodule from
    range_mfderiv_cartanFixedSubgroup θ hθ hθi hi]
  rw [show (d ∘ fun α ↦ rootCompactGenerator (I := IK) (γ α) (h0 α)) =
    (fun α ↦ normalizedRootGenerator (φ α)) from funext hgen]
  exact span_normalizedRootGenerators_eq_fixed a (mulAutDifferential θ hθ hθi) ha φ hφ hE hτ

end FixedCompactSubgroup

end Langlands.RealCoveringGroups
