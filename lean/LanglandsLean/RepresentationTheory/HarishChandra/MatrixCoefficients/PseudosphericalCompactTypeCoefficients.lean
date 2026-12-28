import LanglandsLean.RepresentationTheory.HarishChandra.Modules.OriginalSubquotientCoefficientComparison
import LanglandsLean.RepresentationTheory.HarishChandra.MatrixCoefficients.AffineActionPolynomialCoefficients
import LanglandsLean.RepresentationTheory.HarishChandra.MatrixCoefficients.OddIntegralPolynomialIdentity

/-!
# Compact-type coefficients of the normalized induction

The home node is `unitary_shimura.pseudospherical_compact_type_coefficients`.
-/

noncomputable section

open scoped ContDiff Manifold

namespace Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing

section CompactType

variable {E H K U V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [Group K] [TopologicalSpace K] [ChartedSpace H K] [IsTopologicalGroup K]
  [T2Space K] [CompactSpace K]
  [AddCommGroup U] [Module ℂ U] [Module ℝ U] [IsScalarTower ℝ ℂ U] [Module.Finite ℂ U]
  [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]
  {τ : Representation ℂ K U} [Representation.IsIrreducible τ]
  {ρ : Representation ℂ K V}

set_option backward.isDefEq.respectTransparency false in
/-- A map onto a compact type occurring with multiplicity one is
determined by its restriction to that type.

Blueprint: unitary_shimura.pseudospherical_compact_type_coefficients
-/
theorem intertwiningMap_eq_of_agree_on_compactType_of_multiplicity_one
    (hτ : IsSmoothFiniteRepresentation (I := I) (inferInstance : Module.Finite ℂ U) τ)
    (hρ : IsSmoothLocallyFinite (I := I) ρ)
    (hmult : Module.finrank ℂ (τ.IntertwiningMap ρ) = 1)
    (i : τ.IntertwiningMap ρ) (hi : i ≠ 0)
    (p q : ρ.IntertwiningMap τ) (h : ∀ u : U, p (i u) = q (i u)) :
    p = q := by
  let L := p - q
  by_contra hpq
  have hL : L ≠ 0 := sub_ne_zero.mpr hpq
  have hsurj := (Representation.IsIrreducible.surjective_or_eq_zero L).resolve_right hL
  obtain ⟨g, hg⟩ := exists_intertwining_lift_of_semisimple
    (isSemisimpleRepresentation_of_smoothLocallyFinite _ hρ) L hsurj
    (Representation.IntertwiningMap.id τ)
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' i hi).mp hmult g
  apply hi
  ext u
  have hz : L (g u) = u := hg u
  rw [← hc] at hz
  change L (c • i u) = u at hz
  have hu : L (i u) = 0 := sub_eq_zero.mpr (h u)
  rw [map_smul, hu, smul_zero] at hz
  change i u = 0
  rw [← hz, map_zero]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2600000 in
/-- A joint intertwiner nonzero on a compact type of multiplicity one
identifies the normalized coefficients obtained by projecting to that type.

Blueprint: unitary_shimura.pseudospherical_compact_type_coefficients
-/
theorem compactType_coefficients_eq_of_nonzero_intertwiner
    {g W : Type*} [LieRing g] [LieAlgebra ℂ g]
    [AddCommGroup W] [Module ℂ W]
    (d : g →ₗ⁅ℂ⁆ Module.End ℂ V) (π : Representation ℂ K W)
    (e : g →ₗ⁅ℂ⁆ Module.End ℂ W)
    (hτ : IsSmoothFiniteRepresentation (I := I) (inferInstance : Module.Finite ℂ U) τ)
    (hρ : IsSmoothLocallyFinite (I := I) ρ)
    (hmult : Module.finrank ℂ (τ.IntertwiningMap ρ) = 1)
    (iV : τ.IntertwiningMap ρ) (iW : τ.IntertwiningMap π) (hiV : iV ≠ 0)
    (pV : ρ.IntertwiningMap τ) (pW : π.IntertwiningMap τ)
    (hpV : ∀ u, pV (iV u) = u) (hpW : ∀ u, pW (iW u) = u)
    (T : ρ.IntertwiningMap π) (hLie : ∀ (X : g) (v : V), T (d X v) = e X (T v))
    (c : ℂ) (hc : c ≠ 0) (hT : ∀ u, T (iV u) = c • iW u) :
    let aV := FreeAlgebra.lift ℂ (Sum.elim (jointActionCompactHom ρ d) (jointActionLieHom ρ d))
    let aW := FreeAlgebra.lift ℂ (Sum.elim (jointActionCompactHom π e) (jointActionLieHom π e))
    ∀ (r : FreeAlgebra ℂ (K ⊕ g)) (u : U),
      pV (aV r • iV u) = pW (aW r • iW u) := by
  intro aV aW
  have hproj : pW.comp T = c • pV := by
    apply intertwiningMap_eq_of_agree_on_compactType_of_multiplicity_one hτ hρ hmult iV hiV
    intro u
    change pW (T (iV u)) = c • pV (iV u)
    rw [hT, map_smul, hpW, hpV]
  have hproj' (v : V) : pW (T v) = c • pV v := DFunLike.congr_fun hproj v
  have hintertwine := freeAlgebra_intertwining_of_original_generators ρ d π e T hLie
  intro r u
  apply smul_right_injective U hc
  calc
    c • pV (aV r • iV u) = pW (T (aV r • iV u)) := (hproj' _).symm
    _ = pW (aW r • T (iV u)) := by rw [hintertwine]
    _ = c • pW (aW r • iW u) := by rw [hT, smul_comm (aW r) c, map_smul]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3000000 in
/-- Joint intertwiners at every positive odd integral parameter give the
compact-type coefficient identity for the entire affine family.

Blueprint: unitary_shimura.pseudospherical_compact_type_coefficients
-/
theorem compactType_coefficients_reflection_eq_of_affine_generators
    {g : Type*} [LieRing g] [LieAlgebra ℂ g]
    (d : ℂ → g →ₗ⁅ℂ⁆ Module.End ℂ V)
    (A B : g → Module.End ℂ V)
    (haffine : ∀ (z : ℂ) (X : g), d z X = A X + z • B X)
    (hτ : IsSmoothFiniteRepresentation (I := I) (inferInstance : Module.Finite ℂ U) τ)
    (hρ : IsSmoothLocallyFinite (I := I) ρ)
    (hmult : Module.finrank ℂ (τ.IntertwiningMap ρ) = 1)
    (i : τ.IntertwiningMap ρ) (hi : i ≠ 0) (p : ρ.IntertwiningMap τ)
    (hp : ∀ u : U, p (i u) = u)
    (T : ℕ → ρ.IntertwiningMap ρ) (c : ℕ → ℂ) (hc : ∀ n, c n ≠ 0)
    (hTi : ∀ (n : ℕ) (u : U), T n (i u) = c n • i u)
    (hT : ∀ (n : ℕ) (X : g) (x : V),
      T n (d (2 * (n : ℂ) + 1) X x) = d (-(2 * (n : ℂ) + 1)) X (T n x)) :
    let q (z : ℂ) := FreeAlgebra.lift ℂ
      (Sum.elim (jointActionCompactHom ρ (d z)) (jointActionLieHom ρ (d z)))
    ∀ (z : ℂ) (r : FreeAlgebra ℂ (K ⊕ g)) (u : U) (l : U →ₗ[ℂ] ℂ),
      l (p (q z r • i u)) = l (p (q (-z) r • i u)) := by
  dsimp only
  intro z r u l
  let operators := fun z : ℂ ↦ Sum.elim (fun k : K ↦ ρ k) (fun X : g ↦ d z X)
  let A₀ := Sum.elim (fun k : K ↦ ρ k) A
  let B₀ := Sum.elim (fun _ : K ↦ (0 : Module.End ℂ V)) B
  have hgen (z : ℂ) (j : K ⊕ g) : operators z j = A₀ j + z • B₀ j := by
    cases j with
    | inl k => simp only [operators, A₀, B₀, Sum.elim_inl, smul_zero, add_zero]
    | inr X => exact haffine z X
  have hgenNeg (z : ℂ) (j : K ⊕ g) : operators (-z) j = A₀ j + z • (-B₀ j) := by
    rw [hgen, neg_smul, smul_neg]
  let f (z : ℂ) := l (p (FreeAlgebra.lift ℂ (operators z) r (i u)))
  let f' (z : ℂ) := l (p (FreeAlgebra.lift ℂ (operators (-z)) r (i u)))
  let L := l.comp p.toLinearMap
  have hf : ∃ P : Polynomial ℂ, ∀ z, f z = P.eval z :=
    exists_polynomial_cyclic_coefficient_of_affine_generators operators A₀ B₀ hgen r (i u) L
  have hf' : ∃ P : Polynomial ℂ, ∀ z, f' z = P.eval z :=
    exists_polynomial_cyclic_coefficient_of_affine_generators
      (fun z ↦ operators (-z)) A₀ (fun j ↦ -B₀ j) hgenNeg r (i u) L
  have hodd (n : ℕ) : f (2 * (n : ℂ) + 1) = f' (2 * (n : ℂ) + 1) := by
    have h := compactType_coefficients_eq_of_nonzero_intertwiner
      (d (2 * (n : ℂ) + 1)) ρ (d (-(2 * (n : ℂ) + 1)))
      hτ hρ hmult i i hi p p hp hp (T n) (hT n) (c n) (hc n) (hTi n) r u
    rw [freeAlgebra_original_jointAction_apply, freeAlgebra_original_jointAction_apply] at h
    exact congrArg l h
  have hff' := eq_of_polynomial_dependence_and_positive_odd_eq f f' hf hf' hodd
  rw [freeAlgebra_original_jointAction_apply, freeAlgebra_original_jointAction_apply]
  exact congrFun hff' z

end CompactType
section QuotientCoefficients

variable {E H K U V A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [Group K] [TopologicalSpace K] [ChartedSpace H K] [IsTopologicalGroup K]
  [T2Space K] [CompactSpace K]
  [AddCommGroup U] [Module ℂ U] [Module ℝ U] [IsScalarTower ℝ ℂ U] [Module.Finite ℂ U]
  [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]
  [Ring A] [Algebra ℂ A] [Module A V] [IsScalarTower ℂ A V]
  (κ : K →* A) {τ : Representation ℂ K U} [Representation.IsIrreducible τ]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 4300000 in
/-- The ambient projection to a compact type of multiplicity one
descends to every subquotient containing that compact type.

Blueprint: unitary_shimura.pseudospherical_compact_type_coefficients
-/
theorem exists_compactType_subquotient_coefficients_eq_ambient
    (hτ : IsSmoothFiniteRepresentation (I := I) (inferInstance : Module.Finite ℂ U) τ)
    (hV : IsSmoothLocallyFinite (I := I) (algebraActionRepresentation κ V))
    (i : τ.IntertwiningMap (algebraActionRepresentation κ V)) (hi : i ≠ 0)
    (hdim : Module.finrank ℂ (τ.IntertwiningMap (algebraActionRepresentation κ V)) = 1)
    (p : (algebraActionRepresentation κ V).IntertwiningMap τ) (hp : ∀ u : U, p (i u) = u)
    (P : Submodule A V) (N : Submodule A P)
    (f : τ.IntertwiningMap (algebraActionRepresentation κ (P ⧸ N))) (hf : f ≠ 0) :
    ∃ (j : τ.IntertwiningMap (algebraActionRepresentation κ (P ⧸ N)))
      (q : (P ⧸ N) →ₗ[ℂ] U), (∀ u : U, q (j u) = u) ∧
        ∀ (a : A) (u : U), q (a • j u) = p (a • i u) := by
  let jP := algebraActionIntertwiner κ P.subtype
  let jN := algebraActionIntertwiner κ N.subtype
  let qP := algebraActionIntertwiner κ N.mkQ
  have hP := hV.of_injective jP Subtype.val_injective
  have hN := hP.of_injective jN Subtype.val_injective
  obtain ⟨b, hb⟩ := exists_intertwining_lift_of_semisimple
    (isSemisimpleRepresentation_of_smoothLocallyFinite _ hP) qP N.mkQ_surjective f
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' i hi).mp hdim (jP.comp b)
  have hc' (u : U) : c • i u = jP (b u) := DFunLike.congr_fun hc u
  have hc₀ : c ≠ 0 := by
    intro hz
    apply hf
    ext u
    have hbu : b u = 0 := by
      apply Subtype.val_injective
      change jP (b u) = 0
      simpa only [hz, zero_smul] using (hc' u).symm
    change f u = 0
    rw [← hb u, hbu, map_zero]
  let iP := c⁻¹ • b
  have hiP (u : U) : jP (iP u) = i u := by
    change jP (c⁻¹ • b u) = i u
    rw [map_smul, ← hc', smul_smul, inv_mul_cancel₀ hc₀, one_smul]
  have hiQ : qP.comp iP ≠ 0 := by
    have he : qP.comp iP = c⁻¹ • f := by
      ext u
      change qP (c⁻¹ • b u) = c⁻¹ • f u
      rw [map_smul, hb]
    rw [he]
    exact smul_ne_zero (inv_ne_zero hc₀) hf
  let pP := p.comp jP
  let pN := pP.comp jN
  have hpN : pN = 0 := by
    by_contra hne
    have hs := (Representation.IsIrreducible.surjective_or_eq_zero pN).resolve_right hne
    obtain ⟨d, hd⟩ := exists_intertwining_lift_of_semisimple
      (isSemisimpleRepresentation_of_smoothLocallyFinite _ hN) pN hs
      (Representation.IntertwiningMap.id τ)
    obtain ⟨a, ha⟩ := (finrank_eq_one_iff_of_nonzero' i hi).mp hdim (jP.comp (jN.comp d))
    have he (u : U) : a • i u = jP (jN (d u)) := DFunLike.congr_fun ha u
    have hu (u : U) : a • u = u := by
      have hd' : p (jP (jN (d u))) = u := hd u
      rw [← he, map_smul, hp] at hd'
      exact hd'
    have he' (u : U) : jN (d u) = iP u := by
      apply Subtype.val_injective
      change jP (jN (d u)) = jP (iP u)
      rw [← he, hiP, ← map_smul, hu]
    apply hiQ
    ext u
    change N.mkQ (iP u) = 0
    rw [← he' u]
    exact LinearMap.mem_ker.mp (by rw [Submodule.ker_mkQ]; exact (d u).property)
  have hk : N.restrictScalars ℂ ≤ pP.toLinearMap.ker := by
    intro x hx
    exact LinearMap.mem_ker.mpr (DFunLike.congr_fun hpN ⟨x, hx⟩)
  let q : (P ⧸ N) →ₗ[ℂ] U := (N.restrictScalars ℂ).liftQ pP.toLinearMap hk
  have hq (x : P) : q (N.mkQ x) = p (jP x) := rfl
  refine ⟨qP.comp iP, q, ?_, ?_⟩
  · intro u
    change q (N.mkQ (iP u)) = u
    rw [hq, hiP, hp]
  · intro a u
    change q (a • N.mkQ (iP u)) = p (a • i u)
    rw [← map_smul, hq]
    change p (a • jP (iP u)) = p (a • i u)
    rw [hiP]

end QuotientCoefficients

section SimpleQuotientReflection

attribute [local instance 100] LieRing.ofAssociativeRing

variable {E H K U V g : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [Group K] [TopologicalSpace K] [ChartedSpace H K] [IsTopologicalGroup K]
  [T2Space K] [CompactSpace K] [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup U] [Module ℂ U] [Module ℝ U] [IsScalarTower ℝ ℂ U] [Module.Finite ℂ U]
  [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]
  {τ : Representation ℂ K U} [Representation.IsIrreducible τ]
  (ρ : Representation ℂ K V) (d : ℂ → g →ₗ⁅ℂ⁆ Module.End ℂ V)

local notation "R[" z "]" => jointActionAlgebra ρ (d z)
local notation "κ[" z "]" => jointActionCompactHom ρ (d z)

attribute [local instance] jointActionSubmoduleAddCommGroup

end SimpleQuotientReflection

section AffineReflection

attribute [local instance 100] LieRing.ofAssociativeRing

variable {E H K U W g : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [Group K] [TopologicalSpace K] [ChartedSpace H K] [IsTopologicalGroup K]
  [T2Space K] [CompactSpace K] [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup U] [Module ℂ U] [Module ℝ U] [IsScalarTower ℝ ℂ U] [Module.Finite ℂ U]
  [AddCommGroup W] [Module ℂ W] [Module ℝ W] [IsScalarTower ℝ ℂ W]
  {μ : Representation ℂ K U} [Representation.IsIrreducible μ]
  (V : ℂ → Type*) [∀ z, AddCommGroup (V z)] [∀ z, Module ℂ (V z)]
  [∀ z, Module ℝ (V z)] [∀ z, IsScalarTower ℝ ℂ (V z)]
  (ρ : ∀ z, Representation ℂ K (V z)) (d : ∀ z, g →ₗ⁅ℂ⁆ Module.End ℂ (V z))

local notation "R[" z "]" => jointActionAlgebra (ρ z) (d z)
local notation "κ[" z "]" => jointActionCompactHom (ρ z) (d z)

attribute [local instance] jointActionSubmoduleAddCommGroup

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 6500000 in
/-- Affine Lie actions in a common compact realization and the positive
odd integral intertwiners identify the original distinguished constituents
at opposite parameters, with both compact and Lie actions.

Blueprint: unitary_shimura.pseudospherical_compact_type_coefficients
-/
theorem exists_equiv_original_compactType_subquotients_of_affine_reflection
    (ρ₀ : Representation ℂ K W) (e : ∀ z, Representation.Equiv (ρ z) ρ₀)
    (hμ : IsSmoothFiniteRepresentation (I := I) (inferInstance : Module.Finite ℂ U) μ)
    (hρ₀ : IsSmoothLocallyFinite (I := I) ρ₀)
    (hmult : Module.finrank ℂ (μ.IntertwiningMap ρ₀) = 1)
    (i : μ.IntertwiningMap ρ₀) (hi : i ≠ 0)
    (p : ρ₀.IntertwiningMap μ) (hp : ∀ u : U, p (i u) = u)
    (A B : g → Module.End ℂ W)
    (haffine : ∀ (z : ℂ) (X : g),
      (((e z).toLinearEquiv.lieConj.toLieHom).comp (d z)) X = A X + z • B X)
    (T : ∀ n : ℕ, (ρ (2 * (n : ℂ) + 1)).IntertwiningMap (ρ (-(2 * (n : ℂ) + 1))))
    (hT : ∀ (n : ℕ) (X : g) (x : V (2 * (n : ℂ) + 1)),
      T n (d (2 * (n : ℂ) + 1) X x) = d (-(2 * (n : ℂ) + 1)) X (T n x))
    (c : ℕ → ℂ) (hc : ∀ n, c n ≠ 0)
    (hTi : ∀ (n : ℕ) (u : U),
      e (-(2 * (n : ℂ) + 1)) (T n ((e (2 * (n : ℂ) + 1)).symm (i u))) = c n • i u)
    (z : ℂ)
    (P : Submodule R[z] (V z)) (N : Submodule R[z] P)
    (S : Submodule R[-z] (V (-z))) (M : Submodule R[-z] S)
    (hP : IsSimpleModule R[z] (P ⧸ N)) (hS : IsSimpleModule R[-z] (S ⧸ M))
    (fP : μ.IntertwiningMap (algebraActionRepresentation κ[z] (P ⧸ N))) (hfP : fP ≠ 0)
    (fS : μ.IntertwiningMap (algebraActionRepresentation κ[-z] (S ⧸ M))) (hfS : fS ≠ 0) :
    ∃ F : Representation.Equiv
        (algebraActionRepresentation κ[z] (P ⧸ N))
        (algebraActionRepresentation κ[-z] (S ⧸ M)),
      ∀ (X : g) (v : P ⧸ N),
        F (jointActionModuleLieHom (ρ z) (d z) (P ⧸ N) X v) =
          jointActionModuleLieHom (ρ (-z)) (d (-z)) (S ⧸ M) X (F v) := by
  let D := fun w : ℂ ↦ ((e w).toLinearEquiv.lieConj.toLieHom).comp (d w)
  let T₀ : ℕ → ρ₀.IntertwiningMap ρ₀ := fun n ↦
    (e (-(2 * (n : ℂ) + 1))).toIntertwiningMap.comp
      ((T n).comp (e (2 * (n : ℂ) + 1)).symm.toIntertwiningMap)
  have hE (w : ℂ) (X : g) (v : V w) : e w (d w X v) = D w X (e w v) := by
    change e w (d w X v) = e w (d w X ((e w).symm (e w v)))
    rw [(e w).symm_apply_apply]
  have hT₀ (n : ℕ) (X : g) (v : W) :
      T₀ n (D (2 * (n : ℂ) + 1) X v) = D (-(2 * (n : ℂ) + 1)) X (T₀ n v) := by
    let w : ℂ := 2 * (n : ℂ) + 1
    change e (-w) (T n ((e w).symm (e w (d w X ((e w).symm v))))) = _
    rw [(e w).symm_apply_apply, hT, hE]
    rfl
  have hcoeff := compactType_coefficients_reflection_eq_of_affine_generators
    D A B haffine hμ hρ₀ hmult i hi p hp T₀ c hc hTi hT₀
  let j : ∀ w, μ.IntertwiningMap (ρ w) :=
    fun w ↦ (e w).symm.toIntertwiningMap.comp i
  let q : ∀ w, (ρ w).IntertwiningMap μ :=
    fun w ↦ p.comp (e w).toIntertwiningMap
  have hEq (w : ℂ) : (μ.IntertwiningMap (ρ w)) ≃ₗ[ℂ] (μ.IntertwiningMap ρ₀) := {
    toFun := fun b ↦ (e w).toIntertwiningMap.comp b
    invFun := fun b ↦ (e w).symm.toIntertwiningMap.comp b
    left_inv := fun b ↦ DFunLike.ext _ _ fun u ↦ (e w).symm_apply_apply (b u)
    right_inv := fun b ↦ DFunLike.ext _ _ fun u ↦ (e w).apply_symm_apply (b u)
    map_add' := fun b c ↦ DFunLike.ext _ _ fun u ↦ (e w).toLinearEquiv.map_add (b u) (c u)
    map_smul' := fun a b ↦ DFunLike.ext _ _ fun u ↦ (e w).toLinearEquiv.map_smul a (b u) }
  have hj (w : ℂ) : j w ≠ 0 := by
    intro h
    apply hi
    ext u
    have hu := congrArg (e w) (DFunLike.congr_fun h u)
    change e w ((e w).symm (i u)) = e w 0 at hu
    rw [(e w).apply_symm_apply, map_zero] at hu
    exact hu
  have hq (w : ℂ) (u : U) : q w (j w u) = u := by
    change p (e w ((e w).symm (i u))) = u
    rw [(e w).apply_symm_apply, hp]
  have hdescent (w : ℂ) (P' : Submodule R[w] (V w)) (N' : Submodule R[w] P')
      (f : μ.IntertwiningMap (algebraActionRepresentation κ[w] (P' ⧸ N'))) (hf : f ≠ 0) :
      ∃ (j' : μ.IntertwiningMap (algebraActionRepresentation κ[w] (P' ⧸ N')))
        (q' : (P' ⧸ N') →ₗ[ℂ] U), (∀ u : U, q' (j' u) = u) ∧
          ∀ (a : R[w]) (u : U), q' (a • j' u) = q w (a • j w u) := by
    have hw : IsSmoothLocallyFinite (I := I) (algebraActionRepresentation κ[w] (V w)) :=
      hρ₀.of_injective (e w).toIntertwiningMap (e w).injective
    exact exists_compactType_subquotient_coefficients_eq_ambient κ[w]
      hμ hw (j w) (hj w) ((hEq w).finrank_eq.trans hmult) (q w) (hq w) P' N' f hf
  obtain ⟨j₁, q₁, hj₁, hq₁⟩ := hdescent z P N fP hfP
  obtain ⟨j₂, q₂, hj₂, hq₂⟩ := hdescent (-z) S M fS hfS
  have hu : ∃ u : U, u ≠ 0 := by
    by_contra! h
    apply hi
    ext u
    change i u = 0
    rw [h u, map_zero]
  obtain ⟨u, hu⟩ := hu
  obtain ⟨l, hl⟩ := Module.Projective.exists_dual_eq_one ℂ hu
  let l₁ := l.comp q₁
  let l₂ := l.comp q₂
  have hl₁ : l₁ (j₁ u) = 1 := by change l (q₁ (j₁ u)) = 1; rw [hj₁, hl]
  have hl₂ : l₂ (j₂ u) = 1 := by change l (q₂ (j₂ u)) = 1; rw [hj₂, hl]
  have htransport (w : ℂ) :
      let a := FreeAlgebra.lift ℂ (Sum.elim κ[w] (jointActionLieHom (ρ w) (d w)))
      let a₀ := FreeAlgebra.lift ℂ
        (Sum.elim (jointActionCompactHom ρ₀ (D w)) (jointActionLieHom ρ₀ (D w)))
      ∀ r : FreeAlgebra ℂ (K ⊕ g), q w (a r • j w u) = p (a₀ r • i u) := by
    dsimp only
    intro r
    have h := freeAlgebra_intertwining_of_original_generators
      (ρ w) (d w) ρ₀ (D w) (e w).toIntertwiningMap (hE w) r (j w u)
    have hiw : (e w).toIntertwiningMap (j w u) = i u := (e w).apply_symm_apply (i u)
    rw [hiw] at h
    exact congrArg p h
  obtain ⟨F, hF, _, _⟩ := exists_equiv_original_subquotients_of_equal_cyclic_coefficients
    (ρ z) (d z) (ρ (-z)) (d (-z)) P N S M hP hS (j₁ u) (j₂ u) l₁ l₂ hl₁ hl₂ (by
      intro r
      change l (q₁ (_ • j₁ u)) = l (q₂ (_ • j₂ u))
      rw [hq₁, hq₂, htransport z r, htransport (-z) r]
      exact hcoeff z r u l)
  exact ⟨F, hF⟩

end AffineReflection

end Langlands.RealCoveringGroups
