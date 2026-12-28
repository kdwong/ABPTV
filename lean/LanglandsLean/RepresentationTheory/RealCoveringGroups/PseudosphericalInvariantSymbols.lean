import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactCartanComponents
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PseudosphericalTypes
import LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.CartanDecomposition
import LanglandsLean.RepresentationTheory.HarishChandra.HarishChandraIsomorphism.ComplexifiedSymbolEvaluation
import LanglandsLean.RepresentationTheory.HarishChandra.HarishChandraIsomorphism.ScalarTensorSymbols
import LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.ComplexifiedComplement
import LanglandsLean.RepresentationTheory.HarishChandra.TensorProducts.SmoothSymmetricPower

/-!
# Invariant symbols for pseudospherical compact types

Real evaluations against the restricted Killing form separate the
symmetric tensors of the complexified negative eigenspace. Irreducibility
on the finite Cartan forces every compact-type map into the tensor
product with that symmetric power to have an invariant scalar symbol.
-/

noncomputable section

open LieAlgebra

namespace Langlands.RealCoveringGroups

/-!
## Scalar symbols for a compact type with irreducible Cartan restriction

The finite Cartan fixes the split Cartan pointwise. Schur's lemma and
compact conjugacy then force any equivariant endomorphism-valued
function on the negative eigenspace to have scalar values there.
-/

section

open scoped ContDiff Manifold Matrix Matrix.Norms.Operator

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2800000 in
/-- An endomorphism-valued equivariant function on the negative eigenspace
of a split Cartan involution is scalar-valued if the compact type restricts
irreducibly to the covering finite Cartan. Normalized trace then gives an
invariant scalar function, by a linear operation on the values.

Blueprint: unitary_shimura.distinguished_factor
-/
theorem exists_scalarFunction_of_pseudospherical_cartan_restriction
    {G Ghat E ET W : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]
    [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G] [Group Ghat]
    (C : RealCoveringGroup.AlgebraicDoubleCover G Ghat)
    (B : Subgroup G) (θ : MulAut G)
    (hs : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ θ)
    (hi : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ θ.symm)
    [CompactSpace (cartanFixedSubgroup θ)]
    [NormedAddCommGroup ET] [NormedSpace ℝ ET] [CompleteSpace ET]
    [ChartedSpace ET (borelThetaIntersection θ B)]
    [LieGroup 𝓘(ℝ, ET) ∞ (borelThetaIntersection θ B)]
    (a : LieSubalgebra ℝ (GroupLieAlgebra 𝓘(ℝ, E) G))
    (hA : IsSubgroupLieAlgebra (I := 𝓘(ℝ, E)) (IS := 𝓘(ℝ, ET))
      (borelThetaIntersection θ B) a)
    (hcomm : ∀ u v : borelThetaIntersection θ B, Commute (u : G) (v : G))
    (ha : ∀ X : a, mulAutDifferential θ hs hi (X : GroupLieAlgebra 𝓘(ℝ, E) G) = -X)
    (H : a) (hH : ∀ X : GroupLieAlgebra 𝓘(ℝ, E) G, ⁅(H : GroupLieAlgebra 𝓘(ℝ, E) G), X⁆ = 0 ↔ X ∈ a)
    {n : ℕ} (ρ : G →* (Matrix (Fin n) (Fin n) ℝ)ˣ)
    (hρ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ) ∞ ρ)
    (hρi : Function.Injective ρ)
    (hρθ : ∀ g, (ρ (θ g) : Matrix (Fin n) (Fin n) ℝ) =
      (↑((ρ g)⁻¹) : Matrix (Fin n) (Fin n) ℝ)ᵀ)
    [AddCommGroup W] [Module ℂ W] [Module.Finite ℂ W]
    (μ : Representation ℂ (C.preimage (cartanFixedSubgroup θ)) W)
    (hμ : Representation.IsIrreducible (μ.comp (Subgroup.inclusion
      (Subgroup.comap_mono ((compactCartanIntersection_eq θ B).le.trans inf_le_right)))))
    (F : GroupLieAlgebra 𝓘(ℝ, E) G → Module.End ℂ W)
    (hF : ∀ (k : C.preimage (cartanFixedSubgroup θ)) (X : GroupLieAlgebra 𝓘(ℝ, E) G),
      mulAutDifferential θ hs hi X = -X →
      F (LieGroups.lieAdjoint (I := 𝓘(ℝ, E)) (C.proj (k : Ghat)) X) * μ k = μ k * F X) :
    ∃ s : Module.End ℂ W →ₗ[ℂ] ℂ, s 1 = 1 ∧
      (∀ (X : GroupLieAlgebra 𝓘(ℝ, E) G), mulAutDifferential θ hs hi X = -X →
        F X = (s (F X)) • 1) ∧
      ∀ (k : C.preimage (cartanFixedSubgroup θ)) (X : GroupLieAlgebra 𝓘(ℝ, E) G),
        mulAutDifferential θ hs hi X = -X →
        s (F (LieGroups.lieAdjoint (I := 𝓘(ℝ, E)) (C.proj (k : Ghat)) X)) = s (F X) := by
  let I := 𝓘(ℝ, E)
  let IA := 𝓘(ℝ, ET)
  let L := GroupLieAlgebra I G
  let S := borelThetaIntersection θ B
  let M := C.preimage (compactCartanIntersection θ B)
  let K := C.preimage (cartanFixedSubgroup θ)
  let j : M →* K :=
    Subgroup.inclusion (Subgroup.comap_mono ((compactCartanIntersection_eq θ B).le.trans inf_le_right))
  let δ : Representation ℂ M W := μ.comp j
  let : Representation.IsIrreducible δ := hμ
  let : IsSimpleModule (MonoidAlgebra ℂ M) δ.asModule :=
    (Representation.irreducible_iff_isSimpleModule_asModule δ).mp hμ
  let : Nontrivial W := IsSimpleModule.nontrivial (MonoidAlgebra ℂ M) δ.asModule
  have hfix (m : M) (X : a) :
      LieGroups.lieAdjoint (I := I) (C.proj (m : Ghat)) (X : L) = X := by
    let g := C.proj (m : Ghat)
    have hg : g ∈ S := m.property.1
    have hrange : (mfderiv IA I S.subtype (1 : S)).toLinearMap.range = a.toSubmodule := hA.2.2
    have hr : (X : L) ∈ (mfderiv IA I S.subtype (1 : S)).toLinearMap.range :=
      hrange.symm ▸ X.property
    obtain ⟨Y, hY⟩ := hr
    let c := (MulAut.conj g).toMonoidHom
    have hc : ContMDiff I I ∞ c := LieGroups.contMDiff_conjugation (I := I) g
    have he : c.comp S.subtype = S.subtype := by
      apply MonoidHom.ext
      intro x
      change g * (x : G) * g⁻¹ = x
      rw [(hcomm ⟨g, hg⟩ x).eq, mul_assoc, mul_inv_cancel, mul_one]
    have hd := LieGroups.homLieDifferential_comp S.subtype c hA.1 hc
    rw [he] at hd
    rw [← hY]
    exact (congrArg (fun d ↦ d Y) hd).symm
  have hscalarA (X : a) : ∃ z : ℂ, F X = z • 1 := by
    let T : δ.IntertwiningMap δ := ⟨F X, fun m ↦ by
      have h := hF (j m) (X : L) (ha X)
      change F (LieGroups.lieAdjoint (I := I) (C.proj (m : Ghat)) (X : L)) * δ m =
        δ m * F X at h
      rw [hfix m X] at h
      exact h⟩
    obtain ⟨z, hz⟩ :=
      Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed.2 T
    exact ⟨z, (congrArg Representation.IntertwiningMap.toLinearMap hz).symm⟩
  have hscalar (X : L) (hX : mulAutDifferential θ hs hi X = -X) :
      ∃ z : ℂ, F X = z • 1 := by
    obtain ⟨k, _, hk⟩ := exists_compactIdentity_lieAdjoint_mem_of_splitCartan
      θ hs hi ρ hρ hρi hρθ a ha H hH X hX
    obtain ⟨u, hu⟩ := C.surjective (k : G)
    let v : K := ⟨u, by
      change C.proj u ∈ cartanFixedSubgroup θ
      rw [hu]
      exact k.property⟩
    let Y : a := ⟨LieGroups.lieAdjoint (I := I) (k : G) X, hk⟩
    obtain ⟨z, hz⟩ := hscalarA Y
    have h := hF v X hX
    change F (LieGroups.lieAdjoint (I := I) (C.proj u) X) * μ v = μ v * F X at h
    rw [hu, show LieGroups.lieAdjoint (I := I) (k : G) X = (Y : L) from rfl, hz] at h
    have hInv : μ v⁻¹ * μ v = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
    refine ⟨z, ?_⟩
    calc
      F X = (μ v⁻¹ * μ v) * F X := by rw [hInv, one_mul]
      _ = μ v⁻¹ * ((z • 1) * μ v) := by rw [mul_assoc, ← h]
      _ = z • 1 := by rw [smul_mul_assoc, one_mul, mul_smul_comm, hInv]
  let s : Module.End ℂ W →ₗ[ℂ] ℂ :=
    (Module.finrank ℂ W : ℂ)⁻¹ • LinearMap.trace ℂ W
  have hs₁ : s 1 = 1 := by
    change (Module.finrank ℂ W : ℂ)⁻¹ * LinearMap.trace ℂ W 1 = 1
    rw [LinearMap.trace_one]
    exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Module.finrank_pos.ne')
  have hsScalar (z : ℂ) : s (z • 1) = z := by rw [map_smul, hs₁, smul_eq_mul, mul_one]
  refine ⟨s, hs₁, ?_, ?_⟩
  · intro X hX
    obtain ⟨z, hz⟩ := hscalar X hX
    rw [hz, hsScalar]
  · intro k X hX
    obtain ⟨z, hz⟩ := hscalar X hX
    have h := hF k X hX
    rw [hz] at h
    have hInv : μ k * μ k⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
    have hY : F (LieGroups.lieAdjoint (I := I) (C.proj (k : Ghat)) X) = z • 1 := by
      calc
        _ = F (LieGroups.lieAdjoint (I := I) (C.proj (k : Ghat)) X) * (μ k * μ k⁻¹) := by
          rw [hInv, mul_one]
        _ = (μ k * (z • 1)) * μ k⁻¹ := by rw [← mul_assoc, h]
        _ = z • 1 := by rw [mul_smul_comm, mul_one, smul_mul_assoc, hInv]
    rw [hY, hz]

end

open scoped ContDiff Manifold TensorProduct Matrix Matrix.Norms.Operator

attribute [local instance] finiteDimensionalGroupLieAlgebra

section Adjoints

variable {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]
  [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]

local notation "IG₀" => 𝓘(ℝ, E)
local notation "L" => GroupLieAlgebra IG₀ G

omit [IsTopologicalGroup G] [T2Space G] [FiniteDimensional ℝ E] in
/-- The adjoint action of an element fixed by the Cartan involution
commutes with its Lie algebra differential.

Blueprint: unitary_shimura.distinguished_factor
-/
theorem cartanDifferential_lieAdjoint_commute
    (θ : MulAut G) (hs : ContMDiff IG₀ IG₀ ∞ θ) (hi : ContMDiff IG₀ IG₀ ∞ θ.symm)
    (t : cartanFixedSubgroup θ) (x : L) :
    mulAutDifferential θ hs hi (LieGroups.lieAdjoint (I := IG₀) (t : G) x) =
      LieGroups.lieAdjoint (I := IG₀) (t : G) (mulAutDifferential θ hs hi x) := by
  change LieGroups.homLieDifferential (I := IG₀) (J := IG₀) θ.toMonoidHom
    (LieGroups.lieAdjoint (I := IG₀) (t : G) x) = _
  rw [LieGroups.homLieDifferential_adjoint θ.toMonoidHom hs (t : G) x]
  change LieGroups.lieAdjoint (I := IG₀) (θ (t : G)) (mulAutDifferential θ hs hi x) = _
  rw [(mem_cartanFixedSubgroup θ (t : G)).mp t.property]

/-- Adjoint action of a fixed-group element on the negative eigenspace
of the Cartan involution.

Blueprint: unitary_shimura.distinguished_factor
-/
def cartanAntifixedAdjoint
    (θ : MulAut G) (hs : ContMDiff IG₀ IG₀ ∞ θ) (hi : ContMDiff IG₀ IG₀ ∞ θ.symm)
    (t : cartanFixedSubgroup θ) :
    Module.End ℝ (Module.End.eigenspace (mulAutDifferential θ hs hi).toLinearMap (-1)) :=
  (LieGroups.lieAdjoint (I := IG₀) (t : G)).toLinearMap.restrict (by
    intro x hx
    rw [Module.End.mem_eigenspace_iff, neg_one_smul] at hx ⊢
    change mulAutDifferential θ hs hi x = -x at hx
    change mulAutDifferential θ hs hi (LieGroups.lieAdjoint (I := IG₀) (t : G) x) =
      -LieGroups.lieAdjoint (I := IG₀) (t : G) x
    rw [cartanDifferential_lieAdjoint_commute θ hs hi t x, hx, map_neg])

end Adjoints

section

set_option backward.isDefEq.respectTransparency false
variable {G Ghat E ET W : Type*}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]
  [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G] [Group Ghat]
  [LieAlgebra.IsSemisimple ℝ (GroupLieAlgebra 𝓘(ℝ, E) G)]
  (C : RealCoveringGroup.AlgebraicDoubleCover G Ghat)
  (B : Subgroup G) (θ : MulAut G)
  (hs : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ θ)
  (hi : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ θ.symm)
  (hCartan : IsCartanInvolution (mulAutDifferential θ hs hi))
  [CompactSpace (cartanFixedSubgroup θ)]
  [NormedAddCommGroup ET] [NormedSpace ℝ ET] [CompleteSpace ET]
  [ChartedSpace ET (borelThetaIntersection θ B)]
  [LieGroup 𝓘(ℝ, ET) ∞ (borelThetaIntersection θ B)]
  (a : LieSubalgebra ℝ (GroupLieAlgebra 𝓘(ℝ, E) G))
  (hA : IsSubgroupLieAlgebra (I := 𝓘(ℝ, E)) (IS := 𝓘(ℝ, ET))
    (borelThetaIntersection θ B) a)
  (hcomm : ∀ u v : borelThetaIntersection θ B, Commute (u : G) (v : G))
  (ha : ∀ X : a, mulAutDifferential θ hs hi (X : GroupLieAlgebra 𝓘(ℝ, E) G) = -X)
  (H : a) (hH : ∀ X : GroupLieAlgebra 𝓘(ℝ, E) G, ⁅(H : GroupLieAlgebra 𝓘(ℝ, E) G), X⁆ = 0 ↔ X ∈ a)
  {nR : ℕ} (ρ : G →* (Matrix (Fin nR) (Fin nR) ℝ)ˣ)
  (hρ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, Matrix (Fin nR) (Fin nR) ℝ) ∞ ρ)
  (hρi : Function.Injective ρ)
  (hρθ : ∀ g, (ρ (θ g) : Matrix (Fin nR) (Fin nR) ℝ) =
    (↑((ρ g)⁻¹) : Matrix (Fin nR) (Fin nR) ℝ)ᵀ)
  [AddCommGroup W] [Module ℂ W] [Module.Finite ℂ W]
  (μ : Representation ℂ (C.preimage (cartanFixedSubgroup θ)) W)

include hCartan hA hcomm ha hH hρ hρi hρθ μ

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2800000 in
/-- If the compact type restricts irreducibly to the finite Cartan,
every compact intertwiner into its tensor product with the symmetric
power of the complexified negative eigenspace has an invariant scalar
symbol.

Blueprint: unitary_shimura.distinguished_factor
-/
theorem exists_invariant_symbol_of_pseudospherical_cartan_restriction
    (hμ : Representation.IsIrreducible (μ.comp (Subgroup.inclusion
      (Subgroup.comap_mono ((compactCartanIntersection_eq θ B).le.trans inf_le_right)))))
    (n : ℕ) :
    let K := C.preimage (cartanFixedSubgroup θ)
    let P₀ := Module.End.eigenspace (mulAutDifferential θ hs hi).toLinearMap (-1)
    let P := ℂ ⊗[ℝ] P₀
    ∀ (R : Representation ℂ K (Sym[ℂ]^n P)),
      (∀ (t : K) (x : Fin n → P), R t (SymmetricPower.tprod ℂ x) =
        SymmetricPower.tprod ℂ ((cartanAntifixedAdjoint θ hs hi
          ⟨C.proj (t : Ghat), t.property⟩).baseChange ℂ ∘ x)) →
      ∀ f : μ.IntertwiningMap (R.tprod μ),
        ∃ s : Sym[ℂ]^n P, (∀ t, R t s = s) ∧ ∀ v, f v = s ⊗ₜ[ℂ] v := by
  intro K P₀ P R hR f
  let I := 𝓘(ℝ, E)
  let L := GroupLieAlgebra I G
  let ϑ := mulAutDifferential θ hs hi
  let M := C.preimage (compactCartanIntersection θ B)
  let j : M →* K :=
    Subgroup.inclusion (Subgroup.comap_mono ((compactCartanIntersection_eq θ B).le.trans inf_le_right))
  let δ : Representation ℂ M W := μ.comp j
  let : IsSimpleModule (MonoidAlgebra ℂ M) δ.asModule :=
    (Representation.irreducible_iff_isSimpleModule_asModule δ).mp hμ
  let : Nontrivial W := IsSimpleModule.nontrivial (MonoidAlgebra ℂ M) δ.asModule
  let b := (killingForm ℝ L).restrict P₀
  have hb_pos (x : P₀) (hx : x ≠ 0) : 0 < b x x :=
    hCartan.killingForm_pos x.property (Subtype.coe_injective.ne hx)
  have hb : b.Nondegenerate := by
    constructor
    · intro x hx
      by_contra hn
      exact (ne_of_gt (hb_pos x hn)) (hx x)
    · intro x hx
      by_contra hn
      exact (ne_of_gt (hb_pos x hn)) (hx x)
  obtain ⟨A, _, hsep, hAE⟩ := exists_complexified_symbol_evaluation b hb n
  let r (t : K) := cartanAntifixedAdjoint θ hs hi ⟨C.proj (t : Ghat), t.property⟩
  have hr (t : K) (x y : P₀) : b (r t x) (r t y) = b x y := by
    change killingForm ℝ L (LieGroups.lieAdjoint (I := I) (C.proj (t : Ghat)) (x : L))
      (LieGroups.lieAdjoint (I := I) (C.proj (t : Ghat)) (y : L)) = killingForm ℝ L x y
    simpa only [LieGroups.lieAdjointEquiv_apply] using
      LieAlgebra.killingForm_of_equiv_apply (LieGroups.lieAdjointEquiv (I := I) (C.proj (t : Ghat)))
        (x : L) (y : L)
  let p (x : L) : P₀ := ⟨(2⁻¹ : ℝ) • (x - ϑ x), half_sub_mem_eigenspace ϑ hCartan.1 x⟩
  have hp (t : K) (x : L) : p (LieGroups.lieAdjoint (I := I) (C.proj (t : Ghat)) x) = r t (p x) := by
    apply Subtype.ext
    change (2⁻¹ : ℝ) • (LieGroups.lieAdjoint (I := I) (C.proj (t : Ghat)) x -
        ϑ (LieGroups.lieAdjoint (I := I) (C.proj (t : Ghat)) x)) =
      LieGroups.lieAdjoint (I := I) (C.proj (t : Ghat)) ((2⁻¹ : ℝ) • (x - ϑ x))
    rw [cartanDifferential_lieAdjoint_commute θ hs hi ⟨C.proj (t : Ghat), t.property⟩ x,
      map_smul, map_sub]
  let F (x : L) : Module.End ℂ W := (tensorContractLeft (A (p x))).comp f.toLinearMap
  have hF (t : K) (x : L) (_ : ϑ x = -x) :
      F (LieGroups.lieAdjoint (I := I) (C.proj (t : Ghat)) x) * μ t = μ t * F x := by
    have he : (A (r t (p x))).comp (R t) = A (p x) :=
      LinearMap.ext fun s ↦ hAE (r t) (hr t) (R t) (hR t) (p x) s
    change ((tensorContractLeft (A (p (LieGroups.lieAdjoint (I := I) (C.proj (t : Ghat)) x)))).comp
      f.toLinearMap) * μ t = μ t * ((tensorContractLeft (A (p x))).comp f.toLinearMap)
    rw [hp]
    exact tensorContractLeft_covariant R μ f t _ _ he
  obtain ⟨q, _, hscalar, _⟩ := exists_scalarFunction_of_pseudospherical_cartan_restriction
    C B θ hs hi a hA hcomm ha H hH ρ hρ hρi hρθ μ hμ F hF
  apply exists_invariant_tensor_of_scalar_contractions R μ f A hsep
  intro x
  have hx : ϑ (x : L) = -(x : L) := by
    have h := x.property
    rw [Module.End.mem_eigenspace_iff, neg_one_smul] at h
    exact h
  have hpx : p (x : L) = x := by
    apply Subtype.ext
    change (2⁻¹ : ℝ) • ((x : L) - ϑ (x : L)) = x
    rw [hx]
    module
  refine ⟨q (F x.val), fun v ↦ ?_⟩
  have hv := DFunLike.congr_fun (hscalar x.val hx) v
  change tensorContractLeft (A (p x.val)) (f v) = q (F x.val) • v at hv
  rwa [hpx] at hv

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2000000 in
/-- The scalar-symbol property on the complexified negative eigenspace
also holds for its image in the complexified Lie algebra.

Blueprint: unitary_shimura.distinguished_factor
-/
theorem exists_invariant_symbol_of_pseudospherical_baseChange
    (hμ : Representation.IsIrreducible (μ.comp (Subgroup.inclusion
      (Subgroup.comap_mono ((compactCartanIntersection_eq θ B).le.trans inf_le_right))))) :
    let K := C.preimage (cartanFixedSubgroup θ)
    let p := (Module.End.eigenspace (mulAutDifferential θ hs hi).toLinearMap (-1)).baseChange ℂ
    ∀ (rP : Representation ℂ K p),
      (∀ t (x : p), (rP t x : ℂ ⊗[ℝ] GroupLieAlgebra 𝓘(ℝ, E) G) =
        (LieGroups.lieAdjoint (I := 𝓘(ℝ, E)) (C.proj (t : Ghat))).toLinearMap.baseChange ℂ
          (x : ℂ ⊗[ℝ] GroupLieAlgebra 𝓘(ℝ, E) G)) →
    ∀ (n : ℕ) (R : Representation ℂ K (Sym[ℂ]^n p)),
      (∀ t (x : Fin n → p), R t (SymmetricPower.tprod ℂ x) = SymmetricPower.tprod ℂ (rP t ∘ x)) →
      ∀ f : μ.IntertwiningMap (R.tprod μ),
        ∃ s : Sym[ℂ]^n p, (∀ t, R t s = s) ∧ ∀ v, f v = s ⊗ₜ[ℂ] v := by
  intro K p rP hrP n R hR f
  let L := GroupLieAlgebra 𝓘(ℝ, E) G
  let p₀ := Module.End.eigenspace (mulAutDifferential θ hs hi).toLinearMap (-1)
  let T := ℂ ⊗[ℝ] p₀
  let e : T ≃ₗ[ℂ] p := submoduleBaseChangeEquiv p₀
  let r₀ (t : K) := cartanAntifixedAdjoint θ hs hi ⟨C.proj (t : Ghat), t.property⟩
  let r : Representation ℂ K T :=
    { toFun := fun t ↦ e.symm.toLinearMap.comp ((rP t).comp e.toLinearMap)
      map_one' := by
        apply LinearMap.ext
        intro v
        change e.symm (rP 1 (e v)) = v
        rw [map_one, Module.End.one_apply, e.symm_apply_apply]
      map_mul' := by
        intro t u
        apply LinearMap.ext
        intro v
        change e.symm (rP (t * u) (e v)) = e.symm (rP t (e (e.symm (rP u (e v)))))
        rw [map_mul, Module.End.mul_apply, e.apply_symm_apply] }
  have hr (t : K) (v : T) : r t v = (r₀ t).baseChange ℂ v := by
    apply e.injective
    change e (e.symm (rP t (e v))) = e ((r₀ t).baseChange ℂ v)
    rw [e.apply_symm_apply]
    apply Subtype.ext
    rw [hrP]
    induction v using TensorProduct.induction_on with
    | zero => simp only [map_zero, Submodule.coe_zero]
    | tmul z x =>
      change (LieGroups.lieAdjoint (I := 𝓘(ℝ, E)) (C.proj (t : Ghat))).toLinearMap.baseChange ℂ
        (z ⊗ₜ[ℝ] (x : L)) = (e ((r₀ t).baseChange ℂ (z ⊗ₜ[ℝ] x)) : ℂ ⊗[ℝ] L)
      rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul]
      rfl
    | add v w hv hw => simp only [map_add, Submodule.coe_add, hv, hw]
  obtain ⟨R₀, hR₀⟩ := exists_symmetricPower_representation r n
  obtain ⟨J, hJ, _⟩ := exists_symmetricPower_linearEquiv e n
  have hJR (t : K) (v : Sym[ℂ]^n T) : J (R₀ t v) = R t (J v) := by
    have he : J.toLinearMap.comp (R₀ t) = (R t).comp J.toLinearMap := by
      apply LinearMap.ext_on_range (SymmetricPower.span_tprod_eq_top ℂ (Fin n) T)
      intro x
      change J (R₀ t (SymmetricPower.tprod ℂ x)) = R t (J (SymmetricPower.tprod ℂ x))
      rw [hR₀, hJ, hJ, hR]
      congr 1
      funext i
      change e (e.symm (rP t (e (x i)))) = rP t (e (x i))
      exact e.apply_symm_apply _
    exact LinearMap.congr_fun he v
  refine exists_invariant_tensor_of_equivariant_linearEquiv
    (S := Sym[ℂ]^n T) (T := Sym[ℂ]^n p) R₀ R μ J hJR ?_ f
  apply exists_invariant_symbol_of_pseudospherical_cartan_restriction
    C B θ hs hi hCartan a hA hcomm ha H hH ρ hρ hρi hρθ μ hμ n R₀
  intro t x
  rw [hR₀]
  congr 1
  funext i
  exact hr t (x i)

end

end Langlands.RealCoveringGroups
