import LanglandsLean.RepresentationTheory.RealCoveringGroups.CartanKillingSymbolRestriction
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactCartanComponents
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactCartanSymbolLifting
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ComplexifiedCartanEigenspaceAction
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ComplexifiedCompactWeyl
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PseudosphericalInvariantSymbols
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SymmetricPowerAdjointFixed
import LanglandsLean.RepresentationTheory.RealCoveringGroups.FiniteSubrepresentationDifferential

/-! # Invariant symbol lifting for the compact inverse image -/

noncomputable section

open LieAlgebra LieModule
open scoped ContDiff Manifold TensorProduct Matrix Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

variable {E F G Ghat : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [T2Space G] [IsTopologicalGroup G]
  [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G] [Group Ghat]

local notation "IG₀" => 𝓘(ℝ, E)
local notation "L" => GroupLieAlgebra IG₀ G

local instance coveringSymbolMinSmoothness : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

local instance coveringSymbolFiniteDimensional : FiniteDimensional ℝ L :=
  inferInstanceAs (FiniteDimensional ℝ E)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2400000 in
/-- Every invariant homogeneous symbol on the complexified negative
eigenspace for the compact inverse image lifts to an invariant
homogeneous tensor of the complexified Lie algebra.

Blueprint: unitary_shimura.distinguished_factor
-/
theorem exists_covering_compact_invariant_symbol_lifts
    [IsKilling ℝ L] [LieAlgebra.IsSemisimple ℝ L]
    (C : RealCoveringGroup.AlgebraicDoubleCover G Ghat)
    (θ : MulAut G) (hs : ContMDiff IG₀ IG₀ ∞ θ) (hi : ContMDiff IG₀ IG₀ ∞ θ.symm)
    (hθ : IsCartanInvolution (mulAutDifferential θ hs hi))
    [CompactSpace (cartanFixedSubgroup θ)]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [FiniteDimensional ℝ F]
    [TopologicalSpace Ghat] [T2Space (C.preimage (cartanFixedSubgroup θ))]
    [ChartedSpace F (C.preimage (cartanFixedSubgroup θ))]
    [LieGroup 𝓘(ℝ, F) ∞ (C.preimage (cartanFixedSubgroup θ))]
    [ConnectedSpace (C.preimage (cartanFixedSubgroup θ))]
    (hj : ContMDiff 𝓘(ℝ, F) IG₀ ∞ (C.proj.comp (C.preimage (cartanFixedSubgroup θ)).subtype))
    (a : LieSubalgebra ℝ L) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a L]
    (ha : ∀ X : a, mulAutDifferential θ hs hi (X : L) = -(X : L))
    (H : a) (hH : ∀ X : L, ⁅(H : L), X⁆ = 0 ↔ X ∈ a)
    (hreg : ∀ α : a.root, α.1 H ≠ 0)
    {m : ℕ} (M : G →* (Matrix (Fin m) (Fin m) ℝ)ˣ)
    (hM : ContMDiff IG₀ 𝓘(ℝ, Matrix (Fin m) (Fin m) ℝ) ∞ M)
    (hMi : Function.Injective M)
    (hMθ : ∀ t, (M (θ t) : Matrix (Fin m) (Fin m) ℝ) =
      (↑((M t)⁻¹) : Matrix (Fin m) (Fin m) ℝ)ᵀ)
    (hreflect : ∀ α : a.root, ∃ t : C.preimage (cartanFixedSubgroup θ), ∀ X : a,
      LieGroups.lieAdjoint (I := IG₀) (C.proj (t : Ghat)) (X : L) =
        (X : L) - α.1 X • (IsKilling.coroot α.1 : L)) :
    let K := C.preimage (cartanFixedSubgroup θ)
    let j := C.proj.comp K.subtype
    let ϑ := mulAutDifferential θ hs hi
    let g := ℂ ⊗[ℝ] L
    let p := (Module.End.eigenspace ϑ.toLinearMap (-1)).baseChange ℂ
    let k := complexifiedLieSubalgebra (fixedLieSubalgebra ϑ)
    let r := complexifiedGroupAdjoint (I := IG₀) j
    ∃ (rP : Representation ℂ K p) (q : g →ₗ[ℂ] p) (hp : Module.Finite ℂ p),
      IsSmoothFiniteRepresentation (I := 𝓘(ℝ, F)) hp rP ∧
      (∀ t (x : p), (rP t x : g) = r t (x : g)) ∧
      (∀ X : g, X - (q X : g) ∈ k) ∧
      (∀ t (X : k), r t (X : g) ∈ k) ∧
      ∀ (n : ℕ) (R : Representation ℂ K (Sym[ℂ]^n p)),
        (∀ t (v : Fin n → p), R t (SymmetricPower.tprod ℂ v) =
          SymmetricPower.tprod ℂ (rP t ∘ v)) →
        ∀ s : Sym[ℂ]^n p, (∀ t, R t s = s) →
        ∀ (A : Sym[ℂ]^n g →ₗ[ℂ] Sym[ℂ]^n p),
          (∀ v : Fin n → g, A (SymmetricPower.tprod ℂ v) =
            SymmetricPower.tprod ℂ (q ∘ v)) →
          ∃ b : Sym[ℂ]^n g, A b = s ∧ ∀ X : g, ∃ D : Module.End ℂ (Sym[ℂ]^n g),
            (∀ v : Fin n → g, D (SymmetricPower.tprod ℂ v) =
              ∑ i : Fin n, SymmetricPower.tprod ℂ (Function.update v i ⁅X, v i⁆)) ∧ D b = 0 := by
  classical
  intro K j ϑ g p k r
  let h := complexifiedLieSubalgebra a
  let : h.IsCartanSubalgebra := isCartanSubalgebra_complexifiedLieSubalgebra a
  let : IsKilling ℂ g := isKilling_complexification
  let Hc : h := ⟨1 ⊗ₜ[ℝ] (H : L), 1 ⊗ₜ[ℝ] H, rfl⟩
  obtain ⟨e, he, _⟩ := exists_rootEquiv_complexifiedSplitCartan a
  have hregc (β : h.root) : (β.1 Hc).re ≠ 0 := by
    obtain ⟨α, rfl⟩ := e.surjective β
    rw [he α H Hc rfl, Complex.ofReal_re]
    exact hreg α
  let r₀ (t : K) := LieGroups.lieAdjointEquiv (I := IG₀) (j t)
  have hr₀ (t : K) (X : L) : ϑ (r₀ t X) = r₀ t (ϑ X) :=
    cartanDifferential_lieAdjoint_commute θ hs hi ⟨j t, t.property⟩ X
  have hr (t : K) : r t = (r₀ t).toLinearMap.baseChange ℂ := rfl
  obtain ⟨rP, q, hrP, hq, hrq, hrk⟩ :=
    exists_complexifiedCartanEigenspaceAction ϑ hθ.1 (fun t ↦ (r₀ t).toLinearMap) hr₀ r hr
  obtain ⟨hg, hgs⟩ := isSmoothFiniteRepresentation_complexifiedGroupAdjoint (I := IG₀) j hj
  let := hg
  let hp : Module.Finite ℂ p := inferInstance
  have hPs := isSmoothFiniteRepresentation_of_injective_intertwining hg hp r rP hgs
    p.subtype p.subtype_injective hrP
  refine ⟨rP, q, hp, hPs, hrP, hq, hrk, fun n R hR s hRs A hA ↦ ?_⟩
  have horbit (X : L) (hX : ϑ X = -X) : ∃ t : K, r₀ t X ∈ a := by
    obtain ⟨u, _, hu⟩ := exists_compactIdentity_lieAdjoint_mem_of_splitCartan
      θ hs hi M hM hMi hMθ a ha H hH X hX
    obtain ⟨t, ht⟩ := C.surjective (u : G)
    have htK : t ∈ K := by
      change C.proj t ∈ cartanFixedSubgroup θ
      rw [ht]
      exact u.property
    refine ⟨⟨t, htK⟩, ?_⟩
    change LieGroups.lieAdjoint (I := IG₀) (C.proj t) X ∈ a
    rwa [ht]
  obtain ⟨π, hπH, hπP, hπN, hπ⟩ := exists_killingForm_cartan_projection h Hc
  obtain ⟨B, hB, _⟩ := existsUnique_symmetricPower_map (π.comp p.subtype) n
  have hinj := injOn_symmetricPower_cartanRestriction_of_real_adjoint_orbits
    ϑ hθ a ha π hπ r₀ hr₀ horbit n rP (fun t x ↦ (hrP t x).trans (LinearMap.congr_fun (hr t) x))
    R hR B hB
  let ϑc := complexificationLieEquiv ϑ
  have hϑa (Y : h) : ϑc (Y : g) = -(Y : g) := by
    simpa only [Complex.ofReal_neg, Complex.ofReal_one, neg_one_smul] using
      complexificationLieEquiv_apply_of_eigenvalue ϑ a.toSubmodule (-1)
        (fun X hX ↦ (ha ⟨X, hX⟩).trans (neg_one_smul ℝ X).symm) Y Y.property
  have hϑq (X : g) : ϑc (X - (q X : g)) = X - (q X : g) := by
    simpa only [Complex.ofReal_one, one_smul] using
      complexificationLieEquiv_apply_of_eigenvalue ϑ (fixedLieSubalgebra ϑ).toSubmodule 1
        (fun X hX ↦ ((mem_fixedLieSubalgebra ϑ X).mp hX).trans (one_smul ℝ X).symm)
        _ (hq X)
  have hW := exists_compact_representative_of_complexified_weylGroup j a hreflect
  let rE := complexifiedGroupAdjointLieEquiv (I := IG₀) j
  let : CompleteSpace (Matrix (Fin m) (Fin m) ℝ) := FiniteDimensional.complete ℝ _
  let : Finite M.ker := by rw [M.ker_eq_bot_iff.mpr hMi]; infer_instance
  have hMi' := injective_mfderiv_of_finite_ker M hM
  obtain ⟨U, hU, hfix⟩ := exists_symmetricPower_complexifiedAdjoint_with_fixed_tensors M hM hMi' j hj n
  have hD (X : g) := (exists_symmetricPower_factor_sum (LieAlgebra.ad ℂ g X) n)
  choose D hD using hD
  have hDU (b : Sym[ℂ]^n g) (hb : ∀ X, D X b = 0) : ∀ t, U t b = b :=
    hfix b (fun X ↦ ⟨D X, hD X, hb X⟩)
  obtain ⟨b, hb, hDb⟩ := exists_adjointInvariant_lift_of_compactCartan_restriction
    h Hc hregc ϑc hϑa p q hϑq π hπP hπH hπN rE rP hrP hrq hW
    n R hR U hU D hD hDU A hA B hB hinj s hRs
  exact ⟨b, hb, fun X ↦ ⟨D X, hD X, hDb X⟩⟩

end Langlands.RealCoveringGroups
