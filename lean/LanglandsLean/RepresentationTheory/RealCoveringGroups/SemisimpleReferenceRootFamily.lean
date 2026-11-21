import LanglandsLean.AlgebraicGroups.RootData.LieEquivCartanRoots
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SemisimplePetiteReference
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SphericalPetiteRootPairingEquiv
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ReferenceRootRotations
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ProductSphericalPetiteClassification

/-! # Transport of the prescribed family to the semisimple reference -/

noncomputable section

open LieAlgebra LieModule LieGroups RootPairing
open scoped ContDiff Manifold

namespace Langlands.RealCoveringGroups

set_option quotPrecheck false in
local notation "N[" A "," K "]" => (K ⊓ Subgroup.normalizer (A : Set _) : Subgroup _)
set_option quotPrecheck false in
local notation "W[" A "," K "]" => ↥(N[A, K]) ⧸ (A).subgroupOf (N[A, K])

variable (T : SemisimplePetiteReference)

local notation "I" => 𝓘(ℝ, T.E)
local notation "J" => 𝓘(ℝ, T.V)
local notation "𝔱" => GroupLieAlgebra I T.G
local notation "𝔰" => SpecialLinear.sl (Fin 2) ℝ

private instance semisimpleReferenceRootRegularity : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 8000000 in
/-- Transport the given normalized family to the exact semisimple
reference group and express both assertions on the source root pairing.

Blueprint: unitary_shimura.reductive_split_cartan_product
-/
theorem exists_semisimpleReference_sphericalPetite_of_prescribed_roots
    {D : Type*} [LieRing D] [LieAlgebra ℝ D] [FiniteDimensional ℝ D] [IsKilling ℝ D]
    (a : LieSubalgebra ℝ D) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a D]
    (u : D ≃ₗ⁅ℝ⁆ 𝔱) (hu : a.map u.toLieHom = T.cartan)
    (ξ : D ≃ₗ⁅ℝ⁆ D)
    (hξ : ∀ X, u (ξ X) = mulAutDifferential T.θ T.smooth T.smoothInv (u X))
    (φ : a.root → 𝔰 →ₗ⁅ℝ⁆ D) (hn : ∀ α, φ α ≠ 0) (hH : ∀ α, φ α sl2H ∈ a)
    (hE : ∀ α, φ α sl2E ∈ weightSpace D (α.1 : a → ℝ))
    (hτ : ∀ α X, φ α (sl2NegativeTranspose X) = ξ (φ α X)) :
    let P := IsKilling.rootSystem a
    ∃ (γ : a.root → ℝ → T.K)
      (hγ : ∀ α, IsNormalizedRootRotation (IG := I) (IK := J) T.K.subtype
        (u.toLieHom.comp (φ α)) (γ α))
      (b : P.Base) (w : W[T.A, T.K] ≃* P.weylGroup) (v : a.root → N[T.A, T.K]),
      (∀ α, (v α).val = (γ α (Real.pi / 2)).val) ∧
      (∀ α, w (QuotientGroup.mk (v α)) = weylGroup.ofIdx P α) ∧
      SphericalPetiteClassification («I» := J) P b T.A T.K
        (fun α ↦ rootCompactGenerator («I» := J) (γ α) (hγ α).2.1) w := by
  classical
  intro P
  let Q := IsKilling.rootSystem T.cartan
  letI : FiniteDimensional ℝ 𝔱 := inferInstanceAs (FiniteDimensional ℝ T.E)
  let f := u.ofSubalgebras a T.cartan hu
  let c := f.symm.toLinearEquiv
  obtain ⟨e, _, hspace, _⟩ := Langlands.RootData.exists_rootPairingEquiv_of_lieEquiv a T.cartan u hu
  have hc (Y : T.cartan) : u (c Y : D) = (Y : 𝔱) :=
    congrArg Subtype.val (f.apply_symm_apply Y)
  have heval (α : a.root) (Y : T.cartan) : (e.indexEquiv α).1 Y = α.1 (c Y) := by
    obtain ⟨X, hX, hXne⟩ := α.1.exists_ne_zero
    have hY := (hspace α X).mpr hX
    have huX : u X ≠ 0 := fun h ↦ hXne (u.injective (h.trans u.map_zero.symm))
    apply smul_left_injective ℝ huX
    have h₁ : ⁅(Y : 𝔱), u X⁆ = (e.indexEquiv α).1 Y • u X :=
      IsKilling.lie_eq_smul_of_mem_rootSpace hY Y
    calc
      (e.indexEquiv α).1 Y • u X = ⁅(Y : 𝔱), u X⁆ := h₁.symm
      _ = ⁅u (c Y : D), u X⁆ := congrArg (fun U : 𝔱 ↦ ⁅U, u X⁆) (hc Y).symm
      _ = u ⁅(c Y : D), X⁆ := (u.map_lie (c Y : D) X).symm
      _ = u (α.1 (c Y) • X) :=
        congrArg u (IsKilling.lie_eq_smul_of_mem_rootSpace hX (c Y))
      _ = α.1 (c Y) • u X := u.toLinearEquiv.map_smul (α.1 (c Y)) X
  obtain ⟨hψ, η, hη, _⟩ := exists_reference_normalizedRootRotations u ξ T.θ T.smooth T.smoothInv
    hξ T.K T.fixed T.smoothK a T.cartan c hc e.indexEquiv heval φ hn hH hE hτ
  obtain ⟨b₀, w₀, v₀, hv₀, hw₀, hclass⟩ := T.spherical _ hψ η hη
  let d := RootPairing.Equiv.symm P Q e
  let w := w₀.trans d.weylGroupEquiv
  let γ (α : a.root) := η (e.indexEquiv α)
  have hγ (α : a.root) : IsNormalizedRootRotation (IG := I) (IK := J) T.K.subtype
      (u.toLieHom.comp (φ α)) (γ α) := by
    simpa only [γ, e.indexEquiv.symm_apply_apply] using hη (e.indexEquiv α)
  let v := v₀ ∘ e.indexEquiv
  let b := b₀.map d
  let Z (β : T.cartan.root) := rootCompactGenerator («I» := J) (η β) (hη β).2.1
  have hcomp : SphericalPetiteClassification («I» := J) P b T.A T.K Z w :=
    (sphericalPetiteClassification_iff_of_rootPairingEquiv d b₀ T.A T.K Z w₀).mp hclass
  refine ⟨γ, hγ, b, w, v, fun α ↦ hv₀ (e.indexEquiv α), ?_, ?_⟩
  · intro α
    change d.weylGroupEquiv (w₀ (QuotientGroup.mk (v₀ (e.indexEquiv α)))) = _
    rw [hw₀, d.weylGroupEquiv_ofIdx]
    exact congrArg (weylGroup.ofIdx P) (e.indexEquiv.symm_apply_apply α)
  · change SphericalPetiteClassification («I» := J) P b T.A T.K (Z ∘ e.indexEquiv) w
    exact (sphericalPetiteClassification_reindex_iff («I» := J) P b T.A T.K Z w
      e.indexEquiv e.indexEquiv.surjective).mpr hcomp

end Langlands.RealCoveringGroups
