import LanglandsLean.RepresentationTheory.RealCoveringGroups.LinearRankOneIntegration
import LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.ComplexSplitCartan
import LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.CartanInvolutionEquiv
import LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.CompactRootAdjoint
import LanglandsLean.RepresentationTheory.HarishChandra.LieGroups.LieGroupAdjointCubic
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CoveringDifferential
import LanglandsLean.RepresentationTheory.RealCoveringGroups.Notation

/-!
# Reflections in compact imaginary roots

Home node: `unitary_shimura.compact_imaginary_root_reflections`.
-/

noncomputable section

open scoped ContDiff Manifold TensorProduct Matrix Matrix.Norms.Operator
open LieAlgebra LieModule

namespace Langlands.RealCoveringGroups

section Normalization
variable {L : Type*} [LieRing L] [LieAlgebra ℝ L]

set_option backward.isDefEq.respectTransparency false in
/-- A compact imaginary root admits a normalized complex root triple whose opposite
root vectors are negative conjugates; its compact generator is a real fixed vector.

Blueprint: unitary_shimura.compact_imaginary_root_reflections
-/
theorem exists_normalized_compact_conjugate_root_triple
    [FiniteDimensional ℝ L] [LieAlgebra.IsSemisimple ℝ L] [IsKilling ℂ (ℂ ⊗[ℝ] L)]
    (b : LieSubalgebra ℝ L) [(complexifiedLieSubalgebra b).IsCartanSubalgebra]
    (β : (complexifiedLieSubalgebra b).root)
    (θ : L ≃ₗ⁅ℝ⁆ L) (hθ : IsCartanInvolution θ)
    (hComp : ∀ z ∈ rootSpace (complexifiedLieSubalgebra b) (β.1 : _ → ℂ),
      complexificationLieEquiv θ z = z) :
    ∃ u v Z : L, θ u = u ∧ θ v = v ∧
      ((IsKilling.coroot β.1 : complexifiedLieSubalgebra b) : ℂ ⊗[ℝ] L) = Complex.I ⊗ₜ[ℝ] Z ∧
      IsSl2Triple (Complex.I ⊗ₜ[ℝ] Z)
        ((1 : ℂ) ⊗ₜ[ℝ] u + Complex.I ⊗ₜ[ℝ] v)
        (-((1 : ℂ) ⊗ₜ[ℝ] u) + Complex.I ⊗ₜ[ℝ] v) ∧
      ((1 : ℂ) ⊗ₜ[ℝ] u + Complex.I ⊗ₜ[ℝ] v) ∈
        rootSpace (complexifiedLieSubalgebra b) (β.1 : _ → ℂ) ∧
      (-((1 : ℂ) ⊗ₜ[ℝ] u) + Complex.I ⊗ₜ[ℝ] v) ∈
        rootSpace (complexifiedLieSubalgebra b) (-(β.1 : _ → ℂ)) := by
  simpa only [Complex.ofReal_neg, Complex.ofReal_one, neg_neg, neg_smul, one_smul,
    sub_eq_add_neg, neg_add] using
    exists_normalized_conjugate_root_triple_of_sign b β θ hθ (-1) (Or.inr rfl)
      (by simpa only [neg_neg, one_smul] using hComp)

end Normalization

attribute [local instance] finiteDimensionalGroupLieAlgebra

section

set_option backward.isDefEq.respectTransparency false
variable {G D E F : Type*}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]
  [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [T2Space D]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [ChartedSpace F D] [LieGroup 𝓘(ℝ, F) ∞ D]
  (C : RealCoveringGroup.AlgebraicDoubleCover D G)
  (hC : IsLieGroupDoubleCover (IG := 𝓘(ℝ, F)) (IE := 𝓘(ℝ, E)) C)
  (θ : MulAut D) (hs : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, F) ∞ θ)
  (hi : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, F) ∞ θ.symm)
  {n : ℕ} (ρ : D →* (Matrix (Fin n) (Fin n) ℝ)ˣ)
  (hρ : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ) ∞ ρ)
  (hρi : Function.Injective ρ)
  [IsKilling ℝ (GroupLieAlgebra 𝓘(ℝ, F) D)]
  [IsKilling ℝ (GroupLieAlgebra 𝓘(ℝ, E) G)]
  (hθ : IsCartanInvolution (mulAutDifferential θ hs hi))
  (ϑ : GroupLieAlgebra 𝓘(ℝ, E) G ≃ₗ⁅ℝ⁆ GroupLieAlgebra 𝓘(ℝ, E) G)
  (hϑ : ∀ x, doubleCoverDifferential hC (ϑ x) =
    mulAutDifferential θ hs hi (doubleCoverDifferential hC x))
  (b : LieSubalgebra ℝ (GroupLieAlgebra 𝓘(ℝ, E) G))
  [(complexifiedLieSubalgebra b).IsCartanSubalgebra]
  [IsKilling ℂ (ℂ ⊗[ℝ] GroupLieAlgebra 𝓘(ℝ, E) G)]
  (β : (complexifiedLieSubalgebra b).root)

include hρ hρi hθ hϑ β

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2800000 in
/-- The reflection in a compact imaginary root is induced on the full complexified
Cartan by an element of the original covering compact identity component.

Blueprint: unitary_shimura.compact_imaginary_root_reflections
-/
theorem exists_preimageIdentity_adjoint_eq_compact_root_reflection
    (hComp : ∀ z ∈ rootSpace (complexifiedLieSubalgebra b) (β.1 : _ → ℂ),
      complexificationLieEquiv ϑ z = z) :
    ∃ k : C.preimage (cartanFixedSubgroup θ),
      k ∈ connectedComponent (1 : C.preimage (cartanFixedSubgroup θ)) ∧
      ∀ h : complexifiedLieSubalgebra b,
        complexificationLieEquiv (LieGroups.lieAdjointEquiv (I := 𝓘(ℝ, E)) (k : G))
            (h : ℂ ⊗[ℝ] GroupLieAlgebra 𝓘(ℝ, E) G) =
          (h : ℂ ⊗[ℝ] GroupLieAlgebra 𝓘(ℝ, E) G) - β.1 h •
            ((IsKilling.coroot β.1 : complexifiedLieSubalgebra b) :
              ℂ ⊗[ℝ] GroupLieAlgebra 𝓘(ℝ, E) G) := by
  let I := 𝓘(ℝ, E)
  let J := 𝓘(ℝ, F)
  let L := GroupLieAlgebra I G
  let e := doubleCoverDifferential hC
  let θd := mulAutDifferential θ hs hi
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let : CompleteSpace F := FiniteDimensional.complete ℝ F
  let : CompleteSpace (Matrix (Fin n) (Fin n) ℝ) := FiniteDimensional.complete ℝ _
  let : Finite C.proj.ker := proj_ker_finite C
  let r := ρ.comp C.proj
  have hr : ContMDiff I 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ) ∞ r := hρ.comp hC.2
  let : Finite r.ker := by
    change Finite (ρ.comp C.proj).ker
    rw [MonoidHom.ker_comp_of_injective C.proj ρ hρi]
    infer_instance
  let bC := complexifiedLieSubalgebra b
  let LC := ℂ ⊗[ℝ] L
  have hCartan : IsCartanInvolution ϑ :=
    cartanInvolution_of_intertwining_lieEquiv e ϑ θd hθ hϑ
  obtain ⟨U, V, Z, hu, hv, hcor, ht, he, hf⟩ :=
    exists_normalized_compact_conjugate_root_triple b β ϑ hCartan hComp
  let Ec : LC := (1 : ℂ) ⊗ₜ[ℝ] U + Complex.I ⊗ₜ[ℝ] V
  let Fc : LC := -((1 : ℂ) ⊗ₜ[ℝ] U) + Complex.I ⊗ₜ[ℝ] V
  let H : LC := ((IsKilling.coroot β.1 : bC) : LC)
  have htH : IsSl2Triple H Ec Fc := by
    dsimp only [H]
    rw [hcor]
    exact ht
  have hU : (2⁻¹ : ℂ) • (Ec - Fc) = (1 : ℂ) ⊗ₜ[ℝ] U := by
    dsimp only [Ec, Fc]
    module
  have hY : θd (e U) = e U := (hϑ U).symm.trans (congrArg e hu)
  let K := C.preimage (cartanFixedSubgroup θ)
  let p (t : ℝ) := lieGroupExp (I := I) (t • U)
  have hproj (t : ℝ) : C.proj (p t) = lieGroupExp (I := J) (t • e U) := by
    rw [show p t = lieGroupExp (I := I) (t • U) from rfl,
      lieGroupExp_naturality C.proj hC.2]
    change lieGroupExp (I := J) (e (t • U)) = _
    rw [map_smul]
  have hp (t : ℝ) : p t ∈ K := by
    change C.proj (p t) ∈ cartanFixedSubgroup θ
    apply (mem_cartanFixedSubgroup θ (C.proj (p t))).mpr
    rw [hproj]
    have h := lieGroupExp_naturality θ.toMonoidHom hs (t • e U)
    change θ (lieGroupExp (I := J) (t • e U)) =
      lieGroupExp (I := J) (θd (t • e U)) at h
    have hscale : θd (t • e U) = t • e U :=
      (θd.map_smul t (e U)).trans (congrArg (fun z : GroupLieAlgebra J D ↦ t • z) hY)
    exact h.trans (congrArg (fun z : GroupLieAlgebra J D ↦ lieGroupExp (I := J) z) hscale)
  let q (t : ℝ) : K := ⟨p t, hp t⟩
  have hq : Continuous q := (contMDiff_lieGroupExp_smul (I := I) U).continuous.subtype_mk _
  have hq₀ : q 0 = 1 := Subtype.ext (by simp [q, p, lieGroupExp_zero])
  have hpi : Real.pi ∈ connectedComponent (0 : ℝ) := by
    rw [PreconnectedSpace.connectedComponent_eq_univ]
    exact Set.mem_univ _
  refine ⟨q Real.pi, ?_, ?_⟩
  · simpa only [hq₀] using hq.mapsTo_connectedComponent 0 hpi
  · let A := complexificationLieEquiv
      (LieGroups.lieAdjointEquiv (I := I) (p Real.pi))
    let D : bC →ₗ[ℂ] LC :=
      (A.toLinearEquiv.toLinearMap.comp bC.incl.toLinearMap) - bC.incl.toLinearMap +
        (β.1 : bC →ₗ[ℂ] ℂ).smulRight H
    have hD : D = 0 := by
      apply complexifiedLieSubalgebra_linearMap_eq_zero_of_one_tmul b D
      intro x hx
      let xC : bC := ⟨(1 : ℂ) ⊗ₜ[ℝ] (x : L), hx⟩
      obtain ⟨h2, h3⟩ := compact_root_adjoint_on_cartan bC β Ec Fc htH he hf xC
      rw [hU] at h2 h3
      have hCube : ⁅U, ⁅U, ⁅U, (x : L)⁆⁆⁆ = -⁅U, (x : L)⁆ := by
        simpa [xC, LieAlgebra.ExtendScalars.bracket_tmul, complexificationPart_tmul] using
          congrArg (complexificationPart Complex.reLm) h3
      have hExp : A (xC : LC) = (xC : LC) +
          (2 : ℂ) • ⁅(1 : ℂ) ⊗ₜ[ℝ] U, ⁅(1 : ℂ) ⊗ₜ[ℝ] U, (xC : LC)⁆⁆ := by
        change (1 : ℂ) ⊗ₜ[ℝ]
          LieGroups.lieAdjoint (I := I) (lieGroupExp (I := I) (Real.pi • U)) (x : L) = _
        rw [lieAdjoint_lieGroupExp_smul_eq_of_cubic_of_finite_ker r hr U (x : L) hCube]
        norm_num [xC, LieAlgebra.ExtendScalars.bracket_tmul, TensorProduct.tmul_add,
          TensorProduct.tmul_smul, TensorProduct.smul_tmul', Algebra.smul_def]
      change A (xC : LC) - (xC : LC) + β.1 xC • H = 0
      rw [hExp, h2]
      module
    intro h
    have hz : D h = 0 := by rw [hD]; rfl
    change A (h : LC) - (h : LC) + β.1 h • H = 0 at hz
    change A (h : LC) = (h : LC) - β.1 h • H
    apply sub_eq_zero.mp
    calc
      A (h : LC) - ((h : LC) - β.1 h • H) =
          A (h : LC) - (h : LC) + β.1 h • H := by module
      _ = 0 := hz

set_option backward.isDefEq.respectTransparency false in
/-- A compact imaginary root reflection is realized simultaneously on every ambient
coroot by one element of the original covering compact identity component.

Blueprint: unitary_shimura.compact_imaginary_root_reflections
-/
theorem exists_preimageIdentity_conjugates_coroots_of_compact_root_reflection
    (hComp : ∀ z ∈ rootSpace (complexifiedLieSubalgebra b) (β.1 : _ → ℂ),
      complexificationLieEquiv ϑ z = z) :
    let bC := complexifiedLieSubalgebra b
    let P := IsKilling.rootSystem bC
    ∃ k : C.preimage (cartanFixedSubgroup θ),
      k ∈ connectedComponent (1 : C.preimage (cartanFixedSubgroup θ)) ∧
      ∀ γ : bC.root,
        complexificationLieEquiv (LieGroups.lieAdjointEquiv (I := 𝓘(ℝ, E)) (k : G))
            ((P.coroot γ : bC) : ℂ ⊗[ℝ] GroupLieAlgebra 𝓘(ℝ, E) G) =
          ((P.coroot (P.reflectionPerm β γ) : bC) :
            ℂ ⊗[ℝ] GroupLieAlgebra 𝓘(ℝ, E) G) := by
  intro bC P
  obtain ⟨k, hk, hAd⟩ := exists_preimageIdentity_adjoint_eq_compact_root_reflection
    C hC θ hs hi ρ hρ hρi hθ ϑ hϑ b β hComp
  refine ⟨k, hk, fun γ ↦ ?_⟩
  rw [hAd (P.coroot γ)]
  have h : P.coroot (P.reflectionPerm β γ) = P.coroot γ - P.pairing β γ • P.coroot β := by
    rw [P.coroot_reflectionPerm, P.coreflection_apply_coroot]
  exact (congrArg (Subtype.val : complexifiedLieSubalgebra b →
    ℂ ⊗[ℝ] GroupLieAlgebra 𝓘(ℝ, E) G) h).symm

end

end Langlands.RealCoveringGroups
