import LanglandsLean.RepresentationTheory.RealCoveringGroups.OriginalLeviCoverIntersections
import LanglandsLean.RepresentationTheory.RealCoveringGroups.Notation
import LanglandsLean.RepresentationTheory.RealCoveringGroups.QuotientRepresentationIrreducibility
import LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizedPrincipalSeries
import LanglandsLean.RepresentationTheory.RealCoveringGroups.NormalizedPrincipalSeriesInducingEquiv
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactRotationLevelRestriction

/-! # Restriction of the finite inducing representation to the Levi cover -/

noncomputable section

open scoped ContDiff Manifold TensorProduct

namespace Langlands.RealCoveringGroups

set_option backward.isDefEq.respectTransparency false in
/-- Restriction to the Levi compact subgroup preserves genuineness and
preserves irreducibility on the compact inducing subgroup when it is
contained in the Levi.

Blueprint: unitary_shimura.imaginary_parameter_group_centralizer
-/
theorem genuine_and_inducing_irreducible_of_levi_restriction
    {G E V : Type*} [Group G] [Group E] [AddCommGroup V] [Module ℂ V]
    (C : RealCoveringGroup.AlgebraicDoubleCover G E) (B K L : Subgroup G)
    (hM : B ⊓ K ≤ L)
    (μ : Representation ℂ (C.preimage K) V)
    (hg : (preimageCover C K).IsGenuine μ)
    (hμ : Representation.IsIrreducible (μ.comp ((C.preimage B).comap (C.preimage K).subtype).subtype)) :
    let Q := preimageCover C L
    let BJ := B.subgroupOf L
    let KJ := K.subgroupOf L
    let iK : Q.preimage KJ →* C.preimage K :=
      (C.preimage L).subtype.subgroupComap (C.preimage K)
    let μJ := μ.comp iK
    (preimageCover Q KJ).IsGenuine μJ ∧ Representation.IsIrreducible μJ ∧
      Representation.IsIrreducible (μJ.comp ((Q.preimage BJ).comap (Q.preimage KJ).subtype).subtype) := by
  intro Q BJ KJ iK μJ
  let M := (C.preimage B).comap (C.preimage K).subtype
  let MJ := (Q.preimage BJ).comap (Q.preimage KJ).subtype
  let q : MJ →* M := (iK.comp MJ.subtype).codRestrict M (fun x ↦ x.property)
  have hq : Function.Surjective q := by
    intro x
    have hx : C.proj ((x : C.preimage K) : E) ∈ L := hM ⟨x.property, x.val.property⟩
    exact ⟨⟨⟨⟨x.val.val, hx⟩, x.val.property⟩, x.property⟩, rfl⟩
  constructor
  · intro v
    have hz : iK (preimageCover Q KJ).z = (preimageCover C K).z := Subtype.ext rfl
    change μ (iK (preimageCover Q KJ).z) v = -v
    rw [hz]
    exact hg v
  · have hJ : Representation.IsIrreducible (μJ.comp MJ.subtype) := by
      change Representation.IsIrreducible ((μ.comp M.subtype).comp q)
      exact (irreducible_comp_surjective_iff q hq _).mpr hμ
    let := hJ
    let restrict (S : Subrepresentation μJ) : Subrepresentation (μJ.comp MJ.subtype) :=
      { toSubmodule := S.toSubmodule
        apply_mem_toSubmodule := fun g _ hv ↦ S.apply_mem_toSubmodule (MJ.subtype g) hv }
    have hbot : (⊥ : Subrepresentation μJ) ≠ ⊤ := by
      intro h
      apply (bot_ne_top : (⊥ : Subrepresentation (μJ.comp MJ.subtype)) ≠ ⊤)
      exact congrArg restrict h
    let : Nontrivial (Subrepresentation μJ) := ⟨⊥, ⊤, hbot⟩
    refine ⟨⟨fun S ↦ ?_⟩, hJ⟩
    rcases eq_bot_or_eq_top (restrict S) with h | h
    · left
      apply Subrepresentation.toSubmodule_injective
      exact congrArg (fun T : Subrepresentation (μJ.comp MJ.subtype) ↦ T.toSubmodule) h
    · right
      apply Subrepresentation.toSubmodule_injective
      exact congrArg (fun T : Subrepresentation (μJ.comp MJ.subtype) ↦ T.toSubmodule) h

set_option backward.isDefEq.respectTransparency false in
/-- The original restriction of the ambient compact type gives the Levi
compact type and its irreducible restriction to the actual Borel and
compact intersection. The smoothness, level bound, and half-turn
spectral exclusion refer to the same restricted rotations.

Blueprint: unitary_shimura.imaginary_parameter_group_centralizer
-/
theorem levi_restrictedCompactType_data
    {F HF F' HF' G E V A A' : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace HF]
    [NormedAddCommGroup F'] [NormedSpace ℝ F'] [TopologicalSpace HF']
    (I : ModelWithCorners ℝ F HF) (I' : ModelWithCorners ℝ F' HF')
    [Group G] [Group E] [TopologicalSpace E]
    [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]
    (hV : Module.Finite ℂ V)
    (C : RealCoveringGroup.AlgebraicDoubleCover G E) (B K L : Subgroup G)
    (hM : B ⊓ K ≤ L)
    [ChartedSpace HF (C.preimage K)]
    [ChartedSpace HF' ((preimageCover C L).preimage (K.subgroupOf L))]
    (hi : ContMDiff I' I ∞
      (fun x : (preimageCover C L).preimage (K.subgroupOf L) ↦
        ((C.preimage L).subtype.subgroupComap (C.preimage K)) x))
    (μ : Representation ℂ (C.preimage K) V)
    (hμ : IsSmoothFiniteRepresentation (I := I) hV μ)
    (hg : (preimageCover C K).IsGenuine μ)
    (hμirr : Representation.IsIrreducible
      (μ.comp ((C.preimage B).comap (C.preimage K).subtype).subtype))
    (ξ : A → ℝ → C.preimage K)
    (γ : A' → ℝ → (preimageCover C L).preimage (K.subgroupOf L))
    (r : A' → A)
    (hξ : ∀ a, ContMDiff 𝓘(ℝ, ℝ) I ∞ (ξ a))
    (hγ : ∀ a, ContMDiff 𝓘(ℝ, ℝ) I' ∞ (γ a))
    (hξ₀ : ∀ a, ξ a 0 = 1) (hγ₀ : ∀ a, γ a 0 = 1)
    (hmatch : ∀ a t,
      ((C.preimage L).subtype.subgroupComap (C.preimage K)) (γ a t) = ξ (r a) t)
    (hlevel : HasRepresentationLevelAtMost hV μ hμ
      (fun a ↦ rootCompactGenerator (I := I) (ξ a) (hξ₀ a)) (1 / 2))
    (hend : ∀ a, ¬ Module.End.HasEigenvalue (μ (ξ a Real.pi)) (-1)) :
    let Q := preimageCover C L
    let BJ := Q.preimage (B.subgroupOf L)
    let KJ := Q.preimage (K.subgroupOf L)
    let iK : KJ →* C.preimage K := (C.preimage L).subtype.subgroupComap (C.preimage K)
    let μJ := μ.comp iK
    let iM : ↥(BJ ⊓ KJ) →* KJ := Subgroup.inclusion inf_le_right
    ∃ hμJ : IsSmoothFiniteRepresentation (I := I') hV μJ,
      (preimageCover Q (K.subgroupOf L)).IsGenuine μJ ∧
      Representation.IsIrreducible μJ ∧ Representation.IsIrreducible (μJ.comp iM) ∧
      HasRepresentationLevelAtMost hV μJ hμJ
        (fun a ↦ rootCompactGenerator (I := I') (γ a) (hγ₀ a)) (1 / 2) ∧
      (∀ a, ¬ Module.End.HasEigenvalue (μJ (γ a Real.pi)) (-1)) := by
  intro Q BJ KJ iK μJ iM
  obtain ⟨hgen, hirr, hCartan⟩ :=
    genuine_and_inducing_irreducible_of_levi_restriction C B K L hM μ hg hμirr
  let N := BJ.comap KJ.subtype
  let e : ↥(BJ ⊓ KJ) →* N := iM.codRestrict N (fun x ↦ x.property.1)
  have he : Function.Surjective e := by
    intro x
    exact ⟨⟨x.val.val, x.property, x.val.property⟩, rfl⟩
  have hMirr : Representation.IsIrreducible (μJ.comp iM) :=
    (irreducible_comp_surjective_iff e he (μJ.comp N.subtype)).mpr hCartan
  refine ⟨hμ.comp iK hi, hgen, hirr, hMirr,
    hasRepresentationLevelAtMost_comp_of_restricted_rotations hV μ hμ iK hi r ξ γ
      hξ hγ hξ₀ hγ₀ hmatch (1 / 2) hlevel, ?_⟩
  intro a
  change ¬ Module.End.HasEigenvalue
    (μ (((C.preimage L).subtype.subgroupComap (C.preimage K)) (γ a Real.pi))) (-1)
  rw [hmatch]
  exact hend (r a)

/-- The finite projection and the split logarithm inherit the compact
compatibility of the original inducing data after restriction.

Blueprint: unitary_shimura.imaginary_parameter_group_centralizer
-/
theorem levi_inducingData_compact_compatibility
    {G E A V : Type*} [Group G] [Group E] [AddCommGroup A] [AddCommGroup V] [Module ℂ V]
    (C : RealCoveringGroup.AlgebraicDoubleCover G E) (B K L M : Subgroup G)
    (hML : M ≤ L)
    (m : C.preimage B →* C.preimage M)
    (logA : C.preimage B →* Multiplicative A)
    (δ : Representation ℂ (C.preimage M) V) (μ : Representation ℂ (C.preimage K) V)
    (hlog : logA.comp ((C.preimage K).subtype.subgroupComap (C.preimage B)) = 1)
    (hres : δ.comp (m.comp ((C.preimage K).subtype.subgroupComap (C.preimage B))) =
      μ.comp ((C.preimage B).comap (C.preimage K).subtype).subtype) :
    let Q := preimageCover C L
    let BJ := B.subgroupOf L
    let KJ := K.subgroupOf L
    let MJ := M.subgroupOf L
    let qB : Q.preimage BJ →* C.preimage B :=
      (C.preimage L).subtype.subgroupComap (C.preimage B)
    let qK : Q.preimage KJ →* C.preimage K :=
      (C.preimage L).subtype.subgroupComap (C.preimage K)
    let qM : Q.preimage MJ ≃* C.preimage M :=
      Subgroup.subgroupOfEquivOfLe (show C.preimage M ≤ C.preimage L from fun _ hx ↦ hML hx)
    let mJ := qM.symm.toMonoidHom.comp (m.comp qB)
    let logJ := logA.comp qB
    let δJ := δ.comp qM.toMonoidHom
    let μJ := μ.comp qK
    logJ.comp ((Q.preimage KJ).subtype.subgroupComap (Q.preimage BJ)) = 1 ∧
      δJ.comp (mJ.comp ((Q.preimage KJ).subtype.subgroupComap (Q.preimage BJ))) =
        μJ.comp ((Q.preimage BJ).comap (Q.preimage KJ).subtype).subtype := by
  intro Q BJ KJ MJ qB qK qM mJ logJ δJ μJ
  let M₀ := (C.preimage B).comap (C.preimage K).subtype
  let J₀ := (Q.preimage BJ).comap (Q.preimage KJ).subtype
  let u : J₀ →* M₀ := (qK.comp J₀.subtype).codRestrict M₀ (fun x ↦ x.property)
  constructor
  · ext x
    exact DFunLike.congr_fun hlog (u x)
  · ext x v
    change δ (qM (qM.symm (m (qB
      (((Q.preimage KJ).subtype.subgroupComap (Q.preimage BJ)) x))))) v = μ (qK x.val) v
    rw [qM.apply_symm_apply]
    exact DFunLike.congr_fun (DFunLike.congr_fun hres (u x)) v

/-- Rewriting the finite inducing projection through the canonical finite
Cartan isomorphism gives exactly the restricted normalized action. The
positive roots and parameter are written in common Cartan coordinates.

Blueprint: unitary_shimura.imaginary_parameter_group_centralizer
-/
theorem normalizedInducingRepresentation_restrict_via_finiteCartan
    {B D M N A V : Type*} [Group B] [Group D] [Group M] [Group N]
    [AddCommGroup A] [Module ℝ A] [AddCommGroup V] [Module ℂ V]
    (qB : D →* B) (qM : N ≃* M)
    (m : B →* M) (logA : B →* Multiplicative A) (δ : Representation ℂ M V)
    (roots : Finset (A →ₗ[ℝ] ℝ)) (ν : A →ₗ[ℝ] ℂ) :
    normalizedInducingRepresentation (qM.symm.toMonoidHom.comp (m.comp qB))
      (logA.comp qB) (δ.comp qM.toMonoidHom) roots ν =
    normalizedInducingRepresentation (m.comp qB) (logA.comp qB) δ roots ν := by
  ext x v
  simp only [normalizedInducingRepresentation, MonoidHom.coe_mk, OneHom.coe_mk,
    MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.apply_symm_apply]

attribute [local instance 100] LieRing.ofAssociativeRing

local instance : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

set_option backward.isDefEq.respectTransparency false in
/-- The identification of the restricted finite inducing type gives a
joint equivalence of the corresponding principal series which is the
identity on the values of equivariant functions.

Blueprint: unitary_shimura.imaginary_parameter_group_centralizer
-/
theorem exists_equiv_principalSeries_restrict_via_finiteCartan
    {E G B M N A V : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [Group B] [Group M] [Group N] [AddCommGroup A] [Module ℝ A]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V]
    [IsScalarTower ℝ ℂ V] [Module.Finite ℂ V]
    (D K : Subgroup G) (qB : D →* B) (qM : N ≃* M)
    (m : B →* M) (logA : B →* Multiplicative A) (δ : Representation ℂ M V)
    (roots : Finset (A →ₗ[ℝ] ℝ)) (ν : A →ₗ[ℝ] ℂ) :
    let mJ := qM.symm.toMonoidHom.comp (m.comp qB)
    let logJ := logA.comp qB
    let δJ := δ.comp qM.toMonoidHom
    let I := 𝓘(ℝ, E)
    let P := normalizedPrincipalSeries I D K mJ logJ δJ roots ν
    let Q := normalizedPrincipalSeries I D K (m.comp qB) logJ δ roots ν
    ∃ T : Representation.Equiv P.toRepresentation Q.toRepresentation,
      (∀ f g, (T f).val.val g = f.val.val g) ∧
      ∀ (X : ℂ ⊗[ℝ] GroupLieAlgebra I G) f,
        T (normalizedPrincipalSeriesLieAction I D K mJ logJ δJ roots ν X f) =
          normalizedPrincipalSeriesLieAction I D K (m.comp qB) logJ δ roots ν X (T f) := by
  intro mJ logJ δJ I P Q
  let σ := normalizedInducingRepresentation mJ logJ δJ roots ν
  let τ := normalizedInducingRepresentation (m.comp qB) logJ δ roots ν
  have h : σ = τ :=
    normalizedInducingRepresentation_restrict_via_finiteCartan qB qM m logA δ roots ν
  let e : Representation.Equiv σ τ :=
    .mk (LinearEquiv.refl ℂ V) (fun b ↦ by
      rw [h]
      rfl)
  exact exists_equiv_differentiatedInduction_of_inducing_equiv I K.subtype D.subtype e

end Langlands.RealCoveringGroups
