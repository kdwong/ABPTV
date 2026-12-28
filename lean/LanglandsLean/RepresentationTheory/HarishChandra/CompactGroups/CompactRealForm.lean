import LanglandsLean.RepresentationTheory.HarishChandra.RealForms.ComplexifiedGroupAdjoint
import LanglandsLean.RepresentationTheory.HarishChandra.RationalRepresentations.RationalRestriction
import LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.FiniteSmoothSubrepresentation
import LanglandsLean.RepresentationTheory.HarishChandra.CompactGroups.FiniteSubrepresentationDifferential

/-! # Rational actions and a compact real form

The coordinate ring restricts to the smooth representative functions on
the compact group. All assertions here use the full compact group, including
its connected components and any finite central covering kernel.
-/

noncomputable section

open scoped Manifold ContDiff
open Representation

namespace Langlands.RealCoveringGroups

variable {E H C K V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [Group C] [TopologicalSpace C] [ChartedSpace H C] [CompactSpace C]
  [Group K] {G : ComplexAffineGroup K} {r : C →* K}
  [AddCommGroup V] [Module ℂ V]

/-- A compact real form specified by its coordinate ring. A smooth function
is representative if the span of its right translates is finite dimensional.

Blueprint: unitary_shimura.harish_chandra_modules
-/
structure IsCompactRealForm (I : ModelWithCorners ℝ E H) (G : ComplexAffineGroup K)
    (r : C →* K) [CompactSpace C] : Prop where
  injective : Function.Injective r
  dense : G.Dense r
  smooth (a : G.Coord) : ContMDiff I 𝓘(ℝ, ℂ) ∞ (fun c ↦ G.point (r c) a)
  representative (f : C → ℂ) :
    ContMDiff I 𝓘(ℝ, ℂ) ∞ f →
    Module.Finite ℂ (Submodule.span ℂ (Set.range fun c x ↦ f (x*c))) →
    ∃ a : G.Coord, ∀ c, G.point (r c) a = f c

namespace IsCompactRealForm

variable (h : IsCompactRealForm I G r)
include h

attribute [local instance] complexModuleReal complexModuleScalarTower

set_option backward.isDefEq.respectTransparency false in
/-- Every smooth locally finite action of the compact form admits a unique
rational extension, without a choice of topology on the ambient module.

Blueprint: unitary_shimura.harish_chandra_modules
-/
theorem existsUnique_rational_extension {ρ : Representation ℂ C V}
    (hρ : IsSmoothLocallyFinite (I := I) ρ) :
    ∃! π : Representation ℂ K V, G.IsRational π ∧ π.comp r = ρ := by
  apply h.dense.existsUnique_extension
  intro v
  obtain ⟨S, hv, hS, hs⟩ := hρ v
  refine ⟨S, hv, hS, fun w l ↦ ?_⟩
  apply h.representative _ (contMDiff_linearMap_finite_orbit hS S.toRepresentation hs l w)
  let F : S.toSubmodule →ₗ[ℂ] (C → ℂ) :=
    LinearMap.pi (fun c ↦ l.comp (S.toRepresentation c))
  have le : Submodule.span ℂ
      (Set.range (fun c x ↦ l (S.toRepresentation (x*c) w))) ≤ LinearMap.range F := by
    apply Submodule.span_le.mpr
    rintro _ ⟨c, rfl⟩
    refine ⟨S.toRepresentation c w, ?_⟩
    funext x
    change l (S.toRepresentation x (S.toRepresentation c w)) = l (S.toRepresentation (x*c) w)
    rw [map_mul, Module.End.mul_apply]
  exact Module.Finite.of_injective (Submodule.inclusion le) (Submodule.inclusion_injective le)

private theorem smooth_coefficients {ρ : Representation ℂ K V} (hρ : G.IsRational ρ)
    (v : V) (l : V →ₗ[ℂ] ℂ) : ContMDiff I 𝓘(ℝ, ℂ) ∞ (fun c ↦ l (ρ (r c) v)) := by
  obtain ⟨a, ha⟩ := hρ.2 v l
  exact (show (fun c ↦ G.point (r c) a) = (fun c ↦ l (ρ (r c) v)) from
    funext fun c ↦ ha (r c)) ▸ h.smooth a

set_option backward.isDefEq.respectTransparency false in
/-- A rational action restricts to a smooth locally finite action.

Blueprint: unitary_shimura.harish_chandra_modules
-/
theorem smooth_restriction {ρ : Representation ℂ K V} (hρ : G.IsRational ρ) :
    IsSmoothLocallyFinite (I := I) (ρ.comp r) := by
  intro v
  obtain ⟨S, hv, hS⟩ := hρ.1 v
  let T : Subrepresentation (ρ.comp r) := ⟨S.toSubmodule, fun c ↦ S.apply_mem_toSubmodule (r c)⟩
  let hT : Module.Finite ℂ T.toSubmodule := hS
  refine ⟨T, hv, hT, ?_⟩
  let b := Module.finBasis ℂ T.toSubmodule
  apply (isSmoothFiniteRepresentation_iff_contMDiff hT T.toRepresentation b.equivFun).mpr
  intro w
  apply contMDiff_pi_space.mpr
  intro i
  obtain ⟨l, hl⟩ := (b.coord i).exists_extend
  have he : (fun c ↦ l (ρ (r c) (w : V))) =
      (fun c ↦ b.equivFun (T.toRepresentation c w) i) := by
    funext c
    exact DFunLike.congr_fun hl (T.toRepresentation c w)
  exact he ▸ h.smooth_coefficients hρ w l

set_option backward.isDefEq.respectTransparency false in
/-- The multiplicity condition may be checked on either form of the group.

Blueprint: unitary_shimura.harish_chandra_modules
-/
theorem admissible_iff {ρ : Representation ℂ K V} (hρ : G.IsRational ρ) :
    IsAdmissible (I := I) (ρ.comp r) ↔
      G.FiniteMultiplicities ρ := by
  constructor
  · intro ha U _ _ hU τ hτ hi
    have hs : IsSmoothFiniteRepresentation (I := I) hU (τ.comp r) := by
      let b := Module.finBasis ℂ U
      apply (isSmoothFiniteRepresentation_iff_contMDiff hU (τ.comp r) b.equivFun).mpr
      exact fun w ↦ contMDiff_pi_space.mpr fun i ↦ h.smooth_coefficients hτ w (b.coord i)
    have : Module.Finite ℂ (IntertwiningMap (τ.comp r) (ρ.comp r)) :=
      ha (FDRep.of (τ.comp r)) hs ((h.dense.irreducible_iff hτ).mpr hi)
    exact Module.Finite.of_surjective (h.dense.intertwiningEquiv hρ hτ).toLinearMap
      (h.dense.intertwiningEquiv hρ hτ).surjective
  · intro ha τ hs hi
    have hl : IsSmoothLocallyFinite (I := I) τ.ρ := by
      intro v
      let S : Subrepresentation τ.ρ := ⊤
      refine ⟨S, trivial, inferInstance, ?_⟩
      exact isSmoothFiniteRepresentation_of_injective_intertwining inferInstance inferInstance
        τ.ρ S.toRepresentation hs S.toSubmodule.subtype S.toSubmodule.subtype_injective
        (fun _ _ ↦ rfl)
    obtain ⟨π, ⟨hπ, he⟩, _⟩ := h.existsUnique_rational_extension hl
    have irr : IsIrreducible π := (h.dense.irreducible_iff hπ).mp (he.symm ▸ hi)
    have := ha τ π hπ irr
    rw [← he]
    exact Module.Finite.of_injective (h.dense.intertwiningEquiv hρ hπ).toLinearMap
      (h.dense.intertwiningEquiv hρ hπ).injective

end IsCompactRealForm

end Langlands.RealCoveringGroups

namespace Langlands.RealCoveringGroups

section Complexification

open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

variable {EC HC C V : Type*} [NormedAddCommGroup EC] [NormedSpace ℝ EC]
  [TopologicalSpace HC] {IC : ModelWithCorners ℝ EC HC}
  [Group C] [TopologicalSpace C] [ChartedSpace HC C]
  [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]

set_option backward.isDefEq.respectTransparency false in
private theorem orbit_coefficient_derivative
    (hV : Module.Finite ℂ V) (τ : Representation ℂ C V)
    (hs : IsSmoothFiniteRepresentation (I := IC) hV τ)
    (v : V) (l : V →ₗ[ℂ] ℂ) (X : GroupLieAlgebra IC C) :
    l (finiteOrbitDerivative (I := IC) hV τ v X) =
      mfderiv IC 𝓘(ℝ, ℂ) (fun c ↦ l (τ c v)) 1 X := by
  let := hV
  let F := Fin (Module.finrank ℂ V) → ℂ
  let e : V ≃ₗ[ℂ] F := (Module.finBasis ℂ V).equivFun
  let J : F →L[ℝ] ℂ := ((l.comp e.symm.toLinearMap).restrictScalars ℝ).toContinuousLinearMap
  have hj (w : V) : J (e w) = l w := congrArg l (e.symm_apply_apply w)
  have h := (isSmoothFiniteRepresentation_iff_contMDiff hV τ e).mp hs v
  have he : J ∘ (fun c ↦ e (τ c v)) = fun c ↦ l (τ c v) := funext fun _ ↦ hj _
  have hchain := mfderiv_comp (1 : C) J.hasFDerivAt.hasMFDerivAt.mdifferentiableAt
    (h.mdifferentiableAt (x := (1 : C)) (by simp))
  have hJ : mfderiv 𝓘(ℝ, F) 𝓘(ℝ, ℂ) J (e (τ 1 v)) = J :=
    J.hasFDerivAt.hasMFDerivAt.mfderiv
  rw [he, hJ] at hchain
  rw [← hj, finiteOrbitDerivative_map hV τ e hs]
  exact (congrArg (fun D : GroupLieAlgebra IC C →L[ℝ] ℂ ↦ D X) hchain).symm

variable {EG HG G : Type*}
  [NormedAddCommGroup EG] [NormedSpace ℝ EG] [CompleteSpace EG]
  [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G]
  [CompactSpace C]

local instance : LieRing (GroupLieAlgebra IG G) := by infer_instance
local instance : LieAlgebra ℝ (GroupLieAlgebra IG G) := by infer_instance

/-- An algebraic Harish-Chandra pair for a real group with a specified
compact real form. The compact homomorphism has finite kernel. The inclusion
in the complex group is injective, even on that kernel.

Blueprint: unitary_shimura.harish_chandra_modules
-/
structure ComplexifiedPair (i : C →* G) where
  K : Type
  [group : Group K]
  pair : HarishChandraPair K (ℂ ⊗[ℝ] GroupLieAlgebra IG G)
  r : C →* K
  compact : IsCompactRealForm IC pair.group r
  lie : (ℂ ⊗[ℝ] GroupLieAlgebra IC C) ≃ₗ[ℂ] pair.group.Lie
  smooth_map : ContMDiff IC IG ∞ i
  finite_kernel : Finite i.ker
  adjoint (c : C) (X : ℂ ⊗[ℝ] GroupLieAlgebra IG G) :
    pair.adjoint (r c) X = complexifiedGroupAdjoint (I := IG) i c X
  embedding (Y : GroupLieAlgebra IC C) :
    pair.embedding (lie (1 ⊗ₜ[ℝ] Y)) = 1 ⊗ₜ[ℝ] (mfderiv IC IG i 1 Y)
  tangent (Y : GroupLieAlgebra IC C) (a : pair.group.Coord) :
    pair.group.tangent (lie (1 ⊗ₜ[ℝ] Y)) a =
      mfderiv IC 𝓘(ℝ, ℂ) (fun c ↦ pair.group.point (r c) a) 1 Y

attribute [instance] ComplexifiedPair.group

namespace ComplexifiedPair

variable {i : C →* G} (A : ComplexifiedPair (IC := IC) (IG := IG) i)
  {π : Representation ℂ A.K V}
  {σ : (ℂ ⊗[ℝ] GroupLieAlgebra IG G) →ₗ⁅ℂ⁆ Module.End ℂ V}

variable {U : Type*} [AddCommGroup U] [Module ℂ U] [Module ℝ U] [IsScalarTower ℝ ℂ U]
  {μ : Representation ℂ C U}

set_option backward.isDefEq.respectTransparency false in
omit [Module ℝ V] [IsScalarTower ℝ ℂ V] in
private theorem coefficient
    (hU : Module.Finite ℂ U) (hs : IsSmoothFiniteRepresentation (I := IC) hU μ)
    (f : μ.IntertwiningMap (π.comp A.r)) (u : U) (l : V →ₗ[ℂ] ℂ) (Y : GroupLieAlgebra IC C)
    (a : A.pair.group.Coord) (ha : ∀ k, A.pair.group.point k a = l (π k (f u))) :
    A.pair.group.tangent (A.lie (1 ⊗ₜ[ℝ] Y)) a =
      l (f (finiteOrbitDerivative (I := IC) hU μ u Y)) := by
  rw [A.tangent]
  have he : (fun c ↦ A.pair.group.point (A.r c) a) =
      fun c ↦ (l.comp f.toLinearMap) (μ c u) := by
    funext c
    exact (ha (A.r c)).trans (congrArg l (f.isIntertwining _ _ c u).symm)
  rw [he]
  exact (orbit_coefficient_derivative hU μ hs u (l.comp f.toLinearMap) Y).symm

private def evaluateTangent {K : Type*} [Group K] (A : ComplexAffineGroup K) (a : A.Coord) : A.Lie →ₗ[ℂ] ℂ where
  toFun Y := A.tangent Y a
  map_add' X Y := map_add (Coalgebra.counit (R := ℂ)) (X.val a) (Y.val a)
  map_smul' z X := map_smul (Coalgebra.counit (R := ℂ)) z (X.val a)

set_option backward.isDefEq.respectTransparency false in
omit [Module ℝ V] [IsScalarTower ℝ ℂ V] in
/-- An intertwiner from a finite compact type intertwines its differential
with the algebraic infinitesimal action.

Blueprint: unitary_shimura.harish_chandra_modules
-/
theorem finite_derivative (h : IsGKModule A.pair π σ)
    (hU : Module.Finite ℂ U) (hs : IsSmoothFiniteRepresentation (I := IC) hU μ)
    (f : μ.IntertwiningMap (π.comp A.r)) (u : U) (Y : GroupLieAlgebra IC C) :
    f (finiteOrbitDerivative (I := IC) hU μ u Y) =
      σ (1 ⊗ₜ[ℝ] (mfderiv IC IG i 1 Y)) (f u) := by
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
  intro l
  obtain ⟨a, ha, hd⟩ := h.2.2 (A.lie (1 ⊗ₜ[ℝ] Y)) (f u) l
  rw [A.embedding] at hd
  rw [map_sub]
  exact sub_eq_zero.mpr ((A.coefficient hU hs f u l Y a ha).symm.trans hd)

set_option backward.isDefEq.respectTransparency false in
/-- An action on compact-finite vectors extends rationally. It suffices to
check covariance on the compact form and the differential on the finite
compact subspaces. No finite generation hypothesis is required.

Blueprint: unitary_shimura.harish_chandra_modules
-/
theorem existsUnique_action {ρ : Representation ℂ C V}
    (hs : IsSmoothLocallyFinite (I := IC) ρ)
    (hc : ∀ c X v, ρ c (σ X v) = σ (complexifiedGroupAdjoint (I := IG) i c X) (ρ c v))
    (hd : ∀ (S : Subrepresentation ρ) (hS : Module.Finite ℂ S.toSubmodule),
      IsSmoothFiniteRepresentation (I := IC) hS S.toRepresentation →
        ∀ (v : S.toSubmodule) (Y : GroupLieAlgebra IC C),
          S.toSubmodule.subtype (finiteOrbitDerivative (I := IC) hS S.toRepresentation v Y) =
            σ (1 ⊗ₜ[ℝ] (mfderiv IC IG i 1 Y)) (v : V)) :
    ∃! π : Representation ℂ A.K V, IsGKModule A.pair π σ ∧ π.comp A.r = ρ := by
  obtain ⟨π, ⟨hπ, rfl⟩, hu⟩ := A.compact.existsUnique_rational_extension hs
  refine ⟨π, ⟨⟨hπ, ?_, ?_⟩, rfl⟩, fun τ hτ ↦ hu τ ⟨hτ.1.1, hτ.2⟩⟩
  · apply A.compact.dense.covariant hπ A.pair.rational σ.toLinearMap
    intro c X v
    rw [A.adjoint]
    exact hc c X v
  · intro Y v l
    obtain ⟨a, ha⟩ := hπ.2 v l
    refine ⟨a, ha, ?_⟩
    obtain ⟨S, hv, hS, hs⟩ := hs v
    have hs : IsSmoothFiniteRepresentation (I := IC) hS S.toRepresentation :=
      smoothFiniteRepresentation_change_realScalars hS S.toRepresentation hs
    let j : S.toRepresentation.IntertwiningMap (π.comp A.r) :=
      ⟨S.toSubmodule.subtype, fun _ ↦ rfl⟩
    have he (Z : GroupLieAlgebra IC C) :
        evaluateTangent A.pair.group a (A.lie (1 ⊗ₜ[ℝ] Z)) =
          l (σ (A.pair.embedding (A.lie (1 ⊗ₜ[ℝ] Z))) v) := by
      rw [A.embedding]
      exact (A.coefficient hS hs j ⟨v, hv⟩ l Z a ha).trans
        (congrArg l (hd S hS hs ⟨v, hv⟩ Z))
    change evaluateTangent A.pair.group a Y = _
    obtain ⟨Z, rfl⟩ := A.lie.surjective Y
    induction Z using TensorProduct.induction_on with
    | zero => simp
    | tmul z X =>
      rw [TensorProduct.tmul_eq_smul_one_tmul]
      simp only [map_smul, LinearMap.smul_apply, he]
    | add X Y hX hY => simp only [map_add, LinearMap.add_apply, hX, hY]

end ComplexifiedPair

end Complexification

end Langlands.RealCoveringGroups
