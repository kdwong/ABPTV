import LanglandsLean.RepresentationTheory.HarishChandra.KTypes.SemisimpleMultiplicity
import LanglandsLean.RepresentationTheory.HarishChandra.RationalRepresentations.RationalRestriction

/-! # Algebraic subquotients of modules for a Harish-Chandra pair -/

namespace Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Let the graph of a subquotient be stable under the Lie algebra and a
Zariski dense subgroup. The differential and covariance identities descend
to the rational quotient action. A scalar coefficient on the quotient is
computed by extending a linear functional from the numerator.

Blueprint: unitary_shimura.harish_chandra_modules
-/
theorem IsGKModule.of_subquotient
    {K C g V S Q : Type*} [Group K] [Group C] [LieRing g] [LieAlgebra ℂ g]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup S] [Module ℂ S]
    [AddCommGroup Q] [Module ℂ Q] {P : HarishChandraPair K g}
    {π : Representation ℂ K V} {ρ : Representation ℂ K Q}
    {d : g →ₗ⁅ℂ⁆ Module.End ℂ V} {δ : g →ₗ⁅ℂ⁆ Module.End ℂ Q}
    (hπ : IsGKModule P π d) (hρ : P.group.IsRational ρ)
    {r : C →* K} (hr : P.group.Dense r)
    (j : S →ₗ[ℂ] V) (hj : Function.Injective j)
    (q : S →ₗ[ℂ] Q) (hq : Function.Surjective q)
    (hK : ∀ c x, ∃ y, π (r c) (j x) = j y ∧ ρ (r c) (q x) = q y)
    (hL : ∀ X x, ∃ y, d X (j x) = j y ∧ δ X (q x) = q y) :
    IsGKModule P ρ δ := by
  obtain ⟨p, hp⟩ := j.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hj)
  have hleft (x : S) : p (j x) = x := DFunLike.congr_fun hp x
  refine ⟨hρ, ?_, ?_⟩
  · apply hr.covariant hρ P.rational δ.toLinearMap
    intro c X v
    obtain ⟨x, rfl⟩ := hq v
    obtain ⟨u, hu, hu'⟩ := hL X x
    obtain ⟨w, hw, hw'⟩ := hK c x
    obtain ⟨a, ha, ha'⟩ := hK c u
    obtain ⟨b, hb, hb'⟩ := hL (P.adjoint (r c) X) w
    have he := hπ.2.1 (r c) X (j x)
    rw [hu, hw, ha, hb] at he
    change ρ (r c) (δ X (q x)) = δ (P.adjoint (r c) X) (ρ (r c) (q x))
    rw [hu', hw', ha', hb', hj he]
  · intro Y v l
    obtain ⟨x, rfl⟩ := hq v
    obtain ⟨a, ha, he⟩ := hπ.2.2 Y (j x) (l.comp (q.comp p))
    refine ⟨a, hr.ext (f := fun k ↦ P.group.point k a) ⟨a, fun _ ↦ rfl⟩
      (hρ.2 (q x) l) (fun c ↦ ?_), ?_⟩
    · obtain ⟨y, hy, hy'⟩ := hK c x
      rw [ha, hy, hy', LinearMap.comp_apply, LinearMap.comp_apply, hleft]
    · obtain ⟨y, hy, hy'⟩ := hL (P.embedding Y) x
      rw [he, hy, hy', LinearMap.comp_apply, LinearMap.comp_apply, hleft]


namespace ComplexAffineGroup

open Representation

variable {K C V Q : Type*} [Group K] [Group C] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup Q] [Module ℂ Q] {G : ComplexAffineGroup K} {r : C →* K}
  {π : Representation ℂ K V} {ρ : Representation ℂ C Q}

theorem FiniteMultiplicities.of_injective {τ : Representation ℂ K Q}
    (h : G.FiniteMultiplicities τ)
    (f : π.IntertwiningMap τ) (hf : Function.Injective f) : G.FiniteMultiplicities π := by
  intro U _ _ _ μ hμ hi
  have := h U μ hμ hi
  exact Module.Finite.of_injective (IntertwiningMap.llcomp μ π τ f)
    fun _ _ H ↦ DFunLike.ext _ _ fun u ↦ hf (DFunLike.congr_fun H u)

/-- Write a finite subrepresentation in any finite-dimensional coordinates. -/
theorem IsRational.in_coordinates (hπ : G.IsRational π) (U : Subrepresentation π)
    [Module.Finite ℂ Q] (e : U.toSubmodule ≃ₗ[ℂ] Q) :
    G.IsRational (e.conjRingEquiv.toMonoidHom.comp U.toRepresentation) := by
  refine ⟨fun x ↦ ⟨⊤, trivial, inferInstance⟩, fun x l ↦ ?_⟩
  obtain ⟨L, hL⟩ := (l.comp e.toLinearMap).exists_extend
  obtain ⟨a, ha⟩ := hπ.2 (e.symm x) L
  exact ⟨a, fun k ↦ (ha k).trans (LinearMap.congr_fun hL (U.toRepresentation k (e.symm x)))⟩

/-- Complete reducibility holds also for rational modules of arbitrary dimension. -/
theorem IsRational.semisimple (hπ : G.IsRational π) (hG : G.IsReductive) :
    IsSemisimpleRepresentation π := by
  apply semisimple_of_subrepresentations
  intro v
  obtain ⟨S, hv, hS⟩ := hπ.1 v
  let e := (Module.finBasis ℂ S.toSubmodule).equivFun
  let τ := e.conjRingEquiv.toMonoidHom.comp S.toRepresentation
  let f : S.toRepresentation.IntertwiningMap τ :=
    ⟨e.toLinearMap, fun k ↦ LinearMap.ext fun x ↦ by
      change e (S.toRepresentation k x) = e (S.toRepresentation k (e.symm (e x)))
      rw [e.symm_apply_apply]⟩
  exact ⟨S, hv, semisimpleCompactAction_of_injective (hG _ τ (hπ.in_coordinates S e)) f e.injective⟩

/-- Semisimplicity persists on restriction to a Zariski dense subgroup.

Blueprint: unitary_shimura.harish_chandra_modules
-/
theorem Dense.semisimple (hr : G.Dense r) (hG : G.IsReductive) (hπ : G.IsRational π) :
    IsSemisimpleRepresentation (π.comp r) :=
  (hr.subrepresentationEquiv hπ).complementedLattice_iff.mpr (hπ.semisimple hG)

set_option backward.isDefEq.respectTransparency false in
/-- A subrepresentation on a dense subgroup inherits a unique rational
action. Composition with its inclusion bounds every multiplicity.

Blueprint: unitary_shimura.harish_chandra_modules
-/
theorem Dense.extension_of_injective (hr : G.Dense r) (hπ : G.IsRational π)
    (ha : G.FiniteMultiplicities π) (f : ρ.IntertwiningMap (π.comp r))
    (hf : Function.Injective f) :
    ∃! τ : Representation ℂ K Q, G.IsRational τ ∧ G.FiniteMultiplicities τ ∧ τ.comp r = ρ := by
  obtain ⟨p, hp⟩ := f.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hf)
  have hleft (x : Q) : p (f x) = x := DFunLike.congr_fun hp x
  have h (x : Q) : ∃ S : Subrepresentation ρ, x ∈ S ∧ Module.Finite ℂ S.toSubmodule ∧
      ∀ (w : S.toSubmodule) (l : S.toSubmodule →ₗ[ℂ] ℂ), ∃ a : G.Coord,
        ∀ c, G.point (r c) a = l (S.toRepresentation c w) := by
    obtain ⟨T, hx, hT⟩ := hπ.1 (f x)
    let S : Subrepresentation ρ :=
      ⟨T.toSubmodule.comap f.toLinearMap, fun c w hw ↦ by
        change f (ρ c w) ∈ T.toSubmodule
        rw [f.isIntertwining ρ (π.comp r) c w]
        exact T.apply_mem_toSubmodule (r c) hw⟩
    let i := (f.toLinearMap.comp S.toSubmodule.subtype).codRestrict T.toSubmodule
      (fun w ↦ w.property)
    have hi : Function.Injective i := fun _ _ he ↦ Subtype.ext (hf (congrArg Subtype.val he))
    refine ⟨S, hx, Module.Finite.of_injective i hi, fun w l ↦ ?_⟩
    obtain ⟨L, hL⟩ := l.exists_extend
    obtain ⟨a, ha'⟩ := hπ.2 (f w) (L.comp p)
    refine ⟨a, fun c ↦ (ha' (r c)).trans ?_⟩
    change L (p ((π.comp r) c (f w))) = _
    rw [← f.isIntertwining, hleft]
    exact DFunLike.congr_fun hL (S.toRepresentation c w)
  obtain ⟨τ, ⟨hτ, he⟩, hu⟩ := hr.existsUnique_extension ρ h
  refine ⟨τ, ⟨hτ, ?_, he⟩, fun σ hσ ↦ hu σ ⟨hσ.1, hσ.2.2⟩⟩
  subst ρ
  exact ha.of_injective (hr.intertwiningEquiv hπ hτ f) hf

end ComplexAffineGroup

section SimpleQuotient

variable {C K g V S Q : Type*} [Group C] [Group K] [LieRing g] [LieAlgebra ℂ g]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup S] [Module ℂ S] [AddCommGroup Q] [Module ℂ Q]
  {P : HarishChandraPair K g} {r : C →* K}
  {π : Representation ℂ K V} {ρ : Representation ℂ C V} {d : g →ₗ⁅ℂ⁆ Module.End ℂ V}

local notation "R" => jointActionAlgebra ρ d
local notation "κ" => jointActionCompactHom ρ d

set_option backward.isDefEq.respectTransparency false in
/-- A simple subquotient of an admissible module, formed using a dense
subgroup and the Lie algebra, has a unique rational Harish-Chandra action.
Complete reducibility splits the quotient as a group representation only.

Blueprint: unitary_shimura.harish_chandra_modules
-/
theorem IsGKModule.simple_subquotient
    (hπ : IsGKModule P π d) (hr : P.group.Dense r) (he : π.comp r = ρ)
    (ha : P.group.FiniteMultiplicities π)
    [Module R S] [IsScalarTower ℂ R S] [Module R Q] [IsScalarTower ℂ R Q]
    [IsSimpleModule R Q]
    (j : S →ₗ[R] V) (hj : Function.Injective j) (q : S →ₗ[R] Q) (hq : Function.Surjective q) :
    ∃! τ : Representation ℂ K Q,
      IsHarishChandraModule P τ (jointActionModuleLieHom ρ d Q) ∧
        τ.comp r = algebraActionRepresentation κ Q := by
  let j' := algebraActionIntertwiner κ j
  let q' := algebraActionIntertwiner κ q
  have hK : Representation.IsSemisimpleRepresentation (algebraActionRepresentation κ V) := by
    rw [algebraActionRepresentation_jointActionCompactHom, ← he]
    exact hr.semisimple P.reductive hπ.1
  obtain ⟨s, hs⟩ := exists_intertwining_lift_of_semisimple
    (semisimpleCompactAction_of_injective hK j' hj) q' hq (Representation.IntertwiningMap.id _)
  have hi : Function.Injective s := Function.LeftInverse.injective (g := q') hs
  have hrest : π.comp r = algebraActionRepresentation κ V :=
    he.trans (algebraActionRepresentation_jointActionCompactHom ρ d).symm
  let f : (algebraActionRepresentation κ Q).IntertwiningMap (π.comp r) :=
    ⟨(j'.comp s).toLinearMap, fun c ↦ by
      rw [hrest]
      exact (j'.comp s).isIntertwining' c⟩
  obtain ⟨τ, ⟨hτ, hm, ht⟩, hu⟩ := hr.extension_of_injective hπ.1 ha f (hj.comp hi)
  refine ⟨τ, ⟨?_, ht⟩, fun τ' h ↦ hu τ' ⟨h.1.1.1, h.1.2.1, h.2⟩⟩
  have hsimple : IsSimpleModule (jointActionAlgebra τ (jointActionModuleLieHom ρ d Q)) Q := by
    apply (hr.simple_iff hτ _).mp
    rw [ht]
    exact isSimpleModule_induced_jointActionAlgebra ρ d inferInstance
  refine (isHarishChandraModule_iff_of_simple P τ _ hsimple).mpr ⟨?_, hm⟩
  apply hπ.of_subquotient hτ hr (j.restrictScalars ℂ) hj (q.restrictScalars ℂ) hq
  · intro k x
    refine ⟨κ k • x, ?_, ?_⟩
    · change (π.comp r) k (j x) = j _
      rw [he]
      exact (j.map_smul (κ k) x).symm
    · change (τ.comp r) k (q x) = q _
      rw [ht]
      exact (q.map_smul (κ k) x).symm
  · intro X x
    let y := jointActionLieHom ρ d X
    exact ⟨y • x, (j.map_smul y x).symm, (q.map_smul y x).symm⟩

end SimpleQuotient

end Langlands.RealCoveringGroups
