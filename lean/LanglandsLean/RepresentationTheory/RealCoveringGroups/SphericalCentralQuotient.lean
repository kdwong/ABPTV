import LanglandsLean.RepresentationTheory.HarishChandra.KTypes.CompactComponentMultiplicity
import LanglandsLean.RepresentationTheory.HarishChandra.LieGroups.OriginalFinitePullbackDifferential
import LanglandsLean.RepresentationTheory.RealCoveringGroups.RankOneCoverFactorization
import LanglandsLean.RepresentationTheory.HarishChandra.KTypes.CompactTypeLevel

/-! # Spherical multiplicities under a central quotient -/

noncomputable section

open Representation
open scoped ContDiff Manifold

namespace Langlands.RealCoveringGroups

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

section Representation

variable {L K V : Type*} [Group L] [Group K] [AddCommGroup V] [Module ℂ V]

/-- An irreducible representation whose entire kernel action is trivial
factors through the surjective homomorphism on its original vector space.

Blueprint: unitary_shimura.metaplectic_determinant_twists
-/
theorem exists_irreducible_descend_of_ker_fixed
    (p : L →* K) (hp : Function.Surjective p) (ρ : Representation ℂ L V)
    [IsIrreducible ρ] (hfix : ∀ z : p.ker, ∀ v, ρ z.val v = v) :
    ∃ σ : Representation ℂ K V, IsIrreducible σ ∧ σ.comp p = ρ := by
  let hker : p.ker ≤ ρ.asGroupHom.ker :=
    fun z hz ↦ Units.ext (LinearMap.ext (hfix ⟨z, hz⟩))
  let σ : Representation ℂ K V :=
    (Units.coeHom _).comp (p.liftOfSurjective hp ⟨ρ.asGroupHom, hker⟩)
  have he : σ.comp p = ρ :=
    congrArg ((Units.coeHom (Module.End ℂ V)).comp)
      (p.liftOfRightInverse_comp (Function.surjInv hp)
        (Function.rightInverse_surjInv hp) ⟨ρ.asGroupHom, hker⟩)
  exact ⟨σ, (irreducible_comp_surjective_iff p hp σ).mp (he.symm ▸ inferInstance), he⟩

/-- An irreducible representation with a nonzero vector fixed by a central
kernel descends through the surjective homomorphism on the same space.

Blueprint: unitary_shimura.spherical_central_quotient
-/
theorem exists_irreducible_descend_of_central_ker_fixed
    (p : L →* K) (hp : Function.Surjective p) (hc : p.ker ≤ Subgroup.center L)
    (ρ : Representation ℂ L V) [IsIrreducible ρ] (v : V) (hv : v ≠ 0)
    (hfix : ∀ z : p.ker, ρ z.val v = v) :
    ∃ σ : Representation ℂ K V, IsIrreducible σ ∧ σ.comp p = ρ := by
  have htriv (z : p.ker) (x : V) : ρ z.val x = x := by
    let S : Subrepresentation ρ :=
      { toSubmodule := LinearMap.ker (ρ z.val - 1)
        apply_mem_toSubmodule := fun g {y} hy ↦ by
          have hy' : ρ z.val y = y := sub_eq_zero.mp hy
          have hcomm : ρ z.val (ρ g y) = ρ g (ρ z.val y) := by
            rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul,
              (hc z.property).comm g]
          exact sub_eq_zero.mpr (hcomm.trans (congrArg (ρ g) hy')) }
    have hne : S ≠ ⊥ := by
      intro h
      exact hv (show v ∈ (⊥ : Subrepresentation ρ) from
        h ▸ (show v ∈ S from sub_eq_zero.mpr (hfix z)))
    have hs : S = ⊤ := (eq_bot_or_eq_top S).resolve_left hne
    exact sub_eq_zero.mp (show x ∈ S from hs.symm ▸ (show x ∈ (⊤ : Subrepresentation ρ) from trivial))
  exact exists_irreducible_descend_of_ker_fixed p hp ρ htriv

end Representation

section Smooth

variable {E H E' H' L K V ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'}
  [Group L] [TopologicalSpace L] [ChartedSpace H L] [LieGroup I ∞ L]
  [Group K] [TopologicalSpace K] [ChartedSpace H' K] [LieGroup I' ∞ K]
  [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]

/-- For a surjective local diffeomorphism, a smooth pulled-back compact
representation descends smoothly. The spectral level is preserved for the
image family of compact generators.

Blueprint: unitary_shimura.spherical_central_quotient
-/
theorem exists_smooth_descend_level_iff_of_localDiffeomorph
    (p : L →* K) (hp : Function.Surjective p) (hd : IsLocalDiffeomorph I I' ∞ p)
    (hV : Module.Finite ℂ V) (σ : Representation ℂ K V)
    (hρ : IsSmoothFiniteRepresentation (I := I) hV (σ.comp p))
    (Z : ι → GroupLieAlgebra I L) (c : ℝ) :
    ∃ hσ : IsSmoothFiniteRepresentation (I := I') hV σ,
      HasRepresentationLevelAtMost hV (σ.comp p) hρ Z c ↔
        HasRepresentationLevelAtMost hV σ hσ
          (fun a ↦ LieGroups.homLieDifferential (I := I) (J := I') p (Z a)) c := by
  let := hV
  let e := (Module.finBasis ℂ V).equivFun
  have hσ : IsSmoothFiniteRepresentation (I := I') hV σ := by
    apply (isSmoothFiniteRepresentation_iff_contMDiff hV σ e).mpr
    intro v
    exact (contMDiff_iff_comp_of_surjective_isLocalDiffeomorph p hp hd _).mpr
      ((isSmoothFiniteRepresentation_iff_contMDiff hV (σ.comp p) e).mp hρ v)
  have he (a : ι) : imaginaryFiniteRepresentationDifferential hV (σ.comp p) hρ (Z a) =
      imaginaryFiniteRepresentationDifferential hV σ hσ
        (LieGroups.homLieDifferential (I := I) (J := I') p (Z a)) := by
    apply LinearMap.ext
    intro v
    rw [imaginaryFiniteRepresentationDifferential_apply,
      imaginaryFiniteRepresentationDifferential_apply]
    exact congrArg (fun D : Module.End ℂ V ↦ Complex.I • D v)
      (finiteRepresentationDifferential_comp_hom I' I hV σ hσ p hd.contMDiff (Z a))
  exact ⟨hσ, by simp only [HasRepresentationLevelAtMost, he]⟩

end Smooth

section Multiplicity

variable {G G' V : Type*} [Group G] [Group G'] [AddCommGroup V] [Module ℂ V]
  (A K : Subgroup G) (A' K' : Subgroup G')

local notation "N" => (K ⊓ Subgroup.normalizer (A : Set G))
local notation "N'" => (K' ⊓ Subgroup.normalizer (A' : Set G'))
local notation "M" => (A ⊓ K)
local notation "M'" => (A' ⊓ K')
local notation "W" => ↥N ⧸ A.subgroupOf N
local notation "W'" => ↥N' ⧸ A'.subgroupOf N'
local notation "iM" => Subgroup.inclusion (inf_le_right : M ≤ K)
local notation "iM'" => Subgroup.inclusion (inf_le_right : M' ≤ K')
local notation "iN" => Subgroup.inclusion (inf_le_left : N ≤ K)
local notation "iN'" => Subgroup.inclusion (inf_le_left : N' ≤ K')
local notation "δ" => Representation.trivial ℂ ↥M ℂ
local notation "δ'" => Representation.trivial ℂ ↥M' ℂ

/-- A surjective comparison of the Cartan intersections identifies the
spherical functionals. If the normalizer comparison induces the stated
Weyl map, this identification intertwines the Weyl actions.

Blueprint: unitary_shimura.spherical_central_quotient
-/
def sphericalCompactMultiplicityEquiv_of_surjectiveCartan
    (p : K →* K') (m : ↥M →* ↥M') (hm : Function.Surjective m)
    (hM : ∀ x : ↥M, p (iM x) = iM' (m x))
    (q : ↥N →* ↥N') (w : W →* W') (hN : ∀ x : ↥N, p (iN x) = iN' (q x))
    (hW : ∀ x : ↥N, w (QuotientGroup.mk x) = QuotientGroup.mk (q x))
    (σ : Representation ℂ K' V) :
    Representation.Equiv
      (compactMultiplicityRepresentation (μ := σ.comp p) (trivial_comp_cartan_inclusion A K))
      ((compactMultiplicityRepresentation (μ := σ) (trivial_comp_cartan_inclusion A' K')).comp w) := by
  let F : CompactMultiplicity A K δ (σ.comp p) ≃ₗ[ℂ] CompactMultiplicity A' K' δ' σ :=
    { toFun := fun f ↦ ⟨f.toLinearMap, fun a ↦ by
        obtain ⟨x, rfl⟩ := hm a
        apply LinearMap.ext
        intro v
        have h := f.isIntertwining _ _ x v
        change f (σ (p (iM x)) v) = f v at h
        rw [hM] at h
        exact h⟩
      invFun := fun f ↦ ⟨f.toLinearMap, fun x ↦ by
        apply LinearMap.ext
        intro v
        change f (σ (p (iM x)) v) = f v
        rw [hM]
        exact f.isIntertwining _ _ (m x) v⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  refine Representation.Equiv.mk F ?_
  intro x
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective x
  ext f v
  change (compactMultiplicityRepresentation (μ := σ.comp p) (trivial_comp_cartan_inclusion A K)
      (QuotientGroup.mk x) f) v =
    (compactMultiplicityRepresentation (μ := σ) (trivial_comp_cartan_inclusion A' K')
      (w (QuotientGroup.mk x)) (F f)) v
  rw [hW, compactMultiplicityRepresentation_apply, compactMultiplicityRepresentation_apply]
  change f (σ (p (iN x⁻¹)) v) = f (σ (iN' (q x)⁻¹) v)
  rw [hN, map_inv]

end Multiplicity

section Descent

variable {G G' V E H E' H' ι : Type*} [Group G] [Group G']
  (A K : Subgroup G) (A' K' : Subgroup G')
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace ↥K] [ChartedSpace H ↥K] [LieGroup I ∞ ↥K]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace ↥K'] [ChartedSpace H' ↥K'] [LieGroup I' ∞ ↥K']
  [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]

local notation "M" => (A ⊓ K)
local notation "M'" => (A' ⊓ K')
local notation "N" => (K ⊓ Subgroup.normalizer (A : Set G))
local notation "N'" => (K' ⊓ Subgroup.normalizer (A' : Set G'))
local notation "W" => ↥N ⧸ (A).subgroupOf N
local notation "W'" => ↥N' ⧸ (A').subgroupOf N'
local notation "iM" => Subgroup.inclusion (inf_le_right : M ≤ K)
local notation "iM'" => Subgroup.inclusion (inf_le_right : M' ≤ K')
local notation "iN" => Subgroup.inclusion (inf_le_left : N ≤ K)
local notation "iN'" => Subgroup.inclusion (inf_le_left : N' ≤ K')

set_option maxHeartbeats 1400000 in
/-- An irreducible spherical compact representation descends under a central
local diffeomorphism whose kernel lies in the compact Cartan intersection.
The descended representation preserves its level bound and Weyl multiplicity
under the specified compatible subgroup maps.

Blueprint: unitary_shimura.spherical_central_quotient
-/
theorem exists_sphericalCompact_descend_of_central_localDiffeomorph
    (p : K →* K') (hp : Function.Surjective p) (hd : IsLocalDiffeomorph I I' ∞ p)
    (hc : p.ker ≤ Subgroup.center ↥K) (hk : p.ker ≤ (iM).range)
    (m : ↥M →* ↥M') (hm : Function.Surjective m) (hM : ∀ x : ↥M, p (iM x) = iM' (m x))
    (q : ↥N →* ↥N') (w : W ≃* W') (hN : ∀ x : ↥N, p (iN x) = iN' (q x))
    (hW : ∀ x : ↥N, w (QuotientGroup.mk x) = QuotientGroup.mk (q x))
    (hV : Module.Finite ℂ V) (ρ : Representation ℂ K V) [IsIrreducible ρ]
    (hρ : IsSmoothFiniteRepresentation (I := I) hV ρ)
    (Z : ι → GroupLieAlgebra I K) (c : ℝ) (hl : HasRepresentationLevelAtMost hV ρ hρ Z c)
    (v : V) (hv : v ≠ 0) (hfix : ∀ x : ↥M, ρ (iM x) v = v) :
    ∃ (σ : Representation ℂ K' V) (hσ : IsSmoothFiniteRepresentation (I := I') hV σ),
      IsIrreducible σ ∧ σ.comp p = ρ ∧ (∀ y : ↥M', σ (iM' y) v = v) ∧
      HasRepresentationLevelAtMost hV σ hσ
        (fun a ↦ LieGroups.homLieDifferential (I := I) (J := I') p (Z a)) c ∧
      Nonempty (Representation.Equiv
        (compactMultiplicityRepresentation (μ := ρ) (trivial_comp_cartan_inclusion A K))
        ((compactMultiplicityRepresentation (μ := σ) (trivial_comp_cartan_inclusion A' K')).comp
          w.toMonoidHom)) := by
  obtain ⟨σ, hσi, he⟩ := exists_irreducible_descend_of_central_ker_fixed p hp hc ρ v hv (by
    intro z
    obtain ⟨x, hx⟩ := hk z.property
    rw [← hx]
    exact hfix x)
  subst ρ
  obtain ⟨hσ, hlevel⟩ := exists_smooth_descend_level_iff_of_localDiffeomorph p hp hd hV σ hρ Z c
  refine ⟨σ, hσ, hσi, rfl, ?_, hlevel.mp hl, ?_⟩
  · intro y
    obtain ⟨x, rfl⟩ := hm y
    rw [← hM]
    exact hfix x
  · exact ⟨sphericalCompactMultiplicityEquiv_of_surjectiveCartan A K A' K' p m hm hM q
      w.toMonoidHom hN hW σ⟩

end Descent

end Langlands.RealCoveringGroups
