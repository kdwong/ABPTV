import LanglandsLean.RepresentationTheory.RealCoveringGroups.SphericalPetiteCentralImage

/-! # Descent of a prescribed spherical compact type to a central image -/

noncomputable section

open Representation
open scoped ContDiff Manifold

namespace Langlands.RealCoveringGroups

variable {G G' E H E' H' η : Type*} [Group G] [Group G']
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'}

local instance (priority := 25) sphericalCentralImageModuleReal {X : Type*} [AddCommGroup X] [Module ℂ X] : Module ℝ X :=
  Module.restrictScalars ℝ ℂ X
local instance (priority := 25) sphericalCentralImageScalarTower {X : Type*} [AddCommGroup X] [Module ℂ X] : IsScalarTower ℝ ℂ X :=
  IsScalarTower.restrictScalars ℝ ℂ X

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000

/-- A spherical compact type descends to a central image and retains its
spherical multiplicity under the canonical normalizer quotient isomorphism. -/
theorem exists_sphericalCompact_descend_to_central_image
    (f : G →* G') (A' K' : Subgroup G') (K : Subgroup G) (hA' : A' ≤ f.range)
    (hf : f.ker ≤ Subgroup.center G) (hK : K.map f = K')
    [TopologicalSpace K] [ChartedSpace H K] [LieGroup I ∞ K]
    [TopologicalSpace K'] [ChartedSpace H' K'] [LieGroup I' ∞ K']
    (p : K →* K') (hp : ∀ x : K, (p x).val = f x.val)
    (hd : IsLocalDiffeomorph I I' ∞ p)
    [Finite ↥(A'.comap f ⊓ K)]
    (Z : η → GroupLieAlgebra I K) :
    let A := A'.comap f
    let N := K ⊓ Subgroup.normalizer (A : Set G)
    let N' := K' ⊓ Subgroup.normalizer (A' : Set G')
    let Z' := fun i ↦ LieGroups.homLieDifferential (I := I) (J := I') p (Z i)
    ∃ q : (↥N ⧸ A.subgroupOf N) ≃* (↥N' ⧸ A'.subgroupOf N'),
      (∀ (x : N) (y : N'), f x.val = y.val → q (QuotientGroup.mk x) = QuotientGroup.mk y) ∧
      ∀ {V : Type*} [AddCommGroup V] [Module ℂ V]
        (hV : Module.Finite ℂ V) (ρ : Representation ℂ K V)
        (hρ : IsSmoothFiniteRepresentation (I := I) hV ρ),
        IsIrreducible ρ → HasRepresentationLevelAtMost hV ρ hρ Z 2 →
        Nontrivial (CompactMultiplicity A K (Representation.trivial ℂ ↥(A ⊓ K) ℂ) ρ) →
        ∃ (σ : Representation ℂ K' V) (hσ : IsSmoothFiniteRepresentation (I := I') hV σ),
          IsIrreducible σ ∧ σ.comp p = ρ ∧ HasRepresentationLevelAtMost hV σ hσ Z' 2 ∧
          Nonempty (Representation.Equiv
            (compactMultiplicityRepresentation (μ := ρ) (trivial_comp_cartan_inclusion A K))
            ((compactMultiplicityRepresentation (μ := σ) (trivial_comp_cartan_inclusion A' K')).comp
              q.toMonoidHom)) := by
  classical
  intro A N N' Z'
  subst K'
  have hp' : p = f.subgroupMap K := MonoidHom.ext fun x ↦ Subtype.ext (hp x)
  subst p
  let p := f.subgroupMap K
  have hps : Function.Surjective p := by
    rintro ⟨_, x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩
  have hone (x : K) (hx : x ∈ p.ker) : f x.val = 1 :=
    congrArg Subtype.val (show p x = 1 from hx)
  have hc : p.ker ≤ Subgroup.center ↥K := by
    intro x hx
    apply Subgroup.mem_center_iff.mpr
    intro y
    exact Subtype.ext ((Subgroup.mem_center_iff.mp (hf (hone x hx))) y.val)
  let i := Subgroup.inclusion (inf_le_right : A ⊓ K ≤ K)
  have hk : p.ker ≤ i.range := by
    intro x hx
    exact ⟨⟨x.val, show f x.val ∈ A' from hone x hx ▸ A'.one_mem, x.property⟩, rfl⟩
  have hn : Subgroup.normalizer (A : Set G) = (Subgroup.normalizer (A' : Set G')).comap f :=
    (Subgroup.comap_normalizer_eq_of_le_range hA').symm
  obtain ⟨q, hq⟩ := exists_normalizerQuotientEquiv_map_of_comap f A' K hn
  let n : N →* N' := (f.comp N.subtype).codRestrict N' (fun x ↦
    ⟨⟨x.val, x.property.1, rfl⟩, show x.val ∈ (Subgroup.normalizer (A' : Set G')).comap f from
      hn ▸ x.property.2⟩)
  let m : ↥(A ⊓ K) →* ↥(A' ⊓ K.map f) := (f.comp (A ⊓ K).subtype).codRestrict _
    (fun x ↦ ⟨x.property.1, x.val, x.property.2, rfl⟩)
  have hm : Function.Surjective m := by
    intro y
    obtain ⟨x, hx, hxy⟩ := y.property.2
    have hxA : x ∈ A := by
      change f x ∈ A'
      rw [hxy]
      exact y.property.1
    exact ⟨⟨x, hxA, hx⟩, Subtype.ext hxy⟩
  refine ⟨q, hq, ?_⟩
  intro V _ _ hV ρ hρ hi hl hnonzero
  let : IsIrreducible ρ := hi
  let : Fintype ↥(A ⊓ K) := Fintype.ofFinite _
  let δ := Representation.trivial ℂ ↥(A ⊓ K) ℂ
  let ψ := ρ.comp i
  let : Nontrivial (IntertwiningMap ψ δ) := hnonzero
  obtain ⟨u, hu⟩ := exists_ne (0 : IntertwiningMap ψ δ)
  obtain ⟨j, hj⟩ := exists_trivial_intertwiner_of_invariant_functional ↥(A ⊓ K) ψ u hu
  have hj₀ : j 1 ≠ 0 := fun h ↦ one_ne_zero (hj (h.trans (map_zero j).symm))
  have hjf (x : ↥(A ⊓ K)) : ρ (i x) (j 1) = j 1 :=
    (j.isIntertwining δ ψ x (1 : ℂ)).symm
  obtain ⟨σ, hσ, hσi, he, _, hl', hmult⟩ :=
    exists_sphericalCompact_descend_of_central_localDiffeomorph A K A' (K.map f) p hps hd hc hk
      m hm (fun _ ↦ rfl) n q (fun _ ↦ rfl) (fun x ↦ hq x (n x) rfl) hV ρ hρ Z 2 hl
      (j 1) hj₀ hjf
  exact ⟨σ, hσ, hσi, he, hl', hmult⟩

end Langlands.RealCoveringGroups

