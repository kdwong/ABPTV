import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeACompactPetiteExhaustion

/-! # Spherical multiplicities in the orthogonal exterior realization

The home node is `unitary_shimura.type_a_spherical_petite_realization`.
-/

noncomputable section

open Module Set Representation
open scoped ContDiff Manifold MonoidAlgebra TensorProduct

namespace Langlands.RealCoveringGroups

variable {J V E H : Type*} [Fintype J] [DecidableEq J] [LinearOrder J] [Nonempty J]
  [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}

local notation "A" => specialLinearDiagonalCartan J
local notation "K" => specialLinearOrthogonalSubgroup J
local notation "M" => (A ⊓ K)

variable [TopologicalSpace ↥(specialLinearOrthogonalSubgroup J)]
  [ChartedSpace H ↥(specialLinearOrthogonalSubgroup J)]
  [IsTopologicalGroup ↥(specialLinearOrthogonalSubgroup J)]
  [T2Space ↥(specialLinearOrthogonalSubgroup J)]
  [CompactSpace ↥(specialLinearOrthogonalSubgroup J)]

local notation "W[" k "]" => (⋀[ℂ]^k (J → ℂ))
local notation "ET[" r "," s "]" => (W[r] ⊗[ℂ] W[s])
local notation "P[" k "," x "]" => compactExteriorTensorOrbitSpan k x
local notation "δ" => Representation.trivial ℂ ↥M ℂ
local notation "S[" ρ "]" => compactMultiplicityRepresentation (μ := ρ)
  (trivial_comp_cartan_inclusion A K)
set_option quotPrecheck false in
local notation "D[" k "]" => (twoRowDeletionKernel (ι := J) k).toRepresentation.comp
  (typeACompactWeylEquiv (ι := J)).toMonoidHom

attribute [local instance] exteriorTensorSmoothRealModule exteriorTensorSmoothScalarTower
attribute [local instance] exteriorTensorOrbitAddCommGroup
attribute [local instance] exteriorTensorOrbitRealModule exteriorTensorOrbitScalarTower
set_option backward.isDefEq.respectTransparency false in
omit [Module ℝ V] [IsScalarTower ℝ ℂ V] [TopologicalSpace ↥K]
  [IsTopologicalGroup ↥K] [T2Space ↥K] [CompactSpace ↥K] in
/-- Taking spherical multiplicities carries the trivial compact type to the
trivial Weyl representation and the square of an isotropic exterior vector
of degree ℓ to the corresponding two-row representation. -/
theorem typeA_sphericalMultiplicity_of_compact_classification
    (ρ : Representation ℂ K V)
    (h : Nonempty (Representation.Equiv ρ (Representation.trivial ℂ K ℂ)) ∨
      ∃ (k : ℕ), 2 * (k + 1) ≤ Fintype.card J ∧
        ∃ (q : Fin (k + 1) × Bool ↪ J) (c : Fin (k + 1) → ℂ),
          (∀ i, c i * c i = -1) ∧ Nonempty (Representation.Equiv ρ
            (typeACompactExteriorTensorOrbitRepresentation (k + 1)
              (coordinatePairWedge q c ⊗ₜ[ℂ] coordinatePairWedge q c)))) :
    IsIrreducible S[ρ] ∧ (S[ρ] = 1 ∨
      ∃ k, 2 * (k + 1) ≤ Fintype.card J ∧ Nonempty (Representation.Equiv S[ρ] D[k])) := by
  rcases h with htriv | ⟨k, hk, q, c, hc, ⟨f⟩⟩
  · obtain ⟨f⟩ := htriv
    let e := (compactMultiplicityRepresentationCongr (trivial_comp_cartan_inclusion A K) f).trans
      (sphericalCompactMultiplicityTrivialEquiv A K)
    refine ⟨(irreducible_equiv_iff e).mpr trivialComplexRepresentation_irreducible, Or.inl ?_⟩
    apply MonoidHom.ext
    intro g
    apply LinearMap.ext
    intro v
    exact e.injective (e.toIntertwiningMap.isIntertwining _ _ g v)
  · let e := compactMultiplicityRepresentationCongr (trivial_comp_cartan_inclusion A K) f
    exact ⟨(irreducible_equiv_iff e).mpr (typeACompactExteriorTensorOrbitSpherical_irreducible k q c hc hk),
      Or.inr ⟨k, hk, ⟨e.trans (typeACompactExteriorTensorOrbitSphericalEquiv k q c hc hk)⟩⟩⟩

section Isotropic

attribute [local instance] LieRing.ofAssociativeRing

variable {ι : Type*} [Fintype ι] {opp : J → J}
  [FiniteDimensional ℝ E] [I.Boundaryless]
  [LieGroup I ∞ ↥(specialLinearOrthogonalSubgroup J)]
  [ConnectedSpace ↥(specialLinearOrthogonalSubgroup J)]

local notation "𝔨" => GroupLieAlgebra I ↥K
local notation "𝔨ℂ" => (ℂ ⊗[ℝ] 𝔨)
local notation "L" => skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix opp)

attribute [local instance] orthogonalExteriorCompactAddCommGroup
attribute [local instance] exteriorTensorLevelRealModule exteriorTensorLevelScalarTower
section

variable (hopp : Function.Involutive opp) (p : ι ↪ J) (h : J → ℝ)
  (hh : ∀ x, h (opp x) = -h x) (hinj : Function.Injective h)
  (hpos : ∀ i, 0 < h (p i)) (hsurj : ∀ x, 0 < h x → ∃ i, p i = x)
  (hEntry : ∀ a b, ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun g : specialLinearOrthogonalSubgroup J ↦ g.val.val a b))
  (hV : Module.Finite ℂ V) (ρ : Representation ℂ (specialLinearOrthogonalSubgroup J) V) [Representation.IsIrreducible ρ]
  (hρ : IsSmoothFiniteRepresentation (I := I) hV ρ)
  [Nontrivial (CompactMultiplicity (specialLinearDiagonalCartan J) (specialLinearOrthogonalSubgroup J)
    (Representation.trivial ℂ ↥(specialLinearDiagonalCartan J ⊓ specialLinearOrthogonalSubgroup J) ℂ) ρ)]
  (e : (ℂ ⊗[ℝ] GroupLieAlgebra I ↥(specialLinearOrthogonalSubgroup J)) ≃ₗ⁅ℂ⁆
    skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix opp)) (b : Basis J ℂ (J → ℂ))
  (hb : ∀ i x, (x = p i ∨ x = opp (p i)) → ∃ a c : ℂ, c * c = -1 ∧
    b x = a • (Pi.basisFun ℂ J (p i) + c • Pi.basisFun ℂ J (opp (p i))))
  (γ : ι → ℝ → specialLinearOrthogonalSubgroup J) (hs : ∀ i, ContMDiff 𝓘(ℝ, ℝ) I ∞ (γ i))
  (h₀ : ∀ i, γ i 0 = 1)
  (he : ∀ i, e (Complex.I ⊗ₜ[ℝ] rootCompactGenerator (γ i) (h₀ i)) =
    orthogonalPairingRootVector opp hopp (p i) (p i))
  (hrot : ∀ i t x, (((γ i t).val.val.map (algebraMap ℝ ℂ)).toLin') (b x) =
    Complex.exp ((((if x = opp (p i) then (1 : ℤ) else 0) -
      (if x = p i then 1 else 0) : ℤ) : ℂ) * Complex.I * (t : ℂ)) • b x)

include hh hinj hpos hsurj hEntry hρ hb hs he hrot

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
/-- For a smooth irreducible spherical type A compact representation with
bounded integral weights on the disjoint plane rotations, the Weyl
multiplicity is irreducible and is either trivial or a two-row deletion
representation in the indicated degree range.

Blueprint: unitary_shimura.type_a_spherical_petite_realization
-/
theorem typeA_sphericalMultiplicity_classEquiv_of_isotropic_comparison
    (hspan : (⨆ m : {m : ι → ℤ // ∀ i, |m i| ≤ 2}, ⨅ i,
      (imaginaryFiniteRepresentationDifferential hV ρ hρ
        (rootCompactGenerator (γ i) (h₀ i))).eigenspace (m.val i : ℂ)) = ⊤) :
    IsIrreducible S[ρ] ∧ (S[ρ] = 1 ∨
      ∃ k, 2 * (k + 1) ≤ Fintype.card J ∧ Nonempty (Representation.Equiv S[ρ] D[k])) := by
  exact typeA_sphericalMultiplicity_of_compact_classification ρ
    (typeA_sphericalCompact_exhaustion_of_isotropic_comparison hopp p h hh hinj hpos hsurj
      hEntry hV ρ hρ e b hb γ hs h₀ he hrot hspan)

/-- For the diagonal special linear group, a smooth irreducible spherical
compact representation has irreducible Weyl multiplicity when its disjoint
plane rotations have bounded integral weights and the complexified compact
action is expressed in the corresponding isotropic coordinates.

Blueprint: unitary_shimura.type_a_spherical_petite_realization
-/
theorem typeA_sphericalMultiplicity_irreducible_of_isotropic_comparison
    (hspan : (⨆ m : {m : ι → ℤ // ∀ i, |m i| ≤ 2}, ⨅ i,
      (imaginaryFiniteRepresentationDifferential hV ρ hρ
        (rootCompactGenerator (γ i) (h₀ i))).eigenspace (m.val i : ℂ)) = ⊤) :
    IsIrreducible S[ρ] :=
  (typeA_sphericalMultiplicity_classEquiv_of_isotropic_comparison hopp p h hh hinj hpos hsurj
    hEntry hV ρ hρ e b hb γ hs h₀ he hrot hspan).1

end

end Isotropic

end Langlands.RealCoveringGroups
