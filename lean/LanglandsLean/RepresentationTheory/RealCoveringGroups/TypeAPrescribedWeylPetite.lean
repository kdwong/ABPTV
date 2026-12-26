import LanglandsLean.RepresentationTheory.RealCoveringGroups.ExteriorTensorOrbitWeyl
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeACompactPlaneRotation
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SphericalPetiteRealization
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeACompactRankTwo
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAConsecutiveSphericalMultiplicity
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalWeylPetiteness
import LanglandsLean.RepresentationTheory.RealCoveringGroups.LinearPetiteSphericalSign
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SphericalPetiteMultiplicityTransfer

/-! # Spherical petite Weyl classes for prescribed type A planes -/

noncomputable section

namespace Langlands.RealCoveringGroups

section

open Matrix Module Representation
open scoped ContDiff Manifold TensorProduct

variable {ι : Type} {β α E H F B : Type*}
  [Fintype ι] [DecidableEq ι] [LinearOrder ι] [Nonempty ι] [Fintype β] [DecidableEq β]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  [TopologicalSpace (Matrix.SpecialLinearGroup ι ℝ)]
  [ChartedSpace H (Matrix.SpecialLinearGroup ι ℝ)]
  [LieGroup I ∞ (Matrix.SpecialLinearGroup ι ℝ)]
  [BoundarylessManifold I (Matrix.SpecialLinearGroup ι ℝ)] [T2Space (Matrix.SpecialLinearGroup ι ℝ)]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace B]
  {IC : ModelWithCorners ℝ F B}
  [TopologicalSpace ↥(specialLinearOrthogonalSubgroup ι)]
  [ChartedSpace B ↥(specialLinearOrthogonalSubgroup ι)]
  [LieGroup IC ∞ ↥(specialLinearOrthogonalSubgroup ι)]
  [T2Space ↥(specialLinearOrthogonalSubgroup ι)] [CompactSpace ↥(specialLinearOrthogonalSubgroup ι)]

local notation "SLR" => Matrix.SpecialLinearGroup ι ℝ
local notation "A" => specialLinearDiagonalCartan ι
local notation "KC" => specialLinearOrthogonalSubgroup ι
local notation "J" => (Fin 2 ⊕ β)

local notation "W[" j "]" => (⋀[ℂ]^j (ι → ℂ))
local notation "V[" j "]" => (W[j] ⊗[ℂ] W[j])
local notation "L[" j "," x "]" => compactExteriorTensorOrbitSpan j x
set_option quotPrecheck false in
local notation "T[" k "]" => (twoRowDeletionKernel (ι := ι) k).toRepresentation.comp
  (typeACompactWeylEquiv (ι := ι)).toMonoidHom

attribute [local instance] Submodule.module

local instance typeAPetiteOrbitAddCommGroup (j : ℕ) (x : V[j]) :
    AddCommGroup ↥(L[j,x]).toSubmodule :=
  Module.addCommMonoidToAddCommGroup ℂ

local instance typeAPetiteOrbitRealModule (j : ℕ) (x : V[j]) :
    Module ℝ ↥(L[j,x]).toSubmodule := Module.restrictScalars ℝ ℂ _

local instance typeAPetiteOrbitScalarTower (j : ℕ) (x : V[j]) :
    IsScalarTower ℝ ℂ ↥(L[j,x]).toSubmodule := IsScalarTower.restrictScalars ℝ ℂ _

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1800000 in
/-- Every positive-degree two-row deletion representation for the actual
type A Weyl quotient belongs to the spherical petite Weyl constituent set,
under the matrix smoothness and normalized root integration hypotheses.

Blueprint: unitary_shimura.type_a_spherical_petite_realization
-/
theorem twoRowDeletionWeylType_mem_typeASphericalPetiteWeylConstituents
    (k : ℕ) (hcard : 2 * (k + 1) ≤ Fintype.card ι)
    (hEntry : ∀ a b, ContMDiff IC 𝓘(ℝ, ℝ) ∞ (fun g : KC ↦ g.val.val a b))
    (e : α → J ≃ ι)
    (φ : α → LieAlgebra.SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ GroupLieAlgebra I SLR)
    (γ : α → ℝ → KC)
    (hγ : ∀ a, IsNormalizedRootRotation (IG := I) (IK := IC) (KC).subtype (φ a) (γ a))
    (hi : ContMDiff IC I ∞ (KC).subtype)
    (hf : ∀ a, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ (typeASpecialLinearPlaneInclusion (e a)))
    (hdf : ∀ a (X : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ × ℝ) (RealCoveringGroup.RealSL 2)),
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I (typeASpecialLinearPlaneInclusion (e a)) 1 X =
        φ a (sl2TangentLieEquiv X)) :
    ∃ hT : IsIrreducible T[k], weylTypeMk A KC (FDRep.of T[k]) hT ∈
      petiteWeylConstituents A KC (fun a ↦ rootCompactGenerator (I := IC) (γ a) (hγ a).2.1)
        (Representation.trivial ℂ ↥(A ⊓ KC) ℂ) (trivial_comp_cartan_inclusion A KC) := by
  classical
  let : Finite ↥(A ⊓ KC) := finite_typeACompactCartanIntersection
  let q := typeACompactWeylEquiv (ι := ι)
  have hT : IsIrreducible T[k] :=
    (irreducible_comp_surjective_iff q.toMonoidHom q.surjective _).mpr
      (twoRowDeletionKernel_irreducible hcard)
  refine ⟨hT, ?_⟩
  obtain ⟨p⟩ : Nonempty (Fin (k + 1) × Bool ↪ ι) :=
    Function.Embedding.nonempty_of_card_le (by simpa [Nat.mul_comm] using hcard)
  let c : Fin (k + 1) → ℂ := fun _ ↦ Complex.I
  have hc (i) : c i * c i = -1 := Complex.I_mul_I
  let w := coordinatePairWedge p c
  let x := w ⊗ₜ[ℂ] w
  let hV : Module.Finite ℂ V[k+1] := Module.Finite.of_basis
    (Basis.tensorProduct ((Pi.basisFun ℂ ι).exteriorPower (k + 1))
      ((Pi.basisFun ℂ ι).exteriorPower (k + 1)))
  let hL : Module.Finite ℂ ↥(L[k+1,x]).toSubmodule := by
    let : IsNoetherian ℂ V[k+1] :=
      @isNoetherian_of_isNoetherianRing_of_finite ℂ V[k+1] _ _ _ _ hV
    exact Module.Finite.of_injective (R := ℂ) (S := ℂ) (N := V[k+1])
      (L[k+1,x]).toSubmodule.subtype Subtype.val_injective
  obtain ⟨hμ, hlevel⟩ :=
    exists_smooth_level_two_typeACompactExteriorTensorOrbit (I := I) (IC := IC)
      (k + 1) x hV hL hEntry e φ γ hγ hi hf hdf
  exact weylTypeMk_mem_sphericalPetiteWeylConstituents_of_level A KC
    (typeACompactExteriorTensorOrbitRepresentation (k + 1) x) hL hμ _ hlevel _ hT
    (typeACompactExteriorTensorOrbitSphericalEquiv k p c hc hcard)

end

open Matrix Module Representation RootPairing
open scoped ContDiff Manifold

variable {n : ℕ} {ι M L β E H F B : Type*}
  [Fintype ι] [AddCommGroup M] [Module ℝ M] [FiniteDimensional ℝ M]
  [AddCommGroup L] [Module ℝ L]
  (P : RootPairing ι ℝ M L) [P.IsRootSystem] [P.IsCrystallographic] [P.IsReduced]
  [Fintype β] [DecidableEq β]

omit [FiniteDimensional ℝ M] [P.IsRootSystem] in
private theorem isEmpty_embeddedG2_of_typeA_chain
    (b : P.Base) (s : b.support ≃ Fin n)
    (hs : ∀ i j, b.cartanMatrix i j = CartanMatrix.A n (s i) (s j)) :
    IsEmpty P.EmbeddedG2 := by
  let F := P.posRootForm ℤ
  have hlength (i j : b.support) (h : (s i).val + 1 = (s j).val) :
      F.rootLength (i : ι) = F.rootLength (j : ι) := by
    have hne : s i ≠ s j := fun he ↦ by
      have he' := congrArg Fin.val he
      omega
    have hij : b.cartanMatrix i j = -1 := by
      rw [hs]
      simp [CartanMatrix.A, Matrix.of_apply, hne, h]
    have hji : b.cartanMatrix j i = -1 := by
      rw [hs]
      simp [CartanMatrix.A, Matrix.of_apply, hne.symm, h]
    have hp := (F.pairingIn_mul_eq_pairingIn_mul_swap (i : ι) (j : ι)).symm
    change b.cartanMatrix i j * F.rootLength (j : ι) =
      b.cartanMatrix j i * F.rootLength (i : ι) at hp
    rw [hij, hji] at hp
    omega
  have hall (hn : 0 < n) (k : ℕ) (hk : k < n) :
      F.rootLength (s.symm ⟨k, hk⟩ : ι) = F.rootLength (s.symm ⟨0, hn⟩ : ι) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      have hk' : k < n := by omega
      have he := hlength (s.symm ⟨k, hk'⟩) (s.symm ⟨k+1, hk⟩) (by simp)
      exact he.symm.trans (ih hk')
  refine ⟨fun T ↦ ?_⟩
  obtain ⟨a, ha, hi⟩ := F.exists_mem_support_rootLength_eq b T.long
  obtain ⟨c, hc, hj⟩ := F.exists_mem_support_rootLength_eq b T.short
  let a' : b.support := ⟨a, ha⟩
  let c' : b.support := ⟨c, hc⟩
  have hn : 0 < n := Nat.zero_lt_of_lt (s a').isLt
  have ha' := hall hn (s a').val (s a').isLt
  have hc' := hall hn (s c').val (s c').isLt
  rw [s.symm_apply_apply] at ha' hc'
  have hlen : F.toInvariantForm.form (P.root T.long) (P.root T.long) =
      F.toInvariantForm.form (P.root T.short) (P.root T.short) := by
    change F.form (P.root T.long) (P.root T.long) = F.form (P.root T.short) (P.root T.short)
    rw [← F.algebraMap_rootLength, ← F.algebraMap_rootLength]
    exact congrArg (algebraMap ℤ ℝ) (hi.trans (ha'.trans (hc'.symm.trans hj.symm)))
  have hp := P.pairingIn_pairingIn_mem_set_of_length_eq hlen
  rw [T.pairingIn_long_short] at hp
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hp
  omega

local notation "J" => Fin (n + 1)
local notation "SLR" => Matrix.SpecialLinearGroup J ℝ
local notation "K" => specialLinearOrthogonalSubgroup J
local notation "A" => specialLinearDiagonalCartan J
local notation "N" => (K ⊓ Subgroup.normalizer (A : Set SLR))
set_option quotPrecheck false in
local notation "W" => ↥N ⧸ (A).subgroupOf N

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace (Matrix.SpecialLinearGroup (Fin (n + 1)) ℝ)]
  [ChartedSpace H (Matrix.SpecialLinearGroup (Fin (n + 1)) ℝ)]
  [LieGroup I ∞ (Matrix.SpecialLinearGroup (Fin (n + 1)) ℝ)]
  [BoundarylessManifold I (Matrix.SpecialLinearGroup (Fin (n + 1)) ℝ)]
  [T2Space (Matrix.SpecialLinearGroup (Fin (n + 1)) ℝ)]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [CompleteSpace F]
  [TopologicalSpace B] {IC : ModelWithCorners ℝ F B} [IC.Boundaryless]
  [TopologicalSpace ↥(specialLinearOrthogonalSubgroup (Fin (n + 1)))]
  [ChartedSpace B ↥(specialLinearOrthogonalSubgroup (Fin (n + 1)))]
  [LieGroup IC ∞ ↥(specialLinearOrthogonalSubgroup (Fin (n + 1)))]
  [T2Space ↥(specialLinearOrthogonalSubgroup (Fin (n + 1)))]
  [CompactSpace ↥(specialLinearOrthogonalSubgroup (Fin (n + 1)))]


local instance typeAPrescribedRepRealModule (μ : FDRep ℂ K) : Module ℝ μ :=
  Module.restrictScalars ℝ ℂ μ

local instance typeAPrescribedRepScalarTower (μ : FDRep ℂ K) : IsScalarTower ℝ ℂ μ :=
  IsScalarTower.restrictScalars ℝ ℂ μ

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3500000 in
private theorem typeA_sphericalPetite_eq_WeylPetite_for_weylEquiv
    (b : P.Base) (s : b.support ≃ Fin n)
    (hs : ∀ i j, b.cartanMatrix i j = CartanMatrix.A n (s i) (s j))
    (hEntry : ∀ p q, ContMDiff IC 𝓘(ℝ, ℝ) ∞ (fun g : K ↦ g.val.val p q))
    (e : ι → (Fin 2 ⊕ β) ≃ J)
    (he₀ : ∀ i : b.support, e i (.inl 0) = (s i).castSucc)
    (he₁ : ∀ i : b.support, e i (.inl 1) = (s i).succ)
    (φ : ι → LieAlgebra.SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ GroupLieAlgebra I SLR)
    (γ : ι → ℝ → K)
    (hγ : ∀ a, IsNormalizedRootRotation (IG := I) (IK := IC) (K).subtype (φ a) (γ a))
    (hi : ContMDiff IC I ∞ (K).subtype)
    (hf : ∀ a, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ (typeASpecialLinearPlaneInclusion (e a)))
    (hdf : ∀ a (X : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ × ℝ) (RealCoveringGroup.RealSL 2)),
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I (typeASpecialLinearPlaneInclusion (e a)) 1 X =
        φ a (sl2TangentLieEquiv X))
    (u : Equiv.Perm J ≃* P.weylGroup)
    (hu : ∀ i : b.support, u (Equiv.swap (s i).castSucc (s i).succ) = weylGroup.ofIdx P i) :
    let Z := fun a ↦ rootCompactGenerator (I := IC) (γ a) (hγ a).2.1
    let w := (typeACompactWeylEquiv (ι := J)).trans u
    ∀ (σ : FDRep ℂ W) (hσ : IsIrreducible σ.ρ),
      weylTypeMk A K σ hσ ∈ petiteWeylConstituents A K Z
        (Representation.trivial ℂ ↥(A ⊓ K) ℂ) (trivial_comp_cartan_inclusion A K) ↔
      IsPetiteWeylRepresentation P b (σ.ρ.comp w.symm.toMonoidHom) := by
  classical
  let : IsEmpty P.EmbeddedG2 := isEmpty_embeddedG2_of_typeA_chain P b s hs
  let Z := fun a ↦ rootCompactGenerator (I := IC) (γ a) (hγ a).2.1
  let δ := Representation.trivial ℂ ↥(A ⊓ K) ℂ
  let hδ := trivial_comp_cartan_inclusion A K
  let C := petiteWeylConstituents A K Z δ hδ
  let k := typeACompactWeylEquiv (ι := J)
  let w := k.trans u
  let : Finite P.weylGroup := Finite.of_equiv (Equiv.Perm J) u.toEquiv
  let : Finite ↥(A ⊓ K) := finite_typeACompactCartanIntersection
  let m := (normalizerCartanIntersectionEquiv A K).trans (MulEquiv.subgroupCongr (inf_comm K A))
  let : Finite ↥((A).subgroupOf N) := Finite.of_equiv ↥(A ⊓ K) m.symm.toEquiv
  let : Fintype ↥((A).subgroupOf N) := Fintype.ofFinite _
  let : Invertible (Fintype.card ↥((A).subgroupOf N) : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  have hquarter (i : b.support) := exists_typeACompactNormalizer_normalizedQuarter
    (e i) (φ i) (γ i) (hγ i) hi (hf i) (hdf i)
  dsimp only at hquarter
  choose q hq hqperm using hquarter
  have hqW (i : b.support) : w (QuotientGroup.mk (q i)) = weylGroup.ofIdx P i := by
    change u (typeACompactNormalizerPermutation (q i)) = _
    rw [hqperm, he₀, he₁, hu]
  have hplane (a : ι) (t : ℝ) : (γ a t).val =
      specialOrthogonalToSpecialLinear J (typeACompactPlaneRotation (e a) t) :=
    (congrFun ((hγ a).project_eq_map_sl2Rotation hi _ (hf a) (hdf a)) t).trans
      (typeACompactPlaneRotation_projects (e a) t).symm
  have hexcl (μ : FDRep ℂ K) (hμ : IsSmoothFiniteRepresentation (I := IC)
      (inferInstance : Module.Finite ℂ μ) μ.ρ)
      (hl : HasRepresentationLevelAtMost _ μ.ρ hμ Z 2) (i j : b.support)
      (hc : (s i).val + 1 = (s j).val) (v : μ)
      (hvi : μ.ρ (γ i (Real.pi / 2)) v = -v) (hvj : μ.ρ (γ j (Real.pi / 2)) v = -v) :
      v = 0 := by
    have hmid : (s j).castSucc = (s i).succ := Fin.ext hc.symm
    have hij : (s i).castSucc ≠ (s i).succ := fun h ↦ by
      have hh := congrArg Fin.val h
      simp at hh
    have hjk : (s i).succ ≠ (s j).succ := fun h ↦ by
      have hh := congrArg Fin.val h
      simp only [Fin.val_succ] at hh
      omega
    have hik : (s i).castSucc ≠ (s j).succ := fun h ↦ by
      have hh := congrArg Fin.val h
      simp only [Fin.val_castSucc, Fin.val_succ] at hh
      omega
    exact eq_zero_of_typeA_compactSingleEdge_quarterRotations_neg _ _ _ hij hjk hik hEntry
      (e i) (e j) (he₀ i) (he₁ i) ((he₀ j).trans hmid) (he₁ j)
      (γ i) (γ j) (hplane i) (hplane j) (hγ i).1 (hγ j).1 (hγ i).2.1 (hγ j).2.1
      (hγ i).2.2.1 (hγ j).2.2.1 _ μ.ρ hμ (hl.2 i) (hl.2 j) v hvi hvj
  refine fun σ hσ ↦ ⟨?_, ?_⟩
  · intro hm
    apply isPetiteWeylRepresentation_of_mem_sphericalPetite_of_simple_quarter_exclusion P A K b w
      γ (fun i ↦ (hγ i).2.1) q (fun i ↦ Subtype.ext (hq i)) hqW _ σ hσ hm
    intro i hi' j hj' hAdj μ hμ hl v hvi hvj
    rcases typeA_adjacent_indices s hs (i := ⟨i, hi'⟩) (j := ⟨j, hj'⟩) hAdj with hc | hc
    · exact hexcl μ hμ hl ⟨i, hi'⟩ ⟨j, hj'⟩ hc v hvi hvj
    · exact hexcl μ hμ hl ⟨j, hj'⟩ ⟨i, hi'⟩ hc v hvj hvi
  · intro hp
    let ρ := σ.ρ.comp w.symm.toMonoidHom
    let : IsIrreducible ρ :=
      (irreducible_comp_surjective_iff w.symm.toMonoidHom w.symm.surjective σ.ρ).mpr hσ
    have transport {V : Type} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
        (τ : Representation ℂ (Equiv.Perm J) V) (f : Representation.Equiv (ρ.comp u.toMonoidHom) τ)
        (hτ : IsIrreducible (τ.comp k.toMonoidHom))
        (hm : weylTypeMk A K (FDRep.of (τ.comp k.toMonoidHom)) hτ ∈ C) :
        weylTypeMk A K σ hσ ∈ C := by
      let g : Representation.Equiv σ.ρ (τ.comp k.toMonoidHom) :=
        { f.toLinearEquiv with
          isIntertwining' := fun x ↦ by
            have h := f.isIntertwining' (k x)
            change f.toLinearMap.comp (σ.ρ (w.symm (u (k x)))) =
              (τ (k x)).comp f.toLinearMap at h
            rwa [show w.symm (u (k x)) = x from w.symm_apply_apply x] at h }
      obtain ⟨μ, hμ, hμi, hpet, p, hinj⟩ :=
        (weylTypeMk_mem_petiteWeylConstituents_iff A K Z δ hδ _ hτ).mp hm
      exact (weylTypeMk_mem_petiteWeylConstituents_iff A K Z δ hδ σ hσ).mpr
        ⟨μ, hμ, hμi, hpet, p.comp g.toIntertwiningMap, hinj.comp g.injective⟩
    rcases petiteWeylRepresentation_typeA_of_weylEquiv s hs u hu hp with ht | ⟨j, hj, ⟨f⟩⟩
    · obtain ⟨f⟩ := ht
      exact transport (Representation.trivial ℂ (Equiv.Perm J) ℂ) f
        trivialComplexRepresentation_irreducible (trivialWeylType_mem_sphericalPetiteWeylConstituents A K Z)
    · obtain ⟨hT, hmem⟩ := twoRowDeletionWeylType_mem_typeASphericalPetiteWeylConstituents
        j (by simpa only [Fintype.card_fin] using hj) hEntry e φ γ hγ hi hf hdf
      exact transport _ f hT hmem

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3500000 in
/-- In the diagonal special linear group, suppose the prescribed rotations
integrate the specified coordinate planes, with the simple roots in chain
order. Then the spherical petite Weyl classes are precisely the irreducible
petite Weyl representations, for the Weyl identification of this chain.

Blueprint: unitary_shimura.type_a_spherical_petite_realization
-/
theorem exists_typeA_sphericalPetite_eq_WeylPetite
    (b : P.Base) (s : b.support ≃ Fin n)
    (hs : ∀ i j, b.cartanMatrix i j = CartanMatrix.A n (s i) (s j))
    (hEntry : ∀ p q, ContMDiff IC 𝓘(ℝ, ℝ) ∞ (fun g : K ↦ g.val.val p q))
    (e : ι → (Fin 2 ⊕ β) ≃ J)
    (he₀ : ∀ i : b.support, e i (.inl 0) = (s i).castSucc)
    (he₁ : ∀ i : b.support, e i (.inl 1) = (s i).succ)
    (φ : ι → LieAlgebra.SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ GroupLieAlgebra I SLR)
    (γ : ι → ℝ → K)
    (hγ : ∀ a, IsNormalizedRootRotation (IG := I) (IK := IC) (K).subtype (φ a) (γ a))
    (hi : ContMDiff IC I ∞ (K).subtype)
    (hf : ∀ a, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ (typeASpecialLinearPlaneInclusion (e a)))
    (hdf : ∀ a (X : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ × ℝ) (RealCoveringGroup.RealSL 2)),
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I (typeASpecialLinearPlaneInclusion (e a)) 1 X =
        φ a (sl2TangentLieEquiv X)) :
    let Z := fun a ↦ rootCompactGenerator (I := IC) (γ a) (hγ a).2.1
    ∃ w : W ≃* P.weylGroup, ∀ (σ : FDRep ℂ W) (hσ : IsIrreducible σ.ρ),
      weylTypeMk A K σ hσ ∈ petiteWeylConstituents A K Z
        (Representation.trivial ℂ ↥(A ⊓ K) ℂ) (trivial_comp_cartan_inclusion A K) ↔
      IsPetiteWeylRepresentation P b (σ.ρ.comp w.symm.toMonoidHom) := by
  classical
  obtain ⟨u, hu⟩ := exists_weylEquiv_typeA P b s hs
  exact ⟨(typeACompactWeylEquiv (ι := J)).trans u,
    typeA_sphericalPetite_eq_WeylPetite_for_weylEquiv P b s hs hEntry e he₀ he₁ φ γ hγ hi hf hdf u hu⟩

section

variable [IsTopologicalGroup ↥(specialLinearOrthogonalSubgroup (Fin (n+1)))]
  [ConnectedSpace ↥(specialLinearOrthogonalSubgroup (Fin (n+1)))]
  (b : P.Base) (s : b.support ≃ Fin n)
  (hs : ∀ i j, b.cartanMatrix i j = CartanMatrix.A n (s i) (s j))
  (hEntry : ∀ p q, ContMDiff IC 𝓘(ℝ, ℝ) ∞ (fun g : (specialLinearOrthogonalSubgroup (Fin (n+1))) ↦
    g.val.val p q))
  (e : ι → (Fin 2 ⊕ β) ≃ (Fin (n+1)))
  (he₀ : ∀ i : b.support, e i (.inl 0) = (s i).castSucc)
  (he₁ : ∀ i : b.support, e i (.inl 1) = (s i).succ)
  (φ : ι → LieAlgebra.SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ GroupLieAlgebra I (Matrix.SpecialLinearGroup (Fin (n+1)) ℝ))
  (γ : ι → ℝ → (specialLinearOrthogonalSubgroup (Fin (n+1))))
  (hγ : ∀ a, IsNormalizedRootRotation (IG := I) (IK := IC) (specialLinearOrthogonalSubgroup (Fin (n+1))).subtype (φ a) (γ a))
  (hi : ContMDiff IC I ∞ (specialLinearOrthogonalSubgroup (Fin (n+1))).subtype)
  (hf : ∀ a, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ (typeASpecialLinearPlaneInclusion (e a)))

include hs hEntry he₀ he₁ hγ hi hf

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1200000 in
/-- Both spherical assertions hold for the composite of the compact
permutation quotient and the specified ordered Weyl identification.

Blueprint: unitary_shimura.type_a_spherical_petite_realization
-/
theorem typeA_sphericalPetiteClassification_for_weylEquiv
    (hdf : ∀ a (X : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ × ℝ) (RealCoveringGroup.RealSL 2)),
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I (typeASpecialLinearPlaneInclusion (e a)) 1 X =
        φ a (sl2TangentLieEquiv X))
    (u : Equiv.Perm J ≃* P.weylGroup)
    (hu : ∀ i : b.support, u (Equiv.swap (s i).castSucc (s i).succ) = weylGroup.ofIdx P i) :
    let Z := fun a ↦ rootCompactGenerator (I := IC) (γ a) (hγ a).2.1
    let w := (typeACompactWeylEquiv (ι := J)).trans u
    SphericalPetiteClassification P b A K Z w := by
  classical
  intro Z w
  let δ := Representation.trivial ℂ ↥(A ⊓ K) ℂ
  let hδ := trivial_comp_cartan_inclusion A K
  have hEq := typeA_sphericalPetite_eq_WeylPetite_for_weylEquiv P b s hs hEntry
    e he₀ he₁ φ γ hγ hi hf hdf u hu
  refine ⟨hEq, ?_⟩
  intro μ hμ hμi hpet
  let : IsIrreducible μ.ρ := hμi
  obtain ⟨hlev, j, hj⟩ := (compactTypeMk_mem_petiteCompactTypes_iff A K Z δ μ hμ hμi).mp hpet
  have hlevel := (hasCompactTypeLevelAtMost_mk Z 2 μ hμ hμi).mp hlev
  let ψ := μ.ρ.comp (Subgroup.inclusion (inf_le_right : A ⊓ K ≤ K))
  have hj₀ : j 1 ≠ 0 := fun h ↦ one_ne_zero (hj (h.trans (map_zero j).symm))
  have hfix (g : ↥(A ⊓ K)) : ψ g (j 1) = j 1 := (j.isIntertwining δ ψ g 1).symm
  let : Fintype ↥(A ⊓ K) := @Fintype.ofFinite _ finite_typeACompactCartanIntersection
  let : Nontrivial (CompactMultiplicity A K δ μ.ρ) :=
    nontrivial_trivial_intertwiningMap_of_fixed ψ (j 1) hj₀ hfix
  let a (i : Fin n) : ι := s.symm i
  have hL (i : Fin n) : e (a i) (.inl 0) = i.castSucc := by
    exact (he₀ (s.symm i)).trans (congrArg Fin.castSucc (s.apply_symm_apply i))
  have hR (i : Fin n) : e (a i) (.inl 1) = i.succ := by
    exact (he₁ (s.symm i)).trans (congrArg Fin.succ (s.apply_symm_apply i))
  have hplane (i : Fin n) (t : ℝ) : (γ (a i) t).val =
      specialOrthogonalToSpecialLinear J (typeACompactPlaneRotation (e (a i)) t) :=
    (congrFun ((hγ (a i)).project_eq_map_sl2Rotation hi _ (hf (a i)) (hdf (a i))) t).trans
      (typeACompactPlaneRotation_projects (e (a i)) t).symm
  have hI := typeA_sphericalMultiplicity_irreducible_of_consecutivePlaneRotations
    (I := IC) (V := μ) hEntry (e ∘ a) hL hR (γ ∘ a) (fun i ↦ (hγ (a i)).1)
    (fun i ↦ (hγ (a i)).2.1) hplane (inferInstance : Module.Finite ℂ μ) μ.ρ hμ
    (fun i ↦ hlevel.2 (a i))
  let τ := compactMultiplicityRepresentation (μ := μ.ρ) hδ
  let σ := FDRep.of τ
  have hσ : IsIrreducible σ.ρ := hI
  refine ⟨hI, (hEq σ hσ).mp ?_⟩
  apply (weylTypeMk_mem_petiteWeylConstituents_iff A K Z δ hδ σ hσ).mpr
  exact ⟨μ, hμ, hμi, hpet, Representation.IntertwiningMap.id τ, fun _ _ h ↦ h⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1200000 in
/-- For the prescribed type A family, the Weyl constituent equality
holds together with irreducibility and petiteness of the individual
spherical multiplicity spaces.

Blueprint: unitary_shimura.type_a_spherical_petite_realization
-/
theorem exists_typeA_sphericalPetite_eq_WeylPetite_and_individual
    (hdf : ∀ a (X : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ × ℝ) (RealCoveringGroup.RealSL 2)),
      mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I (typeASpecialLinearPlaneInclusion (e a)) 1 X =
        φ a (sl2TangentLieEquiv X)) :
    let Z := fun a ↦ rootCompactGenerator (I := IC) (γ a) (hγ a).2.1
    let δ := Representation.trivial ℂ ↥(A ⊓ K) ℂ
    let hδ := trivial_comp_cartan_inclusion A K
    ∃ w : W ≃* P.weylGroup,
      (∀ (σ : FDRep ℂ W) (hσ : IsIrreducible σ.ρ),
        weylTypeMk A K σ hσ ∈ petiteWeylConstituents A K Z δ hδ ↔
          IsPetiteWeylRepresentation P b (σ.ρ.comp w.symm.toMonoidHom)) ∧
      ∀ (μ : FDRep ℂ K)
        (hμ : IsSmoothFiniteRepresentation (I := IC) (inferInstance : Module.Finite ℂ μ) μ.ρ)
        (hμi : IsIrreducible μ.ρ),
        compactTypeMk μ hμ hμi ∈ petiteCompactTypes A K Z δ →
        IsIrreducible (compactMultiplicityRepresentation (μ := μ.ρ) hδ) ∧
        IsPetiteWeylRepresentation P b
          ((compactMultiplicityRepresentation (μ := μ.ρ) hδ).comp w.symm.toMonoidHom) := by
  classical
  obtain ⟨u, hu⟩ := exists_weylEquiv_typeA P b s hs
  exact ⟨(typeACompactWeylEquiv (ι := J)).trans u,
    typeA_sphericalPetiteClassification_for_weylEquiv P b s hs hEntry e he₀ he₁ φ γ hγ hi hf hdf u hu⟩

end

end Langlands.RealCoveringGroups
