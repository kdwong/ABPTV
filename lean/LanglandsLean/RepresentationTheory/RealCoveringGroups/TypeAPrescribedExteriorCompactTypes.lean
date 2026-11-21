import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeACofactorNormalizedRotations
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeACayleyHighestWeightOrbits
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAHighestWeightPairing
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeACayleyRotations
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ExteriorTensorOrbitWeyl

/-! # The prescribed compact types for the real special linear group -/

noncomputable section

open Matrix Module LieAlgebra.Orthogonal

namespace Langlands.RealCoveringGroups

attribute [local instance] LieRing.ofAssociativeRing

variable {n : ℕ}
local notation "J" => Fin (n + 1)
local notation "P" => Fin ((n + 1) / 2)
local notation "a" => typeAConsecutivePairIndex (n := n)

open scoped SpecialOrthogonalCayley
open scoped ContDiff Manifold Matrix.Norms.Operator TensorProduct

local notation "K" => Matrix.specialOrthogonalGroup J ℝ
local notation "S" => LieSubalgebra.toSubmodule (LieAlgebra.Orthogonal.so J ℝ)
local notation "Iₛ" => 𝓘(ℝ, ↥S)
local notation "𝔨" => GroupLieAlgebra Iₛ ↥K
local notation "W[" k "]" => (⋀[ℂ]^k (J → ℂ))
local notation "V[" k "]" => (W[k] ⊗[ℂ] W[k])
local notation "L[" k "," x "]" => compactExteriorTensorOrbitSpan k x
local notation "A" => specialLinearDiagonalCartan J
local notation "Kₗ" => specialLinearOrthogonalSubgroup J

local instance typeALemma121Regularity : LieGroup Iₛ (minSmoothness ℝ 3) ↥K :=
  LieGroup.of_le (n := ∞) (by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact ENat.LEInfty.out)

local instance typeALemma121ExteriorRealModule (k : ℕ) : Module ℝ V[k] :=
  Module.restrictScalars ℝ ℂ _
local instance typeALemma121ExteriorScalarTower (k : ℕ) : IsScalarTower ℝ ℂ V[k] :=
  IsScalarTower.restrictScalars ℝ ℂ _
local instance typeALemma121OrbitAddCommGroup (k : ℕ) (x : V[k]) :
    AddCommGroup ↥(L[k,x]).toSubmodule :=
  Submodule.addCommGroup (R := ℂ) (M := V[k]) _
local instance typeALemma121OrbitRealModule (k : ℕ) (x : V[k]) :
    Module ℝ ↥(L[k,x]).toSubmodule := Module.restrictScalars ℝ ℂ _
local instance typeALemma121OrbitScalarTower (k : ℕ) (x : V[k]) :
    IsScalarTower ℝ ℂ ↥(L[k,x]).toSubmodule :=
  IsScalarTower.restrictScalars ℝ ℂ _

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- For each positive degree at most half the dimension, the prescribed
highest weight is realized by a smooth irreducible special orthogonal
orbit, including both choices in even middle degree. The orbit has level
at most two along the standard matrix rotations, and its spherical
multiplicity identifies with the two-row Specht representation.

Blueprint: unitary_shimura.orthogonal_exterior_weights
-/
theorem exists_typeA_prescribedExteriorCompactType (k : ℕ) (hk : k + 1 ≤ (n + 1) / 2)
    (negativeLast : Bool) (hε : 2 * ((n + 1) / 2) + 1 = n+1 → negativeLast = false) :
    let d := k + 1
    let hV : Module.Finite ℂ V[d] := inferInstance
    ∃ (opp : J → J) (ho : Function.Involutive opp) (p : P ↪ J) (h : J → ℝ)
      (φ : (ℂ ⊗[ℝ] 𝔨) ≃ₗ⁅ℂ⁆ skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix opp))
      (hsm : IsSmoothFiniteRepresentation (I := Iₛ) hV
        (compactExteriorTensorRepresentation (ι := J) d))
      (q : Fin d × Bool ↪ J) (c : Fin d → ℂ)
      (e : P → (Fin 2 ⊕ Fin (Fintype.card J - 2)) ≃ J),
      (∀ i, c i * c i = -1) ∧
      (∀ i, opp (p i) = (a i).castSucc ∧ p i = (a i).succ) ∧
      (∀ x, h (opp x) = -h x) ∧ Function.Injective h ∧ StrictAnti (h ∘ p) ∧
      (∀ i, e i (.inl 0) = opp (p i) ∧ e i (.inl 1) = p i ∧
        φ (Complex.I ⊗ₜ[ℝ] rootCompactGenerator (I := Iₛ) (typeACompactPlaneRotation (e i))
          (typeACompactPlaneRotation_zero (e i))) = orthogonalPairingRootVector opp ho (p i) (p i)) ∧
      let x := coordinatePairWedge q c ⊗ₜ[ℂ] coordinatePairWedge q c
      let D := (complexifiedFiniteRepresentationLieHom hV _ hsm).comp φ.symm.toLieHom
      Representation.IsIrreducible (L[d,x]).toRepresentation ∧
      (∀ i, D (orthogonalPairingRootVector opp ho (p i) (p i)) x =
        (typeAExteriorHighestWeight d negativeLast i : ℂ) • x) ∧
      (∀ i j, h j < h i → D (orthogonalPairingRootVector opp ho i j) x = 0) ∧
      (∃ (hL : Module.Finite ℂ ↥(L[d,x]).toSubmodule)
        (hLsm : IsSmoothFiniteRepresentation (I := Iₛ) hL (L[d,x]).toRepresentation),
        ∀ e : (Fin 2 ⊕ Fin (Fintype.card J - 2)) ≃ J,
          HasRepresentationLevelAtMost hL _ hLsm
            (fun _ : Unit ↦ rootCompactGenerator (I := Iₛ) (typeACompactPlaneRotation e)
              (typeACompactPlaneRotation_zero e)) 2) ∧
      (Submodule.span ℂ (Set.range (twoRowPolytabloid (ι := J) (k := d))) =
        (twoRowDeletionKernel (ι := J) k).toSubmodule) ∧
      Nonempty (Representation.Equiv
        (compactMultiplicityRepresentation (μ := typeACompactExteriorTensorOrbitRepresentation d x)
          (trivial_comp_cartan_inclusion A Kₗ))
        ((twoRowDeletionKernel (ι := J) k).toRepresentation.comp
          (typeACompactWeylEquiv (ι := J)).toMonoidHom)) := by
  classical
  intro d hV
  obtain ⟨opp, ho, p, h, F, b, hpair, hfix, hh, hinj, hpos, hsurj, hanti, hF, hb, heig⟩ :=
    exists_typeA_consecutivePairing_height_comparison (n := n)
  have hne (i : P) : opp (p i) ≠ p i := by
    rw [(hpair i).1, (hpair i).2]
    intro he
    have hd := congrArg Fin.val he
    change (a i).val = (a i).val + 1 at hd
    omega
  choose e he₀ he₁ using fun i ↦ exists_typeA_planeIndexEquiv (opp (p i)) (p i) (hne i)
  obtain ⟨φ, hsm, q, c, hc, hφ, hi, hw, hr⟩ :=
    exists_specialOrthogonalCayleyExteriorOrbit_prescribedHighestWeight
      opp ho p h hh hinj hpos hsurj hanti e he₀ he₁ F hF b hb heig d hk negativeLast
      (fun hp ↦ hε (hfix hp)) hV
  let x := coordinatePairWedge q c ⊗ₜ[ℂ] coordinatePairWedge q c
  have hL : Module.Finite ℂ ↥(L[d,x]).toSubmodule := by
    let : Module.Finite ℂ V[d] := hV
    let : AddCommGroup V[d] := Module.addCommMonoidToAddCommGroup ℂ
    let : IsNoetherian ℂ V[d] := isNoetherian_of_isNoetherianRing_of_finite ℂ V[d]
    exact Module.Finite.of_injective (L[d,x]).toSubmodule.subtype Subtype.val_injective
  let r : ↥K →* ↥K := MonoidHom.id _
  have hEntry (i j : J) : ContMDiff Iₛ 𝓘(ℝ, ℝ) ∞ (fun g : K ↦ (r g).val i j) :=
    contMDiff_specialOrthogonalCayley_entry i j
  let hs := isSmoothFiniteRepresentation_compactExteriorTensorOrbit_comp (I := Iₛ) r d x hV hL hEntry
  have hk' : 2 * (k + 1) ≤ Fintype.card J := by
    rw [Fintype.card_fin]
    omega
  refine ⟨opp, ho, p, h, φ, hsm, q, c, e, hc, hpair, hh, hinj, hanti, fun i ↦ ⟨he₀ i, he₁ i, hφ i⟩,
    hi, hw, hr, ?_, span_twoRowPolytabloids_eq_ker_subsetDeletion hk',
    ⟨typeACompactExteriorTensorOrbitSphericalEquiv k q c hc hk'⟩⟩
  refine ⟨hL, hs, fun E ↦ ?_⟩
  exact (exists_smooth_level_two_compactExteriorTensorOrbit_cayley (fun _ : Unit ↦ E) d x hV hL).choose_spec

open scoped SpecialLinearCofactor

local notation "SL" => Matrix.SpecialLinearGroup J ℝ
local notation "T" => specialLinearCofactorSpace
local notation "Iₗ" j => 𝓘(ℝ, ↥(T j))
local notation "𝔤" j => GroupLieAlgebra (Iₗ j) SL

local instance typeALemma121LinearRegularity (j : J) : LieGroup (Iₗ j) (minSmoothness ℝ 3) SL :=
  LieGroup.of_le (n := ∞) (by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact ENat.LEInfty.out)

local instance typeALemma121LinearFinite (j : J) : FiniteDimensional ℝ (𝔤 j) := by
  change FiniteDimensional ℝ ↥(T j)
  infer_instance

local instance typeALemma121Cartan {j : J}
    (Dg : (𝔤 j) ≃ₗ⁅ℝ⁆ LieAlgebra.SpecialLinear.sl J ℝ) :
    (typeADiagonalCartanIn Dg).IsCartanSubalgebra := typeADiagonalCartanIn_isCartan Dg

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- The prescribed irreducible compact type has level at most two for
every normalized rotation family of the actual diagonal Cartan, and its
spherical multiplicity is the two-row Specht representation.

Blueprint: unitary_shimura.orthogonal_exterior_weights
-/
theorem exists_typeA_prescribedExteriorCompactType_normalized (j : J) (k : ℕ) (hk : k + 1 ≤ (n + 1) / 2)
    (negativeLast : Bool) (hε : 2 * ((n + 1) / 2) + 1 = n+1 → negativeLast = false) :
    let d := k + 1
    let hV : Module.Finite ℂ V[d] := inferInstance
    ∃ (Dg : (𝔤 j) ≃ₗ⁅ℝ⁆ LieAlgebra.SpecialLinear.sl J ℝ)
      (_ : ∀ X : 𝔤 j, (Dg X : Matrix J J ℝ) =
        ((show T j from X) : Matrix J J ℝ) -
          ((show T j from X) : Matrix J J ℝ).trace • Matrix.single j j 1)
      (opp : J → J) (ho : Function.Involutive opp) (p : P ↪ J) (h : J → ℝ)
      (φ : (ℂ ⊗[ℝ] 𝔨) ≃ₗ⁅ℂ⁆ skewAdjointMatricesLieSubalgebra (orthogonalPairingMatrix opp))
      (hsm : IsSmoothFiniteRepresentation (I := Iₛ) hV
        (compactExteriorTensorRepresentation (ι := J) d))
      (q : Fin d × Bool ↪ J) (c : Fin d → ℂ)
      (e : P → (Fin 2 ⊕ Fin (Fintype.card J - 2)) ≃ J),
      (∀ i, c i * c i = -1) ∧
      (∀ i, opp (p i) = (a i).castSucc ∧ p i = (a i).succ) ∧
      (∀ x, h (opp x) = -h x) ∧ Function.Injective h ∧ StrictAnti (h ∘ p) ∧
      (∀ i, e i (.inl 0) = opp (p i) ∧ e i (.inl 1) = p i ∧
        φ (Complex.I ⊗ₜ[ℝ] rootCompactGenerator (I := Iₛ) (typeACompactPlaneRotation (e i))
          (typeACompactPlaneRotation_zero (e i))) = orthogonalPairingRootVector opp ho (p i) (p i)) ∧
      let x := coordinatePairWedge q c ⊗ₜ[ℂ] coordinatePairWedge q c
      let D := (complexifiedFiniteRepresentationLieHom hV _ hsm).comp φ.symm.toLieHom
      Representation.IsIrreducible (L[d,x]).toRepresentation ∧
      (∀ i, D (orthogonalPairingRootVector opp ho (p i) (p i)) x =
        (typeAExteriorHighestWeight d negativeLast i : ℂ) • x) ∧
      (∀ i j, h j < h i → D (orthogonalPairingRootVector opp ho i j) x = 0) ∧
      (∃ (hL : Module.Finite ℂ ↥(L[d,x]).toSubmodule)
        (hLsm : IsSmoothFiniteRepresentation (I := Iₛ) hL (L[d,x]).toRepresentation),
        ∀ (φg : (typeADiagonalCartanIn Dg).root → LieAlgebra.SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ (𝔤 j))
          (_ : ∀ α, IsNormalizedRootHom (IG := Iₗ j) (IC := Iₛ) (typeADiagonalCartanIn Dg)
            (specialOrthogonalToSpecialLinear J) typeAInverseTranspose
            (contMDiff_typeAInverseTranspose j) (contMDiff_typeAInverseTranspose_symm j) α (φg α))
          (γ : (typeADiagonalCartanIn Dg).root → ℝ → K)
          (hγ : ∀ α, IsNormalizedRootRotation (IG := Iₗ j) (IK := Iₛ)
            (specialOrthogonalToSpecialLinear J) (φg α) (γ α)),
          HasRepresentationLevelAtMost hL _ hLsm
            (fun α ↦ rootCompactGenerator (I := Iₛ) (γ α) (hγ α).2.1) 2) ∧
      (Submodule.span ℂ (Set.range (twoRowPolytabloid (ι := J) (k := d))) =
        (twoRowDeletionKernel (ι := J) k).toSubmodule) ∧
      Nonempty (Representation.Equiv
        (compactMultiplicityRepresentation (μ := typeACompactExteriorTensorOrbitRepresentation d x)
          (trivial_comp_cartan_inclusion A Kₗ))
        ((twoRowDeletionKernel (ι := J) k).toRepresentation.comp
          (typeACompactWeylEquiv (ι := J)).toMonoidHom)) := by
  intro d hV
  obtain ⟨Dg, hDg⟩ := exists_specialLinearCofactorLieEquiv_sl j
  obtain ⟨opp, ho, p, h, φ, hsm, q, c, e, hc, hpair, hh, hinj, hanti, he,
    hi, hw, hr, ⟨hL, hLsm, _⟩, hSpecht, hW⟩ :=
    exists_typeA_prescribedExteriorCompactType (n := n) k hk negativeLast hε
  refine ⟨Dg, hDg, opp, ho, p, h, φ, hsm, q, c, e, hc, hpair, hh, hinj, hanti, he,
    hi, hw, hr, ⟨hL, hLsm, ?_⟩, hSpecht, hW⟩
  intro φg hφg γ hγ
  let x := coordinatePairWedge q c ⊗ₜ[ℂ] coordinatePairWedge q c
  obtain ⟨_, hLevel⟩ :=
    exists_smooth_level_two_typeAExteriorOrbit_normalized j Dg hDg φg hφg γ hγ d x hV hL
  exact hLevel

end Langlands.RealCoveringGroups
