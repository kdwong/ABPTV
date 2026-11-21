import LanglandsLean.RepresentationTheory.RealCoveringGroups.SemisimplePetiteReference
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ClassicalSimpleMatrixCartan
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeAReferenceSphericalPetite
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeBReferenceSphericalPetite
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeCReferenceSphericalPetite
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeDReferenceSphericalPetite
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OrthogonalReferenceIntegration
import LanglandsLean.RepresentationTheory.RealCoveringGroups.SphericalPetiteRootPairingEquiv
import LanglandsLean.RepresentationTheory.RealCoveringGroups.TypeACompactConnected
import LanglandsLean.AlgebraicGroups.RootData.ClassifiedRootLengths
import Mathlib.Algebra.Lie.Weights.IsSimple

/-! # The semisimple reference groups of the four classical Cartan types -/

noncomputable section

open LieAlgebra LieAlgebra.Orthogonal LieModule LieGroups Matrix RootPairing
open Langlands.ClassicalAndExceptionalGroups Langlands.RootData
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace Langlands.RealCoveringGroups

open scoped SpecialLinearCofactor TypeACompactCayley SpecialOrthogonalCayley

attribute [local instance] LieRing.ofAssociativeRing typeADiagonalLieCartan_isCartan
  isTriangularizable_typeADiagonalLieCartan isCartanSubalgebra_typeBDiagonalCartan
  isTriangularizable_typeBDiagonalCartan isCartanSubalgebra_typeDDiagonalCartan
  isTriangularizable_typeDDiagonalCartan isCartanSubalgebra_symplecticDiagonalCartan
  isTriangularizable_symplecticDiagonalCartan

private instance simpleReferenceRegularity : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

private theorem map_cartan_trans_symm
    {L M N : Type*} [LieRing L] [LieAlgebra ℝ L] [LieRing M] [LieAlgebra ℝ M]
    [LieRing N] [LieAlgebra ℝ N] (a : LieSubalgebra ℝ L) (b : LieSubalgebra ℝ M)
    (d : L ≃ₗ⁅ℝ⁆ M) (e : N ≃ₗ⁅ℝ⁆ M) (h : a.map d.toLieHom = b) :
    a.map (d.trans e.symm).toLieHom = b.comap e.toLieHom := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    change e (e.symm (d y)) ∈ b
    rw [e.apply_symm_apply, ← h]
    exact ⟨y, hy, rfl⟩
  · intro hx
    change e x ∈ b at hx
    rw [← h] at hx
    obtain ⟨y, hy, hxy⟩ := hx
    exact ⟨y, hy, e.injective ((e.apply_symm_apply (d y)).trans hxy)⟩

private theorem exists_semisimplePetiteReference_of_comparison
    {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L] [IsKilling ℝ L]
    (a : LieSubalgebra ℝ L) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a L]
    [IsEmpty (IsKilling.rootSystem a).EmbeddedG2]
    {E V G ι : Type} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [CompleteSpace V]
    [Group G] [TopologicalSpace G] [T2Space G] [ConnectedSpace G]
    [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [IsKilling ℝ (GroupLieAlgebra 𝓘(ℝ, E) G)]
    (b : LieSubalgebra ℝ (GroupLieAlgebra 𝓘(ℝ, E) G)) [b.IsCartanSubalgebra]
    [IsTriangularizable ℝ b (GroupLieAlgebra 𝓘(ℝ, E) G)]
    (u : L ≃ₗ⁅ℝ⁆ GroupLieAlgebra 𝓘(ℝ, E) G) (hu : a.map u.toLieHom = b)
    (θ : MulAut G) (hs : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ θ)
    (hi : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ θ.symm) (hinv : Function.Involutive θ)
    (A K : Subgroup G) (hfix : cartanFixedSubgroup θ = K)
    [ChartedSpace V K] [LieGroup 𝓘(ℝ, V) ∞ K] [CompactSpace K] [ConnectedSpace K]
    [Finite ↥(A ⊓ K)] (hK : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, E) ∞ K.subtype)
    (hA : A = Subgroup.centralizer (exponentialSubgroup (M := 𝓘(ℝ, E)) b.toSubmodule : Set G))
    (hneg : ∀ X : b, mulAutDifferential θ hs hi (X : GroupLieAlgebra 𝓘(ℝ, E) G) =
      -(X : GroupLieAlgebra 𝓘(ℝ, E) G))
    (R : G →* (Matrix ι ι ℝ)ˣ) (hR : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, Matrix ι ι ℝ) ∞ R)
    (hRi : Function.Injective R) (hRθ : ∀ x, (R (θ x) : Matrix ι ι ℝ) =
      (↑((R x)⁻¹) : Matrix ι ι ℝ)ᵀ)
    (hclass : HasSphericalPetiteClassificationForNormalizedRoots (J := 𝓘(ℝ, V)) b A K θ hs hi) :
    ∃ (T : SemisimplePetiteReference) (v : L ≃ₗ⁅ℝ⁆ GroupLieAlgebra 𝓘(ℝ, T.E) T.G),
      a.map v.toLieHom = T.cartan := by
  letI : FiniteDimensional ℝ (GroupLieAlgebra 𝓘(ℝ, E) G) :=
    inferInstanceAs (FiniteDimensional ℝ E)
  obtain ⟨r, _, _, _⟩ := exists_rootPairingEquiv_of_lieEquiv a b u hu
  letI := isEmpty_embeddedG2_of_rootPairingEquiv r
  let hAb (X Y : b) : ⁅(X : GroupLieAlgebra 𝓘(ℝ, E) G),
      (Y : GroupLieAlgebra 𝓘(ℝ, E) G)⁆ = 0 := by
    letI : IsLieAbelian b := IsKilling.instIsLieAbelianOfIsCartanSubalgebra ℝ _ b
    exact congrArg Subtype.val (trivial_lie_zero b b X Y)
  let T : SemisimplePetiteReference :=
    { G := G
      E := E
      V := V
      θ := θ
      smooth := hs
      smoothInv := hi
      involutive := hinv
      K := K
      fixed := hfix
      smoothK := hK
      cartan := b
      abelian := hAb
      negation := hneg
      A := A
      centralizer := hA
      index := ι
      matrix := R
      smoothMatrix := hR
      injectiveMatrix := hRi
      inverseTranspose := hRθ
      spherical := hclass }
  exact ⟨T, u, hu⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 11000000 in
/-- Each canonical classical simple Cartan is realized by a connected
semisimple reference group with the spherical classification.

Blueprint: unitary_shimura.reductive_split_cartan_product
-/
theorem exists_semisimplePetiteReference_of_classicalSimpleCartan
    {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L] [IsKilling ℝ L]
    [LieAlgebra.IsSimple ℝ L]
    (a : LieSubalgebra ℝ L) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a L]
    (b : (IsKilling.rootSystem a).Base) {t : TauCeti.DynkinType} (ht : t.Valid)
    (hb : TauCeti.HasCartanType (IsKilling.rootSystem a) b t)
    (hc : (∃ r, t = .A r) ∨ (∃ r, t = .B r) ∨ (∃ r, t = .C r) ∨ (∃ r, t = .D r)) :
    ∃ (T : SemisimplePetiteReference) (u : L ≃ₗ⁅ℝ⁆ GroupLieAlgebra 𝓘(ℝ, T.E) T.G),
      a.map u.toLieHom = T.cartan := by
  classical
  let P := IsKilling.rootSystem a
  letI : Nontrivial (Module.Dual ℝ a) := RootPairing.IsIrreducible.nontrivial P
  letI : Nonempty a.root := by
    by_contra h
    letI : IsEmpty a.root := not_nonempty_iff.mp h
    have hspan := RootPairing.IsRootSystem.span_root_eq_top (P := P)
    rw [Set.range_eq_empty, Submodule.span_empty] at hspan
    exact bot_ne_top hspan
  have hne : t ≠ .G2 := by
    rcases hc with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> intro h <;> cases h
  letI : P.IsNotG2 := isNotG2_of_hasCartanType_ne_G2 P b ht hb hne
  letI : IsEmpty P.EmbeddedG2 := ⟨fun S ↦ by
    have h := RootPairing.IsNotG2.pairingIn_mem_zero_one_two (P := P) S.long S.short
    rw [S.pairingIn_long_short] at h
    norm_num at h⟩
  rcases exists_classical_matrixLieEquiv_map_cartan b ht hb hc with
    ⟨r, hr, d, hd⟩ | ⟨r, hr, d, hd⟩ | ⟨r, hr, d, hd⟩ | ⟨r, hr, d, hd⟩
  · obtain ⟨n, rfl⟩ : ∃ n, r = n + 1 := ⟨r - 1, by omega⟩
    let J := Fin (n + 2)
    let E := ↥(specialLinearCofactorSpace (0 : J))
    let V := ↥(so J ℝ).toSubmodule
    let G := Matrix.SpecialLinearGroup J ℝ
    let I := 𝓘(ℝ, E)
    let θ := typeAInverseTranspose (J := J)
    let f : G →* (Matrix J J ℝ)ˣ := Matrix.SpecialLinearGroup.toGL
    let hs := contMDiff_typeAInverseTranspose (0 : J)
    let hi := contMDiff_typeAInverseTranspose_symm (0 : J)
    letI : CompleteSpace E := FiniteDimensional.complete ℝ E
    letI : CompleteSpace V := FiniteDimensional.complete ℝ V
    letI : ConnectedSpace G := connectedSpace_realSpecialLinearGroup
    let K := specialLinearOrthogonalSubgroup J
    let A := specialLinearDiagonalCartan J
    letI : CompactSpace K := compactSpace_typeACompactCayley
    letI : ConnectedSpace K := (pathConnectedSpace_specialLinearOrthogonalSubgroup (J := J)).connectedSpace
    letI : Finite ↥(A ⊓ K) := finite_typeACompactCartanIntersection
    obtain ⟨e, hf, _, hfi, hft, hθd, hfix, hK, hA, hclass⟩ :=
      exists_typeAReference_sphericalPetite_with_quarter_turns (n := n)
    letI : IsKilling ℝ (SpecialLinear.sl J ℝ) := isKilling_typeASpecialLinear
    letI : IsKilling ℝ (GroupLieAlgebra I G) := e.symm.isKilling
    let c := typeADiagonalLieCartan.comap e.toLieHom
    letI : c.IsCartanSubalgebra := isCartanSubalgebra_comap_lieEquiv e typeADiagonalLieCartan
    letI : IsTriangularizable ℝ c (GroupLieAlgebra I G) :=
      isTriangularizable_comap_lieEquiv e typeADiagonalLieCartan
    have hneg (H : c) : mulAutDifferential θ hs hi (H : GroupLieAlgebra I G) = -(H : GroupLieAlgebra I G) := by
      apply e.injective
      apply Subtype.ext
      have hdiag : (e (H : GroupLieAlgebra I G) : Matrix J J ℝ).IsDiag := H.property
      have ht : (e (H : GroupLieAlgebra I G) : Matrix J J ℝ)ᵀ = (e (H : GroupLieAlgebra I G) : Matrix J J ℝ) := by
        rw [← hdiag.diagonal_diag, Matrix.diagonal_transpose]
      change (e (mulAutDifferential θ hs hi (H : GroupLieAlgebra I G)) : Matrix J J ℝ) =
        (e (-(H : GroupLieAlgebra I G)) : Matrix J J ℝ)
      rw [hθd, ht, map_neg] <;> rfl
    exact exists_semisimplePetiteReference_of_comparison a c (d.trans e.symm)
      (map_cartan_trans_symm a _ d e hd) θ hs hi θ.left_inv A K hfix hK hA hneg f hf hfi hft hclass
  · obtain ⟨n, rfl⟩ : ∃ n, r = n + 2 := ⟨r - 2, by omega⟩
    let J := Fin (n + 2)
    let U := Unit ⊕ J
    let M := Matrix (U ⊕ J) (U ⊕ J) ℝ
    let V := ↥(so U ℝ).toSubmodule × ↥(so J ℝ).toSubmodule
    have hdim : 2 < Fintype.card (U ⊕ J) := by simp [U, J]; omega
    obtain ⟨C, e, θ, hs, hi, he, hθd, hinv, hRθ, hform, hKc, hKcon, cK, c, hLie, hcs, hci, hK, hblock⟩ :=
      exists_orthogonalReferenceIntegration (T := U) (J := J) hdim
    let E := lieSubalgebraModelSubmodule ((so' U J ℝ).comap (unitsLieAlgebraEquiv (A := M)).toLieHom)
    let I := 𝓘(ℝ, E)
    let G := C.Carrier
    let R := C.presentation.toMonoidHom
    let K := cartanFixedSubgroup θ
    letI : ChartedSpace V K := cK
    letI : LieGroup 𝓘(ℝ, V) ∞ K := hLie
    letI : CompactSpace K := hKc
    letI : ConnectedSpace K := hKcon
    letI : CompleteSpace E := FiniteDimensional.complete ℝ E
    letI : CompleteSpace V := FiniteDimensional.complete ℝ V
    letI : IsKilling ℝ (typeB J ℝ) := isKilling_typeB
    let e' := e.trans (typeBEquivSo' J ℝ).symm
    letI : IsKilling ℝ (GroupLieAlgebra I G) := e'.symm.isKilling
    let a' := typeBDiagonalCartan.comap e'.toLieHom
    letI : a'.IsCartanSubalgebra := isCartanSubalgebra_comap_lieEquiv e' typeBDiagonalCartan
    letI : IsTriangularizable ℝ a' (GroupLieAlgebra I G) :=
      isTriangularizable_comap_lieEquiv e' typeBDiagonalCartan
    let A := Subgroup.centralizer (exponentialSubgroup (M := I) a'.toSubmodule : Set G)
    have hc' : ContMDiff 𝓘(ℝ, V) (𝓘(ℝ, ↥(so U ℝ).toSubmodule).prod 𝓘(ℝ, ↥(so J ℝ).toSubmodule)) ∞ c.symm := by
      rw [← modelWithCornersSelf_prod]
      exact hci
    have hs' : ContMDiff (𝓘(ℝ, ↥(so U ℝ).toSubmodule).prod 𝓘(ℝ, ↥(so J ℝ).toSubmodule)) 𝓘(ℝ, V) ∞ c := by
      rw [← modelWithCornersSelf_prod]
      exact hcs
    have hblock' (k : K) : (R k.val : M) = orthogonalProductBlockMatrix (c.symm k) := by
      have heq : R k.val = orthogonalProductBlockUnits (c.symm k) := by
        simpa only [R, MulEquiv.apply_symm_apply] using hblock (c.symm k)
      exact congrArg (fun z : Mˣ ↦ (z : M)) heq
    obtain ⟨hfin, hneg, hclass⟩ := exists_typeBReference_sphericalPetite_with_quarter_turns
      (n := n) R C.presentation.contMDiff C.presentation.injective
      (fun x ↦ (hform x).1) (fun x ↦ (hform x).2) e he θ hs hi hθd hK c.symm hc' hs' hblock'
    letI : Finite ↥(A ⊓ K) := hfin
    exact exists_semisimplePetiteReference_of_comparison a a' (d.trans e'.symm)
      (map_cartan_trans_symm a _ d e' hd) θ hs hi hinv A K rfl hK rfl hneg
      R C.presentation.contMDiff C.presentation.injective hRθ hclass
  · obtain ⟨n, rfl⟩ : ∃ n, r = n + 1 := ⟨r - 1, by omega⟩
    let J := Fin (n + 1)
    let M := Matrix (J ⊕ J) (J ⊕ J) ℝ
    let 𝔰 := LieAlgebra.Symplectic.sp J ℝ
    obtain ⟨C, e, θ, hs, hi, he, hθd, hinv, hRθ, hform, hKc, hKcon,
      m, c₀, k₀, cK, c, hLie, hcs, hci, hK, hblock⟩ := exists_symplecticReferenceIntegration (n + 1)
    let E := lieSubalgebraModelSubmodule (𝔰.comap (unitsLieAlgebraEquiv (A := M)).toLieHom)
    let I := 𝓘(ℝ, E)
    let V := Fin m → ℝ
    let G := C.Carrier
    let R := C.presentation.toMonoidHom
    let K := cartanFixedSubgroup θ
    letI : ChartedSpace V (symplecticOrthogonalSubgroup J) := c₀
    letI : LieGroup 𝓘(ℝ, V) ∞ (symplecticOrthogonalSubgroup J) := k₀
    letI : ChartedSpace V K := cK
    letI : LieGroup 𝓘(ℝ, V) ∞ K := hLie
    letI : CompactSpace K := hKc
    letI : ConnectedSpace K := hKcon
    letI : CompleteSpace E := FiniteDimensional.complete ℝ E
    letI : IsKilling ℝ 𝔰 := isKilling_sp
    letI : IsKilling ℝ (GroupLieAlgebra I G) := e.symm.isKilling
    let a' := symplecticDiagonalCartan.comap e.toLieHom
    letI : a'.IsCartanSubalgebra := isCartanSubalgebra_comap_lieEquiv e symplecticDiagonalCartan
    letI : IsTriangularizable ℝ a' (GroupLieAlgebra I G) :=
      isTriangularizable_comap_lieEquiv e symplecticDiagonalCartan
    let A := Subgroup.centralizer (exponentialSubgroup (M := I) a'.toSubmodule : Set G)
    obtain ⟨hfin, hneg, hclass⟩ := exists_typeCReference_sphericalPetite_with_quarter_turns
      (n := n) R C.presentation.contMDiff C.presentation.injective hform e he θ hs hi hθd hK c.symm hci hcs
      (fun k ↦ by simpa only [MulEquiv.apply_symm_apply] using hblock (c.symm k))
    letI : Finite ↥(A ⊓ K) := hfin
    exact exists_semisimplePetiteReference_of_comparison a a' (d.trans e.symm)
      (map_cartan_trans_symm a _ d e hd) θ hs hi hinv A K rfl hK rfl hneg
      R C.presentation.contMDiff C.presentation.injective hRθ hclass
  · obtain ⟨n, rfl⟩ : ∃ n, r = n + 2 := ⟨r - 2, by omega⟩
    let J := Fin (n + 2)
    let M := Matrix (J ⊕ J) (J ⊕ J) ℝ
    let V := ↥(so J ℝ).toSubmodule × ↥(so J ℝ).toSubmodule
    have hdim : 2 < Fintype.card (J ⊕ J) := by simp [J]; omega
    obtain ⟨C, e, θ, hs, hi, he, hθd, hinv, hRθ, hform, hKc, hKcon, cK, c, hLie, hcs, hci, hK, hblock⟩ :=
      exists_orthogonalReferenceIntegration (T := J) (J := J) hdim
    let E := lieSubalgebraModelSubmodule ((so' J J ℝ).comap (unitsLieAlgebraEquiv (A := M)).toLieHom)
    let I := 𝓘(ℝ, E)
    let G := C.Carrier
    let R := C.presentation.toMonoidHom
    let K := cartanFixedSubgroup θ
    letI : ChartedSpace V K := cK
    letI : LieGroup 𝓘(ℝ, V) ∞ K := hLie
    letI : CompactSpace K := hKc
    letI : ConnectedSpace K := hKcon
    letI : CompleteSpace E := FiniteDimensional.complete ℝ E
    letI : CompleteSpace V := FiniteDimensional.complete ℝ V
    letI : IsKilling ℝ (typeD J ℝ) := isKilling_typeDMatrix
    let e' := e.trans (typeDEquivSo' J ℝ).symm
    letI : IsKilling ℝ (GroupLieAlgebra I G) := e'.symm.isKilling
    let a' := typeDDiagonalCartan.comap e'.toLieHom
    letI : a'.IsCartanSubalgebra := isCartanSubalgebra_comap_lieEquiv e' typeDDiagonalCartan
    letI : IsTriangularizable ℝ a' (GroupLieAlgebra I G) :=
      isTriangularizable_comap_lieEquiv e' typeDDiagonalCartan
    let A := Subgroup.centralizer (exponentialSubgroup (M := I) a'.toSubmodule : Set G)
    have hc' : ContMDiff 𝓘(ℝ, V) (𝓘(ℝ, ↥(so J ℝ).toSubmodule).prod 𝓘(ℝ, ↥(so J ℝ).toSubmodule)) ∞ c.symm := by
      rw [← modelWithCornersSelf_prod]
      exact hci
    have hs' : ContMDiff (𝓘(ℝ, ↥(so J ℝ).toSubmodule).prod 𝓘(ℝ, ↥(so J ℝ).toSubmodule)) 𝓘(ℝ, V) ∞ c := by
      rw [← modelWithCornersSelf_prod]
      exact hcs
    have hblock' (k : K) : (R k.val : M) = orthogonalProductBlockMatrix (c.symm k) := by
      have heq : R k.val = orthogonalProductBlockUnits (c.symm k) := by
        simpa only [R, MulEquiv.apply_symm_apply] using hblock (c.symm k)
      exact congrArg (fun z : Mˣ ↦ (z : M)) heq
    obtain ⟨hfin, hneg, hclass⟩ := exists_typeDReference_sphericalPetite_with_quarter_turns
      (n := n) hr R C.presentation.contMDiff C.presentation.injective
      (fun x ↦ (hform x).1) (fun x ↦ (hform x).2) e he θ hs hi hθd hK c.symm hc' hs' hblock'
    letI : Finite ↥(A ⊓ K) := hfin
    exact exists_semisimplePetiteReference_of_comparison a a' (d.trans e'.symm)
      (map_cartan_trans_symm a _ d e' hd) θ hs hi hinv A K rfl hK rfl hneg
      R C.presentation.contMDiff C.presentation.injective hRθ hclass

end Langlands.RealCoveringGroups
