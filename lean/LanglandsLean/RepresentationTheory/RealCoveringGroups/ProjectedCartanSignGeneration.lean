import LanglandsLean.RepresentationTheory.RealCoveringGroups.RealGroupPointTopology
import LanglandsLean.AlgebraicGroups.Tori.SplitTorusRealPoints
import Mathlib.Algebra.Module.ZMod
import Mathlib.LinearAlgebra.StdBasis
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactCartanFiniteness
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CorootReflectionRealPoints

/-! # Generation of the real signs of a split torus by cocharacters -/

noncomputable section

open AlgebraicGeometry CategoryTheory Scheme Opposite
open Langlands.AlgebraicGeometry Langlands.AlgebraicGeometry.AlgHomPointsPresheaf Langlands.Tori
open scoped CategoryTheory.MonObj

namespace Langlands.RealCoveringGroups

private def minusSign : rootsOfUnity 2 ℝ :=
  rootsOfUnity.mkOfPowEq (-1 : ℝ) (by norm_num)

private theorem minusSign_zpow_surjective :
    Function.Surjective (fun n : ℤ ↦ minusSign ^ n) := by
  intro x
  have hx : (x.val : ℝ) ^ 2 = 1 := (mem_rootsOfUnity' 2 _).mp x.property
  rcases sq_eq_one_iff.mp hx with h | h
  · refine ⟨0, rootsOfUnity.coe_injective ?_⟩
    change (((minusSign ^ (0 : ℤ)).val : ℝˣ) : ℝ) = (x.val : ℝ)
    rw [zpow_zero]
    exact h.symm
  · refine ⟨1, rootsOfUnity.coe_injective ?_⟩
    change (((minusSign ^ (1 : ℤ)).val : ℝˣ) : ℝ) = (x.val : ℝ)
    rw [zpow_one]
    exact h.symm

private theorem closure_range_eq_top_of_integral_signs {I J M : Type*} [Group M]
    (e : M ≃* (J → rootsOfUnity 2 ℝ)) (m : I → M) (n : I → J → ℤ)
    (hspan : Submodule.span ℤ (Set.range n) = ⊤)
    (hval : ∀ i j, (e (m i) j : ℝˣ) = (-1 : ℝˣ) ^ n i j) :
    Subgroup.closure (Set.range m) = ⊤ := by
  let ε : Multiplicative (J → ℤ) →* (J → rootsOfUnity 2 ℝ) :=
    { toFun := fun v j ↦ minusSign ^ v.toAdd j
      map_one' := funext fun _ ↦ zpow_zero _
      map_mul' := fun _ _ ↦ funext fun _ ↦ zpow_add _ _ _ }
  let q := e.symm.toMonoidHom.comp ε
  let U := Subgroup.closure (Set.range m)
  have hq (i : I) : q (Multiplicative.ofAdd (n i)) = m i := by
    apply e.injective
    change e (e.symm (ε (Multiplicative.ofAdd (n i)))) = e (m i)
    rw [e.apply_symm_apply]
    funext j
    apply Subtype.ext
    change ((minusSign ^ n i j : rootsOfUnity 2 ℝ) : ℝˣ) = _
    have hminus : (minusSign : ℝˣ) = -1 := by
      apply Units.ext
      norm_num [minusSign]
    rw [Subgroup.coe_zpow, hminus]
    exact (hval i j).symm
  have hmem (v : J → ℤ) (hv : v ∈ Submodule.span ℤ (Set.range n)) :
      q (Multiplicative.ofAdd v) ∈ U := by
    induction hv using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      rw [hq]
      exact Subgroup.subset_closure ⟨i, rfl⟩
    | zero =>
      change q 1 ∈ U
      rw [map_one]
      exact U.one_mem
    | add x y _ _ hx hy =>
      change q (Multiplicative.ofAdd x * Multiplicative.ofAdd y) ∈ U
      rw [map_mul]
      exact U.mul_mem hx hy
    | smul k x _ hx =>
      rw [ofAdd_zsmul, map_zpow]
      exact U.zpow_mem hx k
  apply top_unique
  intro x _
  choose v hv using fun j ↦ minusSign_zpow_surjective (e x j)
  have he : ε (Multiplicative.ofAdd v) = e x := funext hv
  have h := hmem v (by rw [hspan]; exact Submodule.mem_top)
  change e.symm (ε (Multiplicative.ofAdd v)) ∈ U at h
  rwa [he, e.symm_apply_apply] at h

local notation "R" => CommRingCat.of ℝ
local notation "S" => specOver ℝ ℝ

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1300000 in
/-- The values at minus one of actual cocharacters generate the square-one
subgroup of a split real torus if their integral pairing vectors in a
character-lattice basis span all integral tuples.

Blueprint: unitary_shimura.projected_cartan_sign_generation
-/
theorem closure_cocharacterRealMap_neg_one_eq_squareOne_of_span
    (T : Grp (Over (Spec R))) {L J : Type} {I : Type*} [AddCommGroup L]
    (b : Module.Basis J ℤ L)
    (e : T ≅ { X := diagGroupOver R L, grp := diagGroupOver.instGrpObj R L })
    (H : Subgroup (S ⟶ T.X)) (hH : ∀ p : S ⟶ T.X, p ∈ H ↔ p ^ 2 = 1)
    (c : I → CocharacterGroup R T) (n : I → J → ℤ)
    (hpair : ∀ i j, (c i).hom.hom ≫ (e.hom ≫ diagonalMonomialCharacter R L (b j)).hom.hom =
      (𝟙 (multiplicativeGroup R)) ^ n i j)
    (hspan : Submodule.span ℤ (Set.range n) = ⊤) :
    Subgroup.closure (Set.range fun i ↦ cocharacterRealMap (c i) (-1)) = H := by
  let : Algebra ℝ Γ((S).left, ⊤) := gammaAlgebra R S
  let : (diagGroupOver R L).left.Over (Spec R) := ⟨(diagGroupOver R L).hom⟩
  let : GrpObj ((diagGroupOver R L).left.asOver (Spec R)) := diagGroupOver.instGrpObj R L
  let m (i : I) : H := ⟨cocharacterRealMap (c i) (-1), (hH _).mpr (by
    rw [← map_pow]
    have h : (-1 : ℝˣ) ^ 2 = 1 := by
      apply Units.ext
      norm_num
    rw [h, map_one])⟩
  let σ := realPoints_subgroup_mulEquiv_signs T b e H hH
  have heval (i : I) (j : J) : (σ (m i) j : ℝˣ) = (-1 : ℝˣ) ^ n i j := by
    let χ := diagonalMonomialCharacter R L (b j)
    have hp : (c i ≫ e.hom).hom.hom ≫ χ.hom.hom = (𝟙 (multiplicativeGroup R)) ^ n i j := by
      rw [Grp.comp_hom_hom, Category.assoc, ← Grp.comp_hom_hom]
      exact hpair i j
    have hz := characterRealUnit_cocharacterRealMap_of_eq_zpow χ (c i ≫ e.hom)
      (n i j) hp (-1)
    apply Units.ext
    have hv := congrArg (fun u : ℝˣ ↦ (u : ℝ)) hz
    rw [characterRealUnit_val] at hv
    change realPointsEvaluation (diagGroupOver R L).left _ (characterCoordinate R χ) = _ at hv
    rw [characterCoordinate_diagonalMonomialCharacter] at hv
    change (Scheme.ΓSpecIso R).hom
      (homOverToAlgHom R (AddMonoidAlgebra ℝ L) S
        (cocharacterRealMap (c i) (-1) ≫ e.hom.hom.hom) (AddMonoidAlgebra.single (b j) 1)) = _
    have hc : cocharacterRealMap (c i) (-1) ≫ e.hom.hom.hom =
        cocharacterRealMap (c i ≫ e.hom) (-1) := by
      change (gmRealPoint (-1) ≫ (c i).hom.hom) ≫ e.hom.hom.hom =
        gmRealPoint (-1) ≫ (c i ≫ e.hom).hom.hom
      rw [Grp.comp_hom_hom, Category.assoc]
    rw [hc]
    exact hv
  have hm := closure_range_eq_top_of_integral_signs σ m n hspan heval
  have h := congrArg (Subgroup.map H.subtype) hm
  rwa [MonoidHom.map_closure, ← Set.range_comp, ← MonoidHom.range_eq_map, Subgroup.range_subtype] at h

abbrev projectedCartanSignOver := fun G ↦ @RealGroupPoints.over G
abbrev projectedCartanSignGroup := fun G ↦ @RealGroupPoints.groupObject G
abbrev projectedCartanSignTopology := fun G ↦ @RealGroupPoints.topology G
attribute [local instance] projectedCartanSignOver projectedCartanSignGroup
  projectedCartanSignTopology

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1300000 in
/-- The actual projected Cartan elements generate the compact Cartan
intersection if they are values at minus one of cocharacters with
spanning integral pairing vectors.

Blueprint: unitary_shimura.projected_cartan_sign_generation
-/
theorem compactCartanIntersection_generated_of_cocharacter_span
    (G : Grp (Over (Spec R))) [IsAffine G.X.left] (P : Subobject G)
    (hP : IsClosedSubgroupScheme G P) {L J : Type} {I : Type*} [AddCommGroup L]
    (b : Module.Basis J ℤ L)
    (e : (P : Grp (Over (Spec R))) ≅
      { X := diagGroupOver R L, grp := diagGroupOver.instGrpObj R L })
    [Finite J]
    (ϑ : G ⟶ G) (hϑ : ϑ ≫ ϑ = 𝟙 G) (θ : MulAut (S ⟶ G.X))
    (hreal : ∀ x, θ x = x ≫ ϑ.hom.hom) (B : Subgroup (S ⟶ G.X))
    (hA : borelThetaIntersection θ B = subgroupSchemePoints G P S)
    [CompactSpace (cartanFixedSubgroup θ)]
    (c : I → CocharacterGroup R (P : Grp (Over (Spec R)))) (n : I → J → ℤ)
    (hpair : ∀ i j, (c i).hom.hom ≫ (e.hom ≫ diagonalMonomialCharacter R L (b j)).hom.hom =
      (𝟙 (multiplicativeGroup R)) ^ n i j)
    (hspan : Submodule.span ℤ (Set.range n) = ⊤)
    (m : I → compactCartanIntersection θ B)
    (hm : ∀ i, (m i : S ⟶ G.X) = cocharacterRealMap (c i ≫ P.arrow) (-1)) :
    Subgroup.closure (Set.range m) = ⊤ := by
  let : Module.Free ℤ L := Module.Free.of_basis b
  let : Module.Finite ℤ L := Module.Finite.of_basis b
  let T : Grp (Over (Spec R)) := P
  have hT : IsSplitTorus ℝ T := ⟨FGModuleCat.of ℤ L, inferInstance, ⟨e⟩⟩
  let f : (S ⟶ T.X) →* (S ⟶ G.X) := ((yonedaGrp.map P.arrow).app (op S)).hom
  let M := compactCartanIntersection θ B
  let H := M.comap f
  have hfi : Function.Injective f := by
    have : Mono P.arrow.hom.hom := inferInstanceAs (Mono ((Grp.forget _).map P.arrow))
    intro p q hpq
    exact (cancel_mono P.arrow.hom.hom).mp hpq
  have hrange : borelThetaIntersection θ B = f.range := hA
  have hM := (cartanInvolution_inverts_splitCartan G P hP hT ϑ hϑ θ hreal B hA).2
  have hH (x : S ⟶ T.X) : x ∈ H ↔ x ^ 2 = 1 := by
    change f x ∈ compactCartanIntersection θ B ↔ _
    rw [hM, hrange]
    constructor
    · intro hx
      apply hfi
      rw [map_pow, map_one]
      exact hx.2
    · intro hx
      exact ⟨⟨x, rfl⟩, by rw [← map_pow, hx, map_one]⟩
  have hHM : H.map f = M := by
    apply le_antisymm
    · rintro _ ⟨x, hx, rfl⟩
      exact hx
    · intro x hx
      have hx' : x ∈ f.range := hrange ▸ ((hM x).mp hx).1
      obtain ⟨p, hp⟩ := hx'
      exact ⟨p, by change f p ∈ M; rwa [hp], hp⟩
  have hgen := closure_cocharacterRealMap_neg_one_eq_squareOne_of_span T b e H hH c n hpair hspan
  have he (i : I) : (m i : S ⟶ G.X) = f (cocharacterRealMap (c i) (-1)) := by
    rw [hm i]
    change gmRealPoint (-1) ≫ (c i ≫ P.arrow).hom.hom =
      (gmRealPoint (-1) ≫ (c i).hom.hom) ≫ P.arrow.hom.hom
    rw [Grp.comp_hom_hom, Category.assoc]
  apply Subgroup.map_injective (f := M.subtype) Subtype.val_injective
  rw [MonoidHom.map_closure, ← MonoidHom.range_eq_map, Subgroup.range_subtype,
    ← Set.range_comp, show (M.subtype : M → (S ⟶ G.X)) ∘ m =
      (f : (S ⟶ T.X) → (S ⟶ G.X)) ∘ (fun i ↦ cocharacterRealMap (c i) (-1)) from funext he,
    Set.range_comp, ← MonoidHom.map_closure, hgen, hHM]

private theorem exists_signHom_of_generates
    {I D : Type*} [Fintype I] [DecidableEq I] [CommGroup D]
    (m : I → D) (hD : ∀ x : D, x ^ 2 = 1)
    (hgen : Subgroup.closure (Set.range m) = ⊤) :
    ∃ f : Multiplicative (I → ZMod 2) →* D, Function.Surjective f ∧
      ∀ i, f (Multiplicative.ofAdd (Pi.single i 1)) = m i := by
  let : Module (ZMod 2) (Additive D) :=
    AddCommGroup.zmodModule (n := 2) (fun x ↦ hD (Additive.toMul x))
  let b := Pi.basisFun (ZMod 2) I
  let l := b.constr (ZMod 2) (fun i ↦ Additive.ofMul (m i))
  let f : Multiplicative (I → ZMod 2) →* D :=
    AddMonoidHom.toMultiplicativeLeft l.toAddMonoidHom
  have hf (i : I) : f (Multiplicative.ofAdd (Pi.single i 1)) = m i := by
    change Additive.toMul (l (Pi.single i 1)) = m i
    rw [← Pi.basisFun_apply, Module.Basis.constr_basis]
    rfl
  have hsurj : Function.Surjective f := by
    intro x
    have hle : Subgroup.closure (Set.range m) ≤ f.range := by
      apply (Subgroup.closure_le _).mpr
      rintro _ ⟨i, rfl⟩
      exact ⟨_, hf i⟩
    rw [hgen] at hle
    exact hle (Subgroup.mem_top x)
  exact ⟨f, hsurj, hf⟩

/-- A generating family of an abelian group of exponent two gives the
coordinate sign basis when the group has at least as many elements as
the corresponding space over (mathbb F_2).

Blueprint: unitary_shimura.projected_cartan_sign_generation
-/
theorem exists_signBasis_of_generates_and_card_le
    {I D : Type*} [Fintype I] [DecidableEq I] [CommGroup D]
    (m : I → D) (hD : ∀ x : D, x ^ 2 = 1)
    (hgen : Subgroup.closure (Set.range m) = ⊤)
    (hcard : 2 ^ Fintype.card I ≤ Nat.card D) :
    ∃ e : Multiplicative (I → ZMod 2) ≃* D,
      ∀ i, e (Multiplicative.ofAdd (Pi.single i 1)) = m i := by
  obtain ⟨f, hsurj, hf⟩ := exists_signHom_of_generates m hD hgen
  have hc : Nat.card (Multiplicative (I → ZMod 2)) = 2 ^ Fintype.card I := by
    rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, Fintype.card_fun, ZMod.card]
  exact ⟨MulEquiv.ofBijective f (hsurj.bijective_of_nat_card_le (hc.symm ▸ hcard)), hf⟩



/-- A family of involutions with independent projected signs generates a
subgroup disjoint from the kernel of the projection.

Blueprint: unitary_shimura.projected_cartan_sign_generation
-/
theorem disjoint_closure_ker_of_independent_involutions
    {I D W : Type*} [Fintype I] [DecidableEq I] [CommGroup D]
    [AddCommGroup W] [Module (ZMod 2) W]
    (m : I → D) (hsq : ∀ i, m i ^ 2 = 1)
    (p : D →* Multiplicative W)
    (hi : LinearIndependent (ZMod 2) (fun i ↦ (p (m i)).toAdd)) :
    Disjoint (Subgroup.closure (Set.range m)) p.ker := by
  let L := Subgroup.closure (Set.range m)
  let m' (i : I) : L := ⟨m i, Subgroup.subset_closure ⟨i, rfl⟩⟩
  have hL (x : L) : x ^ 2 = 1 := by
    apply Subtype.ext
    change (x : D) ^ 2 = 1
    exact (Subgroup.closure_le ((powMonoidHom (α := D) 2).ker)).mpr (by
      rintro _ ⟨i, rfl⟩
      exact hsq i) x.property
  have hg : Subgroup.closure (Set.range m') = ⊤ := by
    apply (Subgroup.map_injective (f := L.subtype) L.subtype_injective)
    rw [MonoidHom.map_closure, ← Set.range_comp, ← MonoidHom.range_eq_map, Subgroup.range_subtype]
    rfl
  obtain ⟨s, hsurj, hs⟩ := exists_signHom_of_generates m' hL hg
  let q : Multiplicative (I → ZMod 2) →* Multiplicative W := p.comp (L.subtype.comp s)
  let F : (I → ZMod 2) →ₗ[ZMod 2] W :=
    (show (I → ZMod 2) →+ W from q.toAdditiveLeft).toZModLinearMap 2
  have hF : F = Fintype.linearCombination (ZMod 2) (fun i ↦ (p (m i)).toAdd) := by
    apply (Pi.basisFun (ZMod 2) I).ext
    intro i
    rw [Pi.basisFun_apply, Fintype.linearCombination_apply_single, one_smul]
    change (p (s (Multiplicative.ofAdd (Pi.single i 1)) : D)).toAdd = _
    rw [hs i]
  have hinj : Function.Injective F := hF.symm ▸
    (linearIndependent_iff_injective_fintypeLinearCombination.mp hi)
  rw [disjoint_iff]
  apply le_antisymm ?_ bot_le
  intro x hx
  have hxL : x ∈ L := hx.1
  obtain ⟨v, hv⟩ := hsurj ⟨x, hxL⟩
  have hv0 : v.toAdd = 0 := by
    apply hinj
    change (p (s v : D)).toAdd = F 0
    rw [hv, map_zero]
    exact hx.2
  have hv1 : v = 1 := hv0
  apply Subgroup.mem_bot.mpr
  exact (congrArg Subtype.val hv).symm.trans (by rw [hv1, map_one]; rfl)


open scoped Classical in
/-- The reflection relations determine a family of projected coroot signs
from its values on the simple roots.

Blueprint: unitary_shimura.projected_cartan_sign_generation
-/
theorem eq_of_simple_eq_and_reflection_parity
    {Idx F X Y D : Type*} [Finite Idx] [CommRing F] [IsDomain F] [CharZero F]
    [AddCommGroup X] [Module F X] [AddCommGroup Y] [Module F Y]
    (P : RootPairing Idx F X Y) [P.IsCrystallographic] [P.IsReduced] (b : P.Base)
    [Mul D] (m n : Idx → D)
    (hm : ∀ i j, m (P.reflectionPerm j i) =
      if Even (P.pairingIn ℤ j i) then m i else m j * m i)
    (hn : ∀ i j, n (P.reflectionPerm j i) =
      if Even (P.pairingIn ℤ j i) then n i else n j * n i)
    (hs : ∀ i ∈ b.support, m i = n i) (i : Idx) :
    m i = n i := by
  refine b.induction_reflect (p := fun i ↦ m i = n i) i ?_ hs ?_
  · intro j hj
    simp only [hm, hn, P.pairingIn_same, if_pos (show Even (2 : ℤ) by decide), hj]
  · intro j k hj hk
    rw [hm, hn, hj, hs k hk]


open scoped BigOperators in
/-- A sign character in a coordinate sign basis is given by the sum of
the pairings with the basis signs.

Blueprint: unitary_shimura.projected_cartan_sign_generation
-/
theorem signHom_eq_sum_of_basis_values
    {I D : Type*} [Fintype I] [DecidableEq I] [Group D]
    (u : Multiplicative (I → ZMod 2) →* D) (σ : D →* Multiplicative (ZMod 2))
    (c : I → ZMod 2)
    (hc : ∀ i, (σ (u (Multiplicative.ofAdd (Pi.single i 1)))).toAdd = c i)
    (v : I → ZMod 2) :
    (σ (u (Multiplicative.ofAdd v))).toAdd = ∑ i, v i * c i := by
  let F : (I → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
    (show (I → ZMod 2) →+ ZMod 2 from (σ.comp u).toAdditiveLeft).toZModLinearMap 2
  have hF : F = Fintype.linearCombination (ZMod 2) c := by
    apply (Pi.basisFun (ZMod 2) I).ext
    intro i
    rw [Pi.basisFun_apply, Fintype.linearCombination_apply_single, one_smul]
    exact hc i
  change F v = _
  simp only [hF, Fintype.linearCombination_apply, smul_eq_mul]


end Langlands.RealCoveringGroups

