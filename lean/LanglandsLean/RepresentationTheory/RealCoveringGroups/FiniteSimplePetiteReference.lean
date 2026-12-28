import LanglandsLean.RepresentationTheory.RealCoveringGroups.ComponentCharacterPetiteClassification
import LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.CartanIdealDecomposition
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ClassicalSimplePetiteReference
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ReferenceProductClassification
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ReductiveFactorTangent

/-! # Assembly over the actual finite set of simple ideals -/

noncomputable section

namespace Langlands.RealCoveringGroups

section

open Representation RootPairing
open scoped ContDiff Manifold MonoidAlgebra

variable {G E X ι R U V : Type*} [Group G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X] {I : ModelWithCorners ℝ E X}
  [Fintype R] [IsEmpty R] [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]
  [AddCommGroup V] [Module ℝ V]
  (P : RootPairing R ℝ U V) [P.IsRootSystem] [P.IsCrystallographic] [P.IsReduced]
  (A K : Subgroup G) [TopologicalSpace K] [ChartedSpace X K] [LieGroup I ∞ K] [CompactSpace K]
  (Z : ι → GroupLieAlgebra I K)

local notation "N" => K ⊓ Subgroup.normalizer (A : Set G)
local notation "W" => ↥N ⧸ A.subgroupOf N
local notation "tK" => Representation.trivial ℂ K ℂ
local notation "tW" => Representation.trivial ℂ W ℂ
set_option quotPrecheck false in
local notation "tM" => Representation.trivial ℂ ↥(A ⊓ K) ℂ
local notation "sph[" r "]" =>
  compactMultiplicityRepresentation (μ := r) (trivial_comp_cartan_inclusion A K)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- When the root set is empty and the compact group lies in the splitting
Cartan, the compact normalizer quotient is trivial and both spherical
petite assertions hold for every base.

Blueprint: unitary_shimura.rootless_spherical_petite_classification
-/
theorem exists_rootless_sphericalPetiteClassification (hKA : K ≤ A) :
    ∃ w : W ≃* P.weylGroup, ∀ b : P.Base, SphericalPetiteClassification P b A K Z w := by
  have eq_one (x : W) : x = 1 := by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
    exact (QuotientGroup.eq_one_iff g).mpr (hKA g.property.1)
  have hP : P.weylGroup = ⊥ := by
    rw [RootPairing.weylGroup, Set.range_eq_empty, Subgroup.closure_empty]
  have eq_one' (g : P.weylGroup) : g = 1 := by
    apply Subtype.ext
    exact Subgroup.mem_bot.mp (hP ▸ g.property)
  let w : W ≃* P.weylGroup :=
    { toFun := fun _ ↦ 1
      invFun := fun _ ↦ 1
      left_inv := fun x ↦ (eq_one x).symm
      right_inv := fun x ↦ (eq_one' x).symm
      map_mul' := fun _ _ ↦ (mul_one 1).symm }
  refine ⟨w, fun b ↦ ?_⟩
  have petite {D : Type} [AddCommGroup D] [Module ℂ D]
      (r : Representation ℂ P.weylGroup D) : IsPetiteWeylRepresentation P b r :=
    ⟨fun i ↦ isEmptyElim i, fun S ↦ isEmptyElim S.short⟩
  constructor
  · intro σ hσ
    refine ⟨fun _ ↦ petite _, fun _ ↦ ?_⟩
    letI := hσ
    letI : Nontrivial (Representation.asModule σ.ρ) := IsSimpleModule.nontrivial ℂ[W] _
    letI : Nontrivial σ := (Representation.asModuleEquiv σ.ρ).symm.toEquiv.nontrivial
    obtain ⟨v, hv⟩ := exists_ne (0 : σ)
    let j : IntertwiningMap tW σ.ρ :=
      ⟨(LinearMap.id : ℂ →ₗ[ℂ] ℂ).smulRight v, fun g ↦ by
        simp only [eq_one g, map_one, Module.End.one_eq_id, LinearMap.comp_id, LinearMap.id_comp]⟩
    have hj : Function.Injective j := (injective_iff_map_eq_zero j).mpr fun z hz ↦
      (smul_eq_zero.mp (show z • v = 0 from hz)).resolve_right hv
    have hj₀ : j ≠ 0 := by
      intro h
      have hzero : j 1 = 0 := by simp [h]
      exact hv (by simpa only [show j 1 = (1 : ℂ) • v from rfl, one_smul] using hzero)
    let e := j.ofBijective ⟨hj, (IsIrreducible.surjective_or_eq_zero j).resolve_right hj₀⟩
    have hm := trivialWeylType_mem_sphericalPetiteWeylConstituents A K Z
    obtain ⟨τ, hs, hi, hτ, f, hf⟩ :=
      (weylTypeMk_mem_petiteWeylConstituents_iff A K Z tM (trivial_comp_cartan_inclusion A K)
        (FDRep.of tW) trivialComplexRepresentation_irreducible).mp hm
    exact (weylTypeMk_mem_petiteWeylConstituents_iff A K Z tM
      (trivial_comp_cartan_inclusion A K) σ hσ).mpr
      ⟨τ, hs, hi, hτ, f.comp e.symm.toIntertwiningMap, hf.comp e.symm.injective⟩
  · intro τ hs hi hp
    obtain ⟨_, f, hf⟩ := (compactTypeMk_mem_petiteCompactTypes_iff A K Z tM τ hs hi).mp hp
    let j : IntertwiningMap tK τ.ρ :=
      ⟨f.toLinearMap, fun g ↦ f.isIntertwining' ⟨g.val, hKA g.property, g.property⟩⟩
    have hj : Function.Injective j := hf
    have hj₀ : j ≠ 0 := by
      intro h
      exact one_ne_zero (hj (by simp [h]) : (1 : ℂ) = 0)
    letI := hi
    let e := j.ofBijective ⟨hj, (IsIrreducible.surjective_or_eq_zero j).resolve_right hj₀⟩
    let es := (compactMultiplicityRepresentationCongr (trivial_comp_cartan_inclusion A K) e).symm.trans
      (sphericalCompactMultiplicityTrivialEquiv A K)
    letI : IsIrreducible tW := trivialComplexRepresentation_irreducible
    exact ⟨irreducible_of_representationEquiv es, petite _⟩

end

open LieAlgebra LieGroups
open scoped ContDiff Manifold Matrix Matrix.Norms.Operator

attribute [local instance] realVectorGroupChartedSpace realVectorGroupLieGroup

/-- The componentwise Lie equivalence on a product of two Lie algebras. -/
def lieEquivProdCongr {k L M L' M' : Type*} [CommRing k]
    [LieRing L] [LieAlgebra k L] [LieRing M] [LieAlgebra k M]
    [LieRing L'] [LieAlgebra k L'] [LieRing M'] [LieAlgebra k M']
    (e : L ≃ₗ⁅k⁆ L') (f : M ≃ₗ⁅k⁆ M') : (L × M) ≃ₗ⁅k⁆ (L' × M') :=
  { e.toLinearEquiv.prodCongr f.toLinearEquiv with
    map_lie' := by
      intro x y
      exact Prod.ext (e.map_lie x.1 y.1) (f.map_lie x.2 y.2) }

private theorem exists_lieEquiv_prod_sup_of_disjoint_ideals
    {D : Type*} [LieRing D] [LieAlgebra ℝ D]
    (I J : LieIdeal ℝ D) (h : Disjoint I J) : Nonempty ((I × J) ≃ₗ⁅ℝ⁆ ↥(I ⊔ J)) := by
  have hc (x : I) (y : J) : ⁅(x : D), (y : D)⁆ = 0 := by
    apply (LieSubmodule.mem_bot (R := ℝ) (L := D) _).mp
    rw [← h.eq_bot]
    refine ⟨?_, J.lie_mem y.property⟩
    rw [← lie_skew]
    exact I.neg_mem (I.lie_mem x.property)
  let f : (I × J) →ₗ⁅ℝ⁆ ↥(I ⊔ J) :=
    { toFun := fun x ↦ ⟨(x.1 : D) + (x.2 : D), (LieSubmodule.mem_sup I J _).mpr
        ⟨x.1, x.1.property, x.2, x.2.property, rfl⟩⟩
      map_add' := fun x y ↦ Subtype.ext (add_add_add_comm (x.1 : D) y.1 x.2 y.2)
      map_smul' := fun r x ↦ Subtype.ext (smul_add r (x.1 : D) x.2).symm
      map_lie' := by
        intro x y
        apply Subtype.ext
        change ⁅(x.1 : D), (y.1 : D)⁆ + ⁅(x.2 : D), (y.2 : D)⁆ =
          ⁅(x.1 : D) + (x.2 : D), (y.1 : D) + (y.2 : D)⁆
        have h' : ⁅(x.2 : D), (y.1 : D)⁆ = 0 := by rw [← lie_skew, hc, neg_zero]
        simp only [add_lie, lie_add, hc, h', zero_add, add_zero] }
  have hfi : Function.Injective f := by
    intro x y hxy
    have he : (x.1 : D) + (x.2 : D) = (y.1 : D) + (y.2 : D) := congrArg Subtype.val hxy
    have hp : (x.1 : D) - (y.1 : D) + ((x.2 : D) - (y.2 : D)) = 0 := by
      rw [sub_add_sub_comm, he, sub_self]
    have hsub : (x.1 : D) - (y.1 : D) = -((x.2 : D) - (y.2 : D)) := eq_neg_of_add_eq_zero_left hp
    have hz : (x.1 : D) - (y.1 : D) = 0 := by
      apply (LieSubmodule.mem_bot (R := ℝ) (L := D) _).mp
      rw [← h.eq_bot]
      exact ⟨I.sub_mem x.1.property y.1.property, hsub.symm ▸ J.neg_mem (J.sub_mem x.2.property y.2.property)⟩
    have h₁ := sub_eq_zero.mp hz
    exact Prod.ext (Subtype.ext h₁) (Subtype.ext (add_left_cancel (by simpa only [h₁] using he)))
  have hfs : Function.Surjective f := by
    intro z
    obtain ⟨x, hx, y, hy, hxy⟩ := (LieSubmodule.mem_sup I J _).mp z.property
    exact ⟨(⟨x, hx⟩, ⟨y, hy⟩), Subtype.ext hxy⟩
  exact ⟨LieEquiv.ofBijective f ⟨hfi, hfs⟩⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 4500000 in
/-- The reference groups of the actual simple ideals assemble to a reference
group of the given nonzero semisimple Lie algebra.

Blueprint: unitary_shimura.reductive_split_cartan_product
-/
theorem exists_semisimplePetiteReference_of_simpleIdeals
    {D : Type*} [LieRing D] [LieAlgebra ℝ D] [FiniteDimensional ℝ D]
    [Nontrivial D] [LieAlgebra.IsSemisimple ℝ D]
    (h : ∀ I : LieIdeal ℝ D, IsAtom I → ∃ T : SemisimplePetiteReference,
      Nonempty (I ≃ₗ⁅ℝ⁆ GroupLieAlgebra 𝓘(ℝ, T.E) T.G)) :
    ∃ T : SemisimplePetiteReference,
      Nonempty (D ≃ₗ⁅ℝ⁆ GroupLieAlgebra 𝓘(ℝ, T.E) T.G) := by
  classical
  let ι := {I : LieIdeal ℝ D // IsAtom I}
  let I : ι → LieIdeal ℝ D := Subtype.val
  have hind : iSupIndep I :=
    (sSupIndep_iff {J : LieIdeal ℝ D | IsAtom J}).mp
      (IsSemisimple.sSupIndep_isAtom (R := ℝ) (L := D))
  have ht : (⨆ j, I j) = ⊤ :=
    (sSup_eq_iSup' {J : LieIdeal ℝ D | IsAtom J}).symm.trans
      (IsSemisimple.sSup_atoms_eq_top (R := ℝ) (L := D))
  have hfin : Finite ι := by
    have hInd : iSupIndep (fun j ↦ (I j).toSubmodule) := LieSubmodule.iSupIndep_toSubmodule.mpr hind
    have hf := Submodule.finite_ne_bot_of_iSupIndep hInd
    have he : {j : ι | (I j).toSubmodule ≠ ⊥} = Set.univ := by
      ext j
      exact iff_true_intro fun hz ↦ j.2.ne_bot ((LieSubmodule.toSubmodule_eq_bot _).mp hz)
    rw [he] at hf
    exact Set.finite_univ_iff.mp hf
  letI : Fintype ι := Fintype.ofFinite ι
  have href : ∀ s : Finset ι, s.Nonempty → ∃ T : SemisimplePetiteReference,
      Nonempty (↥(s.sup I) ≃ₗ⁅ℝ⁆ GroupLieAlgebra 𝓘(ℝ, T.E) T.G) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      intro _
      by_cases hs : s.Nonempty
      · obtain ⟨R, ⟨e⟩⟩ := h (I i) i.property
        obtain ⟨T, ⟨f⟩⟩ := ih hs
        have hle : s.sup I ≤ ⨆ j, ⨆ (_ : j ≠ i), I j := by
          apply Finset.sup_le
          intro j hj
          have hji : j ≠ i := fun eq ↦ hi (eq ▸ hj)
          exact le_iSup_of_le j (le_iSup_of_le hji le_rfl)
        have hd : Disjoint (I i) (s.sup I) := (hind i).mono_right hle
        obtain ⟨g⟩ := exists_lieEquiv_prod_sup_of_disjoint_ideals (I i) (s.sup I) hd
        obtain ⟨U, ⟨v⟩⟩ := R.exists_prod T
        rw [Finset.sup_insert]
        exact ⟨U, ⟨g.symm.trans ((lieEquivProdCongr e f).trans v)⟩⟩
      · have he : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
        rw [he, Finset.sup_insert, Finset.sup_empty, sup_bot_eq]
        exact h (I i) i.property
  let s : Finset ι := Finset.univ
  have htop : s.sup I = ⊤ := (Finset.sup_univ_eq_iSup I).trans ht
  have hne : s.Nonempty := by
    by_contra h₀
    have hz := Finset.not_nonempty_iff_eq_empty.mp h₀
    rw [hz, Finset.sup_empty] at htop
    exact bot_ne_top htop
  have hU := href s hne
  rw [htop] at hU
  obtain ⟨U, ⟨u⟩⟩ := hU
  exact ⟨U, ⟨(LieIdeal.topEquiv (R := ℝ) (L := D)).symm.trans u⟩⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 5200000 in
/-- The one-element reference group realizes the zero Lie algebra and
has the spherical classification for its empty root family.

Blueprint: unitary_shimura.reductive_split_cartan_product
-/
theorem exists_semisimplePetiteReference_of_subsingleton
    {L : Type*} [LieRing L] [LieAlgebra ℝ L] [Subsingleton L] :
    ∃ T : SemisimplePetiteReference,
      Nonempty (L ≃ₗ⁅ℝ⁆ GroupLieAlgebra 𝓘(ℝ, T.E) T.G) := by
  let E := Fin 0 → ℝ
  let G := Multiplicative E
  let J := 𝓘(ℝ, E)
  let 𝔤 := GroupLieAlgebra J G
  letI : Subsingleton 𝔤 := inferInstanceAs (Subsingleton E)
  letI : IsKilling ℝ 𝔤 := by
    constructor
    rw [LieSubmodule.eq_bot_iff]
    intro x _
    exact Subsingleton.elim x 0
  letI : LieRing.IsNilpotent 𝔤 := inferInstance
  let a : LieSubalgebra ℝ 𝔤 := ⊤
  letI : a.IsCartanSubalgebra := inferInstanceAs ((⊤ : LieSubalgebra ℝ 𝔤).IsCartanSubalgebra)
  letI : LieModule.IsTriangularizable ℝ a 𝔤 := ⟨fun _ ↦ Subsingleton.elim _ _⟩
  letI : IsEmpty a.root := ⟨fun α ↦ a.isNonZero_coe_root α
    (funext fun x ↦ by rw [Subsingleton.elim x 0]; exact map_zero (α.1 : a →ₗ[ℝ] ℝ))⟩
  letI : IsEmpty (IsKilling.rootSystem a).EmbeddedG2 := ⟨fun S ↦ isEmptyElim S.short⟩
  let K : Subgroup G := ⊤
  let A : Subgroup G := ⊤
  let θ := splitCenterInvolution E
  let hθ := contMDiff_splitCenterInvolution E
  let hθi : ContMDiff J J ∞ θ.symm := hθ
  have hfix : cartanFixedSubgroup θ = K := by
    ext x
    exact ⟨fun _ ↦ Subgroup.mem_top x, fun _ ↦ Subsingleton.elim (θ x) x⟩
  have hA : A = Subgroup.centralizer (exponentialSubgroup (M := J) a.toSubmodule : Set G) := by
    change (⊤ : Subgroup G) = _
    symm
    apply top_unique
    intro x _
    exact Subgroup.mem_centralizer_iff.mpr fun y _ ↦ mul_comm y x
  let e : G ≃* K := (Subgroup.topEquiv : (⊤ : Subgroup G) ≃* G).symm
  have he : Continuous e := continuous_id.subtype_mk _
  obtain ⟨c, hLie, _, hei⟩ := exists_lieGroup_chartedSpace_of_compact_mulEquiv (I := J) e he
  letI : ChartedSpace E K := c
  letI : LieGroup J ∞ K := hLie
  have hK : ContMDiff J J ∞ K.subtype := hei
  have hclass : HasSphericalPetiteClassificationForNormalizedRoots (J := J) a A K θ hθ hθi := by
    intro φ hφ γ hγ
    let P := IsKilling.rootSystem a
    let Z := fun α ↦ rootCompactGenerator (I := J) (γ α) (hγ α).2.1
    obtain ⟨w, hw⟩ := exists_rootless_sphericalPetiteClassification P A K Z le_top
    let b : P.Base := Classical.choice P.nonempty_base
    exact ⟨b, w, isEmptyElim, fun α ↦ isEmptyElim α, fun α ↦ isEmptyElim α, hw b⟩
  obtain ⟨R, hR, hRi, hRθ⟩ := exists_splitCenter_faithfulCartanMatrix 0
  let U : SemisimplePetiteReference :=
    { G := G
      E := E
      V := E
      θ := θ
      smooth := hθ
      smoothInv := hθi
      involutive := inv_inv
      K := K
      fixed := hfix
      smoothK := hK
      cartan := a
      abelian := fun _ _ ↦ Subsingleton.elim _ _
      negation := fun _ ↦ Subsingleton.elim _ _
      A := A
      centralizer := hA
      index := Fin 0
      matrix := R
      smoothMatrix := ContMDiff.of_comp_isOpenEmbedding Units.isOpenEmbedding_val hR
      injectiveMatrix := hRi
      inverseTranspose := hRθ
      spherical := hclass }
  let f : L ≃ₗ⁅ℝ⁆ 𝔤 :=
    { toFun := fun _ ↦ 0
      invFun := fun _ ↦ 0
      left_inv := fun _ ↦ Subsingleton.elim _ _
      right_inv := fun _ ↦ Subsingleton.elim _ _
      map_add' := fun _ _ ↦ Subsingleton.elim _ _
      map_smul' := fun _ _ ↦ Subsingleton.elim _ _
      map_lie' := by
        intro _ _
        exact Subsingleton.elim _ _ }
  exact ⟨U, ⟨f⟩⟩

/-- The splitting Cartan in every simple ideal has one of the four
classical Cartan types.

Blueprint: unitary_shimura.reductive_split_cartan_product
-/
def HasClassicalSimpleCartanTypes
    {D : Type*} [LieRing D] [LieAlgebra ℝ D] [FiniteDimensional ℝ D]
    [IsKilling ℝ D] [LieAlgebra.IsSemisimple ℝ D]
    (a : LieSubalgebra ℝ D) [a.IsCartanSubalgebra] [LieModule.IsTriangularizable ℝ a D] : Prop :=
  ∀ (I : LieIdeal ℝ D) (_ : IsAtom I),
    let b := a.comap I.incl
    letI : IsKilling ℝ I := isKilling_ideal I
    letI : b.IsCartanSubalgebra := isCartanSubalgebra_comap_of_complementary_ideal a I Iᶜ
      (LieSubmodule.isCompl_toSubmodule.mpr (isCompl_compl (x := I)))
    letI : LieModule.IsTriangularizable ℝ b I := Langlands.RootData.isTriangularizable_comap_ideal a I
    let Q := IsKilling.rootSystem b
    ∃ (Δ : Q.Base) (t : TauCeti.DynkinType), t.Valid ∧ TauCeti.HasCartanType Q Δ t ∧
      ((∃ r, t = .A r) ∨ (∃ r, t = .B r) ∨ (∃ r, t = .C r) ∨ (∃ r, t = .D r))

/-- The whole semisimple Lie algebra of classical simple Cartan types
has a connected reference group satisfying the spherical assertion.

Blueprint: unitary_shimura.reductive_split_cartan_product
-/
theorem exists_semisimplePetiteReference_of_classicalTypes
    {D : Type*} [LieRing D] [LieAlgebra ℝ D] [FiniteDimensional ℝ D]
    [IsKilling ℝ D] [LieAlgebra.IsSemisimple ℝ D]
    (a : LieSubalgebra ℝ D) [a.IsCartanSubalgebra] [LieModule.IsTriangularizable ℝ a D]
    (h : HasClassicalSimpleCartanTypes a) :
    ∃ T : SemisimplePetiteReference,
      Nonempty (D ≃ₗ⁅ℝ⁆ GroupLieAlgebra 𝓘(ℝ, T.E) T.G) := by
  classical
  cases subsingleton_or_nontrivial D with
  | inl hD =>
    letI := hD
    exact exists_semisimplePetiteReference_of_subsingleton
  | inr hD =>
    letI := hD
    apply exists_semisimplePetiteReference_of_simpleIdeals
    intro I hI
    let b := a.comap I.incl
    letI : IsKilling ℝ I := isKilling_ideal I
    letI : b.IsCartanSubalgebra := isCartanSubalgebra_comap_of_complementary_ideal a I Iᶜ
      (LieSubmodule.isCompl_toSubmodule.mpr (isCompl_compl (x := I)))
    letI : LieModule.IsTriangularizable ℝ b I := Langlands.RootData.isTriangularizable_comap_ideal a I
    letI : LieAlgebra.IsSimple ℝ I := LieAlgebra.IsSemisimple.isSimple_of_isAtom I hI
    obtain ⟨Δ, t, hvalid, htype, hcl⟩ := h I hI
    obtain ⟨T, u, _⟩ := exists_semisimplePetiteReference_of_classicalSimpleCartan b Δ hvalid htype hcl
    exact ⟨T, ⟨u⟩⟩

end Langlands.RealCoveringGroups
