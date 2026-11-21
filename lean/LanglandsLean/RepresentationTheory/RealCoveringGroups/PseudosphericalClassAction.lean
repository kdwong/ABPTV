import LanglandsLean.RepresentationTheory.RealCoveringGroups.PseudosphericalWeylInvariance
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CentralCharacterClasses
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CentralCharacterExtensionCount
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ConnectedCoverCenter
import Mathlib.Algebra.Group.Action.TransferInstance

/-!
# The character action on genuine pseudospherical isomorphism classes

The home assertion is `unitary_shimura.pseudospherical_weyl_invariance`, in
`RepresentationTheory.RealCoveringGroups`. The objects are the existing `FDRep`
representations satisfying genuineness and the existing `IsPseudosphericalMType`.
Their isomorphism classes are the quotient of that full subcategory by
`CategoryTheory.isIsomorphicSetoid`. The central-character bijection transports
the quotient-character action to those actual classes. Identity and composition
are the laws of `MulAction`; the specification proves the stated central-character
formula and unique transitivity, without a nonemptiness assumption.

The original normalized root family, integrating maps, covering projection,
prescribed endpoints, and metaplectic nonfactorization predicate are retained.
The algebraic comparison hypotheses remain explicit. This action does not certify
the separate root-length classification or the full Weyl identification.
-/

noncomputable section
open CategoryTheory
open LieAlgebra LieModule
open scoped Manifold ContDiff

namespace Langlands.RealCoveringGroups

section QuotientAction

variable {D Q : Type*} [Group D] [Group Q]
  (P₀ : ObjectProperty (FDRep ℂ D)) (q : Subgroup.center D →* Q)

local notation "Classes" => Quotient (CategoryTheory.isIsomorphicSetoid (ObjectProperty.FullSubcategory P₀))

set_option quotPrecheck false in
/-- A quotient-character action on representation classes with the prescribed
central characters and unique transport between any two classes.

Deliberately unmarked: this predicate expresses one clause of the specification
linked below, rather than a separate mathematical assertion. -/
def QuotientCharacterActionOnClasses : Prop :=
  ∃ (χ : Classes → (Subgroup.center D →* ℂˣ))
    (act : (Q →* ℂˣ) →* Equiv.Perm Classes),
    (∀ π : ObjectProperty.FullSubcategory P₀, HasCentralCharacter π.obj.ρ (χ (Quotient.mk _ π))) ∧
    (∀ ξ x, χ (act ξ x) = χ x * ξ.comp q) ∧
    ∀ x y : Classes, ∃! ξ : Q →* ℂˣ, act ξ x = y

set_option quotPrecheck false in
private theorem quotientCharacterActionOnClasses_of_mulAction
    [MulAction (Q →* ℂˣ) Classes] (χ : Classes → (Subgroup.center D →* ℂˣ))
    (hχ : ∀ π : ObjectProperty.FullSubcategory P₀, HasCentralCharacter π.obj.ρ (χ (Quotient.mk _ π)))
    (hact : ∀ (ξ : Q →* ℂˣ) (x : Classes), χ (ξ • x) = χ x * ξ.comp q)
    (htrans : ∀ x y : Classes, ∃! ξ : Q →* ℂˣ, ξ • x = y) :
    QuotientCharacterActionOnClasses P₀ q :=
  ⟨χ, MulAction.toPermHom _ _, hχ, hact, htrans⟩

end QuotientAction

set_option backward.isDefEq.respectTransparency false

variable {EG HG G E : Type*}
  [NormedAddCommGroup EG] [NormedSpace ℝ EG] [CompleteSpace EG]
  [FiniteDimensional ℝ EG] [TopologicalSpace HG]
  {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G]
  [BoundarylessManifold IG G] [T2Space G]
  [Group E] [TopologicalSpace E]
  {C : RealCoveringGroup.AlgebraicDoubleCover G E} {B K M : Subgroup G}
  {EK HK : Type*} [NormedAddCommGroup EK] [NormedSpace ℝ EK]
  [TopologicalSpace HK] {IK : ModelWithCorners ℝ EK HK}
  [ChartedSpace HK (C.preimage K)] [LieGroup IK ∞ (C.preimage K)]
  [CompactSpace (C.preimage K)]
  {θ : MulAut G} {hθ : ContMDiff IG IG ∞ θ}
  {hθi : ContMDiff IG IG ∞ θ.symm}
  {EA HA : Type*} [NormedAddCommGroup EA] [NormedSpace ℝ EA]
  [CompleteSpace EA] [TopologicalSpace HA] {IA : ModelWithCorners ℝ EA HA}
  [ChartedSpace HA (borelThetaIntersection θ B)]
  [LieGroup IA ∞ (borelThetaIntersection θ B)]

local instance : LieGroup IG (minSmoothness ℝ 3) G :=
  LieGroup.of_le (n := ∞) (by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact ENat.LEInfty.out)

local instance : FiniteDimensional ℝ (GroupLieAlgebra IG G) := by
  change FiniteDimensional ℝ EG
  infer_instance

variable {a : LieSubalgebra ℝ (GroupLieAlgebra IG G)} [a.IsCartanSubalgebra]
  {φ : a.root → (SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ GroupLieAlgebra IG G)}
  {γ : a.root → ℝ → C.preimage K}
  (hR : IsNormalizedRootFamily (IG := IG) (IK := IK) (IA := IA)
    C B K M θ hθ hθi a φ γ)
  (hp : IsCoveringMap (C.proj : E → G))
  (hi : ContMDiff IK IG ∞ (C.proj.comp (C.preimage K).subtype))
  (f : a.root → (RealCoveringGroup.RealSL 2 →* G))
  (hf : ∀ α, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) IG ∞ (f α))
  (hdf : ∀ α (X : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ × ℝ) (RealCoveringGroup.RealSL 2)),
    mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) IG (f α) 1 X = φ α (sl2TangentLieEquiv X))
  (F : a.root → ((Sl2UniversalCover ⧸ sl2FourPiSubgroup) →* E))
  (hd : ∀ α, C.proj.comp (F α) = (f α).comp sl2DoubleCover.proj)
  {EE HE : Type*} [NormedAddCommGroup EE] [NormedSpace ℝ EE]
  [TopologicalSpace HE] {IE : ModelWithCorners ℝ EE HE} [ChartedSpace HE E]
  (hF : ∀ α, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) IE ∞ (F α))
  [IsTopologicalGroup E] [LieAlgebra.HasCentralRadical ℝ (GroupLieAlgebra IG G)]
  [Finite (C.preimage M)]
  (ha : ∀ h : a, mulAutDifferential θ hθ hθi
    (h : GroupLieAlgebra IG G) = -(h : GroupLieAlgebra IG G))
  (hAcomm : ∀ u v : borelThetaIntersection θ B, Commute (u : G) (v : G))

include hR hp hi hf hdf hd hF ha hAcomm

set_option quotPrecheck false
local notation "D" => C.preimage M
local notation "R" => {α : a.root // ¬ IsMetaplecticRankOneMap
  (IS := 𝓘(ℝ, ℝ × ℝ × ℝ)) (IE := IE) sl2DoubleCover (F α)}
local notation "m" => (fun α : R ↦
  (⟨prescribedRootElements hR α.1,
    (prescribedRootElements_sq_eq_one_and_mem_center_of_not_metaplectic
      hR hp hi f hf hdf F hd hF ha hAcomm α.1 α.2).2⟩ : Subgroup.center D))
local notation "P" => (fun π : FDRep ℂ D ↦
  (preimageCover C M).IsGenuine π.ρ ∧ IsPseudosphericalMType hR π.ρ :
  ObjectProperty (FDRep ℂ D))
local notation "S" => Set.ofPred (fun χ : Subgroup.center D →* ℂˣ ↦
  (χ ⟨(preimageCover C M).z, z_mem_center (preimageCover C M)⟩ : ℂ) = -1 ∧
    ∀ α : R, χ (m α) = 1)
local notation "Z₀" => Subgroup.map (preimageCover C M).proj (Subgroup.center D)
local notation "pZ" => (preimageCover C M).proj.subgroupMap (Subgroup.center D)
local notation "H₀" => Subgroup.closure (Set.range (fun α : R ↦ pZ (m α)))
local notation "Q" => Z₀ ⧸ H₀
local notation "X" => Quotient (isIsomorphicSetoid (ObjectProperty.FullSubcategory P))

omit [Finite (C.preimage M)] in
open scoped IsMulCommutative in
private theorem pseudospherical_iff_central_character (π : FDRep ℂ D) :
    P π ↔ Representation.IsIrreducible π.ρ ∧ ∃ χ : S, HasCentralCharacter π.ρ χ.1 := by
  have : IsMulCommutative M := IsMulCommutative.of_comm fun u v ↦ by
    have hu : (u : G) ∈ compactCartanIntersection θ B := hR.2.1 ▸ u.property
    have hv : (v : G) ∈ compactCartanIntersection θ B := hR.2.1 ▸ v.property
    exact Subtype.ext ((hAcomm ⟨u, hu.1⟩ ⟨v, hv.1⟩).eq)
  constructor
  · rintro ⟨hgen, hps⟩
    have : Representation.IsIrreducible π.ρ := hps.1
    have he := (isPseudosphericalMType_iff_nonmetaplectic_eq_one
      hR hp hi f hf hdf F hd hF π.ρ hgen).mp hps
    exact ⟨he.1, (exists_central_character_iff (preimageCover C M) m π).mpr
      ⟨hgen, fun α ↦ he.2 α.1 α.2⟩⟩
  · rintro ⟨hirr, hχ⟩
    have : Representation.IsIrreducible π.ρ := hirr
    obtain ⟨hgen, htriv⟩ :=
      (exists_central_character_iff (preimageCover C M) m π).mp hχ
    refine ⟨hgen, (isPseudosphericalMType_iff_nonmetaplectic_eq_one
      hR hp hi f hf hdf F hd hF π.ρ hgen).mpr ?_⟩
    exact ⟨hirr, fun α hα ↦ htriv ⟨α, hα⟩⟩

open scoped IsMulCommutative in
/-- The actual genuine pseudospherical isomorphism classes are in bijection with
their genuine central characters trivial on all nonmetaplectic endpoints.

Deliberately unmarked: this bijection is an auxiliary construction for the
character-action theorem linked below. -/
def pseudosphericalCentralCharacterEquiv : X ≃ S := by
  let : Fintype D := Fintype.ofFinite _
  have : IsMulCommutative M := IsMulCommutative.of_comm fun u v ↦ by
    have hu : (u : G) ∈ compactCartanIntersection θ B := hR.2.1 ▸ u.property
    have hv : (v : G) ∈ compactCartanIntersection θ B := hR.2.1 ▸ v.property
    exact Subtype.ext ((hAcomm ⟨u, hu.1⟩ ⟨v, hv.1⟩).eq)
  exact centralCharacterEquiv (preimageCover C M) P S (fun _ hχ ↦ hχ.1)
    (pseudospherical_iff_central_character hR hp hi f hf hdf F hd hF ha hAcomm)

open scoped IsMulCommutative in
/-- The characters of the original quotient act on the actual isomorphism classes
by the uniquely determined central-character twist.

Deliberately unmarked: the mathematical assertion and its laws are linked through
the character-action specification below. -/
@[instance_reducible]
def pseudosphericalClassAction : MulAction (Q →* ℂˣ) X := by
  have : IsMulCommutative M := IsMulCommutative.of_comm fun u v ↦ by
    have hu : (u : G) ∈ compactCartanIntersection θ B := hR.2.1 ▸ u.property
    have hv : (v : G) ∈ compactCartanIntersection θ B := hR.2.1 ▸ v.property
    exact Subtype.ext ((hAcomm ⟨u, hu.1⟩ ⟨v, hv.1⟩).eq)
  letI : MulAction (Q →* ℂˣ) S := quotientCharacterAction (preimageCover C M) m
  exact (pseudosphericalCentralCharacterEquiv
    hR hp hi f hf hdf F hd hF ha hAcomm).mulAction (Q →* ℂˣ)

open scoped IsMulCommutative in
/-- The class action has the specified central-character formula and is free and
pairwise transitive. The set of classes is allowed to be empty. -/
theorem pseudosphericalClassAction_spec :
    let e := pseudosphericalCentralCharacterEquiv hR hp hi f hf hdf F hd hF ha hAcomm
    letI := pseudosphericalClassAction hR hp hi f hf hdf F hd hF ha hAcomm
    (∀ π : ObjectProperty.FullSubcategory P,
      HasCentralCharacter π.obj.ρ (e (Quotient.mk _ π)).1) ∧
    (∀ (η : Q →* ℂˣ) (x : X),
      (e (η • x)).1 = (e x).1 * η.comp ((QuotientGroup.mk' H₀).comp pZ)) ∧
      ∀ x y : X, ∃! η : Q →* ℂˣ, η • x = y := by
  let : Fintype D := Fintype.ofFinite _
  have : IsMulCommutative M := IsMulCommutative.of_comm fun u v ↦ by
    have hu : (u : G) ∈ compactCartanIntersection θ B := hR.2.1 ▸ u.property
    have hv : (v : G) ∈ compactCartanIntersection θ B := hR.2.1 ▸ v.property
    exact Subtype.ext ((hAcomm ⟨u, hu.1⟩ ⟨v, hv.1⟩).eq)
  let : MulAction (Q →* ℂˣ) S := quotientCharacterAction (preimageCover C M) m
  let e := pseudosphericalCentralCharacterEquiv hR hp hi f hf hdf F hd hF ha hAcomm
  let := e.mulAction (Q →* ℂˣ)
  refine ⟨?_, ?_, ?_⟩
  · intro π
    exact centralCharacterEquiv_hasCentralCharacter (preimageCover C M) P S
      (fun _ hχ ↦ hχ.1)
      (pseudospherical_iff_central_character hR hp hi f hf hdf F hd hF ha hAcomm) π
  · intro η x
    change (e (e.symm (η • e x))).1 = (e x).1 * η.comp ((QuotientGroup.mk' H₀).comp pZ)
    rw [e.apply_symm_apply]
    rfl
  · intro x y
    obtain ⟨η, hη, huniq⟩ :=
      existsUnique_quotientCharacterAction_smul (preimageCover C M) m (e x) (e y)
    refine ⟨η, ?_, fun ζ hζ ↦ huniq ζ ?_⟩
    · apply e.injective
      change e (e.symm (η • e x)) = e y
      exact (e.apply_symm_apply _).trans hη
    · have h := congrArg e hζ
      change e (e.symm (ζ • e x)) = e y at h
      exact (e.apply_symm_apply _).symm.trans h

open scoped IsMulCommutative in
/-- The quotient-character action on the classes of genuine pseudospherical
representations of a fixed normalized family. -/
theorem pseudosphericalQuotientCharacterActionOnClasses :
    QuotientCharacterActionOnClasses P ((QuotientGroup.mk' H₀).comp pZ) := by
  let e := pseudosphericalCentralCharacterEquiv hR hp hi f hf hdf F hd hF ha hAcomm
  let := pseudosphericalClassAction hR hp hi f hf hdf F hd hF ha hAcomm
  have h := pseudosphericalClassAction_spec hR hp hi f hf hdf F hd hF ha hAcomm
  exact quotientCharacterActionOnClasses_of_mulAction P _
    (fun x ↦ (e x).1) h.1 h.2.1 h.2.2

open scoped IsMulCommutative in
/-- If the lifted nonmetaplectic endpoints generate a subgroup omitting
the kernel involution, the genuine pseudospherical classes are counted by
the quotient by the projected nonmetaplectic endpoints.

Blueprint: unitary_shimura.pseudospherical_class_count
-/
theorem natCard_pseudosphericalClasses
    (hε : (⟨(preimageCover C M).z, z_mem_center (preimageCover C M)⟩ : Subgroup.center D)
      ∉ Subgroup.closure (Set.range m)) :
    Nat.card X = Nat.card Q := by
  have : IsMulCommutative M := IsMulCommutative.of_comm fun u v ↦ by
    have hu : (u : G) ∈ compactCartanIntersection θ B := hR.2.1 ▸ u.property
    have hv : (v : G) ∈ compactCartanIntersection θ B := hR.2.1 ▸ v.property
    exact Subtype.ext ((hAcomm ⟨u, hu.1⟩ ⟨v, hv.1⟩).eq)
  exact (Nat.card_congr (pseudosphericalCentralCharacterEquiv
    hR hp hi f hf hdf F hd hF ha hAcomm)).trans
      (natCard_specifiedCentralCharacters (preimageCover C M) m hε)

/-- If one nonmetaplectic endpoint projects to a nonidentity central element
and the compact normalizer transports its root to every nonmetaplectic root,
then the lifted endpoints generate a subgroup omitting the kernel involution.

Blueprint: unitary_shimura.transported_root_rotations
-/
theorem kernel_not_mem_of_central_transported_endpoints [PreconnectedSpace E] [T2Space E]
    (α₀ : R)
    (hZ : C.proj ((m α₀ : D) : E) ∈ Subgroup.center G)
    (hne : C.proj ((m α₀ : D) : E) ≠ 1)
    (htrans : ∀ α : R, ∃ (x : C.preimage K) (w : a ≃ₗ[ℝ] a),
      (∀ h : a, α₀.1.1 h = α.1.1 (w h)) ∧
      ∀ h : a,
        LieGroups.lieAdjoint (I := IG) (C.proj (x : E)) (h : GroupLieAlgebra IG G) =
          (w h : GroupLieAlgebra IG G)) :
    (⟨(preimageCover C M).z, z_mem_center (preimageCover C M)⟩ : Subgroup.center D) ∉
      Subgroup.closure (Set.range m) := by
  classical
  have hZ' : (γ α₀.1 Real.pi : E) ∈ Subgroup.center E := by
    rw [center_eq_preimage_center_of_preconnected C]
    exact hZ
  have hsq (α : R) : (m α)^2 = 1 := by
    rw [pow_two]
    apply Subtype.ext
    exact (pow_two (prescribedRootElements hR α.1)).symm.trans
      (prescribedRootElements_sq_eq_one_and_mem_center_of_not_metaplectic
        hR hp hi f hf hdf F hd hF ha hAcomm α.1 α.2).1
  have hsame (α : R) : m α = m α₀ := by
    obtain ⟨x, w, hw, hAa⟩ := htrans α
    have hc : (x : E) * (γ α₀.1 Real.pi : E) * (x : E)⁻¹ = (γ α₀.1 Real.pi : E) := by
      rw [(Subgroup.mem_center_iff.mp hZ') (x : E), mul_assoc, mul_inv_cancel, mul_one]
    apply Subtype.ext
    apply Subtype.ext
    change (γ α.1 Real.pi : E) = (γ α₀.1 Real.pi : E)
    rcases normalizedRootRotation_conj_eq_or_reverse_of_root_transport hR hp hi ha
      x α₀.1 α.1 w hw hAa with heq | hrev
    · exact (heq Real.pi).symm.trans hc
    · have hinv : (m α)⁻¹ = m α := inv_eq_of_mul_eq_one_right
        (by rw [← pow_two]; exact hsq α)
      have hneg : (γ α.1 (-Real.pi) : E) = (γ α.1 Real.pi : E) :=
        (congrArg (fun k : C.preimage K ↦ (k : E))
          ((hR.2.2.2.2.2 α.1).2.1.map_neg Real.pi)).trans
            (congrArg (fun t : Subgroup.center D ↦ ((t : D) : E)) hinv)
      exact (hrev Real.pi |>.trans hneg).symm.trans hc
  let ε : Subgroup.center D := ⟨(preimageCover C M).z, z_mem_center (preimageCover C M)⟩
  let p : Subgroup.center D →* G := C.proj.comp ((D).subtype.comp (Subgroup.center D).subtype)
  have hpε : p ε = 1 := C.proj_z
  have hε : ε ≠ 1 := fun h ↦ C.z_ne_one (congrArg (fun t : Subgroup.center D ↦ ((t : D) : E)) h)
  have hm₀ : m α₀ ≠ 1 := fun h ↦ hne ((congrArg p h).trans p.map_one)
  have hord : orderOf (m α₀) = 2 := orderOf_eq_prime (hsq α₀) hm₀
  have hle : Subgroup.closure (Set.range m) ≤ Subgroup.zpowers (m α₀) := by
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨α, rfl⟩
    rw [hsame α]
    exact Subgroup.mem_zpowers (m α₀)
  intro hz
  have hz' : ε ∈ Subgroup.zpowers (m α₀) := hle hz
  rw [(isOfFinOrder_of_finite (m α₀)).mem_zpowers_iff_mem_range_orderOf, hord] at hz'
  obtain ⟨i, hi, he⟩ := Finset.mem_image.mp hz'
  have hi' : i < 2 := Finset.mem_range.mp hi
  interval_cases i
  · exact hε (by simpa only [pow_zero] using he.symm)
  · exact hne ((congrArg p (by simpa only [pow_one] using he : m α₀ = ε)).trans hpε)

open scoped IsMulCommutative in
/-- If the projected nonmetaplectic endpoints generate a subgroup containing
the base center, the central characters agree on the global center of the
connected cover.

Blueprint: unitary_shimura.pseudospherical_class_count
-/
theorem pseudosphericalCentralCharacters_common_globalRestriction
    [PreconnectedSpace E] [T2Space E]
    (hZ : Subgroup.center G ≤
      Subgroup.closure (Set.range (fun α : R ↦ C.proj ((m α : D) : E)))) :
    let e := pseudosphericalCentralCharacterEquiv hR hp hi f hf hdf F hd hF ha hAcomm
    ∃ j : Subgroup.center E →* Subgroup.center D,
      (∀ x, (((j x : D) : E)) = (x : E)) ∧
      ∀ x y : X, (e x).1.comp j = (e y).1.comp j := by
  have : IsMulCommutative M := IsMulCommutative.of_comm fun u v ↦ by
    have hu : (u : G) ∈ compactCartanIntersection θ B := hR.2.1 ▸ u.property
    have hv : (v : G) ∈ compactCartanIntersection θ B := hR.2.1 ▸ v.property
    exact Subtype.ext ((hAcomm ⟨u, hu.1⟩ ⟨v, hv.1⟩).eq)
  let i := M.subtype.comp (Subgroup.subtype Z₀)
  have hmap : (H₀).map i =
      Subgroup.closure (Set.range (fun α : R ↦ C.proj ((m α : D) : E))) := by
    rw [MonoidHom.map_closure]
    congr 1
    exact (Set.range_comp i (fun α : R ↦ pZ (m α))).symm
  have hEM : Subgroup.center E ≤ D := by
    rw [center_eq_preimage_center_of_preconnected C]
    intro x hx
    have hx' : C.proj x ∈ (H₀).map i := hmap.symm ▸ hZ hx
    obtain ⟨y, _, hy⟩ := Subgroup.mem_map.mp hx'
    change C.proj x ∈ M
    rw [← hy]
    exact (y : M).property
  let j := (Subgroup.inclusion hEM).codRestrict (Subgroup.center D) (fun x ↦ by
    rw [Subgroup.mem_center_iff]
    intro y
    exact Subtype.ext ((Subgroup.mem_center_iff.mp x.property) (y : E)))
  refine ⟨j, fun _ ↦ rfl, ?_⟩
  intro x y
  apply MonoidHom.ext
  intro w
  have hw : C.proj (w : E) ∈ Subgroup.center G :=
    (SetLike.ext_iff.mp (center_eq_preimage_center_of_preconnected C) (w : E)).mp w.property
  have hpw : i (pZ (j w)) ∈ (H₀).map i := hmap.symm ▸ hZ hw
  obtain ⟨v, hv, he⟩ := Subgroup.mem_map.mp hpw
  have hii : Function.Injective i :=
    Subtype.val_injective.comp Subtype.val_injective
  have hm : pZ (j w) ∈ H₀ := hii he ▸ hv
  exact specifiedCentralCharacters_eq_of_mem_projectedEndpoints (preimageCover C M) m
    ((pseudosphericalCentralCharacterEquiv hR hp hi f hf hdf F hd hF ha hAcomm) x)
    ((pseudosphericalCentralCharacterEquiv hR hp hi f hf hdf F hd hF ha hAcomm) y) (j w) hm

open scoped IsMulCommutative in
/-- A genuine character of a subgroup of the Cartan center occurs on a
pseudospherical class exactly when it is trivial on the intersection with
the subgroup generated by the nonmetaplectic endpoints. In that case the
number of classes is the index of the subgroup generated by the two subgroups.

Blueprint: unitary_shimura.pseudospherical_class_count
-/
theorem pseudosphericalCentralCharacter_restriction_fiber
    (H : Subgroup (Subgroup.center D))
    (hε : (⟨(preimageCover C M).z, z_mem_center (preimageCover C M)⟩ : Subgroup.center D) ∈ H)
    (χ : H →* ℂˣ)
    (hχ : (χ ⟨⟨(preimageCover C M).z, z_mem_center (preimageCover C M)⟩, hε⟩ : ℂ) = -1) :
    let L := Subgroup.closure (Set.range m)
    let e := pseudosphericalCentralCharacterEquiv hR hp hi f hf hdf F hd hF ha hAcomm
    let compatible := ∀ h : H, (h : Subgroup.center D) ∈ L → χ h = 1
    ((∃ x : X, (e x).1.comp H.subtype = χ) ↔ compatible) ∧
      (compatible → Nat.card {x : X // (e x).1.comp H.subtype = χ} =
        Nat.card ((Subgroup.center D) ⧸ (H ⊔ L))) := by
  let L := Subgroup.closure (Set.range m)
  let e := pseudosphericalCentralCharacterEquiv hR hp hi f hf hdf F hd hF ha hAcomm
  let ε : Subgroup.center D := ⟨(preimageCover C M).z, z_mem_center (preimageCover C M)⟩
  let T := {ψ : Subgroup.center D →* ℂˣ // ψ.comp H.subtype = χ ∧ L ≤ ψ.ker}
  have hker (x : X) : L ≤ (e x).1.ker := by
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨α, rfl⟩
    exact (e x).property.2 α
  have hspec (ψ : T) : ψ.val ∈ S := by
    refine ⟨?_, fun α ↦ ψ.property.2 (Subgroup.subset_closure ⟨α, rfl⟩)⟩
    have h := DFunLike.congr_fun ψ.property.1 (⟨ε, hε⟩ : H)
    exact (congrArg Units.val h).trans hχ
  let E' : {x : X // (e x).1.comp H.subtype = χ} ≃ T :=
    { toFun := fun x ↦ ⟨(e x.val).1, x.property, hker x.val⟩
      invFun := fun ψ ↦ ⟨e.symm ⟨ψ.val, hspec ψ⟩, by rw [e.apply_symm_apply]; exact ψ.property.1⟩
      left_inv := fun x ↦ by
        apply Subtype.ext
        exact e.symm_apply_apply x.val
      right_inv := fun ψ ↦ by
        apply Subtype.ext
        change (e (e.symm (⟨ψ.val, hspec ψ⟩ : S))).1 = ψ.val
        rw [e.apply_symm_apply] }
  let : Finite (Subgroup.center D) := Finite.of_injective Subtype.val Subtype.val_injective
  refine ⟨?_, fun h ↦ (Nat.card_congr E').trans (natCard_character_extensions_trivial_on H L χ h)⟩
  constructor
  · rintro ⟨x, hx⟩
    exact (exists_character_extension_trivial_on_iff H L χ).mp ⟨(e x).1, hx, hker x⟩
  · intro h
    obtain ⟨ψ, hψH, hψL⟩ := (exists_character_extension_trivial_on_iff H L χ).mpr h
    let x := E'.symm ⟨ψ, hψH, hψL⟩
    exact ⟨x.val, x.property⟩


open scoped IsMulCommutative in
/-- Once the global center is contained in the covering Cartan, a genuine
character of the global center occurs precisely when it is trivial on its
intersection with the subgroup generated by the lifted nonmetaplectic
endpoints. The nonempty fiber is counted by the index of the subgroup
generated by those endpoints and the global center.

Blueprint: unitary_shimura.pseudospherical_class_count
-/
theorem pseudosphericalCentralCharacter_globalRestriction_fiber
    (hEM : Subgroup.center E ≤ D) (χ : Subgroup.center E →* ℂˣ)
    (hχ : (χ ⟨C.z, z_mem_center C⟩ : ℂ) = -1) :
    let j := (Subgroup.inclusion hEM).codRestrict (Subgroup.center D) (fun x ↦ by
      rw [Subgroup.mem_center_iff]
      intro y
      exact Subtype.ext ((Subgroup.mem_center_iff.mp x.property) (y : E)))
    let L := Subgroup.closure (Set.range m)
    let e := pseudosphericalCentralCharacterEquiv hR hp hi f hf hdf F hd hF ha hAcomm
    let compatible := ∀ z : Subgroup.center E, j z ∈ L → χ z = 1
    ((∃ x : X, (e x).1.comp j = χ) ↔ compatible) ∧
      (compatible → Nat.card {x : X // (e x).1.comp j = χ} =
        Nat.card ((Subgroup.center D) ⧸ (j.range ⊔ L))) := by
  intro j L e compatible
  have hj : Function.Injective j := fun _ _ h ↦ Subtype.ext
    (congrArg (fun u : Subgroup.center D ↦ ((u : D) : E)) h)
  let b := MonoidHom.ofInjective hj
  have hju (u : j.range) : j (b.symm u) = (u : Subgroup.center D) :=
    MonoidHom.apply_ofInjective_symm hj u
  let z : Subgroup.center E := ⟨C.z, z_mem_center C⟩
  let ε : Subgroup.center D := ⟨(preimageCover C M).z, z_mem_center (preimageCover C M)⟩
  have hz : j z = ε := rfl
  have hε : ε ∈ j.range := ⟨z, hz⟩
  let χH := χ.comp b.symm.toMonoidHom
  have hbz : b z = (⟨ε, hε⟩ : j.range) := Subtype.ext hz
  have hχH : (χH ⟨ε, hε⟩ : ℂ) = -1 := by
    change (χ (b.symm ⟨ε, hε⟩) : ℂ) = -1
    rw [← hbz, b.symm_apply_apply]
    exact hχ
  have hcomp : (∀ h : j.range, (h : Subgroup.center D) ∈ L → χH h = 1) ↔ compatible := by
    constructor
    · intro h u hu
      have he := h (b u) hu
      change χ (b.symm (b u)) = 1 at he
      rwa [b.symm_apply_apply] at he
    · intro h u hu
      apply h (b.symm u)
      rw [hju]
      exact hu
  have heq (x : X) : (e x).1.comp j.range.subtype = χH ↔ (e x).1.comp j = χ := by
    constructor
    · intro h
      apply MonoidHom.ext
      intro u
      have he := DFunLike.congr_fun h (b u)
      change (e x).1 (j u) = χ (b.symm (b u)) at he
      rwa [b.symm_apply_apply] at he
    · intro h
      apply MonoidHom.ext
      intro u
      have he := DFunLike.congr_fun h (b.symm u)
      change (e x).1 (j (b.symm u)) = χ (b.symm u) at he
      rwa [hju] at he
  have h := pseudosphericalCentralCharacter_restriction_fiber hR hp hi f hf hdf F hd hF
    ha hAcomm j.range hε χH hχH
  refine ⟨?_, ?_⟩
  · exact (exists_congr heq).symm.trans (h.1.trans hcomp)
  · intro hc
    let E' : {x : X // (e x).1.comp j = χ} ≃ {x : X // (e x).1.comp j.range.subtype = χH} :=
      { toFun := fun x ↦ ⟨x.val, (heq x.val).mpr x.property⟩
        invFun := fun x ↦ ⟨x.val, (heq x.val).mp x.property⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    exact (Nat.card_congr E').trans (h.2 (hcomp.mpr hc))

open scoped IsMulCommutative in
/-- Suppose the global covering center and the subgroup generated by the
nonmetaplectic endpoints generate the Cartan center and intersect trivially.
Then restriction gives a bijection on genuine pseudospherical classes, with
the stated central scalar on every representative.

Blueprint: unitary_shimura.pseudospherical_global_center_restriction
-/
theorem exists_pseudosphericalGlobalCentralCharacterEquiv
    (hEM : Subgroup.center E ≤ D) :
    let j := (Subgroup.inclusion hEM).codRestrict (Subgroup.center D) (fun x ↦ by
      rw [Subgroup.mem_center_iff]
      intro y
      exact Subtype.ext ((Subgroup.mem_center_iff.mp x.property) (y : E)))
    let L := Subgroup.closure (Set.range m)
    j.range ⊔ L = ⊤ → j.range ⊓ L = ⊥ →
      ∃ e : X ≃ {χ : Subgroup.center E →* ℂˣ | χ ⟨C.z, z_mem_center C⟩ = -1},
        ∀ (π : ObjectProperty.FullSubcategory P) (z : Subgroup.center E) (v : π.obj),
          π.obj.ρ (j z : D) v = (((e (Quotient.mk _ π)).1 z : ℂ) • v) := by
  classical
  intro j L hsup hinf
  let ε : Subgroup.center E := ⟨C.z, z_mem_center C⟩
  let T := {χ : Subgroup.center E →* ℂˣ | χ ε = -1}
  let e₀ := pseudosphericalCentralCharacterEquiv hR hp hi f hf hdf F hd hF ha hAcomm
  let r : X → T := fun x ↦ ⟨(e₀ x).1.comp j, Units.ext (e₀ x).property.1⟩
  have hcard (χ : T) : Nat.card {x : X // (e₀ x).1.comp j = χ.val} = 1 := by
    have hc (z : Subgroup.center E) (hz : j z ∈ L) : χ.val z = 1 := by
      have hz' : j z ∈ j.range ⊓ L := ⟨⟨z, rfl⟩, hz⟩
      rw [hinf, Subgroup.mem_bot] at hz'
      have hz₁ : z = 1 := Subtype.ext
        (congrArg (fun w : Subgroup.center D ↦ ((w : D) : E)) hz')
      rw [hz₁, map_one]
    have hr := (pseudosphericalCentralCharacter_globalRestriction_fiber
      hR hp hi f hf hdf F hd hF ha hAcomm hEM χ.val
        (congrArg Units.val χ.property)).2 hc
    change Nat.card {x : X // (e₀ x).1.comp j = χ.val} =
      Nat.card ((Subgroup.center D) ⧸ (j.range ⊔ L)) at hr
    rw [hr, hsup]
    exact Nat.card_eq_one_iff_unique.mpr ⟨QuotientGroup.subsingleton_quotient_top, ⟨1⟩⟩
  have hb : Function.Bijective r := by
    constructor
    · intro x y hxy
      have hc := (Nat.card_eq_one_iff_unique.mp (hcard (r x))).1
      exact congrArg Subtype.val (hc.allEq
        (⟨x, rfl⟩ : {w : X // (e₀ w).1.comp j = (r x).val})
        ⟨y, congrArg Subtype.val hxy.symm⟩)
    · intro χ
      obtain ⟨x⟩ := (Nat.card_eq_one_iff_unique.mp (hcard χ)).2
      exact ⟨x.val, Subtype.ext x.property⟩
  refine ⟨Equiv.ofBijective r hb, ?_⟩
  intro π z v
  exact (pseudosphericalClassAction_spec hR hp hi f hf hdf F hd hF ha hAcomm).1 π (j z) v


open scoped IsMulCommutative in
/-- If every normalized rank-one map is metaplectic, global central
restriction is a bijection on genuine pseudospherical classes.

Blueprint: unitary_shimura.pseudospherical_global_center_all_metaplectic
-/
theorem exists_pseudosphericalGlobalCentralCharacterEquiv_of_all_metaplectic
    [T2Space E] [ConnectedSpace E] (hEM : Subgroup.center E ≤ D)
    (hall : ∀ α, IsMetaplecticRankOneMap
      (IS := 𝓘(ℝ, ℝ × ℝ × ℝ)) (IE := IE) sl2DoubleCover (F α)) :
    let j := (Subgroup.inclusion hEM).codRestrict (Subgroup.center D) (fun x ↦ by
      rw [Subgroup.mem_center_iff]
      intro y
      exact Subtype.ext ((Subgroup.mem_center_iff.mp x.property) (y : E)))
    ∃ e : X ≃ {χ : Subgroup.center E →* ℂˣ | χ ⟨C.z, z_mem_center C⟩ = -1},
      ∀ (π : ObjectProperty.FullSubcategory P) (z : Subgroup.center E) (v : π.obj),
        π.obj.ρ (j z : D) v = (((e (Quotient.mk _ π)).1 z : ℂ) • v) := by
  intro j
  have hsq (α : a.root) : (prescribedRootElements hR α : E) ^ 2 ≠ 1 := by
    have he := (prescribedRootElements_sq_eq_kernel_iff_isMetaplectic
      hR hp hi f hf hdf F hd hF α).mpr (hall α)
    change ((prescribedRootElements hR α ^ 2 : D) : E) ≠ 1
    rw [he]
    exact C.z_ne_one
  have hj : j.range = ⊤ := by
    apply top_unique
    intro x _
    refine ⟨⟨((x : D) : E), coveringCartan_center_le_global_center_of_endpoint_squares
      hR hp hi ha hAcomm hsq x⟩, ?_⟩
    exact Subtype.ext (Subtype.ext rfl)
  have hL : Subgroup.closure (Set.range m) = ⊥ := by
    have hEmpty : Set.range m = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro _ ⟨α, rfl⟩
      exact α.property (hall α.val)
    rw [hEmpty, Subgroup.closure_empty]
  exact exists_pseudosphericalGlobalCentralCharacterEquiv hR hp hi f hf hdf F hd hF ha hAcomm
    hEM (by rw [hj, hL, sup_bot_eq]) (by rw [hL, inf_bot_eq])



open scoped IsMulCommutative in
/-- A complement generated by the involutive prescribed endpoints gives
the bijection by global central restriction.

Blueprint: unitary_shimura.pseudospherical_global_center_restriction
-/
theorem exists_pseudosphericalGlobalCentralCharacterEquiv_of_involutive_endpoints
    (hEM : Subgroup.center E ≤ D) :
    let j := (Subgroup.inclusion hEM).codRestrict (Subgroup.center D) (fun x ↦ by
      rw [Subgroup.mem_center_iff]
      intro y
      exact Subtype.ext ((Subgroup.mem_center_iff.mp x.property) (y : E)))
    let m₀ := fun α : {α : a.root // (prescribedRootElements hR α : E) ^ 2 = 1} ↦
      (⟨prescribedRootElements hR α.val, Subgroup.mem_center_iff.mpr fun y ↦
        (commute_prescribedRootElements_iff_lieAdjoint hR hp hi ha hAcomm y α.val).mpr
          (Or.inl α.property)⟩ : Subgroup.center D)
    IsCompl j.range (Subgroup.closure (Set.range m₀)) →
      ∃ e : X ≃ {χ : Subgroup.center E →* ℂˣ | χ ⟨C.z, z_mem_center C⟩ = -1},
        ∀ (π : ObjectProperty.FullSubcategory P) (z : Subgroup.center E) (v : π.obj),
          π.obj.ρ (j z : D) v = (((e (Quotient.mk _ π)).1 z : ℂ) • v) := by
  intro j m₀ hcompl
  have hsq (α : R) : (prescribedRootElements hR α.val : E) ^ 2 = 1 :=
    congrArg (fun x : D ↦ (x : E))
      (prescribedRootElements_sq_eq_one_and_mem_center_of_not_metaplectic
        hR hp hi f hf hdf F hd hF ha hAcomm α.val α.property).1
  have hnon (α : a.root) (hα : (prescribedRootElements hR α : E) ^ 2 = 1) :
      ¬ IsMetaplecticRankOneMap (IS := 𝓘(ℝ, ℝ × ℝ × ℝ)) (IE := IE)
        sl2DoubleCover (F α) := by
    intro hmet
    have h := (prescribedRootElements_sq_eq_kernel_iff_isMetaplectic
      hR hp hi f hf hdf F hd hF α).mpr hmet
    exact C.z_ne_one ((congrArg (fun x : D ↦ (x : E)) h).symm.trans hα)
  have hL : Set.range m = Set.range m₀ := by
    ext x
    constructor
    · rintro ⟨α, rfl⟩
      exact ⟨⟨α.val, hsq α⟩, Subtype.ext rfl⟩
    · rintro ⟨α, rfl⟩
      exact ⟨⟨α.val, hnon α.val α.property⟩, Subtype.ext rfl⟩
  exact exists_pseudosphericalGlobalCentralCharacterEquiv hR hp hi f hf hdf F hd hF ha hAcomm
    hEM (by rw [hL]; exact hcompl.sup_eq_top) (by rw [hL]; exact hcompl.inf_eq_bot)



end Langlands.RealCoveringGroups

