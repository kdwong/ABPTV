import Mathlib.Data.ZMod.Basic
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PseudosphericalTypes
import LanglandsLean.RepresentationTheory.RealCoveringGroups.RankOneLiftedRotations
import LanglandsLean.RepresentationTheory.RealCoveringGroups.FiniteCentralCharacter
import LanglandsLean.RepresentationTheory.RealCoveringGroups.FiniteClassification
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PseudosphericalCharacterAction
import LanglandsLean.RepresentationTheory.RealCoveringGroups.AmbientRootNormalization
import LanglandsLean.RepresentationTheory.RealCoveringGroups.LieGroupExponential
import LanglandsLean.RepresentationTheory.RealCoveringGroups.RootEndpointCommutator
import LieGroups.HomomorphismLieAlgebra
import LieGroups.HomomorphismUniqueness
import LanglandsLean.RepresentationTheory.RealCoveringGroups.AlgebraicRootProduct
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ConnectedCoverCenter

/-!
# Conjugation and centrality of normalized root elements

The home assertion is `unitary_shimura.pseudospherical_weyl_invariance`,
in `RepresentationTheory.RealCoveringGroups`. This module proves the signed
conjugation law, the nonmetaplectic centrality assertion in ABPTV Lemma 4.11(1),
and its spectral equivalence (2) for the original normalized family. Commutativity
of the original split Cartan, the central-radical property, and the action of
the Cartan involution on its Lie algebra remain explicit comparison hypotheses.
The original integrating rank-one homomorphisms and their actual differentials
are supplied for the metaplectic assertions.
The endpoint squares are derived through the constructed connected rank-one
cover. They are not hypotheses, and metaplecticity remains the existing smooth
nonfactorization predicate.

The original finite subgroup is `C.preimage M`. Its representations and the
existing `IsPseudosphericalMType` are retained. The cover on this subgroup is
the existing `preimageCover`, with the original distinguished kernel element.
The source cover is the already constructed `sl2DoubleCover`; no second source
cover, root family, or notion of pseudosphericity is defined.

The rotations at pi over two are proved to normalize the original covering
Cartan. The finite representation argument proves invariance under a supplied
automorphism satisfying the reflection formula. The root-length classification,
identification with the full Weyl action, and quotient-character action remain
separate parts of the staged assertion. These constituents are deliberately
not listed as a witness for the whole entry.
-/

noncomputable section
open scoped Manifold ContDiff
open LieAlgebra LieModule

namespace Langlands.RealCoveringGroups

section Adjoint

variable {EG HG G : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G]
  (S : Subgroup G)
  {ES HS : Type*} [NormedAddCommGroup ES] [NormedSpace ℝ ES]
  [TopologicalSpace HS] {IS : ModelWithCorners ℝ ES HS} [ChartedSpace HS S]

set_option backward.isDefEq.respectTransparency false in
private theorem lieAdjoint_eq_self_of_centralizes_subgroup
    (g : G) (hcomm : ∀ s : S, Commute g (s : G))
    (hS : ContMDiff IS IG ∞ S.subtype) (X : GroupLieAlgebra IG G)
    (hX : X ∈ LinearMap.range (mfderiv IS IG S.subtype (1 : S)).toLinearMap) :
    LieGroups.lieAdjoint (I := IG) g X = X := by
  obtain ⟨Y, rfl⟩ := hX
  let c := (MulAut.conj g).toMonoidHom
  have hc : ContMDiff IG IG ∞ c := LieGroups.contMDiff_conjugation (I := IG) g
  have he : c.comp S.subtype = S.subtype := by
    ext s
    change g * (s : G) * g⁻¹ = (s : G)
    rw [(hcomm s).eq, mul_assoc, mul_inv_cancel, mul_one]
  have h := LieGroups.homLieDifferential_comp S.subtype c hS hc
  rw [he] at h
  exact (congrArg (fun A ↦ A Y) h).symm

omit S [NormedAddCommGroup ES] [NormedSpace ℝ ES] [TopologicalSpace HS] [ChartedSpace HS S] in
set_option backward.isDefEq.respectTransparency false in
private theorem mulAutDifferential_comm_lieAdjoint [CompleteSpace EG]
    (θ : MulAut G) (hθ : ContMDiff IG IG ∞ θ) (hθi : ContMDiff IG IG ∞ θ.symm)
    (g : G) (hg : θ g = g) (X : GroupLieAlgebra IG G) :
    mulAutDifferential θ hθ hθi (LieGroups.lieAdjoint (I := IG) g X) =
      LieGroups.lieAdjoint (I := IG) g (mulAutDifferential θ hθ hθi X) := by
  let c := (MulAut.conj g).toMonoidHom
  have hc : ContMDiff IG IG ∞ c := LieGroups.contMDiff_conjugation (I := IG) g
  have he : θ.toMonoidHom.comp c = c.comp θ.toMonoidHom := by
    ext x
    change θ (g * x * g⁻¹) = g * θ x * g⁻¹
    simp only [map_mul, map_inv, hg]
  have h := congrArg (LieGroups.homLieDifferential (I := IG) (J := IG)) he
  rw [LieGroups.homLieDifferential_comp c θ.toMonoidHom hc hθ,
    LieGroups.homLieDifferential_comp θ.toMonoidHom c hθ hc] at h
  exact congrArg (fun A ↦ A X) h

end Adjoint

section LieReflection

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]
  [HasCentralRadical ℝ L]

private theorem normalizedRootGenerator_map_eq_or_eq_neg
    (a : LieSubalgebra ℝ L) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a L]
    (ϑ : L ≃ₗ⁅ℝ⁆ L) (ha : ∀ h : a, ϑ (h : L) = -(h : L))
    (A : L ≃ₗ⁅ℝ⁆ L) (w : a ≃ₗ[ℝ] a) (hAa : ∀ h : a, A (h : L) = (w h : L))
    (hcomm : ∀ X : L, ϑ (A X) = A (ϑ X))
    (α β : a.root) (hw : ∀ h : a, α.1 h = β.1 (w h))
    (φ ψ : SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ L)
    (hφ : φ ≠ 0) (heφ : φ sl2E ∈ weightSpace L (α.1 : a → ℝ))
    (hτφ : ∀ X, φ (sl2NegativeTranspose X) = ϑ (φ X))
    (hψ : ψ ≠ 0) (heψ : ψ sl2E ∈ weightSpace L (β.1 : a → ℝ))
    (hτψ : ∀ X, ψ (sl2NegativeTranspose X) = ϑ (ψ X)) :
    A (normalizedRootGenerator φ) = normalizedRootGenerator ψ ∨
      A (normalizedRootGenerator φ) = -normalizedRootGenerator ψ := by
  let f := A.toLieHom.comp φ
  have hf : f ≠ 0 := by
    intro hz
    apply hφ
    apply DFunLike.ext
    intro X
    change φ X = 0
    apply A.injective
    exact (DFunLike.congr_fun hz X).trans A.map_zero.symm
  have hef : f sl2E ∈ weightSpace L (β.1 : a → ℝ) := by
    apply (mem_weightSpace (M := L) _ _).mpr
    intro h
    have hh : A (w.symm h : L) = (h : L) := by rw [hAa, w.apply_symm_apply]
    have hroot : α.1 (w.symm h) = β.1 h := by rw [hw, w.apply_symm_apply]
    change ⁅(h : L), A (φ sl2E)⁆ = β.1 h • A (φ sl2E)
    calc
      ⁅(h : L), A (φ sl2E)⁆ = ⁅A (w.symm h : L), A (φ sl2E)⁆ := by rw [hh]
      _ = A ⁅(w.symm h : L), φ sl2E⁆ := (A.map_lie _ _).symm
      _ = A (α.1 (w.symm h) • φ sl2E) :=
        congrArg A ((mem_weightSpace (M := L) _ _).mp heφ (w.symm h))
      _ = β.1 h • A (φ sl2E) := by rw [hroot]; exact A.map_smul _ _
  have hτf : ∀ X, f (sl2NegativeTranspose X) = ϑ (f X) := by
    intro X
    exact (congrArg A (hτφ X)).trans (hcomm (φ X)).symm
  exact ambient_cartan_root_generator_eq_or_eq_neg a ϑ ha β ψ f hψ hf heψ hef hτψ hτf

end LieReflection

section LinearCartanConjugation

variable {EG HG G ET HT T EK HK : Type*}
  [NormedAddCommGroup EG] [NormedSpace ℝ EG] [FiniteDimensional ℝ EG] [CompleteSpace EG]
  [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G]
  [BoundarylessManifold IG G] [T2Space G]
  [NormedAddCommGroup ET] [NormedSpace ℝ ET] [TopologicalSpace HT]
  {IT : ModelWithCorners ℝ ET HT} [Group T] [TopologicalSpace T]
  [ChartedSpace HT T] [LieGroup IT ∞ T]
  [NormedAddCommGroup EK] [NormedSpace ℝ EK] [TopologicalSpace HK]
  {IK : ModelWithCorners ℝ EK HK}

local instance linearCartanConjugationRegularity : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

local instance linearCartanConjugationFinite : FiniteDimensional ℝ (GroupLieAlgebra IG G) :=
  inferInstanceAs (FiniteDimensional ℝ EG)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1800000 in
/-- An element of the compact intersection with the split torus
conjugates its normalized compact root curve to that curve or its
parameter reversal.

Blueprint: unitary_shimura.transported_root_rotations
-/
theorem normalizedRootRotation_conj_eq_or_reverse_of_torus_image
    [HasCentralRadical ℝ (GroupLieAlgebra IG G)]
    (θ : MulAut G) (hθ : ContMDiff IG IG ∞ θ) (hθi : ContMDiff IG IG ∞ θ.symm)
    [ChartedSpace HK (cartanFixedSubgroup θ)] [LieGroup IK ∞ (cartanFixedSubgroup θ)]
    [CompactSpace (cartanFixedSubgroup θ)]
    (t : T →* G) (ht : ContMDiff IT IG ∞ t) (htc : ∀ u v : T, u * v = v * u)
    (a : LieSubalgebra ℝ (GroupLieAlgebra IG G)) [a.IsCartanSubalgebra]
    [IsTriangularizable ℝ a (GroupLieAlgebra IG G)]
    (hta : (LieGroups.homLieDifferential (I := IT) (J := IG) t).toLinearMap.range = a.toSubmodule)
    (ha : ∀ X : a, mulAutDifferential θ hθ hθi (X : GroupLieAlgebra IG G) = -(X : GroupLieAlgebra IG G))
    (α : a.root) (φ : SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ GroupLieAlgebra IG G)
    (hφ : IsNormalizedRootHom (IG := IG) (IC := IK) a (cartanFixedSubgroup θ).subtype θ hθ hθi α φ)
    (rot : ℝ → cartanFixedSubgroup θ)
    (hr : IsNormalizedRootRotation (IG := IG) (IK := IK) (cartanFixedSubgroup θ).subtype φ rot)
    (m : cartanFixedSubgroup θ) (hm : m.val ∈ t.range) :
    (∀ s, m * rot s * m⁻¹ = rot s) ∨
      (∀ s, m * rot s * m⁻¹ = rot (-s)) := by
  let ad := LieGroups.lieAdjointEquiv (I := IG) m.val
  obtain ⟨u, hu⟩ := hm
  have hfix (X : a) : ad X.val = X.val := by
    have hx : X.val ∈
        (LieGroups.homLieDifferential (I := IT) (J := IG) t).toLinearMap.range := by
      rw [hta]
      exact X.property
    obtain ⟨Y, hY⟩ := hx
    have hconj : (MulAut.conj u).toMonoidHom = MonoidHom.id T := by
      ext v
      change u * v * u⁻¹ = v
      rw [htc u v, mul_inv_cancel_right]
    have hAd : LieGroups.lieAdjoint (I := IT) u Y = Y := by
      simp only [LieGroups.lieAdjoint, hconj, LieGroups.homLieDifferential_id,
        ContinuousLinearMap.id_apply]
    have he := LieGroups.homLieDifferential_adjoint (I := IT) (J := IG) t ht u Y
    change LieGroups.homLieDifferential (I := IT) (J := IG) t Y = X.val at hY
    rw [hAd, hY, hu] at he
    exact he.symm
  have hmθ : θ m.val = m.val := m.property
  let Z := normalizedRootGenerator φ
  have hsign : ad Z = Z ∨ ad Z = -Z :=
    normalizedRootGenerator_map_eq_or_eq_neg a (mulAutDifferential θ hθ hθi) ha ad
      (LinearEquiv.refl ℝ a) hfix (mulAutDifferential_comm_lieAdjoint θ hθ hθi _ hmθ)
      α α (fun _ ↦ rfl) φ φ hφ.2.1 hφ.2.2.2.1 hφ.2.2.2.2.2
      hφ.2.1 hφ.2.2.2.1 hφ.2.2.2.2.2
  let K := cartanFixedSubgroup θ
  have hbase (s : ℝ) : (rot s).val = lieGroupExp (I := IG) (s • Z) := by
    have h := oneParameter_eq_lieGroupExp (I := IG) (γ := fun t ↦ K.subtype (rot t))
      (hφ.1.comp hr.1) (by rw [hr.2.1, map_one])
      (fun t u ↦ (congrArg K.subtype (hr.2.2.1 t u)).trans (map_mul K.subtype _ _)) s
    exact h.trans (congrArg (fun X : GroupLieAlgebra IG G ↦ lieGroupExp (I := IG) (s • X)) hr.2.2.2)
  have hexp (s : ℝ) : m.val * (rot s).val * m.val⁻¹ = lieGroupExp (I := IG) (s • ad Z) := by
    rw [hbase]
    have he := lieGroupExp_naturality (I := IG) (J := IG) (MulAut.conj m.val).toMonoidHom
      (LieGroups.contMDiff_conjugation (I := IG) m.val) (s • Z)
    change _ = lieGroupExp (I := IG) (ad (s • Z)) at he
    exact he.trans (congrArg (lieGroupExp (I := IG)) (ad.map_smul s Z))
  rcases hsign with h | h
  · exact Or.inl fun s ↦ Subtype.ext (by
      change m.val * (rot s).val * m.val⁻¹ = (rot s).val
      rw [hexp, h, ← hbase])
  · exact Or.inr fun s ↦ Subtype.ext (by
      change m.val * (rot s).val * m.val⁻¹ = (rot (-s)).val
      rw [hexp, h, smul_neg, ← neg_smul, ← hbase])

end LinearCartanConjugation

section Reflection

variable {D V : Type*} [Group D] [AddCommGroup V] [Module ℂ V]

private theorem isIrreducible_comp_mulEquiv (ρ : Representation ℂ D V)
    [Representation.IsIrreducible ρ] (w : MulAut D) :
    Representation.IsIrreducible (ρ.comp w.toMonoidHom) := by
  let e : Subrepresentation (ρ.comp w.toMonoidHom) ≃o Subrepresentation ρ :=
    { toFun := fun S ↦
        { toSubmodule := S.toSubmodule
          apply_mem_toSubmodule := fun g v hv ↦ by
            obtain ⟨x, rfl⟩ := w.surjective g
            exact S.apply_mem_toSubmodule x hv }
      invFun := fun S ↦
        { toSubmodule := S.toSubmodule
          apply_mem_toSubmodule := fun g _ hv ↦ S.apply_mem_toSubmodule (w g) hv }
      left_inv := fun S ↦ by ext v; rfl
      right_inv := fun S ↦ by ext v; rfl
      map_rel_iff' := Iff.rfl }
  exact e.isSimpleOrder_iff.mpr inferInstance

variable {A : Type*} [CommGroup A] [Fintype D] [FiniteDimensional ℂ V]

/-- The reflection formula fixes a genuine irreducible representation whenever
the distinguished root element acts trivially if it is an involution. The formula
on the original center is an explicit hypothesis; its geometric proof is separate. -/
theorem nonempty_equiv_comp_of_reflection_formula
    (C : RealCoveringGroup.AlgebraicDoubleCover A D)
    (ρ : Representation ℂ D V) [Representation.IsIrreducible ρ]
    (hρ : C.IsGenuine ρ) (χ : Subgroup.center D →* ℂˣ)
    (hχ : HasCentralCharacter ρ χ) (w : MulAut D) (m : D)
    (hps : m ^ 2 = 1 → ρ m = 1)
    (hw : ∀ z : Subgroup.center D,
      w (z : D) = (z : D) ∨
        (m = m⁻¹ ∧ w (z : D) = m⁻¹ * (z : D))) :
    Nonempty (Representation.Equiv ρ (ρ.comp w.toMonoidHom)) := by
  have : Representation.IsIrreducible (ρ.comp w.toMonoidHom) :=
    isIrreducible_comp_mulEquiv ρ w
  have hcomp : HasCentralCharacter (ρ.comp w.toMonoidHom) χ := by
    intro z v
    change ρ (w (z : D)) v = (χ z : ℂ) • v
    rcases hw z with hfix | ⟨hinv, hmove⟩
    · rw [hfix]
      exact hχ z v
    · have hsq : m ^ 2 = 1 := by
        calc
          m ^ 2 = m * m := pow_two m
          _ = m⁻¹ * m := congrArg (fun x ↦ x * m) hinv
          _ = 1 := inv_mul_cancel m
      have hmi : ρ m⁻¹ = 1 := by
        have hmul : ρ m⁻¹ * ρ m = 1 := by
          rw [← map_mul, inv_mul_cancel, map_one]
        simpa only [hps hsq, mul_one] using hmul
      rw [hmove, map_mul, hmi, one_mul]
      exact hχ z v
  exact nonempty_equiv_of_genuine_central_character C hρ hχ hcomp

end Reflection

section NormalizedFamily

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

local instance normalizedRotationLieGroupRegularity : LieGroup IG (minSmoothness ℝ 3) G :=
  LieGroup.of_le (n := ∞) (by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact ENat.LEInfty.out)

local instance normalizedRotationLieAlgebraFinite : FiniteDimensional ℝ (GroupLieAlgebra IG G) := by
  change FiniteDimensional ℝ EG
  infer_instance

variable {a : LieSubalgebra ℝ (GroupLieAlgebra IG G)} [a.IsCartanSubalgebra]
  {φ : a.root → (SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ GroupLieAlgebra IG G)}
  {γ : a.root → ℝ → C.preimage K}
  (hR : IsNormalizedRootFamily (IG := IG) (IK := IK) (IA := IA)
    C B K M θ hθ hθi a φ γ)

include hR

omit [BoundarylessManifold IG G] [T2Space G] in
private theorem lieAdjoint_fixes_normalized_cartan
    (hAcomm : ∀ u v : borelThetaIntersection θ B, Commute (u : G) (v : G))
    (x : C.preimage M) (h : a) :
    LieGroups.lieAdjointEquiv (I := IG) (C.proj (x : E))
      (h : GroupLieAlgebra IG G) = (h : GroupLieAlgebra IG G) := by
  have hxM : C.proj (x : E) ∈ compactCartanIntersection θ B := by
    rw [← hR.2.1]
    exact x.property
  have hA := hR.2.2.2.1
  apply lieAdjoint_eq_self_of_centralizes_subgroup (borelThetaIntersection θ B)
    (C.proj (x : E)) (hAcomm ⟨C.proj (x : E), hxM.1⟩) hA.1
  let e := subgroupLieAlgebraEquiv (borelThetaIntersection θ B) hA
  refine ⟨e.symm h, ?_⟩
  exact (subgroupLieAlgebraEquiv_apply (borelThetaIntersection θ B) hA (e.symm h)).symm.trans
    (congrArg (fun y : a ↦ (y : GroupLieAlgebra IG G)) (e.apply_symm_apply h))

omit [BoundarylessManifold IG G] [T2Space G] in
private theorem normalizedRootGenerator_lieAdjoint_eq_or_eq_neg
    [HasCentralRadical ℝ (GroupLieAlgebra IG G)]
    (ha : ∀ h : a, mulAutDifferential θ hθ hθi
      (h : GroupLieAlgebra IG G) = -(h : GroupLieAlgebra IG G))
    (hAcomm : ∀ u v : borelThetaIntersection θ B, Commute (u : G) (v : G))
    (x : C.preimage M) (α : a.root) :
    LieGroups.lieAdjoint (I := IG) (C.proj (x : E)) (normalizedRootGenerator (φ α)) =
        normalizedRootGenerator (φ α) ∨
      LieGroups.lieAdjoint (I := IG) (C.proj (x : E)) (normalizedRootGenerator (φ α)) =
        -normalizedRootGenerator (φ α) := by
  have hxM : C.proj (x : E) ∈ compactCartanIntersection θ B := by
    rw [← hR.2.1]
    exact x.property
  have hxθ : θ (C.proj (x : E)) = C.proj (x : E) := hxM.2
  have : IsTriangularizable ℝ a (GroupLieAlgebra IG G) := hR.2.2.2.2.1
  have hfix := lieAdjoint_fixes_normalized_cartan hR hAcomm x
  have hn := (hR.2.2.2.2.2 α).1
  exact normalizedRootGenerator_map_eq_or_eq_neg a (mulAutDifferential θ hθ hθi) ha
    (LieGroups.lieAdjointEquiv (I := IG) (C.proj (x : E))) (LinearEquiv.refl ℝ a) hfix
    (mulAutDifferential_comm_lieAdjoint θ hθ hθi (C.proj (x : E)) hxθ)
    α α (fun _ ↦ rfl) (φ α) (φ α) hn.2.1 hn.2.2.2.1 hn.2.2.2.2.2
    hn.2.1 hn.2.2.2.1 hn.2.2.2.2.2

variable (hp : IsCoveringMap (C.proj : E → G))
  (hi : ContMDiff IK IG ∞ (C.proj.comp (C.preimage K).subtype))

include hp hi

private theorem normalizedRootRotation_conj_of_generators [IsTopologicalGroup E]
    (x : E) (α β : a.root) :
    (LieGroups.lieAdjoint (I := IG) (C.proj x) (normalizedRootGenerator (φ α)) =
        normalizedRootGenerator (φ β) →
      ∀ t : ℝ, x * (γ α t : E) * x⁻¹ = (γ β t : E)) ∧
    (LieGroups.lieAdjoint (I := IG) (C.proj x) (normalizedRootGenerator (φ α)) =
        -normalizedRootGenerator (φ β) →
      ∀ t : ℝ, x * (γ α t : E) * x⁻¹ = (γ β (-t) : E)) := by
  let Z := normalizedRootGenerator (φ α)
  let W := normalizedRootGenerator (φ β)
  have hbase (r : a.root) (t : ℝ) :
      C.proj (γ r t : E) = lieGroupExp (I := IG) (t • normalizedRootGenerator (φ r)) := by
    let η := fun s : ℝ ↦ C.proj (γ r s : E)
    have hγ := (hR.2.2.2.2.2 r).2.1
    have hη : ContMDiff 𝓘(ℝ, ℝ) IG ∞ η := hi.comp hγ.1
    have hη0 : η 0 = 1 := by simp only [η, hγ.2.1, Subgroup.coe_one, map_one]
    have hηadd (s t : ℝ) : η (s + t) = η s * η t := by
      simp only [η, hγ.2.2.1, Subgroup.coe_mul, map_mul]
    have hdη : @Eq EG (mfderiv 𝓘(ℝ, ℝ) IG η 0 (1 : ℝ))
        (normalizedRootGenerator (L := GroupLieAlgebra IG G) (φ r)) := hγ.2.2.2
    exact (oneParameter_eq_lieGroupExp hη hη0 hηadd t).trans
      (congrArg (fun X : GroupLieAlgebra IG G ↦ lieGroupExp (I := IG) (t • X)) hdη)
  have hconj (t : ℝ) : C.proj (x * (γ α t : E) * x⁻¹) =
      lieGroupExp (I := IG)
        (t • LieGroups.lieAdjoint (I := IG) (C.proj x) Z) := by
    simp only [map_mul, map_inv]
    rw [hbase α t]
    have hn : C.proj x * lieGroupExp (I := IG) (t • Z) * (C.proj x)⁻¹ =
        lieGroupExp (I := IG) (LieGroups.lieAdjoint (I := IG) (C.proj x) (t • Z)) :=
      lieGroupExp_naturality (MulAut.conj (C.proj x)).toMonoidHom
        (LieGroups.contMDiff_conjugation (I := IG) (C.proj x)) (t • Z)
    exact hn.trans (congrArg (lieGroupExp (I := IG))
      ((LieGroups.lieAdjoint (I := IG) (C.proj x)).map_smul t Z))
  have hγc (r : a.root) : Continuous (fun t : ℝ ↦ (γ r t : E)) :=
    continuous_subtype_val.comp (hR.2.2.2.2.2 r).2.1.1.continuous
  have hγ0 (r : a.root) : (γ r 0 : E) = 1 :=
    congrArg Subtype.val (hR.2.2.2.2.2 r).2.1.2.1
  have hxc : Continuous (fun t : ℝ ↦ x * (γ α t : E) * x⁻¹) :=
    (continuous_const.mul (hγc α)).mul continuous_const
  constructor
  · intro hpos
    have hproj (t : ℝ) : C.proj (x * (γ α t : E) * x⁻¹) = C.proj (γ β t : E) := by
      exact (hconj t).trans ((congrArg
        (fun X : GroupLieAlgebra IG G ↦ lieGroupExp (I := IG) (t • X)) hpos).trans
          (hbase β t).symm)
    have heq := hp.eq_of_comp_eq hxc (hγc β) (a := (0 : ℝ)) (funext hproj)
      (by simp only [hγ0, mul_one, mul_inv_cancel])
    exact congrFun heq
  · intro hneg
    have hproj (t : ℝ) : C.proj (x * (γ α t : E) * x⁻¹) = C.proj (γ β (-t) : E) := by
      have hs : t • (-W) = (-t) • W := by simp only [smul_neg, neg_smul]
      exact (hconj t).trans ((congrArg
        (fun X : GroupLieAlgebra IG G ↦ lieGroupExp (I := IG) (t • X)) hneg).trans
          ((congrArg (lieGroupExp (I := IG)) hs).trans (hbase β (-t)).symm))
    have heq := hp.eq_of_comp_eq hxc ((hγc β).comp continuous_neg)
      (a := (0 : ℝ)) (funext hproj)
      (by simp only [Function.comp_apply, neg_zero, hγ0, mul_one, mul_inv_cancel])
    exact congrFun heq

private theorem normalizedRootRotation_conj_eq_or_reverse_of_generators [IsTopologicalGroup E]
    (x : E) (α β : a.root)
    (hgen : LieGroups.lieAdjoint (I := IG) (C.proj x) (normalizedRootGenerator (φ α)) =
        normalizedRootGenerator (φ β) ∨
      LieGroups.lieAdjoint (I := IG) (C.proj x) (normalizedRootGenerator (φ α)) =
        -normalizedRootGenerator (φ β)) :
    (∀ t : ℝ, x * (γ α t : E) * x⁻¹ = (γ β t : E)) ∨
      (∀ t : ℝ, x * (γ α t : E) * x⁻¹ = (γ β (-t) : E)) :=
  hgen.imp (normalizedRootRotation_conj_of_generators hR hp hi x α β).1
    (normalizedRootRotation_conj_of_generators hR hp hi x α β).2

omit hp hi in
/-- The normalized compact generator has the same eigenvalue as the upper
root vector under the adjoint action of a covering Cartan element.

Blueprint: unitary_shimura.root_endpoint_and_weyl_comparisons
-/
theorem normalizedRootGenerator_lieAdjoint_eq_smul_of_upper_root
    (x : C.preimage M) (α : a.root) (s : ℝ)
    (hweight : LieGroups.lieAdjoint (I := IG) (C.proj (x : E)) (φ α sl2E) =
      s • φ α sl2E) :
    LieGroups.lieAdjoint (I := IG) (C.proj (x : E)) (normalizedRootGenerator (φ α)) =
      s • normalizedRootGenerator (φ α) := by
  have hxM : C.proj (x : E) ∈ compactCartanIntersection θ B := by
    rw [← hR.2.1]
    exact x.property
  let dθ := mulAutDifferential θ hθ hθi
  have hτ := (hR.2.2.2.2.2 α).1.2.2.2.2.2
  have hF : dθ (φ α sl2E) = -(φ α sl2F) := by
    simpa only [sl2NegativeTranspose_E, map_neg] using (hτ sl2E).symm
  have hJ : normalizedRootGenerator (φ α) = φ α sl2E + dθ (φ α sl2E) := by
    rw [hF, normalizedRootGenerator_eq, sub_eq_add_neg]
  rw [hJ, map_add, ← mulAutDifferential_comm_lieAdjoint θ hθ hθi _ hxM.2, hweight]
  simp only [dθ, map_smul, smul_add]

/-- The sign of conjugation of the prescribed rotation is the sign of the
adjoint action on its upper root vector. The algebraic root comparison
identifies this eigenvalue with the value of the original root character.

Blueprint: unitary_shimura.root_endpoint_and_weyl_comparisons
-/
theorem normalizedRootRotation_conj_of_upper_root_sign [IsTopologicalGroup E]
    (x : C.preimage M) (α : a.root) (s : ℝ) (hs : s = 1 ∨ s = -1)
    (hweight : LieGroups.lieAdjoint (I := IG) (C.proj (x : E)) (φ α sl2E) =
      s • φ α sl2E) :
    ∀ t : ℝ, (x : E) * (γ α t : E) * (x : E)⁻¹ =
      if s = 1 then (γ α t : E) else (γ α (-t) : E) := by
  have he := normalizedRootGenerator_lieAdjoint_eq_smul_of_upper_root hR x α s hweight
  rcases hs with rfl | rfl
  · simpa using (normalizedRootRotation_conj_of_generators hR hp hi (x : E) α α).1
      (by simpa only [one_smul] using he)
  · have hn : (-1 : ℝ) ≠ 1 := by norm_num
    simpa only [if_neg hn] using
      (normalizedRootRotation_conj_of_generators hR hp hi (x : E) α α).2
      (by simpa only [neg_one_smul] using he)

/-- Conjugation by an element of the original covering Cartan carries a normalized
root rotation either to itself or to its parameter reversal. The sign follows from
the existing normalized-root uniqueness theorem and the actual subgroup differential. -/
theorem normalizedRootRotation_conj_eq_or_reverse [IsTopologicalGroup E]
    [HasCentralRadical ℝ (GroupLieAlgebra IG G)]
    (ha : ∀ h : a, mulAutDifferential θ hθ hθi
      (h : GroupLieAlgebra IG G) = -(h : GroupLieAlgebra IG G))
    (hAcomm : ∀ u v : borelThetaIntersection θ B, Commute (u : G) (v : G))
    (x : C.preimage M) (α : a.root) :
    (∀ t : ℝ, (x : E) * (γ α t : E) * (x : E)⁻¹ = (γ α t : E)) ∨
      (∀ t : ℝ, (x : E) * (γ α t : E) * (x : E)⁻¹ = (γ α (-t) : E)) :=
  normalizedRootRotation_conj_eq_or_reverse_of_generators hR hp hi (x : E) α α
    (normalizedRootGenerator_lieAdjoint_eq_or_eq_neg hR ha hAcomm x α)

/-- A compact normalizer element transporting one root to another conjugates the
actual normalized rotations up to reversal of the parameter.

Blueprint: unitary_shimura.transported_root_rotations
-/
theorem normalizedRootRotation_conj_eq_or_reverse_of_root_transport
    [IsTopologicalGroup E] [HasCentralRadical ℝ (GroupLieAlgebra IG G)]
    (ha : ∀ h : a, mulAutDifferential θ hθ hθi
      (h : GroupLieAlgebra IG G) = -(h : GroupLieAlgebra IG G))
    (x : C.preimage K) (α β : a.root) (w : a ≃ₗ[ℝ] a)
    (hw : ∀ h : a, α.1 h = β.1 (w h))
    (hAa : ∀ h : a, LieGroups.lieAdjoint (I := IG) (C.proj (x : E)) (h : GroupLieAlgebra IG G) =
      (w h : GroupLieAlgebra IG G)) :
    (∀ t : ℝ, (x : E) * (γ α t : E) * (x : E)⁻¹ = (γ β t : E)) ∨
      (∀ t : ℝ, (x : E) * (γ α t : E) * (x : E)⁻¹ = (γ β (-t) : E)) := by
  have hx : θ (C.proj (x : E)) = C.proj (x : E) :=
    (mem_cartanFixedSubgroup θ _).mp (hR.1 ▸ x.property)
  have : IsTriangularizable ℝ a (GroupLieAlgebra IG G) := hR.2.2.2.2.1
  have hα := (hR.2.2.2.2.2 α).1
  have hβ := (hR.2.2.2.2.2 β).1
  apply normalizedRootRotation_conj_eq_or_reverse_of_generators hR hp hi (x : E) α β
  exact normalizedRootGenerator_map_eq_or_eq_neg a (mulAutDifferential θ hθ hθi) ha
    (LieGroups.lieAdjointEquiv (I := IG) (C.proj (x : E))) w hAa
    (mulAutDifferential_comm_lieAdjoint θ hθ hθi (C.proj (x : E)) hx)
    α β hw (φ α) (φ β) hα.2.1 hα.2.2.2.1 hα.2.2.2.2.2 hβ.2.1 hβ.2.2.2.1 hβ.2.2.2.2.2

/-- The inverse root rotation at pi over two normalizes the original covering
Cartan. Its normalizer membership follows from signed conjugation and the
original endpoint membership, without an additional normalizer hypothesis. -/
theorem rootRotation_pi_div_two_inv_mem_normalizer [IsTopologicalGroup E]
    [HasCentralRadical ℝ (GroupLieAlgebra IG G)]
    (ha : ∀ h : a, mulAutDifferential θ hθ hθi
      (h : GroupLieAlgebra IG G) = -(h : GroupLieAlgebra IG G))
    (hAcomm : ∀ u v : borelThetaIntersection θ B, Commute (u : G) (v : G))
    (α : a.root) :
    ((γ α (Real.pi / 2) : C.preimage K) : E)⁻¹ ∈
      Subgroup.normalizer (C.preimage M : Set E) := by
  let n : E := γ α (Real.pi / 2)
  let m := prescribedRootElements hR α
  have hγ := (hR.2.2.2.2.2 α).2.1
  have hn : n ^ 2 = (m : E) := by
    calc
      n ^ 2 = (γ α (Real.pi / 2) : E) * (γ α (Real.pi / 2) : E) := pow_two n
      _ = (γ α (Real.pi / 2 + Real.pi / 2) : E) :=
        (congrArg (fun k : C.preimage K ↦ (k : E))
          (hγ.2.2.1 (Real.pi / 2) (Real.pi / 2))).symm
      _ = (m : E) := congrArg (fun t : ℝ ↦ (γ α t : E)) (by ring)
  have hmaps (x : C.preimage M) : n⁻¹ * (x : E) * n ∈ C.preimage M := by
    rcases normalizedRootRotation_conj_eq_or_reverse hR hp hi ha hAcomm x α with heq | hrev
    · have hx : (x : E) * n = n * (x : E) :=
        (mul_inv_eq_iff_eq_mul).mp (heq (Real.pi / 2))
      have he : n⁻¹ * (x : E) * n = (x : E) := by
        calc
          _ = n⁻¹ * ((x : E) * n) := mul_assoc _ _ _
          _ = n⁻¹ * (n * (x : E)) := congrArg (fun y : E ↦ n⁻¹ * y) hx
          _ = (x : E) := by group
      exact he.symm ▸ x.property
    · have hxq : (x : E) * n * (x : E)⁻¹ = n⁻¹ :=
        (hrev (Real.pi / 2)).trans
          (congrArg (fun k : C.preimage K ↦ (k : E)) (hγ.map_neg (Real.pi / 2)))
      have hx := (mul_inv_eq_iff_eq_mul).mp hxq
      have he : n⁻¹ * (x : E) * n = (m : E)⁻¹ * (x : E) := by
        calc
          _ = n⁻¹ * ((x : E) * n) := mul_assoc _ _ _
          _ = n⁻¹ * (n⁻¹ * (x : E)) := congrArg (fun y : E ↦ n⁻¹ * y) hx
          _ = (n ^ 2)⁻¹ * (x : E) := by group
          _ = (m : E)⁻¹ * (x : E) := congrArg (fun y : E ↦ y⁻¹ * (x : E)) hn
      exact he.symm ▸ (C.preimage M).mul_mem ((C.preimage M).inv_mem m.property) x.property
  change ∀ y : E, y ∈ C.preimage M ↔ n⁻¹ * y * (n⁻¹)⁻¹ ∈ C.preimage M
  simp only [inv_inv]
  intro y
  constructor
  · exact fun hy ↦ hmaps ⟨y, hy⟩
  · intro hy
    have hm : (m : E) * (n⁻¹ * (n⁻¹ * y * n) * n) * (m : E)⁻¹ ∈ C.preimage M :=
      (C.preimage M).mul_mem
        ((C.preimage M).mul_mem m.property (hmaps ⟨n⁻¹ * y * n, hy⟩))
        ((C.preimage M).inv_mem m.property)
    have he : (m : E) * (n⁻¹ * (n⁻¹ * y * n) * n) * (m : E)⁻¹ = y := by
      rw [← hn]
      group
    exact he ▸ hm

open scoped IsMulCommutative in
/-- Every genuine pseudospherical representation of the original finite covering
Cartan is fixed up to equivalence by conjugation with the actual inverse quarter
rotation. The central character and the reflection formula are derived in the proof. -/
theorem nonempty_equiv_comp_rootRotation_pi_div_two_inv
    [IsTopologicalGroup E] [HasCentralRadical ℝ (GroupLieAlgebra IG G)]
    [Finite (C.preimage M)]
    (ha : ∀ h : a, mulAutDifferential θ hθ hθi
      (h : GroupLieAlgebra IG G) = -(h : GroupLieAlgebra IG G))
    (hAcomm : ∀ u v : borelThetaIntersection θ B, Commute (u : G) (v : G))
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (C.preimage M) V)
    (hρ : (preimageCover C M).IsGenuine ρ) (hps : IsPseudosphericalMType hR ρ)
    (α : a.root) :
    let w := (C.preimage M).normalizerMonoidHom
      ⟨(γ α (Real.pi / 2) : E)⁻¹,
        rootRotation_pi_div_two_inv_mem_normalizer hR hp hi ha hAcomm α⟩
    Nonempty (Representation.Equiv ρ (ρ.comp w.toMonoidHom)) := by
  have : Representation.IsIrreducible ρ := hps.1
  have : FiniteDimensional ℂ V := finite_dimensional_of_irreducible ρ
  let : Fintype (C.preimage M) := Fintype.ofFinite _
  have : IsMulCommutative M := IsMulCommutative.of_comm fun u v ↦ by
    have hu : (u : G) ∈ compactCartanIntersection θ B := hR.2.1 ▸ u.property
    have hv : (v : G) ∈ compactCartanIntersection θ B := hR.2.1 ▸ v.property
    exact Subtype.ext ((hAcomm ⟨u, hu.1⟩ ⟨v, hv.1⟩).eq)
  obtain ⟨χ, hχ⟩ := exists_has_central_character_of_irreducible ρ
  let n : E := γ α (Real.pi / 2)
  let m := prescribedRootElements hR α
  let w := (C.preimage M).normalizerMonoidHom
    ⟨n⁻¹, rootRotation_pi_div_two_inv_mem_normalizer hR hp hi ha hAcomm α⟩
  change Nonempty (Representation.Equiv ρ (ρ.comp w.toMonoidHom))
  have hγ := (hR.2.2.2.2.2 α).2.1
  have hn : n ^ 2 = (m : E) := by
    calc
      n ^ 2 = (γ α (Real.pi / 2) : E) * (γ α (Real.pi / 2) : E) := pow_two n
      _ = (γ α (Real.pi / 2 + Real.pi / 2) : E) :=
        (congrArg (fun k : C.preimage K ↦ (k : E))
          (hγ.2.2.1 (Real.pi / 2) (Real.pi / 2))).symm
      _ = (m : E) := congrArg (fun t : ℝ ↦ (γ α t : E)) (by ring)
  apply nonempty_equiv_comp_of_reflection_formula (preimageCover C M) ρ hρ χ hχ w m
  · intro hsq
    exact (representation_not_hasEigenvalue_neg_one_iff_eq_one ρ m hsq).mp (hps.2 α)
  · intro z
    rcases normalizedRootRotation_conj_eq_or_reverse hR hp hi ha hAcomm z α with heq | hrev
    · left
      apply Subtype.ext
      change n⁻¹ * ((z : C.preimage M) : E) * (n⁻¹)⁻¹ = ((z : C.preimage M) : E)
      simp only [inv_inv]
      have hz := (mul_inv_eq_iff_eq_mul).mp (heq (Real.pi / 2))
      calc
        _ = n⁻¹ * (((z : C.preimage M) : E) * n) := mul_assoc _ _ _
        _ = n⁻¹ * (n * ((z : C.preimage M) : E)) :=
          congrArg (fun y : E ↦ n⁻¹ * y) hz
        _ = ((z : C.preimage M) : E) := by group
    · have hzq : ((z : C.preimage M) : E) * n * ((z : C.preimage M) : E)⁻¹ = n⁻¹ :=
        (hrev (Real.pi / 2)).trans
          (congrArg (fun k : C.preimage K ↦ (k : E)) (hγ.map_neg (Real.pi / 2)))
      have hz := (mul_inv_eq_iff_eq_mul).mp hzq
      have hmove : w (z : C.preimage M) = m⁻¹ * (z : C.preimage M) := by
        apply Subtype.ext
        change n⁻¹ * ((z : C.preimage M) : E) * (n⁻¹)⁻¹ =
          (m : E)⁻¹ * ((z : C.preimage M) : E)
        simp only [inv_inv]
        calc
          _ = n⁻¹ * (((z : C.preimage M) : E) * n) := mul_assoc _ _ _
          _ = n⁻¹ * (n⁻¹ * ((z : C.preimage M) : E)) :=
            congrArg (fun y : E ↦ n⁻¹ * y) hz
          _ = (n ^ 2)⁻¹ * ((z : C.preimage M) : E) := by group
          _ = (m : E)⁻¹ * ((z : C.preimage M) : E) :=
            congrArg (fun y : E ↦ y⁻¹ * ((z : C.preimage M) : E)) hn
      have hinv : m = m⁻¹ := by
        apply Subtype.ext
        have hcentral : ((z : C.preimage M) : E) * (m : E) *
            ((z : C.preimage M) : E)⁻¹ = (m : E) := by
          have hc := congrArg (fun y : C.preimage M ↦ (y : E))
            (Subgroup.mem_center_iff.mp z.property m).symm
          change ((z : C.preimage M) : E) * (m : E) =
            (m : E) * ((z : C.preimage M) : E) at hc
          rw [hc, mul_assoc, mul_inv_cancel, mul_one]
        exact hcentral.symm.trans ((hrev Real.pi).trans
          (congrArg (fun k : C.preimage K ↦ (k : E)) (hγ.map_neg Real.pi)))
      exact Or.inr ⟨hinv, hmove⟩

/-- A covering Cartan element commutes with the prescribed endpoint exactly
when the endpoint is involutive or the projected element fixes the normalized
compact root generator.

Blueprint: unitary_shimura.root_endpoint_and_weyl_comparisons
-/
theorem commute_prescribedRootElements_iff_lieAdjoint [IsTopologicalGroup E]
    [HasCentralRadical ℝ (GroupLieAlgebra IG G)]
    (ha : ∀ h : a, mulAutDifferential θ hθ hθi
      (h : GroupLieAlgebra IG G) = -(h : GroupLieAlgebra IG G))
    (hAcomm : ∀ u v : borelThetaIntersection θ B, Commute (u : G) (v : G))
    (x : C.preimage M) (α : a.root) :
    Commute x (prescribedRootElements hR α) ↔
      (prescribedRootElements hR α : E) ^ 2 = 1 ∨
        LieGroups.lieAdjoint (I := IG) (C.proj (x : E)) (normalizedRootGenerator (φ α)) =
          normalizedRootGenerator (φ α) := by
  let m := prescribedRootElements hR α
  have hconj := normalizedRootRotation_conj_of_generators hR hp hi (x : E) α α
  have hreverse (he : LieGroups.lieAdjoint (I := IG) (C.proj (x : E))
      (normalizedRootGenerator (φ α)) = -normalizedRootGenerator (φ α)) :
      (x : E) * (m : E) * (x : E)⁻¹ = (m : E)⁻¹ :=
    (hconj.2 he Real.pi).trans
      (congrArg (fun k : C.preimage K ↦ (k : E))
        ((hR.2.2.2.2.2 α).2.1.map_neg Real.pi))
  have hfixed (he : LieGroups.lieAdjoint (I := IG) (C.proj (x : E))
      (normalizedRootGenerator (φ α)) = normalizedRootGenerator (φ α)) :
      (x : E) * (m : E) * (x : E)⁻¹ = (m : E) := hconj.1 he Real.pi
  have hcomm : Commute x m ↔ (x : E) * (m : E) * (x : E)⁻¹ = (m : E) := by
    rw [mul_inv_eq_iff_eq_mul]
    exact ⟨fun h ↦ congrArg (fun y : C.preimage M ↦ (y : E)) h.eq, fun h ↦ Subtype.ext h⟩
  change Commute x m ↔ _
  rw [hcomm]
  constructor
  · intro hx
    rcases normalizedRootGenerator_lieAdjoint_eq_or_eq_neg hR ha hAcomm x α with he | he
    · exact Or.inr he
    · apply Or.inl
      have hm := hx.symm.trans (hreverse he)
      calc
        (m : E) ^ 2 = (m : E) * (m : E) := pow_two _
        _ = (m : E) * (m : E)⁻¹ := congrArg (fun y : E ↦ (m : E) * y) hm
        _ = 1 := mul_inv_cancel _
  · rintro (hsq | he)
    · rcases normalizedRootGenerator_lieAdjoint_eq_or_eq_neg hR ha hAcomm x α with he | he
      · exact hfixed he
      · exact (hreverse he).trans (inv_eq_of_mul_eq_one_right ((pow_two _).symm.trans hsq))
    · exact hfixed he

omit hp hi [BoundarylessManifold IG G] [T2Space G] in
/-- The action of the projected compact Cartan on the normalized compact
root line is a sign character.

Blueprint: unitary_shimura.projected_cartan_sign_generation
-/
theorem exists_normalizedRootGenerator_signHom
    [HasCentralRadical ℝ (GroupLieAlgebra IG G)]
    (ha : ∀ h : a, mulAutDifferential θ hθ hθi
      (h : GroupLieAlgebra IG G) = -(h : GroupLieAlgebra IG G))
    (hAcomm : ∀ u v : borelThetaIntersection θ B, Commute (u : G) (v : G))
    (α : a.root) :
    ∃ σ : M →* Multiplicative (ZMod 2), ∀ x : M,
      σ x = 1 ↔ LieGroups.lieAdjoint (I := IG) (x : G)
        (normalizedRootGenerator (φ α)) = normalizedRootGenerator (φ α) := by
  classical
  let Z := normalizedRootGenerator (φ α)
  let A := LieGroups.lieAdjoint (I := IG) (G := G)
  let u : Multiplicative (ZMod 2) := Multiplicative.ofAdd 1
  have hu : u ≠ 1 := by decide
  have hu₂ : u * u = 1 := by decide
  have hZ : Z ≠ 0 := normalizedRootGenerator_ne_zero (φ α) (hR.2.2.2.2.2 α).1.2.1
  have hne : -Z ≠ Z := by
    intro h
    have hz : (2 : ℝ) • Z = 0 := by
      simpa only [neg_add_cancel, two_smul] using
        (congrArg (fun Y ↦ Y + Z) h).symm
    exact hZ ((smul_eq_zero.mp hz).resolve_left (by norm_num))
  have hsign (x : M) : A (x : G) Z = Z ∨ A (x : G) Z = -Z := by
    obtain ⟨y, hy⟩ := (preimageCover C M).surjective x
    have hy' : C.proj (y : E) = (x : G) := congrArg Subtype.val hy
    rw [← hy']
    exact normalizedRootGenerator_lieAdjoint_eq_or_eq_neg hR ha hAcomm y α
  have hmul (x y : M) : A ((x * y : M) : G) Z = A (x : G) (A (y : G) Z) := by
    simp only [A, Subgroup.coe_mul, LieGroups.lieAdjoint_mul, ContinuousLinearMap.comp_apply]
  let s (x : M) := if A (x : G) Z = Z then (1 : Multiplicative (ZMod 2)) else u
  let σ : M →* Multiplicative (ZMod 2) :=
    { toFun := s
      map_one' := by simp [s, A, LieGroups.lieAdjoint_one]
      map_mul' := fun x y ↦ by
        change s (x * y) = s x * s y
        unfold s
        rw [hmul]
        rcases hsign x with hx | hx <;> rcases hsign y with hy | hy <;>
          simp [hx, hy, hne, hu₂] }
  refine ⟨σ, fun x ↦ ?_⟩
  change s x = 1 ↔ A (x : G) Z = Z
  by_cases hx : A (x : G) Z = Z <;> simp [s, hx, hu]


/-- When the prescribed endpoints generate the covering Cartan, its center
is the subgroup whose adjoint action fixes the compact generators belonging
to endpoints with nontrivial square.

Blueprint: unitary_shimura.root_endpoint_and_weyl_comparisons
-/
theorem mem_coveringCartan_center_iff_lieAdjoint [IsTopologicalGroup E]
    [HasCentralRadical ℝ (GroupLieAlgebra IG G)]
    (ha : ∀ h : a, mulAutDifferential θ hθ hθi
      (h : GroupLieAlgebra IG G) = -(h : GroupLieAlgebra IG G))
    (hAcomm : ∀ u v : borelThetaIntersection θ B, Commute (u : G) (v : G))
    (hM : Subgroup.closure (Set.range (prescribedRootElements hR)) = ⊤)
    (x : C.preimage M) :
    x ∈ Subgroup.center (C.preimage M) ↔
      ∀ α, (prescribedRootElements hR α : E) ^ 2 ≠ 1 →
        LieGroups.lieAdjoint (I := IG) (C.proj (x : E)) (normalizedRootGenerator (φ α)) =
          normalizedRootGenerator (φ α) := by
  constructor
  · intro hx α hsq
    have hc : Commute x (prescribedRootElements hR α) :=
      (Subgroup.mem_center_iff.mp hx (prescribedRootElements hR α)).symm
    exact ((commute_prescribedRootElements_iff_lieAdjoint hR hp hi ha hAcomm x α).mp hc).resolve_left hsq
  · intro hx
    have he : Subgroup.closure (Set.range (prescribedRootElements hR)) ≤
        Subgroup.centralizer ({x} : Set (C.preimage M)) := by
      apply (Subgroup.closure_le _).mpr
      rintro _ ⟨α, rfl⟩
      apply Subgroup.mem_centralizer_iff.mpr
      intro y hy
      have hyx : y = x := Set.mem_singleton_iff.mp hy
      subst y
      apply (commute_prescribedRootElements_iff_lieAdjoint hR hp hi ha hAcomm x α).mpr
      by_cases hsq : (prescribedRootElements hR α : E) ^ 2 = 1
      · exact Or.inl hsq
      · exact Or.inr (hx α hsq)
    rw [hM] at he
    apply Subgroup.mem_center_iff.mpr
    intro y
    exact (Subgroup.mem_centralizer_iff.mp (he (Subgroup.mem_top y)) x (by simp)).symm


/-- If the projected element negates the normalized compact generator, its
conjugate by the positive quarter rotation is multiplied by the endpoint.

Blueprint: unitary_shimura.root_endpoint_and_weyl_comparisons
-/
theorem quarterRotation_conj_eq_endpoint_mul_of_neg_lieAdjoint [IsTopologicalGroup E]
    (x : C.preimage M) (α : a.root)
    (he : LieGroups.lieAdjoint (I := IG) (C.proj (x : E)) (normalizedRootGenerator (φ α)) =
      -normalizedRootGenerator (φ α)) :
    let n : E := γ α (Real.pi / 2)
    n * (x : E) * n⁻¹ = (prescribedRootElements hR α : E) * (x : E) := by
  intro n
  let m := prescribedRootElements hR α
  have hγ := (hR.2.2.2.2.2 α).2.1
  have hn : n ^ 2 = (m : E) := by
    calc
      n ^ 2 = (γ α (Real.pi / 2) : E) * (γ α (Real.pi / 2) : E) := pow_two n
      _ = (γ α (Real.pi / 2 + Real.pi / 2) : E) :=
        (congrArg (fun k : C.preimage K ↦ (k : E))
          (hγ.2.2.1 (Real.pi / 2) (Real.pi / 2))).symm
      _ = (m : E) := congrArg (fun t : ℝ ↦ (γ α t : E)) (by ring)
  have hrev := (normalizedRootRotation_conj_of_generators hR hp hi (x : E) α α).2
    he (-(Real.pi / 2))
  rw [neg_neg, hγ.map_neg] at hrev
  have hconj : (x : E) * n⁻¹ * (x : E)⁻¹ = n := hrev
  calc
    n * (x : E) * n⁻¹ = n * ((x : E) * n⁻¹) := mul_assoc _ _ _
    _ = n * (n * (x : E)) := congrArg (fun y : E ↦ n * y) ((mul_inv_eq_iff_eq_mul).mp hconj)
    _ = (m : E) * (x : E) := by rw [← mul_assoc, ← pow_two, hn]


open scoped Classical in
/-- Conjugation by the positive quarter rotation is determined by the sign
of the projected adjoint action on the normalized compact generator.

Blueprint: unitary_shimura.root_endpoint_and_weyl_comparisons
-/
theorem quarterRotation_conj_eq_ite_of_lieAdjoint [IsTopologicalGroup E]
    (x : C.preimage M) (α : a.root) (n : ℤ)
    (he : LieGroups.lieAdjoint (I := IG) (C.proj (x : E)) (normalizedRootGenerator (φ α)) =
      if Even n then normalizedRootGenerator (φ α) else -normalizedRootGenerator (φ α)) :
    let w : E := γ α (Real.pi / 2)
    w * (x : E) * w⁻¹ =
      if Even n then (x : E) else (prescribedRootElements hR α : E) * (x : E) := by
  intro w
  by_cases hn : Even n
  · rw [if_pos hn]
    rw [if_pos hn] at he
    have hcomm : Commute (x : E) w := (mul_inv_eq_iff_eq_mul).mp
      ((normalizedRootRotation_conj_of_generators hR hp hi (x : E) α α).1 he (Real.pi / 2))
    rw [← hcomm.eq, mul_assoc, mul_inv_cancel, mul_one]
  · rw [if_neg hn]
    rw [if_neg hn] at he
    exact quarterRotation_conj_eq_endpoint_mul_of_neg_lieAdjoint hR hp hi x α he


/-- A central element of the covering Cartan commutes with the whole root
rotation whenever the prescribed endpoint has nontrivial square.

Blueprint: unitary_shimura.root_endpoint_and_weyl_comparisons
-/
theorem commute_rootRotation_of_mem_coveringCartan_center [IsTopologicalGroup E]
    [HasCentralRadical ℝ (GroupLieAlgebra IG G)]
    (ha : ∀ h : a, mulAutDifferential θ hθ hθi
      (h : GroupLieAlgebra IG G) = -(h : GroupLieAlgebra IG G))
    (hAcomm : ∀ u v : borelThetaIntersection θ B, Commute (u : G) (v : G))
    (x : C.preimage M) (hx : x ∈ Subgroup.center (C.preimage M)) (α : a.root)
    (hsq : (prescribedRootElements hR α : E) ^ 2 ≠ 1) (t : ℝ) :
    Commute (x : E) (γ α t : E) := by
  have hc : Commute x (prescribedRootElements hR α) :=
    (Subgroup.mem_center_iff.mp hx (prescribedRootElements hR α)).symm
  have hfix := ((commute_prescribedRootElements_iff_lieAdjoint hR hp hi ha hAcomm x α).mp hc)
  exact (mul_inv_eq_iff_eq_mul).mp
    ((normalizedRootRotation_conj_of_generators hR hp hi (x : E) α α).1
      (hfix.resolve_left hsq) t)


omit hi in
/-- An element of the covering Cartan is globally central exactly when its
projected adjoint action fixes every normalized compact root generator.

Blueprint: unitary_shimura.original_compact_cartan_contains_center
-/
theorem mem_global_center_iff_fixes_normalized_generators
    [IsTopologicalGroup E] [T2Space E] [ConnectedSpace E]
    [HasCentralRadical ℝ (GroupLieAlgebra IG G)]
    (hAcomm : ∀ u v : borelThetaIntersection θ B, Commute (u : G) (v : G))
    (x : C.preimage M) :
    (x : E) ∈ Subgroup.center E ↔
      ∀ α, LieGroups.lieAdjoint (I := IG) (C.proj (x : E))
        (normalizedRootGenerator (φ α)) = normalizedRootGenerator (φ α) := by
  constructor
  · intro hx α
    let g := C.proj (x : E)
    have hg : g ∈ Subgroup.center G := by
      rw [center_eq_preimage_center_of_preconnected C] at hx
      exact hx
    have hc : (MulAut.conj g).toMonoidHom = MonoidHom.id G := by
      apply MonoidHom.ext
      intro y
      change g * y * g⁻¹ = y
      rw [← Subgroup.mem_center_iff.mp hg y, mul_assoc, mul_inv_cancel, mul_one]
    change LieGroups.homLieDifferential (I := IG) (J := IG) (MulAut.conj g).toMonoidHom
      (normalizedRootGenerator (φ α)) = normalizedRootGenerator (φ α)
    rw [hc, LieGroups.homLieDifferential_id, ContinuousLinearMap.id_apply]
  · intro hgen
    let L := GroupLieAlgebra IG G
    let g := C.proj ((x : C.preimage M) : E)
    let A := LieGroups.lieAdjointEquiv (I := IG) g
    have hfix : ∀ h : a, A (h : L) = (h : L) :=
      lieAdjoint_fixes_normalized_cartan hR hAcomm x
    have hgen' (α : a.root) :
        A (normalizedRootGenerator (φ α)) = normalizedRootGenerator (φ α) := hgen α
    let e : a.root → L := fun α ↦ φ α sl2E
    have he (α : a.root) : A (e α) = e α := by
      let H := φ α sl2H
      let Z := normalizedRootGenerator (φ α)
      have hH : A H = H := hfix ⟨H, (hR.2.2.2.2.2 α).1.2.2.1⟩
      have hbr : ⁅H, Z⁆ = (2 : ℝ) • (φ α sl2E + φ α sl2F) := by
        change ⁅φ α sl2H, normalizedRootGenerator (φ α)⁆ = _
        have hF : ⁅sl2H, sl2F⁆ = -((2 : ℝ) • sl2F) := by
          simpa only [two_smul] using sl2_isSl2Triple.lie_h_f_nsmul
        rw [normalizedRootGenerator_eq, lie_sub, ← (φ α).map_lie, ← (φ α).map_lie,
          sl2_isSl2Triple.lie_h_e_smul (R := ℝ), hF,
          map_smul, map_neg, map_smul, sub_neg_eq_add, smul_add]
      have heq : e α = (1 / 2 : ℝ) • Z + (1 / 4 : ℝ) • ⁅H, Z⁆ := by
        rw [hbr]
        change φ α sl2E = (1 / 2 : ℝ) • normalizedRootGenerator (φ α) + _
        rw [normalizedRootGenerator_eq]
        module
      rw [heq, map_add, map_smul, map_smul, A.map_lie, hH, hgen' α]
    have hne (α : a.root) : e α ≠ 0 := by
      intro hz
      have hf := (hR.2.2.2.2.2 α).1.2.2.2.2.2 sl2E
      rw [sl2NegativeTranspose_E, map_neg, show φ α sl2E = 0 from hz, map_zero] at hf
      exact normalizedRootGenerator_ne_zero (φ α) (hR.2.2.2.2.2 α).1.2.1
        (by rw [normalizedRootGenerator_eq, show φ α sl2E = 0 from hz, neg_eq_zero.mp hf, sub_zero])
    let : IsTriangularizable ℝ a L := hR.2.2.2.2.1
    have hspan := sup_span_root_vectors_eq_top a e hne (fun α ↦
      weightSpace_le_genWeightSpace L _ (hR.2.2.2.2.2 α).1.2.2.2.1)
    let F : L →ₗ[ℝ] L := A.toLinearMap - LinearMap.id
    have hker : a.toSubmodule ⊔ Submodule.span ℝ (Set.range e) ≤ F.ker := by
      apply sup_le
      · intro y hy
        exact LinearMap.mem_ker.mpr (sub_eq_zero.mpr (hfix ⟨y, hy⟩))
      · apply Submodule.span_le.mpr
        rintro _ ⟨α, rfl⟩
        exact LinearMap.mem_ker.mpr (sub_eq_zero.mpr (he α))
    rw [hspan] at hker
    have hAll (Y : L) : A Y = Y :=
      sub_eq_zero.mp (LinearMap.mem_ker.mp (hker (Submodule.mem_top (x := Y))))
    let : ConnectedSpace G := C.surjective.connectedSpace hp.continuous
    let c := (MulAut.conj g).toMonoidHom
    have hc : c = MonoidHom.id G := by
      apply LieGroups.hom_eq_of_homLieDifferential_eq c (MonoidHom.id G)
        (LieGroups.contMDiff_conjugation (I := IG) g) contMDiff_id
      rw [LieGroups.homLieDifferential_id]
      ext Y
      exact hAll Y
    rw [center_eq_preimage_center_of_preconnected C]
    change g ∈ Subgroup.center G
    apply Subgroup.mem_center_iff.mpr
    intro y
    have hy : g * y * g⁻¹ = y := DFunLike.congr_fun hc y
    simpa only [mul_assoc, inv_mul_cancel, mul_one] using
      (congrArg (fun q ↦ q * g) hy).symm




/-- If every prescribed endpoint has nontrivial square, every element of the
center of the covering Cartan is central in the connected covering group.

Blueprint: unitary_shimura.covering_cartan_center_of_endpoint_squares
-/
theorem coveringCartan_center_le_global_center_of_endpoint_squares
    [IsTopologicalGroup E] [T2Space E] [ConnectedSpace E]
    [HasCentralRadical ℝ (GroupLieAlgebra IG G)]
    (ha : ∀ h : a, mulAutDifferential θ hθ hθi
      (h : GroupLieAlgebra IG G) = -(h : GroupLieAlgebra IG G))
    (hAcomm : ∀ u v : borelThetaIntersection θ B, Commute (u : G) (v : G))
    (hsq : ∀ α, (prescribedRootElements hR α : E) ^ 2 ≠ 1)
    (x : Subgroup.center (C.preimage M)) :
    ((x : C.preimage M) : E) ∈ Subgroup.center E := by
  apply (mem_global_center_iff_fixes_normalized_generators hR hp hAcomm x).mpr
  intro α
  have hx : Commute (x : C.preimage M) (prescribedRootElements hR α) :=
    (Subgroup.mem_center_iff.mp x.property (prescribedRootElements hR α)).symm
  exact ((commute_prescribedRootElements_iff_lieAdjoint hR hp hi ha hAcomm x α).mp hx).resolve_left (hsq α)

variable (f : a.root → (RealCoveringGroup.RealSL 2 →* G))
  (hf : ∀ α, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) IG ∞ (f α))
  (hdf : ∀ α (X : GroupLieAlgebra 𝓘(ℝ, ℝ × ℝ × ℝ) (RealCoveringGroup.RealSL 2)),
    mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) IG (f α) 1 X = φ α (sl2TangentLieEquiv X))
  (F : a.root → ((Sl2UniversalCover ⧸ sl2FourPiSubgroup) →* E))
  (hd : ∀ α, C.proj.comp (F α) = (f α).comp sl2DoubleCover.proj)

include hp hi hf hdf hd

private theorem prescribedRootElements_sq_eq_kernelImage
    (hF : ∀ α, Continuous (F α)) (α : a.root) :
    (prescribedRootElements hR α : E) ^ 2 = F α sl2DoubleCover.z := by
  have hγ := (hR.2.2.2.2.2 α).2.1
  have heq := congrFun (rootRotation_eq_sl2RotationLift_of_differential
    sl2DoubleCover sl2DoubleCover_isCoveringMap C hp K (φ α) (γ α)
    hγ hi (F α) (hF α) (f α) (hf α) (hd α) (hdf α)) Real.pi
  change ((γ α Real.pi : C.preimage K) : E) ^ 2 = F α sl2DoubleCover.z
  rw [heq, ← map_pow, sl2RotationLift_pi_sq]

/-- A compact element transporting one root to another preserves the squares
of their original endpoints. Reversing the rotation has the same square,
since the square lies in the two-element central kernel.

Blueprint: unitary_shimura.root_endpoint_and_weyl_comparisons
-/
theorem prescribedRootElements_sq_eq_of_root_transport
    [IsTopologicalGroup E] [HasCentralRadical ℝ (GroupLieAlgebra IG G)]
    (hF : ∀ α, Continuous (F α))
    (ha : ∀ h : a, mulAutDifferential θ hθ hθi
      (h : GroupLieAlgebra IG G) = -(h : GroupLieAlgebra IG G))
    (x : C.preimage K) (α β : a.root) (w : a ≃ₗ[ℝ] a)
    (hw : ∀ h : a, α.1 h = β.1 (w h))
    (hAa : ∀ h : a, LieGroups.lieAdjoint (I := IG) (C.proj (x : E)) (h : GroupLieAlgebra IG G) =
      (w h : GroupLieAlgebra IG G)) :
    prescribedRootElements hR α ^ 2 = prescribedRootElements hR β ^ 2 := by
  let m (r : a.root) : E := prescribedRootElements hR r
  have hs (r : a.root) : m r ^ 2 = 1 ∨ m r ^ 2 = C.z := by
    apply (C.kernel_iff _).mp
    rw [prescribedRootElements_sq_eq_kernelImage hR hp hi f hf hdf F hd hF r]
    change (C.proj.comp (F r)) sl2DoubleCover.z = 1
    rw [hd r, MonoidHom.comp_apply, sl2DoubleCover.proj_z, map_one]
  have hfix : (MulAut.conj (x : E)) (m α ^ 2) = m α ^ 2 := by
    rcases hs α with h | h
    · rw [h, map_one]
    · rw [h, MulAut.conj_apply, ← C.z_central, mul_assoc, mul_inv_cancel, mul_one]
  have hInv : (m β ^ 2)⁻¹ = m β ^ 2 := by
    rcases hs β with h | h
    · rw [h, inv_one]
    · rw [h]
      exact inv_eq_of_mul_eq_one_right C.z_mul_z
  apply Subtype.ext
  change m α ^ 2 = m β ^ 2
  rw [← hfix, map_pow]
  rcases normalizedRootRotation_conj_eq_or_reverse_of_root_transport hR hp hi ha x α β w hw hAa with
    h | h
  · exact congrArg (fun y : E ↦ y ^ 2) (h Real.pi)
  · have he : (MulAut.conj (x : E)) (m α) = (m β)⁻¹ :=
      (h Real.pi).trans (congrArg (fun k : C.preimage K ↦ (k : E))
        ((hR.2.2.2.2.2 β).2.1.map_neg Real.pi))
    rw [he, inv_pow, hInv]

variable {EE HE : Type*} [NormedAddCommGroup EE] [NormedSpace ℝ EE]
  [TopologicalSpace HE] {IE : ModelWithCorners ℝ EE HE} [ChartedSpace HE E]
  (hF : ∀ α, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) IE ∞ (F α))

include hF

/-- In the original normalized family, a genuine representation is pseudospherical
exactly when it is irreducible and every nonmetaplectic prescribed endpoint acts
as the identity. All endpoint squares are derived from the actual smooth maps. -/
theorem isPseudosphericalMType_iff_nonmetaplectic_eq_one
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (C.preimage M) V)
    (hρ : (preimageCover C M).IsGenuine ρ) :
    IsPseudosphericalMType hR ρ ↔ Representation.IsIrreducible ρ ∧
      ∀ α : a.root,
        ¬ IsMetaplecticRankOneMap (IS := 𝓘(ℝ, ℝ × ℝ × ℝ)) (IE := IE)
          sl2DoubleCover (F α) → ρ (prescribedRootElements hR α) = 1 := by
  have hs := prescribedRootElements_sq_eq_kernelImage hR hp hi f hf hdf F hd
    (fun α ↦ (hF α).continuous)
  have hmeta (α : a.root)
      (hm : IsMetaplecticRankOneMap (IS := 𝓘(ℝ, ℝ × ℝ × ℝ)) (IE := IE)
        sl2DoubleCover (F α)) :
      prescribedRootElements hR α ^ 2 = (preimageCover C M).z := by
    apply Subtype.ext
    exact (hs α).trans ((isMetaplecticRankOneMap_iff_eq_kernel sl2DoubleCover
      sl2DoubleCover_isLocalDiffeomorph C (F α) (hF α) (f α) (hd α)).mp hm)
  have hnonmeta (α : a.root)
      (hm : ¬ IsMetaplecticRankOneMap (IS := 𝓘(ℝ, ℝ × ℝ × ℝ)) (IE := IE)
        sl2DoubleCover (F α)) : prescribedRootElements hR α ^ 2 = 1 := by
    have hzero : F α sl2DoubleCover.z = 1 := by
      by_contra hne
      exact hm ((isMetaplecticRankOneMap_iff_ne_one sl2DoubleCover
        sl2DoubleCover_isLocalDiffeomorph (F α) (hF α)).mpr hne)
    apply Subtype.ext
    exact (hs α).trans hzero
  constructor
  · rintro ⟨hirr, hps⟩
    refine ⟨hirr, fun α hm ↦ ?_⟩
    exact (representation_not_hasEigenvalue_neg_one_iff_eq_one ρ
      (prescribedRootElements hR α) (hnonmeta α hm)).mp (hps α)
  · rintro ⟨hirr, hps⟩
    refine ⟨hirr, fun α ↦ ?_⟩
    by_cases hm : IsMetaplecticRankOneMap (IS := 𝓘(ℝ, ℝ × ℝ × ℝ)) (IE := IE)
        sl2DoubleCover (F α)
    · exact genuine_not_hasEigenvalue_neg_one (preimageCover C M) ρ hρ
        (prescribedRootElements hR α) (hmeta α hm)
    · exact (representation_not_hasEigenvalue_neg_one_iff_eq_one ρ
        (prescribedRootElements hR α) (hnonmeta α hm)).mpr (hps α hm)

/-- Every nonmetaplectic prescribed endpoint is an involution in the center of
the original inverse-image Cartan. Both its square and its conjugation law are
derived from the original normalized maps and rotations. -/
theorem prescribedRootElements_sq_eq_one_and_mem_center_of_not_metaplectic
    [IsTopologicalGroup E] [HasCentralRadical ℝ (GroupLieAlgebra IG G)]
    (ha : ∀ h : a, mulAutDifferential θ hθ hθi
      (h : GroupLieAlgebra IG G) = -(h : GroupLieAlgebra IG G))
    (hAcomm : ∀ u v : borelThetaIntersection θ B, Commute (u : G) (v : G))
    (α : a.root)
    (hm : ¬ IsMetaplecticRankOneMap (IS := 𝓘(ℝ, ℝ × ℝ × ℝ)) (IE := IE)
      sl2DoubleCover (F α)) :
    prescribedRootElements hR α ^ 2 = 1 ∧
      prescribedRootElements hR α ∈ Subgroup.center (C.preimage M) := by
  have hzero : F α sl2DoubleCover.z = 1 := by
    by_contra hne
    exact hm ((isMetaplecticRankOneMap_iff_ne_one sl2DoubleCover
      sl2DoubleCover_isLocalDiffeomorph (F α) (hF α)).mpr hne)
  have hsq : prescribedRootElements hR α ^ 2 = 1 := by
    apply Subtype.ext
    exact (prescribedRootElements_sq_eq_kernelImage hR hp hi f hf hdf F hd
      (fun β ↦ (hF β).continuous) α).trans hzero
  have hminv : (prescribedRootElements hR α)⁻¹ = prescribedRootElements hR α :=
    inv_eq_of_mul_eq_one_right (by simpa only [pow_two] using hsq)
  refine ⟨hsq, Subgroup.mem_center_iff.mpr ?_⟩
  intro x
  apply (mul_inv_eq_iff_eq_mul).mp
  apply Subtype.ext
  change (x : E) * (γ α Real.pi : E) * (x : E)⁻¹ = (γ α Real.pi : E)
  rcases normalizedRootRotation_conj_eq_or_reverse hR hp hi ha hAcomm x α with heq | hrev
  · exact heq Real.pi
  · have hγ := (hR.2.2.2.2.2 α).2.1
    exact (hrev Real.pi).trans
      ((congrArg (fun k : C.preimage K ↦ (k : E)) (hγ.map_neg Real.pi)).trans
        (congrArg (fun m : C.preimage M ↦ (m : E)) hminv))

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme CategoryTheory
  CategoryTheory.CartesianMonoidalCategory _root_.Langlands.AlgebraicGeometry _root_.Langlands.Tori in
open scoped CategoryTheory.MonObj Classical in
omit hf hdf hd hF in
/-- For the prescribed rotations, conjugating one endpoint by the other
acts on the first endpoint by the sign of the original root evaluated on
the original coroot at minus one.

Blueprint: unitary_shimura.root_endpoint_and_weyl_comparisons
-/
theorem prescribedRootElements_conj_of_cartanInteger [IsTopologicalGroup E]
    (α β : a.root) {T : Grp (Over (Spec (CommRingCat.of ℝ)))}
    (χ : CharacterGroup (CommRingCat.of ℝ) T) (c : CocharacterGroup (CommRingCat.of ℝ) T)
    (n : ℤ) (hn : c.hom.hom ≫ χ.hom.hom = (𝟙 (multiplicativeGroup (CommRingCat.of ℝ))) ^ n)
    (hweight : LieGroups.lieAdjoint (I := IG) (C.proj (prescribedRootElements hR β : E))
        (φ α sl2E) = (characterRealUnit χ (cocharacterRealMap c (-1)) : ℝ) • φ α sl2E) :
    prescribedRootElements hR β * prescribedRootElements hR α * (prescribedRootElements hR β)⁻¹ =
      if characterRealUnit χ (cocharacterRealMap c (-1)) = 1
      then prescribedRootElements hR α else (prescribedRootElements hR α)⁻¹ := by
  let s := characterRealUnit χ (cocharacterRealMap c (-1))
  have hs : s = 1 ∨ s = -1 := by
    change characterRealUnit χ (cocharacterRealMap c (-1)) = 1 ∨
      characterRealUnit χ (cocharacterRealMap c (-1)) = -1
    rw [characterRealUnit_cocharacterRealMap_of_eq_zpow χ c n hn]
    rcases Int.even_or_odd n with he | ho
    · exact Or.inl he.neg_one_zpow
    · exact Or.inr ho.neg_one_zpow
  have hsR : (s : ℝ) = 1 ∨ (s : ℝ) = -1 := by
    rcases hs with he | ho
    · left
      simp [he]
    · right
      simp [ho]
  have hr := normalizedRootRotation_conj_of_upper_root_sign hR hp hi
    (prescribedRootElements hR β) α (s : ℝ) hsR hweight Real.pi
  show prescribedRootElements hR β * prescribedRootElements hR α *
      (prescribedRootElements hR β)⁻¹ =
        if s = 1 then prescribedRootElements hR α else (prescribedRootElements hR α)⁻¹
  apply Subtype.ext
  rcases hs with he | ho
  · have h1 : (s : ℝ) = 1 := congrArg (Units.val : ℝˣ → ℝ) he
    rw [if_pos he]
    rw [if_pos h1] at hr
    exact hr
  · have hne : s ≠ 1 := by
      intro h
      have hv := congrArg (Units.val : ℝˣ → ℝ) (ho.symm.trans h)
      norm_num at hv
    have hnR : (s : ℝ) ≠ 1 := by rw [ho]; norm_num
    rw [if_neg hnR] at hr
    rw [if_neg hne]
    exact hr.trans (congrArg (fun k : C.preimage K ↦ (k : E))
      ((hR.2.2.2.2.2 α).2.1.map_neg Real.pi))

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme CategoryTheory
  CategoryTheory.CartesianMonoidalCategory _root_.Langlands.AlgebraicGeometry _root_.Langlands.Tori in
open scoped CategoryTheory.MonObj Classical in
omit hf hdf hd hF in
/-- The signed conjugation of the original endpoints is expressed by the
parity of the algebraic Cartan integer.

Blueprint: unitary_shimura.root_endpoint_and_weyl_comparisons
-/
theorem prescribedRootElements_conj_eq_ite_even [IsTopologicalGroup E]
    (α β : a.root) {T : Grp (Over (Spec (CommRingCat.of ℝ)))}
    (χ : CharacterGroup (CommRingCat.of ℝ) T) (c : CocharacterGroup (CommRingCat.of ℝ) T)
    (n : ℤ) (hn : c.hom.hom ≫ χ.hom.hom = (𝟙 (multiplicativeGroup (CommRingCat.of ℝ))) ^ n)
    (hweight : LieGroups.lieAdjoint (I := IG) (C.proj (prescribedRootElements hR β : E))
        (φ α sl2E) = (characterRealUnit χ (cocharacterRealMap c (-1)) : ℝ) • φ α sl2E) :
    prescribedRootElements hR β * prescribedRootElements hR α * (prescribedRootElements hR β)⁻¹ =
      if Even n then prescribedRootElements hR α else (prescribedRootElements hR α)⁻¹ := by
  have he : characterRealUnit χ (cocharacterRealMap c (-1)) = 1 ↔ Even n := by
    rw [characterRealUnit_cocharacterRealMap_of_eq_zpow χ c n hn]
    rcases Int.even_or_odd n with heven | hodd
    · simp [heven.neg_one_zpow, heven]
    · have hne : (-1 : ℝˣ) ≠ 1 := by
        intro hu
        have hv := congrArg (Units.val : ℝˣ → ℝ) hu
        norm_num at hv
      simp [hodd.neg_one_zpow, hne, Int.not_even_iff_odd.mpr hodd]
  simpa only [he] using prescribedRootElements_conj_of_cartanInteger hR hp hi α β χ c n hn hweight

/-- An endpoint square equals the covering involution exactly when its
normalized rank-one map is metaplectic.

Blueprint: unitary_shimura.root_endpoint_and_weyl_comparisons
-/
theorem prescribedRootElements_sq_eq_kernel_iff_isMetaplectic (r : a.root) :
    prescribedRootElements hR r ^ 2 = (preimageCover C M).z ↔
      IsMetaplecticRankOneMap (IS := 𝓘(ℝ, ℝ × ℝ × ℝ)) (IE := IE) sl2DoubleCover (F r) := by
  rw [isMetaplecticRankOneMap_iff_eq_kernel sl2DoubleCover sl2DoubleCover_isLocalDiffeomorph
    C (F r) (hF r) (f r) (hd r)]
  rw [← prescribedRootElements_sq_eq_kernelImage hR hp hi f hf hdf F hd
    (fun r ↦ (hF r).continuous) r]
  exact Subtype.ext_iff

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme CategoryTheory
  CategoryTheory.CartesianMonoidalCategory _root_.Langlands.AlgebraicGeometry _root_.Langlands.Tori in
open scoped CategoryTheory.MonObj commutatorElement Classical in
/-- For the original prescribed rotations, the commutator of the endpoints
is the covering involution raised to the root-coroot integer when both
rank-one maps are metaplectic. The algebraic weight comparison is applied
at the value of the original coroot at minus one.

Blueprint: unitary_shimura.root_endpoint_and_weyl_comparisons
-/
theorem commutatorElement_prescribedRootElements [IsTopologicalGroup E]
    [HasCentralRadical ℝ (GroupLieAlgebra IG G)]
    (ha : ∀ h : a, mulAutDifferential θ hθ hθi (h : GroupLieAlgebra IG G) = -(h : _))
    (hAcomm : ∀ u v : borelThetaIntersection θ B, Commute (u : G) (v : G))
    (α β : a.root) {T : Grp (Over (Spec (CommRingCat.of ℝ)))}
    (χ : CharacterGroup (CommRingCat.of ℝ) T) (c : CocharacterGroup (CommRingCat.of ℝ) T)
    (n : ℤ) (hn : c.hom.hom ≫ χ.hom.hom = (𝟙 (multiplicativeGroup (CommRingCat.of ℝ))) ^ n)
    (hweight : LieGroups.lieAdjoint (I := IG) (C.proj (prescribedRootElements hR β : E))
        (φ α sl2E) = (characterRealUnit χ (cocharacterRealMap c (-1)) : ℝ) • φ α sl2E) :
    ⁅prescribedRootElements hR α, prescribedRootElements hR β⁆ =
      if IsMetaplecticRankOneMap (IS := 𝓘(ℝ, ℝ × ℝ × ℝ)) (IE := IE) sl2DoubleCover (F α) ∧
        IsMetaplecticRankOneMap (IS := 𝓘(ℝ, ℝ × ℝ × ℝ)) (IE := IE) sl2DoubleCover (F β)
      then (preimageCover C M).z ^ n else 1 := by
  have hc := prescribedRootElements_conj_of_cartanInteger hR hp hi α β χ c n hn hweight
  have he := prescribedRootElements_sq_eq_kernel_iff_isMetaplectic hR hp hi f hf hdf F hd hF
  have hz : (preimageCover C M).z ^ 2 = 1 := by
    apply Subtype.ext
    change C.z ^ 2 = 1
    simpa only [pow_two] using C.z_mul_z
  have hcent (r : a.root) (h : prescribedRootElements hR r ^ 2 ≠ (preimageCover C M).z) :=
    (prescribedRootElements_sq_eq_one_and_mem_center_of_not_metaplectic hR hp hi f hf hdf F hd
      hF ha hAcomm r (fun hr ↦ h ((he r).mpr hr))).2
  simpa only [he] using commutatorElement_root_endpoints χ c n hn
    (prescribedRootElements hR α) (prescribedRootElements hR β) (preimageCover C M).z hz
    (hcent α) (hcent β) hc

open scoped MonoidAlgebra in
private theorem hasCentralCharacter_values_of_pseudospherical
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (C.preimage M) V)
    (hρ : (preimageCover C M).IsGenuine ρ) (hps : IsPseudosphericalMType hR ρ)
    (χ : Subgroup.center (C.preimage M) →* ℂˣ) (hχ : HasCentralCharacter ρ χ) :
    (χ ⟨(preimageCover C M).z, z_mem_center (preimageCover C M)⟩ : ℂ) = -1 ∧
      ∀ (α : a.root),
        ¬ IsMetaplecticRankOneMap (IS := 𝓘(ℝ, ℝ × ℝ × ℝ)) (IE := IE)
          sl2DoubleCover (F α) →
        ∀ hc : prescribedRootElements hR α ∈ Subgroup.center (C.preimage M),
          χ ⟨prescribedRootElements hR α, hc⟩ = 1 := by
  have : Representation.IsIrreducible ρ := hps.1
  have : Nontrivial ρ.asModule := IsSimpleModule.nontrivial ℂ[C.preimage M] ρ.asModule
  have : Nontrivial V := ρ.asModuleEquiv.symm.toEquiv.nontrivial
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  constructor
  · apply smul_left_injective ℂ hv
    change (χ ⟨(preimageCover C M).z, z_mem_center (preimageCover C M)⟩ : ℂ) • v =
      (-1 : ℂ) • v
    rw [← hχ, hρ, neg_one_smul]
  · intro α hα hc
    apply Units.ext
    apply smul_left_injective ℂ hv
    change (χ ⟨prescribedRootElements hR α, hc⟩ : ℂ) • v = (1 : ℂ) • v
    have he := (isPseudosphericalMType_iff_nonmetaplectic_eq_one hR hp hi f hf hdf F hd hF
      ρ hρ).mp hps
    rw [← hχ, he.2 α hα]
    simp only [Module.End.one_apply, one_smul]

open scoped IsMulCommutative in
/-- Every character of the original quotient in Lemma 4.11(4) gives a genuine
pseudospherical type with the prescribed twisted central character, uniquely up
to equivalence. All root elements and metaplectic roots are those of the original
normalized family and its actual integrating maps. -/
theorem exists_pseudospherical_has_quotient_twisted_central_character
    [IsTopologicalGroup E] [HasCentralRadical ℝ (GroupLieAlgebra IG G)]
    [Finite (C.preimage M)]
    (ha : ∀ h : a, mulAutDifferential θ hθ hθi
      (h : GroupLieAlgebra IG G) = -(h : GroupLieAlgebra IG G))
    (hAcomm : ∀ u v : borelThetaIntersection θ B, Commute (u : G) (v : G))
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (C.preimage M) V)
    (hρ : (preimageCover C M).IsGenuine ρ) (hps : IsPseudosphericalMType hR ρ)
    (χ : Subgroup.center (C.preimage M) →* ℂˣ) (hχ : HasCentralCharacter ρ χ) :
    let R := {α : a.root // ¬ IsMetaplecticRankOneMap (IS := 𝓘(ℝ, ℝ × ℝ × ℝ))
      (IE := IE) sl2DoubleCover (F α)}
    let m : R → Subgroup.center (C.preimage M) := fun α ↦
      ⟨prescribedRootElements hR α.1,
        (prescribedRootElements_sq_eq_one_and_mem_center_of_not_metaplectic
          hR hp hi f hf hdf F hd hF ha hAcomm α.1 α.2).2⟩
    let Z₀ := (Subgroup.center (C.preimage M)).map (preimageCover C M).proj
    let pZ := (preimageCover C M).proj.subgroupMap (Subgroup.center (C.preimage M))
    let H₀ : Subgroup Z₀ := Subgroup.closure (Set.range (fun α ↦ pZ (m α)))
    ∀ η : Z₀ ⧸ H₀ →* ℂˣ,
      let χη := χ * η.comp ((QuotientGroup.mk' H₀).comp pZ)
      ∃ π : FDRep ℂ (C.preimage M),
        IsPseudosphericalMType hR π.ρ ∧ (preimageCover C M).IsGenuine π.ρ ∧
        HasCentralCharacter π.ρ χη ∧
        ∀ σ : Rep ℂ (C.preimage M), Representation.IsIrreducible σ.ρ →
          HasCentralCharacter σ.ρ χη → Nonempty (Representation.Equiv π.ρ σ.ρ) := by
  let : Fintype (C.preimage M) := Fintype.ofFinite _
  have : IsMulCommutative M := IsMulCommutative.of_comm fun u v ↦ by
    have hu : (u : G) ∈ compactCartanIntersection θ B := hR.2.1 ▸ u.property
    have hv : (v : G) ∈ compactCartanIntersection θ B := hR.2.1 ▸ v.property
    exact Subtype.ext ((hAcomm ⟨u, hu.1⟩ ⟨v, hv.1⟩).eq)
  let R := {α : a.root // ¬ IsMetaplecticRankOneMap (IS := 𝓘(ℝ, ℝ × ℝ × ℝ))
    (IE := IE) sl2DoubleCover (F α)}
  let m : R → Subgroup.center (C.preimage M) := fun α ↦
    ⟨prescribedRootElements hR α.1,
      (prescribedRootElements_sq_eq_one_and_mem_center_of_not_metaplectic
        hR hp hi f hf hdf F hd hF ha hAcomm α.1 α.2).2⟩
  obtain ⟨hε, hvalues⟩ :=
    hasCentralCharacter_values_of_pseudospherical hR hp hi f hf hdf F hd hF ρ hρ hps χ hχ
  have hm (α : R) : χ (m α) = 1 := hvalues α.1 α.2 (m α).property
  dsimp only
  intro η
  obtain ⟨π, hirr, hgen, hcentral, htriv, huniq⟩ :=
    exists_irreducible_has_quotient_twisted_central_character (preimageCover C M)
      m χ hε hm η
  refine ⟨π, ?_, hgen, hcentral, huniq⟩
  apply (isPseudosphericalMType_iff_nonmetaplectic_eq_one hR hp hi f hf hdf F hd hF
    π.ρ hgen).mpr
  exact ⟨hirr, fun α hα ↦ htriv ⟨α, hα⟩⟩

open scoped IsMulCommutative in
/-- Any two genuine pseudospherical types of the original normalized family have
central characters differing by the pullback of a unique character of the
quotient in Lemma 4.11(4). This does not assert that such a type exists. -/
theorem existsUnique_character_quotient_of_pseudospherical
    [IsTopologicalGroup E] [HasCentralRadical ℝ (GroupLieAlgebra IG G)]
    (ha : ∀ h : a, mulAutDifferential θ hθ hθi
      (h : GroupLieAlgebra IG G) = -(h : GroupLieAlgebra IG G))
    (hAcomm : ∀ u v : borelThetaIntersection θ B, Commute (u : G) (v : G))
    {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (ρ : Representation ℂ (C.preimage M) V) (σ : Representation ℂ (C.preimage M) W)
    (hρ : (preimageCover C M).IsGenuine ρ) (hσ : (preimageCover C M).IsGenuine σ)
    (hpsρ : IsPseudosphericalMType hR ρ) (hpsσ : IsPseudosphericalMType hR σ)
    (χ₁ χ₂ : Subgroup.center (C.preimage M) →* ℂˣ)
    (hχ₁ : HasCentralCharacter ρ χ₁) (hχ₂ : HasCentralCharacter σ χ₂) :
    let R := {α : a.root // ¬ IsMetaplecticRankOneMap (IS := 𝓘(ℝ, ℝ × ℝ × ℝ))
      (IE := IE) sl2DoubleCover (F α)}
    let m : R → Subgroup.center (C.preimage M) := fun α ↦
      ⟨prescribedRootElements hR α.1,
        (prescribedRootElements_sq_eq_one_and_mem_center_of_not_metaplectic
          hR hp hi f hf hdf F hd hF ha hAcomm α.1 α.2).2⟩
    let Z₀ := (Subgroup.center (C.preimage M)).map (preimageCover C M).proj
    let pZ := (preimageCover C M).proj.subgroupMap (Subgroup.center (C.preimage M))
    let H₀ : Subgroup Z₀ := Subgroup.closure (Set.range (fun α ↦ pZ (m α)))
    ∃! η : Z₀ ⧸ H₀ →* ℂˣ,
      ∀ z : Subgroup.center (C.preimage M),
        η (QuotientGroup.mk' H₀ (pZ z)) = χ₂ z / χ₁ z := by
  have : IsMulCommutative M := IsMulCommutative.of_comm fun u v ↦ by
    have hu : (u : G) ∈ compactCartanIntersection θ B := hR.2.1 ▸ u.property
    have hv : (v : G) ∈ compactCartanIntersection θ B := hR.2.1 ▸ v.property
    exact Subtype.ext ((hAcomm ⟨u, hu.1⟩ ⟨v, hv.1⟩).eq)
  let R := {α : a.root // ¬ IsMetaplecticRankOneMap (IS := 𝓘(ℝ, ℝ × ℝ × ℝ))
    (IE := IE) sl2DoubleCover (F α)}
  let m : R → Subgroup.center (C.preimage M) := fun α ↦
    ⟨prescribedRootElements hR α.1,
      (prescribedRootElements_sq_eq_one_and_mem_center_of_not_metaplectic
        hR hp hi f hf hdf F hd hF ha hAcomm α.1 α.2).2⟩
  obtain ⟨hε₁, hv₁⟩ := hasCentralCharacter_values_of_pseudospherical
    hR hp hi f hf hdf F hd hF ρ hρ hpsρ χ₁ hχ₁
  obtain ⟨hε₂, hv₂⟩ := hasCentralCharacter_values_of_pseudospherical
    hR hp hi f hf hdf F hd hF σ hσ hpsσ χ₂ hχ₂
  exact existsUnique_character_quotient_of_central_characters (preimageCover C M) m χ₁ χ₂
    (Units.ext (hε₁.trans hε₂.symm))
    (fun α ↦ hv₁ α.1 α.2 (m α).property) (fun α ↦ hv₂ α.1 α.2 (m α).property)

end NormalizedFamily


end Langlands.RealCoveringGroups
