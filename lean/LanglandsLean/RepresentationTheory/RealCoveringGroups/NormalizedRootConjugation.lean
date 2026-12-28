import Mathlib.Data.ZMod.Basic
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PseudosphericalTypes
import LanglandsLean.RepresentationTheory.RealCoveringGroups.RankOneLiftedRotations
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PseudosphericalCharacterAction
import LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.AmbientRootNormalization
import LanglandsLean.RepresentationTheory.RealCoveringGroups.RootEndpointCommutator
import LieGroups.HomomorphismUniqueness
import LanglandsLean.RepresentationTheory.RealCoveringGroups.AlgebraicRootProduct

/-! # Conjugation of normalized root subgroups and their compact generators -/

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

attribute [local instance] finiteDimensionalGroupLieAlgebra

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

attribute [local instance] finiteDimensionalGroupLieAlgebra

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
        rw [normalizedRootGenerator_eq, lie_sub (φ α sl2H) (φ α sl2E) (φ α sl2F),
          ← (φ α).map_lie, ← (φ α).map_lie, sl2_isSl2Triple.lie_h_e_smul (R := ℝ), hF,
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

end NormalizedFamily

end Langlands.RealCoveringGroups
