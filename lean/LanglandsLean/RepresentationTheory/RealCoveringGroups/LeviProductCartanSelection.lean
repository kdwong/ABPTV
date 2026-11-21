import LanglandsLean.RepresentationTheory.RealCoveringGroups.FiniteCartanPiFactorOccurrence
import LanglandsLean.RepresentationTheory.RealCoveringGroups.LeviPrincipalSeriesPullback
import LanglandsLean.RepresentationTheory.RealCoveringGroups.RootElementSpectral
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CentralDoubleCover
import LanglandsLean.RepresentationTheory.RealCoveringGroups.DoubleCoverPullback
import LanglandsLean.RepresentationTheory.RealCoveringGroups.LeviProductBorelLogarithms
import LanglandsLean.RepresentationTheory.RealCoveringGroups.LeviProductCompactOccurrence
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactRotationLevelRestriction

/-! # The selected finite Cartan tensor on the Levi covering product -/

noncomputable section

open Representation
open RealCoveringGroup
open scoped ContDiff Manifold

namespace Langlands.RealCoveringGroups

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2100000 in
/-- The actual Levi Cartan product admits a split irreducible Cartan
tensor in the pullback of the ambient compact representation. Each
coefficient embeds in the corresponding coordinate restriction and
inherits the half-turn exclusion and the scalar action at the
distinguished involution. If the half-turns generate a factor
Cartan and are involutions, its coordinate restriction is trivial.

Blueprint: unitary_shimura.tensor_product_unitarity
-/
theorem exists_selectedCartanTensor_of_levi_product
    {ι G J V : Type*} [Fintype ι] [DecidableEq ι] [Group G]
    {R A : ι → Type*} [∀ i, Group (R i)]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [Nontrivial V]
    (S B K : Subgroup G) (q : (∀ i, R i) →* S)
    (B' K' : ∀ i, Subgroup (R i)) [∀ i, Finite ↥(B' i ⊓ K' i)]
    (hB : (B.comap S.subtype).comap q = Subgroup.pi Set.univ B')
    (hK : (K.comap S.subtype).comap q = Subgroup.pi Set.univ K')
    (κ : Representation ℂ K V)
    (m : ∀ i, A i → ↥(B' i ⊓ K' i)) (n : J → K)
    (hn : ∀ a, ¬ Module.End.HasEigenvalue (κ (n a)) (-1)) :
    let M := B ⊓ K
    let M' (i : ι) := B' i ⊓ K' i
    let k₀ : M →* K := Subgroup.inclusion inf_le_right
    let k' (i : ι) : M' i →* K' i := Subgroup.inclusion inf_le_right
    let hI := (exists_factorProductCartanMap S B K q B' K' M' (fun _ ↦ rfl) hB hK).choose
    let qM := factorProductSubgroupMap S M q M' hI
    let qK := factorProductSubgroupMap S K q K' hK
    let qi (i : ι) := qM.comp (MonoidHom.mulSingle (fun j ↦ ↥(M' j)) i)
    let ρ := κ.comp k₀
    (∀ i a, ∃ j : J,
      qK (Pi.mulSingle i (k' i (m i a))) = n j ∨
      qK (Pi.mulSingle i (k' i (m i a))) = (n j)⁻¹) →
    ∃ δ : ∀ i, FDRep ℂ (M' i), (∀ i, IsIrreducible (δ i).ρ) ∧
      (∀ i, ∃ l : IntertwiningMap (δ i).ρ (ρ.comp (qi i)), Function.Injective l) ∧
      (∀ i a, ¬ Module.End.HasEigenvalue ((δ i).ρ (m i a)) (-1)) ∧
      (∀ i (z : M' i), ρ (qi i z) = -1 → (δ i).ρ z = -1) ∧
      (∀ i, Subgroup.closure (Set.range (m i)) = ⊤ → (∀ a, m i a ^ 2 = 1) →
        ∀ x, (ρ.comp (qi i)) x = 1) ∧
      let π := externalPiTensorProduct (fun i ↦ (δ i).ρ)
      IsIrreducible π ∧
      ∃ (u : IntertwiningMap π (ρ.comp qM)) (v : IntertwiningMap (ρ.comp qM) π),
        Function.LeftInverse v u := by
  intro M M' k₀ k' hI qM qK qi ρ hmatch
  have hcompact : k₀.comp qM = qK.comp (MonoidHom.piMap k') :=
    (exists_factorProductCartanMap S B K q B' K' M' (fun _ ↦ rfl) hB hK).choose_spec.2
  have hcoord (i : ι) (x : M' i) : k₀ (qi i x) = qK (Pi.mulSingle i (k' i x)) := by
    have h := DFunLike.congr_fun hcompact (Pi.mulSingle i x)
    have hsingle : MonoidHom.piMap k' (Pi.mulSingle i x) = Pi.mulSingle i (k' i x) := by
      funext j
      change k' j ((Pi.mulSingle i x : ∀ a, M' a) j) =
        (Pi.mulSingle i (k' i x) : ∀ a, K' a) j
      by_cases hj : j = i
      · subst j
        simp only [Pi.mulSingle_eq_same]
      · simp only [Pi.mulSingle_eq_of_ne hj, map_one]
    change k₀ (qi i x) = qK (MonoidHom.piMap k' (Pi.mulSingle i x)) at h
    rw [hsingle] at h
    exact h
  have hρ (i : ι) (a : A i) : ¬ Module.End.HasEigenvalue ((ρ.comp (qi i)) (m i a)) (-1) := by
    obtain ⟨j, hj | hj⟩ := hmatch i a
    · change ¬ Module.End.HasEigenvalue (κ (k₀ (qi i (m i a)))) (-1)
      rw [hcoord, hj]
      exact hn j
    · change ¬ Module.End.HasEigenvalue (κ (k₀ (qi i (m i a)))) (-1)
      rw [hcoord, hj, hasEigenvalue_inv_neg_one_iff]
      exact hn j
  obtain ⟨δ, hδ, hπ, u, v, hvu⟩ :=
    exists_split_externalPiTensorProduct_of_nonzero_cartan_pullback qM ρ
  have hemb (i : ι) : ∃ l : IntertwiningMap (δ i).ρ (ρ.comp (qi i)), Function.Injective l :=
    exists_cartanFactorEmbedding_of_piTensor_summand δ hδ qM ρ u hvu.injective i
  choose l hl using hemb
  refine ⟨δ, hδ, fun i ↦ ⟨l i, hl i⟩, ?_, ?_, ?_, hπ, u, v, hvu⟩
  · intro i a ha
    apply hρ i a
    obtain ⟨w, hw⟩ := ha.exists_hasEigenvector
    apply Module.End.hasEigenvalue_of_hasEigenvector (x := l i w)
    refine ⟨?_, fun hz ↦ hw.2 (hl i (hz.trans ((l i).map_zero).symm))⟩
    rw [Module.End.mem_eigenspace_iff, ← (l i).isIntertwining, hw.apply_eq_smul, map_smul]
  · intro i z hz
    apply LinearMap.ext
    intro w
    apply hl i
    change l i ((δ i).ρ z w) = l i (-w)
    rw [(l i).isIntertwining, map_neg]
    change ρ (qi i z) (l i w) = -(l i w)
    rw [hz]
    rfl
  · intro i hgen hsq
    exact representation_eq_one_of_generated_by_involutions (ρ.comp (qi i)) (m i) hgen hsq (hρ i)

set_option backward.isDefEq.respectTransparency false in
/-- The Cartan coordinate of the covered Levi multiplication is the
restriction of the original second projection, under the canonical
identification of its Cartan with the ambient compact Cartan.

Blueprint: unitary_shimura.tensor_product_unitarity
-/
theorem originalLevi_cartanCoordinate_eq_second_projection
    {ι G E : Type*} [Fintype ι] [DecidableEq ι] [Group G] [Group E]
    {R : ι → Type*} [∀ i, Group (R i)]
    (C : RealCoveringGroup.AlgebraicDoubleCover G E)
    (B K L : Subgroup G) (hM : B ⊓ K ≤ L)
    (S : Subgroup (C.preimage L)) (q : (∀ i, R i) →* S)
    (B' K' : ∀ i, Subgroup (R i))
    (f : ∀ i, R i →* C.preimage L) (w : ∀ i, R i →* E)
    (hw : ∀ i, (C.preimage L).subtype.comp (f i) = w i)
    (hcom : Pairwise fun i k ↦ ∀ x y, Commute (f i x) (f k y))
    (hq : S.subtype.comp q = MonoidHom.noncommPiCoprod f hcom) :
    let C_L := preimageCover C L
    let B_L := C_L.preimage (B.subgroupOf L)
    let K_L := C_L.preimage (K.subgroupOf L)
    let M' (i : ι) := B' i ⊓ K' i
    let eM : ↥(B_L ⊓ K_L) ≃* C.preimage (B ⊓ K) :=
      Subgroup.subgroupOfEquivOfLe (show C.preimage (B ⊓ K) ≤ C.preimage L from
        Subgroup.comap_mono hM)
    ∀ (hB : (B_L.comap S.subtype).comap q = Subgroup.pi Set.univ B')
      (hK : (K_L.comap S.subtype).comap q = Subgroup.pi Set.univ K'),
    let hI := (exists_factorProductCartanMap S B_L K_L q B' K' M' (fun _ ↦ rfl) hB hK).choose
    let qM := factorProductSubgroupMap S (B_L ⊓ K_L) q M' hI
    let qi (i : ι) := qM.comp (MonoidHom.mulSingle (fun j ↦ ↥(M' j)) i)
    ∀ i, (C.preimage (B ⊓ K)).subtype.comp (eM.toMonoidHom.comp (qi i)) =
      (w i).comp (M' i).subtype := by
  intro C_L B_L K_L M' eM hB hK hI qM qi i
  apply MonoidHom.ext
  intro x
  have hx : (qM (Pi.mulSingle i x) : C.preimage L) = f i x :=
    factorProductSubgroupMap_mulSingle_coe S (B_L ⊓ K_L) q M' hI f hcom hq i x
  change ((qM (Pi.mulSingle i x) : C.preimage L) : E) = w i (x : R i)
  exact (congrArg Subtype.val hx).trans (DFunLike.congr_fun (hw i) (x : R i))

set_option backward.isDefEq.respectTransparency false in
/-- On each compact coordinate of the Levi covering product, the map
to the original covering group is the second projection of the
original pullback restricted to that coordinate.

Blueprint: unitary_shimura.tensor_product_unitarity
-/
theorem originalLevi_compactCoordinate_eq_second_projection
    {ι G E : Type*} [Fintype ι] [DecidableEq ι] [Group G] [Group E]
    {R : ι → Type*} [∀ i, Group (R i)]
    (C : AlgebraicDoubleCover G E) (K L : Subgroup G)
    (S : Subgroup (C.preimage L)) (q : (∀ i, R i) →* S) (K' : ∀ i, Subgroup (R i))
    (f : ∀ i, R i →* C.preimage L) (w : ∀ i, R i →* E)
    (hw : ∀ i, (C.preimage L).subtype.comp (f i) = w i)
    (hcom : Pairwise fun i j ↦ ∀ x y, Commute (f i x) (f j y))
    (hq : S.subtype.comp q = MonoidHom.noncommPiCoprod f hcom) :
    let K_L := (preimageCover C L).preimage (K.subgroupOf L)
    let kL : K_L →* C.preimage K := (C.preimage L).subtype.subgroupComap (C.preimage K)
    ∀ (hK : (K_L.comap S.subtype).comap q = Subgroup.pi Set.univ K'),
    let qK := factorProductSubgroupMap S K_L q K' hK
    ∀ i, (C.preimage K).subtype.comp (kL.comp
        (qK.comp (MonoidHom.mulSingle (fun j ↦ ↥(K' j)) i))) = (w i).comp (K' i).subtype := by
  intro K_L kL hK qK i
  apply MonoidHom.ext
  intro x
  have hx := factorProductSubgroupMap_mulSingle_coe S K_L q K' hK f hcom hq i x
  change ((qK (Pi.mulSingle i x) : C.preimage L) : E) = w i (x : R i)
  exact (congrArg (fun y : C.preimage L ↦ (y : E)) hx).trans (DFunLike.congr_fun (hw i) (x : R i))

set_option backward.isDefEq.respectTransparency false in
/-- The original ambient Cartan restriction on a full factor pullback
has an irreducible genuine constituent satisfying the half-turn
condition. The constituent is chosen independently of the product Cartan.

Blueprint: unitary_shimura.tensor_product_unitarity
-/
theorem exists_fullLeviCartan_coefficient_of_rotationMatch
    {G X H I J : Type*} {U : Type} [Group G] [Group X] [Group H]
    [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U] [Nontrivial U]
    (C : AlgebraicDoubleCover G X) (f : H →* G) (B K : Subgroup G)
    (ρ : Representation ℂ (C.preimage (B ⊓ K)) U)
    (hz : ρ (preimageCover C (B ⊓ K)).z = -1)
    (n : J → C.preimage (B ⊓ K))
    (hn : ∀ j, ¬ Module.End.HasEigenvalue (ρ (n j)) (-1)) :
    let w := doubleCoverPullbackToTotal C f
    let q := C.proj.comp w
    let M := (B ⊓ K).comap q
    let jM : M →* C.preimage (B ⊓ K) := w.subgroupComap (C.preimage (B ⊓ K))
    let z : M := ⟨(doubleCoverPullback C f).z, by
      change C.proj C.z ∈ B ⊓ K
      rw [C.proj_z]
      exact (B ⊓ K).one_mem⟩
    ∀ [Finite M] (m : I → M),
      (∀ i, ∃ j, jM (m i) = n j ∨ jM (m i) = (n j)⁻¹) →
      ∃ (σ : FDRep ℂ M) (e : IntertwiningMap σ.ρ (ρ.comp jM)),
        IsIrreducible σ.ρ ∧ Function.Injective e ∧
        (∀ i, ¬ Module.End.HasEigenvalue (σ.ρ (m i)) (-1)) ∧ σ.ρ z = -1 := by
  intro w q M jM z _ m hmatch
  obtain ⟨σ, e, hσ, he⟩ :=
    exists_irreducible_fdRep_intertwiner_of_finite (G := M) (V := U) (ρ.comp jM)
  refine ⟨σ, e, hσ, he, ?_, ?_⟩
  · intro i h
    obtain ⟨v, hv⟩ := h.exists_hasEigenvector
    have hs : Module.End.HasEigenvalue (ρ (jM (m i))) (-1) := by
      apply Module.End.hasEigenvalue_of_hasEigenvector (x := e v)
      refine ⟨Module.End.mem_eigenspace_iff.mpr ?_,
        fun h₀ ↦ hv.2 (he (h₀.trans (e.map_zero).symm))⟩
      change (ρ.comp jM) (m i) (e v) = (-1 : ℂ) • e v
      rw [← e.isIntertwining, hv.apply_eq_smul, map_smul]
    obtain ⟨j, hj | hj⟩ := hmatch i
    · exact hn j (hj ▸ hs)
    · exact hn j ((hasEigenvalue_inv_neg_one_iff ρ (n j)).mp (hj ▸ hs))
  · apply LinearMap.ext
    intro v
    apply he
    change e (σ.ρ z v) = e (-v)
    rw [e.isIntertwining, map_neg]
    change ρ (jM z) (e v) = -(e v)
    have hcentral : jM z = (preimageCover C (B ⊓ K)).z := Subtype.ext rfl
    rw [hcentral, hz]
    rfl

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2200000 in
attribute [local instance] complexModuleReal complexModuleScalarTower in
/-- On the full nonsplit factor, the genuine Cartan coefficient of the
ambient restriction has a smooth compact extension of the same level.
Both types are chosen independently of the tensor constituent on the
Levi covering product.

Blueprint: unitary_shimura.tensor_product_unitarity
-/
theorem exists_fullLevi_pseudospherical_factorTypes_of_rotationMatch
    {G X H E F I J : Type*} {U : Type} [Group G] [Group X] [Group H]
    [TopologicalSpace X] [TopologicalSpace H]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [AddCommGroup U] [Module ℂ U] [Module.Finite ℂ U] [Nontrivial U]
    (C : AlgebraicDoubleCover G X) (f : H →* G) (B K : Subgroup G)
    [ChartedSpace E (C.preimage K)] [LieGroup 𝓘(ℝ, E) ∞ (C.preimage K)]
    (κ : Representation ℂ (C.preimage K) U)
    (hκ : IsSmoothFiniteRepresentation (I := 𝓘(ℝ, E)) inferInstance κ)
    (ξ : J → ℝ → C.preimage K) (hsξ : ∀ j, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ (ξ j))
    (hξ₀ : ∀ j, ξ j 0 = 1) (hξneg : ∀ j t, ξ j (-t) = (ξ j t)⁻¹)
    (hκlevel : HasRepresentationLevelAtMost inferInstance κ hκ
      (fun j ↦ rootCompactGenerator (I := 𝓘(ℝ, E)) (ξ j) (hξ₀ j)) (1 / 2))
    (n : J → C.preimage (B ⊓ K)) :
    let w := doubleCoverPullbackToTotal C f
    let q := C.proj.comp w
    let M := (B ⊓ K).comap q
    let i₀ : C.preimage (B ⊓ K) →* C.preimage K := Subgroup.inclusion (Subgroup.comap_mono inf_le_right)
    let ρ := κ.comp i₀
    let iM : M →* K.comap q := Subgroup.inclusion (Subgroup.comap_mono inf_le_right)
    let jM : M →* C.preimage (B ⊓ K) := w.subgroupComap (C.preimage (B ⊓ K))
    let wK : K.comap q →* C.preimage K := w.subgroupComap (C.preimage K)
    let z : M := ⟨(doubleCoverPullback C f).z, by
      change C.proj C.z ∈ B ⊓ K
      rw [C.proj_z]
      exact (B ⊓ K).one_mem⟩
    ρ (preimageCover C (B ⊓ K)).z = -1 →
    (∀ j, ¬ Module.End.HasEigenvalue (ρ (n j)) (-1)) →
    (∀ j, i₀ (n j) = ξ j Real.pi) →
    ∀ [Finite M] [ChartedSpace F (K.comap q)] [LieGroup 𝓘(ℝ, F) ∞ (K.comap q)]
      (rot : I → ℝ → K.comap q) (hs : ∀ a, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, F) ∞ (rot a))
      (h₀ : ∀ a, rot a 0 = 1),
    (∀ a s t, rot a (s + t) = rot a s * rot a t) →
    (∀ a, rot a (4 * Real.pi) = 1) →
    (Subgroup.closure (Set.range fun p : I × ℝ ↦ rot p.1 p.2) = ⊤) →
    ∀ (m : I → M), (∀ a, iM (m a) = rot a Real.pi) →
    (∀ a, ∃ j : J, (∀ t, wK (rot a t) = ξ j t) ∨ (∀ t, wK (rot a t) = ξ j (-t))) →
    ∃ (σ : FDRep ℂ M) (η : Representation ℂ (K.comap q) σ)
      (hη : IsSmoothFiniteRepresentation (I := 𝓘(ℝ, F)) inferInstance η),
      IsIrreducible σ.ρ ∧ η.comp iM = σ.ρ ∧
      (∃ e : IntertwiningMap σ.ρ (ρ.comp jM), Function.Injective e) ∧
      σ.ρ z = -1 ∧ (∀ a, ¬ Module.End.HasEigenvalue (σ.ρ (m a)) (-1)) ∧
      HasRepresentationLevelAtMost inferInstance η hη
        (fun a ↦ rootCompactGenerator (I := 𝓘(ℝ, F)) (rot a) (h₀ a)) (1 / 2) := by
  intro w q M i₀ ρ iM jM wK z hz hn hnend _ _ _ rot hs h₀ hmul hper hgen m hm hmatch
  have hd (x : M) : wK (iM x) = i₀ (jM x) := Subtype.ext rfl
  have hi₀ : Function.Injective i₀ := fun _ _ h ↦
    Subtype.ext (congrArg (fun k : C.preimage K ↦ (k : X)) h)
  choose j hj using hmatch
  have hmatchM (a : I) : ∃ j, jM (m a) = n j ∨ jM (m a) = (n j)⁻¹ := by
    refine ⟨j a, ?_⟩
    have he : i₀ (jM (m a)) = wK (rot a Real.pi) :=
      (hd (m a)).symm.trans (congrArg wK (hm a))
    rcases hj a with h | h
    · exact Or.inl (hi₀ (he.trans ((h Real.pi).trans (hnend (j a)).symm)))
    · have hx : i₀ (jM (m a)) = i₀ ((n (j a))⁻¹) := by
        rw [he, h Real.pi, hξneg, map_inv, hnend]
      exact Or.inr (hi₀ hx)
  obtain ⟨σ, e, hσ, he, hspec, hzσ⟩ :=
    exists_fullLeviCartan_coefficient_of_rotationMatch C f B K ρ hz n hn m hmatchM
  have hcont : Continuous wK := by
    apply continuous_induced_rng.mpr
    change Continuous (fun x : K.comap q ↦ ((x : doubleCoverPullbackSubgroup C f) : H × X).2)
    exact continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let : CompleteSpace F := FiniteDimensional.complete ℝ F
  have hwK : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ wK :=
    TauCeti.Lie.contMDiff_of_continuous_monoidHom wK hcont
  let β : Representation ℂ (K.comap q) U := κ.comp wK
  let hβ := hκ.comp wK hwK
  have hβlevel := hasRepresentationLevelAtMost_comp_of_restricted_or_reversed_rotations
    inferInstance κ hκ wK hwK j ξ rot hsξ hs hξ₀ h₀ hj (1 / 2) hκlevel
  have hβM : β.comp iM = ρ.comp jM := by
    apply MonoidHom.ext
    intro x
    exact congrArg (fun k : C.preimage K ↦ κ k) (hd x)
  let e' : IntertwiningMap σ.ρ (β.comp iM) :=
    ⟨e.toLinearMap, fun x ↦ by rw [hβM]; exact e.isIntertwining' x⟩
  have he' : Function.Injective e' := he
  obtain ⟨η, hη, hres, hηlevel, _⟩ := exists_compactExtension_of_cartanEmbedding
    iM β hβ rot hs h₀ hmul hper hgen hβlevel m hm σ.ρ e' he'
  exact ⟨σ, η, hη, hσ, hres, ⟨e, he⟩, hzσ, hspec, hηlevel⟩

end Langlands.RealCoveringGroups
