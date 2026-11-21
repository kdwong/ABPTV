import LanglandsLean.AlgebraicGeometry.RealPointsLinearRepresentation
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ComplexifiedMatrixRepresentation
import LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactTypeLevel
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PeriodicCompactSpectrum
import LanglandsLean.RepresentationTheory.RealCoveringGroups.PseudosphericalCharacterAction
import LanglandsLean.RepresentationTheory.RealCoveringGroups.Notation
import LanglandsLean.RepresentationTheory.RealCoveringGroups.RootElementSpectral
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Algebra.ContinuousMonoidHom

/-! # Covering automorphisms, Cartan characters and compact levels for ABPTV Lemma 5.4 -/

noncomputable section

open CategoryTheory
open scoped Classical ContDiff Manifold MonoidAlgebra Topology

namespace Langlands.RealCoveringGroups

/-- A covering automorphism over a base automorphism commuting with the
Cartan involution and fixing the Cartan subgroup restricts to the original
compact and Cartan preimages. It also fixes the kernel involution. -/
theorem exists_compactCartan_restrictions_of_cover_lift
    {G E : Type*} [Group G] [Group E] [TopologicalSpace E]
    (C : RealCoveringGroup.AlgebraicDoubleCover G E) (θ f : MulAut G)
    (B : Subgroup G) (hcomm : Function.Commute f θ)
    (hfix : ∀ x ∈ borelThetaIntersection θ B, f x = x)
    (α : E ≃ₜ* E) (hα : ∀ x, C.proj (α x) = f (C.proj x)) :
    let D := C.preimage (compactCartanIntersection θ B)
    let K := C.preimage (cartanFixedSubgroup θ)
    ∃ (αM : D ≃ₜ* D) (αK : K ≃ₜ* K),
      (∀ x : D, (αM x : E) = α (x : E)) ∧ (∀ x : K, (αK x : E) = α (x : E)) ∧
      (∀ x : D, C.proj (αM x : E) = C.proj (x : E)) ∧ α C.z = C.z := by
  let D := C.preimage (compactCartanIntersection θ B)
  let K := C.preimage (cartanFixedSubgroup θ)
  have hK (g : G) : f g ∈ cartanFixedSubgroup θ ↔ g ∈ cartanFixedSubgroup θ := by
    rw [mem_cartanFixedSubgroup, mem_cartanFixedSubgroup, ← hcomm g]
    exact f.injective.eq_iff
  have hD (g : G) : f g ∈ compactCartanIntersection θ B ↔ g ∈ compactCartanIntersection θ B := by
    rw [mem_compactCartanIntersection, mem_compactCartanIntersection]
    constructor
    · rintro ⟨hg, hk⟩
      have he : f g = g := f.injective (hfix (f g) hg)
      exact ⟨he ▸ hg, he ▸ hk⟩
    · rintro ⟨hg, hk⟩
      rw [hfix g hg]
      exact ⟨hg, hk⟩
  have restrict (H : Subgroup E) (hH : ∀ x, α x ∈ H ↔ x ∈ H) :
      ∃ αH : H ≃ₜ* H, ∀ x : H, (αH x : E) = α (x : E) := by
    have hm (x : H) : α (x : E) ∈ H := (hH x).mpr x.property
    have hs (x : H) : α.symm (x : E) ∈ H :=
      (hH (α.symm (x : E))).mp ((α.apply_symm_apply (x : E)).symm ▸ x.property)
    exact ⟨{ toFun := fun x ↦ ⟨α (x : E), hm x⟩
             invFun := fun x ↦ ⟨α.symm (x : E), hs x⟩
             left_inv := fun x ↦ Subtype.ext (α.symm_apply_apply (x : E))
             right_inv := fun x ↦ Subtype.ext (α.apply_symm_apply (x : E))
             map_mul' := fun x y ↦ Subtype.ext (α.map_mul (x : E) (y : E))
             continuous_toFun := (α.continuous.comp continuous_subtype_val).subtype_mk _
             continuous_invFun := (α.symm.continuous.comp continuous_subtype_val).subtype_mk _ },
      fun _ ↦ rfl⟩
  obtain ⟨αM, hαM⟩ := restrict D (fun x ↦ by
    change C.proj (α x) ∈ compactCartanIntersection θ B ↔ _
    rw [hα]
    exact hD (C.proj x))
  obtain ⟨αK, hαK⟩ := restrict K (fun x ↦ by
    change C.proj (α x) ∈ cartanFixedSubgroup θ ↔ _
    rw [hα]
    exact hK (C.proj x))
  refine ⟨αM, αK, hαM, hαK, fun x ↦ ?_, ?_⟩
  · rw [hαM, hα]
    exact hfix _ x.property.1
  · have hp : C.proj (α C.z) = 1 := by rw [hα, C.proj_z, map_one]
    exact ((C.kernel_iff _).mp hp).resolve_left
      (fun h ↦ C.z_ne_one (α.injective (h.trans α.map_one.symm)))

/-- A topological group automorphism lifts through a covering homomorphism
if the automorphism and its inverse preserve the image of the fundamental
group of the total space. The lift preserves the identity. -/
theorem exists_coveringMulEquiv_of_fundamentalGroup_range
    {G E : Type*} [Group G] [TopologicalSpace G]
    [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    [PathConnectedSpace E] [LocallyPathConnectedSpace E]
    (p : E →* G) (hp : IsCoveringMap (p : E → G)) (f : G ≃ₜ* G)
    (hf : let q : C(E, G) := ⟨f ∘ p, f.continuous.comp hp.continuous⟩
      (FundamentalGroup.map q (1 : E)).range ≤
        (FundamentalGroup.mapOfEq ⟨p, hp.continuous⟩
          (show p (1 : E) = q 1 by simp [q])).range)
    (hfi : let q : C(E, G) := ⟨f.symm ∘ p, f.symm.continuous.comp hp.continuous⟩
      (FundamentalGroup.map q (1 : E)).range ≤
        (FundamentalGroup.mapOfEq ⟨p, hp.continuous⟩
          (show p (1 : E) = q 1 by simp [q])).range) :
    ∃ F : E ≃ₜ* E, ∀ x, p (F x) = f (p x) := by
  obtain ⟨F, ⟨hF₁, hF⟩, _⟩ := hp.existsUnique_continuousMap_lifts_of_range_le _ hf
  obtain ⟨J, ⟨hJ₁, hJ⟩, _⟩ := hp.existsUnique_continuousMap_lifts_of_range_le _ hfi
  have hprojF (x : E) : p (F x) = f (p x) := congrFun hF x
  have hprojJ (x : E) : p (J x) = f.symm (p x) := congrFun hJ x
  have hmul (x y : E) : F (x * y) = F x * F y := by
    have he := hp.eq_of_comp_eq
      (g₁ := fun t : E × E ↦ F (t.1 * t.2))
      (g₂ := fun t : E × E ↦ F t.1 * F t.2)
      (F.continuous.comp continuous_mul)
      ((F.continuous.comp continuous_fst).mul (F.continuous.comp continuous_snd))
      (funext fun t ↦ by simp [hprojF]) (1, 1)
      (by simp [hF₁])
    exact congrFun he (x, y)
  have hleft : J ∘ F = id := by
    refine hp.eq_of_comp_eq (J.continuous.comp F.continuous) continuous_id ?_ 1 ?_
    · funext x
      simp [Function.comp_def, hprojJ, hprojF]
    · simp [hF₁, hJ₁]
  have hright : F ∘ J = id := by
    refine hp.eq_of_comp_eq (F.continuous.comp J.continuous) continuous_id ?_ 1 ?_
    · funext x
      simp [Function.comp_def, hprojJ, hprojF]
    · simp [hF₁, hJ₁]
  exact ⟨{ toFun := F
           invFun := J
           left_inv := congrFun hleft
           right_inv := congrFun hright
           map_mul' := hmul
           continuous_toFun := F.continuous
           continuous_invFun := J.continuous }, hprojF⟩

/-- For two genuine irreducible representations of a finite central double
cover of an abelian group, the ratio of their central characters extends to
a character of the base. If prescribed central elements act trivially on
both representations, the character is trivial on their images. -/
theorem exists_character_extending_genuine_central_character_ratio
    {A D I : Type*} [CommGroup A] [Finite A] [Group D] [Finite D]
    (C : RealCoveringGroup.AlgebraicDoubleCover A D) (m : I → Subgroup.center D)
    (π₁ π₂ : FDRep ℂ D) [Representation.IsIrreducible π₁.ρ]
    [Representation.IsIrreducible π₂.ρ]
    (hg₁ : C.IsGenuine π₁.ρ) (hg₂ : C.IsGenuine π₂.ρ)
    (hm₁ : ∀ i, π₁.ρ (m i : D) = 1) (hm₂ : ∀ i, π₂.ρ (m i : D) = 1) :
    ∃ (ξ : A →* ℂˣ) (χ₁ χ₂ : Subgroup.center D →* ℂˣ),
      HasCentralCharacter π₁.ρ χ₁ ∧ HasCentralCharacter π₂.ρ χ₂ ∧
      (∀ i, ξ (C.proj (m i : D)) = 1) ∧
      ∀ x : Subgroup.center D, ξ (C.proj (x : D)) * χ₁ x = χ₂ x := by
  classical
  obtain ⟨χ₁, hχ₁⟩ := (exists_central_character_iff C m π₁).mpr ⟨hg₁, hm₁⟩
  obtain ⟨χ₂, hχ₂⟩ := (exists_central_character_iff C m π₂).mpr ⟨hg₂, hm₂⟩
  obtain ⟨η, hη, _⟩ := existsUnique_character_quotient_of_central_characters C m χ₁.1 χ₂.1
    (Units.ext (χ₁.property.1.trans χ₂.property.1.symm)) χ₁.property.2 χ₂.property.2
  let Z₀ := (Subgroup.center D).map C.proj
  let pZ := C.proj.subgroupMap (Subgroup.center D)
  let H₀ : Subgroup Z₀ := Subgroup.closure (Set.range (fun i ↦ pZ (m i)))
  let : Fintype A := Fintype.ofFinite A
  let : HasEnoughRootsOfUnity ℂ (Monoid.exponent A) :=
    HasEnoughRootsOfUnity.of_card_le (Complex.card_rootsOfUnity _).ge
  obtain ⟨ξ, hξ⟩ := MonoidHom.domRestrict_surjective (M := ℂ) Z₀
    (η.comp (QuotientGroup.mk' H₀))
  have hratio (x : Subgroup.center D) : ξ (C.proj (x : D)) = χ₂.1 x / χ₁.1 x :=
    (DFunLike.congr_fun hξ (pZ x)).trans (hη x)
  refine ⟨ξ, χ₁.1, χ₂.1, hχ₁, hχ₂, ?_, fun x ↦ (hratio x).symm ▸ div_mul_cancel _ _⟩
  intro i
  rw [hratio, χ₁.property.2, χ₂.property.2, div_one]

/-- Pullback by a smooth group automorphism preserving each
prescribed rotation up to parameter reversal preserves the spectral bound. -/
theorem hasRepresentationLevelAtMost_comp_of_signed_rotations
    {E H K V J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [Group K] [TopologicalSpace K] [ChartedSpace H K]
    [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]
    (hV : Module.Finite ℂ V) (ρ : Representation ℂ K V)
    (hρ : IsSmoothFiniteRepresentation (I := I) hV ρ) (f : MulAut K)
    (hf : ContMDiff I I ∞ f)
    (γ : J → ℝ → K) (hγ : ∀ j, ContMDiff 𝓘(ℝ, ℝ) I ∞ (γ j))
    (h₀ : ∀ j, γ j 0 = 1)
    (hsgn : ∀ j, (∀ t, f (γ j t) = γ j t) ∨ (∀ t, f (γ j t) = γ j (-t)))
    (c : ℝ)
    (hb : HasRepresentationLevelAtMost hV ρ hρ (fun j ↦ rootCompactGenerator (γ j) (h₀ j)) c) :
    ∃ hρf : IsSmoothFiniteRepresentation (I := I) hV (ρ.comp f.toMonoidHom),
      HasRepresentationLevelAtMost hV (ρ.comp f.toMonoidHom) hρf
        (fun j ↦ rootCompactGenerator (γ j) (h₀ j)) c := by
  let := hV
  let e := (Module.finBasis ℂ V).equivFun
  let σ := ρ.comp f.toMonoidHom
  have hσ : IsSmoothFiniteRepresentation (I := I) hV σ := by
    apply (isSmoothFiniteRepresentation_iff_contMDiff hV σ e).mpr
    intro v
    exact ((isSmoothFiniteRepresentation_iff_contMDiff hV ρ e).mp hρ v).comp hf
  refine ⟨hσ, hb.1, ?_⟩
  intro j a ha
  rcases hsgn j with hj | hj
  · have he := imaginaryFiniteRepresentationDifferential_intertwines_of_curves
      hV hV σ ρ hσ hρ (γ j) (γ j) (hγ j) (hγ j) (h₀ j) (h₀ j)
      (LinearMap.id : V →ₗ[ℂ] V) (fun t v ↦ by simpa [σ] using congrArg (fun k ↦ ρ k v) (hj t))
    have hD :
      imaginaryFiniteRepresentationDifferential hV σ hσ (rootCompactGenerator (γ j) (h₀ j)) =
        imaginaryFiniteRepresentationDifferential hV ρ hρ (rootCompactGenerator (γ j) (h₀ j)) :=
      LinearMap.ext he
    exact hb.2 j a (hD ▸ ha)
  · have hrev : ContMDiff 𝓘(ℝ, ℝ) I ∞ (fun t ↦ γ j (-t)) :=
      (hγ j).comp (contMDiff_id.neg)
    have hrev₀ : γ j (-(0 : ℝ)) = 1 := by simpa using h₀ j
    have he := imaginaryFiniteRepresentationDifferential_intertwines_of_curves
      hV hV σ ρ hσ hρ (γ j) (fun t ↦ γ j (-t)) (hγ j) hrev (h₀ j) hrev₀
      (LinearMap.id : V →ₗ[ℂ] V) (fun t v ↦ by simpa [σ] using congrArg (fun k ↦ ρ k v) (hj t))
    have hD :
      imaginaryFiniteRepresentationDifferential hV σ hσ (rootCompactGenerator (γ j) (h₀ j)) =
        -imaginaryFiniteRepresentationDifferential hV ρ hρ (rootCompactGenerator (γ j) (h₀ j)) := by
      rw [← imaginaryFiniteRepresentationDifferential_neg,
        ← rootCompactGenerator_reverse (γ j) (hγ j)]
      exact LinearMap.ext he
    have hn : (imaginaryFiniteRepresentationDifferential hV ρ hρ
        (rootCompactGenerator (γ j) (h₀ j))).HasEigenvalue (-a) :=
      Module.End.hasEigenvalue_neg_iff.mp (hD ▸ ha)
    simpa only [norm_neg] using hb.2 j (-a) hn

/-- On a central double cover, a lift of the identity on the base that
fixes the kernel is determined by its values on lifts of generators.
In particular, the formula prescribed by a base character on these
generators holds on the entire cover. -/
theorem eq_mul_kernel_of_character_on_generators
    {A D I : Type*} [Group A] [Group D]
    (C : RealCoveringGroup.AlgebraicDoubleCover A D)
    (w : MulAut D) (hproj : ∀ x, C.proj (w x) = C.proj x)
    (hz : w C.z = C.z) (m : I → D)
    (hgen : Subgroup.closure (Set.range (C.proj ∘ m)) = ⊤)
    (ξ : A →* ℂˣ)
    (hm : ∀ i, w (m i) = if ξ (C.proj (m i)) = 1 then m i else C.z * m i)
    (hξ : ∀ a, ξ a = 1 ∨ ξ a = -1) :
    ∀ x, w x = if ξ (C.proj x) = 1 then x else C.z * x := by
  classical
  let N := C.proj.ker
  let z : N := ⟨C.z, C.proj_z⟩
  have hz1 : z ≠ 1 := fun h ↦ C.z_ne_one (congrArg Subtype.val h)
  have hzz : z * z = 1 := Subtype.ext C.z_mul_z
  have hN (x : N) : x = 1 ∨ x = z := by
    rcases (C.kernel_iff (x : D)).mp x.property with h | h
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr (Subtype.ext h)
  let sign : N →* ℂˣ :=
    { toFun := fun x ↦ if x = 1 then 1 else -1
      map_one' := if_pos rfl
      map_mul' := fun x y ↦ by
        rcases hN x with rfl | rfl <;> rcases hN y with rfl | rfl <;> simp [hz1, hzz] }
  have hsign (x : N) : (x : D) = if sign x = 1 then 1 else C.z := by
    rcases hN x with rfl | rfl
    · simp
    · simp [sign, hz1, z]
  let d : D →* N :=
    { toFun := fun x ↦ ⟨w x * x⁻¹, by
        change C.proj (w x * x⁻¹) = 1
        simp [hproj]⟩
      map_one' := Subtype.ext (by
        change w 1 * (1 : D)⁻¹ = 1
        simp)
      map_mul' := fun x y ↦ by
        apply Subtype.ext
        change w (x * y) * (x * y)⁻¹ = (w x * x⁻¹) * (w y * y⁻¹)
        have hker : C.proj (w y * y⁻¹) = 1 := by simp [hproj]
        have hc : Commute x⁻¹ (w y * y⁻¹) := by
          rcases (C.kernel_iff _).mp hker with h | h
          · rw [h]; exact Commute.one_right _
          · rw [h]; exact (C.z_central _).symm
        rw [map_mul, mul_inv_rev, mul_assoc (w x), ← mul_assoc (w y),
          ← hc.eq, mul_assoc] }
  let f := sign.comp d
  have hfker : C.proj.ker ≤ f.ker := by
    intro x hx
    rcases (C.kernel_iff x).mp hx with rfl | rfl
    · exact map_one f
    · change sign (d C.z) = 1
      have hd : d C.z = 1 := Subtype.ext (by change w C.z * C.z⁻¹ = 1; rw [hz, mul_inv_cancel])
      rw [hd, map_one]
  let f₀ := C.proj.liftOfSurjective C.surjective ⟨f, hfker⟩
  have hcomp (x : D) : f₀ (C.proj x) = f x := C.proj.liftOfRightInverse_comp_apply _ _ _ _
  have hbase : f₀ = ξ := by
    apply MonoidHom.eq_of_eqOn_dense hgen
    rintro _ ⟨i, rfl⟩
    rw [Function.comp_apply, hcomp]
    change sign (d (m i)) = ξ (C.proj (m i))
    rcases hξ (C.proj (m i)) with h | h
    · have hd : d (m i) = 1 := Subtype.ext (by
        change w (m i) * (m i)⁻¹ = 1
        rw [hm, if_pos h, mul_inv_cancel])
      rw [hd, map_one, h]
    · have hd : d (m i) = z := Subtype.ext (by
        change w (m i) * (m i)⁻¹ = C.z
        rw [hm, h, if_neg (by simp), mul_assoc, mul_inv_cancel, mul_one])
      rw [hd, h]
      exact if_neg hz1
  intro x
  have hd : w x * x⁻¹ = if ξ (C.proj x) = 1 then 1 else C.z := by
    rw [← hbase, hcomp]
    exact hsign (d x)
  have h := congrArg (· * x) hd
  simpa only [mul_assoc, inv_mul_cancel, mul_one, ite_mul, one_mul] using h

/-- An automorphism of the covering Cartan realizing a base character by
multiplication by the kernel involution transports the genuine class as
specified by the ratio of central characters. -/
theorem nonempty_equiv_comp_of_realized_cartan_character
    {A D V W : Type*} [CommGroup A] [Group D] [Fintype D]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (C : RealCoveringGroup.AlgebraicDoubleCover A D)
    (ρ : Representation ℂ D V) (σ : Representation ℂ D W)
    [Representation.IsIrreducible ρ] [Representation.IsIrreducible σ]
    (hρ : C.IsGenuine ρ) (χ₁ χ₂ : Subgroup.center D →* ℂˣ)
    (hχ₁ : HasCentralCharacter ρ χ₁) (hχ₂ : HasCentralCharacter σ χ₂)
    (ξ : A →* ℂˣ) (hsq : ∀ a : A, a ^ 2 = 1)
    (hξ : ∀ x : Subgroup.center D, ξ (C.proj (x : D)) * χ₁ x = χ₂ x)
    (w : MulAut D)
    (hw : ∀ x, w x = if ξ (C.proj x) = 1 then x else C.z * x) :
    Nonempty (Representation.Equiv (ρ.comp w.toMonoidHom) σ) := by
  classical
  let ρw := ρ.comp w.toMonoidHom
  let e : Subrepresentation ρw ≃o Subrepresentation ρ :=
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
  let : Representation.IsIrreducible ρw := e.isSimpleOrder_iff.mpr inferInstance
  have hgen : C.IsGenuine ρw := by
    intro v
    change ρ (w C.z) v = -v
    rw [hw, C.proj_z, map_one, if_pos rfl]
    exact hρ v
  have hcentral : HasCentralCharacter ρw χ₂ := by
    intro x v
    change ρ (w (x : D)) v = (χ₂ x : ℂ) • v
    rw [hw, ← hξ x]
    split_ifs with hx
    · rw [hx, one_mul, hχ₁]
    · have htwo : (ξ (C.proj (x : D)) : ℂ) ^ 2 = 1 := by
        have he : ξ (C.proj (x : D)) ^ 2 = 1 := by rw [← map_pow, hsq, map_one]
        exact congrArg (fun u : ℂˣ ↦ (u : ℂ)) he
      have hne : (ξ (C.proj (x : D)) : ℂ) ≠ 1 := fun h ↦ hx (Units.ext h)
      have hneg : (ξ (C.proj (x : D)) : ℂ) = -1 := (sq_eq_one_iff.mp htwo).resolve_left hne
      rw [map_mul, Module.End.mul_apply, hρ, hχ₁, Units.val_mul, hneg, mul_smul, neg_one_smul]
  exact nonempty_equiv_of_genuine_central_character C hgen hcentral hχ₂

/-- Two genuine irreducible Cartan types determine signs on the chosen
generating endpoints. An automorphism realizing these signs by inversion
of the corresponding endpoints carries the first type to the second. -/
theorem exists_cartan_character_for_endpoint_transport
    {A D J : Type*} [CommGroup A] [Finite A] [Group D] [Fintype D]
    (C : RealCoveringGroup.AlgebraicDoubleCover A D) (m : J → D)
    (hgen : Subgroup.closure (Set.range (C.proj ∘ m)) = ⊤)
    (hA : ∀ x : A, x ^ 2 = 1) (hm : ∀ j, m j ^ 2 = 1 ∨ m j ^ 2 = C.z)
    (hcentral : ∀ j, m j ^ 2 = 1 → m j ∈ Subgroup.center D)
    (δ₁ δ₂ : FDRep ℂ D) [Representation.IsIrreducible δ₁.ρ] [Representation.IsIrreducible δ₂.ρ]
    (hg₁ : C.IsGenuine δ₁.ρ) (hg₂ : C.IsGenuine δ₂.ρ)
    (hps₁ : ∀ j, ¬ Module.End.HasEigenvalue (δ₁.ρ (m j)) (-1 : ℂ))
    (hps₂ : ∀ j, ¬ Module.End.HasEigenvalue (δ₂.ρ (m j)) (-1 : ℂ)) :
    ∃ ξ : A →* ℂˣ, ∀ (w : MulAut D), (∀ x, C.proj (w x) = C.proj x) → w C.z = C.z →
      (∀ j, w (m j) = if ξ (C.proj (m j)) = 1 then m j else (m j)⁻¹) →
      Nonempty (Representation.Equiv (δ₁.ρ.comp w.toMonoidHom) δ₂.ρ) := by
  classical
  let m₀ (j : {j : J // m j ^ 2 = 1}) : Subgroup.center D := ⟨m j, hcentral j j.property⟩
  have h₁ (j : {j : J // m j ^ 2 = 1}) : δ₁.ρ (m₀ j : D) = 1 :=
    (representation_not_hasEigenvalue_neg_one_iff_eq_one δ₁.ρ (m j) j.property).mp (hps₁ j)
  have h₂ (j : {j : J // m j ^ 2 = 1}) : δ₂.ρ (m₀ j : D) = 1 :=
    (representation_not_hasEigenvalue_neg_one_iff_eq_one δ₂.ρ (m j) j.property).mp (hps₂ j)
  obtain ⟨ξ, χ₁, χ₂, hχ₁, hχ₂, hξ₀, hξ⟩ :=
    exists_character_extending_genuine_central_character_ratio C m₀ δ₁ δ₂ hg₁ hg₂ h₁ h₂
  have hsign (x : A) : ξ x = 1 ∨ ξ x = -1 := by
    have hx : (ξ x : ℂ) ^ 2 = 1 := by
      exact congrArg Units.val (by rw [← map_pow, hA, map_one] : ξ x ^ 2 = 1)
    rcases sq_eq_one_iff.mp hx with h | h
    · exact Or.inl (Units.ext h)
    · exact Or.inr (Units.ext h)
  refine ⟨ξ, fun w hw hz hwm ↦ ?_⟩
  apply nonempty_equiv_comp_of_realized_cartan_character C δ₁.ρ δ₂.ρ hg₁ χ₁ χ₂
    hχ₁ hχ₂ ξ hA hξ w
  apply eq_mul_kernel_of_character_on_generators C w hw hz m hgen ξ _ hsign
  intro j
  by_cases h : ξ (C.proj (m j)) = 1
  · simpa only [if_pos h] using hwm j
  · have hs : m j ^ 2 = C.z := (hm j).resolve_left (fun h₀ ↦ h (hξ₀ ⟨j, h₀⟩))
    have hi : C.z * m j = (m j)⁻¹ := eq_inv_of_mul_eq_one_left (by
      rw [mul_assoc, ← pow_two, hs, C.z_mul_z])
    simpa only [if_neg h, hi] using hwm j

/-- If conjugation preserves each member of a family of generating curves
up to reversal of the parameter, it normalizes the subgroup and its square
acts trivially on that subgroup. -/
theorem mem_normalizer_range_and_conj_sq_eq_of_signed_generating_curves
    {G H J : Type*} [Group G] [Group H]
    (embed : G →* H) (g : H) (γ : J → ℝ → G)
    (hgen : Subgroup.closure (Set.range fun p : J × ℝ ↦ γ p.1 p.2) = ⊤)
    (s : J → ℝ) (hs : ∀ j, s j ^ 2 = 1)
    (hconj : ∀ j t, g * embed (γ j t) * g⁻¹ = embed (γ j (s j * t))) :
    g ∈ Subgroup.normalizer (embed.range : Set H) ∧
      ∀ x : G, g * (g * embed x * g⁻¹) * g⁻¹ = embed x := by
  let f := (MulAut.conj g).toMonoidHom
  let c : J × ℝ → G := fun p ↦ γ p.1 p.2
  let τ : J × ℝ → J × ℝ := fun p ↦ (p.1, s p.1 * p.2)
  have hτ : Function.Involutive τ := by
    intro p
    apply Prod.ext
    · rfl
    · change s p.1 * (s p.1 * p.2) = p.2
      rw [← mul_assoc, ← pow_two, hs, one_mul]
  have hf (p : J × ℝ) : f (embed (c p)) = embed (c (τ p)) := hconj p.1 p.2
  have hrange : Subgroup.closure (Set.range (embed ∘ c)) = embed.range := by
    rw [Set.range_comp, ← MonoidHom.map_closure, hgen, ← MonoidHom.range_eq_map]
  have himage : f '' Set.range (embed ∘ c) = Set.range (embed ∘ c) := by
    rw [← Set.range_comp, show f ∘ (embed ∘ c) = (embed ∘ c) ∘ τ from funext hf]
    exact hτ.surjective.range_comp _
  constructor
  · apply Subgroup.mem_normalizer_iff_map_conj_eq.mpr
    change embed.range.map f = embed.range
    rw [← hrange, MonoidHom.map_closure, himage]
  · have hcomp : f.comp (f.comp embed) = embed := by
      apply MonoidHom.eq_of_eqOn_dense hgen
      rintro _ ⟨p, rfl⟩
      change f (f (embed (c p))) = embed (c p)
      rw [hf, hf, hτ]
    exact DFunLike.congr_fun hcomp

section RealPointNormalizer

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme Opposite TauCeti Topology
open Langlands.AlgebraicGeometry
open scoped CategoryTheory.MonObj MonoidalCategory

local notation "R" => CommRingCat.of ℝ
local notation "Rℂ" => CommRingCat.of ℂ
local notation "S" => specOver ℝ ℝ
local notation "Sℂ" => 𝟙_ (Over (Spec Rℂ))
local notation "Fℂ" => Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap ℝ ℂ)))
set_option quotPrecheck false
local notation "Gℂ[" G "]" => ((Fℂ).mapGrp.obj G)

set_option backward.isDefEq.respectTransparency false in
/-- Conjugation by a complex point normalizing the real-point image induces
a continuous group automorphism of the original real points. -/
theorem exists_realPoint_continuousMulEquiv_of_complex_normalizer
    (G : Grp (Over (Spec R))) [IsAffine G.X.left] [Smooth G.X.hom]
    (g : Sℂ ⟶ Gℂ[G].X)
    (hg : g ∈ Subgroup.normalizer ((realPointComplexificationHom G).range : Set _)) :
    let : G.X.left.Over (Spec R) := ⟨G.X.hom⟩
    let : GrpObj (G.X.left.asOver (Spec R)) := G.grp
    let : TopologicalSpace (S ⟶ G.X) := realPointsTopology G.X.left
    ∃ f : (S ⟶ G.X) ≃ₜ* (S ⟶ G.X), ∀ x,
      realPointComplexificationHom G (f x) = g * realPointComplexificationHom G x * g⁻¹ := by
  let : G.X.left.Over (Spec R) := ⟨G.X.hom⟩
  let : GrpObj (G.X.left.asOver (Spec R)) := G.grp
  let : Smooth (G.X.left ↘ Spec R) := ‹Smooth G.X.hom›
  let : IsAlgebraicGroup G.X.left (Spec R) := {
    toIsAffineGroupScheme := { toGrpObj := G.grp, toIsAffineHom := inferInstance }
    toLocallyOfFiniteType := inferInstance }
  let : TopologicalSpace (S ⟶ G.X) := realPointsTopology G.X.left
  let : TopologicalSpace (points ℝ G.X.left ℝ) := realPointsTopology G.X.left
  let j := realPointComplexificationHom G
  let A := j.range
  let e : (S ⟶ G.X) ≃* A := MulEquiv.ofBijective j.rangeRestrict
    ⟨fun _ _ h ↦ realPointComplexificationHom_injective G (congrArg Subtype.val h),
      fun ⟨_, x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩⟩
  let a : MulAut (Sℂ ⟶ Gℂ[G].X) := MulAut.conj g
  have ha : A.map a.toMonoidHom = A := Subgroup.mem_normalizer_iff_map_conj_eq.mp hg
  let a₀ : MulAut A := (a.subgroupMap A).trans (MulEquiv.subgroupCongr ha)
  let f : MulAut (S ⟶ G.X) := e.trans (a₀.trans e.symm)
  have hf (x : S ⟶ G.X) : j (f x) = g * j x * g⁻¹ := by
    have he := congrArg Subtype.val (e.apply_symm_apply (a₀ (e x)))
    exact he
  obtain ⟨n, r₀, hr₀⟩ := exists_closedImmersion_generalLinear (k := ℝ) G.X.left
  let r : (S ⟶ G.X) →* Matrix.GeneralLinearGroup (Fin n) ℝ :=
    generalLinearRealPointHom G.X.left n r₀
  let : IsClosedImmersion r₀.hom.hom.left := hr₀
  let rℂ : (Sℂ ⟶ Gℂ[G].X) →* Matrix.GeneralLinearGroup (Fin n) ℂ :=
    (generalLinearPointHom G.X.left n ℂ r₀).comp (complexPointMulEquiv G).symm.toMonoidHom
  let Rmap := Matrix.GeneralLinearGroup.map (n := Fin n) (algebraMap ℝ ℂ)
  have hreal (x : S ⟶ G.X) : rℂ (j x) = Rmap (r x) := by
    change generalLinearPointHom G.X.left n ℂ r₀
      ((complexPointMulEquiv G).symm (complexPointMulEquiv G
        (specOverHom ℝ (Algebra.ofId ℝ ℂ) ≫ x))) = Rmap (r x)
    rw [MulEquiv.symm_apply_apply]
    exact GeneralLinear.schemePointsMulEquiv_mapValue n ℝ (Algebra.ofId ℝ ℂ)
      (x ≫ r₀.hom.hom)
  have hRmap : Continuous Rmap := by
    apply Units.continuous_iff.mpr
    have hmap : Continuous (fun m : Matrix (Fin n) (Fin n) ℝ ↦ m.map ((↑) : ℝ → ℂ)) :=
      continuous_matrix fun i k ↦ Complex.continuous_ofReal.comp
        ((continuous_apply k).comp (continuous_apply i))
    exact ⟨hmap.comp Units.continuous_val, hmap.comp Units.continuous_coe_inv⟩
  have hr : IsEmbedding r :=
    (isClosedEmbedding_generalLinearRealPointHom G.X.left n r₀).isEmbedding
  have hc (w : MulAut (S ⟶ G.X)) (u : Sℂ ⟶ Gℂ[G].X)
      (hw : ∀ x, j (w x) = u * j x * u⁻¹) : Continuous w := by
    apply hr.continuous_iff.mpr
    have hmat (x : S ⟶ G.X) :
        Rmap (r (w x)) = rℂ u * Rmap (r x) * (rℂ u)⁻¹ := by
      rw [← hreal, hw, map_mul, map_mul, map_inv, hreal]
    have hU : Continuous (fun x ↦ rℂ u * Rmap (r x) * (rℂ u)⁻¹) :=
      (continuous_const.mul (hRmap.comp hr.continuous)).mul continuous_const
    have hRw : Continuous (fun x ↦ Rmap (r (w x))) := hU.congr fun x ↦ (hmat x).symm
    have hre : Continuous (fun m : Matrix (Fin n) (Fin n) ℂ ↦ m.map Complex.re) :=
      continuous_matrix fun i k ↦ Complex.continuous_re.comp
        ((continuous_apply k).comp (continuous_apply i))
    apply Units.continuous_iff.mpr
    refine ⟨?_, ?_⟩
    · exact (hre.comp (Units.continuous_val.comp hRw)).congr fun x ↦ by
        ext i k
        exact Complex.ofReal_re _
    · exact (hre.comp (Units.continuous_coe_inv.comp hRw)).congr fun x ↦ by
        change (↑(Rmap (r (w x)))⁻¹ : Matrix (Fin n) (Fin n) ℂ).map Complex.re =
          ↑((r (w x))⁻¹)
        rw [← map_inv]
        ext i k
        exact Complex.ofReal_re _
  have hfi (x : S ⟶ G.X) : j (f.symm x) = g⁻¹ * j x * (g⁻¹)⁻¹ := by
    have h := congrArg (fun y ↦ g⁻¹ * y * g) (hf (f.symm x))
    simpa [mul_assoc] using h.symm
  exact ⟨{ toMulEquiv := f, continuous_toFun := hc f g hf,
           continuous_invFun := hc f.symm g⁻¹ hfi }, hf⟩

end RealPointNormalizer

end Langlands.RealCoveringGroups
