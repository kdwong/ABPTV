import LanglandsLean.RepresentationTheory.RealCoveringGroups.CoveredImaginaryCorootConjugacy
import LanglandsLean.RepresentationTheory.RealCoveringGroups.NoncompactCorootDifference
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OddTypeBStronglyOrthogonal
import LanglandsLean.RepresentationTheory.RealCoveringGroups.ComplexSplitCartan
import LanglandsLean.AlgebraicGroups.RootData.ShortRootDifferences

/-!
# Noncompact short coroots in odd type B

Home node: `unitary_shimura.odd_type_b_generator_conjugacy`.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false

open scoped ContDiff Manifold TensorProduct Matrix Matrix.Norms.Operator
open LieAlgebra LieModule
open scoped Classical

namespace Langlands.RealCoveringGroups

private theorem exists_rootEquiv_to_realCartan_of_complex_map
    {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L] [IsKilling ℝ L]
    [IsKilling ℂ (ℂ ⊗[ℝ] L)]
    (a b : LieSubalgebra ℝ L) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a L]
    [(complexifiedLieSubalgebra b).IsCartanSubalgebra]
    (c : (ℂ ⊗[ℝ] L) ≃ₗ⁅ℂ⁆ (ℂ ⊗[ℝ] L))
    (hbc : complexifiedLieSubalgebra b = (complexifiedLieSubalgebra a).map c.toLieHom) :
    ∃ f : a.root ≃ (complexifiedLieSubalgebra b).root,
      (∀ i, ((IsKilling.coroot (f i).1 : complexifiedLieSubalgebra b) : ℂ ⊗[ℝ] L) =
        c ((1 : ℂ) ⊗ₜ[ℝ] ((IsKilling.coroot i.1 : a) : L))) ∧
      (∀ i j, (IsKilling.rootSystem a).pairingIn ℤ i j =
        (IsKilling.rootSystem (complexifiedLieSubalgebra b)).pairingIn ℤ (f i) (f j)) ∧
      ∀ i, ((IsKilling.rootSystem a).posRootForm ℤ).rootLength i =
        ((IsKilling.rootSystem (complexifiedLieSubalgebra b)).posRootForm ℤ).rootLength (f i) := by
  let aC := complexifiedLieSubalgebra a
  let : aC.IsCartanSubalgebra := isCartanSubalgebra_complexifiedLieSubalgebra a
  let t := aC.map c.toLieHom
  let : t.IsCartanSubalgebra := isCartanSubalgebra_map_lieEquiv aC c
  obtain ⟨f, _, hcor, hpair, hlen⟩ := exists_cayleyCartan_rootEquiv_preserves_length a c
  have hresult (d : LieSubalgebra ℂ (ℂ ⊗[ℝ] L)) (hd : d = t) [d.IsCartanSubalgebra] :
      ∃ g : a.root ≃ d.root,
        (∀ i, ((IsKilling.coroot (g i).1 : d) : ℂ ⊗[ℝ] L) =
          c ((1 : ℂ) ⊗ₜ[ℝ] ((IsKilling.coroot i.1 : a) : L))) ∧
        (∀ i j, (IsKilling.rootSystem a).pairingIn ℤ i j =
          (IsKilling.rootSystem d).pairingIn ℤ (g i) (g j)) ∧
        ∀ i, ((IsKilling.rootSystem a).posRootForm ℤ).rootLength i =
          ((IsKilling.rootSystem d).posRootForm ℤ).rootLength (g i) := by
    subst d
    exact ⟨f, hcor, hpair, hlen⟩
  exact hresult (complexifiedLieSubalgebra b) hbc

private theorem root_sub_eq_of_pairingIn_eq
    {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L] [IsKilling ℝ L]
    [IsKilling ℂ (ℂ ⊗[ℝ] L)]
    (a : LieSubalgebra ℝ L) [a.IsCartanSubalgebra] [IsTriangularizable ℝ a L]
    (b : LieSubalgebra ℂ (ℂ ⊗[ℝ] L)) [b.IsCartanSubalgebra]
    (f : a.root ≃ b.root)
    (hpair : ∀ i j, (IsKilling.rootSystem a).pairingIn ℤ i j =
      (IsKilling.rootSystem b).pairingIn ℤ (f i) (f j))
    (i j k : a.root)
    (hsub : (IsKilling.rootSystem a).root k =
      (IsKilling.rootSystem a).root i - (IsKilling.rootSystem a).root j) :
    ((f k).1 : b →ₗ[ℂ] ℂ) = ((f i).1 : b →ₗ[ℂ] ℂ) - ((f j).1 : b →ₗ[ℂ] ℂ) := by
  let P := IsKilling.rootSystem a
  let Q := IsKilling.rootSystem b
  let D : b →ₗ[ℂ] ℂ := (f k).1 - ((f i).1 : b →ₗ[ℂ] ℂ) + ((f j).1 : b →ₗ[ℂ] ℂ)
  have hzero (r : a.root) : D (Q.coroot (f r)) = 0 := by
    have hz : P.pairingIn ℤ k r = P.pairingIn ℤ i r - P.pairingIn ℤ j r := by
      apply FaithfulSMul.algebraMap_injective ℤ ℝ
      rw [map_sub, P.algebraMap_pairingIn, P.algebraMap_pairingIn, P.algebraMap_pairingIn]
      exact LinearMap.congr_fun hsub (IsKilling.coroot r.1)
    change Q.pairing (f k) (f r) - Q.pairing (f i) (f r) + Q.pairing (f j) (f r) = 0
    rw [← Q.algebraMap_pairingIn ℤ (f k) (f r),
      ← Q.algebraMap_pairingIn ℤ (f i) (f r),
      ← Q.algebraMap_pairingIn ℤ (f j) (f r),
      ← hpair k r, ← hpair i r, ← hpair j r, hz, map_sub]
    ring
  have hle : Submodule.span ℂ (Set.range Q.coroot) ≤ D.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨q, rfl⟩
    obtain ⟨r, rfl⟩ := f.surjective q
    exact hzero r
  have hD : D = 0 := by
    apply LinearMap.ker_eq_top.mp
    apply top_unique
    rw [← RootPairing.IsRootSystem.span_coroot_eq_top (P := Q)]
    exact hle
  have hid : D = ((f k).1 : b →ₗ[ℂ] ℂ) -
      (((f i).1 : b →ₗ[ℂ] ℂ) - ((f j).1 : b →ₗ[ℂ] ℂ)) := by
    dsimp only [D]
    abel
  exact sub_eq_zero.mp (hid.symm.trans hD)

local instance : ENat.LEInfty (minSmoothness ℝ 3) := ⟨by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out⟩

local instance {G E : Type*} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G] :
    FiniteDimensional ℝ (GroupLieAlgebra 𝓘(ℝ, E) G) :=
  inferInstanceAs (FiniteDimensional ℝ E)

set_option backward.isDefEq.respectTransparency false in
private theorem cartanInvolution_of_intertwining_lieEquiv
    {L₁ L₂ : Type*} [LieRing L₁] [LieAlgebra ℝ L₁] [FiniteDimensional ℝ L₁]
    [LieAlgebra.IsSemisimple ℝ L₁]
    [LieRing L₂] [LieAlgebra ℝ L₂] [FiniteDimensional ℝ L₂]
    [LieAlgebra.IsSemisimple ℝ L₂]
    (e : L₁ ≃ₗ⁅ℝ⁆ L₂) (ϑ : L₁ ≃ₗ⁅ℝ⁆ L₁) (θ : L₂ ≃ₗ⁅ℝ⁆ L₂)
    (hθ : IsCartanInvolution θ) (he : ∀ x, e (ϑ x) = θ (e x)) :
    IsCartanInvolution ϑ := by
  constructor
  · intro x
    exact e.injective ((he (ϑ x)).trans ((congrArg θ (he x)).trans (hθ.1 (e x))))
  · intro x hx
    have hxe : e x ≠ 0 := fun hz ↦ hx (e.injective (hz.trans e.map_zero.symm))
    have h := hθ.2 (e x) hxe
    change 0 < -killingForm ℝ L₂ (e x) (θ (e x)) at h
    change 0 < -killingForm ℝ L₁ x (ϑ x)
    rw [← LieAlgebra.killingForm_of_equiv_apply e x (ϑ x), he]
    exact h

private theorem noncompact_of_coroot_eq_of_cartan_eq
    {V : Type*} [LieRing V] [LieAlgebra ℂ V] [FiniteDimensional ℂ V] [IsKilling ℂ V]
    (b d : LieSubalgebra ℂ V) [b.IsCartanSubalgebra] [d.IsCartanSubalgebra]
    (hbd : b = d) (α : b.root) (β : d.root)
    (hcor : ((IsKilling.coroot α.1 : b) : V) = ((IsKilling.coroot β.1 : d) : V))
    (θ : V ≃ₗ⁅ℂ⁆ V) (hNC : ∀ z ∈ rootSpace b (α.1 : b → ℂ), θ z = -z) :
    ∀ z ∈ rootSpace d (β.1 : d → ℂ), θ z = -z := by
  subst d
  have hEq : α = β := by
    apply (IsKilling.rootSystem b).coroot.injective
    exact Subtype.ext hcor
  subst β
  exact hNC

set_option maxHeartbeats 4000000 in
/-- Every noncompact imaginary strictly short coroot in standard odd-rank B
coordinates is conjugate up to sign to a prescribed original short generator.
The comparison is made at the prescribed fundamental Cartan of the original cover.

Blueprint: unitary_shimura.odd_type_b_generator_conjugacy
-/
theorem exists_preimageIdentity_conjugates_odd_type_b_noncompact_short_coroot
    {G D E F : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [T2Space D]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [ChartedSpace F D] [LieGroup 𝓘(ℝ, F) ∞ D]
    (C : RealCoveringGroup.AlgebraicDoubleCover D G)
    (hC : IsLieGroupDoubleCover (IG := 𝓘(ℝ, F)) (IE := 𝓘(ℝ, E)) C)
    (θ : MulAut D) (hs : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, F) ∞ θ)
    (hi : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, F) ∞ θ.symm)
    [CompactSpace (cartanFixedSubgroup θ)]
    {n : ℕ} (ρ : D →* (Matrix (Fin n) (Fin n) ℝ)ˣ)
    (hρ : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, Matrix (Fin n) (Fin n) ℝ) ∞ ρ)
    (hρi : Function.Injective ρ)
    [IsKilling ℝ (GroupLieAlgebra 𝓘(ℝ, F) D)]
    [IsKilling ℝ (GroupLieAlgebra 𝓘(ℝ, E) G)]
    (hθ : IsCartanInvolution (mulAutDifferential θ hs hi))
    (ϑ : GroupLieAlgebra 𝓘(ℝ, E) G ≃ₗ⁅ℝ⁆ GroupLieAlgebra 𝓘(ℝ, E) G)
    (hϑ : ∀ x, doubleCoverDifferential hC (ϑ x) =
      mulAutDifferential θ hs hi (doubleCoverDifferential hC x))
    (a b : LieSubalgebra ℝ (GroupLieAlgebra 𝓘(ℝ, E) G))
    [a.IsCartanSubalgebra] [IsTriangularizable ℝ a (GroupLieAlgebra 𝓘(ℝ, E) G)]
    [b.IsCartanSubalgebra]
    (ha : ∀ x : a, ϑ (x : GroupLieAlgebra 𝓘(ℝ, E) G) = -(x : _))
    (hbStable : ∀ x ∈ b, ϑ x ∈ b)
    (hbCentral : ∀ x : fixedLieSubalgebra ϑ,
      (∀ y ∈ b ⊓ fixedLieSubalgebra ϑ, ⁅(x : _), y⁆ = 0) ↔
        (x : GroupLieAlgebra 𝓘(ℝ, E) G) ∈ b)
    (φ : a.root → SpecialLinear.sl (Fin 2) ℝ →ₗ⁅ℝ⁆ GroupLieAlgebra 𝓘(ℝ, E) G)
    (hφ : ∀ j, φ j ≠ 0)
    (he : ∀ j : a.root, φ j sl2E ∈ weightSpace (GroupLieAlgebra 𝓘(ℝ, E) G) (j.1 : a → ℝ))
    (hτ : ∀ j X, φ j (sl2NegativeTranspose X) = ϑ (φ j X))
    {J : Type*} [Fintype J] [Nonempty J]
    (coords : Module.Basis ((J × Fin 2) ⊕ Unit) ℝ (Module.Dual ℝ a))
    (scale : ℝ) (hscale : 0 < scale)
    (hform : ∀ i j, ((IsKilling.rootSystem a).posRootForm ℤ).form (coords i) (coords j) =
      if i = j then scale else 0)
    (hroots : Set.range (IsKilling.rootSystem a).root = Langlands.RootData.rootSetB coords)
    :
    let L := GroupLieAlgebra 𝓘(ℝ, E) G
    let bC := complexifiedLieSubalgebra b
    letI : bC.IsCartanSubalgebra := isCartanSubalgebra_complexifiedLieSubalgebra b
    letI : IsKilling ℂ (ℂ ⊗[ℝ] L) := isKilling_complexification
    ∀ η : bC.root,
      (∀ z ∈ rootSpace bC (η.1 : bC → ℂ), complexificationLieEquiv ϑ z = -z) →
      (∃ ξ : bC.root, ((IsKilling.rootSystem bC).posRootForm ℤ).rootLength η <
        ((IsKilling.rootSystem bC).posRootForm ℤ).rootLength ξ) →
      ∃ α : a.root,
        (∃ ξ : a.root, ((IsKilling.rootSystem a).posRootForm ℤ).rootLength α <
          ((IsKilling.rootSystem a).posRootForm ℤ).rootLength ξ) ∧
        ∃ k : C.preimage (cartanFixedSubgroup θ),
          k ∈ connectedComponent (1 : C.preimage (cartanFixedSubgroup θ)) ∧
          (((IsKilling.coroot η.1 : bC) : ℂ ⊗[ℝ] L) =
            complexificationLieEquiv (LieGroups.lieAdjointEquiv (I := 𝓘(ℝ, E)) (k : G))
              (Complex.I ⊗ₜ[ℝ] normalizedRootGenerator (φ α)) ∨
          ((IsKilling.coroot η.1 : bC) : ℂ ⊗[ℝ] L) =
            -complexificationLieEquiv (LieGroups.lieAdjointEquiv (I := 𝓘(ℝ, E)) (k : G))
              (Complex.I ⊗ₜ[ℝ] normalizedRootGenerator (φ α))) := by
  intro L bC
  let : bC.IsCartanSubalgebra := isCartanSubalgebra_complexifiedLieSubalgebra b
  let I := 𝓘(ℝ, E)
  let e := doubleCoverDifferential hC
  let θd := mulAutDifferential θ hs hi
  let ϑC := complexificationLieEquiv ϑ
  let hK : IsKilling ℂ (ℂ ⊗[ℝ] L) := isKilling_complexification
  have hCartan : IsCartanInvolution ϑ :=
    cartanInvolution_of_intertwining_lieEquiv e ϑ θd hθ hϑ
  let Z (j : a.root) := normalizedRootGenerator (φ j)
  obtain ⟨S, s, hsMem, _, hS, hker, hsShort, _⟩ :=
    exists_stronglyOrthogonal_family_with_short_of_rootSetB_odd
      a coords scale hscale hform hroots
  let j := s
  have hj : j ∈ S := hsMem
  obtain ⟨c, b₁, hb₁, hsum, hBC, _, hc, hstable₁, hfix, _⟩ :=
    exists_cayley_realCartan_fixes_commonRootKernel a ϑ ha S hS φ
      (fun j _ ↦ hφ j) (fun j _ ↦ he j) (fun j _ ↦ hτ j)
  let : b₁.IsCartanSubalgebra := hb₁
  have hbT : b₁.toSubmodule = Submodule.span ℝ (Z '' (↑S : Set a.root)) := by
    rw [hker, Submodule.map_bot, bot_sup_eq] at hsum
    exact hsum
  have hcentral (x : fixedLieSubalgebra ϑ) :
      (∀ y ∈ b₁ ⊓ fixedLieSubalgebra ϑ, ⁅(x : L), y⁆ = 0) ↔ (x : L) ∈ b₁ := by
    constructor
    · intro hx
      have hn : (x : L) ∈ b₁.normalizer := by
        apply (b₁.mem_normalizer_iff (x : L)).mpr
        intro y hy
        have hyT : y ∈ Submodule.span ℝ (Z '' (↑S : Set a.root)) := hbT ▸ hy
        have hyB : y ∈ (b₁ ⊓ fixedLieSubalgebra ϑ).toSubmodule := hfix.symm ▸ hyT
        rw [hx y hyB]
        exact b₁.zero_mem
      rwa [LieSubalgebra.IsCartanSubalgebra.self_normalizing] at hn
    · intro hx y hy
      have hyB : y ∈ b₁ := (show y ∈ b₁ ∧ y ∈ fixedLieSubalgebra ϑ from hy).1
      exact congrArg Subtype.val (trivial_lie_zero b₁ b₁ ⟨_, hx⟩ ⟨_, hyB⟩)
  let aC := complexifiedLieSubalgebra a
  let : aC.IsCartanSubalgebra := isCartanSubalgebra_complexifiedLieSubalgebra a
  let t := aC.map c.toLieHom
  let : t.IsCartanSubalgebra := isCartanSubalgebra_map_lieEquiv aC c
  have hstablet (z : t) : ϑC (z : ℂ ⊗[ℝ] L) ∈ t := by
    change ϑC (z : ℂ ⊗[ℝ] L) ∈ (complexifiedLieSubalgebra a).map c.toLieHom
    rw [← hBC]
    exact complexificationLieEquiv_mem_complexifiedLieSubalgebra b₁ ϑ hstable₁
      (by rw [hBC]; exact z.property)
  obtain ⟨f₀, _, hcor₀, _, _⟩ := exists_cayleyCartan_rootEquiv_preserves_length a c
  let β := f₀ j
  have hcor : ((IsKilling.coroot β.1 : t) : ℂ ⊗[ℝ] L) = Complex.I ⊗ₜ[ℝ] Z j :=
    (hcor₀ j).trans (hc j hj).1
  obtain ⟨_, hNC, _⟩ := noncompact_imaginary_root_of_normalized_cayley a ϑ hCartan.1
    ha j (φ j) (hφ j) (he j) (hτ j) c (hc j hj).2 β (hcor₀ j) hstablet
  obtain ⟨u, hu, huMap⟩ := exists_preimageIdentity_maps_fundamentalCartan C hC θ hs hi ρ hρ hρi
    hθ ϑ hϑ b₁ b hcentral hbCentral
  let A := LieGroups.lieAdjointEquiv (I := I) (u : G)
  let AC := complexificationLieEquiv A
  have hAd (x : L) : e (A x) =
      LieGroups.lieAdjoint (I := 𝓘(ℝ, F)) (C.proj (u : G)) (e x) := by
    exact LieGroups.homLieDifferential_adjoint C.proj hC.2 (u : G) x
  have hcomm (x : L) : ϑ (A x) = A (ϑ x) := by
    apply e.injective
    have hgθ : θ (C.proj (u : G)) = C.proj (u : G) :=
      (mem_cartanFixedSubgroup θ (C.proj (u : G))).mp u.property
    have hd := LieGroups.homLieDifferential_adjoint θ.toMonoidHom hs
      (C.proj (u : G)) (e x)
    change θd (LieGroups.lieAdjoint (I := 𝓘(ℝ, F)) (C.proj (u : G)) (e x)) =
      LieGroups.lieAdjoint (I := 𝓘(ℝ, F)) (θ (C.proj (u : G))) (θd (e x)) at hd
    rw [hgθ] at hd
    calc
      e (ϑ (A x)) = θd (e (A x)) := hϑ _
      _ = θd (LieGroups.lieAdjoint (I := 𝓘(ℝ, F)) (C.proj (u : G)) (e x)) :=
        congrArg θd (hAd x)
      _ = LieGroups.lieAdjoint (I := 𝓘(ℝ, F)) (C.proj (u : G)) (θd (e x)) := hd
      _ = LieGroups.lieAdjoint (I := 𝓘(ℝ, F)) (C.proj (u : G)) (e (ϑ x)) :=
        congrArg (fun z ↦ LieGroups.lieAdjoint (I := 𝓘(ℝ, F)) (C.proj (u : G)) z)
          (hϑ x).symm
      _ = e (A (ϑ x)) := (hAd (ϑ x)).symm
  have hcommC (z : ℂ ⊗[ℝ] L) : ϑC (AC z) = AC (ϑC z) :=
    complexificationLieEquiv_commutes ϑ A hcomm z
  let t' := t.map AC.toLieHom
  let : t'.IsCartanSubalgebra := isCartanSubalgebra_map_lieEquiv t AC
  have hMap : t' = bC := calc
    t' = (complexifiedLieSubalgebra b₁).map AC.toLieHom :=
      congrArg (fun d : LieSubalgebra ℂ (ℂ ⊗[ℝ] L) ↦ d.map AC.toLieHom) hBC.symm
    _ = complexifiedLieSubalgebra (b₁.map A.toLieHom) :=
      (complexifiedLieSubalgebra_map_lieEquiv b₁ A).symm
    _ = bC := congrArg complexifiedLieSubalgebra huMap
  obtain ⟨F, hcorF, hspace, hlenF⟩ := exists_rootEquiv_of_complexCartan_map t AC
  have hstable : ∀ z : t', ϑC (z : ℂ ⊗[ℝ] L) ∈ t' := by
    intro z
    let w : ℂ ⊗[ℝ] L := z
    change ϑC w ∈ t'
    have hw : w ∈ bC := hMap ▸ (show w ∈ t' from z.property)
    exact hMap.symm ▸ complexificationLieEquiv_mem_complexifiedLieSubalgebra b ϑ hbStable hw
  have hNC' : ∀ z ∈ rootSpace t' ((F β).1 : t' → ℂ), ϑC z = -z := by
    intro z hz
    obtain ⟨x, rfl⟩ := AC.surjective z
    change ϑC (AC x) = -AC x
    rw [hcommC, hNC x ((hspace β x).mp hz), map_neg]
  let c' := c.trans AC
  have hbc : bC = aC.map c'.toLieHom := by
    calc
      bC = t' := hMap.symm
      _ = (aC.map c.toLieHom).map AC.toLieHom := rfl
      _ = aC.map c'.toLieHom := by
        ext z
        constructor
        · rintro ⟨y, ⟨x, hx, rfl⟩, rfl⟩
          exact ⟨x, hx, rfl⟩
        · rintro ⟨x, hx, rfl⟩
          exact ⟨c x, ⟨x, hx, rfl⟩, rfl⟩
  obtain ⟨f, hcorf, hpairf, hlenf⟩ :=
    exists_rootEquiv_to_realCartan_of_complex_map a b c' hbc
  have hcs : ((IsKilling.coroot (f j).1 : bC) : ℂ ⊗[ℝ] L) =
      AC (Complex.I ⊗ₜ[ℝ] Z j) := by
    rw [hcorf]
    change AC (c ((1 : ℂ) ⊗ₜ[ℝ] ((IsKilling.coroot j.1 : a) : L))) = _
    rw [(hc j hj).1]
  have hNCs : ∀ z ∈ rootSpace bC ((f j).1 : bC → ℂ), ϑC z = -z := by
    apply noncompact_of_coroot_eq_of_cartan_eq t' bC hMap (F β) (f j) ?_ ϑC hNC'
    exact (hcorF β).trans ((congrArg AC hcor).trans hcs.symm)
  have hfixed₁ (x : L) (hx : x ∈ b₁) : ϑ x = x := by
    have hxT : x ∈ Submodule.span ℝ (Z '' (↑S : Set a.root)) := hbT ▸ hx
    have hxF : x ∈ (b₁ ⊓ fixedLieSubalgebra ϑ).toSubmodule := hfix.symm ▸ hxT
    exact (mem_fixedLieSubalgebra ϑ x).mp
      (show x ∈ b₁ ∧ x ∈ fixedLieSubalgebra ϑ from hxF).2
  have hfixedReal (x : L) (hx : x ∈ b) : ϑ x = x := by
    have hxM : x ∈ b₁.map A.toLieHom := huMap.symm ▸ hx
    obtain ⟨y, hy, hyx⟩ := hxM
    rw [← hyx]
    change ϑ (A y) = A y
    rw [hcomm, hfixed₁ y hy]
  have hfixedC (z : bC) : ϑC (z : ℂ ⊗[ℝ] L) = z := by
    obtain ⟨hr, hi⟩ := (mem_complexifiedLieSubalgebra_iff b (z : ℂ ⊗[ℝ] L)).mp z.property
    calc
      ϑC (z : ℂ ⊗[ℝ] L) = ϑC ((1 : ℂ) ⊗ₜ[ℝ] complexificationPart Complex.reLm z +
          Complex.I ⊗ₜ[ℝ] complexificationPart Complex.imLm z) :=
        congrArg ϑC (complexification_eq_parts (z : ℂ ⊗[ℝ] L))
      _ = (1 : ℂ) ⊗ₜ[ℝ] complexificationPart Complex.reLm z +
          Complex.I ⊗ₜ[ℝ] complexificationPart Complex.imLm z := by
        change complexificationLieEquiv ϑ _ = _
        simp only [map_add, complexificationLieEquiv_tmul, hfixedReal _ hr, hfixedReal _ hi]
      _ = z := (complexification_eq_parts (z : ℂ ⊗[ℝ] L)).symm
  let P := IsKilling.rootSystem a
  let Q := IsKilling.rootSystem bC
  let B := P.posRootForm ℤ
  have hjshort : ∃ ξ : a.root, B.rootLength j < B.rootLength ξ := by
    obtain ⟨ξ, _, hξ⟩ := hsShort
    exact ⟨ξ, hξ⟩
  intro η hηNC hηshort
  obtain ⟨r, rfl⟩ := f.surjective η
  have hrshort : ∃ ξ : a.root, B.rootLength r < B.rootLength ξ := by
    obtain ⟨ξ, hξ⟩ := hηshort
    obtain ⟨q, rfl⟩ := f.surjective ξ
    refine ⟨q, ?_⟩
    rw [hlenf r, hlenf q]
    exact hξ
  by_cases hrj : r = j
  · refine ⟨j, hjshort, u, hu, Or.inl ?_⟩
    simpa only [hrj] using hcs
  by_cases hneg : P.root j = -P.root r
  · have hroot : P.root r = -P.root j := by rw [hneg, neg_neg]
    have hr : r = P.reflectionPerm j j := P.root.injective (by
      rw [P.root_reflectionPerm, P.reflection_apply_self]
      exact hroot)
    have hcorNeg : (IsKilling.coroot r.1 : a) = -(IsKilling.coroot j.1 : a) := by
      change P.coroot r = -P.coroot j
      rw [hr, P.coroot_reflectionPerm, P.coreflection_apply_self]
    have hresult : ((IsKilling.coroot (f r).1 : bC) : ℂ ⊗[ℝ] L) =
        -AC (Complex.I ⊗ₜ[ℝ] Z j) := by
      rw [hcorf r, hcorNeg]
      change c' ((1 : ℂ) ⊗ₜ[ℝ] (-((IsKilling.coroot j.1 : a) : L))) = _
      rw [TensorProduct.tmul_neg, map_neg, ← hcorf j]
      exact congrArg Neg.neg hcs
    exact ⟨j, hjshort, u, hu, Or.inr hresult⟩
  obtain ⟨δ, hδ, hδj, hjδ⟩ :=
    Langlands.RootData.exists_difference_root_of_short_roots_of_rootSetB
      P B coords scale hscale
        (fun i k ↦ by by_cases h : i = k <;> simpa [h] using hform i k)
        hroots j r hjshort hrshort (Ne.symm hrj) hneg
  have hdiff := root_sub_eq_of_pairingIn_eq a bC f hpairf j r δ hδ
  have hδjZ : P.pairingIn ℤ δ j = 2 := by
    have h := (P.algebraMap_pairingIn ℤ δ j).trans hδj
    change (P.pairingIn ℤ δ j : ℝ) = 2 at h
    exact_mod_cast h
  have hjδZ : P.pairingIn ℤ j δ = 1 := by
    have h := (P.algebraMap_pairingIn ℤ j δ).trans hjδ
    change (P.pairingIn ℤ j δ : ℝ) = 1 at h
    exact_mod_cast h
  have hδjC : (f δ).1 (IsKilling.coroot (f j).1) = 2 := by
    change Q.pairing (f δ) (f j) = 2
    rw [← Q.algebraMap_pairingIn ℤ, ← hpairf δ j, hδjZ]
    norm_num
  have hjδC : (f j).1 (IsKilling.coroot (f δ).1) = 1 := by
    change Q.pairing (f j) (f δ) = 1
    rw [← Q.algebraMap_pairingIn ℤ, ← hpairf j δ, hjδZ]
    norm_num
  obtain ⟨v, hv, hvcor⟩ := exists_preimageIdentity_conjugates_noncompact_coroots_of_difference
    C hC θ hs hi ρ hρ hρi hθ ϑ hϑ b hfixedC (f j) (f r) (f δ)
      hdiff hδjC hjδC hNCs hηNC
  let K := C.preimage (cartanFixedSubgroup θ)
  have hmul : complexificationLieEquiv
      (LieGroups.lieAdjointEquiv (I := I) ((v * u : K) : G))
      (Complex.I ⊗ₜ[ℝ] Z j) =
      complexificationLieEquiv (LieGroups.lieAdjointEquiv (I := I) (v : G))
        (AC (Complex.I ⊗ₜ[ℝ] Z j)) := by
    simp only [AC, complexificationLieEquiv_tmul]
    change Complex.I ⊗ₜ[ℝ] LieGroups.lieAdjoint (I := I) ((v * u : K) : G) (Z j) = _
    rw [Subgroup.coe_mul, LieGroups.lieAdjoint_mul, ContinuousLinearMap.comp_apply]
    rfl
  refine ⟨j, hjshort, v * u, (Subgroup.connectedComponentOfOne K).mul_mem hv hu, Or.inl ?_⟩
  exact hvcor.symm.trans ((congrArg
    (complexificationLieEquiv (LieGroups.lieAdjointEquiv (I := I) (v : G))) hcs).trans hmul.symm)

end Langlands.RealCoveringGroups
