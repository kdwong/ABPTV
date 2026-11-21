import LanglandsLean.RepresentationTheory.RealCoveringGroups.HomogeneousRestrictionHighestWeights
import LanglandsLean.RepresentationTheory.RealCoveringGroups.EnvelopingSymmetrization
import LanglandsLean.RepresentationTheory.RealCoveringGroups.HarishChandraProjectionFiltration
import LanglandsLean.RepresentationTheory.RealCoveringGroups.OppositeHarishChandraInvariantImage

/-!
# Homogeneous Chevalley restriction and the shifted opposite projection

Averaging gives invariant symmetric tensor representatives of invariant
filtered classes. Homogeneous restriction and central symmetrization
then supply the lifts for the shifted opposite projection.

Home node: `unitary_shimura.infinitesimal_character`.
-/

noncomputable section

open Function Module LieAlgebra LieModule TauCeti.UniversalEnvelopingAlgebra
open scoped TensorProduct Classical

namespace Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing

local notation "U" => UniversalEnvelopingAlgebra ℂ
local notation "ι" => UniversalEnvelopingAlgebra.ι ℂ

private theorem exists_invariant_symmetricPower_representative
    {l Γ : Type*} [LieRing l] [LieAlgebra ℂ l] [Group Γ] [Fintype Γ]
    (σ : Γ →* (U l ≃ₐ[ℂ] U l)) (c : Γ → l →ₗ[ℂ] l)
    (hc : ∀ w X, σ w (ι X) = ι (c w X))
    (hc_mul : ∀ w v X, c (w * v) X = c w (c v X))
    (n : ℕ)
    (A : Γ → Sym[ℂ]^n l →ₗ[ℂ] Sym[ℂ]^n l)
    (hA : ∀ (w : Γ) (v : Fin n → l),
      A w (SymmetricPower.tprod ℂ v) = SymmetricPower.tprod ℂ (c w ∘ v))
    (S : Sym[ℂ]^n l →ₗ[ℂ] U l)
    (hS : ∀ v : Fin n → l, S (SymmetricPower.tprod ℂ v) =
      (n.factorial : ℂ)⁻¹ • ∑ e : Equiv.Perm (Fin n), ((List.ofFn (v ∘ e)).map ⇑ι).prod)
    (hSlead : ∀ v : Fin n → l, S (SymmetricPower.tprod ℂ v) - ((List.ofFn v).map ⇑ι).prod ∈
      pbwFiltrationPrevious ℂ l n)
    (u : U l) (hu : u ∈ pbwFiltration ℂ l n) (hfix : ∀ w, σ w u = u) :
    ∃ b : Sym[ℂ]^n l, (∀ w, A w b = b) ∧ u - S b ∈ pbwFiltrationPrevious ℂ l n := by
  have hword (w : Γ) (xs : List l) :
      σ w ((xs.map ⇑ι).prod) = ((xs.map (fun X ↦ ι (c w X))).prod) := by
    rw [map_list_prod, List.map_map]
    congr 1
    apply List.map_congr_left
    intro X _
    exact hc w X
  have hfilter (w : Γ) (k : ℕ) :
      pbwFiltration ℂ l k ≤ (pbwFiltration ℂ l k).comap (σ w).toLinearEquiv.toLinearMap := by
    apply (pbwFiltration_le_iff ℂ l).mpr
    intro xs hx
    change σ w ((xs.map ⇑ι).prod) ∈ pbwFiltration ℂ l k
    rw [hword]
    have hm := prod_map_ι_mem_pbwFiltration ℂ l (l := xs.map (c w)) (by simpa using hx)
    simpa only [List.map_map, Function.comp_def] using hm
  have hlower (w : Γ) :
      pbwFiltrationPrevious ℂ l n ≤
        (pbwFiltrationPrevious ℂ l n).comap (σ w).toLinearEquiv.toLinearMap := by
    cases n with
    | zero => simp
    | succ k => simpa only [pbwFiltrationPrevious_succ] using hfilter w k
  have hA_mul (w v : Γ) : A (w * v) = (A w).comp (A v) := by
    apply LinearMap.ext_on_range (SymmetricPower.span_tprod_eq_top ℂ (Fin n) l)
    intro X
    simp only [LinearMap.comp_apply, hA]
    congr 1
    funext i
    exact hc_mul w v (X i)
  have hequiv (w : Γ) : S.comp (A w) = (σ w).toLinearEquiv.toLinearMap.comp S := by
    apply LinearMap.ext_on_range (SymmetricPower.span_tprod_eq_top ℂ (Fin n) l)
    intro v
    change S (A w (SymmetricPower.tprod ℂ v)) = σ w (S (SymmetricPower.tprod ℂ v))
    simp only [hA, hS, map_smul, map_sum]
    simp_rw [hword]
    simp only [List.map_ofFn, Function.comp_def]
  obtain ⟨b₀, hb₀⟩ := exists_enveloping_symmetrization_eq_mod_previous n S hSlead u hu
  let m : ℂ := (Fintype.card Γ : ℂ)⁻¹
  let b : Sym[ℂ]^n l := m • ∑ w : Γ, A w b₀
  have hm : m * (Fintype.card Γ : ℂ) = 1 :=
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  refine ⟨b, ?_, ?_⟩
  · intro w
    simp only [b, map_smul, map_sum, ← LinearMap.comp_apply, ← hA_mul]
    congr 1
    exact Fintype.sum_equiv (Equiv.mulLeft w) _ _ (fun v ↦ rfl)
  · have hdiff (w : Γ) : u - S (A w b₀) ∈ pbwFiltrationPrevious ℂ l n := by
      have hw := hlower w hb₀
      change σ w (u - S b₀) ∈ pbwFiltrationPrevious ℂ l n at hw
      have he : S (A w b₀) = σ w (S b₀) := LinearMap.congr_fun (hequiv w) b₀
      simpa only [map_sub, hfix, he] using hw
    have hs := (pbwFiltrationPrevious ℂ l n).smul_mem m
      ((pbwFiltrationPrevious ℂ l n).sum_mem (t := Finset.univ) (fun w _ ↦ hdiff w))
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, smul_sub,
      ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, hm, one_smul] at hs
    simpa only [b, map_smul, map_sum] using hs

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g] [IsKilling ℂ g]
  (h : LieSubalgebra ℂ g) [h.IsCartanSubalgebra]

local notation "P" => IsKilling.rootSystem h

/-- Homogeneous Chevalley restriction supplies the central leading-term
lifts and hence surjectivity and separation of the Weyl orbits. The maps
in the homogeneous hypothesis are specified on pure symmetric tensors. -/
theorem opposite_harishChandra_surjective_of_homogeneous_restriction
    (H : h) (hreg : ∀ α : h.root, (α.1 H).re ≠ 0)
    (pHC : Subalgebra.center ℂ (U g) →ₐ[ℂ] U h)
    (hpHC : ∀ z : Subalgebra.center ℂ (U g),
      (z : U g) - TauCeti.UniversalEnvelopingAlgebra.map ℂ h.incl (pHC z) ∈
        Submodule.span ℂ {a : U g | ∃ (X : positiveRootSubalgebra h H) (v : U g),
          a = ι (X : g) * v})
    (hChevalley :
      ∀ (π : g →ₗ[ℂ] h),
        (∀ X : positiveRootSubalgebra h H, π (X : g) = 0) →
        (∀ X : h, π (X : g) = X) →
        (∀ X : positiveRootSubalgebra h (-H), π (X : g) = 0) →
        ∀ (n : ℕ) (F : Sym[ℂ]^n g →ₗ[ℂ] Sym[ℂ]^n h)
          (A : (P).weylGroup → Sym[ℂ]^n h →ₗ[ℂ] Sym[ℂ]^n h)
          (D : g → Sym[ℂ]^n g →ₗ[ℂ] Sym[ℂ]^n g),
          (∀ v : Fin n → g, F (SymmetricPower.tprod ℂ v) = SymmetricPower.tprod ℂ (π ∘ v)) →
          (∀ (w : (P).weylGroup) (v : Fin n → h),
            A w (SymmetricPower.tprod ℂ v) =
              SymmetricPower.tprod ℂ (RootPairing.Equiv.coweightEquiv P P
                (w⁻¹ : (P).weylGroup).1 ∘ v)) →
          (∀ (X : g) (v : Fin n → g), D X (SymmetricPower.tprod ℂ v) =
            ∑ i : Fin n, SymmetricPower.tprod ℂ (Function.update v i ⁅X, v i⁆)) →
          ∀ b : Sym[ℂ]^n h, (∀ w, A w b = b) → ∃ a, F a = b ∧ ∀ X, D X a = 0) :
    let ρ : Dual ℂ h := (1 / 2 : ℂ) • ∑ α ∈ Finset.univ.filter
      (fun α : h.root ↦ 0 < (α.1 H).re), (P).root α
    ∃ (T : U h ≃ₐ[ℂ] U h) (σ : (P).weylGroup →* (U h ≃ₐ[ℂ] U h)),
      (∀ X : h, T (ι X) = ι X + algebraMap ℂ (U h) (ρ X)) ∧
      (∀ (w : (P).weylGroup) (X : h),
        σ w (ι X) = ι (RootPairing.Equiv.coweightEquiv P P (w⁻¹ : (P).weylGroup).1 X)) ∧
      (T.toAlgHom.comp pHC).range =
        (⨅ w : (P).weylGroup, AlgHom.equalizer (σ w).toAlgHom (AlgHom.id ℂ (U h))) ∧
      ∀ (χ ψ : h →ₗ⁅ℂ⁆ ℂ),
        ((UniversalEnvelopingAlgebra.lift ℂ χ).comp pHC =
          (UniversalEnvelopingAlgebra.lift ℂ ψ).comp pHC ↔
        ∃ w : (P).weylGroup, χ.toLinearMap - ρ =
          RootPairing.Equiv.weightEquiv P P w.1 (ψ.toLinearMap - ρ)) := by
  intro ρ
  obtain ⟨π, q, hπP, hπh, hπN, hq, hfilter⟩ :=
    opposite_harishChandra_projection_filtration h H hreg pHC hpHC
  obtain ⟨T, σ, hT, hTF, hσ, _, hresult⟩ :=
    opposite_harishChandra_shifted_image_weyl_invariant h H hreg pHC hpHC
  have hlead (n : ℕ) (u : U h) (hfix : ∀ w : (P).weylGroup, σ w u = u)
      (hu : u ∈ pbwFiltration ℂ h n) :
      ∃ z : Subalgebra.center ℂ (U g), u - T (pHC z) ∈ pbwFiltrationPrevious ℂ h n := by
    let c (w : (P).weylGroup) : h →ₗ[ℂ] h :=
      (RootPairing.Equiv.coweightEquiv P P (w⁻¹ : (P).weylGroup).1).toLinearMap
    have hc (w : (P).weylGroup) (X : h) : σ w (ι X) = ι (c w X) := hσ w X
    have hcm (w v : (P).weylGroup) (X : h) : c (w * v) X = c w (c v X) := by
      change (MulOpposite.unop (RootPairing.Equiv.coweightHom P
        ((w * v)⁻¹ : (P).weylGroup).1)) X = _
      rw [mul_inv_rev, Subgroup.coe_mul, map_mul]
      rfl
    have hAex (w : (P).weylGroup) : ∃ A : Sym[ℂ]^n h →ₗ[ℂ] Sym[ℂ]^n h,
        ∀ v : Fin n → h, A (SymmetricPower.tprod ℂ v) =
          SymmetricPower.tprod ℂ (c w ∘ v) :=
      (existsUnique_symmetricPower_map (c w) n).exists
    choose A hA using hAex
    obtain ⟨F, hF, _⟩ := existsUnique_symmetricPower_map π n
    choose D hD using fun X : g ↦ exists_symmetricPower_factor_sum (LieAlgebra.ad ℂ g X) n
    obtain ⟨Sg, hSg, hSgF, hSgL⟩ := exists_enveloping_symmetrization (g := g) n
    obtain ⟨Sh, hSh, _, hShL⟩ := exists_enveloping_symmetrization (g := h) n
    have := RootPairing.finite_weylGroup P
    let _ : Fintype (P).weylGroup := Fintype.ofFinite _
    obtain ⟨b, hb, hbL⟩ := exists_invariant_symmetricPower_representative σ c hc hcm
      n A hA Sh hSh hShL u hu hfix
    obtain ⟨a, ha, haD⟩ := hChevalley π hπP hπh hπN n F A D hF hA hD b hb
    have hcentral : Sg a ∈ Subalgebra.center ℂ (U g) :=
      enveloping_symmetrization_mem_center n a Sg hSg (fun X ↦ ⟨D X, hD X, haD X⟩)
    let z : Subalgebra.center ℂ (U g) := ⟨Sg a, hcentral⟩
    have hqz : q (Sg a) = pHC z := hq z
    have hqlower : pbwFiltrationPrevious ℂ g n ≤ (pbwFiltrationPrevious ℂ h n).comap q := by
      cases n with
      | zero => simp
      | succ n => simpa only [pbwFiltrationPrevious_succ] using (hfilter n).1
    have hz : pHC z - Sh b ∈ pbwFiltrationPrevious ℂ h n := by
      have hh := enveloping_symmetrization_cartan_projection_sub_mem_previous n q π
        Sg Sh F hF hqlower (hfilter n).2 hSgL hShL a
      simpa only [hqz, ha] using hh
    have hzF : pHC z ∈ pbwFiltration ℂ h n := by
      rw [← hqz]
      exact (hfilter n).1 (hSgF a)
    have ht := hTF n (pHC z) hzF
    have hm := (pbwFiltrationPrevious ℂ h n).sub_mem
      ((pbwFiltrationPrevious ℂ h n).sub_mem hbL hz) ht
    refine ⟨z, ?_⟩
    convert hm using 1
    abel
  obtain ⟨hsurj, heq⟩ := hresult hlead
  exact ⟨T, σ, hT, hσ, hsurj, heq⟩

/-- The shifted opposite Harish–Chandra projection has the Weyl-invariant
enveloping algebra as image, and its evaluations separate the shifted Weyl orbits.

Blueprint: unitary_shimura.infinitesimal_character
-/
theorem opposite_harishChandra_surjective
    (H : h) (hreg : ∀ α : h.root, (α.1 H).re ≠ 0)
    (pHC : Subalgebra.center ℂ (U g) →ₐ[ℂ] U h)
    (hpHC : ∀ z : Subalgebra.center ℂ (U g),
      (z : U g) - TauCeti.UniversalEnvelopingAlgebra.map ℂ h.incl (pHC z) ∈
        Submodule.span ℂ {a : U g | ∃ (X : positiveRootSubalgebra h H) (v : U g),
          a = ι (X : g) * v}) :
    let ρ : Dual ℂ h := (1 / 2 : ℂ) • ∑ α ∈ Finset.univ.filter
      (fun α : h.root ↦ 0 < (α.1 H).re), (P).root α
    ∃ (T : U h ≃ₐ[ℂ] U h) (σ : (P).weylGroup →* (U h ≃ₐ[ℂ] U h)),
      (∀ X : h, T (ι X) = ι X + algebraMap ℂ (U h) (ρ X)) ∧
      (∀ (w : (P).weylGroup) (X : h),
        σ w (ι X) = ι (RootPairing.Equiv.coweightEquiv P P (w⁻¹ : (P).weylGroup).1 X)) ∧
      (T.toAlgHom.comp pHC).range =
        (⨅ w : (P).weylGroup, AlgHom.equalizer (σ w).toAlgHom (AlgHom.id ℂ (U h))) ∧
      ∀ (χ ψ : h →ₗ⁅ℂ⁆ ℂ),
        ((UniversalEnvelopingAlgebra.lift ℂ χ).comp pHC =
          (UniversalEnvelopingAlgebra.lift ℂ ψ).comp pHC ↔
        ∃ w : (P).weylGroup, χ.toLinearMap - ρ =
          RootPairing.Equiv.weightEquiv P P w.1 (ψ.toLinearMap - ρ)) :=
  opposite_harishChandra_surjective_of_homogeneous_restriction h H hreg pHC hpHC
    (homogeneous_chevalley_restriction h H hreg)

end Langlands.RealCoveringGroups
