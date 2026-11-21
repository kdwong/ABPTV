import LanglandsLean.RepresentationTheory.RealCoveringGroups.AlgebraicNormalizerQuotient

/-! # The compact normalizer and the Weyl group

Home node: `unitary_shimura.normalizer_type_correspondence`.
The inclusion of the compact normalizer into the full normalizer induces
the identification of quotients in (10.1). Scalar extension detects this
identification whenever the compact normalizer represents the complex
Weyl group.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory
open Langlands.AlgebraicGeometry Langlands.Tori
open scoped CategoryTheory.MonObj

namespace Langlands.RealCoveringGroups

set_option quotPrecheck false

local notation "R" => CommRingCat.of ℝ
local notation "S" => specOver ℝ ℝ
local notation "Q" A:arg K:arg =>
  ↥(K ⊓ Subgroup.normalizer A) ⧸ Subgroup.subgroupOf A (K ⊓ Subgroup.normalizer A)

variable {G₀ : Type*} [Group G₀] (A K : Subgroup G₀)

private def compactNormalizerQuotientToFull :
    Q A K →* Q A (⊤ : Subgroup G₀) :=
  normalizerQuotientMap (MonoidHom.id G₀) A K A ⊤
    (fun _ hx ↦ ⟨Subgroup.mem_top _, hx.2⟩) le_rfl

variable (G : Grp (Over (Spec R))) [IsAffine G.X.left] (P : Subobject G)

local notation "T" => (P : Grp (Over (Spec R)))
local notation "A₀" => subgroupSchemePoints G P S

/-- If the compact normalizer represents every complex Weyl class, the
inclusion in the full real normalizer identifies the two real quotients.

Blueprint: unitary_shimura.normalizer_type_correspondence
-/
def realCompactNormalizerQuotientEquiv
    (hP : IsClosedSubgroupScheme G P) (hT : IsSplitTorus ℝ T) (K₀ : Subgroup (S ⟶ G.X))
    (hW : Function.Surjective (realNormalizerQuotientToComplex G P hP hT K₀)) :
    Q A₀ K₀ ≃* Q A₀ (⊤ : Subgroup (S ⟶ G.X)) := by
  let q := compactNormalizerQuotientToFull A₀ K₀
  let f := realNormalizerQuotientToComplex G P hP hT (⊤ : Subgroup (S ⟶ G.X))
  let k := realNormalizerQuotientToComplex G P hP hT K₀
  have hf : Function.Injective f := realNormalizerQuotientToComplex_injective G P hP hT ⊤
  have hk : Function.Injective k := realNormalizerQuotientToComplex_injective G P hP hT K₀
  have h (x : Q A₀ K₀) : f (q x) = k x := by
    obtain ⟨n, rfl⟩ := QuotientGroup.mk_surjective x
    rfl
  refine MulEquiv.ofBijective q ⟨?_, ?_⟩
  · intro x y he
    apply hk
    rw [← h x, ← h y, he]
  · intro y
    obtain ⟨x, hx⟩ := hW (f y)
    exact ⟨x, hf ((h x).trans hx)⟩

/-- For the inverse images of the split Cartan and the compact subgroup,
the quotient of the covered compact normalizer identifies with the full
real Weyl group. The identity projection gives the linear case.

Blueprint: unitary_shimura.normalizer_type_correspondence
-/
def coveredCompactNormalizerQuotientEquiv
    {E : Type*} [Group E] (p : E →* (S ⟶ G.X)) (hp : Function.Surjective p)
    (hP : IsClosedSubgroupScheme G P) (hT : IsSplitTorus ℝ T) (K₀ : Subgroup (S ⟶ G.X))
    (hW : Function.Surjective (realNormalizerQuotientToComplex G P hP hT K₀)) :
    Q (Subgroup.comap p A₀) (K₀.comap p) ≃* Q A₀ (⊤ : Subgroup (S ⟶ G.X)) :=
  (normalizerQuotientComapEquiv p hp A₀ K₀).trans
    (realCompactNormalizerQuotientEquiv G P hP hT K₀ hW)

end Langlands.RealCoveringGroups
