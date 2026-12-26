import LanglandsLean.RepresentationTheory.RealCoveringGroups.CocharacterFiltrationKernel

/-!
# The coordinate grading and unipotence of the specialization kernel

The home entry is `unitary_shimura.cocharacter_conjugation`.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Scheme Opposite TauCeti
open Langlands.AlgebraicGeometry Langlands.AlgebraicGeometry.AlgHomPointsPresheaf Langlands.Tori
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.RealCoveringGroups

local notation "RR" => CommRingCat.of ℝ
local notation "S" => Spec RR

attribute [local instance] Langlands.Tori.realSectionAlgebra originalCompactComponentsOver originalCompactComponentsGrpObj

variable {G : Grp (Over S)} {n : ℕ} (f : G ⟶ GeneralLinear.groupScheme ℝ n)
  (m : Fin n → ℤ)

set_option backward.isDefEq.respectTransparency false in
private theorem specOverHom_surjective (A B : Type) [CommRing A] [CommRing B]
    [Algebra ℝ A] [Algebra ℝ B] :
    Function.Surjective (specOverHom ℝ : (A →ₐ[ℝ] B) → (specOver ℝ B ⟶ specOver ℝ A)) := by
  intro p
  let v := Spec.preimage p.left
  have hv : CommRingCat.ofHom (algebraMap ℝ A) ≫ v =
      CommRingCat.ofHom (algebraMap ℝ B) := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_preimage]
    exact Over.w p
  let a : A →ₐ[ℝ] B :=
    { toRingHom := v.hom
      commutes' := fun x ↦ congrArg (fun w : RR ⟶ CommRingCat.of B ↦ w.hom x) hv }
  refine ⟨a, Over.OverMorphism.ext ?_⟩
  exact Spec.map_preimage p.left

private theorem specOverHom_injective (A B : Type) [CommRing A] [CommRing B]
    [Algebra ℝ A] [Algebra ℝ B] :
    Function.Injective (specOverHom ℝ : (A →ₐ[ℝ] B) → (specOver ℝ B ⟶ specOver ℝ A)) := by
  intro a b h
  have hleft := congrArg Over.Hom.left h
  change Spec.map (CommRingCat.ofHom a.toRingHom) =
    Spec.map (CommRingCat.ofHom b.toRingHom) at hleft
  apply AlgHom.ext
  intro x
  exact congrArg (fun q : CommRingCat.of A ⟶ CommRingCat.of B ↦ q.hom x)
    (Spec.map_injective hleft)

theorem specOverHom_comp_assoc {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
    [Algebra ℝ A] [Algebra ℝ B] [Algebra ℝ C] {Z : Over S}
    (a : A →ₐ[ℝ] B) (b : B →ₐ[ℝ] C) (z : specOver ℝ A ⟶ Z) :
    specOverHom ℝ b ≫ specOverHom ℝ a ≫ z = specOverHom ℝ (b.comp a) ≫ z := by
  rw [← Category.assoc]
  congr 1
  apply Over.OverMorphism.ext
  change Spec.map (CommRingCat.ofHom b.toRingHom) ≫ Spec.map (CommRingCat.ofHom a.toRingHom) = _
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  rfl

open Polynomial in
private theorem coeff_eval_two_variables {R A : Type} [CommRing R] [CommRing A] [Algebra R A]
    (p : Polynomial A) (k : ℕ) :
    let c : A →ₐ[R] Polynomial A := CAlgHom
    let c' : Polynomial A →ₐ[R] Polynomial (Polynomial A) := CAlgHom
    (aevalTower (c'.comp c) (C (X : Polynomial A) * X) p).coeff k =
      monomial k (p.coeff k) := by
  dsimp only
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, coeff_add, hp, hq, coeff_add, map_add]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, aevalTower_C, aevalTower_X]
    change (C (C a) * (C (X : Polynomial A) * X) ^ n).coeff k =
      monomial k ((C a * X ^ n).coeff k)
    rw [mul_pow, ← C_pow, ← mul_assoc, ← C_mul, coeff_C_mul_X_pow, coeff_C_mul_X_pow]
    split
    · subst k
      exact C_mul_X_pow_eq_monomial
    · simp

open Polynomial in
private theorem polynomialAction_coeff {R A : Type} [CommRing R] [CommRing A] [Algebra R A]
    (δ : A →ₐ[R] Polynomial A)
    (hmul : ∀ (B : Type) [CommRing B] [Algebra R B] (a : A →ₐ[R] B) (s t : B),
      (aevalTower ((aevalTower a s).comp δ) t).comp δ = (aevalTower a (s * t)).comp δ)
    (x : A) (k : ℕ) : δ ((δ x).coeff k) = monomial k ((δ x).coeff k) := by
  let c : A →ₐ[R] Polynomial A := CAlgHom
  let c' : Polynomial A →ₐ[R] Polynomial (Polynomial A) := CAlgHom
  let b := c'.comp c
  let s := C (X : Polynomial A)
  let t := (X : Polynomial (Polynomial A))
  have hs : aevalTower b s = c' := by
    apply algHom_ext'
    · apply AlgHom.ext
      intro a
      exact aevalTower_C b s a
    · exact aevalTower_X b s
  have ht : aevalTower (c'.comp δ) t = mapAlgHom δ :=
    (mapAlgHom_eq_eval₂AlgHom_CAlgHom δ).symm
  have h := hmul (Polynomial (Polynomial A)) b s t
  rw [hs, ht] at h
  have hk := congrArg (fun v : A →ₐ[R] Polynomial (Polynomial A) ↦ (v x).coeff k) h
  change (mapAlgHom δ (δ x)).coeff k = (aevalTower b (s * t) (δ x)).coeff k at hk
  rwa [coeff_mapAlgHom_apply, coeff_eval_two_variables (R := R)] at hk

open Polynomial in
private theorem polynomialAction_grading {R A : Type} [CommRing R] [CommRing A] [Algebra R A]
    (δ : A →ₐ[R] Polynomial A) (ε : A →ₐ[R] R)
    (hcoeff : ∀ (x : A) (k : ℕ), δ ((δ x).coeff k) = monomial k ((δ x).coeff k))
    (hzero : ∀ x, (δ x).coeff 0 = algebraMap R A (ε x))
    (hsum : ∀ x, (∑ k ∈ (δ x).support, (δ x).coeff k) = x) :
    ∃ V : ℕ → Submodule R A, Nonempty (GradedAlgebra V) ∧
      (∀ k x, x ∈ V k ↔ δ x = monomial k x) ∧ V 0 = LinearMap.range (Algebra.linearMap R A) := by
  let V (k : ℕ) : Submodule R A :=
    { carrier := { x | δ x = monomial k x }
      zero_mem' := by simp
      add_mem' := by
        intro x y hx hy
        change δ (x + y) = monomial k (x + y)
        rw [map_add, hx, hy, map_add]
      smul_mem' := by
        intro r x hx
        change δ.toLinearMap (r • x) = monomial k (r • x)
        rw [map_smul]
        change r • δ x = monomial k (r • x)
        rw [hx, smul_monomial] }
  have hmem (k : ℕ) (x : A) : x ∈ V k ↔ δ x = monomial k x := Iff.rfl
  have hind : iSupIndep V := by
    rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
    intro s v hv hv0 k hk
    have hc := congrArg (fun x : A ↦ (δ x).coeff k) hv0
    rw [map_sum, finsetSum_coeff, map_zero, coeff_zero, Finset.sum_eq_single k] at hc
    · simpa [(hmem k _).mp (hv k hk), coeff_monomial] using hc
    · intro j hj hne
      simp [(hmem j _).mp (hv j hj), coeff_monomial, hne]
    · exact fun h ↦ (h hk).elim
  have htop : iSup V = ⊤ := by
    apply top_unique
    intro x _
    rw [← hsum x]
    apply Submodule.sum_mem
    intro k _
    exact (le_iSup V k) ((hmem k _).mpr (hcoeff x k))
  refine ⟨V, ⟨{ (DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top hind htop).chooseDecomposition with
    one_mem := ?_, mul_mem := ?_ }⟩, hmem, ?_⟩
  · exact (hmem 0 1).mpr (by simp)
  · intro i j x y hx hy
    apply (hmem _ _).mpr
    rw [map_mul, (hmem i x).mp hx, (hmem j y).mp hy, monomial_mul_monomial]
  · ext x
    constructor
    · intro hx
      have h := hzero x
      rw [(hmem 0 x).mp hx, coeff_monomial] at h
      exact ⟨ε x, by simpa using h.symm⟩
    · rintro ⟨r, rfl⟩
      exact (hmem 0 _).mpr (by simp [Algebra.linearMap_apply, monomial_zero_left])

open CategoryTheory.CartesianMonoidalCategory in
open scoped MonoidalCategory in
set_option backward.isDefEq.respectTransparency false in
private theorem isMonHom_of_affinePoints {K : Grp (Over S)} [IsAffine K.X.left]
    (v : K.X ⟶ K.X)
    (hone : ∀ (B : Type) [CommRing B] [Algebra ℝ B], (1 : specOver ℝ B ⟶ K.X) ≫ v = 1)
    (hmul : ∀ (B : Type) [CommRing B] [Algebra ℝ B] (x y : specOver ℝ B ⟶ K.X),
      (x * y) ≫ v = (x ≫ v) * (y ≫ v)) : IsMonHom v := by
  constructor
  · let : IsAffine (𝟙_ (Over S)).left := by
      rw [Over.tensorUnit_left]
      infer_instance
    let E := affineSpecOverIso (𝟙_ (Over S))
    apply (cancel_epi E.hom).mp
    rw [← Category.assoc, MonObj.one_eq_one K.X, MonObj.comp_one, hone]
  · let T := K.X ⊗ K.X
    let : IsAffine T.left := by
      change IsAffine (Limits.pullback K.X.hom K.X.hom)
      infer_instance
    let E := affineSpecOverIso T
    apply (cancel_epi E.hom).mp
    calc
      E.hom ≫ μ[K.X] ≫ v = ((E.hom ≫ fst K.X K.X) * (E.hom ≫ snd K.X K.X)) ≫ v := by
        rw [← Category.assoc, MonObj.mul_eq_mul, MonObj.comp_mul]
      _ = ((E.hom ≫ fst K.X K.X) ≫ v) * ((E.hom ≫ snd K.X K.X) ≫ v) := hmul _ _ _
      _ = E.hom ≫ (v ⊗ₘ v) ≫ μ[K.X] := by
        simp only [MonObj.mul_eq_mul K.X, MonObj.comp_mul, Category.assoc, tensorHom_fst,
          tensorHom_snd]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
private theorem affinePointEndomorphism_lifts_to_Hopf {K : Grp (Over S)}
    {A : Type} [CommRing A] [Algebra ℝ A] (e : specOver ℝ A ≅ K.X)
    (H : (CommHopfAlgCat.{0} ℝ)ᵒᵖ) (h : (_root_.AlgebraicGeometry.hopfSpec RR).obj H ≅ K) :
    ∃ θ : H.unop ≃ₐ[ℝ] A,
      ∀ (a : A →ₐ[ℝ] A) (p : K ⟶ K),
        e.hom ≫ p.hom.hom = specOverHom ℝ a ≫ e.hom →
        ∃ b : H.unop →ₐc[ℝ] H.unop, θ.toAlgHom.comp b.toAlgHom = a.comp θ.toAlgHom := by
  let E := (Grp.forget (Over S)).mapIso h
  let F := _root_.AlgebraicGeometry.algSpec RR
  let FF : F.FullyFaithful := _root_.AlgebraicGeometry.algSpec.fullyFaithful
  let Q := op (CommAlgCat.of ℝ A)
  let W := op (CommAlgCat.of ℝ H.unop)
  let α : F.obj Q ≅ F.obj W := e ≪≫ E.symm
  let θ := CommAlgCat.isoEquivAlgEquiv (FF.preimageIso α).unop
  have hθ : specOverHom ℝ θ.toAlgHom = α.hom := FF.map_preimage α.hom
  refine ⟨θ, ?_⟩
  intro a p hp
  let J := _root_.AlgebraicGeometry.hopfSpec RR
  let FJ : J.FullyFaithful := _root_.AlgebraicGeometry.hopfSpec.fullyFaithful
  let f : J.obj H ⟶ J.obj H := h.hom ≫ p ≫ h.inv
  let b := (FJ.preimage f).unop.hom
  have hb : specOverHom ℝ b.toAlgHom = E.hom ≫ p.hom.hom ≫ E.inv := by
    exact congrArg (fun q : J.obj H ⟶ J.obj H ↦ q.hom.hom) (FJ.map_preimage f)
  refine ⟨b, specOverHom_injective H.unop A ?_⟩
  have hc {B C D : Type} [CommRing B] [CommRing C] [CommRing D]
      [Algebra ℝ B] [Algebra ℝ C] [Algebra ℝ D] (i : B →ₐ[ℝ] C) (j : C →ₐ[ℝ] D) :
      specOverHom ℝ (j.comp i) = specOverHom ℝ j ≫ specOverHom ℝ i := by
    simpa only [Category.comp_id] using (specOverHom_comp_assoc i j (𝟙 _)).symm
  rw [hc, hc, hθ, hb]
  change (e.hom ≫ E.inv) ≫ E.hom ≫ p.hom.hom ≫ E.inv =
    specOverHom ℝ a ≫ e.hom ≫ E.inv
  simpa only [Category.assoc, Iso.inv_hom_id_assoc] using
    congrArg (fun w : specOver ℝ A ⟶ K.X ↦ w ≫ E.inv) hp

private theorem polynomialAction_fixedVectors {A D : Type} [CommRing A] [Algebra ℝ A]
    [CommRing D] [Bialgebra ℝ D] (δ : A →ₐ[ℝ] Polynomial A)
    (W : ℕ → Submodule ℝ A) [GradedAlgebra W]
    (hW : ∀ i x, x ∈ W i ↔ δ x = Polynomial.monomial i x)
    (hW0 : W 0 = LinearMap.range (Algebra.linearMap ℝ A))
    (θ : D ≃ₐ[ℝ] A) (b : D →ₐc[ℝ] D)
    (hb : θ.toAlgHom.comp b.toAlgHom =
      ((Polynomial.aevalTower (AlgHom.id ℝ A) (algebraMap ℝ A 2)).comp δ).comp θ.toAlgHom)
    (V : Type) [AddCommGroup V] [Module ℝ V] [Module.Finite ℝ V] [Nontrivial V]
    (ρ : Langlands.AlgebraicGeometry.Comodule ℝ D V) :
    ∃ v : V, v ≠ 0 ∧ ρ.coaction v = v ⊗ₜ[ℝ] (1 : D) := by
  let bases (i : ℕ) := Module.Free.chooseBasis ℝ (W i)
  let h := DirectSum.Decomposition.isInternal W
  let B := h.collectedBasis bases
  let β := B.map θ.symm.toLinearEquiv
  have hβ (i) : θ (β i) = B i := by simp [β]
  apply exists_fixed_of_homogeneousBasis β Sigma.fst b _ _ ρ
  · intro i
    apply θ.injective
    have hi := AlgHom.congr_fun hb (β i)
    change θ (b (β i)) = (δ (θ (β i))).eval (algebraMap ℝ A 2) at hi
    have hsmul (s : ℝ) (x : D) : θ (s • x) = s • θ x := map_smul θ.toLinearEquiv s x
    rw [hi, hsmul, hβ, (hW i.1 (B i)).mp (h.collectedBasis_mem bases i),
      Polynomial.eval_monomial, Algebra.smul_def, map_pow, mul_comm]
  · intro i hi
    have hm : B i ∈ W 0 := hi ▸ h.collectedBasis_mem bases i
    obtain ⟨r, hr⟩ := hW0 ▸ hm
    refine ⟨r, θ.injective ?_⟩
    simpa [Algebra.linearMap_apply, hβ] using hr

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
/-- The scalar action on the specialization kernel induces a homomorphism
from its coordinate algebra to the polynomial algebra in one variable.
Evaluation after any change of coefficients recovers the action on points.
The coefficients are homogeneous for this action and sum to the original
function. The constant coefficient is the value at the identity.
Each real specialization is the pullback of a group scheme endomorphism.
On every commutative coordinate Hopf algebra realization it preserves
the counit and coproduct, and nonzero finite-dimensional comodules of
that algebra have nonzero fixed vectors.

Blueprint: unitary_shimura.cocharacter_conjugation
-/
theorem exists_specializationKernel_coordinateAction [IsAffine G.X.left]
    [IsClosedImmersion f.hom.hom.left] (P : Subobject G)
    (hP : IsClosedSubgroupScheme G P)
    (hpoints : ∀ (B : Type) [CommRing B] [Algebra ℝ B],
      subgroupSchemePoints G P (specOver ℝ B) = cocharacterFiltrationAlgebraPoints f m B)
    (c : 𝔾ₘ RR ⟶ G)
    (hc : ∀ u : ℝˣ, (generalLinearRealPointHom G.X.left n f (cocharacterRealMap c u) :
      Matrix (Fin n) (Fin n) ℝ) = Matrix.diagonal (fun i ↦ ((u ^ m i : ℝˣ) : ℝ)))
    (r : (P : Grp (Over S)) ⟶ (P : Grp (Over S)))
    (hr : ∀ (B : Type) [CommRing B] [Algebra ℝ B]
        (x : specOver ℝ B ⟶ (P : Grp (Over S)).X) (i k : Fin n),
        (generalLinearPointHom G.X.left n B f (x ≫ (r ≫ P.arrow).hom.hom)) i k =
          if m i = m k then (generalLinearPointHom G.X.left n B f (x ≫ P.arrow.hom.hom)) i k else 0) :
    let K := (P : Grp (Over S))
    let U := equalizerSubobject r (0 : K ⟶ K)
    let Z := (U : Grp (Over S)).X
    let A := Γ(Z.left, ⊤)
    let j := U.arrow.hom.hom ≫ P.arrow.hom.hom
    ∃ (e : specOver ℝ A ≅ Z) (δ : A →ₐ[ℝ] Polynomial A) (ε : A →ₐ[ℝ] ℝ),
      specOverHom ℝ ε ≫ e.hom = 1 ∧
      (∀ (x : A) (k : ℕ), δ ((δ x).coeff k) = Polynomial.monomial k ((δ x).coeff k)) ∧
      (∀ x : A, (δ x).coeff 0 = algebraMap ℝ A (ε x)) ∧
      (∀ x : A, (∑ k ∈ (δ x).support, (δ x).coeff k) = x) ∧
      (∃ V : ℕ → Submodule ℝ A, Nonempty (GradedAlgebra V) ∧
        (∀ k x, x ∈ V k ↔ δ x = Polynomial.monomial k x) ∧
        V 0 = LinearMap.range (Algebra.linearMap ℝ A)) ∧
      (∀ s : ℝ, ∃ p : (U : Grp (Over S)) ⟶ (U : Grp (Over S)),
        e.hom ≫ p.hom.hom = specOverHom ℝ
          ((Polynomial.aevalTower (AlgHom.id ℝ A) (algebraMap ℝ A s)).comp δ) ≫ e.hom) ∧
      (∀ (H : (CommHopfAlgCat.{0} ℝ)ᵒᵖ)
          (_ : (_root_.AlgebraicGeometry.hopfSpec RR).obj H ≅ (U : Grp (Over S))),
        (∃ θ : H.unop ≃ₐ[ℝ] A, ∀ s : ℝ, ∃ b : H.unop →ₐc[ℝ] H.unop,
          θ.toAlgHom.comp b.toAlgHom =
            ((Polynomial.aevalTower (AlgHom.id ℝ A) (algebraMap ℝ A s)).comp δ).comp θ.toAlgHom) ∧
        ∀ (V : Type) [AddCommGroup V] [Module ℝ V] [Module.Finite ℝ V] [Nontrivial V]
          (ρ : Langlands.AlgebraicGeometry.Comodule ℝ H.unop V),
          ∃ v : V, v ≠ 0 ∧ ρ.coaction v = v ⊗ₜ[ℝ] (1 : H.unop)) ∧
      ∀ (B : Type) [CommRing B] [Algebra ℝ B] (a : A →ₐ[ℝ] B),
        let x := specOverHom ℝ a ≫ e.hom
        let y (t : B) := specOverHom ℝ ((Polynomial.aevalTower a t).comp δ) ≫ e.hom
        y 0 = 1 ∧ y 1 = x ∧
        ∀ (t : B) (i k : Fin n),
          (generalLinearPointHom G.X.left n B f (y t ≫ j)) i k =
            (generalLinearPointHom G.X.left n B f (x ≫ j)) i k * t ^ (m i - m k).toNat := by
  let K := (P : Grp (Over S))
  let U := equalizerSubobject r (0 : K ⟶ K)
  let Z := (U : Grp (Over S)).X
  let A := Γ(Z.left, ⊤)
  let : IsClosedImmersion P.arrow.hom.hom.left := hP
  let : IsAffine K.X.left := isAffine_of_isAffineHom P.arrow.hom.hom.left
  let : IsClosedImmersion U.arrow.hom.hom.left :=
    (cocharacterFiltrationScheme_specializationKernel f m P hP hpoints r hr).1
  let : IsAffine Z.left := isAffine_of_isAffineHom U.arrow.hom.hom.left
  let e := affineSpecOverIso Z
  let τ (B : Type) [CommRing B] [Algebra ℝ B] :=
    (exists_specializationKernel_algebraAction f m P hP hpoints c hc r hr B).choose
  have hτ (B : Type) [CommRing B] [Algebra ℝ B] :=
    (exists_specializationKernel_algebraAction f m P hP hpoints c hc r hr B).choose_spec
  let i : A →ₐ[ℝ] Polynomial A := IsScalarTower.toAlgHom ℝ A (Polynomial A)
  let u := specOverHom ℝ i ≫ e.hom
  let v := τ (Polynomial A) Polynomial.X u
  obtain ⟨δ, hδ⟩ := specOverHom_surjective A (Polynomial A) (v ≫ e.inv)
  have hv : specOverHom ℝ δ ≫ e.hom = v := by
    rw [hδ, Category.assoc, e.inv_hom_id, Category.comp_id]
  have heval (B : Type) [CommRing B] [Algebra ℝ B] (a : A →ₐ[ℝ] B) (t : B) :
      specOverHom ℝ ((Polynomial.aevalTower a t).comp δ) ≫ e.hom =
      τ B t (specOverHom ℝ a ≫ e.hom) := by
    let q := Polynomial.aevalTower a t
    have hqi : q.comp i = a := by
      ext x
      exact Polynomial.aevalTower_C a t x
    have hqX : q Polynomial.X = t := Polynomial.aevalTower_X a t
    have h := specializationKernel_algebraAction_natural f m P r (Polynomial A) B q
      (τ (Polynomial A)) (τ B) (hτ (Polynomial A)).1 (hτ B).1 Polynomial.X u
    change specOverHom ℝ q ≫ v = τ B (q Polynomial.X) (specOverHom ℝ q ≫ u) at h
    rw [← hv, specOverHom_comp_assoc, hqX] at h
    dsimp only [u] at h
    rw [specOverHom_comp_assoc, hqi] at h
    exact h
  have hinj (B : Type) [CommRing B] [Algebra ℝ B] :
      Function.Injective (fun a : A →ₐ[ℝ] B ↦ specOverHom ℝ a ≫ e.hom) :=
    fun _ _ h ↦ specOverHom_injective A B ((cancel_mono e.hom).mp h)
  have hmul (B : Type) [CommRing B] [Algebra ℝ B] (a : A →ₐ[ℝ] B) (s t : B) :
      (Polynomial.aevalTower ((Polynomial.aevalTower a s).comp δ) t).comp δ =
        (Polynomial.aevalTower a (s * t)).comp δ := by
    apply hinj B
    dsimp only
    rw [heval, heval, heval, mul_comm s t, map_mul]
    rfl
  obtain ⟨ε, hε⟩ := specOverHom_surjective A ℝ ((1 : specOver ℝ ℝ ⟶ Z) ≫ e.inv)
  have hε' : specOverHom ℝ ε ≫ e.hom = (1 : specOver ℝ ℝ ⟶ Z) := by
    rw [hε, Category.assoc, e.inv_hom_id, Category.comp_id]
  have hzero : (Polynomial.aevalTower (AlgHom.id ℝ A) (0 : A)).comp δ =
      (Algebra.ofId ℝ A).comp ε := by
    apply hinj A
    dsimp only
    rw [heval, (hτ A).2.1, ← specOverHom_comp_assoc, hε', MonObj.comp_one]
  have hone : (Polynomial.aevalTower (AlgHom.id ℝ A) (1 : A)).comp δ = AlgHom.id ℝ A := by
    apply hinj A
    dsimp only
    rw [heval, map_one]
    rfl
  have hcoeff_zero (x : A) : (δ x).coeff 0 = algebraMap ℝ A (ε x) := by
    have hx := AlgHom.congr_fun hzero x
    change (δ x).eval 0 = algebraMap ℝ A (ε x) at hx
    simpa only [Polynomial.coeff_zero_eq_eval_zero] using hx
  have hsum (x : A) : (∑ k ∈ (δ x).support, (δ x).coeff k) = x := by
    have hx := AlgHom.congr_fun hone x
    change (δ x).eval 1 = x at hx
    simpa [Polynomial.eval_eq_sum, Polynomial.sum] using hx
  have hgroup (s : ℝ) : ∃ p : (U : Grp (Over S)) ⟶ (U : Grp (Over S)),
      e.hom ≫ p.hom.hom = specOverHom ℝ
        ((Polynomial.aevalTower (AlgHom.id ℝ A) (algebraMap ℝ A s)).comp δ) ≫ e.hom := by
    let q := Polynomial.aevalTower (AlgHom.id ℝ A) (algebraMap ℝ A s)
    let v := e.inv ≫ specOverHom ℝ (q.comp δ) ≫ e.hom
    have hval (B : Type) [CommRing B] [Algebra ℝ B] (x : specOver ℝ B ⟶ Z) :
        x ≫ v = τ B (algebraMap ℝ B s) x := by
      obtain ⟨a, ha⟩ := specOverHom_surjective A B (x ≫ e.inv)
      have hx : specOverHom ℝ a ≫ e.hom = x := by
        rw [ha, Category.assoc, e.inv_hom_id, Category.comp_id]
      have hq : a.comp q = Polynomial.aevalTower a (algebraMap ℝ B s) := by
        apply Polynomial.algHom_ext'
        · apply AlgHom.ext
          intro z
          change a (q (Polynomial.C z)) = Polynomial.aevalTower a (algebraMap ℝ B s) (Polynomial.C z)
          simp only [q, Polynomial.aevalTower_C, AlgHom.id_apply]
        · change a (q Polynomial.X) = Polynomial.aevalTower a (algebraMap ℝ B s) Polynomial.X
          simp only [q, Polynomial.aevalTower_X, AlgHom.commutes]
      change x ≫ e.inv ≫ specOverHom ℝ (q.comp δ) ≫ e.hom = _
      rw [← Category.assoc x, ← ha, specOverHom_comp_assoc, ← AlgHom.comp_assoc, hq,
        heval, hx]
    let : IsMonHom v := isMonHom_of_affinePoints v
      (fun B _ _ ↦ (hval B 1).trans (map_one (τ B (algebraMap ℝ B s))))
      (fun B _ _ x y ↦ by rw [hval, hval, hval, map_mul])
    refine ⟨Grp.homMk v, ?_⟩
    change e.hom ≫ e.inv ≫ specOverHom ℝ (q.comp δ) ≫ e.hom = _
    rw [← Category.assoc e.hom, e.hom_inv_id, Category.id_comp]
  have hgrading := polynomialAction_grading δ ε (polynomialAction_coeff δ hmul) hcoeff_zero hsum
  refine ⟨e, δ, ε, hε', polynomialAction_coeff δ hmul, hcoeff_zero, hsum, hgrading, hgroup, ?_, ?_⟩
  · intro H h
    obtain ⟨θ, hθ⟩ := affinePointEndomorphism_lifts_to_Hopf e H h
    have hscalar (s : ℝ) : ∃ b : H.unop →ₐc[ℝ] H.unop,
        θ.toAlgHom.comp b.toAlgHom =
          ((Polynomial.aevalTower (AlgHom.id ℝ A) (algebraMap ℝ A s)).comp δ).comp θ.toAlgHom := by
      obtain ⟨p, hp⟩ := hgroup s
      exact hθ _ p hp
    refine ⟨⟨θ, hscalar⟩, ?_⟩
    obtain ⟨W, ⟨hW⟩, hmem, hW0⟩ := hgrading
    let : GradedAlgebra W := hW
    obtain ⟨b, hb⟩ := hscalar 2
    exact polynomialAction_fixedVectors δ W hmem hW0 θ b hb
  intro B _ _ a
  dsimp only
  refine ⟨(heval B a 0).trans ((hτ B).2.1 _), ?_, ?_⟩
  · rw [heval, map_one]
    rfl
  · intro t i k
    rw [heval]
    exact (hτ B).1 t _ i k

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
/-- The specialization kernel in an algebraic ambient group is unipotent
for its canonical coordinate Hopf algebra.

Blueprint: unitary_shimura.cocharacter_conjugation
-/
theorem specializationKernel_isUnipotentAlgebraicGroup [IsAffine G.X.left]
    [LocallyOfFiniteType G.X.hom] [IsClosedImmersion f.hom.hom.left] (P : Subobject G)
    (hP : IsClosedSubgroupScheme G P)
    (hpoints : ∀ (B : Type) [CommRing B] [Algebra ℝ B],
      subgroupSchemePoints G P (specOver ℝ B) = cocharacterFiltrationAlgebraPoints f m B)
    (c : 𝔾ₘ RR ⟶ G)
    (hc : ∀ u : ℝˣ, (generalLinearRealPointHom G.X.left n f (cocharacterRealMap c u) :
      Matrix (Fin n) (Fin n) ℝ) = Matrix.diagonal (fun i ↦ ((u ^ m i : ℝˣ) : ℝ)))
    (r : (P : Grp (Over S)) ⟶ (P : Grp (Over S)))
    (hr : ∀ (B : Type) [CommRing B] [Algebra ℝ B]
        (x : specOver ℝ B ⟶ (P : Grp (Over S)).X) (i k : Fin n),
        (generalLinearPointHom G.X.left n B f (x ≫ (r ≫ P.arrow).hom.hom)) i k =
          if m i = m k then (generalLinearPointHom G.X.left n B f (x ≫ P.arrow.hom.hom)) i k else 0) :
    let K := (P : Grp (Over S))
    let U := equalizerSubobject r (0 : K ⟶ K)
    let Q := (U : Grp (Over S))
    ∃ h : IsAlgebraicGroup Q.X.left S,
      letI := h
      Langlands.ReductiveGroups.IsUnipotentAlgebraicGroup ℝ Q.X.left := by
  let K := (P : Grp (Over S))
  let U := equalizerSubobject r (0 : K ⟶ K)
  let Q := (U : Grp (Over S))
  let : IsClosedImmersion P.arrow.hom.hom.left := hP
  let : IsClosedImmersion U.arrow.hom.hom.left :=
    (cocharacterFiltrationScheme_specializationKernel f m P hP hpoints r hr).1
  let : LocallyOfFiniteType K.X.hom := by
    rw [← Over.w P.arrow.hom.hom]
    infer_instance
  let : LocallyOfFiniteType Q.X.hom := by
    rw [← Over.w U.arrow.hom.hom]
    infer_instance
  let : IsAffine Q.X.left := isAffine_of_isAffineHom
    (U.arrow.hom.hom.left ≫ P.arrow.hom.hom.left)
  let : IsAffineHom (Q.X.left ↘ S) := isAffineHom_of_isAffine _
  let : LocallyOfFiniteType (Q.X.left ↘ S) := ‹LocallyOfFiniteType Q.X.hom›
  let hAlg : IsAlgebraicGroup Q.X.left S := inferInstance
  refine ⟨hAlg, ?_⟩
  apply Langlands.ReductiveGroups.isUnipotentAlgebraicGroup_of_hopfSpec_fixedVectors
  intro H e V ρ hV
  let : Nontrivial V := hV
  obtain ⟨_, _, _, _, _, _, _, _, _, hH, _⟩ :=
    exists_specializationKernel_coordinateAction f m P hP hpoints c hc r hr
  exact (hH H e).2 V ρ

end Langlands.RealCoveringGroups
