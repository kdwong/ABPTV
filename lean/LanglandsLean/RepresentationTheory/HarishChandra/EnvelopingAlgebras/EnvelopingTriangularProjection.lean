import TauCeti.Algebra.Lie.UniversalEnveloping.PBW.Decomposition

/-!
# The linear projection in a triangular enveloping decomposition

Relative PBW multiplication and the ordinary augmentations give the
projection onto the middle enveloping factor. The projection fixes that
factor and annihilates positive-left and negative-right terms.

Home node: `unitary_shimura.infinitesimal_character`.
-/

noncomputable section

open scoped TensorProduct

namespace Langlands.RealCoveringGroups

attribute [local instance 100] LieRing.ofAssociativeRing

section

variable {K g : Type*} [Field K] [LieRing g] [LieAlgebra K g]

local notation "U" => UniversalEnvelopingAlgebra K

private theorem pbw_linearMap_ext
    (A B : LieSubalgebra K g) (hc : IsCompl A.toSubmodule B.toSubmodule)
    {V : Type*} [AddCommGroup V] [Module K V] (F G : U g →ₗ[K] V)
    (hFG : ∀ a b, F (TauCeti.UniversalEnvelopingAlgebra.map K A.incl a *
      TauCeti.UniversalEnvelopingAlgebra.map K B.incl b) =
        G (TauCeti.UniversalEnvelopingAlgebra.map K A.incl a *
          TauCeti.UniversalEnvelopingAlgebra.map K B.incl b)) : F = G := by
  apply LinearMap.ext
  intro x
  obtain ⟨t, rfl⟩ := (LieSubalgebra.mulEquiv A B hc).surjective x
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
      rw [LieSubalgebra.mulEquiv_tmul]
      exact hFG a b
  | add x y hx hy => simp only [map_add, hx, hy]

/-- Relative PBW and the ordinary augmentations give the two projections
onto the original enveloping factors. -/
private theorem exists_enveloping_pair_projections
    (A B : LieSubalgebra K g) (hc : IsCompl A.toSubmodule B.toSubmodule) :
    ∃ (qA : U g →ₗ[K] U A) (qB : U g →ₗ[K] U B), ∀ a b,
      qA (TauCeti.UniversalEnvelopingAlgebra.map K A.incl a *
        TauCeti.UniversalEnvelopingAlgebra.map K B.incl b) =
          UniversalEnvelopingAlgebra.lift K (0 : B →ₗ⁅K⁆ K) b • a ∧
      qB (TauCeti.UniversalEnvelopingAlgebra.map K A.incl a *
        TauCeti.UniversalEnvelopingAlgebra.map K B.incl b) =
          UniversalEnvelopingAlgebra.lift K (0 : A →ₗ⁅K⁆ K) a • b := by
  let εA : U A →ₐ[K] K := UniversalEnvelopingAlgebra.lift K (0 : A →ₗ⁅K⁆ K)
  let εB : U B →ₐ[K] K := UniversalEnvelopingAlgebra.lift K (0 : B →ₗ⁅K⁆ K)
  let e := LieSubalgebra.mulEquiv A B hc
  let qA : U g →ₗ[K] U A :=
    ((TensorProduct.rid K (U A)).toLinearMap.comp
      (TensorProduct.map ((LinearMap.id : U A →ₗ[K] U A)) εB.toLinearMap)).comp e.symm.toLinearMap
  let qB : U g →ₗ[K] U B :=
    ((TensorProduct.lid K (U B)).toLinearMap.comp
      (TensorProduct.map εA.toLinearMap ((LinearMap.id : U B →ₗ[K] U B)))).comp e.symm.toLinearMap
  refine ⟨qA, qB, ?_⟩
  intro a b
  constructor
  · change TensorProduct.rid K (U A)
      (TensorProduct.map ((LinearMap.id : U A →ₗ[K] U A)) εB.toLinearMap
        ((LieSubalgebra.mulEquiv A B hc).symm
          (TauCeti.UniversalEnvelopingAlgebra.map K A.incl a *
            TauCeti.UniversalEnvelopingAlgebra.map K B.incl b))) = _
    rw [LieSubalgebra.mulEquiv_symm_mul]
    simp [εB]
  · change TensorProduct.lid K (U B)
      (TensorProduct.map εA.toLinearMap ((LinearMap.id : U B →ₗ[K] U B))
        ((LieSubalgebra.mulEquiv A B hc).symm
          (TauCeti.UniversalEnvelopingAlgebra.map K A.incl a *
            TauCeti.UniversalEnvelopingAlgebra.map K B.incl b))) = _
    rw [LieSubalgebra.mulEquiv_symm_mul]
    simp [εA]

/-- The two relative PBW projections are normalized on their original
factors, respect multiplication by the retained factor, and kill a Lie
generator of the augmented factor on its prescribed side. -/
private theorem exists_enveloping_factor_projections
    (A B : LieSubalgebra K g) (hc : IsCompl A.toSubmodule B.toSubmodule) :
    ∃ (qA : U g →ₗ[K] U A) (qB : U g →ₗ[K] U B),
      (∀ a, qA (TauCeti.UniversalEnvelopingAlgebra.map K A.incl a) = a) ∧
      (∀ b, qB (TauCeti.UniversalEnvelopingAlgebra.map K B.incl b) = b) ∧
      (∀ a u, qA (TauCeti.UniversalEnvelopingAlgebra.map K A.incl a * u) = a * qA u) ∧
      (∀ u b, qB (u * TauCeti.UniversalEnvelopingAlgebra.map K B.incl b) = qB u * b) ∧
      (∀ (X : B) u, qA (u * UniversalEnvelopingAlgebra.ι K (X : g)) = 0) ∧
      (∀ (X : A) u, qB (UniversalEnvelopingAlgebra.ι K (X : g) * u) = 0) := by
  obtain ⟨qA, qB, hq⟩ := exists_enveloping_pair_projections A B hc
  have hleft (a : U A) :
      qA.comp (LinearMap.mulLeft K (TauCeti.UniversalEnvelopingAlgebra.map K A.incl a)) =
        (LinearMap.mulLeft K a).comp qA := by
    apply pbw_linearMap_ext A B hc
    intro c d
    change qA (TauCeti.UniversalEnvelopingAlgebra.map K A.incl a *
      (TauCeti.UniversalEnvelopingAlgebra.map K A.incl c *
        TauCeti.UniversalEnvelopingAlgebra.map K B.incl d)) =
      a * qA (TauCeti.UniversalEnvelopingAlgebra.map K A.incl c *
        TauCeti.UniversalEnvelopingAlgebra.map K B.incl d)
    rw [← mul_assoc, ← map_mul, (hq (a * c) d).1, (hq c d).1, mul_smul_comm]
  have hright (b : U B) :
      qB.comp (LinearMap.mulRight K (TauCeti.UniversalEnvelopingAlgebra.map K B.incl b)) =
        (LinearMap.mulRight K b).comp qB := by
    apply pbw_linearMap_ext A B hc
    intro c d
    change qB ((TauCeti.UniversalEnvelopingAlgebra.map K A.incl c *
      TauCeti.UniversalEnvelopingAlgebra.map K B.incl d) *
        TauCeti.UniversalEnvelopingAlgebra.map K B.incl b) =
      qB (TauCeti.UniversalEnvelopingAlgebra.map K A.incl c *
        TauCeti.UniversalEnvelopingAlgebra.map K B.incl d) * b
    rw [mul_assoc, ← map_mul, (hq c (d * b)).2, (hq c d).2, smul_mul_assoc]
  have hkillB (X : B) :
      qA.comp (LinearMap.mulRight K (UniversalEnvelopingAlgebra.ι K (X : g))) = 0 := by
    apply pbw_linearMap_ext A B hc
    intro a b
    change qA ((TauCeti.UniversalEnvelopingAlgebra.map K A.incl a *
      TauCeti.UniversalEnvelopingAlgebra.map K B.incl b) *
        UniversalEnvelopingAlgebra.ι K (X : g)) = 0
    have hι : UniversalEnvelopingAlgebra.ι K (X : g) =
        TauCeti.UniversalEnvelopingAlgebra.map K B.incl (UniversalEnvelopingAlgebra.ι K X) := by
      rw [TauCeti.UniversalEnvelopingAlgebra.map_ι]
      rfl
    rw [hι, mul_assoc, ← map_mul,
      (hq a (b * UniversalEnvelopingAlgebra.ι K X)).1, map_mul,
      UniversalEnvelopingAlgebra.lift_ι_apply]
    simp
  have hkillA (X : A) :
      qB.comp (LinearMap.mulLeft K (UniversalEnvelopingAlgebra.ι K (X : g))) = 0 := by
    apply pbw_linearMap_ext A B hc
    intro a b
    change qB (UniversalEnvelopingAlgebra.ι K (X : g) *
      (TauCeti.UniversalEnvelopingAlgebra.map K A.incl a *
        TauCeti.UniversalEnvelopingAlgebra.map K B.incl b)) = 0
    have hι : UniversalEnvelopingAlgebra.ι K (X : g) =
        TauCeti.UniversalEnvelopingAlgebra.map K A.incl (UniversalEnvelopingAlgebra.ι K X) := by
      rw [TauCeti.UniversalEnvelopingAlgebra.map_ι]
      rfl
    rw [hι, ← mul_assoc, ← map_mul,
      (hq (UniversalEnvelopingAlgebra.ι K X * a) b).2, map_mul,
      UniversalEnvelopingAlgebra.lift_ι_apply]
    simp
  refine ⟨qA, qB, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a
    simpa only [map_one, mul_one, one_smul] using (hq a 1).1
  · intro b
    simpa only [map_one, one_mul, one_smul] using (hq 1 b).2
  · intro a u
    exact LinearMap.congr_fun (hleft a) u
  · intro u b
    exact LinearMap.congr_fun (hright b) u
  · intro X u
    exact LinearMap.congr_fun (hkillB X) u
  · intro X u
    exact LinearMap.congr_fun (hkillA X) u

/-- The positive, Cartan and negative decomposition gives the ordinary
Cartan projection, with the prescribed vanishing on both nilpotent terms. -/
theorem exists_triangular_enveloping_projection
    (p h n : LieSubalgebra K g)
    (htri : IsCompl p.toSubmodule (h.toSubmodule ⊔ n.toSubmodule))
    (hhn : Disjoint h.toSubmodule n.toSubmodule)
    (hnormal : ∀ (H : h) (X : n), ⁅(H : g), (X : g)⁆ ∈ n) :
    ∃ q : U g →ₗ[K] U h,
      (∀ u, q (TauCeti.UniversalEnvelopingAlgebra.map K h.incl u) = u) ∧
      (∀ (X : p) v, q (UniversalEnvelopingAlgebra.ι K (X : g) * v) = 0) ∧
      (∀ (X : n) v, q (v * UniversalEnvelopingAlgebra.ι K (X : g)) = 0) := by
  let S := h.toSubmodule ⊔ n.toSubmodule
  have hcross {x y : g} (hx : x ∈ h) (hy : y ∈ n) : ⁅x, y⁆ ∈ n :=
    hnormal ⟨x, hx⟩ ⟨y, hy⟩
  let C : LieSubalgebra K g :=
    { toSubmodule := S
      lie_mem' := by
        intro x y hx hy
        obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hx
        obtain ⟨c, hc, d, hd, rfl⟩ := Submodule.mem_sup.mp hy
        rw [add_lie, lie_add, lie_add]
        refine S.add_mem (S.add_mem (Submodule.mem_sup_left (h.lie_mem ha hc))
          (Submodule.mem_sup_right (hcross ha hd)))
          (S.add_mem (Submodule.mem_sup_right ?_) (Submodule.mem_sup_right (n.lie_mem hb hd)))
        rw [← lie_skew]
        exact n.neg_mem (hcross hc hb) }
  have hCh {x : g} (hx : x ∈ h) : x ∈ C := Submodule.mem_sup_left hx
  have hCn {x : g} (hx : x ∈ n) : x ∈ C := Submodule.mem_sup_right hx
  let H : LieSubalgebra K C := h.comap C.incl
  let N : LieSubalgebra K C := n.comap C.incl
  have hHN : IsCompl H.toSubmodule N.toSubmodule := by
    refine ⟨?_, ?_⟩
    · apply Submodule.disjoint_def.mpr
      intro x hx hy
      apply Subtype.ext
      exact Submodule.disjoint_def.mp hhn (x : g) hx hy
    · apply codisjoint_iff.mpr
      apply top_unique
      intro x _
      obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp x.property
      refine Submodule.mem_sup.mpr ⟨⟨a, hCh ha⟩, ha, ⟨b, hCn hb⟩, hb, ?_⟩
      apply Subtype.ext
      exact hab
  let eH : H ≃ₗ⁅K⁆ h :=
    { toFun := fun x ↦ ⟨((x : C) : g), x.property⟩
      invFun := fun x ↦ ⟨⟨(x : g), hCh x.property⟩, x.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      map_lie' := by intro X Y; rfl }
  obtain ⟨_, q1, _, hq1, _, hq1right, _, hq1left⟩ :=
    exists_enveloping_factor_projections p C htri
  obtain ⟨q2, _, hq2, _, _, _, hq2right, _⟩ :=
    exists_enveloping_factor_projections H N hHN
  let eU := TauCeti.UniversalEnvelopingAlgebra.mapEquiv K eH
  let q : U g →ₗ[K] U h := eU.toLinearMap.comp (q2.comp q1)
  have hcompat (a : U H) :
      TauCeti.UniversalEnvelopingAlgebra.map K C.incl
        (TauCeti.UniversalEnvelopingAlgebra.map K H.incl a) =
      TauCeti.UniversalEnvelopingAlgebra.map K h.incl
        (TauCeti.UniversalEnvelopingAlgebra.map K eH.toLieHom a) := by
    have he : C.incl.comp H.incl = h.incl.comp eH.toLieHom := by
      apply LieHom.ext
      intro X
      rfl
    have hm := congrArg (TauCeti.UniversalEnvelopingAlgebra.map K) he
    rw [TauCeti.UniversalEnvelopingAlgebra.map_comp,
      TauCeti.UniversalEnvelopingAlgebra.map_comp] at hm
    exact AlgHom.congr_fun hm a
  refine ⟨q, ?_, ?_, ?_⟩
  · intro u
    obtain ⟨a, rfl⟩ := eU.surjective u
    have heq : TauCeti.UniversalEnvelopingAlgebra.map K h.incl (eU a) =
        TauCeti.UniversalEnvelopingAlgebra.map K C.incl
          (TauCeti.UniversalEnvelopingAlgebra.map K H.incl a) := by
      change TauCeti.UniversalEnvelopingAlgebra.map K h.incl
        ((TauCeti.UniversalEnvelopingAlgebra.mapEquiv K eH).toAlgHom a) = _
      rw [TauCeti.UniversalEnvelopingAlgebra.mapEquiv_toAlgHom]
      exact (hcompat a).symm
    change eU (q2 (q1 (TauCeti.UniversalEnvelopingAlgebra.map K h.incl (eU a)))) = eU a
    rw [heq, hq1, hq2]
  · intro X v
    change eU (q2 (q1 (UniversalEnvelopingAlgebra.ι K (X : g) * v))) = 0
    rw [hq1left]
    simp
  · intro X v
    let X' : N := ⟨⟨(X : g), hCn X.property⟩, X.property⟩
    have hX : UniversalEnvelopingAlgebra.ι K (X : g) =
        TauCeti.UniversalEnvelopingAlgebra.map K C.incl
          (UniversalEnvelopingAlgebra.ι K (X' : C)) := by
      rw [TauCeti.UniversalEnvelopingAlgebra.map_ι]
      rfl
    change eU (q2 (q1 (v * UniversalEnvelopingAlgebra.ι K (X : g)))) = 0
    rw [hX, hq1right, hq2right]
    exact map_zero eU

/-- The original Cartan enveloping image has zero intersection with the
positive-left and negative-right subspace. -/
theorem disjoint_enveloping_cartan_nilpotent_terms
    (p h n : LieSubalgebra K g)
    (htri : IsCompl p.toSubmodule (h.toSubmodule ⊔ n.toSubmodule))
    (hhn : Disjoint h.toSubmodule n.toSubmodule)
    (hnormal : ∀ (H : h) (X : n), ⁅(H : g), (X : g)⁆ ∈ n) :
    let i := UniversalEnvelopingAlgebra.lift K
      ((UniversalEnvelopingAlgebra.ι K).comp h.incl)
    let P := Submodule.span K {u : U g | ∃ (X : p) (v : U g),
      u = UniversalEnvelopingAlgebra.ι K (X : g) * v}
    let N := Submodule.span K {u : U g | ∃ (X : n) (v : U g),
      u = v * UniversalEnvelopingAlgebra.ι K (X : g)}
    Disjoint i.toLinearMap.range (P ⊔ N) := by
  dsimp only
  obtain ⟨q, hq, hp, hn⟩ := exists_triangular_enveloping_projection p h n htri hhn hnormal
  have hP : Submodule.span K {u : U g | ∃ (X : p) (v : U g),
      u = UniversalEnvelopingAlgebra.ι K (X : g) * v} ≤ LinearMap.ker q := by
    apply Submodule.span_le.mpr
    rintro _ ⟨X, v, rfl⟩
    exact hp X v
  have hN : Submodule.span K {u : U g | ∃ (X : n) (v : U g),
      u = v * UniversalEnvelopingAlgebra.ι K (X : g)} ≤ LinearMap.ker q := by
    apply Submodule.span_le.mpr
    rintro _ ⟨X, v, rfl⟩
    exact hn X v
  apply Submodule.disjoint_def.mpr
  intro x hx hJ
  obtain ⟨u, rfl⟩ := hx
  have hz : q (UniversalEnvelopingAlgebra.lift K
      ((UniversalEnvelopingAlgebra.ι K).comp h.incl) u) = 0 := (sup_le hP hN) hJ
  have hu : u = 0 := (hq u).symm.trans hz
  rw [hu, map_zero]

end

end Langlands.RealCoveringGroups
