---
agent: alignment-verifier
node_id: unitary_shimura.central_cover_pairing
repository: langlands
declaration: Langlands.RealCoveringGroups.commutatorPairing_spec
classification: aligned
created_at: "2026-10-31T04:27:10+00:00"
---

# Lean Alignment Review: unitary_shimura.central_cover_pairing

```yaml
agent: alignment-verifier
node_id: unitary_shimura.central_cover_pairing
repository: langlands
declaration: Langlands.RealCoveringGroups.commutatorPairing_spec
classification: aligned
evidence:
- markdown: Let p be a surjective group homomorphism with central kernel of order
    two, and suppose H is abelian.
  lean: 'variable {G E : Type*} [CommGroup G] [Group E]; variable (C : RealCoveringGroup.AlgebraicDoubleCover
    G E). The imported structure supplies proj, surjective, z_ne_one, z_mul_z, z_central,
    and kernel_iff.'
  note: These are precisely a surjective homomorphism with kernel {1,z}, where z is
    a central element of order two, and an abelian base. The covering group is not
    assumed abelian. The imported definition is Ma's unchanged definition at revision
    be76493e5a4a835dd723eece3037feb048febff8.
- markdown: For x,y in H, choose lifts and put b(x,y) equal to their commutator, with
    values in the kernel.
  lean: "noncomputable def commutatorPairing (x y : G) : C.proj.ker := \u27E8\u2045\
    Classical.choose (C.surjective x), Classical.choose (C.surjective y)\u2046, commutator_mem_ker\
    \ C _ _\u27E9"
  note: The construction takes the commutator of chosen lifts and retains its proof
    of membership in the actual kernel subgroup. The choice is justified by surjectivity.
    The kernel is not replaced by an unrelated two-element type.
- markdown: This expression is independent of the lifts.
  lean: "\u2200 (x y : G) (a b : E), C.proj a = x \u2192 C.proj b = y \u2192 (commutatorPairing\
    \ C x y : E) = \u2045a, b\u2046"
  note: The first conjunct evaluates the fixed pairing using every possible pair of
    lifts. Two pairs of lifts of the same base elements consequently have equal commutators.
    The supporting theorem commutator_eq_of_proj_eq proves this explicitly using Ma's
    same_fibre_iff and centrality of z.
- markdown: It is multiplicative in each argument.
  lean: "(\u2200 x y z, commutatorPairing C (x * y) z = commutatorPairing C x z *\
    \ commutatorPairing C y z) \u2227 (\u2200 x y z, commutatorPairing C x (y * z)\
    \ = commutatorPairing C x y * commutatorPairing C x z)"
  note: The second and third conjuncts state the two required multiplicativity identities
    as equalities in the kernel subgroup, with its inherited multiplication. Centrality
    of commutators justifies the order of the factors in the supporting proofs.
- markdown: Alternating means b(x,x)=1 for all x in H.
  lean: "\u2200 x, commutatorPairing C x x = 1"
  note: The fourth conjunct is precisely the stated alternation condition, with equality
    in the kernel subgroup.
- markdown: 'The radical is defined by {x : b(x,y)=1 for all y in H}.'
  lean: "noncomputable def commutatorRadical : Subgroup G where carrier := {x | \u2200\
    \ y, commutatorPairing C x y = 1}"
  note: The radical is defined by the same universal vanishing condition. Its subgroup
    properties are proved from multiplicativity. The center image is not used as the
    definition of the radical.
- markdown: The image p(Z(H tilde)) is equal to the radical of b.
  lean: (Subgroup.center E).map C.proj = commutatorRadical C.
  note: The fifth conjunct is equality of the indicated subgroups of the base. In
    the reverse inclusion, surjectivity supplies a lift and the radical condition
    applied to the projection of every element upstairs proves that this lift belongs
    to the center.
- markdown: No finiteness or topological assumption is required.
  lean: 'The section parameters are only {G E : Type*}, [CommGroup G], [Group E],
    and C : RealCoveringGroup.AlgebraicDoubleCover G E.'
  note: No finiteness, topology, smoothness, splitting, or nonlinearity hypothesis
    occurs in the definitions, statement, or supporting proof.
risks:
- This is semantic review of the supplied bounded source snapshot. Successful Lean
  compilation and the theorem's axiom dependencies require separate compiler verification;
  neither is inferred solely from source inspection.
recommendation: Accept semantic alignment of the full specification with this node;
  record compiler and axiom verification separately, and retain staged status until
  the node's admission prerequisites are satisfied.
```
