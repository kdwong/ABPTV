---
id: unitary_shimura.weyl_from_involution
title: Weyl factorization with a prescribed long intertwiner
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.long_from_involution
- unitary_shimura.tempered_standard_system
- unitary_shimura.prescribed_weyl
- unitary_shimura.chamber_half_sum_exists
- harish_chandra.transport_long
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.WeylFromInvolution
  declarations:
  - Langlands.RealCoveringGroups.StandardIntegral.weyl_from_involution
---

# Weyl factorization with a prescribed long intertwiner

**Theorem.** Assume the real Cartan and tempered Levi hypotheses of
[[node:unitary_shimura.long_from_involution|the long-image theorem]].
Write $`\xi`$ for the restricted real parameter dual to the grading.
Assume $`\xi`$ is positive off the Levi and zero on its simple
coroots. Choose parabolics with the given Levi for the relative
chambers, with opposite parabolics represented in the family. Denote
by $`s,t`$ the two extreme chambers. Suppose the compact real subgroup
of the Levi maps into the ambient compact real form. At each adjacent
increasing pair suppose the common larger Levi and inverse parabolics
satisfy the wall hypotheses of
[[node:harish_chandra.wall_levi|the relative wall]].

Write $`I_i`$ for the algebraic normalized inductions. They are
Harish-Chandra modules. There is a simultaneous compact realization
over the complexified space of central twists, with the given
character at the prescribed point and the usual Killing-form
variation. The space of maps $`I_s\to I_t`$ has dimension one. Each
nonzero map $`T`$ has the greatest proper submodule as its kernel $`\mathrm{rad}\thinspace I_s`$ and irreducible
image $`\mathrm{soc}\thinspace I_t`$.

For every such $`T`$, with the identity normalization if $`s=t`$, there
is a single rational standard system with long value $`T`$. Its values
$`B_{ij}`$ between the given inductions are nonzero on increasing
intervals and satisfy the identity and composition laws there. Each
adjacent increasing factor is induced from a regular nonzero opposite
operator in its wall Levi. For each length-additive expression
$`u_j=v_{j-1}\cdots v_0`$, starting with $`u_0=1`$, whose partial products
specify relative chambers $`L_j`$, one has

$$
 B_{L_0 L_n}=B_{L_{n-1}L_n}\cdots B_{L_0 L_1}.
$$

In particular, when $`L_0=s,L_n=t`$ this is an equality with $`T`$.

**Proof.** The two minimal gradings and the real symmetric pair give
the restricted coordinates. The compact image is preserved, so the
inclusion of real compact subgroups remains valid. The projected half
sum exists uniquely. Apply the tempered standard system theorem with
that weight. Carry the compact realizations to the normalized induced
modules by their evaluation isomorphisms. The greatest kernel, least
nonzero range and one-dimensional intertwining space yield the
assertions about every nonzero long map, by the theorem on transport
of the long image. Each given wall gives the corresponding induction
in stages. Apply the prescribed Weyl product theorem to the compact
system and the same isomorphisms. $`\square`$
