---
id: unitary_shimura.minimal_complement
title: The compact summand in the minimal Iwasawa decomposition
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.chamber_coordinates
- harish_chandra.minimal_wall_levi
- unitary_shimura.split_cartan
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.CartanDecomposition.MinimalComplement
  declarations:
  - Langlands.RealCoveringGroups.StandardIntegral.CartanChamber.minimal_complement
---

# The compact summand in the minimal Iwasawa decomposition

**Proposition.** Let $`C`$ be a minimal refinement inducing the given
coordinates $`A(y)`$ on the split Cartan. Let $`D`$ span its minimal
nilradical, and suppose that each vector in $`D`$ has a strictly positive
restricted weight with respect to $`A`$. Let $`(Z_j)`$ span the compact
algebra. Then

$$
 \mathfrak g=(\langle D\rangle_{\mathbb C}
             +\langle A(y):y\in\mathfrak a_{\mathbb R}\rangle_{\mathbb C})
             \oplus\langle Z_j\rangle_{\mathbb C}.
$$

**Proof.** The sum assertion follows from the decomposition in the
minimal refinement and the complex linear extension of the split
coordinates. Suppose first that there exists a simple root. Use the
minimal parabolic in the corresponding wall datum. On that parabolic
compose projection to its Levi with projection of the Levi to its
compact summand. This composite vanishes on the nilradical and the
split Cartan. On the intersection with the compact algebra it is
injective, by the intersection property of the parabolic splitting.
This proves directness. If there are no simple roots, the split Cartan
is zero and no strictly positive restricted weight exists. Thus the
first summand is zero. $`\square`$
