---
id: unitary_shimura.reversing_split
title: An involution reversing every split direction
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.split_cartan_parity
- harish_chandra.reversing_summands
- unitary_shimura.minimal_split_sum
- unitary_shimura.restricted_interior
- unitary_shimura.restricted_perturbation
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.ReversingSplit
  declarations:
  - Langlands.RealCoveringGroups.StandardIntegral.SplitCartan.reversing_split
---

# An involution reversing every split direction

**Theorem.** Assume reductivity. Suppose the split embedding $`A`$ takes
values in the derived ideal and the ambient algebra is the sum of
the positive restricted weight family, the split Cartan and the
compact algebra. Put
$`\mathfrak p_0=\mathfrak p\cap[\mathfrak g,\mathfrak g]`$, where
$`\mathfrak p`$ denotes the noncompact subspace. There is a linear
involution fixing the compact algebra and acting by $`-1`$ on
$`\mathfrak p_0`$ which anticommutes with every $`\mathrm{ad}A(y)`$.

**Proof.** A positive weight vector $`X`$ satisfies $`[A(x),X]=cX`$
with $`c\ne0`$ for $`x`$ interior. Decompose $`X`$ into compact and
noncompact terms. The bracket with the first term belongs to
$`\mathfrak p_0`$, and the bracket with the second is compact.
Therefore $`X\in\mathfrak k+\mathfrak p_0`$. The split directions
themselves lie in $`\mathfrak p_0`$. The assumed sum and the
disjointness lemma give $`\mathfrak g=\mathfrak k\oplus\mathfrak p_0`$.
The adjoint action of each split direction interchanges the two
summands. The sign involution of the direct sum has the required
property. $`\square`$
