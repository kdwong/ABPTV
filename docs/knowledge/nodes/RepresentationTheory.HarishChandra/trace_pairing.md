---
id: harish_chandra.trace_pairing
title: The identity tensor and the trace of a compact intertwiner
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.algebraic_average
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Duality.TracePairing
  declarations:
  - Langlands.HarishChandra.trace_on_identity
  - Langlands.HarishChandra.average_flip
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# The identity tensor and the trace of a compact intertwiner

**Lemma.** Let $`U`$ be a finite-dimensional representation of $`K`$,
let $`X,Y`$ be representations of $`K`$, and let $`a\colon U\to X`$
and $`b\colon U^*\to Y`$ be equivariant. Let $`Q`$ be a linear functional
on $`Y\otimes X`$. Suppose $`C\in\mathrm{End}(U)`$ satisfies

$$
 Q(b\phi\otimes au)=\phi(Cu)
$$

for all $`\phi,u`$. Then there exists a tensor $`t\in U^*\otimes U`$
such that $`(b\otimes a)t`$ is $`K`$-invariant and
$`Q((b\otimes a)t)=\mathrm{tr}C`$.

**Proof.** Take the tensor corresponding to the identity under the
canonical $`K`$-isomorphism $`U^*\otimes U\simeq\mathrm{End}(U)`$.
This tensor is invariant. For a pure tensor $`\phi\otimes u`$ corresponding
to $`R`$, one has $`\mathrm{tr}(RC)=\phi(Cu)`$ by the trace formula
for operators of rank at most one. Extend by linearity and set $`R=1`$.
$`\square`$

**Lemma.** Interchanging the two tensor factors commutes with taking the
invariant average of a functional.

**Proof.** The interchange is equivariant and carries invariant tensors
to invariant tensors. The transported functional is invariant and agrees
with the transported original functional on invariant tensors. $`\square`$
