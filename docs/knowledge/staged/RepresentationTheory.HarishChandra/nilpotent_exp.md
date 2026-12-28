---
id: harish_chandra.nilpotent_exp
title: Exponentials on sums and tensor products
kind: theorem
status: needs_proof_review
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses: []
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.EnvelopingAlgebras.NilpotentExp
  declarations:
  - Langlands.HarishChandra.nilpotent_exp_sum
  - Langlands.HarishChandra.nilpotent_exp_tensor
  - Langlands.HarishChandra.nilpotent_exp_fixed
---

# Exponentials on sums and tensor products

**Lemma.** Let $`D`$ and $`E`$ be nilpotent endomorphisms of
complex vector spaces $`M,N`$. The endomorphisms $`D\oplus E`$
and $`D\otimes1+1\otimes E`$ are nilpotent, with exponentials

$$
 e^{D\oplus E}=e^D\oplus e^E,\qquad
 e^{D\otimes1+1\otimes E}=e^D\otimes e^E .
$$

If $`f:M\to V`$ is linear, $`A`$ is an endomorphism of $`V`$,
$`Af=fD`$ and $`Af(v)=0`$, then $`f(e^Dv)=f(v)`$.

**Proof.** A common exponent annihilating $`D`$ and $`E`$
annihilates their direct sum. Evaluate the finite exponential
on both factors. On the tensor product the two summands are
commuting nilpotents. Their exponentials therefore multiply,
and each operates on its own factor. For the last identity,
$`f(D^n v)=A^n f(v)=0`$ whenever $`n>0`$, so only the constant
coefficient contributes. $`\square`$
