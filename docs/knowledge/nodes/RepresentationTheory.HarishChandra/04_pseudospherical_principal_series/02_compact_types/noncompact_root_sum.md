---
id: unitary_shimura.noncompact_root_sum
title: A compact root obtained from two noncompact roots
kind: lemma
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
  - RepresentationTheory.HarishChandra
  - RepresentationTheory.RealCoveringGroups
uses:
  - unitary_shimura.highest_weight_spectral_comparison
lean:
  repository: langlands
  modules:
    - LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.NoncompactRootSum
  declarations:
    - Langlands.RealCoveringGroups.compact_root_of_sum_of_noncompact_roots
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# A compact root obtained from two noncompact roots

Let $`\mathfrak g`$ be a finite-dimensional complex semisimple Lie algebra,
let $`\mathfrak h`$ be a Cartan subalgebra, and let $`\vartheta`$ be a
complex-linear involutive Lie algebra automorphism fixing
$`\mathfrak h`$ pointwise. A root is called compact, respectively
noncompact, if $`\vartheta`$ acts on its root space by $`1`$, respectively
$`-1`$.

**Lemma.** Suppose that $`\beta,\gamma,u`$ are roots such that
$`u=\beta+\gamma`$ and $`u(\beta^\vee)=2`$. If $`\beta`$ and
$`\gamma`$ are noncompact, then $`u`$ is compact.

**Proof.** Choose a root triple $`(\beta^\vee,e,f)`$ and a nonzero
$`y\in\mathfrak g_u`$. Since no root takes the value four on a coroot,
$`[e,y]=0`$. The Jacobi identity gives

$$
[e,[f,y]]=[\beta^\vee,y]=2y.
$$

Thus $`[f,y]\ne0`$, and $`[f,y]\in\mathfrak g_\gamma`$. The opposite
of a noncompact root is noncompact, so $`\vartheta f=-f`$. If
$`\vartheta y=-y`$, then
$`\vartheta[f,y]=[f,y]`$, whereas noncompactness of $`\gamma`$ gives
$`\vartheta[f,y]=-[f,y]`$, a contradiction. The one-dimensional
$`u`$-root space is invariant under the involution. Since the involution
does not negate $`y`$, it acts identically on this root space.
This completes the proof. $`\square`$
