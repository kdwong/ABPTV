---
id: harish_chandra.parabolic_traces
title: Half traces and the infinitesimal Iwasawa decomposition
kind: theorem
status: proved
primary_topic: RepresentationTheory.HarishChandra
topics:
- RepresentationTheory.HarishChandra
uses:
- harish_chandra.normalized_induction
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.ParabolicTraces
  declarations:
  - Langlands.HarishChandra.Parabolic.trace_decomposition
  - Langlands.HarishChandra.Parabolic.trace_parabolic
  - Langlands.HarishChandra.Parabolic.trace_compact
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Half traces and the infinitesimal Iwasawa decomposition

**Lemma.** Suppose $M,U,W$ are finite-dimensional vector spaces and
$i\colon U\to M$, $j\colon W\to M$, $a\colon M\to U$, $b\colon M\to W$
satisfy $ia+jb=1$. For $T\in\operatorname{End}(M)$,
$$
 \operatorname{tr}_M(T)=\operatorname{tr}_U(aTi)+\operatorname{tr}_W(bTj).
$$

**Proof.** Expand $T=Tia+Tjb$ and use cyclic invariance of the trace.
$\square$

**Proposition.** Let $\mathfrak p$ be a finite-dimensional Lie algebra
with Levi projection $r\colon\mathfrak p\to\mathfrak l$ and section $t$.
Suppose the Levi algebra is unimodular, meaning that
$\operatorname{tr}(\operatorname{ad}Y)=0$ for all $Y\in\mathfrak l$.
Then $\operatorname{tr}_{\mathfrak p}(\operatorname{ad}A)=2\rho_P(A)$,
where $\rho_P$ is the half trace on $\ker r$.

**Proof.** Apply the lemma to $\mathfrak p=\ker r\oplus t\mathfrak l$.
The first trace is the trace on $\ker r$ and the second is the trace
of $\operatorname{ad}(rA)$ on $\mathfrak l$, which vanishes. $\square$

**Theorem.** Let $j\colon\mathfrak p\to\mathfrak g$ and
$\kappa\colon\mathfrak k\to\mathfrak g$ be Lie inclusions, with
$\mathfrak g,\mathfrak k$ unimodular. Choose linear maps $u,s$ with
$ju+\kappa s=1$ and $uj=1$. Assume the complement $\operatorname{im}s$
is invariant under $\ker(s\kappa)$ acting by the adjoint action.
Then
$$
 \operatorname{tr}_{\mathfrak k}(s\operatorname{ad}(X)\kappa)
    =-2\rho_P(uX).
$$

**Proof.** At $X=jA$ the lemma applied to $\operatorname{ad}(jA)$ on
$\mathfrak g$ gives the sum of the desired trace and the parabolic trace.
Their sum is zero by unimodularity. Since $uj=1$ and $\kappa$ is
injective, $sj=0$. Thus $s\kappa$ is the projection onto $\operatorname{im}s$.
Put $e=1-s\kappa$. For $Z=sX$, stability of the complement implies
$e\operatorname{ad}(Z)e=0$. It follows from $e^2=e$ and cyclicity that
$\operatorname{tr}(e\operatorname{ad}(Z))=0$. Unimodularity of
$\mathfrak k$ gives $\operatorname{tr}(s\kappa\operatorname{ad}(Z))=0$.
Add the two identities using $X=juX+\kappa sX$. $\square$
