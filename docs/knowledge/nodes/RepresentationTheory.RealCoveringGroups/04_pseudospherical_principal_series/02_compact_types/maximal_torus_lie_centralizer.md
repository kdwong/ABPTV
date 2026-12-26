---
id: unitary_shimura.maximal_torus_lie_centralizer
title: Self-centralization from the original torus inclusion
kind: proposition
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
  - RepresentationTheory.RealCoveringGroups
uses:
  - unitary_shimura.maximal_connected_abelian_one_parameter
  - unitary_shimura.long_root_compact_adjoint
  - unitary_shimura.rank_one_cover_factorization
generality:
  reviewed: true
  prompt: Does the proposition use the actual inclusion differential and only maximality among closed connected abelian subgroups?
  verdict: The subgroup has its subspace topology and a compatible finite-dimensional Lie group structure. The proof uses its actual smooth inclusion, connectedness, abelianness and closed-subgroup maximality. The ambient smooth linear realization is required only to have finite kernel. The corollary retains the stated semisimple hypothesis and the prescribed inverse-image Cartan.
lean:
  repository: langlands
  modules:
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.MaximalTorusLieCentralizer
  declarations:
    - Langlands.RealCoveringGroups.mem_range_torusDifferential_of_lie_eq_zero
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Self-centralization from the original torus inclusion

Let \(K\) be a Hausdorff finite-dimensional real Lie group with a smooth
homomorphism of finite kernel into the unit group of a complete normed
real algebra. Let \(T\subseteq K\) be a connected abelian subgroup
maximal among closed connected abelian subgroups. Give \(T\) a
finite-dimensional real Lie group structure whose topology is the
subspace topology and for which the inclusion \(i:T\to K\) is smooth.
Put \(\mathfrak k=\operatorname{Lie}(K)\), and write
\(di_1:\operatorname{Lie}(T)\to\mathfrak k\) for the differential
at the identity. Set
\(\mathfrak t=\operatorname{im}(di_1)\subseteq\mathfrak k\).

**Proposition.** Every \(X\in\mathfrak k\) which centralizes
\(\mathfrak t\) belongs to \(\mathfrak t\).

**Proof.** Connected generation by exponentials and the adjoint
exponential identity show that \(\operatorname{Ad}(t)X=X\) for
every \(t\in T\). Indeed, \([Y,X]=0\) for
\(Y\in\mathfrak t\), so \(\operatorname{Ad}(\exp Y)X=X\), and
the original torus inclusion carries its exponentials to these
ambient exponentials. Naturality of exponentiation now shows that
the one-parameter subgroup \(s\mapsto\exp(sX)\) centralizes \(T\).
The maximality proposition puts this entire curve in \(T\).

The subgroup-valued curve is continuous in the original subgroup
topology. The inclusion differential is injective, and smooth
cancellation for this actual inclusion makes the curve smooth at
zero. Differentiating its composite with \(i\) gives
\(X=di_1(Y)\) for its original torus tangent \(Y\). Thus
\(X\in\mathfrak t\). \(\square\)

**Corollary (The fundamental-Cartan hypothesis).** Let
\(\mathfrak g\) be real semisimple with involution \(\theta\),
and let \(d:\mathfrak k\to\mathfrak g\) be an injective Lie
homomorphism onto \(\mathfrak g^\theta\). Let \(\mathfrak b\)
be a Cartan such that \(d^{-1}\mathfrak b=\mathfrak t\).
Then, for every \(x\in\mathfrak g^\theta\),
\[
[x,\mathfrak b\cap\mathfrak g^\theta]=0
\quad\Longleftrightarrow\quad x\in\mathfrak b.
\]

**Proof.** Lift \(x\) through \(d\). Injectivity and bracket
preservation show that its lift centralizes the original torus
differential image. The proposition puts that lift in
\(\mathfrak t=d^{-1}\mathfrak b\), proving the forward implication.
The reverse implication follows from commutativity of a Cartan in
a real semisimple Lie algebra. \(\square\)

The [earlier edition](https://github.com/kdwong/ABPTV/blob/975b0697b5c2249e2b5329775a985cd1792dda7d/lean/LanglandsLean/RepresentationTheory/RealCoveringGroups/MaximalTorusLieCentralizer.lean#L134) includes supplementary proofs for this entry.
