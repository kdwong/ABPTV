---
id: unitary_shimura.compact_intertwiner_lifting
title: Lifting intertwiners for compact representations
kind: lemma
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses: []
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.CompactIntertwinerLifting
  declarations:
  - Langlands.RealCoveringGroups.exists_intertwining_lift_of_compact
verification:
  alignment: pending
---

# Lifting intertwiners for compact representations

**Lemma.** Let \(K\) be a compact Hausdorff group. Let \(\tau,\rho,\sigma\)
be representations on complex normed spaces \(U,V,W\), respectively, with
\(V\) and \(W\) complete and with \(\tau\) and \(\rho\) continuous in the
operator norm. Let \(q:V\to W\) and \(f:U\to W\) be continuous
intertwining maps. If there exists a continuous linear map
\(\ell:U\to V\) with \(q\ell=f\), then there exists a continuous
intertwining map \(a:U\to V\) with \(qa=f\).

**Proof.** Let \(dk\) be the Haar probability measure on \(K\). Set
\[
a=\int_K \rho(k)\ell\tau(k^{-1})\,dk.
\]
The integrand is continuous in operator norm and the space of continuous
linear maps \(U\to V\) is complete. For \(g\in K\), left invariance gives
\(\rho(g)a\tau(g^{-1})=a\). Since \(q\) and \(f\) intertwine the actions,
\[
q\rho(k)\ell\tau(k^{-1})=\sigma(k)f\tau(k^{-1})=f
\]
for all \(k\in K\). Integrating gives \(qa=f\). \(\square\)
