---
id: root_data.classical_root_datum_coordinates
title: Classical coordinates of the integral B and C root data
kind: proposition
status: staged
primary_topic: AlgebraicGroups.RootData
topics:
  - AlgebraicGroups.RootData
uses:
  - root_data.coordinate_root_datum_base_change
  - root_data.standard_coordinate_root_sets
verification: {}
---

# Classical coordinates of the integral B and C root data

Let \(n\) be a nonnegative integer. Extend the standard integral root data
of types \(B_n\) and \(C_n\) entrywise to the real field. Let \(w_i\)
be the classical coordinate vectors expressed in fundamental weights,
and let \(v_j\) be their corresponding integral coweights.

**Proposition.** In each case, the real vectors \(w_i\), for
\(0\leq i<n\), form a basis. In this basis the roots are exactly
\[
\{\pm e_i\}\cup\{\pm e_i\pm e_j:i\ne j\}
\quad\text{in type }B_n,
\]
and
\[
\{\pm2e_i\}\cup\{\pm e_i\pm e_j:i\ne j\}
\quad\text{in type }C_n.
\]

**Proof.** The integral identities
\(w_i\cdot v_j=2\delta_{ij}\) in type \(B\), and
\(w_i\cdot v_j=\delta_{ij}\) in type \(C\), remain valid over the real
field. Pairing a linear relation with each \(v_j\) proves independence.
The cardinality of each family is the dimension, so each is a basis.

In type \(B\), the existing root enumeration consists of a signed
coordinate vector or the sum of two such vectors on distinct axes.
In type \(C\), its indices \((i,j,s)\) give a signed difference when
\(i<j\), a signed sum when \(j<i\), and a signed double when \(i=j\).
Both descriptions include every sign and every indicated pair of axes.
Entrywise extension preserves these identities. \(\square\)

**Formal proof status.** Draft only; verification is deferred.
