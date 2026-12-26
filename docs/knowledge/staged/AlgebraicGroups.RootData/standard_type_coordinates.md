---
id: root_data.standard_type_coordinates
title: Canonical coordinate recognition from Cartan type
kind: theorem
status: staged
primary_topic: AlgebraicGroups.RootData
topics:
  - AlgebraicGroups.RootData
uses:
  - root_data.classical_root_datum_coordinates
  - root_data.f4_root_datum_coordinates
  - root_data.canonical_coordinate_root_form
  - root_data.classified_root_lengths
lean:
  repository: langlands
  modules:
    - LanglandsLean.AlgebraicGroups.RootData.StandardTypeCoordinates
  declarations:
    - Langlands.RootData.exists_canonical_coordinates_of_hasCartanType_B
    - Langlands.RootData.exists_canonical_coordinates_of_hasCartanType_C
    - Langlands.RootData.exists_canonical_coordinates_of_hasCartanType_F4
    - Langlands.RootData.exists_canonical_coordinates_of_hasCartanType_B_even
    - Langlands.RootData.exists_canonical_coordinates_of_hasCartanType_B_odd
    - Langlands.RootData.classified_component_root_geometry
verification: {}
---

# Canonical coordinate recognition from Cartan type

Let $`P`$ be a finite reduced crystallographic real root system on
$`V`$, and let $`\Delta`$ be a base. Let $`B_P`$ be its canonical
positive root form.

**Theorem.** If the Cartan type of $`\Delta`$ is $`B_n`$, with
$`n\geq2`$, there are a basis $`(e_i)_{i=1}^n`$ of $`V`$ and
$`c>0`$ such that

$$
\Phi(P)=\lbrace\pm e_i\rbrace\cup\lbrace\pm e_i\pm e_j:i\ne j\rbrace,
\qquad B_P(e_i,e_j)=c\delta_{ij}.
$$

If the type is $`C_n`$, with $`n\geq3`$, the same assertion holds
with $`\lbrace\pm2e_i\rbrace`$ in place of $`\lbrace\pm e_i\rbrace`$.
If the type is $`F_4`$, there are four such basis vectors and

$$
\Phi(P)=\lbrace\pm e_i\rbrace\cup\lbrace\pm e_i\pm e_j:i\ne j\rbrace
\cup\left\lbrace\tfrac12\sum_{i=1}^4\varepsilon_i e_i:
\varepsilon_i\in\lbrace1,-1\rbrace\right\rbrace.
$$

**Proof.** The original root system and the corresponding real extension
of the integral coordinate datum have bases of the same Cartan type.
The equivalence theorem for based root systems therefore gives a
root-pairing equivalence. Transport the classical coordinate basis of
that datum through the inverse of its weight-space equivalence. Since
the equivalence carries every root bijectively to a root, the transported
basis gives the stated root set. In each of the three root sets, the
canonical invariant form makes the coordinate vectors orthogonal and
of one common positive squared length, by the canonical coordinate-form
proposition. $`\square`$

**Corollary.** In type $`B_{2m}`$, the coordinate basis may be indexed by
$`\lbrace1,\ldots,m\rbrace\times\lbrace1,2\rbrace`$. In type $`B_{2m+1}`$, with
$`m\geq1`$, the coordinate basis may be indexed by this product together
with a single additional index. The root set and canonical-form identities
are preserved under these changes of indices.

**Proof.** Choose the corresponding finite-set bijection and reindex the
same basis vectors. A bijection preserves distinctness, so the signed
single-vector and two-vector descriptions are unchanged. The canonical-form
identity is unchanged for the same reason. $`\square`$

**Corollary.** Every finite irreducible reduced crystallographic real root
system belongs to one of the following cases: all roots have the same
length; type $`B_{2m}`$ with the pair-indexed coordinates above; type
$`B_{2m+1}`$, with $`m\geq1`$, with the additional axis above; type
$`C_n`$, with $`n\geq3`$; type $`F_4`$; or type $`G_2`$.
In each coordinate case the original canonical form satisfies the stated
orthogonality and positivity identities.

**Proof.** Apply the classification theorem to a base of the original
root system. Types $`A,D,E`$ are simply laced, so all their roots have
equal lengths. Separate the even and odd ranks in type $`B`$, and apply
the coordinate recognition theorem in types $`B,C,F_4`$. The remaining
type is $`G_2`$. Validity of the classified type gives all rank bounds.
$`\square`$
