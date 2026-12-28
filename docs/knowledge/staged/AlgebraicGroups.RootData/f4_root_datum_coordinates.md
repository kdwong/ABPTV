---
id: root_data.f4_root_datum_coordinates
title: Classical coordinates of the integral F4 root datum
kind: proposition
status: staged
primary_topic: AlgebraicGroups.RootData
topics:
  - AlgebraicGroups.RootData
uses:
  - root_data.coordinate_root_datum_base_change
  - root_data.standard_coordinate_root_sets
lean:
  repository: langlands
  modules:
    - LanglandsLean.AlgebraicGroups.RootData.F4RootDatumCoordinates
  declarations:
    - Langlands.RootData.exists_rootSetF4_f4_coordinateBaseChange
verification: {}
---

# Classical coordinates of the integral F4 root datum

Let $`Q`$ be the integral root datum of type $`F_4`$ in fundamental-weight
coordinates, with the Bourbaki numbering, and let $`Q_{\mathbb R}`$ be its
entrywise real extension. Define the linear map

$$
F(v_1,v_2,v_3,v_4)=
(v_2-v_3,v_3-v_4,2v_4,v_1-v_2-v_3-v_4).
$$

**Proposition.** The map $`F`$ is invertible. If $`u_i`$ are the four
standard coordinate vectors and $`e_i=F(u_i)`$, the roots of
$`Q_{\mathbb R}`$ are exactly

$$
\lbrace\pm e_i\rbrace\cup\lbrace\pm e_i\pm e_j:i\ne j\rbrace
\cup\left\lbrace\tfrac12\sum_{i=1}^4\varepsilon_i e_i:
  \varepsilon_i\in\lbrace1,-1\rbrace\right\rbrace.
$$

**Proof.** The inverse of $`F`$ sends $`(a,b,c,d)`$ to

$$
(a+2b+\tfrac32c+d,\space a+b+\tfrac12c,\space b+\tfrac12c,\space\tfrac12c).
$$

Substitution proves the inverse identities. Applying this inverse to
each of the forty-eight roots in the original fundamental-weight table
gives precisely the displayed vectors. Each signed vector, each signed
pair, and each half-sum occurs in that table. These finite identities
are equalities of rational coordinates and remain equalities over the
real field. $`\square`$
