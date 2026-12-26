---
id: unitary_shimura.connected_abelian_cover
title: Central double covers of connected abelian groups
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.covering_subgroups
- unitary_shimura.central_double_cover_definition
lean:
  repository: langlands
  modules:
    - LanglandsLean.RepresentationTheory.RealCoveringGroups.ConnectedAbelianCover
  declarations:
    - Langlands.RealCoveringGroups.commute_of_preconnected_base
    - Langlands.RealCoveringGroups.commute_preimage_of_preconnected
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
---

# Central double covers of connected abelian groups

Let $`p:E\to G`$ be a central double cover of groups with kernel
$`\lbrace1,z\rbrace`$. Give $`G`$ a topology and assume that it is connected
and abelian. Assume that $`E`$ is a Hausdorff topological group and
that $`p`$ is a covering map. No connectedness assumption is imposed
on $`E`$.

**Proposition.** The group $`E`$ is abelian. Consequently, for a central
double cover of a topological group, the inverse image of any connected
abelian subgroup is abelian, whether or not that inverse image is connected.

**Proof.** Fix $`y\in E`$. Since $`G`$ is abelian, the commutator
$`[t,y]`$ lies in $`\ker p`$ for every $`t\in E`$. Two lifts of the
same base element differ by the central element $`z`$, so they have the
same commutator with $`y`$. The continuous map
$`t\mapsto[t,y]`$ therefore descends to a map
$`f:G\to\ker p`$. A surjective covering map is a quotient map, so
$`f`$ is continuous. The finite kernel, as a subspace of the Hausdorff
space $`E`$, is discrete. Connectedness of $`G`$ makes $`f`$ constant.
Its value at the identity is the identity, since every lift of the identity
is central. Thus $`[t,y]=1`$ for every $`t,y\in E`$.
For the subgroup assertion, restrict the original cover using its actual
inverse-image subgroup and restricted projection, and apply the proposition.
$`\square`$

**Scope.** Connectedness belongs to the base subgroup, not its covering
inverse image. In particular, this result applies to the connected abelian
coordinate-rotation subgroup of the real symplectic matrix group.

