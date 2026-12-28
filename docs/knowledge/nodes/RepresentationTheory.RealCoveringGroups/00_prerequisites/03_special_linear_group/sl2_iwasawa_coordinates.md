---
id: unitary_shimura.sl2_iwasawa_coordinates
title: Continuous Iwasawa coordinates for the real special linear group
kind: theorem
status: proved
primary_topic: RepresentationTheory.RealCoveringGroups
topics:
- RepresentationTheory.RealCoveringGroups
uses:
- unitary_shimura.rank_one_rotation_lift
source:
  spans:
  - artifact: abptv-unitary-shimura-2007
    locator: Rank-one source maps following (4.3), p. 710, and source rotations following (4.7), p. 711
generality:
  reviewed: true
  prompt: Is the decomposition proved on the actual special linear matrix group, with continuous explicit coordinates and
    no alternate group carrier?
  verdict: The statement concerns the existing real special linear group. It is a standard Iwasawa decomposition used to justify
    the source-cover period, not a separately numbered ABPTV theorem.
verification:
  statement: accepted
  proof: accepted
  alignment: aligned
lean:
  repository: langlands
  modules:
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.Sl2IwasawaCoordinates
  - LanglandsLean.RepresentationTheory.RealCoveringGroups.RankOneCoverConstruction
  declarations:
  - Langlands.RealCoveringGroups.sl2CircleRotation
  - Langlands.RealCoveringGroups.sl2Diagonal
  - Langlands.RealCoveringGroups.sl2Unipotent
  - Langlands.RealCoveringGroups.sl2CircleRotation_exp
  - Langlands.RealCoveringGroups.sl2CircleRotation_one
  - Langlands.RealCoveringGroups.sl2Diagonal_zero
  - Langlands.RealCoveringGroups.sl2Unipotent_zero
  - Langlands.RealCoveringGroups.continuous_sl2CircleRotation
  - Langlands.RealCoveringGroups.continuous_sl2Diagonal
  - Langlands.RealCoveringGroups.continuous_sl2Unipotent
  - Langlands.RealCoveringGroups.sl2IwasawaRadius
  - Langlands.RealCoveringGroups.sl2IwasawaRadius_pos
  - Langlands.RealCoveringGroups.sl2IwasawaAngle
  - Langlands.RealCoveringGroups.sl2IwasawaLogRadius
  - Langlands.RealCoveringGroups.sl2IwasawaUnipotentParameter
  - Langlands.RealCoveringGroups.continuous_sl2IwasawaRadius
  - Langlands.RealCoveringGroups.continuous_sl2IwasawaAngle
  - Langlands.RealCoveringGroups.continuous_sl2IwasawaLogRadius
  - Langlands.RealCoveringGroups.continuous_sl2IwasawaUnipotentParameter
  - Langlands.RealCoveringGroups.sl2IwasawaRadius_one
  - Langlands.RealCoveringGroups.sl2IwasawaAngle_one
  - Langlands.RealCoveringGroups.sl2IwasawaLogRadius_one
  - Langlands.RealCoveringGroups.sl2IwasawaUnipotentParameter_one
  - Langlands.RealCoveringGroups.sl2_iwasawa_decomposition
  - Langlands.RealCoveringGroups.sl2IwasawaSynthesis
  - Langlands.RealCoveringGroups.sl2IwasawaAngle_synthesis
  - Langlands.RealCoveringGroups.sl2IwasawaRadius_synthesis
  - Langlands.RealCoveringGroups.sl2IwasawaUnipotentParameter_synthesis
  - Langlands.RealCoveringGroups.sl2IwasawaLogRadius_synthesis
  - Langlands.RealCoveringGroups.sl2IwasawaHomeomorph
---
# Continuous Iwasawa coordinates for the real special linear group

**Source in ABPTV.** [ABPTV](https://doi.org/10.1090/S0894-0347-06-00530-3), Rank-one source maps following (4.3), p. 710, and source rotations following (4.7), p. 711. The explicit Iwasawa coordinates are auxiliary standard Lie-group background for constructing and studying the source cover. These coordinate formulas are not a separately stated result of ABPTV.

For $`z\in S^1=\lbrace w\in\mathbb C:|w|=1\rbrace`$ and $`t,x\in\mathbb R`$, put

$$
R(z)=\begin{pmatrix}\mathrm{Re}z&\mathrm{Im}z\\-\mathrm{Im}z&\mathrm{Re}z\end{pmatrix},\qquad
A(t)=\begin{pmatrix}e^t&0\\0&e^{-t}\end{pmatrix},\qquad
N(x)=\begin{pmatrix}1&x\\0&1\end{pmatrix}.
$$

These are elements of the existing group $`\mathrm{SL}_2(\mathbb R)`$, with its matrix topology.

**Theorem.** Let

$$
g=\left(\begin{smallmatrix}a&b\\ c&d\end{smallmatrix}\right)\in\mathrm{SL}_2(\mathbb R).
$$

Define

$$
r=\sqrt{a^2+c^2},\qquad
z=\frac a r-i\frac c r,\qquad
t=\log r,\qquad
x=\frac{ab+cd}{a^2+c^2}.
$$

Then $`r>0`$, $`z\in S^1`$, and $`g=R(z)A(t)N(x)`$. The functions $`g\mapsto z`$, $`g\mapsto t`$, and $`g\mapsto x`$, and the three displayed matrix functions, are continuous. At $`g=I`$ the coordinates are $`z=1`$, $`t=0`$, and $`x=0`$. Moreover, the map $`g\mapsto(z,t,x)`$ is a homeomorphism from $`\mathrm{SL}_2(\mathbb R)`$ to $`S^1\times\mathbb R^2`$, with inverse $`(z,t,x)\mapsto R(z)A(t)N(x)`$.

**Proof.** The determinant equation $`ad-bc=1`$ implies that the first column is nonzero, so $`r>0`$. The equation $`r^2=a^2+c^2`$ gives $`|z|=1`$. Matrix multiplication, the determinant equation, and $`e^{\log r}=r`$ give the asserted factorization. Each coordinate is a composition of continuous functions with a denominator that is everywhere nonzero. The identity coordinates follow by substitution. Conversely, the first-column radius of $`R(z)A(t)N(x)`$ is $`e^t`$, its circle coordinate is $`z`$, and its unipotent coordinate is $`x`$, as direct matrix multiplication shows. Thus the two continuous maps are inverse to one another. $`\square`$
