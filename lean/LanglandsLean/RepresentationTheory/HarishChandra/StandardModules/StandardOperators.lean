import LanglandsLean.RepresentationTheory.HarishChandra.StandardModules.AffineStandardModules
import LanglandsLean.RepresentationTheory.HarishChandra.IntertwiningOperators.AlgebraicFactorization
import LanglandsLean.RepresentationTheory.HarishChandra.StandardModules.AlgebraicStandardModules
import LanglandsLean.RepresentationTheory.HarishChandra.BruhatDecomposition.BruhatInduction
import LanglandsLean.RepresentationTheory.HarishChandra.StandardModules.CartanStandardModules
import LanglandsLean.RepresentationTheory.HarishChandra.StandardModules.CentralStandardModules
import LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.CentralWeylFromInvolution
import LanglandsLean.RepresentationTheory.HarishChandra.RealForms.ComplexifiedRealDirections
import LanglandsLean.RepresentationTheory.HarishChandra.IntertwiningOperators.EigenformProducts
import LanglandsLean.RepresentationTheory.HarishChandra.IntertwiningOperators.FactorizationByWalls
import LanglandsLean.RepresentationTheory.HarishChandra.StandardModules.FiniteStandardModules
import LanglandsLean.RepresentationTheory.HarishChandra.Integrals.GalleryIntegral
import LanglandsLean.RepresentationTheory.HarishChandra.StandardModules.HermitianStandardQuotient
import LanglandsLean.RepresentationTheory.HarishChandra.Integrals.IntegrationMeasures
import LanglandsLean.RepresentationTheory.HarishChandra.IntertwiningOperators.LongFactorization
import LanglandsLean.RepresentationTheory.HarishChandra.IntertwiningOperators.MeromorphicFactorization
import LanglandsLean.RepresentationTheory.HarishChandra.StandardModules.MinimalStandardModules
import LanglandsLean.RepresentationTheory.HarishChandra.Integrals.OppositeIntegral
import LanglandsLean.RepresentationTheory.HarishChandra.StandardModules.PositiveStandardModule
import LanglandsLean.RepresentationTheory.HarishChandra.IntertwiningOperators.ProductImage
import LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.RationalStrings
import LanglandsLean.RepresentationTheory.HarishChandra.IntertwiningOperators.RealReductiveFactorization
import LanglandsLean.RepresentationTheory.HarishChandra.IntertwiningOperators.RealWeylFactorization
import LanglandsLean.RepresentationTheory.HarishChandra.IntertwiningOperators.ReductiveLongOperator
import LanglandsLean.RepresentationTheory.HarishChandra.RootSystems.RootPresentation
import LanglandsLean.RepresentationTheory.HarishChandra.StandardModules.StandardLineImage
import LanglandsLean.RepresentationTheory.HarishChandra.StandardModules.StandardSpaceImage
import LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.StandardWeyl
import LanglandsLean.RepresentationTheory.HarishChandra.StandardModules.TemperedStandardModules
import LanglandsLean.RepresentationTheory.HarishChandra.Parabolics.WallCharacterInvariance
import LanglandsLean.RepresentationTheory.HarishChandra.Normalization.WallNormalization
import LanglandsLean.RepresentationTheory.HarishChandra.WeylGroups.WeylFromInvolution

/-! # Standard intertwining operators

For a real reductive pair, `StandardIntegral.real_reductive_factorization`
combines the irreducible image theorem and all length-additive Weyl
products on the original inductions. It permits an arbitrary split
central character. The corresponding result before adjoining a split
central summand is `StandardIntegral.real_weyl_factorization`.

Both use one Cartan presentation, a compact real form with the given
real compact Levi as stabilizer, and a real structure and Cartan
involution as in `StandardIntegral.real_standard_system`. The grading
can be chosen anywhere in the prescribed relatively open face. The
opposite presentation, half traces, intermediate parabolics and wall
Levis are constructed. Every nonzero long map can be prescribed
simultaneously in all admissible products, with the canonical
identification required for the empty product.

For an irreducible unitarizable Harish-Chandra module satisfying the
ordinary tempered exponent inequalities, `StandardIntegral.standard_long_operator`
proves that the opposite Hom space is one-dimensional. Every nonzero
element identifies the unique irreducible quotient with the socle of
the opposite induction. The hypotheses specify the real Cartan,
Iwasawa and parabolic decompositions, and strict positivity outside
the Levi. No system of operators is assumed.

For the relative chambers of a fixed Levi,
`StandardIntegral.tempered_standard_system` constructs a simultaneous
rational normalization on the compact picture, including the
identification of each adjacent factor by induction in stages.
`StandardIntegral.algebraic_weyl_factorization` gives the exact product
on the normalized algebraic inductions for every length-additive
factorization with admissible partial products.
`StandardIntegral.factorization_by_walls` constructs such a factorization
of the long operator in conjugated realizations. It also treats arbitrary
nonzero regular choices of its factors. At reducibility points the
regularity condition concerns the family, and the individual induced
modules may be reducible.

Adjoining a split central summand gives `StandardIntegral.reductive_long_operator`
and `StandardIntegral.reductive_weyl_factorization` for arbitrary characters
on that summand. The two-sided multiplicity statement is
`HarishChandra.long_occurrences`, applied to the monoformness of the
opposite induction and vanishing on the proper submodules of the source.

For arbitrary nonzero regular choices the scalar correction is given by
`HarishChandra.IsStandardSystem.weak_system`, using limits
against the finite dual of the inducing module. The real compact form
is supplied for a complexified pair by `ComplexifiedPair.analyticForm`.

Under the additional Weyl symmetry of the inducing data,
`StandardIntegral.hermitian_standard_quotient` gives the invariant Hermitian
form on the irreducible head and the semidefiniteness criterion for
unitarizability. The change of parameter on the same parabolic is the
negative conjugate.

The compact and split projections are constructed by
`CartanChamber.minimal_expansion`. The complete restricted coordinates
can be obtained from the two systems of real restricted weight spaces
by `CartanChamber.restricted_iwasawa_of_roots`.

The root-theoretic assertions are `weyl_length_iff`, `weyl_gallery`
and `weyl_longest_at_end`. The case of induction from the entire group
is treated separately. Other formulations below allow one to use
ordinary parabolic coinvariants, a Bruhat filtration and the Casselman
pairing, or scalar integrals in a given real realization.
-/
