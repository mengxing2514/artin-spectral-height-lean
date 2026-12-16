# What this Lean verification covers

The endpoint `ASHBand.normalized_artin_from_canonical_det_product` in
`ArtinSpectralHeight/ASHCanonicalEulerArtin.lean` combines the number-field,
local cyclic length, and determinant Euler product bridges. It concerns a totally imaginary
finite Galois extension of ℚ at the spectral-height stage; the final
`ArtinConclusion` uses meromorphic representatives of the induced
Artin functions. This is an implication with explicit inputs, not a
claim that all of Artin theory has been developed inside Lean.

The [Witt and volume supplement](Witt-Volume-Audit.md) records which of the
local-input conversions below have since been checked.

## Verified from concrete objects

- Actual prime ideals over a rational prime in the ring of integers,
  the quotient residue rings, their decomposition action, and the
  arithmetic Frobenius lift reducing to the `p`-power map. Inertia
  is the kernel of that reduction. The packet assigns the genuine place
  weight `e_v f_v / [E:ℚ]`; the sum is one. These are not freely
  chosen group-theoretic coefficients.
- The actual nonarchimedean norms normalized by `|p|_v = 1/p`,
  projective height with all finite places, and complex conjugation at
  the embeddings. The retained place weights agree with the ones in the
  residue packets. Rescaling invariance follows from the product formula.
- The lower ramification filtration is built from congruences modulo powers
  of the actual prime ideal, and its eventual triviality is proved by
  Krull intersection. The finite support menu is built from primes dividing the discriminant
  and primes meeting the window. Off the discriminant inertia is trivial.
  Lean constructs the common frequency refinement, checks its measures,
  and removes the window-dependent padding from the ramification sums.
  It also proves that an omitted unramified band above the window has
  zero contribution in the jet model.
- The logarithmic Euler germ gives, by differentiation in `Re s > 1`,
  the exact Dirichlet sum, initial analyticity, and nonvanishing:
  none is a separate input. Lean diagonalizes finite-order local
  operators and derives the logarithmic germ from their determinant
  product and power traces. The actual inertia-fixed Frobenius operator
  supplies both the determinant and the packet trace; the trace is
  independent of the choice of place and lift. Finite-group coinduction is also verified
  to preserve the absence of invariant vectors.
- The one-layer scalar jet obstruction is not a formal axiom. It is
  isomorphic to the first-jet cyclic quotient cut out by evaluation of
  the product of the other parameters. The link from this quotient to
  the valuation uses the cited cyclic length law; it is not a
  determinant estimate or an assumed output inequality.

## External inputs, not proved by this repository

1. [ASH Theorem 10.2](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Absolute-spectral-height-inequalities-on-the-projective-line-December-14-2026/build/main.tex#L16157-L16284),
   specialized to the two coordinate lines with zero flag weights and
   the standard Hermitian metric.
2. The source identification still needed to apply that theorem to this
   model: the actual tensor Witt ring and its Fontaine evaluations,
   existence of the required regular jet parameters, their nonzero
   pairwise evaluations and precise discounted valuations, and the
   comparison of ASH's integrated rank-two volume with these cokernels.
   Exact additivity of valuation length and the first-jet cyclic
   quotient valuation are the local content theorems of ASH §6.2.
   The ideal-power filtration must be compared with valuation congruences
   in the completion; the local different uses Hilbert's different
   formula and the usual local degree identification. These are
   not assertions about the final Frobenius sum.
3. The defining determinant Euler product identity for the supplied
   functions, and classical analytic continuation and functional equation for Artin
   functions, their completion factors and Artin induction identity;
   see [Horawa's L-functions notes](https://people.maths.ox.ac.uk/horawa/L-functions.pdf),
   §5. The Lean endpoint proves the implication to holomorphy and to the
   zero-location claim for the completed function, not these classical
   source theorems or their identification for every actual Artin function.

A standard-axioms-only printout rules out hidden `sorry` or project
axioms, but does not discharge explicitly named theorem arguments.
