# Artin holomorphy from a spectral height inequality: Lean proof

The main theorem is
[`ArtinSpectralHeight.ASHBand.normalized_artin_from_literal_axis_volume`](ArtinSpectralHeight/ASHFontaineArtin.lean#L83).
Under the explicit hypotheses below, Lean proves that the Artin function and
its completion admit entire continuations, and that every zero of the
completed function has real part $1/2$.

The proof starts from the two coordinate lines in the independent orders
inequality (ASH, Theorem 10.2). It converts the original frequency integral
of the cokernel length to a finite sum, derives a signed inequality from
nonnegative integer orders, and bounds a triangular sum over prime powers.
A Laplace transform argument then excludes poles.

## Scope and assumptions

[Witt-Volume-Audit.md](Witt-Volume-Audit.md) describes the local inputs.
The main theorem takes evaluation data, including the kernel identity,
and assumes the pairwise contact values and valuation length laws.
[A separate lemma](ArtinSpectralHeight/ASHTiltDivisibility.lean#L43) derives
the kernel identity under valuation and completeness hypotheses. Constructing
the actual Witt rings and Fontaine maps and verifying these hypotheses
for them remain external.

[Number-Field-Audit.md](Number-Field-Audit.md) lists the arithmetic and
classical Artin inputs, including the determinant Euler product identity,
meromorphic continuation, functional equation and induction formulas.
The specialized ASH inequality itself is an external theorem.

The conclusion uses normalized meromorphic representatives. They agree with
the original functions at every point where those functions are analytic.
See [Audit.md](Audit.md) for the precise assumptions of the intermediate results.

## Intermediate results

The abstract entry point is `ArtinSpectralHeight.normalized_artin_of_spectral_height`.
It constructs the two coordinate rows and the reciprocal matrices. The
spectral estimate and the Euler identity use the same coefficients, built
from Frobenius cosets and the von Mangoldt function.

The source-format entry point is
`ArtinSpectralHeight.normalized_artin_of_ash_local_fields`. It starts at the
per-place inequality of ASH Theorem 10.2 specialized to the zero-flag, two
coordinate lines. See [ASH-Bridging.md](ASH-Bridging.md) for the new checked
bridges and the exact local arithmetic still passed as input.

The main theorem uses the number field result
`ArtinSpectralHeight.ASHBand.normalized_artin_from_canonical_det_product`.
It constructs the arithmetic places, Frobenius packets, lower filtration,
mesh, and projective height, and proves the scalar jet pivot from cyclic
valuation length. See [Number-Field-Audit.md](Number-Field-Audit.md) for
the precise verification boundary and external inputs.

## Reproduction

With [elan](https://github.com/leanprover/elan) installed, from this directory:

```sh
lake exe cache get
lake build
lake env lean ArtinSpectralHeight/AuditAxioms.lean
```

The toolchain is Lean 4.35.0 and all dependencies are pinned. No `lake update`
is needed for a reproducibility rerun. The axiom reporting target supplements
the audit of theorem hypotheses: ordinary proof inputs passed as arguments
are not reported as Lean axioms.

The exact gamma-integral constants and the paper's ancillary corollaries are
outside the core check. In particular, the arithmetic part only needs a bound
affine in window length with constants allowed to depend on the frequency.
