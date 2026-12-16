# Artin holomorphy from a spectral height inequality: Lean proof

The goal is to check the argument of the adjacent paper, not to import an Artin
holomorphy theorem proved by a different route. In particular, the ASH input
has nonnegative **integer** orders. The signed real inequality, the triangular
window bound and the Laplace criterion are downstream, not axioms.

The formalization uses normalized meromorphic representatives and works with
explicit classical Artin inputs, not a new formalization of the whole theory
of number fields and Artin L-functions. Consult [Audit.md](Audit.md) for each
interface. Analyticity of the normalized representative means that there is
no pole of the meromorphic function; values arbitrarily assigned at removable
points of another representative are not part of the conclusion. The zero
location assertion refers to the **completed** function.

The main entry point is ArtinSpectralHeight.normalized_artin_of_spectral_height.
It builds nonnegative Frobenius packets from cosets, uses the actual
von Mangoldt factor and the same sequence in the Euler identity, and exposes
the unsigned mesh height inequality and paper-to-data arithmetic realization as inputs. The reciprocal matrices and two coordinate rows are constructed within Lean.


The source-format entry point is
`ArtinSpectralHeight.normalized_artin_of_ash_local_fields`. It starts at the
per-place inequality of ASH Theorem 10.2 specialized to the zero-flag, two
coordinate lines. See [ASH-Bridging.md](ASH-Bridging.md) for the new checked
bridges and the exact local arithmetic still passed as input.
The strongest number-field entry is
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
