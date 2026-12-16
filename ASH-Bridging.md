# From the printed ASH inequality to the Artin mesh

The endpoint `normalized_artin_of_ash_local_fields` uses just the
standard-Hermitian, zero-flag, two-axis instance of (10.5), represented
by `Signed.AxisSourceOrders`. It retains each local gain in (10.2),
the full projective height, and the literal unordered form (10.4).
`SourceIndependentOrders.toAxis` checks the separate specialization
of the weighted rule when supplied on the chosen place list. The
main endpoint does not require one list to support arbitrary marked
rows. The menu may grow with the log-window length and is never used
to truncate the projective height.

The pinned source is [OpenAI math, Theorem 10.2](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Absolute-spectral-height-inequalities-on-the-projective-line-December-14-2026/build/main.tex#L16157-L16284).
This theorem is not in the [pinned upstream Lean coverage](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/docs/385.md).

| Source | Checked conversion |
| --- | --- |
| (10.1), (10.2), (10.5) | Two primitive Galois-fixed axes; all-line stability; zero flag weights; vanishing full height at the axes; weighted gain sum with the original normalization. |
| (5.2), (10.4) | Reciprocal integral kernel equals the mesh rectangle form exactly, with reflected order, unordered pairs, and the printed Euler–Mascheroni shift. |
| (6.18)–(6.19), Lemma 6.18(a) | The rank-two map into the local jet quotients splits by axis; so do its cokernel and its valuation length. Iterating the scalar one-layer rule gives the all-orders identity used by the signed proof. |
| (6.3), (6.17), Lemma 9.9 | The residue-component test gives the inertia coset with the high slot first; integrating the common p-bands against `du/u²` produces the exact window overlap. The finite sums reindex by actual prime powers and von Mangoldt, including ramified terms. |
| Hilbert different formula | From the per-place formula, Lean proves that the total different equals the sum of the inertia weights; the endpoint assumes neither that aggregate equality nor the aggregate contact identity. |
| Classical Artin inputs | Existing signed, character, analytic, pole-exclusion and induction proofs consume this weighted inequality, giving the same normalized Artin conclusion. |

## Remaining inputs

- Theorem 10.2 itself, restricted as above. The finite-support lemma
  reduces a sum once off-menu gain vanishing is given. Applying it to
  the actual ASH gain still requires establishing that support.
- The actual local-field construction: produce the ASH Witt/jet and
  residue data from a number field and identify the evaluated rank-two
  volume with the sum of these jet lengths. The source premises specify
  each slot, its component-dependent valuation, and the widths and
  coverage of the local atoms. They do not specify the final prime sum.
  The primitive scalar one-layer increment, the identification of the
  field different with the local Hilbert formula, and consistency of the
  retained ramification family across windows are external inputs.
- The actual Artin Euler log-derivative, classical meromorphic
  continuation, functional equation, and induction identities accepted
  in the original endpoint. Theorems in this project prove the
  holomorphy/zero-location implications, not these constructions.

The axiom audit does not list theorem arguments. Use it together with
this ledger, not as evidence that the input realizations have been proved.
