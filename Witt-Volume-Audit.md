# Witt jets: what is checked and what is imported

This supplement concerns the two axial rows, identity basis, zero shifts
and compact supported orders used by the Artin argument. It does not
verify ASH's capacity theorem for arbitrary bases or energy profiles.

## Kernel and valuation

- `ASHAdicKernel` proves the selected-component kernel is principal
  from the reduction to the tilt. It implements the actual lifting
  argument of ASH §6.2: subtract a multiple of the candidate generator,
  divide the remainder by the uniformizer, and sum the coefficients
  using completeness and separatedness. A separate theorem extends
  the generator by units on all other components.
- `ASHFontaineEvaluation` derives primeness, non-divisibility at distinct
  slots, the first-jet algebra isomorphism, and the induced isomorphism
  of cyclic quotients. The scalar action on the target valuation ring
  is **slot-dependent**. In the source this action is through
  the twisted evaluation `θ ∘ φ^s`, and the value in that slot's
  units is `p^(-s) ν`. The conversion does not identify the actions
  for two different shifts.
- `ASHFontaineArtin` forwards these more primitive inputs through the
  checked scalar pivot and Euler product argument. The endpoint
  `normalized_artin_from_literal_axis_volume` takes the source inequality
  on the original-frequency integral and rewrites it on the two axes.

## Local volume

`ASHLiteralVolume` starts with the map reading the marked coordinate
modulo the indicated ideal power. It proves that integrating the
length of its cokernel over the multiplicative base band with density
`du/u²` gives the exact finite mesh sum. The original-frequency orders
are selected at the points `p^s u`. Zero order and unit padding are
compared by linear equivalences of cokernels, not by an assumed
equality of lengths. For fixed aligned generators, the mesh input
itself can be constructed by padding those generators.

## Still external

- Constructing the concrete tensor Witt ring and its component charts,
  the twisted Fontaine maps and Teichmüller lifts, and supplying the
  hypotheses of the kernel proof (especially adic completeness and
  separatedness, regularity, and the twisted Teichmüller valuation law).
  `ASHTiltDivisibility` derives the required tilt divisibility from
  this valuation law and divisibility in the valuation ring.
  The checked kernel lemma does not construct the charts for all
  places by itself.
- Admissibility and exact additivity of valuation content, and the
  identification and normalization of the cyclic content in the
  actual coefficient rings; see ASH §6.2, Lemma 6.9 and (6.4).
  The pairwise evaluated contact values are still input to the local
  valuation transport; the two-axis volume comparison is not.
- The original ASH inequality, application of the source hypotheses
  to the concrete local data, the completion/ramification comparison
  and Hilbert different formula, and the classical Artin
  continuation, functional equation and induction.

Sources: [ASH §6.2, slot evaluations and content](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Absolute-spectral-height-inequalities-on-the-projective-line-December-14-2026/build/main.tex#L6055-L6340);
[ASH (6.18)–(6.19), local volume](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Absolute-spectral-height-inequalities-on-the-projective-line-December-14-2026/build/main.tex#L7665-L7693);
[Bhatt–Morrow–Scholze, Integral p-adic Hodge theory](https://pmihes.centre-mersenne.org/articles/10.1007/s10240-019-00102-z/);
[Boucksom–Eriksson, valuation content](https://arxiv.org/abs/1805.01016v3).
