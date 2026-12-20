# Local comparisons and threshold identities for weight two newforms

Wenxuan Chen · [ORCID](https://orcid.org/0009-0007-1108-7147) · [Hexagon 2612.04936v1](https://hexagonmath.org/abs/2612.04936v1) · [Verification runs](https://github.com/mengxing2514/weight-two-newforms-lean/actions/workflows/verify.yml) · [Citation](CITATION.cff) · [MITNC-1.0](LICENSE)

This Lean project checks selected algebraic arguments in Appendices A, D and E of *The Generalized Riemann Hypothesis for Weight Two Newforms, Their Symmetric Powers and Rankin–Selberg Convolutions*. The construction of the geometric data, the analytic argument and Theorem 1.1 remain paper proofs.

## Appendix G and the Lean statements

Use `import NewformComparison`. The names below are relative to that namespace. [Statements.lean](Statements.lean) prints the hypotheses and conclusions.

| Paper | Lean results | What the proofs establish |
| --- | --- | --- |
| Appendix D, residual sections | [`Divisor.divisor_and_jets_on_thickenings`](NewformComparison/Divisor.lean#L202) | Two invertible residue minors of $M$ and $JM$ give the dual independence statements over any quotient of the local ring. |
| Appendix D, filtered intersections | [`Fibre.graded_bound_of_minors`](NewformComparison/Fibre.lean#L53), [`Grading.pencil_grading`](NewformComparison/Grading.lean#L122) | Given the coordinate maps and their detection property, the minors yield the graded bound. Equality on the grades passes to the prefixes of a flag. |
| Appendix A, local comparison | [`Charge.excess_le`](NewformComparison/Charge.lean#L85), [`Local.graded_intersection`](NewformComparison/Local.lean#L30), [`Saturation.from_finite_charges`](NewformComparison/Saturation.lean#L197) | The prefix estimate and the model bound give exact intersection on a fixed interval, assuming the finite comparisons, convergence in rank distance, prefix identifications and exhaustion of the support. |
| Appendix E, thresholds | [`eliminate_age`](NewformComparison/Thresholds.lean#L46), [`recover_phase`](NewformComparison/Thresholds.lean#L91), [`window_age_bound`](NewformComparison/Thresholds.lean#L216), [`correction_by_prefixes`](NewformComparison/Thresholds.lean#L245) in `Thresholds` | Interpolation at $g+1$ distinct nodes, positive weights, the age error bound and the finite prefix correction. |

### How to read the two comparison hypotheses

The geometry must supply specific witnesses. If those witnesses are left free, `Fibre.Coordinates U V K` is equivalent to $U\cap V\subseteq K$. Indeed, use one by one identity matrices over the field of two elements and send $W$ to zero for $W\subseteq V$ and to the full line otherwise. The detection condition on subobjects of $U$ then follows from the inclusion. Similarly, the existential graded bound under strict monotonicity and a known common base is equivalent to the model intersection identity, by using a flag with one step.

In `Saturation.Compared` the ambient lattices may vary with each finite test. If the approximations are also freely chosen, equality of the limiting charge differences suffices to build such comparisons. One can take constant approximations and add a summand for the baseline charge. Constructing the prescribed simultaneous tests in one arithmetic system is part of the paper argument. The Lean result then gives the implication for the supplied data.

## Reproduce the checks

Install [Elan](https://leanprover-community.github.io/install/) and Git. The [toolchain](lean-toolchain) fixes Lean 4.6.0. The [Lake project](lakefile.lean) and [manifest](lake-manifest.json) fix [Mathlib v4.6.0](https://github.com/leanprover-community/mathlib4/tree/7ca43cbd6aa34058a1afad8e47190af3ec1f9bdb) and all transitive dependencies.

```sh
lake exe cache get
lake build
lake env lean Statements.lean
lake env lean Audit.lean
```

The cache step is optional. [Statements.lean](Statements.lean) prints the types of selected definitions and results. [Audit.lean](Audit.lean) checks the axiom dependencies of the 56 public theorems in seven modules. In the [reference report](axiom-report.txt), two use no axioms and the other 54 use only `propext`, `Classical.choice` and `Quot.sound`. The explicit mathematical inputs are part of the theorem types.

The [verification workflow](.github/workflows/verify.yml) builds the project, prints the statements and compares all 56 axiom checks with the reference report.

## Citation and license

Please cite [the project](CITATION.cff) and identify the commit you used. The original proofs, documentation and project files are available under the [MIT + NO CLAUDE License (MITNC-1.0)](LICENSE). Section 2 excludes Anthropic and the other parties it defines. Lean, Mathlib and the other dependencies retain their own licenses.

OpenAI Codex assisted with the mathematical arguments, the formalization and the verification.
