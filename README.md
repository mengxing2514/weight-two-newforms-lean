# Local comparisons and threshold identities for weight two newforms

Wenxuan Chen · [ORCID 0009-0007-1108-7147](https://orcid.org/0009-0007-1108-7147)

This Lean project checks selected algebraic arguments in Appendices A, D and E of *The Generalized Riemann Hypothesis for Weight Two Newforms, Their Symmetric Powers and Rankin–Selberg Convolutions*. The construction of the geometric data, the analytic argument and Theorem 1.1 remain paper proofs.

## Results and inputs

* [Divisor](NewformComparison/Divisor.lean#L202) starts from two invertible residue minors of $M$ and $JM$ over a local ring. It proves the dual independence statements after passage to any quotient ring.
* [Grading](NewformComparison/Grading.lean#L122) transfers intersection identities on the grades of a flag to its prefixes. [Fibre](NewformComparison/Fibre.lean#L53) supplies a bound when each grade has coordinates with the required inclusions, minors and zero detection.
* [Charge](NewformComparison/Charge.lean) and [Local](NewformComparison/Local.lean) give a prefix error estimate and the model comparison. [Saturation](NewformComparison/Saturation.lean#L197) transfers the comparison to a fixed short interval using finite tests, convergence in rank distance, prefix identifications and exhaustion of the support.
* [Thresholds](NewformComparison/Thresholds.lean#L46) proves a signed interpolation identity for $g+1$ distinct nodes. The proof also covers the choice of nonnegative weights, control of the age error and the finite prefix correction.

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

OpenAI Codex assisted with the mathematical arguments, the formalization and the verification.
