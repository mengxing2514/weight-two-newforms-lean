import NewformComparison.Charge
import NewformComparison.Divisor

/-!
# The local comparison at a fixed duration

This combines the graded model bound with the charge computation.
The objects on the two sides, and the lattices upstairs and downstairs,
can all be different. The hypotheses record individual charges before
projection and the convergences of the projected specializations. There
is no hypothesis comparing the intersection lengths on the two tapes.
-/

open Filter Topology Finset
open scoped BigOperators
open NewformComparison.Grading NewformComparison.Charge

namespace NewformComparison.Local

variable {M : Type*} [Lattice M] [BoundedOrder M]

/-- The total of the model upper bounds over all age grades is at
most the length of the reduction of the known common cut. -/
def GradedBound (m : Length M) (w : Window M) : Prop :=
  ∃ k : ℕ, ∃ F : Flag M k,
    (∑ i in range k, width m F i (grade F i w.U ⊓ grade F i w.V)) ≤ m.val w.K

/-- The model identification follows from the graded bound on the
entire previous join, including the case of a nonzero pencil base. -/
theorem graded_intersection (m : Length M) (hm : StrictMono m.val)
    (w : Window M) (h : GradedBound m w) : w.U ⊓ w.V = w.K := by
  obtain ⟨_, F, h⟩ := h
  exact (independent_mod_base m F hm _ _ _
    (w.base.trans inf_le_left) (w.base.trans inf_le_right) h).1

/-- When one family of initial diagrams is used, eventual estimates
for an arbitrary fixed finite list hold at one index of that family.
The common filter is essential. -/
theorem finite_request {ι α : Type*} {l : Filter α} [NeBot l] {I : Set ι}
    (fin : I.Finite) (p : ι → α → Prop)
    (eventually : ∀ i ∈ I, ∀ᶠ x in l, p i x) :
    ∃ x, ∀ i ∈ I, p i x :=
  ((Filter.eventually_all_finite fin).mpr eventually).exists

end NewformComparison.Local
