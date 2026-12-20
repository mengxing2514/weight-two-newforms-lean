import Mathlib.Algebra.BigOperators.Order
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.FiniteDimensional
import Mathlib.Tactic.Linarith

/-!
# Comparing two filtered cuts

We work in the subobject lattice.  An object of the quotient by the
previous step is represented by its inverse image in the ambient object.
All length statements use a monotone valuation.  Strict monotonicity is
needed only to turn equality of lengths along an inclusion into equality
of subobjects.  No splitting common to the two cuts is assumed.
-/

namespace NewformComparison.Grading

open Finset
open scoped BigOperators

variable {L : Type*} [Lattice L] [BoundedOrder L]

/-- A finite length function, allowing a normalization by a positive scalar. -/
structure Length (L : Type*) [Lattice L] [BoundedOrder L] where
  val : L → ℝ
  zero : val ⊥ = 0
  mono : Monotone val
  add : ∀ X Y, val (X ⊔ Y) + val (X ⊓ Y) = val X + val Y

/-- We use just the first `n + 1` entries, including both endpoints. -/
structure Flag (L : Type*) [Lattice L] [BoundedOrder L] (n : ℕ) where
  cut : ℕ → L
  first : cut 0 = ⊥
  last : cut n = ⊤
  step : ∀ i, i < n → cut i ≤ cut (i + 1)

variable {n : ℕ} (d : Length L) (F : Flag L n)

/-- The inverse image of the grade of `X` in `F (i+1) / F i`. -/
def grade (i : ℕ) (X : L) : L :=
  (X ⊓ F.cut (i + 1)) ⊔ F.cut i

/-- Length in the quotient by the preceding step. -/
def width (i : ℕ) (Z : L) : ℝ := d.val Z - d.val (F.cut i)

theorem grade_mono (i : ℕ) : Monotone (grade F i) := by
  intro X Y h
  exact sup_le_sup (inf_le_inf h le_rfl) le_rfl

theorem grade_inf_le (i : ℕ) (U V : L) :
    grade F i (U ⊓ V) ≤ grade F i U ⊓ grade F i V :=
  le_inf (grade_mono F i inf_le_left) (grade_mono F i inf_le_right)

theorem width_grade (X : L) (i : ℕ) (hi : i < n) :
    width d F i (grade F i X) =
      d.val (X ⊓ F.cut (i+1)) - d.val (X ⊓ F.cut i) := by
  have e := d.add (X ⊓ F.cut (i+1)) (F.cut i)
  rw [inf_assoc, inf_eq_right.mpr (F.step i hi)] at e
  unfold width grade
  linarith

theorem sum_width_grade (X : L) :
    (∑ i in range n, width d F i (grade F i X)) = d.val X := by
  calc
    _ = ∑ i in range n, (d.val (X ⊓ F.cut (i+1)) - d.val (X ⊓ F.cut i)) :=
      sum_congr rfl (fun i hi => width_grade d F X i (mem_range.mp hi))
    _ = d.val (X ⊓ F.cut n) - d.val (X ⊓ F.cut 0) :=
      sum_range_sub (fun i => d.val (X ⊓ F.cut i)) n
    _ = d.val X := by rw [F.first, F.last, inf_top_eq, inf_bot_eq, d.zero, sub_zero]

/-- Bound the quotient length by the intersection of the two images. -/
theorem width_grade_inf_le (U V : L) (i : ℕ) :
    width d F i (grade F i (U ⊓ V)) ≤
      width d F i (grade F i U ⊓ grade F i V) :=
  sub_le_sub_right (d.mono (grade_inf_le F i U V)) _

theorem total_intersection_le (U V : L) :
    d.val (U ⊓ V) ≤ ∑ i in range n, width d F i (grade F i U ⊓ grade F i V) :=
  (sum_width_grade d F (U ⊓ V)).symm.le.trans
    (sum_le_sum fun i _ => width_grade_inf_le d F U V i)

/-- If the generic lower bound reaches the sum of the computed graded
intersection lengths, the total and every individual bound are sharp. -/
theorem sharp_intersection (U V : L) (b : ℝ) (hlo : b ≤ d.val (U ⊓ V))
    (hhi : (∑ i in range n, width d F i (grade F i U ⊓ grade F i V)) ≤ b) :
    d.val (U ⊓ V) = b ∧
    ∀ i, i < n → width d F i (grade F i (U ⊓ V)) =
      width d F i (grade F i U ⊓ grade F i V) := by
  have h := total_intersection_le d F U V
  refine ⟨le_antisymm (h.trans hhi) hlo, ?_⟩
  have heq := (sum_width_grade d F (U ⊓ V)).trans
    (le_antisymm h (hhi.trans hlo))
  have each := (sum_eq_sum_iff_of_le
    (s := range n) (fun i _ => width_grade_inf_le d F U V i)).mp heq
  exact fun i hi => each i (mem_range.mpr hi)

private theorem equal_of_length (hd : StrictMono d.val) {X Y : L}
    (h : X ≤ Y) (he : d.val X = d.val Y) : X = Y := by
  by_contra hne
  exact (hd (h.lt_of_ne hne)).ne he

/-- Take `U` to be one enlarged pencil cut and `V` the join of the
earlier enlarged cuts.  The reduced generic common base `K` is included
in both.  The numerical upper bound gives independence modulo `K`,
including on every grade. -/
theorem independent_mod_base (hd : StrictMono d.val) (K U V : L)
    (hU : K ≤ U) (hV : K ≤ V)
    (hhi : (∑ i in range n, width d F i (grade F i U ⊓ grade F i V)) ≤ d.val K) :
    U ⊓ V = K ∧ ∀ i, i < n → grade F i U ⊓ grade F i V = grade F i K := by
  have hK := le_inf hU hV
  obtain ⟨et, eg⟩ := sharp_intersection d F U V (d.val K) (d.mono hK) hhi
  have e := equal_of_length d hd hK et.symm
  refine ⟨e.symm, ?_⟩
  intro i hi
  rw [e]
  exact (equal_of_length d hd (grade_inf_le F i U V)
    (sub_left_inj.mp (eg i hi))).symm

/-- Independently checked intersections on the model grades suffice.
The intersection commutes with restriction to every prefix, and taking
the join commutes with passage to each grade. -/
theorem pencil_grading (hd : StrictMono d.val) (K U V : L)
    (hU : K ≤ U) (hV : K ≤ V)
    (model : ∀ i, i < n → grade F i U ⊓ grade F i V = grade F i K) :
    U ⊓ V = K ∧
    (∀ j, (U ⊓ F.cut j) ⊓ (V ⊓ F.cut j) = K ⊓ F.cut j) ∧
    (∀ i, i < n → grade F i U ⊔ grade F i V = grade F i (U ⊔ V)) := by
  have hhi : (∑ i in range n, width d F i (grade F i U ⊓ grade F i V)) = d.val K := by
    refine Eq.trans (sum_congr rfl ?_) (sum_width_grade d F K)
    intro i hi
    rw [model i (mem_range.mp hi)]
  have e := (independent_mod_base d F hd K U V hU hV hhi.le).1
  refine ⟨e, fun j => ?_, ?_⟩
  · rw [inf_inf_inf_comm, inf_idem, e]
  have step : ∀ i, grade F i U ⊔ grade F i V ≤ grade F i (U ⊔ V) :=
    fun i => sup_le (grade_mono F i le_sup_left) (grade_mono F i le_sup_right)
  have w : ∀ i ∈ range n, width d F i (grade F i U ⊔ grade F i V) =
      width d F i (grade F i U) + width d F i (grade F i V) -
        width d F i (grade F i K) := by
    intro i hi
    have a := d.add (grade F i U) (grade F i V)
    rw [model i (mem_range.mp hi)] at a
    unfold width
    linarith
  have s : (∑ i in range n, width d F i (grade F i U ⊔ grade F i V)) =
      ∑ i in range n, width d F i (grade F i (U ⊔ V)) := by
    rw [sum_congr rfl w, sum_sub_distrib, sum_add_distrib, sum_width_grade,
      sum_width_grade, sum_width_grade, sum_width_grade, ← e, ← d.add, add_sub_cancel]
  have le : ∀ i ∈ range n, width d F i (grade F i U ⊔ grade F i V) ≤
      width d F i (grade F i (U ⊔ V)) :=
    fun i _ => sub_le_sub_right (d.mono (step i)) _
  intro i hi
  exact equal_of_length d hd (step i) (sub_left_inj.mp
    ((sum_eq_sum_iff_of_le le).mp s i (mem_range.mpr hi)))

section Subspaces

variable (k E : Type*) [DivisionRing k] [AddCommGroup E] [Module k E]
  [FiniteDimensional k E]

/-- The valuation on the lattice of subspaces of a finite dimensional fibre. -/
noncomputable def dimension : Length (Submodule k E) where
  val X := (FiniteDimensional.finrank k X : ℝ)
  zero := by simp
  mono := fun _ _ h => Nat.cast_le.mpr (Submodule.finrank_mono h)
  add := by
    intro X Y
    dsimp only
    exact_mod_cast Submodule.finrank_sup_add_finrank_inf_eq X Y

theorem dimension_strict : StrictMono (dimension k E).val :=
  fun _ _ h => Nat.cast_lt.mpr (Submodule.finrank_lt_finrank_of_lt h)

end Subspaces

end NewformComparison.Grading
