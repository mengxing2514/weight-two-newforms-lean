import NewformComparison.Saturation

/-!
# Residue minors as witnesses for the graded model bound

This is one way to provide the model input to
`Saturation.from_finite_charges`. Different age grades may use different
coordinate modules, different minors and different thickenings. The
coordinates are only required to detect zero above the known base.
-/

open Finset
open LinearMap (ker)
open scoped BigOperators
open NewformComparison.Grading NewformComparison.Local NewformComparison.Charge
open NewformComparison.Divisor

namespace NewformComparison.Fibre

variable {L : Type*} [Lattice L] [BoundedOrder L]

/-- V is the divisor condition and U is the additional Taylor table.
The map reads the grade modulo the given base K. Its monotonicity, the
two inclusions and zero detection are separate facts about coordinates.
It is never required to preserve intersections or joins. -/
inductive Coordinates (U V K : L) : Prop
  | of_minors {R : Type*} [CommRing R] [LocalRing R]
      {X Y T : Type*} [Fintype X] [Fintype Y] [Fintype T]
      [DecidableEq X] [DecidableEq Y] [DecidableEq T]
      (M : Matrix Y X R) (J : Matrix T Y R)
      (rows : X → Y) (cols : T → X)
      (hm : ((M.submatrix rows id).map (LocalRing.residue R)).det ≠ 0)
      (hj : (((J * M).submatrix id cols).map (LocalRing.residue R)).det ≠ 0)
      (I : Ideal R)
      (d : L → Submodule (R ⧸ I) (Module.Dual (R ⧸ I) (Y → R ⧸ I)))
      (mono : Monotone d)
      (divisor : d V ≤ ker (M.map (Ideal.Quotient.mk I)).mulVecLin.dualMap)
      (table : d U ≤ LinearMap.range (J.map (Ideal.Quotient.mk I)).mulVecLin.dualMap)
      (detect : ∀ W, W ≤ U → d W = ⊥ → W ≤ K)

/-- This calculation is performed after passage to the actual residual
sections. Independent tests in a larger ambient space would not suffice. -/
theorem common_part {U V K : L} (c : Coordinates U V K) : U ⊓ V ≤ K := by
  cases c with
  | of_minors M J rows cols hm hj I d mono divisor table detect =>
    have h := (divisor_and_jets_on_thickenings M J rows cols hm hj I).2.2
    apply detect _ inf_le_left
    exact le_antisymm ((le_inf ((mono inf_le_right).trans divisor)
      ((mono inf_le_left).trans table)).trans h.le_bot) bot_le

/-- The local matrix calculation supplies the numerical premise of the
filtered comparison, with the correct lengths relative to each bottom. -/
theorem graded_bound_of_minors (m : Length L) (w : Window L)
    {k : ℕ} (F : Flag L k)
    (c : ∀ i, i < k → Coordinates (grade F i w.U) (grade F i w.V) (grade F i w.K)) :
    GradedBound m w := by
  refine ⟨k, F, ?_⟩
  refine le_trans ?_ (sum_width_grade m F w.K).le
  apply sum_le_sum
  intro i hi
  exact sub_le_sub_right (m.mono (common_part (c i (mem_range.mp hi)))) _

/-- The actual intersection on every prefix, including the last one. -/
theorem model_prefix (m : Length L) (hm : StrictMono m.val) (w : Window L)
    {k : ℕ} (F : Flag L k)
    (c : ∀ i, i < k → Coordinates (grade F i w.U) (grade F i w.V) (grade F i w.K))
    (j : ℕ) : (w.U ⊓ F.cut j) ⊓ (w.V ⊓ F.cut j) = w.K ⊓ F.cut j := by
  rw [inf_inf_inf_comm, inf_idem, graded_intersection m hm w (graded_bound_of_minors m w F c)]

end NewformComparison.Fibre
