import NewformComparison.Grading
import Mathlib.Topology.Instances.Real

/-!
# Local intersections from charges

The model and the restriction can have different lattices. A dilation
uses a duration long enough for the specialization and a prescribed
prefix. Only the length of the visible part of the incoming support is
used on that prefix. No reduction is assumed to commute with sums.
-/

open Filter Topology
open NewformComparison.Grading

namespace NewformComparison.Charge

variable {L : Type*} [Lattice L] [BoundedOrder L] (m : Length L)

/-- A meet loses at most the length lost by its moving argument. -/
theorem meet_loss {a b : L} (ab : a ≤ b) (c : L) :
    m.val (b ⊓ c) - m.val (a ⊓ c) ≤ m.val b - m.val a := by
  have h := m.mono (sup_le_sup ab (le_refl c))
  linarith only [m.add a c, m.add b c, h]

/-- Charge in the interval above B is a difference of two charges. -/
theorem quotient_charge {B V : L} (h : B ≤ V) (R : L) :
    m.val (V ⊓ (B ⊔ R)) - m.val B =
      m.val (V ⊓ R) - m.val (B ⊓ R) := by
  have hsup : V ⊔ (B ⊔ R) = V ⊔ R := by rw [← sup_assoc, sup_eq_left.mpr h]
  have hv := m.add V (B ⊔ R)
  rw [hsup] at hv
  linarith only [hv, m.add V R, m.add B R]

/-- The specialized flag R includes the large multiple of the flag
with strict support B. Both comparison cuts contain B. -/
structure LiftedTest (L : Type*) [Lattice L] where
  B : L
  V : L
  K : L
  R : L
  bK : B ≤ K
  kV : K ≤ V

def projectedGap (z : LiftedTest L) : ℝ :=
  (m.val (z.V ⊓ (z.B ⊔ z.R)) - m.val z.B) -
  (m.val (z.K ⊓ (z.B ⊔ z.R)) - m.val z.B)

theorem projectedGap_eq (z : LiftedTest L) :
    projectedGap m z = m.val (z.V ⊓ z.R) - m.val (z.K ⊓ z.R) := by
  unfold projectedGap
  rw [quotient_charge m (z.bK.trans z.kV), quotient_charge m z.bK]
  linarith

/-- V is the saturated reduction of the whole preceding join and U
the reduction of the incoming support. K is the common part, P the
prefix and R the specialization of the dilated flag. -/
structure Window (L : Type*) [Lattice L] where
  U : L
  V : L
  K : L
  P : L
  R : L
  inner : L
  base : K ≤ U ⊓ V
  below : R ≤ U
  caught : inner ≤ R ⊓ P

def gap (z : Window L) : ℝ := m.val (z.V ⊓ z.R) - m.val (z.K ⊓ z.R)
def excess (z : Window L) : ℝ := m.val ((z.U ⊓ z.V) ⊓ z.P) - m.val (z.K ⊓ z.P)

/-- In the model the exact common part annihilates the charge difference
for every dilation, even when both charges are positive. -/
theorem gap_zero (z : Window L) (h : z.U ⊓ z.V = z.K) : gap m z = 0 := by
  have h₁ : z.V ⊓ z.R ≤ z.K ⊓ z.R := by
    refine le_inf ?_ inf_le_right
    rw [← h]
    exact le_inf (inf_le_right.trans z.below) inf_le_left
  have h₂ : z.K ⊓ z.R ≤ z.V ⊓ z.R :=
    inf_le_inf (z.base.trans inf_le_right) le_rfl
  exact sub_eq_zero.mpr (congrArg m.val (le_antisymm h₁ h₂))

/-- On the prescribed prefix the error in testing the whole support
is bounded by the length missing from the inner cut. -/
theorem excess_le (z : Window L) :
    excess m z ≤ gap m z + (m.val (z.U ⊓ z.P) - m.val z.inner) := by
  have hi : z.inner ≤ z.U ⊓ z.P := z.caught.trans (inf_le_inf z.below le_rfl)
  have ha := meet_loss m hi z.V
  rw [inf_right_comm z.U z.P z.V] at ha
  have hv : (z.inner ⊓ z.V) ⊔ (z.K ⊓ z.R) ≤ z.V ⊓ z.R :=
    sup_le (le_inf inf_le_right (inf_le_left.trans (z.caught.trans inf_le_left)))
      (inf_le_inf (z.base.trans inf_le_right) le_rfl)
  have hk : (z.inner ⊓ z.V) ⊓ (z.K ⊓ z.R) ≤ z.K ⊓ z.P :=
    le_inf (inf_le_right.trans inf_le_left)
      (inf_le_left.trans (inf_le_left.trans (z.caught.trans inf_le_right)))
  unfold gap excess
  linarith only [ha, m.add (z.inner ⊓ z.V) (z.K ⊓ z.R), m.mono hv, m.mono hk]

/-- Transfer exact intersection on the short interval. The realizations
may use different long durations for different dilations. Continuity at
the strict support is stated as exhaustion of its length from below. -/
theorem transfer {S : Type*} [Lattice S] [BoundedOrder S] (s : Length S)
    {M T : ℕ → Type*}
    [∀ n, Lattice (M n)] [∀ n, BoundedOrder (M n)]
    [∀ n, Lattice (T n)] [∀ n, BoundedOrder (T n)]
    (u : ∀ n, Length (M n)) (v : ∀ n, Length (T n))
    (strict : StrictMono s.val) (A B K : S) (hK : K ≤ A ⊓ B)
    (source : ∀ n, Window (M n)) (target : ∀ n, Window (T n))
    (model : ∀ n, (source n).U ⊓ (source n).V = (source n).K)
    (comparison : ∀ n, gap (u n) (source n) = gap (v n) (target n))
    (prefix_overlap : ∀ n, excess (v n) (target n) = s.val (A ⊓ B) - s.val K)
    (prefix_mass : ∀ n, (v n).val ((target n).U ⊓ (target n).P) = s.val A)
    (cover : IsLUB (Set.range fun n => (v n).val (target n).inner) (s.val A)) :
    A ⊓ B = K := by
  have hu : s.val A ≤ s.val A - (s.val (A ⊓ B) - s.val K) := by
    apply cover.2
    rintro _ ⟨n, rfl⟩
    have hi := excess_le (v n) (target n)
    rw [prefix_overlap n, prefix_mass n, ← comparison n, gap_zero (u n) _ (model n)] at hi
    linarith only [hi]
  by_contra hne
  have hl := strict (lt_of_le_of_ne hK (Ne.symm hne))
  linarith only [hl, hu]

end NewformComparison.Charge
