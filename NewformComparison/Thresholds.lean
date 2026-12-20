import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Algebra.BigOperators.Order
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Recovering a signed phase from nonnegative threshold readings

The parameter `z` represents the rescaled age `2 x / M`. The signed phase
`y` can be replaced by `-y` without changing the error. The nodes may be
chosen anywhere in their prescribed intervals.
-/

noncomputable section

namespace NewformComparison.Thresholds

open Finset Polynomial
open scoped BigOperators

variable {ι : Type*} [DecidableEq ι] {s : Finset ι} {β : ι → ℝ} {g : ℕ}

/-- The weights are the leading coefficients of the Lagrange basis. -/
def weight (s : Finset ι) (β : ι → ℝ) (i : ι) : ℝ :=
  ∏ j in s.erase i, (β i - β j)⁻¹

/-- Extract the top coefficient of the interpolant at distinct nodes. -/
theorem weighted_coefficient (hs : s.card = g + 1) (hβ : Set.InjOn β s)
    {p : ℝ[X]} (hp : p.degree < (s.card : WithBot ℕ)) :
    (∑ i in s, weight s β i * p.eval (β i)) = p.coeff g := by
  have he := congrArg (fun q : ℝ[X] => q.coeff g) (Lagrange.eq_interpolate hβ hp)
  dsimp only at he
  rw [Lagrange.interpolate_eq_nodalWeight_mul_nodal_div_X_sub_C, finset_sum_coeff] at he
  refine Eq.trans ?_ he.symm
  refine sum_congr rfl fun i hi => ?_
  have hn : (Lagrange.nodal (s.erase i) β).natDegree = g := by
    rw [Lagrange.natDegree_nodal, card_erase_of_mem hi, hs, Nat.add_sub_cancel]
  have hc : (Lagrange.nodal (s.erase i) β).coeff g = 1 := by
    rw [← hn, coeff_natDegree]
    exact Lagrange.nodal_monic
  rw [← Lagrange.nodal_erase_eq_nodal_div hi, coeff_mul_C, coeff_C_mul, hc, mul_one]
  rfl

/-- The translated power is monic, for every real translation. -/
theorem eliminate_age (hs : s.card = g + 1) (hβ : Set.InjOn β s) (z : ℝ) :
    (∑ i in s, weight s β i * (β i - z) ^ g) = 1 := by
  let p : ℝ[X] := (X - C z) ^ g
  have hm : p.Monic := (monic_X_sub_C z).pow g
  have hn : p.natDegree = g := by
    rw [show p = (X - C z) ^ g from rfl, (monic_X_sub_C z).natDegree_pow,
      natDegree_X_sub_C, mul_one]
  have hd : p.degree < (s.card : WithBot ℕ) := by
    rw [degree_eq_natDegree hm.ne_zero, hn, hs]
    exact WithBot.coe_lt_coe.mpr (Nat.lt_succ_self g)
  have hc : p.coeff g = 1 := by
    rw [← hn, coeff_natDegree]
    exact hm
  have h := (weighted_coefficient hs hβ hd).trans hc
  simpa only [p, eval_pow, eval_sub, eval_X, eval_C] using h

/-- The sign is implemented by selecting one of the two readings. -/
def selectSign (w y : ℝ) : ℝ := if 0 ≤ w then y else -y

theorem abs_mul_selectSign (w y : ℝ) : |w| * selectSign w y = w * y := by
  by_cases hw : 0 ≤ w
  · simp [selectSign, hw, abs_of_nonneg hw]
  · simp [selectSign, hw, abs_of_neg (lt_of_not_ge hw)]

theorem positive_weight (hβ : Set.InjOn β s) {i : ι} (hi : i ∈ s) :
    0 < |weight s β i| :=
  abs_pos.mpr (Lagrange.nodalWeight_ne_zero hβ hi)

/-- The error common to both signs after subtraction at zero age. -/
def remainder (s : Finset ι) (β : ι → ℝ) (g : ℕ) (A z : ℝ) : ℝ :=
  A * ∑ i in s, |weight s β i| * ((β i - z) ^ g - β i ^ g)

/-- Each summand is nonnegative if the age does not exceed the node
and the offset dominates the absolute value of the phase. -/
theorem reading_nonneg {A z y : ℝ} (hy : |y| ≤ A)
    {i : ι} (hz : z ≤ β i) :
    0 ≤ |weight s β i| * ((β i - z) ^ g * (A + selectSign (weight s β i) y)) := by
  refine mul_nonneg (abs_nonneg _) (mul_nonneg (pow_nonneg (sub_nonneg.mpr hz) _) ?_)
  unfold selectSign
  split
  · linarith [neg_le_abs y]
  · linarith [le_abs_self y]

/-- Select the sign of each reading, keeping the mixing coefficients
positive. Substituting either `y` or `-y` gives the same remainder. -/
theorem recover_phase (hs : s.card = g + 1) (hβ : Set.InjOn β s) (A z y : ℝ) :
    (∑ i in s, |weight s β i| * ((β i - z) ^ g *
        (A + selectSign (weight s β i) y))) -
      A * (∑ i in s, |weight s β i| * β i ^ g) =
    y + remainder s β g A z := by
  have hphase : (∑ i in s, weight s β i * (β i - z) ^ g * y) = y := by
    rw [← Finset.sum_mul, eliminate_age hs hβ, one_mul]
  unfold remainder
  conv_rhs => lhs; rw [← hphase]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  have he := abs_mul_selectSign (weight s β i) y
  calc
    _ = (|weight s β i| * selectSign (weight s β i) y) * (β i - z) ^ g +
          A * (|weight s β i| * ((β i - z) ^ g - β i ^ g)) := by ring
    _ = _ := by rw [he]; ring

@[simp] theorem remainder_zero (s : Finset ι) (β : ι → ℝ) (g : ℕ) (A : ℝ) :
    remainder s β g A 0 = 0 := by simp [remainder]

/-- Uniform separation makes all absolute weights at most one. -/
theorem weight_le_one
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → 1 ≤ |β i - β j|)
    {i : ι} (hi : i ∈ s) : |weight s β i| ≤ 1 := by
  unfold weight
  rw [Finset.abs_prod]
  refine Finset.prod_le_one (fun _ _ => abs_nonneg _) ?_
  intro j hj
  obtain ⟨hji, hjs⟩ := Finset.mem_erase.mp hj
  rw [abs_inv, ← one_div]
  simpa only [div_one] using
    one_div_le_one_div_of_le (zero_lt_one : (0 : ℝ) < 1) (hsep i hi j hjs hji.symm)

/-- A difference bound that also covers the constant polynomial. -/
private theorem pow_gap_le {a b R : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ R)
    (g : ℕ) : b ^ g - a ^ g ≤ (g : ℝ) * R ^ (g - 1) * (b - a) := by
  induction g with
  | zero => simp
  | succ g ih =>
    have hb0 := ha.trans hab
    rw [pow_succ, pow_succ, Nat.succ_sub_one, Nat.cast_succ]
    calc
      _ = (b ^ g - a ^ g) * b + a ^ g * (b - a) := by ring
      _ ≤ ((g : ℝ) * R ^ (g - 1) * (b - a)) * R + R ^ g * (b - a) := by
        apply add_le_add
        · exact mul_le_mul ih hb hb0
            ((sub_nonneg.mpr (pow_le_pow_left ha hab g)).trans ih)
        · exact mul_le_mul_of_nonneg_right (pow_le_pow_left ha (hab.trans hb) g)
            (sub_nonneg.mpr hab)
      _ = _ := by
        cases g with
        | zero => simp
        | succ k =>
          rw [Nat.succ_sub_one, pow_succ]
          ring

/-- The entire change of the remainder between two ages is nonpositive. -/
theorem remainder_antitone {A z z' : ℝ} (hA : 0 ≤ A) (hzz' : z ≤ z')
    (hz' : ∀ i ∈ s, z' ≤ β i) :
    remainder s β g A z' ≤ remainder s β g A z := by
  apply mul_le_mul_of_nonneg_left _ hA
  refine Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  exact sub_le_sub_right (pow_le_pow_left (sub_nonneg.mpr (hz' i hi))
    (sub_le_sub_left hzz' (β i)) g) _

/-- This estimate is uniform in the choice of nodes separated by at least one.
With `z = 2 x / M`, the bound on the slope is proportional to `1 / M`. -/
theorem remainder_gap_le {A z z' R : ℝ} (hA : 0 ≤ A)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → 1 ≤ |β i - β j|)
    (hz : 0 ≤ z) (hzz' : z ≤ z') (hnodes : ∀ i ∈ s, z' ≤ β i ∧ β i ≤ R) :
    remainder s β g A z - remainder s β g A z' ≤
      A * ((s.card : ℝ) * ((g : ℝ) * R ^ (g - 1) * (z' - z))) := by
  unfold remainder
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  apply mul_le_mul_of_nonneg_left _ hA
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun i hi => ?_
  obtain ⟨hlo, hhi⟩ := hnodes i hi
  have hpos : 0 ≤ β i - z' := sub_nonneg.mpr hlo
  have horder : β i - z' ≤ β i - z := sub_le_sub_left hzz' _
  rw [← mul_sub, sub_sub_sub_cancel_right]
  calc
    _ ≤ 1 * ((β i - z) ^ g - (β i - z') ^ g) :=
      mul_le_mul_of_nonneg_right (weight_le_one hsep hi)
        (sub_nonneg.mpr (pow_le_pow_left hpos horder g))
    _ ≤ _ := by
      rw [one_mul]
      have h := pow_gap_le hpos horder ((sub_le_self _ hz).trans hhi) g
      rwa [sub_sub_sub_cancel_left] at h

/-- Subtracting the linear majorant of the drop leaves a decreasing correction.
This is the sign required to synthesize the correction by positive age prefixes. -/
theorem correction_antitone {A z z' R : ℝ} (hA : 0 ≤ A)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → 1 ≤ |β i - β j|)
    (hz : 0 ≤ z) (hzz' : z ≤ z') (hnodes : ∀ i ∈ s, z' ≤ β i ∧ β i ≤ R) :
    let L := A * s.card * (g : ℝ) * R ^ (g - 1); -L * z' - remainder s β g A z' ≤ -L * z - remainder s β g A z := by
  dsimp only
  linarith only [remainder_gap_le (g := g) hA hsep hz hzz' hnodes]

/-- The windows used in the paper guarantee separation for every choice of nodes. -/
theorem window_separation {t : Finset ℕ} {b : ℕ → ℝ}
    (hbox : ∀ i ∈ t, 2 * (i : ℝ) + 1 ≤ b i ∧ b i ≤ 2 * (i : ℝ) + 2) :
    ∀ i ∈ t, ∀ j ∈ t, i ≠ j → 1 ≤ |b i - b j| := by
  have gap : ∀ i ∈ t, ∀ j ∈ t, i < j → 1 ≤ b j - b i := by
    intro i hi j hj hij
    have h : ((i + 1 : ℕ) : ℝ) ≤ j := Nat.cast_le.mpr hij
    rw [Nat.cast_add, Nat.cast_one] at h
    linarith [(hbox i hi).2, (hbox j hj).1]
  intro i hi j hj hne
  rcases lt_or_gt_of_ne hne with hij | hji
  · rw [abs_sub_comm]
    exact (gap i hi j hj hij).trans (le_abs_self _)
  · exact (gap j hj i hi hji).trans (le_abs_self _)

theorem injOn_of_separation
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → 1 ≤ |β i - β j|) :
    Set.InjOn β s := by
  intro i hi j hj hij
  by_contra hne
  have h := hsep i hi j hj hne
  rw [hij, sub_self, abs_zero] at h
  exact (not_le_of_gt zero_lt_one) h

/-- For the paper's actual windows, the same constant works at every pair of
ages, even if the nodes have been chosen after averaging the costs. -/
theorem window_age_bound {b : ℕ → ℝ} {x x' M A : ℝ}
    (hbox : ∀ i ∈ range (g + 1), 2 * (i : ℝ) + 1 ≤ b i ∧ b i ≤ 2 * (i : ℝ) + 2)
    (hM : 2 ≤ M) (hA : 0 ≤ A) (hx : 0 ≤ x) (hxx' : x ≤ x') (hx' : x' ≤ 1) :
    let δ := remainder (range (g + 1)) b g A (2 * x / M) -
      remainder (range (g + 1)) b g A (2 * x' / M);
    0 ≤ δ ∧ δ ≤ (2 * A * ((g : ℝ) + 1) * g * (2 * (g : ℝ) + 2) ^ (g - 1) / M) *
      (x' - x) := by
  dsimp only
  have hm : 0 < M := by linarith
  have hz : 0 ≤ 2 * x / M := div_nonneg (mul_nonneg zero_le_two hx) hm.le
  have hzz' : 2 * x / M ≤ 2 * x' / M :=
    div_le_div_of_le hm.le (mul_le_mul_of_nonneg_left hxx' zero_le_two)
  have hbound : 2 * x' / M ≤ 1 := (div_le_iff hm).mpr (by linarith)
  have hn : ∀ i ∈ range (g + 1), 2 * x' / M ≤ b i ∧ b i ≤ 2 * (g : ℝ) + 2 := by
    intro i hi
    have hi' : (i : ℝ) ≤ g := Nat.cast_le.mpr (Nat.le_of_lt_succ (mem_range.mp hi))
    have hi0 : 0 ≤ (i : ℝ) := Nat.cast_nonneg _
    constructor
    · linarith [(hbox i hi).1]
    · linarith [(hbox i hi).2]
  constructor
  · exact sub_nonneg.mpr (remainder_antitone hA hzz' (fun i hi => (hn i hi).1))
  · refine (remainder_gap_le (g := g) hA (window_separation hbox) hz hzz' hn).trans ?_
    rw [card_range, Nat.cast_add, Nat.cast_one]
    exact le_of_eq (by ring)

/-- On any finite increasing mesh of ages, a decreasing correction
that starts at zero is a positive sum of shifted prefix indicators.
Only the values up to the last mesh point enter the statement. -/
theorem correction_by_prefixes (F : ℕ → ℝ) (h0 : F 0 = 0) {n : ℕ}
    (hstep : ∀ i ∈ range n, F (i + 1) ≤ F i) :
    (∀ i ∈ range n, 0 ≤ F i - F (i + 1)) ∧
    ∀ m ≤ n, (∑ i in range n, (F i - F (i + 1)) *
      ((if m ≤ i then (1 : ℝ) else 0) - 1)) = F m := by
  refine ⟨fun i hi => sub_nonneg.mpr (hstep i hi), ?_⟩
  intro m hm
  clear hstep
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  clear hm
  induction d with
  | zero =>
    rw [Nat.add_zero]
    calc
      _ = ∑ i in range m, (F (i + 1) - F i) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [if_neg (not_le.mpr (mem_range.mp hi))]
        ring
      _ = F m := by rw [Finset.sum_range_sub, h0, sub_zero]
  | succ d ih =>
    rw [Nat.add_succ, Finset.sum_range_succ, ih, if_pos (Nat.le_add_right m d)]
    ring

end NewformComparison.Thresholds
