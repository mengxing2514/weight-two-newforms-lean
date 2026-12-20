import NewformComparison.Local

/-!
# From finite tests on the initial space to exact intersection

This version allows the data before and after taking a quotient to live
in distinct lattices. The order of the three operations is fixed:
project the specialization, refine the detecting grid, exhaust the
support. The hypotheses on the two sides are equalities of *individual*
charges on finite tests upstairs. No equality of the two limiting gaps
or of the two overlap lengths is an input.
-/

open Filter Topology
open NewformComparison.Grading NewformComparison.Charge NewformComparison.Local

namespace NewformComparison.Saturation

variable {L : Type*} [Lattice L] [BoundedOrder L] (m : Length L)

/-- Distance from a cut to another in the length metric. -/
def defect (x y : L) := m.val (x ⊔ y) - m.val (x ⊓ y)

/-- A quantitative continuity bound for a charge. -/
theorem one_move (x y z : L) :
    |m.val (x ⊓ z) - m.val (y ⊓ z)| ≤ defect m x y := by
  have hx : x ⊓ z ≤ (x ⊔ y) ⊓ z := inf_le_inf le_sup_left le_rfl
  have hy : y ⊓ z ≤ (x ⊔ y) ⊓ z := inf_le_inf le_sup_right le_rfl
  have hx' : (x ⊓ y) ⊓ z ≤ x ⊓ z := inf_le_inf inf_le_left le_rfl
  have hy' : (x ⊓ y) ⊓ z ≤ y ⊓ z := inf_le_inf inf_le_right le_rfl
  have h : x ⊓ y ≤ x ⊔ y := inf_le_left.trans le_sup_left
  unfold defect
  apply abs_sub_le_iff.mpr
  constructor
  · linarith only [m.mono hx, m.mono hy', meet_loss m h z]
  · linarith only [m.mono hy, m.mono hx', meet_loss m h z]

theorem two_moves (x y r s : L) :
    |m.val (x ⊓ r) - m.val (y ⊓ s)| ≤ defect m x y + defect m r s := by
  apply (abs_sub_le _ (m.val (y ⊓ r)) _).trans
  refine add_le_add (one_move m x y r) ?_
  rw [show y ⊓ r = r ⊓ y from inf_comm, show y ⊓ s = s ⊓ y from inf_comm]
  exact one_move m r s y

def Approaches (x : ℕ → L) (u : L) : Prop :=
  Tendsto (fun j => defect m (x j) u) atTop (𝓝 0)

theorem charge_limit {x y : ℕ → L} {u v : L}
    (hx : Approaches m x u) (hy : Approaches m y v) :
    Tendsto (fun j => m.val (x j ⊓ y j)) atTop (𝓝 (m.val (u ⊓ v))) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  unfold Approaches at hx hy
  have h := hx.add hy
  rw [zero_add] at h
  refine squeeze_zero (fun _ => dist_nonneg) (fun j => ?_) h
  rw [Real.dist_eq]
  exact two_moves m (x j) u (y j) v

/-- A preceding join, a base and a projected specialization, all
represented in the initial lattice. -/
structure Triple (L : Type*) where
  V : L
  K : L
  R : L

def Triple.amount (z : Triple L) : ℝ :=
  m.val (z.V ⊓ z.R) - m.val (z.K ⊓ z.R)

structure Converges (m : Length L) (x : ℕ → Triple L) (u : Triple L) : Prop where
  before : Approaches m (fun j => (x j).V) u.V
  base : Approaches m (fun j => (x j).K) u.K
  special : Approaches m (fun j => (x j).R) u.R

theorem amount_limit {x : ℕ → Triple L} {u : Triple L} (h : Converges m x u) :
    Tendsto (fun j => (x j).amount m) atTop (𝓝 (u.amount m)) :=
  (charge_limit m h.before h.special).sub (charge_limit m h.base h.special)

variable {A B M T S : Type*}
  [Lattice A] [BoundedOrder A] [Lattice B] [BoundedOrder B]
  [Lattice M] [BoundedOrder M] [Lattice T] [BoundedOrder T]
  [Lattice S] [BoundedOrder S]

/-- Lifting from a residual space preserves intersections and adds
the length of the decrement kernel. The function need not preserve
the bottom of the ambient lattice. -/
structure Lift (m : Length M) (a : Length A) where
  map : M → A
  offset : ℝ
  meet : ∀ x y, map (x ⊓ y) = map x ⊓ map y
  length : ∀ x, a.val (map x) = m.val x + offset

/-- The long duration above the quotient may depend on the
multiplier. The part of the specialization projecting nontrivially
fits in one fixed short interval. P represents its upper endpoint
in the interval above the kernel. -/
structure Projection {a : Length A} {u : Length M}
    (i : Lift u a) (z : LiftedTest A) (x : Triple M) where
  P : A
  spec : i.map x.R = z.B ⊔ z.R
  upper : z.B ⊔ z.R ≤ P
  before : i.map x.V = z.V ⊓ P
  base : i.map x.K = z.K ⊓ P

theorem projected_gap {a : Length A} {u : Length M} {i : Lift u a}
    {z : LiftedTest A} {x : Triple M} (f : Projection i z x) :
    x.amount u = a.val (z.V ⊓ z.R) - a.val (z.K ⊓ z.R) := by
  have hv := i.length (x.V ⊓ x.R)
  have hk := i.length (x.K ⊓ x.R)
  rw [i.meet, f.before, f.spec, inf_assoc, inf_eq_right.mpr f.upper] at hv
  rw [i.meet, f.base, f.spec, inf_assoc, inf_eq_right.mpr f.upper] at hk
  rw [← projectedGap_eq a z]
  unfold projectedGap Triple.amount
  linarith only [hv, hk]

/-- A fresh pair of initial lattices can be used at every index.
Only two individual charges in these lattices are compared. -/
inductive Compared (u : Length M) (v : Length T) (x : Triple M) (y : Triple T) : Prop
  | mk {X Y : Type*} [Lattice X] [BoundedOrder X] [Lattice Y] [BoundedOrder Y]
      {a : Length X} {b : Length Y} {i : Lift u a} {j : Lift v b}
      {z : LiftedTest X} {z' : LiftedTest Y}
      (p : Projection i z x) (q : Projection j z' y)
      (before : a.val (z.V ⊓ z.R) = b.val (z'.V ⊓ z'.R))
      (base : a.val (z.K ⊓ z.R) = b.val (z'.K ⊓ z'.R))

theorem amount_eq {u : Length M} {v : Length T} {x : Triple M} {y : Triple T}
    (h : Compared u v x y) : x.amount u = y.amount v := by
  cases h with
  | mk p q before base => rw [projected_gap p, projected_gap q, before, base]

/-- After projection the duration depends only on the dilation of
the incoming flag. First recover the grid, then refine the grid. -/
structure Approximation (u : Length M) (w : Window M) where
  finite : ℕ → ℕ → Triple M
  grid : ℕ → Triple M
  project : ∀ j, Converges u (finite j) (grid j)
  detect : Converges u grid ⟨w.V, w.K, w.R⟩

theorem pass_two_limits {u : Length M} {v : Length T} {w : Window M} {z : Window T}
    (x : Approximation u w) (y : Approximation v z)
    (h : ∀ j t, Compared u v (x.finite j t) (y.finite j t)) :
    gap u w = gap v z := by
  have he : (fun j => (x.grid j).amount u) = (fun j => (y.grid j).amount v) := by
    funext j
    have hfin : (fun t => (x.finite j t).amount u) =
        (fun t => (y.finite j t).amount v) := funext (fun t => amount_eq (h j t))
    have hx := amount_limit u (x.project j)
    rw [hfin] at hx
    exact tendsto_nhds_unique hx (amount_limit v (y.project j))
  have hx := amount_limit u x.detect
  rw [he] at hx
  exact tendsto_nhds_unique hx (amount_limit v y.detect)

/-- For duration D the levels D/(n+1) recover the full strict
support. No rate at zero is needed. -/
theorem exhaust {r : ℝ → ℝ} {b D : ℝ} (hD : 0 < D) (hr : Antitone r)
    (h : IsLUB (r '' Set.Ioi 0) b) :
    IsLUB (Set.range fun n : ℕ => r (D / ((n : ℝ) + 1))) b := by
  constructor
  · rintro _ ⟨n, rfl⟩
    have hn := Nat.cast_nonneg (α := ℝ) n
    exact h.1 ⟨_, div_pos hD (by linarith : 0 < (n : ℝ) + 1), rfl⟩
  · intro y hy
    apply h.2
    rintro _ ⟨t, ht, rfl⟩
    change 0 < t at ht
    obtain ⟨n, hn⟩ := exists_nat_gt (D / t)
    have hp := Nat.cast_nonneg (α := ℝ) n
    have ha : D / ((n : ℝ) + 1) ≤ t := by
      apply (div_le_iff (by linarith : 0 < (n : ℝ) + 1)).mpr
      have hlt := (div_lt_iff ht).mp hn
      rw [mul_comm]
      linarith
    exact (hr ha).trans (hy ⟨n, rfl⟩)

/-- A fixed short prefix inside a longer interval. This is stated
only in terms of the individual cuts, the interval map and length.
There is no premise about the size of their intersection. -/
structure Prefix (s : Length S) (t : Length T) (U V K : S) (w : Window T) where
  embed : S → T
  meet : ∀ x y, embed (x ⊓ y) = embed x ⊓ embed y
  length : ∀ x, t.val (embed x) = s.val x
  incoming : embed U = w.U ⊓ w.P
  previous : embed V = w.V ⊓ w.P
  common : embed K = w.K ⊓ w.P

theorem short_excess {s : Length S} {t : Length T} {U V K : S} {w : Window T}
    (i : Prefix s t U V K w) :
    excess t w = s.val (U ⊓ V) - s.val K := by
  rw [← i.length (U ⊓ V), ← i.length K, i.meet, i.incoming, i.previous, i.common,
      inf_inf_inf_comm w.U w.P w.V w.P, inf_idem]
  rfl

/-- The local comparison in Appendix A. The inputs are a graded
bound in the model and transfer of the individual finite test charges.
The model lifts, cutoff grids and prefix representatives can all vary
with n. The result identifies the actual intersection on the prefix. -/
theorem from_finite_charges
    {First Second : ℕ → Type*}
    [∀ n, Lattice (First n)] [∀ n, BoundedOrder (First n)]
    [∀ n, Lattice (Second n)] [∀ n, BoundedOrder (Second n)]
    (u : ∀ n, Length (First n)) (v : ∀ n, Length (Second n)) (s : Length S)
    (hu : ∀ n, StrictMono (u n).val) (hs : StrictMono s.val)
    (U V K : S) (leK : K ≤ U ⊓ V)
    (source : ∀ n, Window (First n)) (target : ∀ n, Window (Second n))
    (model : ∀ n, GradedBound (u n) (source n))
    (left : ∀ n, Approximation (u n) (source n))
    (right : ∀ n, Approximation (v n) (target n))
    (tests : ∀ n j t, Compared (u n) (v n) ((left n).finite j t) ((right n).finite j t))
    (pr : ∀ n, Prefix s (v n) U V K (target n))
    (D : ℝ) (hD : 0 < D) (r : ℝ → ℝ) (hr : Antitone r)
    (support : IsLUB (r '' Set.Ioi 0) (s.val U))
    (levels : ∀ n, (v n).val (target n).inner = r (D / ((n : ℝ) + 1))) :
    U ⊓ V = K := by
  refine transfer s u v hs U V K leK source target
    (fun n => graded_intersection (u n) (hu n) _ (model n))
    (fun n => pass_two_limits (left n) (right n) (tests n))
    (fun n => short_excess (pr n)) ?_ ?_
  · intro n
    rw [← (pr n).incoming, (pr n).length]
  · simp_rw [levels]
    exact exhaust hD hr support

end NewformComparison.Saturation

