import Mathlib.LinearAlgebra.Dual
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.Ideal.LocalRing

/-!
# Divisor conditions and simultaneous Taylor rows

In Appendix D, `M : X → Y` multiplies residual sections by the divisor equations,
while `J : Y → T` evaluates the full table of additional Taylor coefficients.
The divisor condition on rows is the annihilator of the image of `M`.

The two relevant integral hypotheses are unit maximal minors of `M` and `J M`.
They give splittings which work after every change of coefficients, including
reduction modulo any power of a prime. The geometric construction of these
minors and the transfer to arithmetic restriction systems are separate steps.
-/

namespace NewformComparison.Divisor

open LinearMap (ker range)

section Modules

variable {R X Y T : Type*} [CommRing R]
variable [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]
variable [AddCommGroup T] [Module R T]

/-- A left inverse of multiplication writes the divisor condition as the image
of a projection. This describes the entire annihilator, even over a ring. -/
theorem divisor_kernel_eq_range (M : X →ₗ[R] Y) (L : Y →ₗ[R] X)
    (h : L.comp M = LinearMap.id) :
    ker M.dualMap = range (LinearMap.id - M.comp L).dualMap := by
  have hLM (x : X) : L (M x) = x := LinearMap.congr_fun h x
  apply le_antisymm
  · intro f hf
    have hz (x : X) : f (M x) = 0 :=
      LinearMap.congr_fun (LinearMap.mem_ker.mp hf) x
    refine LinearMap.mem_range.mpr ⟨f, ?_⟩
    apply LinearMap.ext
    intro y
    change f (y - M (L y)) = f y
    rw [map_sub, hz, sub_zero]
  · intro f hf
    obtain ⟨g, rfl⟩ := LinearMap.mem_range.mp hf
    apply LinearMap.mem_ker.mpr
    apply LinearMap.ext
    intro x
    change g (M x - M (L (M x))) = 0
    rw [hLM, sub_self, map_zero]

/-- Simultaneous interpolation of every row of `J` on the residual sections
gives both independence of the rows and disjointness from the divisor cut. -/
theorem table_independent (M : X →ₗ[R] Y) (J : Y →ₗ[R] T) (S : T →ₗ[R] X)
    (h : (J.comp M).comp S = LinearMap.id) :
    Function.Injective J.dualMap ∧ Disjoint (ker M.dualMap) (range J.dualMap) := by
  have hJS (t : T) : J (M (S t)) = t := LinearMap.congr_fun h t
  have htest (f : Module.Dual R T) (t : T) :
      M.dualMap (J.dualMap f) (S t) = f t := congrArg f (hJS t)
  have hinj : Function.Injective (M.dualMap.comp J.dualMap) := by
    intro f g heq
    apply LinearMap.ext
    intro t
    rw [← htest f t, ← htest g t]
    exact LinearMap.congr_fun heq (S t)
  constructor
  · intro f g heq
    apply hinj
    exact congrArg M.dualMap heq
  · apply Submodule.disjoint_def.mpr
    intro f hf hj
    obtain ⟨g, rfl⟩ := LinearMap.mem_range.mp hj
    have hg : g = 0 := by
      apply hinj
      rw [map_zero]
      exact LinearMap.mem_ker.mp hf
    rw [hg, map_zero]

/-- Two cuts containing the common part `K` become independent in the
quotient exactly when their intersection is `K`. -/
theorem disjoint_mod_iff {U V K : Submodule R Y} (hu : K ≤ U) (hv : K ≤ V) :
    Disjoint (U.map K.mkQ) (V.map K.mkQ) ↔ U ⊓ V = K := by
  constructor
  · intro hd
    refine le_antisymm ?_ (le_inf hu hv)
    intro y hy
    have hy0 : K.mkQ y = 0 := Submodule.disjoint_def.mp hd _
      (Submodule.mem_map.mpr ⟨y, hy.1, rfl⟩) (Submodule.mem_map.mpr ⟨y, hy.2, rfl⟩)
    have hk : y ∈ ker K.mkQ := LinearMap.mem_ker.mpr hy0
    rwa [Submodule.ker_mkQ] at hk
  · intro heq
    apply Submodule.disjoint_def.mpr
    intro q h₁ h₂
    obtain ⟨x, hx, ex⟩ := Submodule.mem_map.mp h₁
    obtain ⟨y, hy, ey⟩ := Submodule.mem_map.mp h₂
    have hd : x - y ∈ ker K.mkQ := by
      apply LinearMap.mem_ker.mpr
      rw [map_sub, ex, ey, sub_self]
    rw [Submodule.ker_mkQ] at hd
    have hxv : x ∈ V := by
      have hxy := V.add_mem (hv hd) hy
      rwa [sub_add_cancel] at hxy
    have hk : x ∈ U ⊓ V := ⟨hx, hxv⟩
    rw [heq, ← Submodule.ker_mkQ K] at hk
    rw [← ex]
    exact LinearMap.mem_ker.mp hk

/-- In the presence of a shared subcut of the divisor condition the enlarged
Taylor space meets the divisor space precisely in that subcut. -/
theorem table_independent_mod (M : X →ₗ[R] Y) (J : Y →ₗ[R] T) (S : T →ₗ[R] X)
    (h : (J.comp M).comp S = LinearMap.id)
    (K : Submodule R (Module.Dual R Y)) (hk : K ≤ ker M.dualMap) :
    Disjoint ((ker M.dualMap).map K.mkQ) ((K ⊔ range J.dualMap).map K.mkQ) := by
  apply (disjoint_mod_iff hk le_sup_left).mpr
  refine le_antisymm ?_ (le_inf hk le_sup_left)
  intro f hf
  obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp hf.2
  have hvd : v ∈ ker M.dualMap := by
    have hd := (ker M.dualMap).sub_mem hf.1 (hk hu)
    rw [← huv, add_comm u v, add_sub_cancel] at hd
    exact hd
  have hv0 := Submodule.disjoint_def.mp (table_independent M J S h).2 v hvd hv
  rw [← huv, hv0, add_zero]
  exact hu

end Modules

section Matrices

variable {R S : Type*} [CommRing R] [CommRing S]
variable {X Y T : Type*} [Fintype X] [Fintype Y] [Fintype T]
variable [DecidableEq X] [DecidableEq Y] [DecidableEq T]

/-- Restrict to the rows of a unit maximal minor and invert that square matrix. -/
theorem left_inverse_of_unit_minor (M : Matrix Y X R) (rows : X → Y)
    (h : IsUnit (M.submatrix rows id).det) :
    ∃ L : Matrix X Y R, L * M = 1 := by
  let B := M.submatrix rows id
  let P := (1 : Matrix Y Y R).submatrix rows id
  have hP : P * M = B := Matrix.one_submatrix_mul rows (Equiv.refl Y) M
  refine ⟨B⁻¹ * P, ?_⟩
  rw [Matrix.mul_assoc, hP]
  exact Matrix.nonsing_inv_mul B h

/-- Interpolate using only the selected columns of the residual jet matrix. -/
theorem right_inverse_of_unit_minor (A : Matrix T X R) (cols : T → X)
    (h : IsUnit (A.submatrix id cols).det) :
    ∃ B : Matrix X T R, A * B = 1 := by
  let B := A.submatrix id cols
  let P := (1 : Matrix X X R).submatrix id cols
  have hP : A * P = B := Matrix.mul_submatrix_one (Equiv.refl X) cols A
  refine ⟨P * B⁻¹, ?_⟩
  rw [← Matrix.mul_assoc, hP]
  exact Matrix.mul_nonsing_inv B h

/-- The matrix identities descend along every homomorphism of coefficient rings.
In particular no flatness hypothesis on a residue ring is needed. -/
theorem splittings_after_map (M : Matrix Y X R) (J : Matrix T Y R)
    (rows : X → Y) (cols : T → X)
    (hm : IsUnit (M.submatrix rows id).det)
    (hj : IsUnit ((J * M).submatrix id cols).det) :
    ∃ (L : Matrix X Y R) (B : Matrix X T R), L * M = 1 ∧ (J * M) * B = 1 ∧
      ∀ φ : R →+* S,
      (L.map φ).mulVecLin.comp (M.map φ).mulVecLin = LinearMap.id ∧
      ((J.map φ).mulVecLin.comp (M.map φ).mulVecLin).comp (B.map φ).mulVecLin =
        LinearMap.id := by
  obtain ⟨L, hL⟩ := left_inverse_of_unit_minor M rows hm
  obtain ⟨B, hB⟩ := right_inverse_of_unit_minor (J * M) cols hj
  refine ⟨L, B, hL, hB, ?_⟩
  intro φ
  constructor
  · rw [← Matrix.mulVecLin_mul, ← Matrix.map_mul, hL, Matrix.map_one _ (map_zero φ)
      (map_one φ), Matrix.mulVecLin_one]
  · rw [← Matrix.mulVecLin_mul, ← Matrix.mulVecLin_mul, ← Matrix.map_mul,
      ← Matrix.map_mul, hB, Matrix.map_one _ (map_zero φ) (map_one φ), Matrix.mulVecLin_one]

/-- The rows of the whole Taylor table are independent of the *saturated*
divisor condition after changing coefficients. The same left inverse from the
original ring computes that condition on every fibre. -/
theorem divisor_and_jets_after_map (M : Matrix Y X R) (J : Matrix T Y R)
    (rows : X → Y) (cols : T → X)
    (hm : IsUnit (M.submatrix rows id).det)
    (hj : IsUnit ((J * M).submatrix id cols).det) (φ : R →+* S) :
    let m := (M.map φ).mulVecLin
    let j := (J.map φ).mulVecLin
    (∃ L : Matrix X Y R, L * M = 1 ∧
      ker m.dualMap = range (LinearMap.id - m.comp (L.map φ).mulVecLin).dualMap) ∧
    Function.Injective j.dualMap ∧ Disjoint (ker m.dualMap) (range j.dualMap) := by
  obtain ⟨L, B, hL, _, h⟩ := splittings_after_map (S := S) M J rows cols hm hj
  exact ⟨⟨L, hL, divisor_kernel_eq_range _ _ (h φ).1⟩, table_independent _ _ _ (h φ).2⟩

/-- Over a local ring the determinant condition can be checked on the special fibre. -/
theorem isUnit_det_of_residue_ne_zero [LocalRing R] (A : Matrix X X R)
    (h : (A.map (LocalRing.residue R)).det ≠ 0) : IsUnit A.det := by
  letI : IsLocalRingHom (LocalRing.residue R) := LocalRing.isLocalRingHom_residue
  apply isUnit_of_map_unit (LocalRing.residue R)
  rw [RingHom.map_det, isUnit_iff_ne_zero]
  exact h

/-- Check both minors on the special fibre. The same two splittings work
on all thickenings, with no choice of minor depending on the ideal. -/
theorem divisor_and_jets_on_thickenings [LocalRing R] (M : Matrix Y X R) (J : Matrix T Y R)
    (rows : X → Y) (cols : T → X)
    (hm : ((M.submatrix rows id).map (LocalRing.residue R)).det ≠ 0)
    (hj : (((J * M).submatrix id cols).map (LocalRing.residue R)).det ≠ 0)
    (I : Ideal R) :
    let m := (M.map (Ideal.Quotient.mk I)).mulVecLin
    let j := (J.map (Ideal.Quotient.mk I)).mulVecLin
    (∃ L : Matrix X Y R, L * M = 1 ∧
      ker m.dualMap = range (LinearMap.id - m.comp (L.map (Ideal.Quotient.mk I)).mulVecLin).dualMap) ∧
    Function.Injective j.dualMap ∧ Disjoint (ker m.dualMap) (range j.dualMap) :=
  divisor_and_jets_after_map M J rows cols (isUnit_det_of_residue_ne_zero _ hm)
    (isUnit_det_of_residue_ne_zero _ hj) (Ideal.Quotient.mk I)

end Matrices

end NewformComparison.Divisor
