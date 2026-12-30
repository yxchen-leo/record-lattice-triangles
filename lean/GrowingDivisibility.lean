module

public import GrowingRemoval
public import GridIdentity
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Divisibility by growing integers (Theorem 7.2)

Both grid errors are controlled at the larger argument n. The gain
beats their sum before the argument by contradiction uses the strict
record predicate. The statements include a common threshold for all
divisors in the range, and the two pointwise consequences.
-/

@[expose] public section
namespace LatticeTriangles.Growing

open Real Weight Squares Finset Filter OMA.S_oeis_a372916
set_option autoImplicit false

variable {x y r R L : ℝ} {m n p a : ℕ}

/-- A single upper envelope at y handles both the original grid and
the earlier comparison grid. -/
theorem error_envelope (hx : 1 ≤ x) (hxy : x ≤ y) (hy : 1 ≤ log y) :
    discrepancy x + 2*x*(1+log (2*x)) ≤ 200 * y^((1:ℝ)/3) * y * log y := by
  have h₁ := hx.trans hxy
  have hr := Real.one_le_rpow h₁ (by norm_num : (0:ℝ) ≤ 1/3)
  have hl := Real.log_le_log (by positivity) hxy
  have h₂ : (2*x)^((1:ℝ)/3) ≤ 2 * y^((1:ℝ)/3) := by
    rw [Real.mul_rpow (by norm_num) (by positivity)]
    exact mul_le_mul (Real.rpow_le_self_of_one_le (by norm_num) (by norm_num))
      (Real.rpow_le_rpow (by positivity) hxy (by norm_num)) (by positivity) (by norm_num)
  have h₃ : 1+log (2*x) ≤ 3*log y := by
    rw [Real.log_mul (by norm_num) (by positivity)]
    linarith only [Real.log_two_lt_d9,hl,hy]
  have h₄ : 7 + 3*log x ≤ 10 * log y := by linarith
  have hx₁ := Real.log_nonneg hx
  have hx₂ := Real.log_nonneg (by linarith : 1 ≤ 2*x)
  have h₅ : discrepancy x ≤ 9 * (2 * y^((1:ℝ)/3)) * y * (10 * log y) := by
    simp only [discrepancy, Nat.cast_ofNat]
    gcongr
  have h₆ : 2*x*(1+log (2*x)) ≤ 2*y*(3*log y) := by gcongr
  linarith only [h₅, h₆, mul_le_mul_of_nonneg_right hr (by positivity : 0 ≤ y*log y),
    show 0 ≤ y*log y by positivity]

theorem error_budget (hR : 20 ≤ R) (hL : 1000000000 ≤ L) (hy : 1 ≤ y)
    (he : log y = R*(5*L)) :
    200 * y^((1:ℝ)/3) * y * log y ≤ y^2 * (2/R) := by
  let r := y^((1:ℝ)/3)
  have hr : 0 < r := by unfold r; positivity
  have hc : r^3 = y := by
    unfold r
    rw [← Real.rpow_mul_natCast (by positivity)]
    norm_num
  have hu : log y ≤ 3*r := by
    have ht := Real.log_le_self hr.le
    rw [← hc, Real.log_pow, Nat.cast_ofNat]
    exact mul_le_mul_of_nonneg_left ht (by norm_num)
  have hv : 300*R ≤ r := by
    linarith only [hu, he, mul_le_mul_of_nonneg_left hL (by positivity : 0 ≤ R), hR]
  change 200*r*y*log y ≤ _
  field_simp
  linarith only [hc, mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ r*R),
    mul_le_mul_of_nonneg_left hv (sq_nonneg r)]

theorem uniform_error (hR : 20 ≤ R) (hL : 1000000000 ≤ L) (he : log n = R*(5*L))
    (hm : 3 ≤ m) (hle : m ≤ n) :
    |(2:ℝ)*triangleCount m - (m:ℝ)^2*mainWeight splitArea zetaTwo m| ≤ (n:ℝ)^2 * (2/R) := by
  have hx : (1:ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
  have hxy : (m:ℝ) ≤ n := by exact_mod_cast hle
  have hy : 1 ≤ log n := by rw [he]; nlinarith
  exact (grid_error Marks.marked_estimate m hm).trans
    ((error_envelope hx hxy hy).trans (error_budget hR hL (hx.trans hxy) he))

theorem net_factor {d : ℝ} (hd : 0 ≤ d) (hu : d ≤ 1/10) :
    1+4*d ≤ (1-d)^3*(1+10*d) := by
  have h : 1-3*d ≤ (1-d)^3 := by
    linarith only [mul_nonneg (sq_nonneg d) (by linarith : 0 ≤ 3-d)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h (by positivity))
  linarith only [mul_le_mul_of_nonneg_left hu hd]

theorem main_comparison {d v w : ℝ} (hd : 0 < d) (hu : d ≤ 1/10)
    (hx : 0 < x) (hy : (1-d)*x ≤ y) (hv : 9/10 < v)
    (hw : (1+10*d)*((1-d)*v) ≤ w) :
    x^2*v + 2*(x^2*d) < y^2*w := by
  have ht : 0 < 1-d := by linarith
  have hv' : 0 < v := by linarith
  have h := mul_le_mul (pow_le_pow_left₀ (by positivity) hy 2) hw (by positivity) (by positivity)
  refine lt_of_lt_of_le ?_ h
  have h₁ := mul_le_mul_of_nonneg_right (net_factor hd.le hu) (by positivity : 0 ≤ x^2*v)
  linarith only [h₁, mul_lt_mul_of_pos_left hv (by positivity : 0 < x^2*d),
    show 0 < x^2*d by positivity]

/-- Both errors fit strictly inside the improvement of the main term. -/
theorem beaten (hn : 6 ≤ n) (hR : 20 ≤ R) (hL : 1000000000 ≤ L)
    (he : log n = R*(5*L)) (hy : log (log n) ≤ L) (h₂ : 2 ≤ log (log n))
    (hp : p.Prime) (h : (p:ℝ)^a ≤ cutoff (log n) L) (hm : ¬p^a ∣ n) :
    ∃ m < n, triangleCount n < triangleCount m := by
  have hn' : 0 < n := by omega
  obtain ⟨m,hm',hlt,hsize,hw⟩ := competitor hn' hR hL he hy h₂ hp h hm
  have hd : 2/R ≤ 1/10 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  have hg : 3 ≤ m := by
    have h₁ : (6:ℝ) ≤ n := by exact_mod_cast hn
    have h₂' : (3:ℝ) ≤ m := by
      linarith only [hsize, h₁, mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg (α := ℝ) n)]
    exact_mod_cast h₂'
  have hu : (1+10*(2/R))*((1-2/R)*mainWeight splitArea zetaTwo n) ≤
      mainWeight splitArea zetaTwo m := by
    rw [show 10*(2/R) = 20/R by ring, mainWeight, mainWeight,
      ← mul_div_assoc, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right hw zeta_bounds.1.le
  have hi := main_comparison (by positivity) hd (by positivity) hsize
    (lower splitArea_admissible hn') hu
  have hj := (abs_le.mp (uniform_error hR hL he hg hlt.le)).1
  have hk := (abs_le.mp (uniform_error hR hL he (by omega) (le_refl n))).2
  refine ⟨m,hlt,?_⟩
  exact_mod_cast (show (triangleCount n:ℝ) < triangleCount m by linarith only [hi, hj, hk])

theorem log_room (hy : 0 < y) (hl : 1000000000 ≤ 1+log y) :
    20 ≤ y / (5*(1+log y)) := by
  have hu := Real.log_le_self (Real.sqrt_nonneg y)
  rw [Real.log_sqrt hy.le] at hu
  have hv : 1+log y ≤ 3 * √y := by linarith
  rw [le_div_iff₀ (by positivity)]
  nlinarith only [Real.sq_sqrt hy.le, hv, hl]

/-- The real cutoff before flooring. -/
noncomputable def X (n : ℕ) : ℝ := cutoff (log n) (1 + log (log n))

theorem log_index : Tendsto (fun n : ℕ => log n) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

/-- An explicit sufficient condition. No claim of numerical sharpness
is made for the threshold on the iterated logarithm. -/
theorem divides_of_large_log (hn : 6 ≤ n) (hl : 1000000000 ≤ 1+log (log n))
    (hr : IsRecord n) {d : ℕ} (hd : 1 ≤ d) (hu : (d:ℝ) ≤ X n) : d ∣ n := by
  have hY := Real.log_pos (by exact_mod_cast (by omega : 1 < n) : (1:ℝ) < n)
  apply (Nat.dvd_iff_prime_pow_dvd_dvd n d).mpr
  intro p a hp ha
  have h : (p:ℝ)^a ≤ X n := le_trans
    (by exact_mod_cast Nat.le_of_dvd hd ha : (p:ℝ)^a ≤ d) hu
  by_contra hm
  obtain ⟨m, hlt, hgt⟩ := beaten hn (log_room hY hl) hl
    (div_mul_cancel₀ _ (by positivity)).symm (by linarith) (by linarith) hp h hm
  exact (hr m hlt).not_ge hgt.le

/-- Theorem 7.2, with a common cutoff for all divisors at each index. -/
theorem growing_lcm :
    ∀ᶠ n : ℕ in atTop, IsRecord n → Nat.lcmUpto ⌊X n⌋₊ ∣ n := by
  have he : ∀ᶠ n : ℕ in atTop, 1000000000 ≤ log (log n) :=
    (Real.tendsto_log_atTop.comp log_index).eventually_ge_atTop _
  filter_upwards [eventually_ge_atTop 6, he] with n hn hl hr
  have hY := Real.log_pos (by exact_mod_cast (by omega : 1 < n) : (1:ℝ) < n)
  have hX : 0 ≤ X n := by unfold X cutoff; positivity
  apply Finset.lcm_dvd
  intro d hd
  obtain ⟨hl', hu⟩ := mem_Icc.mp hd
  exact divides_of_large_log hn (by linarith) hr hl'
    ((Nat.cast_le.mpr hu).trans (Nat.floor_le hX))

theorem cutoff_dominates {θ : ℝ} (hθ : θ < 2/3) :
    ∀ᶠ y : ℝ in atTop, y^θ ≤ cutoff y (1+log y) := by
  have h := isLittleO_log_rpow_rpow_atTop 4 (sub_pos.mpr hθ)
  filter_upwards [eventually_ge_atTop 1, Real.tendsto_log_atTop.eventually_ge_atTop 1,
    h.bound (by norm_num : (0:ℝ) < 1/16)] with y hy hl hu
  simp only [Real.norm_eq_abs, Real.rpow_ofNat, abs_of_nonneg (by positivity : 0 ≤ (log y)^4),
    abs_of_nonneg (by positivity : 0 ≤ y^((2:ℝ)/3-θ))] at hu
  have h₁ : (1+log y)^4 ≤ y^((2:ℝ)/3-θ) := by
    have h₂ := pow_le_pow_left₀ (by positivity) (by linarith : 1+log y ≤ 2*log y) 4
    linarith only [h₂, hu]
  simp only [cutoff, Nat.cast_ofNat]
  rw [le_div_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_left h₁ (by positivity)).trans_eq ?_
  rw [← Real.rpow_add (by positivity), add_sub_cancel]

theorem X_atTop : Tendsto X atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).comp log_index)
  exact log_index.eventually (cutoff_dominates (by norm_num : (1:ℝ)/2 < 2/3))

theorem growing_divisors :
    ∀ᶠ n : ℕ in atTop, IsRecord n → ∀ d : ℕ, 1 ≤ d → (d:ℝ) ≤ X n → d ∣ n := by
  filter_upwards [growing_lcm] with n h hr d hd hu
  have ht : d ∣ Nat.lcmUpto ⌊X n⌋₊ := Finset.dvd_lcm (f := id)
    (show d ∈ Icc 1 ⌊X n⌋₊ from mem_Icc.mpr ⟨hd, Nat.le_floor hu⟩)
  exact ht.trans (h hr)

/-- The threshold depends on θ, not on the auxiliary divisor. -/
theorem log_power_divisors {θ : ℝ} (hθ : θ < 2/3) :
    ∀ᶠ n : ℕ in atTop, IsRecord n → ∀ d : ℕ, 1 ≤ d → (d:ℝ) ≤ (log n)^θ → d ∣ n := by
  filter_upwards [growing_divisors, log_index.eventually (cutoff_dominates hθ)]
    with n h hu hr d hd hd'
  exact h hr d hd (hd'.trans hu)

theorem fixed_divisor {d : ℕ} (hd : 0 < d) :
    ∀ᶠ n : ℕ in atTop, IsRecord n → d ∣ n := by
  filter_upwards [growing_divisors, X_atTop.eventually_ge_atTop d] with n h hu hr
  exact h hr d hd hu

end LatticeTriangles.Growing
