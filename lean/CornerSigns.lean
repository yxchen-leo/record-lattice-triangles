module

public import Mathlib.Analysis.Complex.Isometry
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Quantitative separation near a corner of a square

Cross-powers replace the choice of a branch of the argument. On one
side we use the arithmetic chord bound and on the other a bound
inversely proportional to the number of powers.
-/

@[expose] public section
namespace LatticeTriangles.Corner

open Real
set_option autoImplicit false

variable {z w : ℂ} {a j k : ℕ}

/-- In the closed sector about the positive real axis, a small imaginary
part controls distance to the identity. -/
theorem chord (hz : ‖z‖ = 1) (hc : 0 ≤ z.re) : ‖z - 1‖ ≤ 2 * |z.im| := by
  have h := z.sq_norm_sub_sq_re
  rw [hz] at h
  have h₁ := Complex.sq_norm_sub_sq_re (z - 1)
  simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero] at h₁
  have hr := z.re_le_norm.trans hz.le
  nlinarith [sq_abs z.im, mul_nonneg hc (sub_nonneg.mpr hr), abs_nonneg z.im]

theorem near_one (hz : ‖z‖ = 1) (hc : 0 ≤ z.re) (n : ℕ) :
    ‖z^n - 1‖ ≤ n * (2 * |z.im|) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, show z ^ n * z - 1 = (z ^ n - 1) * z + (z - 1) by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, hz, mul_one, Nat.cast_succ, add_mul, one_mul]
    exact add_le_add ih (chord hz hc)

theorem small_powers (hz : ‖z‖ = 1) (hc : 0 ≤ z.re)
    (hs : |z.im| < 1 / (8 * a)) (hk : k ≤ a) (hp : 0 < k) :
    ‖z^k - 1‖ < 1 / 2 ∧ ∃ t : ℝ, 0 < t ∧ (z^k).im = t * z.im := by
  have ha : (0 : ℝ) < a := by exact_mod_cast hp.trans_le hk
  have close : ∀ i : ℕ, i ≤ a → ‖z^i - 1‖ < 1 / 2 := by
    intro i hi
    have h := (lt_div_iff₀ (by positivity : 0 < 8 * (a:ℝ))).mp hs
    refine (near_one hz hc i).trans_lt ?_
    have hi' : (i : ℝ) ≤ a := by exact_mod_cast hi
    nlinarith [mul_le_mul_of_nonneg_right hi' (abs_nonneg z.im)]
  refine ⟨close k hk, ?_⟩
  induction k, hp using Nat.le_induction with
  | base => exact ⟨1, one_pos, by simp⟩
  | succ i hi ih =>
    obtain ⟨t, ht, he⟩ := ih (by omega)
    have hr := (Complex.abs_re_le_norm _).trans_lt (close i (by omega))
    rw [Complex.sub_re, Complex.one_re, abs_lt] at hr
    refine ⟨(z^i).re + t * z.re, by linarith [mul_nonneg ht.le hc], ?_⟩
    rw [pow_succ, Complex.mul_im, he]
    ring

/-- Two representatives of opposite signs cannot both be close when their
cross-powers are either equal or at least one unit apart. -/
theorem separated (hz : ‖z‖ = 1) (hc : 0 ≤ z.re) (hw : ‖w‖ = 1) (hd : 0 ≤ w.re)
    (hpos : 0 < z.im) (hneg : w.im < 0) (hj : j ∈ Finset.Icc 1 a)
    (hk : k ∈ Finset.Icc 1 a) (gap : z^k ≠ w^j → 1 ≤ ‖z^k - w^j‖)
    (hs : |z.im| < 1 / (8 * a)) : 1 / (8 * a) ≤ |w.im| := by
  by_contra! h
  obtain ⟨h₁, t, ht, he⟩ := small_powers hz hc hs (Finset.mem_Icc.mp hk).2 (Finset.mem_Icc.mp hk).1
  obtain ⟨h₂, u, hu, hf⟩ := small_powers hw hd h (Finset.mem_Icc.mp hj).2 (Finset.mem_Icc.mp hj).1
  have hne : z^k ≠ w^j := by
    intro heq
    rw [heq, hf] at he
    exact ((mul_neg_of_pos_of_neg hu hneg).trans (mul_pos ht hpos)).ne he
  have tri := dist_triangle (z^k) 1 (w^j)
  rw [dist_eq_norm, dist_eq_norm, dist_comm, dist_eq_norm] at tri
  linarith only [gap hne, tri, h₁, h₂]

theorem past_edge {c s x y d : ℝ} (h : c ^ 2 + s ^ 2 = 1) (hc : s ≤ c)
    (hs : 0 < s) (hd : d ≤ s) (hx : 3/4 ≤ x) (hy : 1 - d/4 ≤ y) :
    1 < c * y + s * x := by
  have hc₀ := hs.trans_le hc
  have hc₁ : c ≤ 1 := by nlinarith only [h, sq_nonneg s]
  have hsum : 1 < c + s/2 := by
    by_contra! hle
    nlinarith only [h, sq_pos_of_pos hs, mul_le_mul_of_nonneg_right hc hs.le,
      mul_le_mul_of_nonneg_right hle (by positivity : 0 ≤ c + s/2), hle]
  have hcy := mul_le_mul_of_nonneg_left (show 1 - s/4 ≤ y by linarith only [hd, hy]) hc₀.le
  linarith only [hsum, hcy, mul_le_mul_of_nonneg_right hc₁ hs.le, mul_le_mul_of_nonneg_left hx hs.le]

/-- Uniform distances for the two signs. Empty sectors cause no exception. -/
theorem widths {R : ℝ} (hR : 1 ≤ R) (ha : 0 < a) (P : ℂ → Prop)
    (hP : ∀ z, P z → 1 / (2 * R) ≤ |z.im|)
    (hmix : ∀ z w, P z → P w → 0 < z.im → w.im < 0 →
      |z.im| < 1 / (8 * a) → 1 / (8 * a) ≤ |w.im|) :
    ∃ d e : ℝ, 0 < d ∧ d ≤ 1 ∧ 0 < e ∧ e ≤ 1 ∧
      d * e = 1 / (16 * a * R) ∧
      ∀ z, P z → e ≤ z.im ∨ d ≤ -z.im := by
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have h₁ : 0 < 1 / (2 * R) := by positivity
  have h₂ : 0 < 1 / (8 * (a:ℝ)) := by positivity
  have u₁ : 1 / (2 * R) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
  have u₂ : 1 / (8 * (a:ℝ)) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
  by_cases h : ∃ z, P z ∧ 0 < z.im ∧ |z.im| < 1 / (8 * a)
  · obtain ⟨z, hz, hp, ht⟩ := h
    refine ⟨_, _, h₂, u₂, h₁, u₁, by rw [div_mul_div_comm]; ring_nf, ?_⟩
    intro w hw
    rcases lt_or_ge w.im 0 with hn | hn
    · exact Or.inr ((hmix z w hz hw hp hn ht).trans_eq (abs_of_neg hn))
    · exact Or.inl ((hP w hw).trans_eq (abs_of_nonneg hn))
  · refine ⟨_, _, h₁, u₁, h₂, u₂, by rw [div_mul_div_comm]; ring_nf, ?_⟩
    intro z hz
    rcases lt_or_ge 0 z.im with hp | hp
    · exact Or.inl (le_of_not_gt fun ht => h ⟨z, hz, hp, by rwa [abs_of_pos hp]⟩)
    · exact Or.inr ((hP z hz).trans_eq (abs_of_nonpos hp))

end LatticeTriangles.Corner
