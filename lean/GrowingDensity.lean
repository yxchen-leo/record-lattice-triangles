module

public import GrowingDivisibility
public import Sequence

/-!
# The number of records (Corollary 7.3)

For m between √n and n, a common lcm divides every record. The lower
bound on its logarithm is the central binomial coefficient estimate
in Mathlib. We retain the existing convention for the count at zero.
-/

@[expose] public section
namespace LatticeTriangles.Growing

open Finset Real Filter OMA.S_oeis_a372916
open scoped Topology Classical Asymptotics
set_option autoImplicit false

variable {x : ℝ} {m n d : ℕ}

/-- The record sequence is infinite, so this also gives a statement
indexed by record number with no implication in its conclusion. -/
theorem indexed_lcm :
    ∀ᶠ j : ℕ in atTop, Nat.lcmUpto ⌊X (Nat.nth IsRecord j)⌋₊ ∣ Nat.nth IsRecord j := by
  filter_upwards [nth_strictMono.tendsto_atTop.eventually growing_lcm] with j h
  exact h (nth_record j)

theorem compare_cutoffs (hm : 1 ≤ log m) (hs : √(n:ℝ) ≤ m) (hmn : m ≤ n) :
    X n / 2 ≤ X m := by
  have hm' : 0 < (m:ℝ) := lt_of_lt_of_le (by linarith : 0 < log m)
    (Real.log_le_self (by positivity))
  have h₁ := Real.log_le_log hm' (Nat.cast_le.mpr hmn)
  have h₂ := Real.log_le_log (by positivity : 0 < log m) h₁
  have h₃ := (Real.log_le_log (lt_of_lt_of_le hm' (Nat.cast_le.mpr hmn))
    (Real.sqrt_le_iff.mp hs).2)
  rw [Real.log_pow, Nat.cast_ofNat] at h₃
  have hn : 1 ≤ log n := hm.trans h₁
  have h₄ : (log n)^((2:ℝ)/3) ≤ 2 * (log m)^((2:ℝ)/3) := by
    refine (Real.rpow_le_rpow (by positivity) h₃ (by norm_num : (0:ℝ) ≤ 2/3)).trans ?_
    rw [Real.mul_rpow (by norm_num) (by positivity)]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_self_of_one_le (by norm_num) (by norm_num))
      (by positivity)
  simp only [X, cutoff, Nat.cast_ofNat]
  rw [div_le_iff₀ (by norm_num : (0:ℝ) < 2), div_mul_eq_mul_div,
    mul_comm _ (2:ℝ)]
  have h₅ := Real.log_nonneg hm
  gcongr

theorem common_divisor :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, √(n:ℝ) ≤ m → m ≤ n → IsRecord m →
      Nat.lcmUpto ⌊X n / 2⌋₊ ∣ m := by
  obtain ⟨N,hN⟩ := eventually_atTop.1
    (growing_lcm.and (log_index.eventually_ge_atTop 1))
  have ht : Tendsto (fun n : ℕ => √(n:ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually_ge_atTop N] with n hn m hs hmn hr
  obtain ⟨h₁,h₂⟩ := hN m (by exact_mod_cast hn.trans hs)
  refine dvd_trans ?_ (h₁ hr)
  apply Finset.lcm_dvd
  intro i hi
  exact Finset.dvd_lcm (f := id) (show i ∈ Icc 1 ⌊X m⌋₊ from
    mem_Icc.mpr ⟨(mem_Icc.mp hi).1, (mem_Icc.mp hi).2.trans
      (Nat.floor_mono (compare_cutoffs h₂ hs hmn))⟩)

theorem count_by_multiples (hd : 0 < d)
    (h : ∀ m : ℕ, √(n:ℝ) ≤ m → m ≤ n → IsRecord m → d ∣ m) :
    (priorRecordCount (n+1):ℝ) ≤ √(n:ℝ) + 1 + n/(d:ℝ) := by
  let s := (Icc 1 (n/d)).image (fun j => d*j)
  have sub : (range (n+1)).filter IsRecord ⊆ range (⌊√(n:ℝ)⌋₊+1) ∪ s := by
    intro m hm
    obtain ⟨hle,hr⟩ := mem_filter.mp hm
    have hmn := Nat.le_of_lt_succ (mem_range.mp hle)
    rcases le_or_gt (m:ℝ) √(n:ℝ) with hs | hs
    · exact mem_union_left _ (mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hs)))
    · have hm' : 0 < m := by exact_mod_cast lt_of_le_of_lt (Real.sqrt_nonneg _) hs
      have he := h m hs.le hmn hr
      exact mem_union_right _ (mem_image.mpr ⟨m/d, mem_Icc.mpr
        ⟨Nat.div_pos (Nat.le_of_dvd hm' he) hd, Nat.div_le_div_right hmn⟩, Nat.mul_div_cancel' he⟩)
  have hc : s.card ≤ n/d := card_image_le.trans (by simp [Nat.card_Icc])
  have hu := (card_le_card sub).trans (card_union_le _ _)
  rw [card_range] at hu
  have hv : priorRecordCount (n+1) ≤ ⌊√(n:ℝ)⌋₊ + 1 + n/d :=
    hu.trans (Nat.add_le_add_left hc _)
  refine le_trans (by exact_mod_cast hv : (priorRecordCount (n+1):ℝ) ≤
    (⌊√(n:ℝ)⌋₊:ℝ) + 1 + (↑(n/d):ℝ)) ?_
  exact add_le_add (add_le_add_left (Nat.floor_le (Real.sqrt_nonneg _)) _) Nat.cast_div_le

theorem lcm_size (hx : 512 ≤ x) :
    x/16 ≤ log (Nat.lcmUpto ⌊x/2⌋₊) := by
  let d := ⌊x/2⌋₊
  have h : x/2 < (d:ℝ)+1 := Nat.lt_floor_add_one _
  have hd : 128 ≤ (d:ℝ) := by linarith
  have ht := Real.log_le_self (Real.sqrt_nonneg ((d:ℝ)+1))
  rw [Real.log_sqrt (by positivity)] at ht
  have hs : √((d:ℝ)+1) ≤ (d:ℝ)/8 := by
    rw [Real.sqrt_le_iff]
    exact ⟨by positivity, by nlinarith⟩
  have hu := Chebyshev.psi_ge d
  rw [Chebyshev.psi_eq_log_lcmUpto] at hu
  refine le_trans ?_ hu
  linarith only [h, hd, ht, hs, mul_le_mul_of_nonneg_left (show 1/2 ≤ log 2 by
    linarith [Real.log_two_gt_d9]) (Nat.cast_nonneg (α := ℝ) d)]

theorem X_le (h : 1 ≤ log n) : X n ≤ log n := by
  have hl := Real.log_nonneg h
  simp only [X, cutoff, Nat.cast_ofNat]
  exact (div_le_self (by positivity : 0 ≤ (log n)^((2:ℝ)/3))
    (one_le_pow₀ (le_add_of_nonneg_right hl) : 1 ≤ (1+log (log n))^4)).trans
    (Real.rpow_le_self_of_one_le h (by norm_num))

theorem sqrt_error (hn : 1 ≤ (n:ℝ)) (h : 1 ≤ log n) :
    √(n:ℝ) ≤ (n:ℝ) * exp (-(X n / 16)) := by
  rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
  have hs : exp (X n / 16) ≤ √(n:ℝ) := by
    rw [← Real.le_log_iff_exp_le (by positivity), Real.log_sqrt (by positivity)]
    linarith [X_le h]
  exact (mul_le_mul_of_nonneg_left hs (Real.sqrt_nonneg _)).trans_eq
    (Real.mul_self_sqrt (by positivity))

/-- Corollary 7.3 with explicit constants. The count includes index 0
and index n itself when it is a record. -/
theorem record_bound :
    ∀ᶠ n : ℕ in atTop,
      (priorRecordCount (n+1):ℝ) ≤ 3 * n * exp (-(X n/16)) := by
  filter_upwards [common_divisor, X_atTop.eventually_ge_atTop 512,
    log_index.eventually_ge_atTop 1, eventually_ge_atTop 1] with n hc hx h hn
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  let d := Nat.lcmUpto ⌊X n/2⌋₊
  have hd : 0 < d := Nat.lcmUpto_pos _
  have hv : (n:ℝ)/d ≤ n * exp (-(X n/16)) := by
    rw [Real.exp_neg, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left (by positivity) (Real.exp_pos _)
      ((Real.le_log_iff_exp_le (by positivity : 0 < (d:ℝ))).mp (lcm_size hx))
  have ht := count_by_multiples hd hc
  have hs := sqrt_error hn' h
  linarith only [hv, ht, hs, Real.one_le_sqrt.mpr hn']

theorem record_bigO :
    ∃ c : ℝ, 0 < c ∧
      (fun n : ℕ => (priorRecordCount (n+1):ℝ)) =O[atTop] fun n => (n:ℝ) * exp (-c * X n) := by
  refine ⟨1/16, by norm_num, Asymptotics.IsBigO.of_bound 3 ?_⟩
  filter_upwards [record_bound] with n h
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    abs_of_nonneg (by positivity), ← mul_assoc, show -(1/16)*X n = -(X n/16) by ring]
  exact h

theorem density_zero :
    Tendsto (fun n : ℕ => (priorRecordCount (n+1):ℝ)/n) atTop (𝓝 0) := by
  have ht : Tendsto (fun n : ℕ => 3 * exp (-(X n/16))) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (X_atTop.atTop_div_const (by norm_num : (0:ℝ) < 16))).const_mul 3
  refine squeeze_zero' (Eventually.of_forall fun _ => by positivity) ?_ ht
  filter_upwards [record_bound, eventually_gt_atTop 0] with n h hn
  rw [div_le_iff₀ (by positivity)]
  exact h.trans_eq (by ring)

end LatticeTriangles.Growing
