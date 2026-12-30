module

public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Data.Nat.Totient
public import Mathlib.Analysis.SumIntegralComparisons
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# An elementary totient estimate

A finite Euler product and the integral test suffice. The exponent
three only has to be uniform in the divisor t of the record index.
No zero-free region or infinite product estimate is required.
-/

@[expose] public section
namespace LatticeTriangles.Growing

open Finset Real
set_option autoImplicit false

variable {Y L δ x : ℝ} {t p : ℕ}

/-- Finite integral test, with the contribution at one kept separate. -/
theorem series_bound (ht : 1 ≤ t) (hδ : 0 < δ) :
    ∑ k ∈ Ico 1 (t+1), (k:ℝ) ^ (-1-δ) ≤ 1 + 1/δ := by
  rw [sum_eq_sum_Ico_succ_bot (by omega : 1 < t+1), Nat.cast_one, Real.one_rpow,
    ← sum_Ico_add' (fun k : ℕ => (k:ℝ)^(-1-δ)) 1 t 1]
  apply add_le_add_right
  have hanti : AntitoneOn (fun x : ℝ => x ^ (-1-δ)) (Set.Icc ((1:ℕ):ℝ) (t:ℝ)) := by
    intro x hx y _ hxy
    exact Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le (by norm_num) hx.1) hxy (by linarith)
  refine (hanti.sum_le_integral_Ico ht).trans ?_
  have ht' : 1 ≤ (t:ℝ) := by exact_mod_cast ht
  rw [Nat.cast_one, integral_rpow (.inr ⟨by linarith, by simp [Set.uIcc_of_le ht']⟩),
    Real.one_rpow, show (-1:ℝ)-δ+1 = -δ by ring, div_neg, ← neg_div, neg_sub]
  exact div_le_div_of_nonneg_right (sub_le_self _ (by positivity)) hδ.le

/-- Every term in the expanded product occurs once in the finite series,
by unique factorization of a squarefree divisor. -/
theorem euler_bound (ht : 0 < t) (hδ : 0 < δ) :
    ∏ p ∈ t.primeFactors, (1 + (p:ℝ)^(-1-δ)) ≤ 1 + 1/δ := by
  let f := fun s : Finset ℕ => ∏ p ∈ s, p
  have rev {s : Finset ℕ} (hs : s ∈ t.primeFactors.powerset) :
      (f s).primeFactors = s :=
    Nat.primeFactors_prod fun _ hp => Nat.prime_of_mem_primeFactors (mem_powerset.mp hs hp)
  have hinj : Set.InjOn f ↑t.primeFactors.powerset :=
    fun _ hu _ hv he => (rev hu).symm.trans ((congrArg Nat.primeFactors he).trans (rev hv))
  have sub : t.primeFactors.powerset.image f ⊆ Ico 1 (t+1) := by
    intro i hi
    obtain ⟨s, hs, rfl⟩ := mem_image.mp hi
    have hdiv := (prod_dvd_prod_of_subset s _ (fun p => p) (mem_powerset.mp hs)).trans
      (Nat.prod_primeFactors_dvd t)
    exact mem_Ico.mpr ⟨Nat.pos_of_dvd_of_pos hdiv ht, Nat.lt_succ_of_le (Nat.le_of_dvd ht hdiv)⟩
  refine le_trans ?_ (series_bound ht hδ)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => by positivity)
  rw [sum_image hinj, prod_one_add]
  refine le_of_eq (sum_congr rfl fun s _ => ?_)
  rw [Real.finsetProd_rpow s (fun p : ℕ => (p:ℝ)) (by intros; positivity), ← Nat.cast_prod]

theorem small_factor (hx : 2 ≤ x) (hxy : x ≤ Y) (hL : log Y ≤ L) (hl : 1 ≤ L) :
    1 + 2/x ≤ (1+x^(-1 - 1/(4*L)))^3 := by
  have hx' : 0 < x := by linarith
  have hu : x^(1/(4*L)) ≤ 3/2 := by
    rw [Real.rpow_def_of_pos hx', ← mul_div_assoc, mul_one]
    have he : log x / (4*L) ≤ 1/4 :=
      (div_le_iff₀ (by positivity)).mpr (by linarith [Real.log_le_log hx' hxy])
    exact (Real.exp_le_exp.mpr he).trans
      ((Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num : (1:ℝ)/4 < 1)).trans
        (by norm_num))
  let u := x^(-1 - 1/(4*L))
  have h : 2/x ≤ 3*u := by
    dsimp [u]
    rw [Real.rpow_sub hx', Real.rpow_neg_one]
    field_simp
    linarith
  have hu' : 0 < u := by unfold u; positivity
  change 1 + 2/x ≤ (1+u)^3
  linarith only [h, sq_nonneg u, pow_pos hu' 3]

theorem local_factor (hx : 2 ≤ x) (hY : 0 < Y) (hy : 2 ≤ log Y) (hL : log Y ≤ L) :
    x / (x-1) ≤ (1+x^(-1 - 1/(4*L)))^3 * x^(1/Y) := by
  have hx' : 0 < x := by linarith
  have h : x / (x-1) ≤ 1 + 2/x := by
    have ht : 0 < x - 1 := by linarith
    field_simp
    linarith
  refine h.trans ?_
  rcases le_total x Y with he | he
  · exact (small_factor hx he hL (by linarith)).trans
      (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow (by linarith) (by positivity)))
  · have h₂ : 2/x ≤ log x / Y :=
      div_le_div₀ (Real.log_nonneg (by linarith)) (hy.trans (Real.log_le_log hY he)) hY he
    refine le_trans ?_ (le_mul_of_one_le_left (by positivity)
      (one_le_pow₀ (le_add_of_nonneg_right (by positivity))))
    rw [Real.rpow_def_of_pos hx', ← mul_div_assoc, mul_one, add_comm]
    exact (add_le_add_left h₂ _).trans (Real.add_one_le_exp _)

theorem totient_ratio (ht : 0 < t) :
    (t:ℝ) / t.totient = ∏ p ∈ t.primeFactors, (p:ℝ) / (p-1 : ℝ) := by
  rw [prod_div_distrib]
  have he : ∏ p ∈ t.primeFactors, ((p:ℝ)-1) =
      ((∏ p ∈ t.primeFactors, (p-1) : ℕ) : ℝ) := by
    rw [Nat.cast_prod]
    exact prod_congr rfl fun p hp => by rw [Nat.cast_sub (Nat.pos_of_mem_primeFactors hp), Nat.cast_one]
  rw [he, ← Nat.cast_prod]
  have hm : 0 < ∏ p ∈ t.primeFactors, (p-1) :=
    prod_pos fun _ hp => Nat.sub_pos_of_lt (Nat.prime_of_mem_primeFactors hp).one_lt
  have := Nat.totient_pos.mpr ht
  rw [div_eq_div_iff (by positivity) (by positivity), mul_comm (↑(∏ i ∈ t.primeFactors, i) : ℝ)]
  exact_mod_cast (Nat.totient_mul_prod_primeFactors t).symm

/-- Uniform lower bound for the probability of the zero-exponent event.
Here `Y` can be any upper bound on `log t` with `log Y ≥ 2`. -/
theorem totient_bound (ht : 0 < t) (hY : 0 < Y) (hy : 2 ≤ log Y)
    (hL : log Y ≤ L) (hty : log t ≤ Y) :
    (t:ℝ) ≤ 512 * L^3 * t.totient := by
  have hL' : 1 ≤ L := by linarith
  have hprod := Nat.le_of_dvd ht (Nat.prod_primeFactors_dvd t)
  have hu : (∏ p ∈ t.primeFactors, (p:ℝ) ^ (1/Y)) ≤ 3 := by
    rw [Real.finsetProd_rpow _ (fun p : ℕ => (p:ℝ)) (by intros; positivity), ← Nat.cast_prod]
    have htu := Real.rpow_le_rpow (by positivity : (0:ℝ) ≤ (↑(∏ p ∈ t.primeFactors, p) : ℝ))
      (show (↑(∏ p ∈ t.primeFactors, p) : ℝ) ≤ (t:ℝ) by exact_mod_cast hprod)
      (by positivity : 0 ≤ 1/Y)
    refine htu.trans ?_
    rw [Real.rpow_def_of_pos (by positivity), ← mul_div_assoc, mul_one]
    exact (Real.exp_le_exp.mpr (div_le_one_of_le₀ hty hY.le)).trans (by linarith [Real.exp_one_lt_d9])
  have hem := euler_bound ht (by positivity : 0 < 1 / (4 * L))
  rw [one_div_one_div] at hem
  have hφ : (0:ℝ) < t.totient := by exact_mod_cast Nat.totient_pos.mpr ht
  rw [← div_le_iff₀ hφ, totient_ratio ht]
  have h₂ (p : ℕ) (hp : p ∈ t.primeFactors) : (2:ℝ) ≤ p := by
    exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
  refine (prod_le_prod₀ (fun p hp => div_nonneg (Nat.cast_nonneg _)
    (sub_nonneg.mpr (by linarith [h₂ p hp]))) (fun p hp => local_factor (h₂ p hp) hY hy hL)).trans ?_
  rw [prod_mul_distrib, prod_pow]
  have hv := hem.trans (show 1 + 4*L ≤ 5*L by linarith)
  refine (mul_le_mul (pow_le_pow_left₀ (by positivity) hv 3) hu (by positivity) (by positivity)).trans ?_
  linarith only [show 0 < L^3 by positivity]

end LatticeTriangles.Growing
