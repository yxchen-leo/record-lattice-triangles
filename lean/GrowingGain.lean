module

public import CornerGain
public import GrowingTotient
public import WeightMain

/-!
# Gain from inserting one prime

All constants are explicit in terms of Y and L. For split primes the
summand indexed by 1 alone is sufficient. For the other primes we
account for the possible extra factor 2 in the argument of the weight.
-/

@[expose] public section
namespace LatticeTriangles.Growing

open Real Weight Squares Finset
set_option autoImplicit false

variable {Y L B : ℝ} {n b p a t e : ℕ}

noncomputable def cutoff (Y L : ℝ) : ℝ := Y ^ ((↑(2:ℕ) : ℝ) / ↑(3:ℕ)) / L^4

theorem cutoff_budget (hY : 0 < Y) (hL : 0 < L) (hB : 0 ≤ B) (h : B ≤ cutoff Y L) :
    B * √B * L^6 ≤ Y := by
  have hu := pow_le_pow_left₀ (by positivity) ((le_div_iff₀ (by positivity : 0 < L^4)).mp h) 3
  rw [← Real.rpow_mul_natCast hY.le] at hu
  norm_num [show (2:ℝ)/3 * 3 = 2 by norm_num] at hu
  apply le_of_sq_le_sq _ hY.le
  rw [mul_pow, mul_pow, Real.sq_sqrt hB]
  convert hu using 1
  ring

theorem small_budget (hY : 0 < Y) (hL : 10 ≤ L) (hB : 1 ≤ B) (h : B ≤ cutoff Y L) :
    B * (5 * L) ≤ Y := by
  have hl : 1 ≤ L := by linarith
  have h₁ : 5 * L ≤ L^6 := by
    refine le_trans ?_ (pow_le_pow_right₀ hl (by decide : 2 ≤ 6))
    nlinarith
  exact le_trans (mul_le_mul (le_mul_of_one_le_right (by positivity)
    (Real.one_le_sqrt.mpr hB)) h₁ (by positivity) (by positivity))
    (cutoff_budget hY (by positivity) (by positivity) h)

theorem exponent_bound (hY : 0 < Y) (hL : 10 ≤ L) (hy : log Y ≤ L)
    (hp : p.Prime) (h : (p:ℝ)^a ≤ cutoff Y L) : (a:ℝ) ≤ 2 * L := by
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have h₁ : (1:ℝ) ≤ (p:ℝ)^a := one_le_pow₀ (by linarith)
  have h₂ : (p:ℝ)^a ≤ Y :=
    (le_mul_of_one_le_right (by positivity) (by linarith : 1 ≤ 5 * L)).trans (small_budget hY hL h₁ h)
  have hu := (Real.log_le_log (by positivity) h₂).trans hy
  rw [Real.log_pow] at hu
  have h₃ : 1/2 ≤ log (p:ℝ) :=
    le_trans (by linarith [Real.log_two_gt_d9] : (1:ℝ)/2 ≤ log 2)
      (Real.log_le_log (by norm_num) hp')
  linarith only [hu, mul_le_mul_of_nonneg_left h₃ (Nat.cast_nonneg (α := ℝ) a)]

theorem split_budget (hY : 0 < Y) (hL : 1000000000 ≤ L) (hy : log Y ≤ L)
    (hp : p.Prime) (hs : p % 4 = 1) (ha : 1 ≤ a) (h : (p:ℝ)^a ≤ cutoff Y L) :
    100*L/Y * (p:ℝ)^a * 2 * (512 * L^3) ≤ splitArea (p^a) - splitArea (p^(a-1)) := by
  refine le_trans ?_ (Corner.splitArea_gain hp hs ha)
  have hp' := hp.pos
  have hu := exponent_bound hY (by linarith) hy hp h
  have hv := cutoff_budget hY (by positivity) (by positivity) h
  field_simp
  have hq : 104857600 * (a:ℝ) ≤ L^2 := by nlinarith only [hu, hL]
  linarith only [hv, mul_le_mul_of_nonneg_right hq
    (by positivity : 0 ≤ L^4 * (p:ℝ)^a * √((p:ℝ)^a))]

theorem first_summand (hp : p.Prime) (ht : 0 < t) (hc : p.Coprime t) (e : ℕ) :
    (t.totient:ℝ) * (splitArea (p^(e+1)) - splitArea (p^e)) ≤
      (p:ℝ)^(e+1) * (average splitArea (p^(e+1)*t) - average splitArea (p^e*t)) * t := by
  have he (j : ℕ) :
      weightedSum splitArea (p^j*t) = (p:ℝ)^j * t * average splitArea (p^j*t) := by
    have := hp.pos
    unfold average
    push_cast
    field_simp
  have heq := increment splitArea hp ht hc e
  rw [he (e+1), he e, pow_succ (p:ℝ)] at heq
  have h := single_le_sum (f := fun d => ((t/d).totient:ℝ) *
      (splitArea (p^(e+1)*d) - splitArea (p^e*d))) (s := t.divisors)
      (fun d hd => mul_nonneg (by positivity) (sub_nonneg.mpr
        (splitArea_admissible.2 _ _ (mul_pos (pow_pos hp.pos _) (Nat.pos_of_mem_divisors hd))
          (mul_dvd_mul (pow_dvd_pow p (Nat.le_succ e)) (dvd_refl d)))))
      (Nat.one_mem_divisors.mpr ht.ne')
  rw [← heq, Nat.div_one, mul_one, mul_one] at h
  rw [pow_succ (p:ℝ)]
  linarith only [h]

theorem average_gain (hY : 0 < Y) (hL : 1000000000 ≤ L) (hy : log Y ≤ L) (h₂ : 2 ≤ log Y)
    (hp : p.Prime) (hs : p % 4 = 1) (ht : 0 < t) (hc : p.Coprime t) (hty : log t ≤ Y)
    (h : (p:ℝ)^(e+1) ≤ cutoff Y L) :
    (1+100*L/Y) * average splitArea (p^e*t) ≤ average splitArea (p^(e+1)*t) := by
  have hp' := hp.pos
  have hi := first_summand hp ht hc e
  have hg := split_budget hY hL hy hp hs (Nat.succ_pos e) h
  rw [Nat.succ_eq_add_one, Nat.add_sub_cancel] at hg
  have ht₁ := totient_bound ht hY h₂ hy hty
  have ht₂ := mul_le_mul_of_nonneg_left ht₁
    (by positivity : 0 ≤ 100*L/Y * (p:ℝ)^(e+1) * 2)
  have h₃ : 100*L/Y * 2 ≤
      average splitArea (p^(e+1)*t) - average splitArea (p^e*t) := by
    apply le_of_mul_le_mul_right _ (show (0:ℝ) < t by positivity)
    apply le_of_mul_le_mul_left _ (show 0 < (p:ℝ)^(e+1) by positivity)
    linarith only [hi, mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg (α := ℝ) t.totient), ht₂]
  have hu := (average_range splitArea_admissible (mul_pos (pow_pos hp.pos e) ht)).2
  have hu' : average splitArea (p^e*t) ≤ 2 := hu.trans (by norm_num; linarith [Real.pi_lt_d4])
  linarith only [h₃, mul_le_mul_of_nonneg_left hu' (by positivity : 0 ≤ 100*L/Y)]

theorem split_gain (hY : 0 < Y) (hL : 1000000000 ≤ L) (hy : log Y ≤ L) (h₂ : 2 ≤ log Y)
    (hp : p.Prime) (hs : p % 4 = 1) (hb : 0 < b) (hby : log b ≤ Y)
    (h : (p:ℝ)^a ≤ cutoff Y L) (hm : ¬p^a ∣ b) :
    (1+100*L/Y) * W splitArea (2*b) ≤ W splitArea (p*(2*b)) := by
  have h₂b : 0 < 2*b := by positivity
  have hs₂ : splitPart 2 = 1 := by norm_num [(at_prime Nat.prime_two).1]
  have hsp : splitPart (2*b) = splitPart b := by rw [split_mul (by decide) hb, hs₂, one_mul]
  rw [W, W, core_mul hp.pos h₂b, split_mul hp.pos h₂b, hsp, (at_prime hp).1,
    (at_prime hp).2, ite_eq_left hs, ite_eq_left hs, one_mul, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (reciprocal_pos (core_pos h₂b)).le
  obtain ⟨e,t,hpt,he⟩ := Nat.exists_eq_pow_mul_and_not_dvd (split_pos hb).ne' p hp.ne_one
  have ht := Nat.pos_of_mul_pos_left (he ▸ split_pos hb : 0 < p^e*t)
  have hd := split_dvd hb
  rw [he] at hd ⊢
  have ha : e+1 ≤ a := Nat.lt_of_not_ge fun hle =>
    hm ((pow_dvd_pow p hle).trans ((dvd_mul_right _ t).trans hd))
  have ht' := Nat.le_of_dvd hb ((dvd_mul_left _ _).trans hd : t ∣ b)
  rw [← mul_assoc, ← pow_succ']
  exact average_gain hY hL hy h₂ hp hs ht (hp.coprime_iff_not_dvd.mpr hpt)
    ((Real.log_le_log (by positivity) (by exact_mod_cast ht' : (t:ℝ) ≤ b)).trans hby)
    ((pow_le_pow_right₀ (by exact_mod_cast hp.pos : (1:ℝ) ≤ p) ha).trans h)

theorem doubled_exponent (hp : p.Prime) (hd : p^e ∣ 2*b) (hm : ¬p^a ∣ b) :
    p^(e+1) ≤ 2*p^a := by
  by_cases h₂ : p = 2
  · have he : e ≤ a := by
      by_contra! h
      have hc := (pow_dvd_pow p h).trans hd
      rw [pow_succ', ← h₂] at hc
      exact hm (Nat.dvd_of_mul_dvd_mul_left hp.pos hc)
    rw [pow_succ', ← h₂]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp.pos he)
  · have hc := ((Nat.coprime_primes hp Nat.prime_two).mpr h₂).pow_left e
    have he : e+1 ≤ a :=
      Nat.lt_of_not_ge fun ha => hm ((pow_dvd_pow p ha).trans (hc.dvd_of_dvd_mul_left hd))
    exact (Nat.pow_le_pow_right hp.pos he).trans (by omega)

theorem nonsplit_budget (hY : 0 < Y) (hL : 1000000000 ≤ L)
    (hp : p.Prime) (h : (p:ℝ)^a ≤ cutoff Y L) (hd : p^(e+1) ≤ 2*p^a) :
    100*L/Y ≤ 1 / ((p:ℝ) * mass (p^e)) := by
  have hp' : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp₁ := hp.pos
  have hm := mass_pos (pow_pos hp.pos e)
  have hm₁ : (p:ℝ) * mass (p^e) ≤ 2 * (p:ℝ)^(e+1) := by
    linarith only [mass_geometric hp e, mul_le_mul_of_nonneg_right hp' hm.le]
  have hm₂ : (p:ℝ) * mass (p^e) ≤ 4 * (p:ℝ)^a := by
    have hd' : (p:ℝ)^(e+1) ≤ 2*(p:ℝ)^a := by exact_mod_cast hd
    linarith
  have h₁ : 400 * L ≤ L^6 := by
    refine le_trans ?_ (pow_le_pow_right₀ (by linarith : 1 ≤ L) (by decide : 2 ≤ 6))
    nlinarith
  have h₂ : 1 ≤ √((p:ℝ)^a) := Real.one_le_sqrt.mpr (one_le_pow₀ (by linarith))
  rw [div_le_div_iff₀ hY (by positivity), one_mul]
  refine le_trans ?_ (cutoff_budget hY (by positivity) (by positivity) h)
  linarith only [mul_le_mul_of_nonneg_left hm₂ (by positivity : 0 ≤ L),
    mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ (p:ℝ)^a),
    mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ (p:ℝ)^a * L^6)]

theorem reciprocal_step (hp : p.Prime) (ht : 0 < t) (hc : p.Coprime t) (e : ℕ) :
    reciprocal (p*(p^e*t)) / reciprocal (p^e*t) = 1 + 1/((p:ℝ)*mass (p^e)) := by
  have hn := mul_pos (pow_pos hp.pos e) ht
  have hm := mass_pos hn
  have hp' := hp.pos
  have he : reciprocal (p*(p^e*t)) / reciprocal (p^e*t) =
      (mass (p*(p^e*t)) / mass (p^e*t)) / (p:ℝ) := by
    rw [reciprocal, reciprocal, Nat.cast_mul p]
    field_simp
  rw [he, ratio_prime hp ht hc]
  have := mass_pos (pow_pos hp.pos e)
  field_simp

/-- A missing prime power forces a gain at every divisor missing that
power, even if the divisor has lost further copies of the prime. -/
theorem prime_gain (hY : 0 < Y) (hL : 1000000000 ≤ L) (hy : log Y ≤ L) (h₂ : 2 ≤ log Y)
    (hp : p.Prime) (hb : 0 < b) (hby : log b ≤ Y)
    (h : (p:ℝ)^a ≤ cutoff Y L) (hm : ¬p^a ∣ b) :
    (1+100*L/Y) * W splitArea (2*b) ≤ W splitArea (p*(2*b)) := by
  by_cases hs : p % 4 = 1
  · exact split_gain hY hL hy h₂ hp hs hb hby h hm
  have hb' : 0 < 2*b := by positivity
  have hsp : splitPart (p * (2*b) / (2*b)) = 1 := by
    rw [Nat.mul_div_cancel _ hb', (at_prime hp).1, ite_eq_right hs]
  have ha := splitArea_admissible.bounds
  rw [← le_div_iff₀ (W_pos ha hb'),
    (growth ha hb' (mul_pos hp.pos hb') (dvd_mul_left _ _)).2.2 hsp]
  obtain ⟨e,t,hpt,he⟩ := Nat.exists_eq_pow_mul_and_not_dvd hb'.ne' p hp.ne_one
  have ht := Nat.pos_of_mul_pos_left (he ▸ hb' : 0 < p^e*t)
  rw [he, reciprocal_step hp ht (hp.coprime_iff_not_dvd.mpr hpt)]
  have hd : p^e ∣ 2*b := ⟨t, he⟩
  exact add_le_add_right (nonsplit_budget hY hL hp h (doubled_exponent hp hd hm)) _

end LatticeTriangles.Growing
