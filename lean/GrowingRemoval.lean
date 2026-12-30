module

public import GrowingGain

/-!
# Removing a divisor and rounding to a multiple

A pair of large prime factors or the upper half of a large prime power
pays for the insertion of the missing prime. Both cases use the same
weight ratio comparison; the multiplier need not be coprime to the
remaining part.
-/

@[expose] public section
namespace LatticeTriangles.Growing

open Real Weight Squares Finset
set_option autoImplicit false

variable {Y L D R : ℝ} {n b s t v p q r e a : ℕ}

theorem weight_ratio (hb : 0 < b) (hs : 0 < s) (ht : t ∣ b) :
    W splitArea (s*b) / W splitArea b ≤ mass (s*t) / mass t / (s:ℝ) := by
  have h := growth splitArea_admissible.bounds hb (mul_pos hs hb) (dvd_mul_left b s)
  refine h.2.1.trans ?_
  have he : reciprocal (s*b) / reciprocal b = mass (s*b) / mass b / (s:ℝ) := by
    rw [reciprocal, reciprocal, Nat.cast_mul]
    have := mass_pos hb
    field_simp
  rw [he]
  obtain ⟨v, rfl⟩ := ht
  exact div_le_div_of_nonneg_right (ratio_mul (Nat.pos_of_mul_pos_right hb)
    (Nat.pos_of_mul_pos_left hb) hs).1 (by positivity)

theorem prime_mass_loss (hr : r.Prime) (hR : 1 ≤ R)
    (hs : R ≤ (r:ℝ)^a) (he : a ≤ e+1) :
    (1-1/R) * mass (r^a*r^e) ≤ (r:ℝ)^a * mass (r^e) := by
  have hr' : (1:ℝ) < r := by exact_mod_cast hr.one_lt
  have h₁ : R ≤ (r:ℝ)^(e+1) := hs.trans (pow_le_pow_right₀ hr'.le he)
  have h₂ : 0 ≤ 1-1/R := sub_nonneg.mpr (div_le_one_of_le₀ hR (by positivity))
  apply le_of_mul_le_mul_right _ (sub_pos.mpr hr')
  rw [← pow_add, mul_assoc, mass_geometric hr, mul_assoc, mass_geometric hr]
  refine (mul_le_mul_of_nonneg_left (sub_le_self _ zero_le_one) h₂).trans ?_
  rw [add_assoc, pow_add]
  field_simp
  linarith only [h₁]

theorem power_loss (hr : r.Prime) (hR : 1 ≤ R)
    (hs : R ≤ (r:ℝ)^a) (he : a ≤ e+1) (hb : 0 < b) (ht : r^e ∣ b) :
    (1-1/R) * W splitArea (r^a*b) ≤ W splitArea b := by
  have hq := weight_ratio hb (pow_pos hr.pos a) ht
  have hw := W_pos splitArea_admissible.bounds hb
  have hm := mass_pos (pow_pos hr.pos e)
  have hp := hr.pos
  have h₂ : 0 ≤ 1-1/R := sub_nonneg.mpr (div_le_one_of_le₀ hR (by positivity))
  have h₃ := mul_le_mul_of_nonneg_left hq h₂
  rw [← mul_div_assoc, ← mul_div_assoc, ← mul_div_assoc, Nat.cast_pow] at h₃
  rw [← div_le_one hw]
  refine h₃.trans ?_
  rw [div_le_iff₀ (by positivity), one_mul, div_le_iff₀ hm]
  exact prime_mass_loss hr hR hs he

theorem single_loss (hq : q.Prime) (hR : 1 ≤ R) (h : R ≤ q) (hb : 0 < b) :
    (1-1/R) * W splitArea (q*b) ≤ W splitArea b := by
  simpa using power_loss hq hR (a := 1) (e := 0) (by simpa) le_rfl hb (by simp)

/-- A factor we can remove while retaining enough of the weight. -/
def Removal (n p : ℕ) (R : ℝ) : Prop :=
  ∃ s b : ℕ, n = s*b ∧ ¬p ∣ s ∧ R^2 ≤ (s:ℝ) ∧
    (1-2/R) * W splitArea (2*n) ≤ W splitArea (2*b)

theorem pair_removal (hn : 0 < n) (hp : p.Prime) (hR : 1 ≤ R) (hpr : (p:ℝ) ≤ R)
    (hq : q ∈ n.primeFactors) (hr : r ∈ n.primeFactors) (hne : q ≠ r)
    (hq' : R < q) (hr' : R < r) : Removal n p R := by
  obtain ⟨hQ, hd, _⟩ := Nat.mem_primeFactors.mp hq
  obtain ⟨hT, hf, _⟩ := Nat.mem_primeFactors.mp hr
  have hc := (Nat.coprime_primes hQ hT).mpr hne
  obtain ⟨b, he⟩ := hc.mul_dvd_of_dvd_of_dvd hd hf
  refine ⟨q*r, b, he, ?_, ?_, ?_⟩
  · rw [hp.dvd_mul, Nat.dvd_prime hQ, Nat.dvd_prime hT]
    have h₁ : p < q := by exact_mod_cast hpr.trans_lt hq'
    have h₂ : p < r := by exact_mod_cast hpr.trans_lt hr'
    exact not_or.mpr ⟨not_or.mpr ⟨hp.ne_one,h₁.ne⟩, not_or.mpr ⟨hp.ne_one,h₂.ne⟩⟩
  · rw [sq, Nat.cast_mul]
    exact mul_le_mul hq'.le hr'.le (by positivity) (by positivity)
  · have hb := Nat.pos_of_mul_pos_left (he ▸ hn : 0 < q*r*b)
    have h₁ := single_loss hT hR hr'.le (show 0 < 2*b by positivity)
    have h₂ := single_loss hQ hR hq'.le (mul_pos hT.pos (show 0 < 2*b by positivity))
    have h₃ : (1-2/R) ≤ (1-1/R)*(1-1/R) := by
      rw [show (2:ℝ)/R = 2*(1/R) by ring]
      linarith only [sq_nonneg (1/R)]
    rw [he, show 2*(q*r*b) = q*(r*(2*b)) by ring]
    refine (mul_le_mul_of_nonneg_right h₃
      (W_pos splitArea_admissible.bounds (mul_pos hQ.pos (mul_pos hT.pos (by positivity)))).le).trans ?_
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left h₂
      (sub_nonneg.mpr (div_le_one_of_le₀ hR (by positivity)))).trans h₁

theorem power_removal (hn : 0 < n) (hp : p.Prime) (hR : 1 ≤ R)
    (hm : ¬p^a ∣ n) (hpr : (p:ℝ)^a ≤ R)
    (hr : r.Prime) (hd : r^e ∣ n) (hbig : R^4 < (r:ℝ)^e) : Removal n p R := by
  have hR' : R ≤ R^4 := le_self_pow₀ hR (by decide)
  have hne : ¬ p ∣ r := by
    rw [Nat.dvd_prime hr]
    rintro (he | rfl)
    · exact hp.ne_one he
    · have h₁ : e < a := Nat.lt_of_not_ge fun hle => hm ((pow_dvd_pow p hle).trans hd)
      exact (not_lt_of_ge ((pow_le_pow_right₀ (by exact_mod_cast hp.pos : (1:ℝ) ≤ p)
        h₁.le).trans (hpr.trans hR'))) hbig
  let j := (e+1)/2
  let k := e/2
  have he : e = j+k := by unfold j k; omega
  have hq : R^2 ≤ (r:ℝ)^j := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [← pow_mul, ← pow_mul]
    exact hbig.le.trans (pow_le_pow_right₀ (by exact_mod_cast hr.pos : (1:ℝ) ≤ r)
      (by unfold j; omega))
  obtain ⟨v, hv⟩ := hd
  have hv' := Nat.pos_of_mul_pos_left (hv ▸ hn : 0 < r^e*v)
  have heq : n = r^j*(r^k*v) := by rw [← mul_assoc, ← pow_add, ← he, ← hv]
  refine ⟨_, _, heq, fun h => hne (hp.dvd_of_dvd_pow h), by rwa [Nat.cast_pow], ?_⟩
  have hb := mul_pos (pow_pos hr.pos k) hv'
  have ht : r^k ∣ 2*(r^k*v) := dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  have hl := power_loss hr hR ((le_self_pow₀ hR (by decide : 2 ≠ 0)).trans hq)
    (by unfold j k; omega) (by positivity) ht
  rw [heq, mul_left_comm 2]
  refine le_trans (mul_le_mul_of_nonneg_right ?_
    (W_pos splitArea_admissible.bounds (mul_pos (pow_pos hr.pos _) (by positivity))).le) hl
  exact sub_le_sub_left (div_le_div_of_nonneg_right (by norm_num) (by positivity)) _

theorem few_large (n : ℕ) (hR : 1 ≤ R)
    (h : (n.primeFactors.filter fun r : ℕ => R < (r:ℝ)).card ≤ 1) :
    (n.primeFactors.card:ℝ) ≤ R+1 := by
  have sub : (n.primeFactors.filter fun r : ℕ => ¬R < (r:ℝ)) ⊆ Icc 1 ⌊R⌋₊ := by
    intro r hr
    obtain ⟨hr, hu⟩ := mem_filter.mp hr
    exact mem_Icc.mpr ⟨Nat.pos_of_mem_primeFactors hr, Nat.le_floor (le_of_not_gt hu)⟩
  have hv := card_le_card sub
  rw [Nat.card_Icc] at hv
  have ht := card_filter_add_card_filter_not (s := n.primeFactors) (fun r : ℕ => R < (r:ℝ))
  have hn : n.primeFactors.card ≤ ⌊R⌋₊ + 1 := by omega
  exact le_trans (by exact_mod_cast hn : (n.primeFactors.card:ℝ) ≤ ⌊R⌋₊ + (1:ℝ))
    (add_le_add_left (Nat.floor_le (by positivity)) _)

theorem large_power (hn : 0 < n) (hR : 1 ≤ R)
    (hroom : (R+1) * (4 * log R) < log n) (h : (n.primeFactors.card:ℝ) ≤ R+1) :
    ∃ r ∈ n.primeFactors, R^4 < (r:ℝ)^n.factorization r := by
  by_contra! hsmall
  have ht : (n:ℝ) ≤ (R^4)^n.primeFactors.card := by
    have he := congrArg (fun i : ℕ => (i:ℝ)) (Nat.prod_primeFactors_pow_factorization hn.ne')
    simp only [Nat.cast_prod, Nat.cast_pow] at he
    rw [he, ← prod_const]
    exact prod_le_prod₀ (by intros; positivity) hsmall
  have hh := Real.log_le_log (by positivity) ht
  rw [Real.log_pow, Real.log_pow, Nat.cast_ofNat] at hh
  exact hroom.not_ge (hh.trans (mul_le_mul_of_nonneg_right h
    (mul_nonneg (by norm_num) (Real.log_nonneg hR))))

theorem find_removal (hn : 0 < n) (hp : p.Prime) (hR : 1 ≤ R)
    (hroom : (R+1) * (4 * log R) < log n) (hm : ¬p^a ∣ n) (hpr : (p:ℝ)^a ≤ R) :
    Removal n p R := by
  by_cases hf : (n.primeFactors.filter fun r : ℕ => R < (r:ℝ)).card ≤ 1
  · obtain ⟨r, hr, hbig⟩ := large_power hn hR hroom (few_large n hR hf)
    exact power_removal hn hp hR hm hpr (Nat.prime_of_mem_primeFactors hr) (Nat.ordProj_dvd _ _) hbig
  · obtain ⟨q,hq,r,hr,hne⟩ := one_lt_card.mp (lt_of_not_ge hf)
    obtain ⟨hq,hq'⟩ := mem_filter.mp hq
    obtain ⟨hr,hr'⟩ := mem_filter.mp hr
    have ha : a ≠ 0 := by rintro rfl; simp at hm
    exact pair_removal hn hp hR
      ((le_self_pow₀ (by exact_mod_cast hp.pos : (1:ℝ) ≤ p) ha).trans hpr) hq hr hne hq' hr'

theorem round_down (hp : 0 < p) (hR : 1 ≤ R) (hpr : (p:ℝ) ≤ R)
    (hs : R^2 ≤ (s:ℝ)) (hnd : ¬p ∣ s) :
    0 < s/p ∧ p*(s/p) < s ∧ (1-2/R) * (s:ℝ) ≤ (↑(p*(s/p)):ℝ) := by
  have hps : p ≤ s := by
    exact_mod_cast hpr.trans ((le_self_pow₀ hR (by decide : 2 ≠ 0)).trans hs)
  have hmod := Nat.mod_add_div s p
  have hne := mt Nat.dvd_iff_mod_eq_zero.mpr hnd
  refine ⟨Nat.div_pos hps hp, by omega, ?_⟩
  have h₁ : ((s%p:ℕ):ℝ) ≤ R :=
    le_trans (by exact_mod_cast (Nat.mod_lt s hp).le : ((s%p:ℕ):ℝ) ≤ p) hpr
  have h₂ : ((s%p:ℕ):ℝ) * R ≤ (s:ℝ) :=
    (mul_le_mul_of_nonneg_right h₁ (by positivity)).trans (by rwa [← sq])
  have h₃ : ((s%p:ℕ):ℝ) + (↑(p*(s/p)):ℝ) = (s:ℝ) := by exact_mod_cast hmod
  field_simp
  linarith only [h₂, congrArg (· * R) h₃, Nat.cast_nonneg (α := ℝ) s]

theorem record_room (hR : 20 ≤ R) (hl : 1 ≤ L) (he : log n = R*(5*L))
    (hy : log (log n) ≤ L) : (R+1)*(4*log R) < log n := by
  have h₁ : R ≤ log n := by rw [he]; exact le_mul_of_one_le_right (by positivity) (by linarith)
  have h₂ := (Real.log_le_log (by positivity) h₁).trans hy
  rw [he]
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₂
    (by norm_num : (0:ℝ) ≤ 4)) (by positivity : 0 ≤ R+1))
  linarith only [mul_le_mul_of_nonneg_right hR (by positivity : 0 ≤ L), hl]

/-- The competing index is a positive, strictly earlier multiple of
the index after removal and insertion. -/
theorem competitor (hn : 0 < n) (hR : 20 ≤ R) (hL : 1000000000 ≤ L)
    (he : log n = R*(5*L)) (hy : log (log n) ≤ L) (h₂ : 2 ≤ log (log n))
    (hp : p.Prime) (h : (p:ℝ)^a ≤ cutoff (log n) L) (hm : ¬p^a ∣ n) :
    ∃ m : ℕ, 0 < m ∧ m < n ∧ (1-2/R)*(n:ℝ) ≤ m ∧
      (1+20/R) * ((1-2/R) * W splitArea (2*n)) ≤ W splitArea (2*m) := by
  have hY : 0 < log n := by rw [he]; positivity
  have hp' : (1:ℝ) ≤ p := by exact_mod_cast hp.pos
  have hR' : 1 ≤ R := by linarith
  have hpR : (p:ℝ)^a ≤ R := by
    have hu := small_budget hY (by linarith) (one_le_pow₀ hp') h
    rw [he] at hu
    exact le_of_mul_le_mul_right hu (by positivity)
  have ha : a ≠ 0 := by rintro rfl; simp at hm
  obtain ⟨s,b,hb,hnd,hs,hw⟩ :=
    find_removal hn hp hR' (record_room hR (by linarith) he hy) hm hpR
  have hb' := Nat.pos_of_mul_pos_left (hb ▸ hn : 0 < s*b)
  have hd : b ∣ n := by rw [hb]; exact dvd_mul_left _ _
  have hby := Real.log_le_log (by positivity : 0 < (b:ℝ))
    (by exact_mod_cast Nat.le_of_dvd hn hd : (b:ℝ) ≤ n)
  have hg := prime_gain hY hL hy h₂ hp hb' hby h (fun h' => hm (h'.trans hd))
  have hd' : 100*L / log n = 20/R := by rw [he]; field_simp; ring
  rw [hd'] at hg
  obtain ⟨hk,hk',hu⟩ := round_down hp.pos hR' ((le_self_pow₀ hp' ha).trans hpR) hs hnd
  refine ⟨p*(s/p)*b, mul_pos (mul_pos hp.pos hk) hb', ?_, ?_, ?_⟩
  · rw [hb]
    exact Nat.mul_lt_mul_of_pos_right hk' hb'
  · rw [hb, Nat.cast_mul, Nat.cast_mul (p*(s/p)), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hu (by positivity)
  · refine ((mul_le_mul_of_nonneg_left hw (by positivity)).trans hg).trans ?_
    rw [show 2*(p*(s/p)*b) = s/p * (p*(2*b)) by ring]
    exact (growth_multi splitArea_admissible.bounds hk (mul_pos hp.pos (by positivity))).1

end LatticeTriangles.Growing
