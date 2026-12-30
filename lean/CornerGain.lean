module

public import CornerPatch
public import KeepLabels
public import GaussianWindow

/-!
# The split-prime area increment (Lemma 7.1)

Each old direction is a Gaussian unit times a positive power of the
conjugate ratio after using the new square as the coordinate frame.
Integrality gives separation on the short side, and separation of
cross-powers gives the complementary width.
-/

@[expose] public section
namespace LatticeTriangles.Corner

open Real Squares Marks GaussianInt
set_option autoImplicit false

variable {p a j k : ℕ} {b c : GI} {z w : ℂ}

theorem abs_gaussian (b : GI) : ‖toComplex b‖ = √(N b : ℝ) := by
  rw [← Real.sqrt_sq (norm_nonneg _), Complex.sq_norm, ← intCast_real_norm, ← N_cast,
    Int.cast_natCast]

theorem gap (h : toComplex b ≠ toComplex c) : 1 ≤ ‖toComplex b - toComplex c‖ := by
  rw [← map_sub, abs_gaussian, Real.one_le_sqrt]
  have hbc : b ≠ c := fun he => h (congrArg _ he)
  exact_mod_cast N_pos.mpr (sub_ne_zero.mpr hbc)

theorem phase_eq (hb : 0 < N b) :
    (phase b : ℂ) = toComplex b / (√(N b : ℝ) : ℂ) := by
  have he : asComplex (xy b) = toComplex b := (toComplex_def₂ _).symm
  have hn := mt toComplex_eq_zero.mp (N_pos.mp hb)
  simp [phase, unitDirection, he, hn, abs_gaussian]

theorem phase_quotient (hb : 0 < N b) (h : N c = N b) :
    (↑(phase c * (phase b)⁻¹) : ℂ) = toComplex c / toComplex b := by
  rw [Circle.coe_mul, Circle.coe_inv, phase_eq (h.symm ▸ hb : 0 < N c), phase_eq hb,
    h, ← div_eq_mul_inv, div_div_div_cancel_right₀]
  exact Complex.ofReal_ne_zero.mpr (by positivity)

theorem shell_factorization (hp : p.Prime) (hs : p % 4 = 1) (hb : N b = p^k) :
    ∃ j ≤ k, ∃ u : GI, N u = 1 ∧ b = u * above p ^ (k-j) * star (above p) ^ j := by
  induction k generalizing b with
  | zero => exact ⟨0, le_rfl, b, by simpa using hb, by simp⟩
  | succ k ih =>
    have ht := above_norm hp hs
    rw [pow_succ'] at hb
    rcases split_factor hp hs (hb.symm ▸ dvd_mul_right p (p^k)) with ⟨c, rfl⟩ | ⟨c, rfl⟩
    · rw [N_mul, ht] at hb
      obtain ⟨j, hj, u, hu, rfl⟩ := ih (Nat.eq_of_mul_eq_mul_left hp.pos hb)
      refine ⟨j, hj.trans k.le_succ, u, hu, ?_⟩
      rw [show k + 1 - j = k - j + 1 by omega, pow_succ]
      ring
    · rw [N_mul, N_star, ht] at hb
      obtain ⟨j, hj, u, hu, rfl⟩ := ih (Nat.eq_of_mul_eq_mul_left hp.pos hb)
      refine ⟨j+1, Nat.succ_le_succ hj, u, hu, ?_⟩
      rw [Nat.add_sub_add_right, pow_succ]
      ring

noncomputable def rho (p : ℕ) : ℂ := toComplex (star (above p)) / toComplex (above p)

def Rep (p a : ℕ) (z : ℂ) : Prop :=
  |z.im| ≤ z.re ∧ ∃ j ∈ Finset.Icc 1 a, ∃ u : GI, N u = 1 ∧ z = toComplex u * rho p ^ j

theorem rho_norm (hp : p.Prime) (hs : p % 4 = 1) : ‖rho p‖ = 1 := by
  rw [rho, norm_div, abs_gaussian, abs_gaussian, N_star, above_norm hp hs]
  exact div_self (by have := hp.pos; positivity)

theorem rep_norm (hp : p.Prime) (hs : p % 4 = 1) (hz : Rep p a z) : ‖z‖ = 1 := by
  obtain ⟨_, j, _, u, hu, rfl⟩ := hz
  rw [norm_mul, _root_.norm_pow, rho_norm hp hs, abs_gaussian, hu]
  simp

theorem orbit_gap (hp : p.Prime) (hs : p % 4 = 1) (hj : 0 < j) (hu : N b = 1) :
    1 / √((p:ℝ)^j) ≤ ‖toComplex b * rho p ^ j - 1‖ := by
  have ht := above_norm hp hs
  have hprime := prime_of_N (ht.symm ▸ hp : (N (above p)).Prime)
  have hne : toComplex (b * star (above p) ^ j) ≠ toComplex (above p ^ j) := by
    intro heq
    have hd : above p ∣ b * star (above p) ^ j := by
      rw [toComplex_inj.mp heq]
      exact dvd_pow_self _ hj.ne'
    exact not_conjugate hp hs ht (hprime.dvd_of_dvd_pow ((N_unit.mp hu).dvd_mul_left.mp hd))
  have h := gap hne
  have hn : toComplex (above p) ≠ 0 := mt toComplex_eq_zero.mp hprime.ne_zero
  rw [rho, div_pow, ← mul_div_assoc, div_sub_one (pow_ne_zero _ hn), norm_div,
    ← map_pow, ← map_mul, ← map_pow, abs_gaussian, Marks.norm_pow, ht, Nat.cast_pow]
  exact div_le_div_of_nonneg_right h (Real.sqrt_nonneg _)

theorem sine_gap (hp : p.Prime) (hs : p % 4 = 1) (hz : Rep p a z) :
    1 / (2 * √((p:ℝ)^a)) ≤ |z.im| := by
  have h := chord (rep_norm hp hs hz) ((abs_nonneg _).trans hz.1)
  obtain ⟨_, j, hj, u, hu, he⟩ := hz
  obtain ⟨hj₁, hj₂⟩ := Finset.mem_Icc.mp hj
  have h₁ := orbit_gap hp hs hj₁ hu
  rw [← he] at h₁
  have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hp.pos
  have h₂ := one_div_le_one_div_of_le (by positivity)
    (Real.sqrt_le_sqrt (pow_le_pow_right₀ hp' hj₂))
  rw [mul_comm (2:ℝ), div_mul_eq_div_div]
  linarith only [h, h₁, h₂]

theorem cross_gap (hp : p.Prime) (hs : p % 4 = 1)
    (hz : z = toComplex b * rho p ^ j) (hw : w = toComplex c * rho p ^ k)
    (hne : z^k ≠ w^j) : 1 ≤ ‖z^k - w^j‖ := by
  rw [hz, hw, mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm k j,
    ← map_pow, ← map_pow] at hne ⊢
  rw [← sub_mul, norm_mul, _root_.norm_pow, rho_norm hp hs, one_pow, mul_one]
  apply gap
  exact fun he => hne (by rw [he])

theorem signed_gap (hp : p.Prime) (hs : p % 4 = 1) (hz : Rep p a z) (hw : Rep p a w)
    (hpz : 0 < z.im) (hnw : w.im < 0) (ht : |z.im| < 1 / (8 * a)) :
    1 / (8 * a) ≤ |w.im| := by
  obtain ⟨j, hj, b, _, he⟩ := hz.2
  obtain ⟨k, hk, c, _, hf⟩ := hw.2
  exact separated (rep_norm hp hs hz) ((abs_nonneg _).trans hz.1)
    (rep_norm hp hs hw) ((abs_nonneg _).trans hw.1) hpz hnw hj hk (cross_gap hp hs he hf) ht

theorem sector (z : ℂ) :
    ∃ u : GI, N u = 1 ∧ |(toComplex u * z).im| ≤ (toComplex u * z).re ∧
      ∀ y : ℂ, box y = box (toComplex u * y) := by
  rcases le_total |z.im| |z.re| with h | h
  · rcases le_total 0 z.re with h' | h'
    · refine ⟨1, by decide, ?_, ?_⟩ <;> simp [abs_of_nonneg h' ▸ h]
    · refine ⟨-1, by decide, ?_, ?_⟩ <;> simp [Squares.box, abs_of_nonpos h' ▸ h]
  · have he : toComplex (⟨0, 1⟩ : GI) = Complex.I := by simp [toComplex_def']
    rcases le_total z.im 0 with h' | h'
    · refine ⟨⟨0,1⟩, by decide, ?_, ?_⟩ <;>
        simp [Squares.box, he, abs_of_nonpos h' ▸ h, max_comm]
    · refine ⟨-(⟨0,1⟩ : GI), by decide, ?_, ?_⟩ <;>
        simp [Squares.box, he, abs_of_nonneg h' ▸ h, max_comm]

theorem old_phase (hp : p.Prime) (hs : p % 4 = 1) (hb : N b = p^k) :
    ∃ j ∈ Finset.Icc 1 (k+1), ∃ u : GI, N u = 1 ∧
      (↑(phase b * (phase (star (above p)) * (phase (above p ^ (k+1)))⁻¹)) : ℂ) =
        toComplex u * rho p ^ j := by
  have ht := above_norm hp hs
  have hn : 0 < N (above p ^ (k+1)) := by rw [Marks.norm_pow, ht]; exact pow_pos hp.pos _
  have hprod : N (b * star (above p)) = N (above p ^ (k+1)) := by
    rw [N_mul, N_star, Marks.norm_pow, ht, hb, pow_succ]
  rw [← mul_assoc, ← phase_mul (hb.symm ▸ pow_pos hp.pos k)
    ((N_star _).trans ht |>.symm ▸ hp.pos), phase_quotient hn hprod]
  obtain ⟨j, hj, u, hu, rfl⟩ := shell_factorization hp hs hb
  refine ⟨j+1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, u, hu, ?_⟩
  simp only [map_mul, map_pow, rho, div_pow]
  have hx : toComplex (above p) ≠ 0 := mt toComplex_eq_zero.mp (N_pos.mp (ht.symm ▸ hp.pos))
  rw [show k+1 = k-j + (j+1) by omega, pow_add, pow_succ (toComplex (star _)), ← mul_div_assoc]
  symm
  convert (mul_div_mul_left (toComplex u * (toComplex (star (above p)) ^ j *
    toComplex (star (above p)))) (toComplex (above p) ^ (j+1)) (pow_ne_zero (k-j) hx)).symm using 2
  ring

theorem old_rep (hp : p.Prime) (hs : p % 4 = 1) {v : Circle} (hv : v ∈ frames (p^k)) :
    ∃ z, Rep p (k+1) z ∧ ∀ y : ℂ,
      Squares.box ((↑(v * (phase (star (above p)) * (phase (above p ^ (k+1)))⁻¹)) : ℂ) * y) =
        Squares.box (z * y) := by
  obtain ⟨b, hb, rfl⟩ := phase_iff.mp hv
  obtain ⟨j, hj, u, hu, he⟩ := old_phase hp hs hb
  rw [he]
  obtain ⟨t, ht, hc, hbox⟩ := sector (toComplex u * rho p ^ j)
  refine ⟨_, ⟨hc, j, hj, t*u, by rw [N_mul, ht, hu, mul_one], by rw [map_mul, mul_assoc]⟩, ?_⟩
  intro y
  rw [mul_assoc (toComplex t)]
  exact hbox _

theorem gain_succ (hp : p.Prime) (hs : p % 4 = 1) (k : ℕ) :
    1 / (1024 * ((k+1 : ℕ) : ℝ) * √((p:ℝ)^(k+1))) ≤
      splitArea (p^(k+1)) - splitArea (p^k) := by
  have ht := above_norm hp hs
  have hpow (j : ℕ) : Weight.splitPart (p^j) = p^j := by
    rw [(Weight.at_power hp j).1, ite_eq_left hs]
  rw [splitArea, splitArea, hpow, hpow]
  have hU : (frames (p^k)).Nonempty := hpow k ▸ frames_nonempty (p^k)
  have hu : phase (above p ^ (k+1)) ∈ frames (p^(k+1)) :=
    phase_iff.mpr ⟨_, by rw [Marks.norm_pow, ht], rfl⟩
  have hf : phase (star (above p)) ∈ frames p :=
    phase_iff.mpr ⟨_, (N_star _).trans ht, rfl⟩
  have hin : ∀ v ∈ frames (p^k), v * phase (star (above p)) ∈ frames (p^(k+1)) := by
    intro v hv
    rw [pow_succ]
    exact frames_mul (pow_pos hp.pos k) hp.pos hv hf
  have hR : 1 ≤ √((p:ℝ)^(k+1)) :=
    Real.one_le_sqrt.mpr (one_le_pow₀ (by exact_mod_cast hp.pos))
  obtain ⟨d, e, hd, hdu, he, heu, hprod, hsign⟩ :=
    widths hR (Nat.succ_pos k) (Rep p (k+1)) (fun _ => sine_gap hp hs)
      (fun _ _ => signed_gap hp hs)
  refine le_trans ?_ (area_gain hU hu hin hd hdu he heu (disjoint_patch hd hdu he heu hU _ ?_))
  · rw [hprod, ← div_mul_eq_div_div, Nat.succ_eq_add_one]
    exact le_of_eq (by ring)
  · intro v hv
    obtain ⟨z, hz, hb⟩ := old_rep hp hs hv
    exact ⟨z, rep_norm hp hs hz, hz.1, hsign z hz, hb⟩

/-- Lemma 7.1, with the area and normalization used in the main term. -/
theorem splitArea_gain (hp : p.Prime) (hs : p % 4 = 1) (ha : 1 ≤ a) :
    1 / (1024 * (a:ℝ) * √((p:ℝ)^a)) ≤ splitArea (p^a) - splitArea (p^(a-1)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt ha)
  exact gain_succ hp hs k

end LatticeTriangles.Corner
