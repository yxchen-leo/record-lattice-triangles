module

public import NormFrames
public import CornerSigns

/-!
# A rectangle outside the previous union

The two widths need not be equal. We use the same frame, gauge,
Lebesgue measure and area normalization as in the counting theorem.
-/

@[expose] public section
namespace LatticeTriangles.Corner

open Real Set MeasureTheory Primitive Squares
set_option autoImplicit false

variable {d e R : ℝ} {x : ℝ × ℝ} {z : ℂ} {U V : Finset Circle} {a : ℕ}

def patch (d e : ℝ) : Set (ℝ × ℝ) := Icc (1-d/4) 1 ×ˢ Icc (1-e/4) 1

theorem patch_volume (hd : 0 < d) (he : 0 < e) :
    volume.real (patch d e) = d * e / 16 := by
  rw [measureReal_def]
  change ((volume.prod volume) (patch d e)).toReal = _
  rw [patch, Measure.prod_prod, volume_Icc, volume_Icc, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal (by linarith)]
  ring

theorem outside (hd : 0 < d) (hu : d ≤ 1) (he : 0 < e) (hv : e ≤ 1)
    (hz : ‖z‖ = 1) (hc : |z.im| ≤ z.re)
    (hs : e ≤ z.im ∨ d ≤ -z.im) (hx : x ∈ patch d e) :
    1 < box (z * embed x) := by
  obtain ⟨⟨hl, _⟩, ⟨hr, _⟩⟩ := hx
  have h : z.re^2 + z.im^2 = 1 := by linarith [z.sq_norm_sub_sq_re, congrArg (· ^ 2) hz]
  rw [box, Complex.mul_re, Complex.mul_im]
  rcases hs with hs | hs
  · refine lt_max_of_lt_right ((past_edge h ((le_abs_self _).trans hc)
      (he.trans_le hs) hs (by linarith : 3/4 ≤ x.1) hr).trans_le ?_)
    exact le_abs_self (z.re * x.2 + z.im * x.1)
  · have heq : z.re^2 + (-z.im)^2 = 1 := by rwa [neg_sq]
    refine lt_max_of_lt_left ((past_edge heq ((neg_le_abs _).trans hc)
      (hd.trans_le hs) hs (by linarith : 3/4 ≤ x.2) hl).trans_le ?_)
    rw [neg_mul, ← sub_eq_add_neg]
    exact le_abs_self (z.re * x.1 - z.im * x.2)

def turned (U : Finset Circle) (f : Circle) := frame f ⁻¹' region (gauge U) 1

theorem turned_iff (hU : U.Nonempty) (f : Circle) :
    x ∈ turned U f ↔ ∃ v ∈ U, box (((v*f : Circle) : ℂ) * embed x) ≤ 1 := by
  change gauge U (frame f x) ≤ 1 ↔ _
  simp only [Circle.coe_mul, mul_assoc]
  constructor
  · intro h
    obtain ⟨v, hv, hq⟩ := attained hU (frame f x)
    rw [hq, point_frame, rotation_apply, rotation_apply] at h
    exact ⟨v, hv, h⟩
  · rintro ⟨v, hv, h⟩
    refine (gauge_le hv _).trans ?_
    rwa [point_frame, rotation_apply, rotation_apply]

theorem contain_patch (hu : d ≤ 1) (hv : e ≤ 1) {u : Circle} (h : u ∈ V) :
    patch d e ⊆ turned V u⁻¹ := by
  intro x hx
  obtain ⟨⟨hl, hl'⟩, ⟨hr, hr'⟩⟩ := hx
  refine (turned_iff ⟨u,h⟩ _).mpr ⟨u, h, ?_⟩
  rw [mul_inv_cancel, Circle.coe_one, one_mul]
  exact max_le (abs_le.mpr (show -1 ≤ x.1 ∧ x.1 ≤ 1 from ⟨by linarith, hl'⟩))
    (abs_le.mpr (show -1 ≤ x.2 ∧ x.2 ≤ 1 from ⟨by linarith, hr'⟩))

theorem disjoint_patch (hd : 0 < d) (hu : d ≤ 1) (he : 0 < e) (hv : e ≤ 1)
    (hU : U.Nonempty) (t : Circle) (repr : ∀ v ∈ U, ∃ z : ℂ, ‖z‖ = 1 ∧ |z.im| ≤ z.re ∧
      (e ≤ z.im ∨ d ≤ -z.im) ∧
      ∀ y : ℂ, box (((v*t : Circle) : ℂ) * y) = box (z*y)) :
    Disjoint (turned U t) (patch d e) := by
  apply Set.disjoint_left.mpr
  intro x hx hpatch
  obtain ⟨v, hvU, h⟩ := (turned_iff hU t).mp hx
  obtain ⟨z, hz, hc, hs, heq⟩ := repr v hvU
  rw [heq] at h
  exact (outside hd hu he hv hz hc hs hpatch).not_ge h

theorem turned_volume (U : Finset Circle) (t : Circle) :
    volume.real (turned U t) = 4 * area (gauge U) := by
  rw [measureReal_def, turned, frame_preserves, ← measureReal_def, area, Nat.cast_ofNat]
  ring

/-- Compare a rotated copy of the old region with the new one. Only
the added rectangle needs a separate measurability argument. -/
theorem area_gain {f u : Circle} (hU : U.Nonempty) (h : u ∈ V) (hs : ∀ v ∈ U, v*f ∈ V)
    (hd : 0 < d) (hu : d ≤ 1) (he : 0 < e) (hv : e ≤ 1)
    (hdis : Disjoint (turned U (f * u⁻¹)) (patch d e)) :
    d * e / 64 ≤ area (gauge V) - area (gauge U) := by
  have sub : turned U (f * u⁻¹) ⊆ turned V u⁻¹ := by
    intro x hx
    obtain ⟨v, hvU, hvx⟩ := (turned_iff hU _).mp hx
    exact (turned_iff ⟨u,h⟩ _).mpr ⟨v*f, hs v hvU, by rwa [mul_assoc v]⟩
  have hfin : volume (turned V u⁻¹) ≠ ⊤ := by
    rw [turned, frame_preserves]
    exact region_finite (valid ⟨u,h⟩) 1
  have hp := contain_patch hu hv h
  have hi := measureReal_mono (union_subset sub hp) hfin
  have hm : MeasurableSet (patch d e) := measurableSet_Icc.prod measurableSet_Icc
  rw [measureReal_union hdis hm (measure_ne_top_of_subset sub hfin)
    (measure_ne_top_of_subset hp hfin), patch_volume hd he, turned_volume, turned_volume] at hi
  linarith only [hi]

end LatticeTriangles.Corner
