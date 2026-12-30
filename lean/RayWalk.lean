module

public import GridToRay

/-!
# The determinant walk in computations/small_cases.py

The signature loop starts after reducing by the gcd. A positive step
in the first coordinate bounds the number of visits, even for q = 0.
The proof accepts any correct modular inverse and treats u = 1 separately.
-/

@[expose] public section
namespace LatticeTriangles.Enumeration

open OMA.S_oeis_a372916 OMA.R_oeis_a372916_R1 A372916Box
set_option autoImplicit false

variable {n u v a b k p q x y : ℕ}

/-- Starting at (x,y), emit the current point before taking the step
(u,v). The fuel is a totality bound; the coordinate test stops the walk. -/
def walk (n u v : ℕ) : ℕ → ℕ → ℕ → List (ℕ × ℕ)
  | 0, _, _ => []
  | k+1, x, y =>
    if x ≤ n ∧ y ≤ n then (x,y) :: walk n u v k (x+u) (y+v) else []

theorem walk_iff : (x,y) ∈ walk n u v k a b ↔
    x ≤ n ∧ y ≤ n ∧ ∃ j < k, x = a+j*u ∧ y = b+j*v := by
  induction k generalizing a b with
  | zero => simp [walk]
  | succ k ih =>
    rw [walk]
    split_ifs with h
    · rw [List.mem_cons, Prod.mk.injEq, ih]
      constructor
      · rintro (⟨rfl,rfl⟩ | ⟨hx,hy,j,hj,rfl,rfl⟩)
        · exact ⟨h.1, h.2, 0, by omega, by simp⟩
        · exact ⟨hx,hy,j+1,by omega,by ring,by ring⟩
      · rintro ⟨hx,hy,(_ | j),hj,rfl,rfl⟩
        · left; simp
        · exact Or.inr ⟨hx,hy,j,by omega,by ring,by ring⟩
    · simp only [List.not_mem_nil, false_iff]
      rintro ⟨hx,hy,j,_,rfl,rfl⟩
      exact h ⟨by omega,by omega⟩

theorem fuel_sufficient (hu : 0 < u) (hk : n < k) : n < a + k*u := by
  have ht := Nat.mul_le_mul_left k hu
  omega

theorem walk_nodup (hu : 0 < u) : (walk n u v k a b).Nodup := by
  induction k generalizing a b with
  | zero => simp [walk]
  | succ k ih =>
    rw [walk]
    split_ifs
    · rw [List.nodup_cons]
      refine ⟨?_, ih⟩
      intro h
      obtain ⟨_,_,j,_,he,_⟩ := walk_iff.mp h
      omega
    · exact List.nodup_nil

/-- An inverse function takes the residue v first and the modulus u
second. At u = 1 the enumeration does not call the inverse function. -/
def ValidInverse (inv : ℕ → ℕ → ℤ) : Prop :=
  ∀ u v : ℕ, 1 < u → u.Coprime v → ∃ t : ℤ, (v:ℤ) * inv v u = 1 + (u:ℤ)*t

def bezout (v u : ℕ) := Nat.gcdB u v

def firstX (inv : ℕ → ℕ → ℤ) (u v d : ℕ) : ℕ :=
  if u = 1 then 0 else ((-((d:ℤ) * inv v u)) % (u:ℤ)).toNat

theorem bezout_valid : ValidInverse bezout := by
  intro u v _ hc
  have hb := Nat.gcd_eq_gcd_ab u v
  rw [hc.gcd_eq_one, Nat.cast_one] at hb
  refine ⟨-Nat.gcdA u v, ?_⟩
  unfold bezout
  linarith only [hb]

variable {inv : ℕ → ℕ → ℤ}

theorem firstX_eq (hi : ValidInverse inv) (hu : 0 < u) (hc : u.Coprime v) (d : ℕ) :
    firstX inv u v d = ((-((d:ℤ) * Nat.gcdB u v)) % (u:ℤ)).toNat := by
  rw [firstX]
  split_ifs with he
  · simp [he]
  · obtain ⟨t,ht⟩ := hi u v (by omega) hc
    have hb := Nat.gcd_eq_gcd_ab u v
    rw [hc.gcd_eq_one, Nat.cast_one] at hb
    apply congrArg Int.toNat
    rw [Int.emod_eq_emod_iff_emod_sub_eq_zero, ← Int.dvd_iff_emod_eq_zero]
    refine ⟨-(d:ℤ) * (Nat.gcdA u v * inv v u + Nat.gcdB u v * t), ?_⟩
    linear_combination -(d:ℤ) * inv v u * hb - (d:ℤ) * Nat.gcdB u v * ht

/-- The unreduced formula for y used in the independent computation
has exactly the same integer quotient as the reduced formula. -/
theorem firstY_eq (hp : 0 < p) (hd : p.gcd q ∣ 2*n) (a : ℕ) :
    (q*a+2*n)/p = (q/(p.gcd q)*a + 2*n/(p.gcd q)) / (p/(p.gcd q)) := by
  let g := p.gcd q
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hp
  have h₁ : g * (p/g) = p := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have h₂ : g * (q/g) = q := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have h₃ : g * (2*n/g) = 2*n := Nat.mul_div_cancel' hd
  have he := Nat.mul_div_mul_left (q/g*a + 2*n/g) (p/g) hg
  rwa [mul_add, ← mul_assoc, h₁, h₂, h₃] at he

/-- One (p,q) block of the independent determinant loop. -/
def ray (inv : ℕ → ℕ → ℤ) (n p q : ℕ) : List (ℕ × ℕ) :=
  let g := p.gcd q
  if g ∣ 2*n then
    let u := p/g
    let v := q/g
    let a := firstX inv u v (2*n/g)
    walk n u v (n+1) a ((q*a+2*n)/p)
  else []

theorem positive_step (hp : 0 < p) (q : ℕ) : 0 < p/(p.gcd q) := by
  exact Nat.div_pos (Nat.le_of_dvd hp (Nat.gcd_dvd_left _ _)) (Nat.gcd_pos_of_pos_left _ hp)

theorem ray_correct (hi : ValidInverse inv) (hp : 0 < p) :
    (x,y) ∈ ray inv n p q ↔ x ≤ n ∧ y ≤ n ∧ p*y = q*x + 2*n := by
  let g := p.gcd q
  let u := p/g
  let v := q/g
  have hu : 0 < u := positive_step hp q
  have hc : u.Coprime v := Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left _ hp)
  refine Iff.trans ?_ (A372916Box.ray_iff p q x y n hp).symm
  simp only [ray]
  split_ifs with hd
  · rw [firstX_eq hi hu hc, firstY_eq hp hd, walk_iff]
    constructor
    · rintro ⟨hx,hy,j,_,he,hf⟩
      refine ⟨j, ?_, hd, hx, hy, he, hf⟩
      apply (Nat.le_div_iff_mul_le (hu.trans_le (le_max_left u v))).mpr
      rcases le_total u v with h | h
      · rw [max_eq_right h]
        exact (Nat.le_add_left _ _).trans (hf ▸ hy)
      · rw [max_eq_left h]
        exact (Nat.le_add_left _ _).trans (he ▸ hx)
    · rintro ⟨j,hj,_,hx,hy,he,hf⟩
      exact ⟨hx,hy,j,Nat.lt_succ_of_le (hj.trans (Nat.div_le_self _ _)),he,hf⟩
  · simp [hd]

theorem ray_nodup (inv : ℕ → ℕ → ℤ) (hp : 0 < p) : (ray inv n p q).Nodup := by
  simp only [ray]
  split_ifs
  · exact walk_nodup (positive_step hp _)
  · exact List.nodup_nil

end LatticeTriangles.Enumeration
