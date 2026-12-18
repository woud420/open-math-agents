import A211384Direct20Three

/-!
# Prime steps force a wide row, a drop, or a steady multiple

For each block of three primes either the quotient varies by at
least d, with d³ ≤ a(c), or a quotient decrease consumes part of
the available interval. No alignment or prior band is assumed.
-/

namespace A211384Direct20
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC A211384Greedy
set_option maxHeartbeats 3000000
variable {X Y G k l n p q t U V A B H g d i u v x y : ℕ}

variable {c j w T z r s : ℕ}

theorem unit_pair (c : ℕ) (h : a t=a (t-1)+1) :
    a c∣mult c (t-1)*mult c t ∧
    (mult c (t-1)=mult c t → a c∣mult c t) := by
  have h₀ := term_dvd (dvd_mul_right c (t-1))
  have h₁ := term_dvd (dvd_mul_right c t)
  rw [mult_eq c (t-1)] at h₀
  rw [mult_eq c t,h,mul_add,mul_one] at h₁
  constructor
  · have h₂ := dvd_mul_of_dvd_left h₀ (mult c t)
    have h₃ := dvd_mul_of_dvd_right h₁ (mult c (t-1))
    rw [mul_right_comm] at h₂
    rw [mul_add,←mul_assoc] at h₃
    have h₄ := Nat.dvd_sub h₃ h₂
    rwa [Nat.add_sub_cancel_left] at h₄
  intro hh
  rw [hh] at h₀
  have h₂ := Nat.dvd_sub h₁ h₀
  rwa [Nat.add_sub_cancel_left] at h₂

private theorem charge_three (hp : 2≤p) (h₁ : p<r) (h₂ : r<s) (h₃ : s<t) (h₄ : t≤q)
    (hr : r.Prime) (hs : s.Prime) (ht : t.Prime) (hd : d^3≤a c)
    (hw : w*a (c*q) ≤ T)
    (hx : mult c (r-1) ≠ mult c r) (hy : mult c (s-1) ≠ mult c s)
    (hz : mult c (t-1) ≠ mult c t) :
    w*mult c p+w*d ≤ w*mult c q+(d+1)*(T/a p-T/a q) := by
  by_cases h : w ≤ T/a p-T/a q
  · have h₀ := drop (by omega) (show p≤q by omega) hw
    have h₅ := Nat.mul_le_mul_left d h
    rw [Nat.mul_sub] at h₀
    rw [mul_comm d w] at h₅
    rw [add_mul,one_mul]
    omega
  have mono (i j : ℕ) (hi : p≤ i) (hij : i≤j) (hj : j≤q) : mult c i≤ mult c j := by
    have h₀ := drop (by omega) hij
      ((Nat.mul_le_mul_left w (increasing.monotone (Nat.mul_le_mul_left c hj))).trans hw)
    have h₅ : T/a i ≤ T/a p := Nat.div_le_div_left (increasing.monotone hi) (pos p (by omega))
    have h₆ : T/a q ≤ T/a j := Nat.div_le_div_left (increasing.monotone hj) (pos j (by omega))
    by_contra! hh
    have h₇ := Nat.mul_le_mul_left w (show 1≤ mult c i-mult c j by omega)
    rw [mul_one] at h₇
    omega
  have h₀ := three
    (lt_of_le_of_ne (mono (r-1) r (by omega) (by omega) (by omega)) hx)
    (mono r (s-1) (by omega) (by omega) (by omega))
    (lt_of_le_of_ne (mono (s-1) s (by omega) (by omega) (by omega)) hy)
    (mono s (t-1) (by omega) (by omega) (by omega))
    (lt_of_le_of_ne (mono (t-1) t (by omega) (by omega) (by omega)) hz)
    (unit_pair c (OMA.A211384.prime_increment r (by omega) hr)).1
    (unit_pair c (OMA.A211384.prime_increment s (by omega) hs)).1
    (unit_pair c (OMA.A211384.prime_increment t (by omega) ht)).1
  have h₅ := mono p (r-1) le_rfl (by omega) (by omega)
  have h₆ := mono t q (by omega) h₄ le_rfl
  have h₇ : d< mult c t-mult c (r-1) :=
    lt_of_not_ge (fun hh => (hd.trans_lt h₀).not_ge (Nat.pow_le_pow_left hh _))
  rw [←mul_add]
  exact le_add_right (Nat.mul_le_mul_left _ (by omega))

theorem row_cost (hp : 2≤p) (ho : p≤q) (hd : d^3≤a c) (hw : w*a (c*q) ≤ T)
    (f : Fin (3*j) ↪o ℕ) (hf : ∀ i, p<f i ∧ f i≤q ∧ (f i).Prime)
    (hm : ∀ i, mult c (f i-1) ≠ mult c (f i)) :
    w*(mult c p+j*d) ≤ w*mult c q+(d+1)*(T/a p-T/a q) := by
  have run (k b : ℕ) (hk : k≤j) (hb : p≤b) (hb' : b≤q)
      (hu : ∀ i : Fin (3*j), i.val<3*k → f i≤b) :
      w*(mult c p+k*d) ≤ w*mult c b+(d+1)*(T/a p-T/a b) := by
    induction k generalizing b with
    | zero =>
      have h := drop (by omega) hb
        ((Nat.mul_le_mul_left w (increasing.monotone (Nat.mul_le_mul_left c hb'))).trans hw)
      rw [Nat.mul_sub] at h
      rw [zero_mul,add_zero,add_mul,one_mul]
      omega
    | succ k ih =>
      let r : Fin (3*j) := ⟨3*k,by omega⟩
      let s : Fin (3*j) := ⟨3*k+1,by omega⟩
      let t : Fin (3*j) := ⟨3*k+2,by omega⟩
      have h₁ := (hf r).1
      have h₂ := f.strictMono (show r<s by simp [r,s,Fin.lt_def])
      have h₃ := f.strictMono (show s<t by simp [s,t,Fin.lt_def])
      have h₄ := hu t (show 3*k+2<3*(k+1) by omega)
      have h₅ := ih (f r-1) (by omega) (by omega) (by omega)
        (fun i hi => Nat.le_sub_one_of_lt (f.strictMono (show i < r from hi)))
      have h₆ := charge_three (by omega : 2≤f r-1) (by omega : f r-1<f r)
        h₂ h₃ h₄ (hf r).2.2 (hf s).2.2 (hf t).2.2 hd
        ((Nat.mul_le_mul_left w (increasing.monotone (Nat.mul_le_mul_left c hb'))).trans hw)
        (hm r) (hm s) (hm t)
      have h₇ : T/a (f r-1) ≤ T/a p :=
        Nat.div_le_div_left (increasing.monotone (by omega)) (pos p (by omega))
      have h₈ : T/a b ≤ T/a (f r-1) :=
        Nat.div_le_div_left (increasing.monotone (by omega)) (pos _ (by omega))
      rw [add_mul,one_mul,←add_assoc,mul_add]
      have h₉ := congrArg (fun x => (d+1)*x)
        (show T/a p-T/a (f r-1)+(T/a (f r-1)-T/a b)=T/a p-T/a b by omega)
      rw [mul_add] at h₉
      omega
  exact run j q le_rfl ho le_rfl (fun i _ => (hf i).2.1)

end A211384Direct20
#print axioms A211384Direct20.row_cost
