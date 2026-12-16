import A211384OddTripleCharge

/-!
# Two intervals giving a quantitative earlier decrease
-/

namespace A211384OddTriple.Weighted

open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC A211384Greedy A211384Global A211384Edge A211384Prong
open A211384Drop A211384Short
set_option maxHeartbeats 3000000

variable {p q r n u v R k b : ℕ}

variable {m l x y d N : ℕ}

variable {s t z B e : ℕ}

def Line (p q r B l m e : ℕ) : Prop :=
  w r m ≤ price p q r + (e:ℝ)*tax B + w r l

theorem Row.swap (h : Row p q r B) : Row q p r B := by
  refine ⟨h.hq,h.hp,h.hr,h.oq,h.op,h.or',?_,?_,?_,h.hb⟩ <;> rw [mul_comm q p]
  · exact h.hv
  · exact h.hw
  exact h.he

theorem Line.flip (h : Line p q r B l m e) : Line q p r B l m e := by
  unfold Line price
  rw [show shared q p r = shared p q r by unfold shared;rw [Nat.gcd_comm],
      show part q p r = part p q r by unfold part;rw [mul_comm q p,Nat.lcm_comm]]
  exact h

theorem Row.overlap {f : ℕ} (h : Row p q r B) (h₁ : Line p q r B l m e)
    (h₂ : Line p q r B x y f) (hl : p≤l) (hl' : l≤5*q) (hl'' : 2*l+1≤2*(p*q))
    (hx : 0<x) (hx' : x≤ m) (hy : 2*l<y) (he : e+f≤allowance q) :
    Cost p q r B := by
  have hh := h.W _ _ hx hx'
  have ht := h.W _ _ (by omega : 0<2*l+1) hy
  apply h.collect l 2 (e+f) hl hl' hl'' (by decide) (by decide) he
  unfold Line at h₁ h₂
  push_cast
  linarith only [h₁,h₂,hh,ht]

theorem Line.raise {f : ℕ} (h : Row p q r B) (ha : Line p q r B l m e)
    (hf : e≤f) : Line p q r B l m f := by
  unfold Line at *
  have hh := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr hf) h.tax_nonneg
  linarith only [hh,ha]

theorem Row.direct (h : Row p q r B) (m : ℕ)
    (hm : ¬2∣m) (hd : ¬p∣m) (hl : m<2*q) :
    Line p q r B q m (Nat.log 3 (2*q)) := by
  have h₀ : p*m<2*(p*q) := by
    rw [mul_left_comm]
    exact Nat.mul_lt_mul_of_pos_left hl h.hp.pos
  have h₁ := h.left_prime h.hp (show ¬2∣p*m*1 by rw [mul_one];exact no_two h.op hm)
    hd (by rwa [mul_one])
  simp only [mul_one] at h₁
  have h₂ := h.W _ _ (Nat.mul_pos h.hp.pos (by omega : 0< m)) h₀.le
  have h₃ := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr
    (Nat.log_mono_right (b:=3) hl.le)) h.tax_nonneg
  unfold Line
  linarith only [h₁,h₂,h₃,h.bound]

theorem Row.direct' (h : Row p q r B) (hl : 3≤p) (hm : 3≤q) :
    Line p q r B q (2*q-3) (Nat.log 3 (2*q)) := by
  by_cases hd : p∣2*q-3
  · have hd' : ¬p∣2*q-1 := by
      intro h'
      have hh := Nat.dvd_sub h' hd
      rw [show 2*q-1-(2*q-3)=2 by omega] at hh
      have := Nat.le_of_dvd (by decide : 0<2) hh
      omega
    exact (h.W (2*q-3) (2*q-1) (by omega) (by omega)).trans
      (h.direct (2*q-1) (by omega) hd' (by omega))
  exact h.direct _ (by omega) hd (by omega)

theorem Row.combine (h : Row p q r B) {f : ℕ}
    (hl : 0<l) (hx : 0<x) (hy : 0<y)
    (_h₀ : p*l<2*(p*q)) (h₁ : x*y*l<2*(p*q)) (h₂ : q≤y*l)
    (hh : w r p+w r l ≤ w r (p*l)+w r 1+(e:ℝ)*tax B)
    (hh' : w r (x*l)+w r (y*l) ≤ w r (x*y*l)+w r l + (f:ℝ)*tax B) :
    Line p q r B (p*l) (x*l) (e+f) := by
  have hs := h.W _ _ h.hq.pos h₂
  have ht := h.W _ _ (Nat.mul_pos (Nat.mul_pos hx hy) hl) h₁.le
  unfold Line
  push_cast
  linarith only [hs,ht,hh,hh',h.bound]

theorem Row.interval (h : Row p q r B)
    (l x y : ℕ) (hl : ¬2∣l) (hx : ¬2∣x) (hy : ¬2∣y)
    (ho : ¬p∣l) (hc : ∀ t,t.Prime → t∣x → ¬t∣y)
    (h₀ : p*l<2*(p*q)) (h₁ : x*y*l<2*(p*q)) (h₂ : q≤y*l) :
    Line p q r B (p*l) (x*l) (Nat.log 3 l+Nat.log 3 x*Nat.log 3 y) := by
  apply h.combine (by omega) (by omega) (by omega) h₀ h₁ h₂
  · simpa only [mul_one] using h.left_prime h.hp
      (show ¬2∣p*l*1 by rw [mul_one];exact no_two h.op hl) ho (by rwa [mul_one])
  simpa only [Nat.cast_mul] using h.super (no_two (no_two hx hy) hl) hc h₁

theorem Row.prime_line (h : Row p q r B) (l x y : ℕ) (hl : ¬2∣l) (hx : ¬2∣x) (hy : ¬2∣y)
    (ho : ¬p∣l) (hp : x.Prime) (hc : ¬x∣y)
    (h₀ : p*l<2*(p*q)) (h₁ : x*y*l<2*(p*q)) (h₂ : q≤y*l) :
    Line p q r B (p*l) (x*l) (Nat.log 3 l+Nat.log 3 y) := by
  apply h.combine (by omega) (by omega) (by omega) h₀ h₁ h₂
  · simpa only [mul_one] using h.left_prime h.hp
      (show ¬2∣p*l*1 by rw [mul_one];exact no_two h.op hl) ho (by rwa [mul_one])
  exact h.left_prime hp (no_two (no_two hx hy) hl) hc h₁

end A211384OddTriple.Weighted
#print axioms A211384OddTriple.Weighted.Row.overlap
#print axioms A211384OddTriple.Weighted.Row.direct'
#print axioms A211384OddTriple.Weighted.Row.interval
#print axioms A211384OddTriple.Weighted.Row.prime_line
