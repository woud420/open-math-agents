import A211384MidLadderRows

/-!
# Overlapping intervals for every small first multiplier
-/
namespace A211384Short.Mid
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short.Triple
set_option maxHeartbeats 5000000
set_option maxRecDepth 48000

variable {p q r w u v i j k m n x y z N B C G H : ℕ}

private def span (p : ℕ) := 2*((3*p+1)/4)+1
private def slot (q z : ℕ) := 2*((q+z-1)/(2*z))+1

private theorem span_ok (hp : 2≤p) :
    3*p ≤ 2*span p ∧ 5*span p≤9*p ∧ ¬2∣span p := by
  by_cases h : p<6
  · interval_cases p <;> decide
  unfold span
  omega

private theorem slot_ok (hq : 0<q) (hz : 0<z) :
    0<slot q z ∧ ¬2∣slot q z ∧ q≤z*slot q z ∧ z*slot q z<q+2*z := by
  have h₀ := Nat.lt_mul_div_succ (q+z-1) (show 0<2*z by omega)
  have h₁ := Nat.mul_div_le (q+z-1) (2*z)
  rw [mul_add,mul_one] at h₀
  rw [show z*slot q z=2*z*((q+z-1)/(2*z))+z by unfold slot;ring]
  unfold slot
  omega

private theorem window_span (hp : 2≤p) (hz : 0<z) (hq : 18*z ≤ q)
    (hr : 1<r) (he : ¬Decrease (2*(p*q*r)))
    (hb : Bound (2*(p*q*r)) p q r G C) :
    G*a (span p*slot q z*r) ≤ C*a (p*slot q z*r) := by
  obtain ⟨hx,hx₁,hx₂⟩ := span_ok hp
  obtain ⟨hl,hl₁,hl₂,hl₃⟩ := slot_ok (by omega : 0<q) hz
  have cap₁ : slot q z < 2*q :=
    (Nat.le_mul_of_pos_left _ hz).trans_lt (hl₃.trans_le (by omega))
  have cap₂ : span p*z*slot q z < 2*p*q := by
    apply Nat.lt_of_mul_lt_mul_left (a:=5)
    calc
      _ = 5*span p*(z*slot q z) := by ring
      _ ≤ 9*p*(z*slot q z) := Nat.mul_le_mul_right _ hx₁
      _ = p*(9*(z*slot q z)) := by ring
      _ < p*(10*q) := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
      _ = _ := by ring
  apply interval he hb (by omega) hr hl (by omega) hz (.inr hl₁) (.inl hx₂) _ _ hl₂
  · rw [←mul_assoc 2,←mul_assoc 2,mul_comm 2 p,mul_assoc p 2]
    exact Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left cap₁ (by omega)) (by omega)
  rw [←mul_assoc 2,←mul_assoc 2]
  exact Nat.mul_lt_mul_of_pos_right cap₂ (by omega)

private theorem slot_pair (hp : 2≤p) (hu : 0<u) (hq : 280*u ≤ q) :
    p * slot q (5*u) ≤ span p * slot q (7*u) ∧
    p * slot q (7*u) ≤ span p * slot q (10*u) := by
  have h₁ := slot_ok (by omega : 0<q) (show 0<5*u by omega)
  have h₂ := slot_ok (by omega : 0<q) (show 0<7*u by omega)
  have h₃ := slot_ok (by omega : 0<q) (show 0<10*u by omega)
  have h₄ := (span_ok hp).1
  have step (i j : ℕ) (h : 2*u*i≤3*u*j) : p*i ≤ span p*j := by
    have h₀ := Nat.le_of_mul_le_mul_left (show u*(2*i)≤u*(3*j) by convert h using 1 <;> ring) hu
    apply Nat.le_of_mul_le_mul_left _ (show 0<2 by decide)
    calc
      _ = p*(2*i) := by ring
      _ ≤ p*(3*j) := Nat.mul_le_mul_left _ h₀
      _ = 3*p*j := by ring
      _ ≤ 2*span p*j := Nat.mul_le_mul_right _ h₄
      _ = _ := by ring
  rw [mul_assoc 5] at h₁
  rw [mul_assoc 7] at h₂
  rw [mul_assoc 10] at h₃
  constructor <;> apply step <;> rw [mul_assoc,mul_assoc 3] <;> omega


private theorem chain_all (hp : 2≤p) (hq : 140*2^k ≤ q)
    (hr : 1<r) (he : ¬Decrease (2*(p*q*r)))
    (hb : Bound (2*(p*q*r)) p q r G C) :
    G^(2*k+1)*a (span p*slot q 5*r) ≤ C^(2*k+1)*a (p*slot q (5*2^k)*r) := by
  induction k with
  | zero =>
    simp only [mul_zero,zero_add,pow_one,pow_zero,mul_one]
    exact window_span hp (by decide) (by norm_num at hq;omega) hr he hb
  | succ k ih =>
    rw [pow_succ 2 k] at hq ⊢
    have hu : 0<(2:ℕ)^k := by positivity
    have h₁ := ih (by omega)
    have h₂ := window_span hp (show 0<7*2^k by omega) (by omega) hr he hb
    have h₃ := window_span hp (show 0<10*2^k by omega) (by omega) hr he hb
    have h₄ := slot_pair hp hu (show 280*2^k ≤ q by omega)
    have h₅ := (Nat.mul_le_mul_left G (increasing.monotone (Nat.mul_le_mul_right r h₄.1))).trans h₂
    have h₆ := (Nat.mul_le_mul_left G (increasing.monotone (Nat.mul_le_mul_right r h₄.2))).trans h₃
    rw [show 2*(k+1)+1=2*k+1+1+1 by omega,
        show 5*(2^k*2)=10*2^k by ring,pow_succ' G,pow_succ' G,pow_succ C,pow_succ C (2*k+1)]
    rw [mul_assoc,mul_assoc G,mul_assoc (C^(2*k+1)*C),mul_assoc (C^(2*k+1))]
    apply (Nat.mul_le_mul_left G (Nat.mul_le_mul_left G h₁)).trans
    rw [mul_left_comm G (C^(2*k+1)),mul_left_comm G (C^(2*k+1))]
    apply Nat.mul_le_mul_left
    apply (Nat.mul_le_mul_left G h₅).trans
    rw [mul_left_comm G C]
    exact Nat.mul_le_mul_left _ h₆


theorem total_ceiling (hp : 2≤p) (hq : 140*2^k ≤ q)
    (hr : 1<r) (he : ¬Decrease (2*(p*q*r)))
    (hb : Bound (2*(p*q*r)) p q r G C) :
    ∃ u v, 0<u ∧ 2*2^k*u<p*q*r/2 ∧ 3*(p*q*r/2)<5*v+1 ∧
      G^(2*k+1)*a v ≤ C^(2*k+1)*a u := by
  have hu : 0<(2:ℕ)^k := by positivity
  have h₁ := slot_ok (by omega : 0<q) (show 0<5 by decide)
  have h₂ := slot_ok (by omega : 0<q) (show 0<5*2^k by omega)
  refine ⟨p*slot q (5*2^k)*r,span p*slot q 5*r,
    Nat.mul_pos (Nat.mul_pos (by omega) h₂.1) (by omega),?_,?_,chain_all hp hq hr he hb⟩
  · have hi : 4*2^k*slot q (5*2^k)<q := by
      rw [mul_assoc 5] at h₂
      rw [mul_assoc 4]
      omega
    have ha := Nat.mul_le_mul_left p (show 4*2^k*slot q (5*2^k)+1≤q from hi)
    rw [mul_add,mul_one] at ha
    have hb := Nat.mul_le_mul_right r ha
    rw [add_mul,show p*(4*2^k*slot q (5*2^k))*r = 2*(2*2^k*(p*slot q (5*2^k)*r)) by ring] at hb
    have := Nat.mul_le_mul hp hr
    omega
  have hi := Nat.mul_le_mul (span_ok hp).1 h₁.2.2.1
  have hj := Nat.mul_le_mul_right r (show 3*(p*q) ≤ 10*(span p*slot q 5) by convert hi using 1 <;> ring)
  rw [mul_assoc 3,mul_assoc 10] at hj
  omega

end A211384Short.Mid
#print axioms A211384Short.Mid.total_ceiling
