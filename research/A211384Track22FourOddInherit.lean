import A211384Track22FourOddSeparate

/-!
# Nine low divisors and comparison after the square inequality
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s l : Nat}

theorem Prior.fo_low_grid (h : Prior n) (hp : IsPrime p) (hq : IsPrime q) (hr : IsPrime r)
    (ho : 3≤p) (hi : p<q) (hj : q<r) (hx : 0<x) (he : FoSupported p q r x)
    (hn : 2*(p*(q*(r*x)))<n) (hc : Q 2 (p*(q*(r*x)))≤b) :
    Q 2 q≤b ∧ Q 2 r≤b ∧ Q 2 (p*q)≤b ∧ Q 2 (p*r)≤b ∧
    Q 2 (q*x)≤b ∧ Q 2 (r*x)≤b ∧ Q 2 (p*(q*x))≤b ∧ Q 2 (p*(r*x))≤b ∧ Q 2 (q*(r*x))≤b := by
  have hav := fo_odd hp hq hr ho hi hj he
  have low : ∀ d, 1<d → d ∣ p*(q*(r*x)) → Q 2 d≤b := fun _ hd hl =>
    Nat.le_trans (h.odd_divisor hd hav hl hn) hc
  have h₁ := Nat.le_mul_of_pos_right q hx
  have h₂ := Nat.le_mul_of_pos_right r hx
  have h₃ := Nat.le_mul_of_pos_left q (by omega : 0<p)
  have h₄ := Nat.le_mul_of_pos_left r (by omega : 0<p)
  have h₅ := Nat.le_mul_of_pos_left (q*x) (by omega : 0<p)
  have h₆ := Nat.le_mul_of_pos_left (r*x) (by omega : 0<p)
  have h₇ := Nat.le_mul_of_pos_left (r*x) (by omega : 0<q)
  refine ⟨low (q) (by omega) ⟨p*(r*x),by ac_rfl⟩,?_⟩
  refine ⟨low (r) (by omega) ⟨p*(q*x),by ac_rfl⟩,?_⟩
  refine ⟨low (p*q) (by omega) ⟨r*x,by ac_rfl⟩,?_⟩
  refine ⟨low (p*r) (by omega) ⟨q*x,by ac_rfl⟩,?_⟩
  refine ⟨low (q*x) (by omega) ⟨p*r,by ac_rfl⟩,?_⟩
  refine ⟨low (r*x) (by omega) ⟨p*q,by ac_rfl⟩,?_⟩
  refine ⟨low (p*(q*x)) (by omega) ⟨r,by ac_rfl⟩,?_⟩
  refine ⟨low (p*(r*x)) (by omega) ⟨q,by ac_rfl⟩,?_⟩
  exact low (q*(r*x)) (by omega) ⟨p,by ac_rfl⟩

theorem Prior.fo_balance (h : Prior n) (hp : IsPrime p) (hq : IsPrime q) (hr : IsPrime r)
    (hf : FixPlan p k m) (ht : 1000*(p*p)≤q) (hl : 3≤p) (hi : p<q) (hj : q<r)
    (hx : 0<x) (he : FoSupported p q r x) (hn : 2*(p*(q*(r*x)))<n)
    (hc : Q 2 (p*(q*(r*x)))≤b) (hm : a (p*(q*(r*x)))≤b*modulus (p*(q*(r*x)))) :
    Q p (r*x)≤b^(2*k+5)*Q p (q*x) := by
  obtain ⟨_,_,_,_,_,h₂,_,h₄,h₅⟩ := h.fo_low_grid hp hq hr hl hi hj hx he hn hc
  have h₆ := Nat.le_mul_of_pos_right r hx
  have hs := h.fix_all_square hf ht (by omega : p<r*x) hn h₂ h₄ h₅ hc
  rw [Nat.pow_two] at hs
  have hm' := fo_two_upper hp hq hr hx he hm
  rw [Nat.mul_comm (Q p (r*x))] at hm'
  rw [Nat.pow_succ b (2*k+4)]
  exact square_cancel (q_pos (by omega : 0<p) (by omega : 0<r*x)) hs hm'

end A211384Rounding
#print axioms A211384Rounding.Prior.fo_low_grid
#print axioms A211384Rounding.Prior.fo_balance
