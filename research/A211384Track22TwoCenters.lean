import A211384Track22SharedPeak

/-!
# Squaring a doubling quotient across two larger low centers
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}


theorem Prior.two_centers (h : Prior n) (hd : 1<d) (hw : 10*d≤w)
    (hx : 3*w≤x) (hn : 4*x<n) (hl : Q 2 w≤b) (hc : Q 2 x≤b) :
    Q 2 d*Q 2 d≤b*b*Q 2 (2*x) := by
  let u := w-2*d
  have hu : 1<u := by unfold u;omega
  have hs := h.straddle_three (u:=u) hd (by unfold u;omega) (by unfold u;omega)
    (by unfold u;omega) hl
  obtain ⟨m,hm,h₁,h₂⟩ := ceil_mul (by omega : 0<u) (by omega : 0<x)
  have hy : 3*(m*u)≤2*(2*x) := by unfold u at *;omega
  have hv := h.scale threePrime hu hm (.inl (by decide)) (by omega)
  have hh : Q 3 (m*u)≤b*Q 2 (2*x) := by
    apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<x))
    have hi := Nat.mul_le_mul_right (a x) hc
    rw [quot] at hi
    have hj := Nat.mul_le_mul_left (Q 2 (2*x)) hi
    rw [quot,←Nat.mul_assoc (Q 2 (2*x)),Nat.mul_comm (Q 2 (2*x))] at hj
    have ht := Nat.mul_le_mul_left (Q 3 (m*u)) (term_mono h₁)
    rw [quot] at ht
    exact Nat.le_trans ht (Nat.le_trans (term_mono hy) hj)
  rw [Nat.mul_assoc]
  exact Nat.le_trans hs (Nat.mul_le_mul_left _ (Nat.le_trans hv hh))

theorem Prior.four_centers (h : Prior n) (hd : 1<d)
    (hi : 10*d≤i) (hj : 3*i≤j) (hw : 20*j≤w) (hx : 3*w≤x)
    (hn : 4*x<n) (h₁ : Q 2 i≤b) (h₂ : Q 2 j≤b) (hl : Q 2 w≤b) (hc : Q 2 x≤b) :
    (Q 2 d)^4≤b^6*Q 2 (2*x) := by
  have hs := h.two_centers hd hi hj (by omega) h₁ h₂
  have ht := h.two_centers (by omega : 1<2*j) (by omega) hx hn hl hc
  have hv := Nat.mul_le_mul hs hs
  rw [Nat.mul_mul_mul_comm (b*b)] at hv
  have hh := Nat.le_trans hv (Nat.mul_le_mul_left _ ht)
  rw [←Nat.mul_assoc _ (b*b),←Nat.pow_two (Q 2 d),←Nat.pow_two (Q 2 d^2),
    ←Nat.pow_mul,←Nat.pow_two (b*b),←Nat.pow_two b,←Nat.pow_mul,←Nat.pow_add] at hh
  exact hh

def Band (n b x : Nat) := 1<x ∧ 2*x<n ∧ Q 2 x≤b

theorem Band.restrict (h : Band n b x) (hp : Prior n) (ho : ¬2∣x)
    (hd : d∣x) (hl : 1<d) : Band n b d := by
  have ht := Nat.le_of_dvd (by have := h.1;omega : 0<x) hd
  exact ⟨hl,by have := h.2.1;omega,Nat.le_trans (hp.odd_divisor hl ho hd h.2.1) h.2.2⟩

end A211384Rounding
#print axioms A211384Rounding.Prior.two_centers
#print axioms A211384Rounding.Prior.four_centers
#print axioms A211384Rounding.Band.restrict
