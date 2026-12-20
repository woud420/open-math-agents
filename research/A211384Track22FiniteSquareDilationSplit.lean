import A211384Track22FiniteSquareDilationLow

/-!
# A single exception for close coprime odd divisor pairs
-/
namespace A211384Rounding

open Finset
variable {x y i j k p n d b t u v r s m l M J A B C R N W H D : ℕ}


variable {q z : ℕ}

theorem DilationSmall.split (hc : DilationSmall k H b) (h : Prior n)
    (hx : 2*dilationStart k H^2≤x) (hn : 2*x<n) (hb : Q 2 x≤b)
    (ha : p*q∣x) (hp : ¬2∣p) (hq : ¬2∣q) (hl : p<q) (hu : q≤2*p) :
    p*q=x ∧ q=p+2 := by
  obtain ⟨t,rfl⟩ := ha
  have h₀ := hc.size
  rw [Nat.pow_two] at hx
  have hh := Nat.le_mul_of_pos_right (dilationStart k H) (by omega : 0<dilationStart k H)
  have ht := Nat.pos_of_mul_pos_left (by omega : 0<p*q*t)
  have hs : dilationStart k H≤p*t := by
    apply Nat.le_of_not_lt
    intro he
    have hi := Nat.le_mul_of_pos_right p ht
    have hj := Nat.mul_lt_mul_of_le_of_lt (by omega : q≤2*dilationStart k H) he (by omega)
    rw [Nat.mul_left_comm q p t,←Nat.mul_assoc, Nat.mul_assoc 2] at hj
    omega
  have h₁ := h.row (by decide : 0<2) (by omega : 0<q)
    (by omega : 1<p*t) (.inr hq)
    (by rw [Nat.mul_left_comm q p t,←Nat.mul_assoc p q t];exact hn)
  have ht' := Nat.mul_le_mul_right t (by omega : p+2≤q)
  rw [Nat.add_mul] at ht'
  have h₂ := h.row (by decide : 0<2) (by omega : 0<p)
    (by omega : 1<q*t) (.inr hp) (by rw [←Nat.mul_assoc p q t];exact hn)
  rw [Nat.mul_left_comm q p t,←Nat.mul_assoc p q t] at h₁
  rw [←Nat.mul_assoc p q t] at h₂
  have h₃ : q*t<p*t+4 := by
    apply Nat.lt_of_not_ge
    intro he
    have hi := Nat.mul_le_mul_right t hu
    rw [Nat.mul_assoc] at hi
    have hj := Nat.le_mul_of_pos_left (q*t) (by omega : 0<p)
    rw [←Nat.mul_assoc] at hj
    have hv := h.dilation_spacing hc.depth hc.bits hc.room hs he hi
      (by omega) (Nat.le_trans h₁ hb) (Nat.le_trans h₂ hb)
    rw [←Nat.pow_two,←Nat.pow_mul] at hv
    exact Nat.not_le_of_lt hv (Nat.le_trans
      (Nat.pow_le_pow_right (by have := hc.base;omega) (by omega)) hc.cap)
  have h₄ : t=1 := by omega
  subst t
  rw [Nat.mul_one,Nat.mul_one] at h₃
  exact ⟨by rw [Nat.mul_one],by omega⟩

def DilationSeparated (x : ℕ) : Prop :=
  ∀ p q, IsPrime p → IsPrime q → 2<p → p<q → p∣x → q∣x → 2*p<q

theorem DilationSmall.separate (hc : DilationSmall k H b) (h : Prior n)
    (hx : 2*dilationStart k H^2≤x) (hn : 2*x<n) (hb : Q 2 x≤b)
    (ht : ThreeDistinct x) : DilationSeparated x := by
  intro p q hp hq h₀ hl hd he
  have hu := hp.coprime_of_not_dvd (d:=q) (fun hf=>by have := hq.factors p hf;omega)
  apply Nat.lt_of_not_ge
  intro hs
  have ha := hc.split h hx hn hb (hu.mul_dvd_of_dvd_of_dvd hd he)
    (odd_prime_not_even hp h₀) (odd_prime_not_even hq (by omega)) hl hs
  rw [←ha.1] at ht
  exact no_three_pair hp hq ht

end A211384Rounding
#print axioms A211384Rounding.DilationSmall.split
#print axioms A211384Rounding.DilationSmall.separate
