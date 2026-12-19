import A211384Track22OffsetLPrice

/-!
# The rough offset has small relative growth
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem offset_rough_pair (ht : 1<t)
    (hh : t<b^3) (hr : ∀ r, IsPrime r → r∣t → b<r) :
    IsPrime t ∨ ∃ r s, IsPrime r ∧ IsPrime s ∧ b<r ∧ b<s ∧ t=r*s := by
  by_cases hp : IsPrime t
  · exact .inl hp
  obtain ⟨r,x,h₁,he,hx,_⟩ := big_factor ht hp
  have hs : IsPrime x := by
    apply Classical.byContradiction
    intro hn
    obtain ⟨s,y,h₂,h₃,hy,_⟩ := big_factor hx hn
    obtain ⟨m,hm,hd,hw⟩ := offset_small_factor h₁.large h₂.large hy
      (by rw [he,h₃] : t=r*(s*y))
    have hv := hr m hm hd
    exact Nat.not_le_of_lt hh (Nat.le_trans (Nat.pow_le_pow_left (Nat.le_of_lt hv) _) hw)
  exact .inr ⟨r,x,h₁,hs,hr _ h₁ ⟨x,he⟩,
    hr _ hs (by rw [he];exact Nat.dvd_mul_left ..),he⟩

theorem Prior.offset_rough_price (h : Prior n) (hz : 24≤z)
    (ht : 1<t) (hh : t<b^3) (hb : 2000*z≤b)
    (hr : ∀ r, IsPrime r → r∣t → b<r) (hn : t<n) :
    Q 3 z * (a t-a (t-1)) ≤ a (t-1) := by
  rcases offset_rough_pair ht hh hr with hp|⟨r,s,hpr,hs,hx,hy,he⟩
  · have hv := hr _ hp (Nat.dvd_refl _)
    have ha := prime_step hp (by omega)
    rw [show a t-a (t-1)=1 by omega,Nat.mul_one]
    have hh := Nat.le_mul_of_pos_right (Q 3 z) (positive (by omega : 0<z))
    rw [quot] at hh
    exact Nat.le_trans hh (term_mono (by omega))
  have hv := Nat.mul_pos (by omega : 0<r) (by omega : 0<s)
  have hu := Nat.le_mul_of_pos_right r (by omega : 0<s)
  have ha := step_le (by omega : 3≤t)
  have hc := Nat.mul_le_mul_left (Q 3 z) (by omega : a t-a (t-1) ≤ modulus t)
  subst t
  exact Nat.le_trans hc (h.offset_lift_price hz hpr hs (by omega) (by omega) hn)

end A211384Rounding
#print axioms A211384Rounding.offset_rough_pair
#print axioms A211384Rounding.Prior.offset_rough_price
