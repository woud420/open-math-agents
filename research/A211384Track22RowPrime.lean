import A211384Track22SourceUse

/-!
# A prime above a multiple forces two consecutive equal quotients or a fall
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem pin_quotients (hk : 1<k) (hx : 0<x)
    (he : a (x+1)=a x+1) (hb : b≤a x)
    (hl : b≤Q k x) (hu : Q k (x+1)≤b) :
    Q k x=b ∧ Q k (x+1)=b ∧ a (k*(x+1))=a (k*x)+b := by
  have ht := gap (Nat.mul_le_mul_left k (Nat.le_succ x))
  have h₁ := Nat.mul_le_mul_right (a x) hl
  have h₂ := Nat.mul_le_mul_right (a (x+1)) hu
  rw [quot] at h₁
  rw [quot,he,Nat.mul_add,Nat.mul_one] at h₂
  rw [Nat.mul_succ] at ht h₂
  have ha : Q k x≤b := by
    apply Nat.le_of_not_lt
    intro hg
    have := Nat.mul_le_mul_right (a x) (by omega : b+1≤Q k x)
    rw [quot,Nat.add_mul,Nat.one_mul] at this
    omega
  have hc := unit_carry (by omega : 0<k) (by omega : 1<x+1)
    (by rw [Nat.add_sub_cancel];exact he) (by omega : b≤a (x+1)) (by rwa [Nat.add_sub_cancel])
  have h₃ := Nat.le_antisymm ha hl
  have h₄ := Nat.le_antisymm hu hc
  exact ⟨h₃,h₄,by rw [←quot k (x+1),←quot k x,h₃,h₄,he,Nat.mul_add,Nat.mul_one]⟩

theorem offset_record (h : Prior (p*q*z)) (hz : 1<z) (hk : 1<k)
    (ht : t=k*z+1) (hp : 6*k*t≤p) (hq : 4*k*(t*t)≤q)
    (hl : Q p (q*z)≤Q p z) (hs : a t≤a (k*z)+a z) : Q k t≤Q k z := by
  have hv := lt_index hk (by omega : 0<z)
  have hh := h.offset_upper hz hk (by omega : 1<t) ht hp hq hl
  apply Nat.le_of_not_lt
  intro he
  have := Nat.mul_le_mul_right (a z) (by omega : Q k z+1≤Q k t)
  rw [Nat.add_mul,quot,Nat.one_mul] at this
  omega

theorem Peak.pin (h : Peak p q z) (hk : 1<k)
    (ht : t=k*z+1) (hp : 6*k*t≤p) (hq : 4*k*(t*t)≤q) (hr : IsPrime t)
    (hl : Q k z≤Q k (k*z)) :
    Q k (k*z)=Q k z ∧ Q k t=Q k z ∧ a (k*t)=a (k*(k*z))+Q k z := by
  have hz := h.base
  have hv := lt_index hk (by omega : 0<z)
  have he := prime_step hr (by omega)
  rw [show t-1=k*z by omega] at he
  have ha := offset_record h.before hz hk ht hp hq (Nat.le_of_lt h.loss)
    (by have := positive (by omega : 0<z);omega)
  have hb := Nat.le_mul_of_pos_right (Q k z) (positive (by omega : 0<z))
  rw [quot] at hb
  subst t
  exact pin_quotients hk (by omega) he hb hl ha

theorem pin_multiple (hh : a (k*t)=a (k*x)+b) : a k∣b := by
  have hs := Nat.dvd_sub (divides (Nat.dvd_mul_right k t)) (divides (Nat.dvd_mul_right k x))
  rwa [hh,Nat.add_sub_cancel_left] at hs

theorem Peak.pin_odd (h : Peak p q z) (hk : 1<k) (ho : ¬2∣k)
    (ht : t=k*z+1) (hp : 6*k*t≤p) (hq : 4*k*(t*t)≤q) (hr : IsPrime t) :
    Q k (k*z)=Q k z ∧ Q k t=Q k z ∧ a (k*t)=a (k*(k*z))+Q k z ∧
    a k∣Q k z := by
  have hz := h.base
  have hv := lt_index hk (by omega : 0<z)
  have hx := offset_fits hz hk (by omega : 1<t) ht hp hq
  have hi := Nat.mul_le_mul_left k (by omega : k*z≤t)
  have hh := h.before.row (by omega : 0<k) (by omega : 0<k) hz (.inl ho) (by omega)
  obtain ⟨ha,hb,hc⟩ := h.pin hk ht hp hq hr hh
  exact ⟨ha,hb,hc,pin_multiple hc⟩

theorem Peak.pin_binary (h : Peak p q z)
    (ht : t=2*z+1) (hp : 12*t≤p) (hq : 8*(t*t)≤q) (hr : IsPrime t)
    (hc : ¬3∣Q 2 z) : Q 2 (2*z)<Q 2 z := by
  apply Nat.lt_of_not_ge
  intro hh
  have hi := pin_multiple (h.pin (by decide) ht hp hq hr hh).2.2
  exact hc (by rw [show a 2=3 by decide] at hi;exact hi)

end A211384Rounding
#print axioms A211384Rounding.pin_quotients
#print axioms A211384Rounding.offset_record
#print axioms A211384Rounding.Peak.pin
#print axioms A211384Rounding.Peak.pin_odd
#print axioms A211384Rounding.Peak.pin_binary
