import A211384Track22RowPrime

/-!
# Propagating an offset bound through all available multiples
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

def FixedRow (k x b d : Nat) :=
  ∀ i, 0<i → i*x≤d → Q k (i*x)=b

theorem Prior.offset_ceiling (h : Prior (p*q*z)) (hz : 1<z) (hk : 1<k)
    (ht : t=k*z+1) (hp : 6*k*t≤p) (hq : 4*k*(d*t)≤q)
    (hl : Q p (q*z)≤Q p z) (hs : a t≤a (k*z)+a z)
    (hi : 1<i) (hd : i≤d) : Q k i≤Q k z := by
  have hh := h.offset_upper hz hk hi ht hp
    (Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hd)) hq) hl
  apply Nat.le_of_not_lt
  intro he
  have := Nat.mul_le_mul_right (a z) (by omega : Q k z+1≤Q k i)
  rw [Nat.add_mul,quot,Nat.one_mul] at this
  omega

theorem Prior.offset_stays (h : Prior (p*q*z)) (hz : 1<z) (hk : 1<k)
    (ht : t=k*z+1) (hp : 6*k*t≤p) (hq : 4*k*(d*t)≤q)
    (hl : Q p (q*z)≤Q p z) (hs : a t≤a (k*z)+a z) (ho : ¬2∣k)
    (hx : 1<x) (he : Q k x=Q k z) :
    FixedRow k x (Q k z) d := by
  intro i hi hd
  have ha := Nat.lt_of_lt_of_le hx (Nat.le_mul_of_pos_left _ hi)
  have hb := offset_fits hz hk ha ht hp
    (Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hd)) hq)
  exact Nat.le_antisymm (h.offset_ceiling hz hk ht hp hq hl hs ha hd)
    (Nat.le_trans (Nat.le_of_eq he.symm) (h.row (by omega) hi hx (.inl ho) hb))

theorem Peak.fixed_rows (h : Peak p q z) (hk : 1<k) (ho : ¬2∣k)
    (ht : t=k*z+1) (hp : 6*k*t≤p) (hq : 4*k*(d*t)≤q) (hr : IsPrime t)
    (hd : t≤d) :
    FixedRow k z (Q k z) d ∧ FixedRow k t (Q k z) d := by
  have hz := h.base
  have hv := lt_index hk (by omega : 0<z)
  have hs : a t≤a (k*z)+a z := by
    have hm := prime_step hr (by omega)
    rw [show t-1=k*z by omega] at hm
    have := positive (by omega : 0<z)
    omega
  have ha (x : Nat) := h.before.offset_stays (x:=x) hz hk ht hp hq (Nat.le_of_lt h.loss) hs ho
  have hb := h.pin_odd hk ho ht hp
    (Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hd)) hq) hr
  exact ⟨ha z hz rfl,ha t hr.large hb.2.1⟩

end A211384Rounding
#print axioms A211384Rounding.Prior.offset_ceiling
#print axioms A211384Rounding.Prior.offset_stays
#print axioms A211384Rounding.Peak.fixed_rows
