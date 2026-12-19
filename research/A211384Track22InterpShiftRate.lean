import A211384Track22InterpShiftOddLarge

/-!
# Pointwise ratio bounds outside the three-factor case
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem shift_mult_le (hl : 3≤i) (hh : b<multiplier i) :
    b*a i≤(b+1)*a (i-1) := by
  have hm := Nat.mul_le_mul_right (modulus i) (show b+1≤multiplier i from hh)
  rw [multiplier_eq (by omega),Nat.add_mul,Nat.one_mul] at hm
  have hv := step_le hl
  have he := Nat.mul_le_mul_left b hv
  rw [Nat.mul_add] at he
  rw [Nat.add_mul,Nat.one_mul]
  omega

def ShiftEarly (i b : Nat) : Prop :=
  (b+1)*a (i-1)<b*a i ∧ multiplier i≤b ∧
    ∃ p q x, IsPrime p ∧ IsPrime q ∧ 1<x ∧ i=p*(q*x)

theorem shift_basic (hb : 0<b) (hl : b+2≤i) (hs : ¬ShiftEarly i b)
    (hh : (b+1)*a (i-1)<b*a i) :
    ∃ p q, IsPrime p ∧ IsPrime q ∧ i=p*q := by
  obtain ⟨hc,hm⟩ := shift_small hl hh hb
  obtain ⟨p,y,hp,he,hy,_⟩ := big_factor (by omega) hc
  by_cases ha : IsPrime y
  · exact ⟨p,y,hp,ha,he⟩
  obtain ⟨q,x,hq,he',hx,_⟩ := big_factor hy ha
  exact False.elim (hs ⟨hh,hm,p,q,x,hp,hq,hx,by rw [he,he']⟩)

theorem Prior.shift_even_rate (h : Prior n) (hl : 115≤i) (hn : i<n) (he : 2∣i)
    (hs : ¬ShiftEarly i 3) : 3*a i≤4*a (i-1) := by
  apply Nat.le_of_not_lt
  intro hh
  obtain ⟨p,q,hp,hq,rfl⟩ := shift_basic (by decide) (by omega) hs hh
  have ha : ∀ s, IsPrime s → p*q=2*s → False := by
    intro s hq' ht
    have hm := semi_mod twoPrime hq'
    rw [show a 2=3 by decide,←ht] at hm
    have hv := Nat.mul_le_mul_right (a s) (h.shift_twelve (by omega : 29≤s) (by omega))
    rw [quot,←ht] at hv
    have := step_le (by omega : 3≤p*q)
    omega
  by_cases hu : 2∣p
  · exact ha q hq (by rw [(hp.factors _ hu).resolve_left (by decide) |>.symm])
  have hv := (twoPrime.coprime_of_not_dvd hu).dvd_of_dvd_mul_left he
  exact ha p hp (by rw [Nat.mul_comm p,((hq.factors _ hv).resolve_left (by decide)).symm])

theorem Prior.shift_odd_rate (h : Prior n) (hl : 115≤i) (hn : i<n) (ho : ¬2∣i)
    (hs : ¬ShiftEarly i 7) : 7*a i≤8*a (i-1) := by
  apply Nat.le_of_not_lt
  intro hh
  obtain ⟨p,q,hp,hq,rfl⟩ := shift_basic (by decide) (by omega) hs hh
  exact Nat.not_le_of_lt hh (shift_mult_le (by omega)
    (h.shift_odd_semi hp hq (by omega) ho hn))

theorem Prior.shift_fine_rate (h : Prior n) (hl : 115≤i) (hn : i<n)
    (ho : ¬2∣i) (ht : ¬3∣i) (hs : ¬ShiftEarly i 20) : 20*a i≤21*a (i-1) := by
  apply Nat.le_of_not_lt
  intro hh
  obtain ⟨p,q,hp,hq,rfl⟩ := shift_basic (by decide) (by omega) hs hh
  have hv := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 20 (semi_mod hp hq))
    (h.shift_twenty hp hq hl ho ht hn)
  rw [←multiplier_eq (by omega : 0<p*q)] at hv
  exact Nat.not_le_of_lt hh (shift_mult_le (by omega) (Nat.lt_of_mul_lt_mul_right hv))

theorem shift_four_rate (hl : 115≤i) (hd : 4∣i) (hs : ¬ShiftEarly i 100) :
    100*a i≤101*a (i-1) := by
  apply Nat.le_of_not_lt
  intro hh
  obtain ⟨p,q,hp,hq,rfl⟩ := shift_basic (by decide) (by omega) hs hh
  have ha : ∀ s, IsPrime s → p*q=2*s → False := by
    intro s hq' ht
    rw [ht] at hl hd
    have := hq'.factors 2 (by omega)
    omega
  by_cases hu : 2∣p
  · exact ha q hq (by rw [((hp.factors _ hu).resolve_left (by decide)).symm])
  have hv := (twoPrime.coprime_of_not_dvd hu).dvd_of_dvd_mul_left (by omega : 2∣p*q)
  exact ha p hp (by rw [Nat.mul_comm p,((hq.factors _ hv).resolve_left (by decide)).symm])

end A211384Rounding
#print axioms A211384Rounding.shift_mult_le
#print axioms A211384Rounding.shift_basic
#print axioms A211384Rounding.Prior.shift_even_rate
#print axioms A211384Rounding.Prior.shift_odd_rate
#print axioms A211384Rounding.Prior.shift_fine_rate
#print axioms A211384Rounding.shift_four_rate
