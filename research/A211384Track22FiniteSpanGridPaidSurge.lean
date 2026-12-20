import A211384Track22FiniteSpanGridLocalizedCut

/-!
# Weight the remaining source contributions by totients
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

variable {i e D : Nat}

def SpanPaidSurge (p x v t D : Nat) :=
  ∃ i e, i∈tieSupply p x (D*a x) ∧ e∣multiplier (p*i) ∧ e∣K p x ∧
    a v^(t*i.totient)<e^((t+1)*(x-x.totient))

theorem span_paid_surge (hp : IsPrime p) (hx : 1<x) (hu : x≤u) (hv : x≤v)
    (hc : a u*a v<modulus (p*x)) (hD : 0<D) (hl : D^(t+1)≤a v) :
    SpanPaidSurge p x v t D := by
  let d := D*a x
  let G := tieGain p d (tieSupply p x d)
  have hp' := hp.large
  have hx' : 0<x := by omega
  have hd : 0<d := Nat.mul_pos hD (positive hx')
  have hm := tie_gain_supply hp hx' hd (Nat.dvd_mul_left ..)
  have hg : a v < G*D := by
    apply Nat.lt_of_mul_lt_mul_right (a:=a x)
    rw [Nat.mul_comm (a v),Nat.mul_assoc G]
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (term_mono hu)) (Nat.lt_of_lt_of_le hc hm)
  have hh := Nat.pow_lt_pow_left hg (by omega : t+1≠0)
  rw [Nat.pow_succ (a v),Nat.mul_pow] at hh
  by_contra he
  have ht := tie_totient_spend (d:=d) (t:=t) hx (by omega : 0<p) (by omega : 0<v) (by
    intro i hi
    apply Nat.le_of_not_lt
    intro hy
    obtain ⟨hi',hh,hv,_⟩ := tie_supply_iff.mp hi
    exact he ⟨i,_,hi,tie_increment_charge (by omega) hi',
      Nat.dvd_trans (tie_increment_factor (by omega) hi' (Nat.dvd_mul_left ..))
        (tie_at_K hp' (by omega) hi' hh hv),hy⟩)
  exact Nat.not_lt_of_ge (Nat.mul_le_mul ht hl) hh

theorem SpanPaidSurge.linear (h : SpanPaidSurge p x v 1 D)
    (hp : 0<p) (hx : 1<x) (hr : x≤r*x.totient) :
    ∃ i, i∈tieSupply p x (D*a x) ∧
      a v<Nat.gcd (multiplier (p*i)) (K p x)^(2*(r-1)*(x/i)) := by
  obtain ⟨i,e,hi,h₁,h₂,h₃⟩ := h
  obtain ⟨hi',hh,hd,_⟩ := tie_supply_iff.mp hi
  have h₄ := Nat.gcd_pos_of_pos_left (K p x) (mul_pos_of_step (Nat.mul_pos hp hi'))
  have h₅ : (1+1)*(x-x.totient)≤2*(r-1)*(x/i)*i.totient := by
    rw [Nat.mul_assoc (2*(r-1))]
    apply Nat.le_trans _ (Nat.mul_le_mul_left _ (tie_totient_compare (by omega : 0<x) hd))
    rw [Nat.mul_assoc,Nat.sub_mul,Nat.one_mul]
    exact Nat.mul_le_mul_left 2 (Nat.sub_le_sub_right hr _)
  have h₆ := Nat.lt_of_lt_of_le h₃ (Nat.le_trans (Nat.pow_le_pow_left
    (Nat.le_of_dvd h₄ (Nat.dvd_gcd h₁ h₂)) _) (Nat.pow_le_pow_right h₄ h₅))
  rw [Nat.one_mul,Nat.pow_mul] at h₆
  exact ⟨i,hi,Nat.lt_of_not_ge fun he=>Nat.not_lt_of_ge (Nat.pow_le_pow_left he _) h₆⟩

theorem span_paid_split
    (hi : i∈tieSupply p x (D*e*a x)) :
    i∈tieSupply p x (D*a x) ∧ i∈tieSupply p x (e*a x) := by
  obtain ⟨hv,hh,hd,he⟩ := tie_supply_iff.mp hi
  exact ⟨tie_supply_iff.mpr ⟨hv,hh,hd,fun h=>he (Nat.dvd_trans h
    (Nat.mul_dvd_mul_right (Nat.dvd_mul_right ..) _))⟩,
    tie_supply_iff.mpr ⟨hv,hh,hd,fun h=>he (Nat.dvd_trans h
    (Nat.mul_dvd_mul_right (Nat.dvd_mul_left ..) _))⟩⟩

end A211384Rounding
#print axioms A211384Rounding.span_paid_surge
#print axioms A211384Rounding.SpanPaidSurge.linear
#print axioms A211384Rounding.span_paid_split
