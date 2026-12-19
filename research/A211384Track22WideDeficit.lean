import A211384Track22WideBoth

/-!
# The positive differences must supply the entire quotient
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

def PaysDifferences (p z b : Nat) :=
  ∀ r x, IsPrime r → r≠p → z=r*x → Q p z-Q p x∣b

theorem pays_dvd (hp : IsPrime p) (hz : 0<z)
    (he : a (p*z)=modulus (p*z)) (hc : PaysDifferences p z b) : Q p z∣b := by
  apply Classical.byContradiction
  intro hn
  have h₁ := hp.large
  rw [reset_quotient he] at hn
  obtain ⟨r,x,hr,hi,hh,hd⟩ := factor_missing hp hz hn
  subst z
  have hv := residual_into_pitch h₁ hr.large (Nat.pos_of_mul_pos_left hz)
  rw [←reset_quotient he] at hv
  exact hd (Nat.dvd_trans (Nat.dvd_sub hv (residual_dvd ..)) (hc r x hr hi rfl))

def SmallDeletions (p q z : Nat) :=
  ∀ r, IsPrime r → r≠p → r∣z → r<q

theorem Widest.positive_diff (hm : Widest p q z) (h : Peak p q z)
    (hc : ¬IsPrime z) (hl : SmallDeletions p q z)
    (hr : IsPrime r) (hi : r≠p) (he : z=r*x) :
    0<Q p z-Q p x ∧ Q p z-Q p x<Q p z := by
  have ht := hl r hr hi ⟨x,he⟩
  subst z
  have hx := prime_complement hr hc h.base
  have hv := hm.strict h hr (by omega) (by omega) ht
  have hh := h.chain hr (by omega) hx
  have := q_pos (by have := h.pair.left.large;omega : 0<p) (by omega : 0<x)
  omega

theorem Widest.difference_escape (hm : Widest p q z) (h : Peak p q z)
    (hc : ¬IsPrime z) (hl : SmallDeletions p q z)
    (he : a (p*z)=modulus (p*z)) (hb : 0<b) (hv : b<Q p z) :
    ∃ r x, IsPrime r ∧ r≠p ∧ z=r*x ∧ 0<Q p z-Q p x ∧ Q p z-Q p x<Q p z ∧
      ¬(Q p z-Q p x)∣b := by
  apply Classical.byContradiction
  intro hn
  apply Nat.not_le_of_lt hv (Nat.le_of_dvd hb (pays_dvd h.pair.left
    (by have := h.base;omega) he ?_))
  intro r x hr hi hx
  have hh := hm.positive_diff h hc hl hr hi hx
  exact Classical.byContradiction fun hd=>hn ⟨r,x,hr,hi,hx,hh.1,hh.2,hd⟩


theorem reduced_difference (hp : 1<p) (hr : 1<r) (hx : 1<x)
    (hl : Q p x < Q p (r*x)) :
    G p r x≤H p r x ∧ 0<H p r x-G p r x ∧
    Q p (r*x)-Q p x=deleted p r x*(H p r x-G p r x) ∧
    deleted p r x≤Q p (r*x)-Q p x := by
  have he := delete_quot hp hr hx
  have hd : deleted p r x*G p r x=Q p x := residual_mul ..
  have hv : G p r x<H p r x := Nat.lt_of_mul_lt_mul_left (by rw [hd,he];exact hl :
    deleted p r x*G p r x<deleted p r x*H p r x)
  have hh : Q p (r*x)-Q p x=deleted p r x*(H p r x-G p r x) := by
    rw [Nat.mul_sub,he,hd]
  exact ⟨by omega,by omega,hh,by rw [hh];exact Nat.le_mul_of_pos_right _ (by omega)⟩

end A211384Rounding
#print axioms A211384Rounding.pays_dvd
#print axioms A211384Rounding.Widest.positive_diff
#print axioms A211384Rounding.Widest.difference_escape
#print axioms A211384Rounding.reduced_difference
