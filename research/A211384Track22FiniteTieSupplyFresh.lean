import A211384Track22FiniteTieSupplyRows

/-!
# Each private increment pays a separate part of the original quotient
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : List Nat}

def TiePrivate (p x b k : Nat) (l : List Nat) (i j e : Nat) :=
  TieStrong p x b k j ∧ j∣i ∧ b<e ∧ e∣multiplier (p*j) ∧ e∣K p x ∧
  (∀ s∈l, s≠i → ¬j∣s ∧ e∣residual (a (p*j)) (a (p*s)) ∧
    ∀ m, (x/s)^m∣x → (x/s)^m∣j)

theorem TieSupplyMin.private_row (h : TieSupplyMin p x d (b^w) l)
    (hp : TieLeast p (p*x)) (hx : 1<x) (hi : i∈l) (hb : 0<b) (hw : x≤w^(k+1))
    (hg : (tieOffset p (k+1) 8)^((k+2)*(k+1))<x)
    (hd : tieBudget p x (k+1) 8*a x∣d) (hc : 0<d)
    (hh : b^w*tieOmit p d l i<tieFund p d l) :
    ∃ j e, TiePrivate p x b k l i j e := by
  obtain ⟨j,hj,ht⟩ := h.slice_extra hp.1 hx hi hb hw hg hd hc hh
  have hp' := hp.1.large
  have hp'' : 0<p := by omega
  have h₁ := h.omit hp'' (by omega) i
  obtain ⟨hv,hv',hs⟩ := h.slice hp'' (by omega) hi hj
  obtain ⟨hj',hl,hj'',he⟩ := tie_supply_iff.mp hv
  have ha := Nat.dvd_trans hd h₁.1
  have h₂ : a x∣tieOmit p d l i := Nat.dvd_trans (Nat.dvd_mul_left ..) ha
  have h₃ := tie_supply_cut hp'' hx hv hg ha
  have hm := Nat.lt_of_lt_of_le ht (Nat.le_of_dvd (mul_pos_of_step (Nat.mul_pos hp'' hj'))
    (tie_increment_charge hp'' hj'))
  refine ⟨j,_,⟨?_,h₃⟩,hv',ht,tie_increment_charge hp'' hj',
    Nat.dvd_trans (tie_increment_factor hp'' hj' h₂) (tie_at_K hp' (by omega) hj' hl hj''),?_⟩
  · obtain ⟨r,hr,hr',hr''⟩ := h.2.1 _ hi
    have := hp.2 r ⟨hr,Nat.dvd_mul_left_of_dvd ⟨i,hr''⟩ _⟩
    have hi' := Nat.pos_of_mul_pos_left (by omega : 0<r*i)
    have h₄ := Nat.mul_lt_mul_of_lt_of_le (by omega : p<r) (Nat.le_of_dvd hi' hv') hi'
    have h₅ : 1<j := by
      have h₆ := h₃.1
      by_contra! hh'
      rw [show j=1 by omega,Nat.one_pow] at h₆
      exact Nat.not_lt_of_ge (Nat.pow_pos (by omega : 0<x)) h₆
    have := Nat.mul_le_mul_right j hp'
    exact ⟨h₅,hj'',by omega,fun h=>he (Nat.dvd_trans h h₂),hm,shift_mult_le (by omega) hm⟩
  intro s hsj hn
  refine ⟨hs s hsj hn,tie_increment_factor hp'' hj' (h₁.2 _ hsj hn),?_⟩
  obtain ⟨r,hr,_,hr'⟩ := h.2.1 _ hsj
  rw [show x/s=r by rw [hr',Nat.mul_div_cancel _ (Nat.pos_of_mul_pos_left (by omega : 0<r*s))]]
  exact fun _ hx'=>tie_full_power hr hr' hj'' (hs _ hsj hn) hx'

end A211384Rounding
#print axioms A211384Rounding.TieSupplyMin.private_row
