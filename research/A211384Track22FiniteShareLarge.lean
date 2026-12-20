import A211384Track22FiniteShareOverlap

/-!
# The smaller complementary factor is three or five
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem TieGap.source_payment (h : TieGap n (2*x) c)
    (hn : x≤n) (hi : 2≤j) (hj : j<x)
    (hv : x≤j*i) (he : i<2*j) : c≤a j := by
  apply h.1 _ (by omega)
  calc
    2*x ≤ 2*(j*(2*j)) := Nat.mul_le_mul_left _ (Nat.le_trans hv (Nat.mul_le_mul_left _ he.le))
    _ = 4*j^2 := by ring
    _ ≤ j^2*j^2 := Nat.mul_le_mul_right _ (by simpa using Nat.pow_le_pow_left hi 2)
    _ ≤ _ := by rw [←Nat.pow_add];exact Nat.pow_le_pow_right (by omega) (by decide)

theorem ShareOrigins.large (h : ShareOrigins x b r s i j u v)
    (hg : TieGap n (2*x) c) (hh : Prior n) (hx : 6≤x) (hn : x≤n)
    (hc : ¬IsPrime x) (hu : a (x-1)<c*residual (Q 2 x) b) (ho : j≤ i) :
    u < v ∧ v < 2*u ∧ u≤5 ∧ c≤a j := by
  have hp := h.coprime hg hh hx hn hc hu
  have he := h.overlap hp hg hx hn hu
  have hl := h.source.larger
  have hr := h.other.larger
  have hi := h.source.positive
  have hj := h.other.positive
  have hv := h.source.base
  have hw := h.other.base
  have h₁ : u<v := by
    have ht : u≤v := Nat.le_of_mul_le_mul_right
      (Nat.le_trans (Nat.mul_le_mul_left _ ho) (Nat.le_of_eq (hv.symm.trans hw))) hj
    by_contra! ht'
    have := hp.gcd_eq_one
    rw [Nat.le_antisymm ht ht',Nat.gcd_self] at this
    omega
  have h₂ : v<2*u := by
    apply Nat.lt_of_mul_lt_mul_right (a:=j)
    rw [←hw,hv,Nat.mul_assoc,Nat.mul_left_comm]
    exact Nat.mul_lt_mul_of_pos_left he (by omega)
  obtain ⟨t,ht⟩ := hp.mul_dvd_of_dvd_of_dvd ⟨i,hv⟩ ⟨j,hw⟩
  have ht' := Nat.pos_of_mul_pos_left (by omega : 0<u*v*t)
  have hj' : u≤j := by
    have hj' : j=u*t := Nat.mul_left_cancel (by omega : 0<v) (hw.symm.trans (ht.trans (by ac_rfl)))
    rw [hj']
    exact Nat.le_mul_of_pos_right _ ht'
  have ht₁ := hg.source_payment hn (by omega : 2≤j) (by rw [hw];exact lt_index hr hj)
    (by rw [hv];exact Nat.mul_le_mul_right _ hj') he
  refine ⟨h₁,h₂,?_,ht₁⟩
  by_contra! ha
  have := h.source.missing
  have hh' := Nat.mul_le_mul_right i (by omega : 7≤u)
  rw [←hv] at hh'
  have hs := hh.origin_join (by decide : 0<2) (by omega : 1< i)
    (by decide : 0<3) (.inr (by decide)) (by omega : 2*j≤3*i)
    (by omega : 2*(3*i)≤x-1) (by omega)
  have hm := h.cost (by omega) hu
  rw [Nat.mul_comm c,Nat.mul_assoc] at hm
  exact Nat.not_lt_of_ge (Nat.le_trans (Nat.mul_le_mul_left _
    (Nat.mul_le_mul_left _ ht₁)) (by rw [quot];exact hs)) hm

end A211384Rounding
#print axioms A211384Rounding.TieGap.source_payment
#print axioms A211384Rounding.ShareOrigins.large
