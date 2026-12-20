import A211384Track22FiniteHalfTriple

/-!
# A large modulus in a doubling interval requires five distinct prime factors
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.half_three (h : Prior n) (hy : 3000≤w) (hn : 2*w+420<n)
    (hd : w<d) (he : d≤2*w)
    (hu : a w^3<8*d*modulus d) : SmallFour d := by
  by_contra ho
  by_cases ht : ThreeDistinct d
  · obtain ⟨p,q,r,x,hp,hq,hr,hl,hk,hx,hc,rfl⟩ := three_without_four (by omega) ht ho
    exact Nat.not_lt_of_ge (half_triple hp hq hr hl hk hx hc (by omega) he) hu
  have hm := h.small_21 (by omega : 40≤w) (by omega)
  have hv := Nat.le_mul_of_pos_right (a w) (positive (by omega : 0<w))
  rw [Nat.pow_succ,Nat.pow_two] at hu
  rcases one_or_two (by omega : 1<d) with ⟨p,x,hp,hx,rfl,hc⟩|⟨p,q,x,hp,hq,hl,hx,rfl⟩
  · have hh := Nat.mul_le_mul_right x hp.large
    rw [←pitch hp.large hx,modulus_repeated hp hx hc,Nat.one_mul] at hu
    exact Nat.not_lt_of_ge (Nat.mul_le_mul (by omega) (term_mono (by omega))) hu
  have hv' := Nat.mul_le_mul_right (q*x) hp.large
  have ht' := Nat.mul_le_mul_right (p*x) hq.large
  rw [Nat.mul_left_comm q p x] at ht'
  have hb := Nat.le_of_dvd (pair_pos (by have := hp.large;omega)
    (by have := hq.large;omega) hx) (offset_cover_pair hp hq (by exact all_or_extra hp hq (by omega) ht))
  unfold L at hb
  have hh := Nat.le_trans hb (Nat.le_trans (Nat.lcm_le_mul
    (positive (Nat.mul_pos (by have := hp.large;omega) hx))
    (positive (Nat.mul_pos (by have := hq.large;omega) hx)))
    (Nat.mul_le_mul (term_mono (by omega : p*x≤w)) (term_mono (by omega : q*x≤w))))
  rw [Nat.mul_comm (8*_)] at hu
  exact Nat.not_lt_of_ge (Nat.mul_le_mul hh (by omega)) hu

theorem Prior.half_five (h : Prior n) (hy : 3000≤w) (hn : 2*w+420<n)
    (hd : w<d) (he : d≤2*w)
    (hu : a w^3<8*d*modulus d) : FifthFactor d := by
  obtain ⟨p,r,s,t,fp,fr,fs,ft,hr,hs,ht⟩ := h.half_three hy hn hd he hu
  obtain ⟨x,hx⟩ := fp.four fr fs ft hr hs ht
  rw [Nat.mul_assoc,Nat.mul_assoc,Nat.mul_assoc] at hx
  have hh : 0<p*(r*(s*(t*x))) := by omega
  have hx' := Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_left
    (Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_left hh)))
  by_cases hc : SpanSupport p r s t x
  · subst d
    exact False.elim (Nat.not_lt_of_ge (h.half_four fp.prime fr.prime fs.prime ft.prime
      hr hs ht hx' hc he hn hy) hu)
  unfold SpanSupport at hc
  push Not at hc
  obtain ⟨j,hj,hj',hj'',ha,hb,hd'⟩ := hc
  have hf : Factor d j := ⟨hj,by rw [hx];exact Nat.dvd_trans hj'' (Nat.dvd_mul_left ..)⟩
  exact five_ordered fp fr fs ft hf hr hs ht hj' ha hb hd'

end A211384Rounding
#print axioms A211384Rounding.Prior.half_three
#print axioms A211384Rounding.Prior.half_five
