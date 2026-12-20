import A211384Track22FiniteEightFactors

/-!
# Decomposing the modulus with exactly seven distinct prime factors
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem SevenFactors.exact (h : SevenFactors d) (hd : 0<d) (ho : ¬EightFactors d) :
    ∃ p r s t u v w x, IsPrime p ∧ IsPrime r ∧ IsPrime s ∧ IsPrime t ∧
      IsPrime u ∧ IsPrime v ∧ IsPrime w ∧ p<r ∧ r<s ∧ s<t ∧ t<u ∧ u<v ∧ v<w ∧
      0<x ∧ d=p*(r*(s*(t*(u*(v*(w*x)))))) ∧
      SevenCover p r s t u v w (r*(s*(t*(u*(v*(w*x)))))) ∧ (2∣d → p=2) := by
  obtain ⟨p,r,s,t,u,v,w,fp,fr,fs,ft,fu,fv,fw,hr,hs,ht,hu,hv,hw⟩ := h
  obtain ⟨x,hx⟩ := fp.seven_dvd fr fs ft fu fv fw hr hs ht hu hv hw
  simp only [Nat.mul_assoc] at hx
  have ha : 0<p*(r*(s*(t*(u*(v*(w*x)))))) := by omega
  have hx' := Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_left (ha)))))))
  have hh : ∀ y, Factor d y → y≠p → y=r ∨ y=s ∨ y=t ∨ y=u ∨ y=v ∨ y=w := by
    intro y fy he
    by_contra! hf
    obtain ⟨hi,hj,hk,hl,hm,hb⟩ := hf
    exact ho (fp.separate_eight fr fs ft fu fv fw fy hr hs ht hu hv hw he hi hj hk hl hm hb)
  refine ⟨p,r,s,t,u,v,w,x,fp.prime,fr.prime,fs.prime,ft.prime,fu.prime,fv.prime,fw.prime,
    hr,hs,ht,hu,hv,hw,hx',hx,?_,?_⟩
  · intro y hy he hy'
    exact hh y ⟨hy,by rw [hx];exact Nat.dvd_mul_left_of_dvd hy' _⟩ he
  intro he
  by_contra hp
  have := fp.prime.large
  have := hh 2 ⟨twoPrime,he⟩ (Ne.symm hp)
  omega

theorem Prior.seven_even_exact (h : Prior n) (hd : 2869≤d) (hn : d≤n)
    (he : 2∣d) (hs : SevenFactors d) (ho : ¬EightFactors d) :
    d*a (Nat.sqrt d)*modulus d≤a (d-1)^3 := by
  obtain ⟨p,r,s,t,u,v,w,x,fp,fr,fs,ft,fu,fv,_,hr,hs',ht,hu,hv,hw,hx,hh,hc,hp⟩ :=
    hs.exact (by omega) ho
  have := hp he
  subst p
  have := lane_small_prime fs (by omega)
  have := lane_small_prime ft (by omega)
  have := lane_small_prime fu (by omega)
  exact h.seven_even fr fs fv hr hs' ht hu hv hw (by omega) (by omega) hx hc hh hn hd

end A211384Rounding
#print axioms A211384Rounding.SevenFactors.exact
#print axioms A211384Rounding.Prior.seven_even_exact
