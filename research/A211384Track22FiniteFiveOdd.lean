import A211384Track22FiniteFiveFinish

/-!
# Every exceptional window needs five distinct odd prime factors
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.corner_five_odd (h : Prior n) (hy : 6≤y) (hn : 420*y<n)
    (hd : 231*y<d) (he : d≤420*y)
    (hu : a (231*y)*a (165*y)*a (105*y)<8*d*modulus d) : FiveOdd d := by
  obtain ⟨p,r,s,t,j,fp,fr,fs,ft,fj,hl,hr,hs,ht,h₁,h₂,h₃,h₄⟩ :=
    h.corner_five hy hn hd he hu
  have hj := fj.prime.large
  by_cases hv : j=2
  · subst j
    obtain ⟨x,rfl⟩ := fj.dvd
    obtain ⟨v,hx⟩ := (fp.odd_half hl).four (fr.odd_half (by omega)) (fs.odd_half (by omega))
      (ft.odd_half (by omega)) hr hs ht
    rw [Nat.mul_assoc,Nat.mul_assoc,Nat.mul_assoc] at hx
    subst x
    have hw : 0<p*(r*(s*(t*v))) := by omega
    have hv' := Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_left
      (Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_left hw)))
    by_cases hc : SpanFive 2 p r s t v
    · exact False.elim (Nat.not_lt_of_ge (h.five_even fp.prime fr.prime fs.prime ft.prime
        hl hr hs ht hv' hc he hn) hu)
    unfold SpanFive at hc
    push Not at hc
    obtain ⟨k,hk,hk',hk'',ha,hb,hc',hd'⟩ := hc
    have := hk.large
    exact ⟨p,r,s,t,k,fp,fr,fs,ft,⟨hk,Nat.dvd_trans hk'' (Nat.dvd_mul_left ..)⟩,
      hl,hr,hs,ht,by omega,ha,hb,hc',hd'⟩
  exact ⟨p,r,s,t,j,fp,fr,fs,ft,fj,hl,hr,hs,ht,by omega,h₁,h₂,h₃,h₄⟩

theorem FiveOdd.ordered (h : FiveOdd d) :
    ∃ p r s t u, Factor d p ∧ Factor d r ∧ Factor d s ∧ Factor d t ∧ Factor d u ∧
      2<p ∧ p<r ∧ r<s ∧ s<t ∧ t<u := by
  obtain ⟨p,r,s,t,j,fp,fr,fs,ft,fj,hl,hr,hs,ht,hj,h₁,h₂,h₃,h₄⟩ := h
  by_cases ha : j<p
  · exact ⟨j,p,r,s,t,fj,fp,fr,fs,ft,hj,ha,hr,hs,ht⟩
  by_cases hb : j<r
  · exact ⟨p,j,r,s,t,fp,fj,fr,fs,ft,hl,by omega,hb,hs,ht⟩
  by_cases hc : j<s
  · exact ⟨p,r,j,s,t,fp,fr,fj,fs,ft,hl,hr,by omega,hc,ht⟩
  by_cases hd : j<t
  · exact ⟨p,r,s,j,t,fp,fr,fs,fj,ft,hl,hr,hs,by omega,hd⟩
  exact ⟨p,r,s,t,j,fp,fr,fs,ft,fj,hl,hr,hs,ht,by omega⟩

end A211384Rounding
#print axioms A211384Rounding.Prior.corner_five_odd
#print axioms A211384Rounding.FiveOdd.ordered
