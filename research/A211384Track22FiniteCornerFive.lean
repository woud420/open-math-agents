import A211384Track22FiniteCornerBound

/-!
# At least five distinct primes at the earlier modulus
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem five_ordered (fp : Factor d p) (fr : Factor d r) (fs : Factor d s) (ft : Factor d t)
    (fj : Factor d j) (hi : p<r) (hj : r<s) (hk : s<t)
    (ha : j≠p) (hb : j≠r) (hc : j≠s) (hd : j≠t) : FifthFactor d := by
  have h₁ := fp.prime.large
  have h₂ := fj.prime.large
  by_cases ht : 2<p
  · exact ⟨p,r,s,t,j,fp,fr,fs,ft,fj,ht,hi,hj,hk,ha,hb,hc,hd⟩
  by_cases h₃ : j<r
  · exact ⟨j,r,s,t,p,fj,fr,fs,ft,fp,by omega,h₃,hj,hk,by omega,by omega,by omega,by omega⟩
  by_cases h₄ : j<s
  · exact ⟨r,j,s,t,p,fr,fj,fs,ft,fp,by omega,by omega,h₄,hk,by omega,by omega,by omega,by omega⟩
  by_cases h₅ : j<t
  · exact ⟨r,s,j,t,p,fr,fs,fj,ft,fp,by omega,hj,by omega,h₅,by omega,by omega,by omega,by omega⟩
  exact ⟨r,s,t,j,p,fr,fs,ft,fj,fp,by omega,hj,hk,by omega,by omega,by omega,by omega,by omega⟩

theorem Prior.corner_five (h : Prior n) (hy : 6≤y) (hn : 420*y<n)
    (hd : 231*y<d) (he : d≤420*y)
    (hu : a (231*y)*a (165*y)*a (105*y)<8*d*modulus d) : FifthFactor d := by
  obtain ⟨p,r,s,t,fp,fr,fs,ft,hr,hs,ht⟩ := h.corner_four hy hn hd he hu
  obtain ⟨x,hx⟩ := fp.four fr fs ft hr hs ht
  rw [Nat.mul_assoc,Nat.mul_assoc,Nat.mul_assoc] at hx
  have hh : 0<p*(r*(s*(t*x))) := by omega
  have hx' := Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_left
    (Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_left hh)))
  by_cases hc : SpanSupport p r s t x
  · subst d
    exact False.elim (Nat.not_lt_of_ge (h.corner_bound fp.prime fr.prime fs.prime ft.prime
      hr hs ht hx' hc he hn) hu)
  unfold SpanSupport at hc
  push Not at hc
  obtain ⟨j,hj,hj',hj'',ha,hb,hd'⟩ := hc
  have hf : Factor d j := ⟨hj,by rw [hx];exact Nat.dvd_trans hj'' (Nat.dvd_mul_left ..)⟩
  exact five_ordered fp fr fs ft hf hr hs ht hj' ha hb hd'

end A211384Rounding
#print axioms A211384Rounding.five_ordered
#print axioms A211384Rounding.Prior.corner_five
