import A211384Track22FiniteFourCorner

/-!
# Five odd primes or four explicit even supports at a large binary slot count
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Factor.odd_half (h : Factor (2*x) p) (hp : 2<p) : Factor x p := by
  refine ⟨h.prime,?_⟩
  rcases (prime_iff.mp h.prime).dvd_mul.mp h.dvd with he|he
  · have := Nat.le_of_dvd (by decide : 0<2) he
    omega
  exact he

theorem Prior.four_even (h : Prior n) (hn : 2*x≤n) (ho : SpanOdd (2*x)) (hx : 0<x)
    (he : a (2*x)=modulus (2*x)) (hf : a (2*(2*x))=modulus (2*(2*x)))
    (hh : a (2*x-1)^3<8*a (2*(2*x))) : FiveOdd (2*x) ∨ EvenCorner (2*x) := by
  obtain ⟨p,r,s,t,fp,fr,fs,ft,hl,hr,hs,ht⟩ := ho
  by_cases hc : FourOddSupport p r s t x
  · obtain ⟨y,hy⟩ := (fp.odd_half hl).four (fr.odd_half (by omega)) (fs.odd_half (by omega))
      (ft.odd_half (by omega)) hr hs ht
    rw [Nat.mul_assoc,Nat.mul_assoc,Nat.mul_assoc] at hy
    have h₁ := h.four_corner hn hc fp.prime fr.prime fs.prime ft.prime hl hr hs ht hx hy he hf hh
    obtain ⟨rfl,rfl,rfl,h₂⟩ := h₁
    have hy' := Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_left
      (Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_left (hy ▸ hx : 0<3*(5*(7*(t*y)))))))
    exact .inr ⟨t,y,⟨rfl,rfl,rfl,h₂⟩,hy',by omega,hc.double⟩
  unfold FourOddSupport at hc
  push Not at hc
  obtain ⟨j,hj,he',hd,hj',h₁,h₂,h₃⟩ := hc
  have := hj.large
  exact .inl ⟨p,r,s,t,j,fp,fr,fs,ft,⟨hj,Nat.dvd_trans hd (Nat.dvd_mul_left ..)⟩,
    hl,hr,hs,ht,by omega,hj',h₁,h₂,h₃⟩

theorem Peak.binary_five (h : Peak 2 q z) (hz : 26≤z)
    (hs : (test 2 q z).oneSided (a (z-1)+2))
    (hf : (test 2 q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots 2 q z+1)) : FiveOdd z ∨ EvenCorner z := by
  obtain ⟨ho,hu⟩ := h.binary_odd_high hz hs hf hh
  by_cases he : 2∣z
  · obtain ⟨x,rfl⟩ := he
    obtain ⟨hm,ht,_⟩ := h.step_resets (by omega) (by omega) hs hf
    have := h.pair.right.large
    exact h.before.four_even (Nat.le_mul_of_pos_left _ (by omega)) ho (by omega) hm ht hu
  obtain ⟨p,r,s,t,j,fp,fr,fs,ft,fj,hl,hr,hs',ht,h₁,h₂,h₃,h₄⟩ :=
    h.span_fifth hz hs hf hh ho
  have := fj.prime.large
  have hn : j≠2 := by intro hj;subst j;exact he fj.dvd
  exact .inl ⟨p,r,s,t,j,fp,fr,fs,ft,fj,hl,hr,hs',ht,by omega,h₁,h₂,h₃,h₄⟩

end A211384Rounding
#print axioms A211384Rounding.Factor.odd_half
#print axioms A211384Rounding.Prior.four_even
#print axioms A211384Rounding.Peak.binary_five
