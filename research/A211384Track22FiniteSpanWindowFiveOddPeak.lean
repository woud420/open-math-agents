import A211384Track22FiniteSpanWindowFiveBinary

/-!
# A uniform five-prime window for all odd binary high-slot bases
-/
namespace A211384Rounding

variable {p q r s t x y n d f k m u v w : Nat}

theorem Prior.span_five_binary_high (h : Prior n) (hx : 26≤x) (hn : x<n)
    (hc : ¬IsPrime x) (hm : a (2*x)=modulus (2*x))
    (he : SpanAbove x 31) (ht : ¬SpanFiveWindow 1296 x) :
    Q 2 x * a 2≤a (x-1) := by
  obtain ⟨l,ho,hl⟩ := span_removals (p:=2) (by omega : 0<x)
  have hj := deletion_bound twoPrime (by omega : 0<x) hl
    (by rw [Nat.one_mul];exact Nat.le_of_eq hm : a (2*x)≤1*modulus (2*x))
  rw [Nat.one_mul] at hj
  have hd : SpanFourSet x x l := by
    intro d hk
    obtain ⟨p,hp,hp',hp''⟩ := (hl _).mp hk
    have := hp.large
    exact ⟨p,⟨hp,d,hp''⟩,by omega,hp''⟩
  have ha : ∀ i∈l, 1< i := by
    intro i hi
    obtain ⟨p,fp,_,ep⟩ := hd _ hi
    have := Nat.pos_of_mul_pos_left (by omega : 0<p*i)
    have : i≠1 := by intro hh;rw [hh,Nat.mul_one] at ep;exact hc (ep.symm ▸ fp.prime)
    omega
  apply Nat.le_trans (Nat.mul_le_mul_right _ hj)
  cases l with
  | nil => rw [fee_nil,Nat.one_mul];exact term_mono (by omega)
  | cons d l =>
    obtain ⟨p,fp,hp,ep⟩ := hd d (.head _)
    have hp' := he p fp hp
    have hd' := ha d (.head _)
    have := Nat.mul_le_mul_right d hp'
    rw [fee_cons,Nat.mul_assoc]
    apply h.span_five_binary_full twoPrime (.inl ⟨rfl,rfl⟩)
      (hd.five_skip (by omega) ht) ho hd' (by omega) (fun _ hi=>ha _ (.tail _ hi))
    intro front hv hs hw u hu' hu hi
    exact h.span_five_binary_price hn hd' (by omega)
      (List.pairwise_cons.mpr ⟨fun _ hi=>(List.pairwise_cons.mp ho).1 _ (hs hi),hw⟩)
      hv hu' hu hi

theorem Peak.span_five_binary_window (h : Peak 2 q x) (hx : 26≤x)
    (ho : ¬2∣x)
    (hs : (test 2 q x).oneSided (a (x-1)+2))
    (hf : (test 2 q x).fits (a (x-1)+2))
    (hh : a (x-1)<2*(slots 2 q x+1)) :
    SpanFiveWindow (58^4) x := by
  have hc : ¬IsPrime x := by
    intro hp
    have := h.step_strict (by omega) (by omega) hs hf
    rw [prime_step hp (by omega)] at this
    have := positive (by omega : 0<x-1)
    omega
  have hn : x<2*q*x := by
    have := Nat.mul_le_mul_right x (by have := h.pair.right.large;omega : 2≤2*q)
    omega
  obtain ⟨ha,hb,_⟩ := h.step_resets (by omega) (by omega) hs hf
  have hd := (h.high_slot hx hs hf hh).2.1
  by_cases he : SpanAbove x 31
  · have hu := Nat.le_trans (slot_gcd h).1 (slot_gcd h).2
    by_contra ht
    have hv := h.before.span_five_binary_high hx hn hc hb he (fun hw=>ht (hw.weaken (by decide)))
    rw [show a 2=3 by decide,Nat.mul_comm _ 3] at hv
    omega
  let P := fun r=>Factor x r
  have hm : ∃ r, P r := by
    obtain ⟨r,_,_,_,fr,_⟩ := hd
    exact ⟨r,fr⟩
  classical
  have hp : Factor x (Nat.find hm) := Nat.find_spec hm
  have hl : 2<Nat.find hm := by
    have := hp.prime.large
    by_contra! hw
    apply ho
    rw [show 2=Nat.find hm by omega]
    exact hp.dvd
  have hh₁ : SpanAbove x (Nat.find hm) := fun _ hp _=>Nat.find_min' hm hp
  generalize Nat.find hm=r at hp hl hh₁
  have h₁ : r<31 := Nat.lt_of_not_ge fun hv=>he fun p hp hh=>Nat.le_trans hv (hh₁ p hp hh)
  have h₂ := odd_prime_not_even hp.prime hl
  have h₃ := Nat.pow_le_pow_left (by omega : 2*r≤58) 4
  obtain ⟨fr,v,rfl⟩ := hp
  have hv := Nat.pos_of_mul_pos_left (by omega : 0<r*v)
  by_contra ht
  exact Nat.not_lt_of_ge (h.before.span_five_odd_high fr hl hv hn.le hh₁ ho hd ha hb
    (fun hw=>ht (hw.weaken h₃))) (h.binary_odd_high hx hs hf hh).2

end A211384Rounding
#print axioms A211384Rounding.Prior.span_five_binary_high
#print axioms A211384Rounding.Peak.span_five_binary_window
