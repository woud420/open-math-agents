import A211384Track22FiniteTieOddFive

/-!
# Two disjoint earlier intervals for the odd triple
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem tie_odd_distinct (hc : ThreePrimesOnly 3 5 7 x)
    (hd : FiveOdd d) : ¬d∣42*x := by
  intro hh
  obtain ⟨p,r,s,t,j,fp,fr,fs,ft,_,hl,hi,hk,hm,_⟩ := hd
  have he (b : Nat) (hb : Factor d b) (ho : 2<b) : b=3 ∨ b=5 ∨ b=7 := by
    apply hc _ hb.prime
    have h₂ := (hb.prime.coprime_of_not_dvd
      (by intro hv;have := Nat.le_of_dvd (by decide : 0<2) hv;omega)).dvd_of_dvd_mul_left
        (show b∣2*(21*x) by rw [show 2*(21*x)=42*x by omega];exact Nat.dvd_trans hb.dvd hh)
    exact Nat.dvd_trans h₂ ⟨5,by omega⟩
  have := he p fp hl
  have := he r fr (by omega)
  have := he s fs (by omega)
  have := he t ft (by omega)
  omega

theorem Prior.tie_odd_both (h : Prior n) (ht : ThreeDistinct z) (hf : ¬SmallFour z)
    (hz : 96≤z) (hn : z<n) (ha : 2*a (z-1)<a z) (hm : a (2*z)=modulus (2*z))
    (ho : ¬2∣z) (hu : a (z-1)<2*Q 2 z) :
    ∃ x, z=105*x ∧ 358≤x ∧ ThreePrimesOnly 3 5 7 x ∧
      (∃ i, 14*x < i ∧ i ≤15*x ∧ 2869≤ i ∧ SmallFour i ∧ a (10*x)*a (14*x) < i*modulus i) ∧
      ∃ d, 21*x < d ∧ d < 42*x ∧ 15015≤d ∧ FiveOdd d ∧
        a (21*x)*a (14*x)*a (10*x)<8*d*modulus d := by
  obtain ⟨y,hy,he,_,hi⟩ := (h.tie_triple_trace ht hf hz hn ha hm hu).resolve_left
    (by rintro ⟨_,_,rfl,_⟩;omega)
  obtain ⟨x,hx,rfl,hc,_⟩ := (h.tie_triple ht hf (by omega) hn ha hm hu).resolve_left
    (by rintro ⟨_,_,rfl,_⟩;omega)
  have hxy : x=y := by omega
  subst y
  have hv := h.tie_odd_rise (by omega) hn hc ha hm hu
  obtain ⟨d,hd,hl,hw⟩ := tie_odd_modulus hy hv
  have hj := h.tie_five_odd hy (by omega) hd hl hw
  have hk := hj.minimum (by omega)
  have he' := tie_odd_distinct hc hj
  have hf' := Nat.lt_of_le_of_ne hl (fun hh=>he' (hh ▸ Nat.dvd_refl _))
  exact ⟨x,rfl,by omega,hc,hi,d,hd,hf',hk,hj,hw⟩

theorem Prior.tie_odd_bound (h : Prior n) (ht : ThreeDistinct z) (hf : ¬SmallFour z)
    (hz : 96≤z) (hn : z<n) (ha : 2*a (z-1)<a z) (hm : a (2*z)=modulus (2*z))
    (ho : ¬2∣z) (hs : z<37590) : 2*Q 2 z≤a (z-1) := by
  apply Nat.le_of_not_lt
  intro hu
  obtain ⟨x,rfl,hx,_⟩ := h.tie_odd_both ht hf hz hn ha hm ho hu
  omega

end A211384Rounding
#print axioms A211384Rounding.tie_odd_distinct
#print axioms A211384Rounding.Prior.tie_odd_both
#print axioms A211384Rounding.Prior.tie_odd_bound
