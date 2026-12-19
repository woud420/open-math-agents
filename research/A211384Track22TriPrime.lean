import A211384Track22TriThird

/-!
# Amplification alternatives at three sufficiently large odd primes
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem AboveTwo.tri_prime (hg : AboveTwo) (b : Nat) :
    ∃ w, ∀ n p q r d i, Prior n → IsPrime p → IsPrime q → IsPrime r → w≤p →
      p<q → q<r → 2*(p*(q*r))<n → Q 2 (p*(q*r))≤b →
      HighAt (TriEarly (p*q) (p*r)) d → HighAt (p*r/100000) i →
      TriGain (q*r) b (Q 2 d) (Q 2 i) := by
  obtain ⟨s,hs⟩ := hg.triples.isolated b
  obtain ⟨t,ht⟩ := hg.low_previous b
  refine ⟨3*s+t+100000,?_⟩
  intro n p q r d i h hp hq hr hx hl hk hn hc hd hi
  have h₁ := Nat.le_mul_of_pos_right p (by omega : 0<q)
  have h₂ := Nat.mul_le_mul_left p (show q+1≤r by omega)
  have h₃ := Nat.mul_le_mul_right r (show p+1≤q by omega)
  rw [Nat.mul_add,Nat.mul_one] at h₂
  rw [Nat.add_mul,Nat.one_mul] at h₃
  have h₄ := Nat.mul_le_mul_right (q*r) (by omega : 2≤p)
  obtain ⟨_,_,ha,hb⟩ := odd_grid_low h hp hq hr (by omega) (by omega) hk hn hc
  have hf := Nat.le_trans (h.scale twoPrime (by omega : 1<q*r)
    (by omega : 0<p) (.inr (odd_prime_not_even hp (by omega))) hn) hc
  have hu : 2*(p*q)<p*r := Nat.lt_of_not_ge fun he =>
    hs n (p*q) (p*r) h (by omega) (by omega) he (by omega) ha hb
  have hv : 2*(p*r)<q*r := Nat.lt_of_not_ge fun he =>
    hs n (p*r) (q*r) h (by omega) (by omega) he (by omega) hb hf
  have hq' : 2*p<q := Nat.lt_of_mul_lt_mul_right (by rwa [Nat.mul_assoc] :
    2*p*r<q*r)
  have hg' := tri_large_gap (r:=r) (by omega : 40≤p) hq'
  have hw (x : Nat) (he : 3∣x-1) (hh : p*q≤x) (hl' : x≤q*r) (hm : Q 2 x≤b)
      (hn' : ¬ThreeDistinct x) : Q 2 ((x-1)/3)≤b := by
    exact h.low_div he (by decide) (by omega) (by omega)
      (ht n x h (by omega) (by omega) hm hn')
  have hu' {w : Nat} := h.tri_fourth (w:=w) (d:=d) (i:=i) (by omega : 100000≤p*q) (Nat.le_of_lt hu) (Nat.le_of_lt hv)
    (by omega) hg' ha hb hf
  rcases tri_residue hp hq hr (by omega) hl hk with he|he|he
  · exact hu' (hw _ he (by omega) (by omega) ha (no_three_pair hp hq)) (.inl (by omega)) hd hi
  · exact hu' (hw _ he (by omega) (by omega) hb (no_three_pair hp hr)) (.inr (.inl (by omega))) hd hi
  let w := (q*r-1)/3
  have he' : q*r=3*w+1 := by unfold w;omega
  have hh := hw _ he (by omega) (by omega) hf (no_three_pair hq hr)
  have hj : 2*(p*r)≤w := by
    rcases tri_away (by omega : 20≤r) hq hp.large he' with ht'|ht'
    · exact False.elim (hs n w (p*r) h (by omega) ht' (by omega) (by omega) hh hb)
    exact Nat.le_of_not_lt fun hv' => hs n (p*r) w h (by omega) ht'
      (by omega) (by omega) hb hh
  exact hu' hh (.inr (.inr ⟨he',hj⟩)) hd hi

end A211384Rounding
#print axioms A211384Rounding.AboveTwo.tri_prime
