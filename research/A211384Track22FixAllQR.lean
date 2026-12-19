import A211384Track22FixAllAway

/-!
# A uniform bound on products of three primes starting at seventeen
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem FixPlan.index_le (hf : FixPlan p k m) : k≤p := by
  have h₁ := hf.room
  have h₂ : k<2^k := by
    clear hf h₁
    induction k with
    | zero => decide
    | succ k ih => rw [Nat.pow_succ];omega
  omega

theorem AboveTwo.no_large_pqr (hg : AboveTwo) (b c : Nat) :
    ∃ w, ∀ n p q r, Prior n → IsPrime p → IsPrime q → IsPrime r →
      17≤p → p<q → q<r → 2*(p*(q*r))<n → Q 2 (p*(q*r))≤b →
      a (p*(q*r))≤c*modulus (p*(q*r)) → r<w := by
  obtain ⟨l,hl⟩ := hg.tri_bound b c
  let k := 2*l+5
  obtain ⟨u,hu⟩ := hg.triples.isolated (b+c)
  obtain ⟨v,hv⟩ := hg.triples ((b+c)^(k+4))
  obtain ⟨t,ht⟩ := hg ((b+c)^(k+2)) 51 25 (by decide) (by decide)
  obtain ⟨s,hs⟩ := hg.low_previous (b+c)
  obtain ⟨w,hw⟩ := hg.fix_small b c (1000*(l*l)+u+v+s)
  refine ⟨w+t,?_⟩
  intro n p q r h hp hq hr hh ho hk hn hc hm
  apply Nat.lt_of_not_ge
  intro he
  have hj := hl n p q r h hp hq hr ho hk hn hc hm
  have hx : 1000*(l*l)+u+v+s<q := Nat.lt_of_not_ge fun hi =>
    Nat.not_lt_of_ge (by omega)
      (hw n p q r h hp hq hr (by omega) ho hk hi hn hc hm)
  have hm' : a (p*(q*r))≤(b+c)*modulus (p*(q*r)) :=
    Nat.le_trans hm (Nat.mul_le_mul_right _ (by omega))
  obtain ⟨d,m,hf⟩ := fix_plan (by omega : 5≤p)
  have hy := Nat.mul_le_mul_left 1000 (Nat.mul_le_mul (Nat.le_of_lt hj) (Nat.le_of_lt hj))
  have hb := h.fix_all_balance hp hq hr hf (by omega) ho hk hn (by omega) hm'
  obtain ⟨h₁,h₂,h₃,h₄⟩ := odd_grid_low h hp hq hr (by omega) (by omega) hk hn hc
  have h₅ := Nat.lt_of_lt_of_le (q_pos (by decide : 0<2) (by omega : 0<q)) h₁
  have hd := hf.index_le
  have hbal := Nat.le_trans hb (Nat.mul_le_mul_right _
    (Nat.pow_le_pow_right (by omega : 0<b+c) (by unfold k;omega : 2*d+5≤k)))
  have hi := Nat.le_mul_of_pos_left r (by omega : 0<q)
  have h₆ := Nat.mul_le_mul_left p hi
  have h₇ := Nat.le_mul_of_pos_left r (by omega : 0<p)
  have h₈ := Nat.le_mul_of_pos_left q (by omega : 0<p)
  by_cases ha : 3*q≤r
  · obtain ⟨z,hz,hz',h₉⟩ := h.fix_all_away hh ho ha (by omega) (by omega) (by omega) hbal
    exact Nat.not_le_of_lt (ht z (2*(p*r)) (by omega) (by omega)) h₉
  have h₉ := Nat.mul_le_mul_left p (by omega : q+1≤r)
  rw [Nat.mul_add,Nat.mul_one] at h₉
  have h₀ : 2*q<r := Nat.lt_of_not_ge fun he =>
    hu n (p*q) (p*r) h (by omega) (by omega)
      (by rw [Nat.mul_left_comm];exact Nat.mul_le_mul_left p he) (by omega)
      (by omega) (by omega)
  have hu' := hs n r h (by omega) (by omega) (by omega) (no_three_prime hr)
  have hv' : 2*q<r-1 := Nat.lt_of_not_ge fun he =>
    hu n q (r-1) h (by omega) (by omega) he (by omega) (by omega) hu'
  have hw' := odd_prime_not_even hr (by omega)
  exact Nat.not_le_of_lt (hv q (by omega))
    (h.fix_all_limit hp hh ho (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) hbal)

end A211384Rounding
#print axioms A211384Rounding.FixPlan.index_le
#print axioms A211384Rounding.AboveTwo.no_large_pqr
