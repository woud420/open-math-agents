import A211384Track22OffsetLPeriodicResidual

/-!
# Uniform valuation bounds outside the twice-odd case and the sole remaining obstruction
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem offset_valuation_project (h : Prior n) (hp : IsPrime p) (ho : ¬2∣p)
    (hi : 0<i) (hy : ¬2∣y) (hn : 2*(2^i*y)<n)
    (hc : Q 2 (2^i*y)≤b) (hd : p^k∣2^i*y) :
    2*(2^i*p^k)<n ∧ Q 2 (2^i*p^k)≤b := by
  have hh := hp.large
  have he := (((twoPrime.coprime_of_not_dvd ho).symm.pow_left k).pow_right i).dvd_of_dvd_mul_left hd
  obtain ⟨d,h₁⟩ := he
  have h₂ : ¬2∣d := fun he' => hy (Nat.dvd_trans he' ⟨p^k,h₁.trans (Nat.mul_comm ..)⟩)
  have h₀ : 2^i*y=d*(2^i*p^k) := by rw [h₁];ac_rfl
  have h₃ := Nat.le_mul_of_pos_right (2^i) (Nat.pow_pos (by omega : 0<p) (n:=k))
  have h₄ := Nat.le_mul_of_pos_left (2^i*p^k) (by omega : 0<d)
  have h₅ := Nat.lt_two_pow_self (n:=i)
  rw [h₀] at hn hc
  exact ⟨by omega,Nat.le_trans (h.scale twoPrime (by omega) (by omega) (.inr h₂) hn) hc⟩

theorem AboveTwo.offset_odd_four (hg : AboveTwo) (b : Nat) :
    ∃ w, ∀ n x p k, Prior n → 0<x → 2*x<n → Q 2 x≤b → IsPrime p →
      p^k∣x → x%4≠2 → k<w := by
  obtain ⟨u,hu⟩ := hg.two_power_bound b
  obtain ⟨v,hv⟩ := hg.offset_four_powers b
  obtain ⟨w,hw⟩ := hg.triples.power_bound b
  refine ⟨u+v+w+4,?_⟩
  intro n x p k h hx hn hc hp hd he
  by_cases hh : p=2
  · subst p;have := hu n x k h hx hn hc hd;omega
  have hp' := hp.large
  have ho := odd_prime_not_even hp (by omega)
  by_cases hf : 2∣x
  · obtain ⟨i,y,hy,ht⟩ := strip_power hx twoPrime
    have hi : 2≤i := by
      by_cases he' : i=0
      · rw [he',Nat.pow_zero,Nat.one_mul] at hy;omega
      by_cases he'' : i=1
      · rw [he'',Nat.pow_one] at hy;omega
      omega
    subst x
    obtain ⟨ha,hb⟩ := offset_valuation_project h hp ho (by omega) ht hn hc hd
    have := hv n _ _ _ h hp hi ha hb
    omega
  by_cases hk : 3≤k
  · have := hw n x p k h hp hk hf hd hn hc
    have := Nat.lt_two_pow_self (n:=k)
    have := Nat.pow_le_pow_left (by omega : 2≤p) k
    omega
  omega

/-- The only remaining source of arbitrarily large valuations on low indices
would give arbitrarily large rough five-prime resets of the form 2 p^j - 1. -/
theorem AboveTwo.offset_unbounded_target (hg : AboveTwo) (b t : Nat) :
    ∃ w, ∀ n x p k, Prior n → 0<x → 2*x<n → Q 2 x≤b → IsPrime p →
      p^k∣x → w≤k → x%4=2 ∧ t<p ∧
      ∃ j, 0<j ∧ j≤w ∧ OddBand n b (2*p^j-1) ∧
        ∃ l : List Nat, PrimesOver l t ∧ l.prod=2*p^j-1 ∧ l.length=5 := by
  obtain ⟨u,hu⟩ := hg.offset_odd_four b
  obtain ⟨v,hv,hv'⟩ := hg.offset_five_shift b t
  obtain ⟨w,hw⟩ := hg.offset_primes_uniform b (v+t+4)
  refine ⟨u+v+w,?_⟩
  intro n x p k h hx hn hc hp hd hk
  have he : x%4=2 := Classical.byContradiction fun h₀ => by
    have := hu n x p k h hx hn hc hp hd h₀;omega
  have hp' : v+t+4≤p := Nat.le_of_not_lt fun h₀ => by
    have := hw n x p k h hx hn hc hp h₀ hd;omega
  have hy : x=2^1*(x/2) := by rw [Nat.pow_one];omega
  have ht : ¬2∣x/2 := by omega
  have hd' : p^k∣2^1*(x/2) := by rw [←hy];exact hd
  obtain ⟨ha,hb⟩ := offset_valuation_project h hp (odd_prime_not_even hp (by omega))
    (by decide : 0<1) ht (by rw [←hy];exact hn) (by rw [←hy];exact hc) hd'
  obtain ⟨j,hj,hj',hh,l,hs,hl,he'⟩ := hv' n _ _ _ h hp (by omega)
    (by decide : 0<1) (by omega) ha hb
  rw [Nat.pow_one] at hh
  exact ⟨he,by omega,j,hj,by omega,hh,l,hs,hl,he'⟩

end A211384Rounding
#print axioms A211384Rounding.offset_valuation_project
#print axioms A211384Rounding.AboveTwo.offset_odd_four
#print axioms A211384Rounding.AboveTwo.offset_unbounded_target
