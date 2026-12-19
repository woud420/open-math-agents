import A211384Track22OffsetLPeriodic

/-!
# Bounding exponents at every fixed prime and fixed positive binary exponent
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

/-- Any bounded initial set of primes and powers of two admits a common
finite chain cutoff, depending only on the number of links. -/
theorem offset_period_chain (hp : IsPrime p) (hd : 0<d)
    (ht : 2≤t) (k : Nat) :
    ∃ i, t≤i ∧ ∀ l : List Nat, PrimesOver l 0 → l.prod=d*p^i-1 → k≤l.length := by
  induction k with
  | zero => exact ⟨t,Nat.le_refl _,fun _ _ _ => Nat.zero_le _⟩
  | succ k ih =>
    obtain ⟨i,hi,hf⟩ := ih
    obtain ⟨j,hj,_,hh⟩ := offset_period_next hp hd (by omega : 2≤i)
    have hx := Nat.lt_two_pow_self (n:=i)
    have hy := Nat.pow_le_pow_left (by have := hp.large;omega : 2≤p) i
    have hu := Nat.le_mul_of_pos_left (p^i) hd
    have hv := Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_right hp.large hj) hd
    obtain ⟨s,hs,he,_⟩ := short_factorization (by omega : 0<d*p^i-1)
    have hs' : PrimesOver s 0 := fun q hq => ⟨hs q hq,Nat.zero_le _⟩
    refine ⟨j,by omega,?_⟩
    intro l hl he'
    have ha := hl.shorter hs' (by rw [he,he'];exact hh) (by omega)
    have := hf s hs' he
    omega

theorem offset_not_three (hp : IsPrime p) (i k : Nat) :
    ¬ThreeDistinct (2^i*p^k) := by
  have hf (q) (hq : IsPrime q) (hd : q∣2^i*p^k) : q=2 ∨ q=p := by
    by_cases he : q∣2
    · exact .inl ((twoPrime.factors q he).resolve_left (by have := hq.large;omega))
    have hh := ((hq.coprime_of_not_dvd he).pow_right i).dvd_of_dvd_mul_left hd
    rcases hp.power_cover p k q hq.large hh with hv|hv <;>
      exact .inr ((hq.factors _ hv).resolve_left (by have := hp.large;omega)).symm
  rintro ⟨q,r,s,hq,hr,hs,h₁,h₂,h₃,hd,he,hg⟩
  have := hf q hq hd
  have := hf r hr he
  have := hf s hs hg
  omega

theorem AboveTwo.offset_even_prime_power (hg : AboveTwo) (b : Nat)
    (hp : IsPrime p) (ho : ¬2∣p) (hi : 0<i) :
    ∃ w, ∀ n k, Prior n → 2*(2^i*p^k)<n → Q 2 (2^i*p^k)≤b → k<w := by
  obtain ⟨u,hu⟩ := hg.low_previous b
  obtain ⟨t,v,hv⟩ := hg.short_part b
  obtain ⟨j,hj,hh⟩ := offset_period_chain hp (Nat.pow_pos (by decide : 0<2) (n:=i))
    (by omega : 2≤u+5) (v+40)
  refine ⟨j,?_⟩
  intro n k h hn hc
  apply Nat.lt_of_not_ge
  intro hk
  have h₀ := hp.large
  have h₁ := Nat.lt_two_pow_self (n:=j)
  have h₂ := Nat.pow_le_pow_left (by omega : 2≤p) j
  have h₃ := Nat.le_mul_of_pos_left (p^j) (Nat.pow_pos (by decide : 0<2) (n:=i))
  have h₄ := Nat.mul_le_mul_left (2^i) (Nat.pow_le_pow_of_le hp.large hk)
  have h₅ : 2∣2^i*p^j := by
    have := Nat.pow_dvd_pow 2 hi
    rw [Nat.pow_one] at this
    exact Nat.dvd_mul_right_of_dvd this _
  have hd : ¬2∣p^(k-j) := fun he => by
    have := ((twoPrime.coprime_of_not_dvd ho).pow_right (k-j)).dvd_of_dvd_mul_left
      (by rw [Nat.mul_one];exact he : 2∣p^(k-j)*1)
    contradiction
  have he : p^(k-j)*(2^i*p^j)=2^i*p^k := by
    rw [Nat.mul_left_comm,←Nat.pow_add,show k-j+j=k by omega]
  have hf := h.scale twoPrime (by omega : 1<2^i*p^j) (Nat.pow_pos (by omega : 0<p))
    (.inr hd) (by rw [he];exact hn)
  rw [he] at hf
  have hl := hu n _ h (by omega) (by omega) (Nat.le_trans hf hc) (offset_not_three hp i j)
  have hm : OddBand n b (2^i*p^j-1) := ⟨h,⟨by omega,by omega,hl⟩,by omega⟩
  obtain ⟨l,hs,ht,hw⟩ := (hv n _ hm).bound (by omega)
  have := hh l (fun q hq => ⟨hs q hq,Nat.zero_le _⟩) ht
  omega

end A211384Rounding
#print axioms A211384Rounding.offset_period_chain
#print axioms A211384Rounding.offset_not_three
#print axioms A211384Rounding.AboveTwo.offset_even_prime_power
