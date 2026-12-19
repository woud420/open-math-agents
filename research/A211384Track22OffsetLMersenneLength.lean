import A211384Track22OffsetLMersenneMod

/-!
# Bounding smooth Mersenne exponents from the length of their factor list
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

variable {l s : List Nat}

theorem PrimesOver.shorter (h : PrimesOver l t) (hs : PrimesOver s u)
    (hd : s.prod∣l.prod) (hl : s.prod<l.prod) : s.length<l.length := by
  obtain ⟨v,hv,h₁⟩ := h.extract hs hd
  cases v with
  | nil => simp at h₁;omega
  | cons p v => rw [List.length_cons] at hv;omega

/-- Removing a prime from the exponent strictly shortens the factor list. -/
theorem mersenne_smooth (ht : 1<t) (hk : 0<k) (hs : Smooth k t)
    (hl : PrimesOver l 0) (he : l.prod=2^k-1) : k≤t^l.length := by
  induction k using Nat.strongRecOn generalizing l with
  | ind k ih =>
    by_cases hi : 1<k
    · obtain ⟨p,hp,u,hu⟩ := prime_factor hi
      have hp' : p<t := hs p hp ⟨u,hu⟩
      have hh := Nat.lt_two_pow_self (n:=k)
      have hu' := Nat.pos_of_mul_pos_left (hu ▸ hk : 0<p*u)
      by_cases hv : 1<u
      · have hd : u∣k := hu ▸ Nat.dvd_mul_left ..
        have hm := Nat.lt_two_pow_self (n:=u)
        obtain ⟨s,hs',hf,_⟩ := short_factorization (by omega : 0<2^u-1)
        have hs'' : PrimesOver s 0 := fun q hq => ⟨hs' q hq,Nat.zero_le _⟩
        have hi' : u<k := by rw [hu];exact lt_index hp.large hu'
        have hx := hl.shorter hs'' (by rw [hf,he];exact mersenne_dvd hd hv)
          (by rw [hf,he];have := Nat.pow_lt_pow_right (by decide : 1<2) hi';omega)
        have hz := ih u hi' hu' (fun q hq h => hs q hq (Nat.dvd_trans h hd)) hs'' hf
        apply Nat.le_trans _ (Nat.pow_le_pow_of_le ht hx)
        rw [Nat.pow_succ',hu]
        exact Nat.mul_le_mul (Nat.le_of_lt hp') hz
      have hz : 1≤l.length := by
        cases l with
        | nil =>
          rw [List.prod_nil] at he
          have := Nat.pow_le_pow_of_le (by decide : 1<2) (by omega : 2≤k)
          omega
        | cons _ _ => rw [List.length_cons];omega
      have := Nat.pow_le_pow_of_le ht hz
      rw [Nat.pow_one] at this
      rw [hu,show u=1 by omega,Nat.mul_one]
      omega
    have := Nat.pow_pos (by omega : 0<t) (n:=l.length)
    omega

theorem AboveTwo.mersenne_factor (hg : AboveTwo) (b t : Nat) :
    ∃ w, ∀ n k, OddBand n b (2^k-1) → w≤k → ∃ r, IsPrime r ∧ t≤r ∧ r∣k := by
  obtain ⟨u,v,h⟩ := hg.short_part b
  refine ⟨(t+2)^(v+39)+1,?_⟩
  intro n k hn hk
  apply Classical.byContradiction
  intro hf
  have hs : Smooth k (t+2) := fun r hr hd =>
    Nat.lt_of_not_ge fun hh => hf ⟨r,hr,by omega,hd⟩
  obtain ⟨l,hl,he,hh⟩ := (h n _ hn).bound (by have := hn.low.1;omega)
  have ha := mersenne_smooth (by omega : 1<t+2) (by omega : 0<k) hs
    (l:=l) (fun p hp => ⟨hl p hp,Nat.zero_le _⟩) he
  have := Nat.le_trans ha (Nat.pow_le_pow_of_le (by omega) hh)
  omega

end A211384Rounding
#print axioms A211384Rounding.PrimesOver.shorter
#print axioms A211384Rounding.mersenne_smooth
#print axioms A211384Rounding.AboveTwo.mersenne_factor
