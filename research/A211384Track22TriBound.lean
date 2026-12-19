import A211384Track22TriCancel

/-!
# A bound on the least prime in a jump at three distinct odd primes
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem tri_log_floor (hp : 2^16840≤p) : 16840≤p.log2 := by
  apply Nat.le_of_not_lt
  intro h
  exact Nat.not_le_of_lt (Nat.lt_of_lt_of_le (Nat.lt_log2_self (n:=p))
    (Nat.pow_le_pow_of_le (by decide : 1<2) (by omega : p.log2+1≤16840))) hp

theorem AboveTwo.tri_bound (hg : AboveTwo) (b c : Nat) :
    ∃ w, ∀ n p q r, Prior n → IsPrime p → IsPrime q → IsPrime r → p<q → q<r →
      2*(p*(q*r))<n → Q 2 (p*(q*r))≤b → a (p*(q*r))≤c*modulus (p*(q*r)) → p<w := by
  obtain ⟨u,hu⟩ := hg.tri_prime (b+c)
  obtain ⟨v,hv⟩ := hg.triples.high ((b+c)^250)
  refine ⟨max (max u (100000*(v+2))) (2^16840),?_⟩
  intro n p q r h hp hq hr hl hk hn hc hm
  apply Nat.lt_of_not_ge
  intro hh
  have hp' := hp.large
  have ht := Nat.max_le.mp hh
  have hw := Nat.max_le.mp ht.1
  have he := tri_log_floor ht.2
  have h₁ := Nat.le_mul_of_pos_right p (by omega : 0<q)
  have h₂ := Nat.le_mul_of_pos_right p (by omega : 0<r)
  have h₃ : v+2≤TriEarly (p*q) (p*r) := by unfold TriEarly;omega
  obtain ⟨d,hd⟩ := high_exists (by omega : 1<TriEarly (p*q) (p*r))
  obtain ⟨i,hi⟩ := high_exists (by omega : 1<p*r/100000)
  have ha := hu n p q r d i h hp hq hr hw.1 hl hk hn (by omega) hd hi
  obtain ⟨t,ht',hb⟩ := h.tri_budget hp hq hr hl hk he hn hd hi
    (Nat.le_trans hm (Nat.mul_le_mul_right _ (Nat.le_add_left c b)) : a (p*(q*r))≤(b+c)*modulus (p*(q*r)))
  have h₄ := Nat.lt_of_lt_of_le (q_pos (by decide : 0<2)
    (Nat.mul_pos (by omega : 0<p) (Nat.mul_pos (by omega : 0<q) (by omega : 0<r)))) hc
  have h₅ := q_pos (by decide : 0<2) (by have := hi.large;omega : 0<i)
  have h₆ := ha.cancel (by omega) (q_pos (by decide) (by have := hd.large;omega)) h₅ ht' hb
  exact Nat.not_le_of_lt (hv _ _ (by omega) hd)
    (Nat.le_trans (Nat.le_mul_of_pos_right _ h₅) h₆)

theorem AboveTwo.tri_predecessor (hg : AboveTwo) (b : Nat) :
    ∃ w, ∀ n p q r, Prior n → IsPrime p → IsPrime q → IsPrime r → w≤p →
      p<q → q<r → 2*(p*(q*r))<n → Q 2 (p*(q*r))≤b →
      Q 2 (p*(q*r)-1)≤Q 2 (p*(q*r)) := by
  obtain ⟨u,hu⟩ := hg.tri_bound b b
  refine ⟨u+3,?_⟩
  intro n p q r h hp hq hr hx hl hk hn hc
  apply Nat.le_of_not_lt
  intro he
  have hv := Nat.le_mul_of_pos_right p (Nat.mul_pos (by omega : 0<q) (by omega : 0<r))
  have hm := step_small (by omega : 3≤p*(q*r)) (Nat.le_refl _) he
  have := hu n p q r h hp hq hr hl hk hn hc (Nat.le_trans hm (Nat.mul_le_mul_right _ hc))
  omega

end A211384Rounding
#print axioms A211384Rounding.tri_log_floor
#print axioms A211384Rounding.AboveTwo.tri_bound
#print axioms A211384Rounding.AboveTwo.tri_predecessor
