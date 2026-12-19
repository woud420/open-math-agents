import A211384Track22FixOrder

/-!
# Uniform exclusion of large odd products of three primes, including repeated factors
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem AboveTwo.odd_pqr_bound (hg : AboveTwo) (b c : Nat) :
    ∃ w, ∀ n p q r, Prior n → IsPrime p → IsPrime q → IsPrime r →
      3≤p → 3≤q → 3≤r → w≤p*(q*r) → 2*(p*(q*r))<n →
      Q 2 (p*(q*r))≤b → c*modulus (p*(q*r))<a (p*(q*r)) := by
  obtain ⟨t,ht⟩ := hg.distinct (b+c)
  obtain ⟨v,hv⟩ := hg.no_large_odd_pqr b c
  refine ⟨t+v*(v*v)+1,?_⟩
  intro n p q r h hp hq hr hh hl hk hw hn hc
  apply Nat.lt_of_not_ge
  intro hm
  have hd := ht n (p*(q*r)) h (by omega) hn (by omega)
    (Nat.le_trans hm (Nat.mul_le_mul_right _ (by omega)))
  obtain ⟨i,j,k,hi,hj,hk',h₁,h₂,h₃,he⟩ := hd.order hp hq hr hh hl hk
  rw [he] at hw hn hc hm
  have hu := hv n i j k h hi hj hk' h₁ h₂ h₃ hn hc hm
  have := Nat.mul_le_mul (show i≤v by omega)
    (Nat.mul_le_mul (show j≤v by omega) (Nat.le_of_lt hu))
  omega

theorem AboveTwo.odd_pqr_predecessor (hg : AboveTwo) (b : Nat) :
    ∃ w, ∀ n p q r, Prior n → IsPrime p → IsPrime q → IsPrime r →
      3≤p → 3≤q → 3≤r → w≤p*(q*r) → 2*(p*(q*r))<n →
      Q 2 (p*(q*r))≤b → Q 2 (p*(q*r)-1)≤Q 2 (p*(q*r)) := by
  obtain ⟨w,hw⟩ := hg.odd_pqr_bound b b
  refine ⟨w+3,?_⟩
  intro n p q r h hp hq hr hh hl hk ht hn hc
  apply Nat.le_of_not_lt
  intro he
  have hu := hw n p q r h hp hq hr hh hl hk (by omega) hn hc
  exact Nat.not_le_of_lt hu (Nat.le_trans
    (step_small (by omega) (Nat.le_refl _) he) (Nat.mul_le_mul_right _ hc))

end A211384Rounding
#print axioms A211384Rounding.AboveTwo.odd_pqr_bound
#print axioms A211384Rounding.AboveTwo.odd_pqr_predecessor
