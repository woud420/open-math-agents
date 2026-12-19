import A211384Track22FourBoundOnePrime

/-!
# Four distinct small primes when only one prime tends to infinity
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s A L B : Nat} {l : List Nat}

theorem AboveTwo.single_small (hg : AboveTwo) (b c K : Nat) :
    ∃ u, ∀ n p A, OddBand n b (p*A) → IsPrime p → 17≤p →
      (∀ q, Factor (p*A) q → p≤q) → a (p*A)≤c*modulus (p*A) → u≤p*A →
      ∀ t z, IsPrime t → p*A=t*z → z≤K →
      ∃ q r s, Factor z p ∧ Factor z q ∧ Factor z r ∧ Factor z s ∧
        SingleWindow p q r s := by
  obtain ⟨u,hu⟩ := hg.single_prime b c (K+1)
  refine ⟨u,?_⟩
  intro n p A h hp hl hf hm hx t z ht he hz
  obtain ⟨q,r,s,x,hq,hr,hs,ha,hw,hh⟩ := hu _ _ _ h hp hl hf hm hx
  have hu := Nat.mul_lt_mul_of_pos_left (by omega : z<x) (by have := ht.large;omega : 0<t)
  have hv := Nat.le_mul_of_pos_left A (by omega : 0<p)
  have ht' := Nat.lt_of_mul_lt_mul_right (by omega : s*x<t*x)
  have h₁ := hh.1
  have h₂ := hh.2.1
  have h₃ := hh.2.2.1
  have rule (u) (hh : Factor (p*A) u) (hu : u<t) : Factor z u :=
    ⟨hh.prime,factor_of_other hh he ht (by omega)⟩
  exact ⟨q,r,s,rule _ ⟨hp,Nat.dvd_mul_right ..⟩ (by omega),
    rule _ ⟨hq.prime,Nat.dvd_mul_left_of_dvd hq.dvd p⟩ (by omega),
    rule _ ⟨hr.prime,Nat.dvd_mul_left_of_dvd hr.dvd p⟩ (by omega),
    rule _ ⟨hs.prime,Nat.dvd_mul_left_of_dvd hs.dvd p⟩ ht',hh⟩

end A211384Rounding
#print axioms A211384Rounding.AboveTwo.single_small
