import A211384Track22OrbitDirect

/-!
# Testing the full earlier term with a divisor of the candidate and its successive quotient
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem orbit_direct_full (hd : d ∣ n) (hi : j+1 ∣ n-1)
    (hn : 1 < n) (hj : 0 < j) (hs : a n=a (n-1)+1)
    (hk : 0 < k) (hc : c ≤ k) (he : a d=k*a j+c) :
    a (j+1) ∣ (k-c)*Q (n/d) d+1 ↔ residual (a (j+1)) k ∣ a (j+1)-a j-1 := by
  have h₀ := quot (n/d) d
  rw [Nat.div_mul_cancel hd] at h₀
  have h₁ := Nat.pos_of_mul_pos_right (by
    rw [h₀];exact positive (by omega) : 0 < Q (n/d) d*a d)
  have h₂ : a (j+1) ∣ a d*Q (n/d) d-1 := by
    rw [Nat.mul_comm,h₀,hs,Nat.add_sub_cancel]
    exact divides hi
  rw [←orbit_direct (increases j) hk hc he h₂ h₁ (positive hj)]
  have := Nat.mul_le_mul_right (Q (n/d) d) hc
  rw [Nat.sub_mul,show k*Q (n/d) d-c*Q (n/d) d+1=k*Q (n/d) d+1-c*Q (n/d) d by omega]

theorem orbit_direct_prime (hp : IsPrime p) (hp' : 3 ≤ p) (hd : p ∣ n)
    (hi : j+1 ∣ n-1) (hn : 1 < n) (hj : 0 < j) (hs : a n=a (n-1)+1)
    (hf : s*j=p-1) :
    a (j+1) ∣ (Q s j-1)*Q (n/p) p+1 ↔
      residual (a (j+1)) (Q s j) ∣ a (j+1)-a j-1 := by
  have h₁ := q_pos (Nat.pos_of_mul_pos_right (by omega : 0 < s*j)) hj
  exact orbit_direct_full hd hi hn hj hs h₁ (by omega) (by rw [quot,hf,prime_step hp hp'])

end A211384Rounding
#print axioms A211384Rounding.orbit_direct_full
#print axioms A211384Rounding.orbit_direct_prime
