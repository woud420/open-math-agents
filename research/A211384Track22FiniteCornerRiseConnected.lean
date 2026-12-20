import A211384Track22FiniteCornerRiseEdge

/-!
# Every split shares a prime absent from both participating denominators
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l e f : Finset Nat}

theorem rise_lcm_prime (ht : IsPrime t) (g : Nat → Nat) (hd : t∣l.lcm g) :
    ∃ i∈l, t∣g i := by
  induction l using Finset.induction_on with
  | empty =>
    rw [Finset.lcm_empty] at hd
    have := ht.large
    have := Nat.le_of_dvd (by decide : 0<1) hd
    omega
  | @insert i s _ ih =>
    rw [Finset.lcm_insert] at hd
    have hh : t∣g i * s.lcm g := Nat.dvd_trans hd (Nat.lcm_dvd (Nat.dvd_mul_right ..)
      (Nat.dvd_mul_left ..))
    rcases (prime_iff.mp ht).dvd_mul.mp hh with hx|hx
    · exact ⟨i,Finset.mem_insert_self ..,hx⟩
    obtain ⟨j,hj,hj'⟩ := ih hx
    exact ⟨j,Finset.mem_insert_of_mem hj,hj'⟩

theorem RiseMinimal.crossing (h : RiseMinimal p q z 1 l) (hp : Peak p q z)
    (he : e ⊂ l) (hf : f ⊂ l) (hl : e ∪ f=l) :
    ∃ i∈e, ∃ j∈f, ∃ t, IsPrime t ∧ t∣risePart p q z i ∧ t∣risePart p q z j ∧
      t∣cornerNum p q z ∧ ¬t∣lossDiv p q i ∧ ¬t∣lossDiv p q j := by
  have hz := Nat.zero_lt_of_lt hp.base
  have hv := Nat.zero_lt_of_lt hp.pair.left.large
  have hu := Nat.zero_lt_of_lt hp.pair.right.large
  have hh := h.split hv hu hz he hf hl
  rw [Nat.one_mul] at hh
  have ht := Nat.lt_of_le_of_lt (Nat.gcd_pos_of_pos_left _
    (rise_debt_pos hv fun i hi=>(h.rows i (he.1 hi)).1.1)) hh
  obtain ⟨t,ht',k,heq⟩ := prime_factor ht
  have hd : t∣Nat.gcd (riseFloor p q z e) (riseFloor p q z f) := ⟨k,heq⟩
  obtain ⟨i,hi,h₁⟩ := rise_lcm_prime ht' (risePart p q z) (l:=e)
    (Nat.dvd_trans hd (Nat.gcd_dvd_left ..))
  obtain ⟨j,hj,h₂⟩ := rise_lcm_prime ht' (risePart p q z) (l:=f)
    (Nat.dvd_trans hd (Nat.gcd_dvd_right ..))
  have ht₀ (w : Nat) (hw : w∈l) (hw' : t∣risePart p q z w) : ¬t∣lossDiv p q w := by
    have hpr : Nat.Coprime (riseNum p q w) (lossDiv p q w) :=
      residual_coprime_pair (q_pos hv (Nat.mul_pos hu (h.rows w hw).1.1))
    have hc := coprime_sub (Nat.dvd_trans hw' (residual_dvd ..)) hpr
    intro hdiv
    exact Nat.ne_of_gt ht'.large (Nat.eq_one_of_dvd_one (hc.gcd_eq_one ▸
      (Nat.dvd_gcd (Nat.dvd_refl t) hdiv) : t∣1))
  exact ⟨i,hi,j,hj,t,ht',h₁,h₂,Nat.dvd_trans h₁
    (rise_cost_dvd hv hu hz (h.rows i (he.1 hi)).1),ht₀ i (he.1 hi) h₁,ht₀ j (hf.1 hj) h₂⟩

end A211384Rounding
#print axioms A211384Rounding.rise_lcm_prime
#print axioms A211384Rounding.RiseMinimal.crossing
