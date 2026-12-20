import A211384Track22FiniteCornerIndependent

/-!
# Removing both sets of early sources costs at most a square root
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem corner_four_lift (h : SmallFour z) (p : Nat) : SmallFour (p*z) := by
  have hf : ∀ r, Factor z r → Factor (p*z) r :=
    fun _ hr=>⟨hr.prime,Nat.dvd_trans hr.dvd (Nat.dvd_mul_left ..)⟩
  obtain ⟨r,s,t,u,hr,hs,ht,hu,h₁,h₂,h₃⟩ := h
  exact ⟨r,s,t,u,hf _ hr,hf _ hs,hf _ ht,hf _ hu,h₁,h₂,h₃⟩

theorem corner_root_spend (hl : (2*b)^4≤y) (hu : u^8≤y) (hv : v^8≤y) :
    2*(b*(u*v*Nat.sqrt y))≤y := by
  apply Nat.le_of_not_lt
  intro hn
  have hh := Nat.pow_lt_pow_left hn (by decide : 8≠0)
  have hs := Nat.pow_le_pow_left (show (Nat.sqrt y)^2≤y by rw [Nat.pow_two];exact Nat.sqrt_le y) 4
  have ht := Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left hl 2)
    (Nat.mul_le_mul hu hv)) hs
  apply Nat.not_lt_of_ge _ hh
  calc
    _ = (((2*b)^4)^2*(u^8*v^8))*((Nat.sqrt y)^2)^4 := by ring
    _ ≤ _ := ht
    _ = _ := by ring

def cornerFund (p z k : Nat) := spanBudget p z (k+1) 9

def cornerFee (b z : Nat) := 2*2^(10*b*(2*z.log2-1))

theorem Peak.corner_spend (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1))
    (ht : cornerFee b z^4≤a (z-1)) (k d : Nat) :
    (Nat.lcmUpto b)^(2*z.log2-1)*
      (cornerFund p z k*cornerFund q z d*Nat.sqrt (a (z-1)))<requirement p q z := by
  have hn := Nat.le_mul_of_pos_left z (Nat.mul_pos (Nat.zero_lt_of_lt h.pair.left.large)
    (Nat.zero_lt_of_lt h.pair.right.large))
  have hu := (h.high_slot (by omega) hs hf hh).2.1
  have hv : (2*(Nat.lcmUpto b)^(2*z.log2-1))^4≤a (z-1) := by
    rw [cornerFee,Nat.pow_mul] at ht
    exact Nat.le_trans (Nat.pow_le_pow_left (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (tie_lcm_limit b) _)) _) ht
  have hi := h.before.corner_budget h.pair.left (by omega : 1<z)
    (corner_four_lift hu _) hn (k+1) (by decide : 0<8)
  have hj := h.before.corner_budget h.pair.right (by omega : 1<z)
    (corner_four_lift hu _) hn (d+1) (by decide : 0<8)
  have hl := Nat.lt_of_le_of_lt (corner_root_spend hv hi hj) hh
  exact Nat.lt_of_lt_of_le (Nat.lt_of_mul_lt_mul_left hl)
    (corner_slot_limit h.pair.left.large h.pair.right.large (by omega))

end A211384Rounding
#print axioms A211384Rounding.corner_four_lift
#print axioms A211384Rounding.corner_root_spend
#print axioms A211384Rounding.Peak.corner_spend
