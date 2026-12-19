import A211384Track22FourBoundOneTwinBound

/-!
# The fifth-power estimate for every residue-two prime above 29
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s A L B : Nat} {l : List Nat}

def TwinSmall (p : Nat) : Prop := p<31

theorem twin_floor (hk : 5≤k) : 2^(2*(k+1)+2)≤6*5^k := by
  induction hk with
  | refl => decide
  | step hk ih =>
    rename_i i
    change 2^(2*(i+1+1)+2)≤6*5^(i+1)
    rw [show 2*(i+1+1)+2=2*(i+1)+2+2 by omega,Nat.pow_add,Nat.pow_succ 5]
    omega

theorem twin_limit (hp : IsPrime p) (hh : 17≤p) (hr : p%3=2) (hl : ¬TwinSmall p) :
    ∃ k, TwinRate p k := by
  have h₀ := odd_prime_not_even hp (by omega)
  unfold TwinSmall at hl
  have avoid (q : Nat) (hq : 1<q) (hq' : q<p) : ¬q∣p := by
    intro hd
    rcases hp.factors _ hd with he|he <;> omega
  by_cases h₁ : p≤150
  · have := avoid 5 (by decide) (by omega)
    refine ⟨2,by decide,.inr ?_,by omega⟩
    omega
  by_cases h₂ : p≤750
  · have := avoid 5 (by decide) (by omega)
    have := avoid 7 (by decide) (by omega)
    have hv : 167≤p := by
      by_cases he : p≤160 <;> omega
    refine ⟨3,by decide,.inr ?_,by omega⟩
    omega
  by_cases h₃ : p≤3750
  · refine ⟨4,by decide,.inr ?_,by omega⟩
    omega
  by_cases h₄ : p≤4096
  · refine ⟨5,by decide,.inr ?_,by omega⟩
    omega
  let k := p.log2/2-1
  have hv := Nat.lt_log2_self (n:=p)
  have hm : 12≤p.log2 := by
    apply Nat.le_of_not_lt
    intro he
    have := Nat.pow_le_pow_of_le (by decide : 1<2) (by omega : p.log2+1≤12)
    omega
  have hi : 5≤k ∧ 2*(k+1)≤p.log2 ∧ p.log2+1≤2*(k+1)+2 := by unfold k;omega
  refine ⟨k,by omega,.inl ?_,Nat.le_trans (Nat.le_of_lt hv)
    (Nat.le_trans (Nat.pow_le_pow_of_le (by decide) hi.2.2) (twin_floor hi.1))⟩
  have he := Nat.le_trans (Nat.pow_le_pow_of_le (by decide : 1<2) hi.2.1)
    (Nat.log2_self_le (by omega : p≠0))
  have := Nat.pow_dvd_pow 2 (by omega : 1≤2*(k+1))
  rw [Nat.pow_one] at this
  omega

end A211384Rounding
#print axioms A211384Rounding.twin_floor
#print axioms A211384Rounding.twin_limit
