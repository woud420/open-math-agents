import A211384Track22FourBoundOneDualRange

/-!
# Rates for a single mixed transfer
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s A L B : Nat} {l : List Nat}

structure DualRate (p k j m : Nat) : Prop where
  lower : 56≤m
  small : 1≤k
  big : k≤j ∧ j+1≤2*k+1
  five : p≤6*5^k
  three : p≤4*3^j
  pay : 3*(k+1)+(j+1)≤2*m
  fit : 2^m<p

theorem dual_sizes (hm : 56≤m) :
    ∃ k j, 1≤k ∧ (k≤j ∧ j+1≤2*k+1) ∧ 2^(m+1)≤6*5^k ∧ 2^(m+1)≤4*3^j ∧ 3*(k+1)+(j+1)≤2*m := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases h : m=56
    · subst m;exact ⟨24,35,by decide⟩
    by_cases h : m=57
    · subst m;exact ⟨24,36,by decide⟩
    by_cases h : m=58
    · subst m;exact ⟨25,36,by decide⟩
    by_cases h : m=59
    · subst m;exact ⟨25,37,by decide⟩
    by_cases h : m=60
    · subst m;exact ⟨26,38,by decide⟩
    by_cases h : m=61
    · subst m;exact ⟨26,38,by decide⟩
    by_cases h : m=62
    · subst m;exact ⟨27,39,by decide⟩
    by_cases h : m=63
    · subst m;exact ⟨27,40,by decide⟩
    by_cases h : m=64
    · subst m;exact ⟨27,40,by decide⟩
    obtain ⟨k,j,hk,hj,ha,hb,hh⟩ := ih (m-9) (by omega) (by omega)
    refine ⟨k+4,j+6,by omega,by omega,?_,?_,by omega⟩
    · rw [show m+1=m-9+1+9 by omega,Nat.pow_add,Nat.pow_add 5]
      omega
    rw [show m+1=m-9+1+9 by omega,Nat.pow_add,Nat.pow_add 3]
    omega

theorem dual_rate (hp : IsPrime p) (hm : 56≤p.log2) (hh : 31≤p) :
    ∃ k j m, DualRate p k j m := by
  have h₀ := Nat.lt_log2_self (n:=p)
  obtain ⟨k,j,hk,hj,ha,hb,hf⟩ := dual_sizes hm
  refine ⟨k,j,p.log2,hm,hk,hj,by omega,by omega,hf,?_⟩
  have := Nat.log2_self_le (by omega : p≠0)
  have h₁ := Nat.pow_dvd_pow 2 (by omega : 1≤p.log2)
  rw [Nat.pow_one] at h₁
  have := odd_prime_not_even hp (by omega)
  omega

end A211384Rounding
#print axioms A211384Rounding.dual_sizes
#print axioms A211384Rounding.dual_rate
