import A211384Track22FourBoundOneTwinLimit

/-!
# Prices when at most one upper center lacks a low third
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s A L B : Nat} {l : List Nat}

structure SoloRate (p k j m : Nat) : Prop where
  lower : 5≤m
  small : 1≤k
  big : k≤j
  smallGap : j≤2*k
  five : p≤6*5^k
  three : p≤4*3^j
  pay : 2*(k+1)+(j+1)≤2*m
  fit : 2^m<p ∨ (p=31 ∧ m=5)

theorem solo_sizes (hm : 5≤m) :
    ∃ k j, 1≤k ∧ k≤j ∧ j≤2*k ∧ 2^(m+1)≤6*5^k ∧ 2^(m+1)≤4*3^j ∧ 2*(k+1)+(j+1)≤2*m := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases h : m≤6
    · by_cases he : m=5
      · subst m;exact ⟨2,3,by decide⟩
      rw [show m=6 by omega];exact ⟨2,4,by decide⟩
    obtain ⟨k,j,hk,hj,hj',ha,hb,hh⟩ := ih (m-2) (by omega) (by omega)
    refine ⟨k+1,j+2,by omega,by omega,by omega,?_,?_,by omega⟩
    · rw [show m+1=m-2+1+2 by omega,Nat.pow_add,Nat.pow_succ 5]
      omega
    rw [show m+1=m-2+1+2 by omega,Nat.pow_add,Nat.pow_add 3]
    omega

theorem solo_rate (hp : IsPrime p) (hh : 31≤p) :
    ∃ k j m, SoloRate p k j m := by
  by_cases he : p=31
  · subst p
    exact ⟨2,3,5,by constructor <;> first | decide | exact .inr ⟨rfl,rfl⟩⟩
  have h₀ := Nat.lt_log2_self (n:=p)
  have hm : 5≤p.log2 := by
    apply Nat.le_of_not_lt
    intro h
    have := Nat.pow_le_pow_of_le (by decide : 1<2) (by omega : p.log2+1≤5)
    omega
  obtain ⟨k,j,hk,hj,hj',ha,hb,hf⟩ := solo_sizes hm
  refine ⟨k,j,p.log2,hm,hk,hj,hj',by omega,by omega,hf,.inl ?_⟩
  have := Nat.log2_self_le (by omega : p≠0)
  have h₁ := Nat.pow_dvd_pow 2 (by omega : 1≤p.log2)
  rw [Nat.pow_one] at h₁
  have := odd_prime_not_even hp (by omega)
  omega

end A211384Rounding
#print axioms A211384Rounding.solo_sizes
#print axioms A211384Rounding.solo_rate
