import A211384Track22FourBoundOneInterPlace

/-!
# The stronger rate for an initial exceptional pair
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s A L B : Nat} {l : List Nat}

theorem inter_large (hh : 12≤u) :
    ∃ k j m, 5≤k ∧ (k≤j ∧ j≤2*k) ∧ 2^(u+1)≤6*5^k ∧ 2^(u+1)≤4*3^j ∧
      2*(k+1)≤u ∧ k+j+2≤m ∧ 7*3^(m/2)≤5*2^u := by
  induction u using Nat.strongRecOn with
  | ind u ih =>
    by_cases h : u=12
    · subst u;exact ⟨5,7,14,by decide⟩
    by_cases h : u=13
    · subst u;exact ⟨5,8,15,by decide⟩
    by_cases h : u=14
    · subst u;exact ⟨6,9,17,by decide⟩
    by_cases h : u=15
    · subst u;exact ⟨6,9,17,by decide⟩
    by_cases h : u=16
    · subst u;exact ⟨7,10,19,by decide⟩
    by_cases h : u=17
    · subst u;exact ⟨7,11,20,by decide⟩
    by_cases h : u=18
    · subst u;exact ⟨8,11,21,by decide⟩
    by_cases h : u=19
    · subst u;exact ⟨8,12,22,by decide⟩
    by_cases h : u=20
    · subst u;exact ⟨9,12,23,by decide⟩
    obtain ⟨k,j,m,hk,hj,ha,hb,hc,hd,he⟩ := ih (u-9) (by omega) (by omega)
    refine ⟨k+4,j+6,m+10,by omega,by omega,?_,?_,by omega,by omega,?_⟩
    · rw [show u+1=u-9+1+9 by omega,Nat.pow_add,Nat.pow_add 5];omega
    · rw [show u+1=u-9+1+9 by omega,Nat.pow_add,Nat.pow_add 3];omega
    rw [show (m+10)/2=m/2+5 by omega,Nat.pow_add,show 2^u=2^(u-9)*2^9 by
      rw [←Nat.pow_add,show u-9+9=u by omega]]
    omega

theorem inter_rate (hp : IsPrime p) (hh : 31≤p) (hr : p%3=2) :
    ∃ k j m, OmniRate p k j m ∧ k+j+2≤m := by
  have h₀ := odd_prime_not_even hp (by omega)
  have avoid (q : Nat) (hq : 1<q) (hq' : q<p) : ¬q∣p := by
    intro hd
    rcases hp.factors _ hd with he|he <;> omega
  have := avoid 5 (by decide) (by omega)
  have := avoid 7 (by decide) (by omega)
  have h₁ : 41≤p := by omega
  by_cases h : p≤108
  · refine ⟨2,3,7,⟨⟨by decide,.inr ?_,by omega⟩,h₁,by decide,by decide,by omega,
      by decide,by omega,by omega,?_⟩,by decide⟩ <;> omega
  by_cases h : p≤150
  · refine ⟨2,4,8,⟨⟨by decide,.inr ?_,by omega⟩,h₁,by decide,by decide,by omega,
      by decide,by omega,by omega,?_⟩,by decide⟩ <;> omega
  have h₃ : 167≤p := by by_cases he : p≤160 <;> omega
  by_cases h : p≤324
  · refine ⟨3,4,9,⟨⟨by decide,.inr ?_,by omega⟩,h₁,by decide,by decide,by omega,
      by decide,by omega,by omega,?_⟩,by decide⟩ <;> omega
  by_cases h : p≤750
  · refine ⟨3,5,10,⟨⟨by decide,.inr ?_,by omega⟩,h₁,by decide,by decide,by omega,
      by decide,by omega,by omega,?_⟩,by decide⟩ <;> omega
  by_cases h : p≤972
  · refine ⟨4,5,11,⟨⟨by decide,.inr ?_,by omega⟩,h₁,by decide,by decide,by omega,
      by decide,by omega,by omega,?_⟩,by decide⟩ <;> omega
  by_cases h : p≤2916
  · refine ⟨4,6,12,⟨⟨by decide,.inr ?_,by omega⟩,h₁,by decide,by decide,by omega,
      by decide,by omega,by omega,?_⟩,by decide⟩ <;> omega
  by_cases h : p≤3750
  · refine ⟨4,7,13,⟨⟨by decide,.inr ?_,by omega⟩,h₁,by decide,by decide,by omega,
      by decide,by omega,by omega,?_⟩,by decide⟩ <;> omega
  by_cases h : p≤4096
  · refine ⟨5,7,14,⟨⟨by decide,.inr ?_,by omega⟩,h₁,by decide,by decide,by omega,
      by decide,by omega,by omega,?_⟩,by decide⟩ <;> omega
  have hv := Nat.lt_log2_self (n:=p)
  have hm : 12≤p.log2 := by
    apply Nat.le_of_not_lt
    intro he
    have := Nat.pow_le_pow_of_le (by decide : 1<2) (by omega : p.log2+1≤12)
    omega
  obtain ⟨k,j,m,hk,hj,ha,hb,hc,hd,he'⟩ := inter_large hm
  have he := Nat.le_trans (Nat.pow_le_pow_of_le (by decide : 1<2) hc)
    (Nat.log2_self_le (by omega : p≠0))
  have := Nat.pow_dvd_pow 2 (by omega : 1≤2*(k+1))
  rw [Nat.pow_one] at this
  have hf : 2^(2*(k+1))<p := by omega

  refine ⟨k,j,m,⟨⟨by omega,.inl hf,by omega⟩,h₁,by omega,by omega,by omega,by omega,?_,?_,.inl hf⟩,hd⟩
  · exact .inl (Nat.le_trans he' (Nat.mul_le_mul_left _ (Nat.log2_self_le (by omega : p≠0))))
  rw [Nat.pow_mul] at hf
  change 4^(k+1)<p at hf
  rw [Nat.pow_succ] at hf
  omega

end A211384Rounding
#print axioms A211384Rounding.inter_large
#print axioms A211384Rounding.inter_rate
