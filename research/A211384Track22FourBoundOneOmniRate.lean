import A211384Track22FourBoundOneDualRange

/-!
# Room for one exceptional upper center at every residue-two prime above 29
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s A L B : Nat} {l : List Nat}

structure OmniRate (p k j m : Nat) extends TwinRate p k where
  lower : 41≤p
  small : 2≤k
  big : k≤j ∧ j+1≤2*k+1
  three : p≤4*3^j
  pay : 3*(k+1)+(j+1)≤2*m
  fit : 7*3^(m/2)≤5*p ∨ (m%2=0 ∧ 7*3^(m/2)≤10*p)
  baseRoom : 2*4^k<p
  endgame : 2^(2*(k+1))<p ∨ 5*p<240*5^(k-2) ∨ (p≤70*5^(k-2) ∧ 3*4^k<p)

theorem omni_floor (hk : 5≤k) :
    7*3^((5*k+4)/4)≤5*2^(2*(k+1)) := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases h : k=5
    · subst k;decide
    by_cases h : k=6
    · subst k;decide
    by_cases h : k=7
    · subst k;decide
    by_cases h : k=8
    · subst k;decide
    have := ih (k-4) (by omega) (by omega)
    rw [show (5*k+4)/4=(5*(k-4)+4)/4+5 by omega,
        show 2*(k+1)=2*(k-4+1)+8 by omega,Nat.pow_add,Nat.pow_add 2]
    omega

theorem omni_cube (hk : 3≤k) : 6*5^k≤4*3^(2*k-1) := by
  induction hk with
  | refl => decide
  | @step i hl ih =>
    change 6*5^(i+1)≤4*3^(2*(i+1)-1)
    rw [Nat.pow_succ',show 2*(i+1)-1=2*i-1+2 by have := ‹3≤i›;omega,Nat.pow_add 3]
    omega

theorem omni_rate (hp : IsPrime p) (hh : 31≤p) (hr : p%3=2) :
    ∃ k j m, OmniRate p k j m := by
  have h₀ := odd_prime_not_even hp (by omega)
  have avoid (q : Nat) (hq : 1<q) (hq' : q<p) : ¬q∣p := by
    intro hd
    rcases hp.factors _ hd with he|he <;> omega
  have := avoid 5 (by decide) (by omega)
  have := avoid 7 (by decide) (by omega)
  have h₁ : 41≤p := by omega
  by_cases h₂ : p≤150
  · refine ⟨2,4,7,⟨by decide,.inr ?_,by omega⟩,h₁,by decide,by decide,by omega,
      by decide,by omega,by omega,?_⟩
    · omega
    omega
  have h₃ : 167≤p := by by_cases he : p≤160 <;> omega
  by_cases h₄ : p≤750
  · refine ⟨3,5,9,⟨by decide,.inr ?_,by omega⟩,h₁,by decide,by decide,by omega,
      by decide,by omega,by omega,?_⟩ <;> omega
  by_cases h₅ : p≤2916
  · refine ⟨4,6,11,⟨by decide,.inr ?_,by omega⟩,h₁,by decide,by decide,by omega,
      by decide,by omega,by omega,?_⟩ <;> omega
  by_cases h₆ : p≤3750
  · refine ⟨4,7,13,⟨by decide,.inr ?_,by omega⟩,h₁,by decide,by decide,by omega,
      by decide,by omega,by omega,?_⟩ <;> omega
  by_cases h₇ : p≤4096
  · refine ⟨5,9,15,⟨by decide,.inr ?_,by omega⟩,h₁,by decide,by decide,by omega,
      by decide,by omega,by omega,?_⟩ <;> omega
  let k := p.log2/2-1
  have hv := Nat.lt_log2_self (n:=p)
  have hm : 12≤p.log2 := by
    apply Nat.le_of_not_lt
    intro he
    have := Nat.pow_le_pow_of_le (by decide : 1<2) (by omega : p.log2+1≤12)
    omega
  have hi : 5≤k ∧ 2*(k+1)≤p.log2 ∧ p.log2+1≤2*(k+1)+2 := by unfold k;omega
  have he := Nat.le_trans (Nat.pow_le_pow_of_le (by decide : 1<2) hi.2.1)
    (Nat.log2_self_le (by omega : p≠0))
  have := Nat.pow_dvd_pow 2 (by omega : 1≤2*(k+1))
  rw [Nat.pow_one] at this
  have hf : 2^(2*(k+1))<p := by omega
  have hs := Nat.le_trans (Nat.le_of_lt hv)
    (Nat.le_trans (Nat.pow_le_pow_of_le (by decide) hi.2.2) (twin_floor hi.1))
  refine ⟨k,2*k-1,2*((5*k+4)/4)+1,⟨by omega,.inl hf,hs⟩,h₁,by omega,by omega,
    Nat.le_trans hs (omni_cube (by omega)),by omega,?_,?_,.inl hf⟩
  · left
    rw [show (2*((5*k+4)/4)+1)/2=(5*k+4)/4 by omega]
    exact Nat.le_trans (omni_floor hi.1) (Nat.mul_le_mul_left _ he)
  rw [Nat.pow_mul] at hf
  change 4^(k+1)<p at hf
  rw [Nat.pow_succ] at hf
  omega

end A211384Rounding
#print axioms A211384Rounding.omni_floor
#print axioms A211384Rounding.omni_cube
#print axioms A211384Rounding.omni_rate
