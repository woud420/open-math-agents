import A211384Track22FourBoundOneJunction

/-!
# Rates for a pair of successive upper centers
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s A L B : Nat} {l : List Nat}

theorem junction_sizes (hm : 6≤m) (h₆ : m≠6) (h₉ : m≠9) :
    ∃ k j, 1≤k ∧ k≤j ∧ j≤2*k ∧ 2^(m+1)≤6*5^k ∧ 2^(m+1)≤4*3^j ∧
      2*(j+1)+(k+1)≤2*m := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases h : m=7
    · subst m;exact ⟨3,4,by decide⟩
    by_cases h : m=8
    · subst m;exact ⟨3,5,by decide⟩
    by_cases h : m=10
    · subst m;exact ⟨4,6,by decide⟩
    by_cases h : m=11
    · subst m;exact ⟨5,7,by decide⟩
    by_cases h : m=12
    · subst m;exact ⟨5,7,by decide⟩
    by_cases h : m=13
    · subst m;exact ⟨5,8,by decide⟩
    by_cases h : m=14
    · subst m;exact ⟨6,9,by decide⟩
    by_cases h : m=15
    · subst m;exact ⟨6,9,by decide⟩
    by_cases h : m=16
    · subst m;exact ⟨7,10,by decide⟩
    by_cases h : m=17
    · subst m;exact ⟨7,11,by decide⟩
    by_cases h : m=18
    · subst m;exact ⟨8,11,by decide⟩
    obtain ⟨k,j,hk,hj,hj',ha,hb,hh⟩ := ih (m-9) (by omega) (by omega) (by omega) (by omega)
    refine ⟨k+4,j+6,by omega,by omega,by omega,?_,?_,by omega⟩
    · rw [show m+1=m-9+1+9 by omega,Nat.pow_add,Nat.pow_add 5];omega
    rw [show m+1=m-9+1+9 by omega,Nat.pow_add,Nat.pow_add 3];omega

theorem junction_rate (hp : IsPrime p) (hl : 73≤p) :
    ∃ k j, SoloRate p k j p.log2 ∧ (2*(j+1)+(k+1)≤2*p.log2 ∨
      (((109≤p ∧ p≤127) ∨ (973≤p ∧ p≤1023)) ∧ k+1=(if p≤127 then 3 else 5))) := by
  have h₁ := Nat.lt_log2_self (n:=p)
  have h₂ := Nat.log2_self_le (by omega : p≠0)
  have hm : 6≤p.log2 := by
    apply Nat.le_of_not_lt
    intro h
    have := Nat.pow_le_pow_of_le (by decide : 1<2) (by omega : p.log2+1≤6)
    omega
  have h₃ := Nat.pow_dvd_pow 2 (by omega : 1≤p.log2)
  rw [Nat.pow_one] at h₃
  have := odd_prime_not_even hp (by omega)
  have hf : 2^p.log2<p := by omega
  by_cases h₆ : p.log2=6
  · rw [h₆] at h₁ hf ⊢
    by_cases h : p≤108
    · refine ⟨2,3,⟨by decide,by decide,by decide,by decide,by omega,by omega,by decide,
        .inl hf⟩,.inl (by decide)⟩
    refine ⟨2,4,⟨by decide,by decide,by decide,by decide,by omega,by omega,by decide,
      .inl hf⟩,.inr ⟨.inl (by omega),?_⟩⟩
    rw [if_pos (by omega : p≤127)]
  by_cases h₉ : p.log2=9
  · rw [h₉] at h₁ hf ⊢
    by_cases h : p≤972
    · refine ⟨4,5,⟨by decide,by decide,by decide,by decide,by omega,by omega,by decide,
        .inl hf⟩,.inl (by decide)⟩
    refine ⟨4,6,⟨by decide,by decide,by decide,by decide,by omega,by omega,by decide,
      .inl hf⟩,.inr ⟨.inr (by omega),?_⟩⟩
    rw [if_neg (by omega : ¬p≤127)]
  obtain ⟨k,j,hk,hj,hj',ha,hb,hh⟩ := junction_sizes hm h₆ h₉
  exact ⟨k,j,⟨by omega,hk,hj,hj',by omega,by omega,by omega,.inl hf⟩,.inl hh⟩

end A211384Rounding
#print axioms A211384Rounding.junction_sizes
#print axioms A211384Rounding.junction_rate
