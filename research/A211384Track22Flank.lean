import A211384Track22Six

/-!
# Finding an odd multiplier for a pair of odd primes
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}


def flank (p q : Nat) : Prop :=
  ∃ s k, 0<s ∧ 0<k ∧ ¬2∣s ∧ 3*p≤2*s ∧ q≤2*k ∧ s*k≤p*q

theorem large_flank (hp : 7≤p) (hq : 2*p≤3*q) (ho : ¬2∣q) : flank p q := by
  let k := (q+1)/2
  have he : 2*k=q+1 := by unfold k;omega
  refine ⟨2*p-3,k,by omega,by omega,by omega,by omega,by omega,?_⟩
  rw [Nat.sub_mul,Nat.mul_comm 2 p,Nat.mul_assoc,he,Nat.mul_add,Nat.mul_one]
  omega

theorem odd_flank (hp : 3≤p) (hq : p<q) (ho : ¬2∣p) (ho' : ¬2∣q) :
    flank p q ∨ flank q p := by
  by_cases hh : 7≤p
  · exact .inl (large_flank hh (by omega) ho')
  by_cases he : p=3
  · subst p
    exact .inl ⟨5,(q+1)/2,by omega,by omega,by omega,by omega,by omega,by omega⟩
  have : p=5 := by omega
  subst p
  by_cases hv : q=7
  · subst q
    exact .inr (large_flank (by decide) (by decide) (by decide))
  exact .inl ⟨9,(q+1)/2,by omega,by omega,by omega,by omega,by omega,by omega⟩

theorem Prior.odd_triple (h : Prior n) (hx : 0<x)
    (hy : 2*(p*(q*x))<n) (hf : flank p q) (hb : Q 2 x≤b)
    (hk : a (2*(p*(q*x)))*a x≤b*b*(a (p*x)*a (q*x))) (hq : 0<q) :
    a (3*(p*x))≤b*b*b*a (p*x) := by
  obtain ⟨s,k,hs,hk',ho,hs',hk'',hl⟩ := hf
  have h₁ := Nat.mul_le_mul_right x hs'
  have h₂ := Nat.mul_le_mul_right x hk''
  have h₃ := Nat.mul_le_mul_right (2*x) hl
  rw [Nat.mul_assoc,Nat.mul_comm 2,Nat.mul_assoc] at h₁
  rw [Nat.mul_comm 2 k,Nat.mul_assoc] at h₂
  rw [Nat.mul_assoc,Nat.mul_assoc p q,Nat.mul_left_comm q 2,Nat.mul_left_comm p 2] at h₃
  have ha := h.product hs hk' (by omega : 1<2*x) (.inl ho) (Nat.lt_of_le_of_lt h₃ hy)
  have hc := Nat.le_trans (Nat.mul_le_mul (term_mono h₁) (term_mono h₂))
    (Nat.le_trans ha (Nat.mul_le_mul_right _ (term_mono h₃)))
  have hd := Nat.mul_le_mul_right (a x) hb
  rw [quot] at hd
  have he := Nat.le_trans hc (Nat.mul_le_mul_left _ hd)
  rw [Nat.mul_left_comm _ b] at he
  have ht := Nat.le_trans he (Nat.mul_le_mul_left b hk)
  rw [←Nat.mul_assoc b (b*b),←Nat.mul_assoc b b,
    ←Nat.mul_assoc _ (a (p*x))] at ht
  exact Nat.le_of_mul_le_mul_right ht (positive (Nat.mul_pos hq hx))

end A211384Rounding
#print axioms A211384Rounding.large_flank
#print axioms A211384Rounding.odd_flank
#print axioms A211384Rounding.Prior.odd_triple
