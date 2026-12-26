import A211384Track22RecoverStepCount

/-!
# Comparing a unit step with many nearby steps at factored multipliers
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open Finset

theorem step_fit (hp : a p = a (p-1)+1)
    (hl : 0 < l) (ht : 3 ≤ t) (hx : k*(p-1) ≤ l*(t-1)) (hy : l*t ≤ k*p)
    (ha : a t < 2*a p) (hc : a (t-1)+2 ≤ a t) :
    Q k (p-1) ≠ Q k p ∨ Q l (t-1) ≠ Q l t := by
  by_contra! he
  have h₁ := term_mono hx
  have h₂ := term_mono hy
  rw [←quot k (p-1),←quot l (t-1),he.1,he.2] at h₁
  rw [←quot k p,←quot l t,hp,Nat.mul_add,Nat.mul_one] at h₂
  have h₃ := Nat.mul_le_mul_left (Q l t) hc
  rw [Nat.mul_add,Nat.mul_comm _ 2] at h₃
  have hh := Nat.mul_le_mul_right (a (p-1)) (show 2*Q l t ≤ Q k p by omega)
  rw [Nat.mul_comm 2,Nat.mul_assoc] at hh
  have := Nat.le_of_mul_le_mul_left (hh.trans h₁) (q_pos hl (by omega))
  omega

theorem step_fit_count {S : Finset ℕ} {f : ℕ → ℕ} (hc : ScaleCap b r w)
    (hr : 0 < r) (hk : 0 < k) (hl : 0 < l)
    (hf : ∀ p, p.Prime → p ∣ k → p ≤ b)
    (hg : ∀ p, p.Prime → p ∣ l → p ≤ b)
    (hs : ∀ i ∈ S, 3 ≤ i ∧ k*i ≤ w ∧ a i = a (i-1)+1 ∧
      3 ≤ f i ∧ k*(i-1) ≤ l*(f i-1) ∧ l*f i ≤ k*i ∧
      a (f i) < 2*a i ∧ a (f i-1)+2 ≤ a (f i)) :
    #S ≤ (#k.divisors + #l.divisors) * (r*Nat.log 2 (a w)+r) := by
  classical
  let T := S \ changeSet k w
  have hh : #T ≤ #(changeSet l w) := by
    apply card_le_card_of_injOn f
    · intro i hi
      obtain ⟨ha,hb⟩ := mem_sdiff.mp hi
      obtain ⟨hp,hw,he,ht,hx,hy,hm,hj⟩ := hs i ha
      have hv := Nat.le_mul_of_pos_left i hk
      have hu := Nat.le_mul_of_pos_left (f i) hl
      have hc' := (step_fit he hl ht hx hy hm hj).resolve_left (fun hh' =>
        hb (mem_filter.mpr ⟨mem_Icc.mpr ⟨hp,by omega⟩,hw,hh'⟩))
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨ht,by omega⟩,by omega,hc'⟩
    have hlt (i) (hi : i ∈ T) (j) (hj : j ∈ T) (hij : i < j) : f i < f j := by
      obtain ⟨_,_,_,_,_,h₁,_⟩ := hs i (mem_sdiff.mp hi).1
      obtain ⟨_,_,_,h₂,h₃,_⟩ := hs j (mem_sdiff.mp hj).1
      have := Nat.le_of_mul_le_mul_left
        (h₁.trans ((Nat.mul_le_mul_left k (by omega : i ≤ j-1)).trans h₃)) hl
      omega
    intro i hi j hj he
    exact le_antisymm (le_of_not_gt (fun h => (hlt j hj i hi h).ne he.symm))
      (le_of_not_gt (fun h => (hlt i hi j hj h).ne he))
  have he : #S ≤ #(changeSet k w) + #T := by
    have hu : S ⊆ changeSet k w ∪ T := by intro i hi; simp [T,hi]
    exact (card_le_card hu).trans (card_union_le ..)
  rw [Nat.add_mul]
  exact he.trans (Nat.add_le_add (change_count hc hr hf hk) (hh.trans (change_count hc hr hg hl)))

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.step_fit
#print axioms A211384Rounding.LastFall.step_fit_count
