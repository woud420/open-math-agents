import A211384GreedyFactorChain

/-!
# The residue of the product forces descent or a large excess
-/
namespace A211384Greedy
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC
set_option maxHeartbeats 2000000


theorem first_extra {d : ℕ} : extra d 1=a d-a (d-1) := by
  unfold extra mult
  rw [mul_one,show a 1=1 by decide,Nat.div_one]

theorem offset_first {d m k : ℕ} (hk : 0<k) : extra d m∣offsets d m k := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [offsets]
    rcases Nat.eq_zero_or_pos k with h|h
    · simp [h]
    exact dvd_mul_of_dvd_left (ih h) _

theorem offset_bound {d m k : ℕ} (hd : 2≤d) (hm : 0<m) (hk : 0<k)
    (hn : Bad (d^k*m)) (hb : d-1∣d^k*m-1) :
    let C := a m*offsets d m k
    (m=1 ∧ C=1 ∧ a d=a (d-1)+1) ∨
      (a (d-1)+1≤C ∧ C ≡ 1 [MOD a (d-1)]) := by
  intro C
  obtain ⟨h₀,h₁,_⟩ := chain_terms hd hm hn hb dvd_rfl
  have h₂ : C ≡ 1 [MOD a (d-1)] := h₁.symm.trans (by
    rw [hn.2.2.2.2]
    exact (term_dvd hb).modEq_zero_nat.add_right 1)
  have h₃ : 0<C := Nat.mul_pos (pos _ hm) h₀
  by_cases h : C=1
  · have h₄ : a m=1 := Nat.eq_one_of_dvd_one (h ▸ (show a m∣C from dvd_mul_right ..))
    have h₅ : m=1 := increasing.injective (h₄.trans (show 1=a 1 by decide))
    subst m
    have h₆ : extra d 1=1 := Nat.eq_one_of_dvd_one
      ((show extra d 1∣C from dvd_mul_of_dvd_right (offset_first hk) _).trans (dvd_of_eq h))
    rw [first_extra] at h₆
    exact .inl ⟨rfl,h,by omega⟩
  have h₄ := Nat.le_of_dvd (by omega : 0<C-1)
    ((Nat.modEq_iff_dvd' h₃).mp h₂.symm)
  exact .inr ⟨by omega,h₂⟩

theorem chain_descent {d k : ℕ} (hd : 26≤d) (hc : ¬d.Prime) (hk : 2≤k)
    (hn : Bad (d^k)) (hs : offsets d 1 k≤a (d-1)) :
    Bad d ∧ Earlier (d^k) := by
  have h₀ : d-1∣d^k-1 := by simpa using Nat.pow_sub_one_dvd_pow_sub_one d (one_dvd k)
  have h₁ := offset_bound (by omega : 2≤d) (by decide : 0<1) (by omega : 0<k)
    (by rwa [mul_one]) (by rwa [mul_one])
  rw [show a 1=1 by decide,one_mul] at h₁
  have h₂ : Bad d := ⟨by omega,hc,by omega,by omega,by omega⟩
  exact ⟨h₂,d,by simpa using Nat.pow_lt_pow_right (by omega : 1<d) (by omega : 1<k),h₂⟩

#print axioms offset_bound
#print axioms chain_descent
end A211384Greedy
