import A211384GreedyFork

/-!
# Descent from the common multiple n+d of d and d+1
-/
namespace A211384Greedy
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC
set_option maxHeartbeats 2000000

theorem next_indices {n d : ℕ} (hn : 1≤n) (hd : d∣n) (hp : d+1∣n-1) :
    d∣n+d ∧ d+1∣n+d := by
  refine ⟨dvd_add hd dvd_rfl,?_⟩
  have := dvd_add hp (dvd_refl (d+1))
  rwa [show n-1+(d+1)=n+d by omega] at this

theorem forward_factors {n d : ℕ} (hn : Bad n) (hd : 2≤d)
    (ha : d∣n) (hb : d+1∣n-1) :
    let X := a d
    let P := a (d+1)
    let E := P-X
    ∃ s t r, 0<t ∧ s=t+r ∧ a (n+d)=a n+X*s ∧
      a (n+d)=a (n-1)+P*t ∧ E*t=X*r+1 := by
  intro X P E
  obtain ⟨hu,hv⟩ := next_indices hn.1.le ha hb
  have h₀ := hn.2.2.2.2
  have h₁ := increasing (show n<n+d by omega)
  have h₂ : X<P := increasing (by omega)
  have h₃ : 0<X := pos d (by omega)
  obtain ⟨s,hs⟩ := Nat.dvd_sub (term_dvd hu) (term_dvd ha)
  obtain ⟨t,ht⟩ := Nat.dvd_sub (term_dvd hv) (term_dvd hb)
  change a (n+d)-a n=X*s at hs
  change a (n+d)-a (n-1)=P*t at ht
  have h₄ : 0<t := Nat.pos_of_mul_pos_left (by omega : 0<P*t)
  have h₅ : P*t=X*t+E*t := by rw [←add_mul,show X+E=P from Nat.add_sub_of_le h₂.le]
  have h₆ : 0<E*t := Nat.mul_pos (Nat.sub_pos_of_lt h₂) h₄
  have h₇ : t≤s := Nat.le_of_mul_le_mul_left (by omega : X*t≤X*s) h₃
  refine ⟨s,t,s-t,h₄,by omega,by omega,by omega,?_⟩
  rw [Nat.mul_sub]
  omega

theorem forward_descent {n d : ℕ} (hn : Bad n) (hd : 25≤d)
    (hl : d+1<n) (hc : ¬(d+1).Prime) (ha : d∣n) (hb : d+1∣n-1) :
    let X := a d
    let P := a (d+1)
    let E := P-X
    (Earlier n ∧ a (n+d)=a n+X) ∨
      (∃ r s, 0<r ∧ E*s=P*r+1 ∧ a (n+d)=a n+X*s ∧
        X*(P+1)≤E*cost n d) := by
  intro X P E
  obtain ⟨s,t,r,ht,hs,hu,_,he⟩ := forward_factors hn (by omega) ha hb
  change E*t=X*r+1 at he
  have h₀ : X<P := increasing (by omega)
  have h₁ : X+E=P := Nat.add_sub_of_le h₀.le
  have h₂ : E*s=P*r+1 := by rw [hs,mul_add,he,←h₁,add_mul];omega
  rcases Nat.eq_zero_or_pos r with h|h
  · rw [h,mul_zero,zero_add] at he
    have h₃ : E=1 := Nat.eq_one_of_dvd_one ⟨t,he.symm⟩
    have h₄ : t=1 := by simpa [h₃] using he
    refine .inl ⟨⟨d+1,hl,by omega,hc,by omega,by omega,?_⟩,?_⟩
    · rw [Nat.add_sub_cancel]
      change P=X+1
      omega
    rw [hu,hs,h,h₄]
    simp [X]
  refine .inr ⟨r,s,h,h₂,hu,?_⟩
  have h₃ := cost_bound (by have := hn.1;omega : 2≤n) d
  change a (n+d)=a n+X*s at hu
  have h₄ := Nat.le_mul_of_pos_right P h
  calc
    _ ≤ X*(E*s) := Nat.mul_le_mul_left _ (by omega)
    _ = E*(X*s) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (by omega)

#print axioms forward_factors
#print axioms forward_descent
end A211384Greedy
