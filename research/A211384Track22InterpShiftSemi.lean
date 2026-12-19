import A211384Track22InterpShiftInduct

/-!
# Doubling growth excludes semiprimes and single prime powers at small multipliers
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

/-- A small multiplier at a semiprime forces a low local doubling quotient. -/
theorem Prior.shift_semi (h : Prior n) (hp : IsPrime p) (hq : IsPrime q)
    (hi : p*q=i) (hn : i<n) :
    Q 2 (i/2)≤4*multiplier i := by
  have hp' := hp.large
  have hq' := hq.large
  have h₀ := Nat.mul_le_mul hp' hq'
  have hm : modulus i≤4*a (i/2) := by
    by_cases he : p=2
    · subst p i
      have hh := semi_mod twoPrime hq
      rw [show a 2=3 by decide] at hh
      rw [show 2*q/2=q by omega]
      omega
    by_cases hf : q=2
    · subst q
      rw [Nat.mul_comm] at hi
      subst i
      have hh := semi_mod twoPrime hp
      rw [show a 2=3 by decide] at hh
      rw [show 2*p/2=p by omega]
      omega
    have ho := offset_not_even (odd_prime_not_even hp (by omega)) (odd_prime_not_even hq (by omega))
    have hh := offset_semi h hp hq (by omega : p*q=2*(i/2)+1) (by omega)
    rwa [show 2*(i/2)+1=i by omega] at hh
  have hh := Nat.mul_le_mul_left (multiplier i) hm
  rw [multiplier_eq (by omega),Nat.mul_left_comm,←Nat.mul_assoc] at hh
  apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<i/2))
  rw [quot]
  exact Nat.le_trans (term_mono (by omega)) hh

theorem shift_single (hp : IsPrime p) (hx : 0<x) (hc : cover p p x) (hi : p*x=i) :
    Q 2 (i/2)≤multiplier i := by
  have hp' := hp.large
  have h₀ := Nat.mul_le_mul_right x hp'
  have hm : modulus i=a x := by
    rw [←hi,←pitch hp.large hx,modulus_repeated hp hx hc,Nat.one_mul]
  have ht := multiplier_eq (by omega : 0<i)
  rw [hm] at ht
  apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<i/2))
  rw [quot]
  exact Nat.le_trans (term_mono (by omega : 2*(i/2)≤i))
    (Nat.le_trans (Nat.le_of_eq ht.symm) (Nat.mul_le_mul_left _ (term_mono (by omega))))

def ShiftTriple (i : Nat) : Prop :=
  ∃ p q x, IsPrime p ∧ IsPrime q ∧ p<q ∧ 1<x ∧ i=p*(q*x)

theorem Prior.shift_triple (h : Prior n) (hi : 1<i) (hn : i<n)
    (hh : 4*multiplier i<Q 2 (i/2)) : ShiftTriple i := by
  rcases one_or_two hi with ⟨p,x,hp,hx,he,hc⟩ | ⟨p,q,x,hp,hq,hl,hx,he⟩
  · have := shift_single hp hx hc he.symm
    omega
  by_cases hu : x=1
  · rw [hu,Nat.mul_one] at he
    have := h.shift_semi hp hq he.symm hn
    omega
  exact ⟨p,q,x,hp,hq,hl,by omega,he⟩

end A211384Rounding
#print axioms A211384Rounding.Prior.shift_semi
#print axioms A211384Rounding.shift_single
#print axioms A211384Rounding.Prior.shift_triple
