import A211384Track22FiniteEndThirdAll

/-!
# Relative growth under both deletions at a three-prime endpoint
-/
namespace A211384Rounding

variable {p q r x b c : Nat}

theorem end_relative_of_no_cost (hb : Q 2 (p*(q*x))≤b) (hn : ¬EndCost p q x (b*c)) :
    c*Q p x<Q p (q*x) := by
  apply Nat.lt_of_not_ge
  intro he
  apply hn
  have ha := Nat.mul_le_mul_right (a (p*(q*x))) hb
  rw [quot,←quot p (q*x)] at ha
  have hh := Nat.le_trans ha (Nat.mul_le_mul_left b (Nat.mul_le_mul_right (a (q*x)) he))
  have ht := Nat.mul_le_mul_right (a x) hh
  rw [Nat.mul_assoc b, Nat.mul_right_comm (c*_),
    Nat.mul_assoc c,quot,Nat.mul_assoc c,←Nat.mul_assoc b] at ht
  exact ht

theorem end_relative_local (h : Prior (2*(p*(q*x)))) (hp : IsPrime p)
    (hq : IsPrime q) (hl : p≠q) (hx : 0<x) (hb : Q 2 (p*(q*x))≤b)
    (hh : EndHigh x (p*(q*x)) (max p q) (b*c)) : c*Q p x<Q p (q*x) :=
  end_relative_of_no_cost hb (hh.reject h hp hq hl hx)

theorem end_relative (b c : Nat) :
    ∃ w, ∀ p q x, Prior (2*(p*(q*x))) → IsPrime p → IsPrime q → p≠q →
      0<x → w≤p*(q*x) → Q 2 (p*(q*x))≤b → c*Q p x<Q p (q*x) := by
  obtain ⟨w,hw⟩ := end_pair_all (b*c)
  refine ⟨w,?_⟩
  intro p q x h hp hq hl hx hn hb
  exact end_relative_of_no_cost hb fun he => Nat.not_lt_of_ge hn (hw p q x h hp hq hl hx he)

theorem end_relative_both (b c : Nat) :
    ∃ w, ∀ p q r x, Prior (2*(p*(q*(r*x)))) → IsPrime p → IsPrime q → IsPrime r →
      p≠q → p≠r → 0<x → w≤p*(q*(r*x)) → Q 2 (p*(q*(r*x)))≤b →
      c*Q p (r*x)<Q p (q*(r*x)) ∧ c*Q p (q*x)<Q p (q*(r*x)) := by
  obtain ⟨w,hw⟩ := end_relative b c
  refine ⟨w,?_⟩
  intro p q r x h hp hq hr hi hj hx hn hb
  have hv := Nat.lt_of_lt_of_le hr.large (Nat.le_mul_of_pos_right _ hx)
  have hu := Nat.lt_of_lt_of_le hq.large (Nat.le_mul_of_pos_right _ hx)
  refine ⟨hw p q (r*x) h hp hq hi (by omega) hn hb,?_⟩
  rw [Nat.mul_left_comm q r] at h hn hb ⊢
  exact hw p r (q*x) h hp hr hj (by omega) hn hb

theorem end_third_growth_of_gain (hp : IsPrime p) (hq : IsPrime q) (hr : IsPrime r)
    (hx : 0<x) (he : ∀ s, IsPrime s → s∣x → s=p ∨ s=q ∨ s=r)
    (hm : a (p*(q*(r*x)))=modulus (p*(q*(r*x))))
    (hg : c*Q p (r*x)<Q p (q*(r*x))) : c<Q p (q*x) := by
  have hf := fo_two_upper hp hq hr hx he (b:=1) (by rw [Nat.one_mul,hm])
  rw [Nat.one_mul,Nat.mul_comm (Q p (r*x))] at hf
  exact Nat.lt_of_mul_lt_mul_right (Nat.lt_of_lt_of_le hg hf)

end A211384Rounding
#print axioms A211384Rounding.end_relative_of_no_cost
#print axioms A211384Rounding.end_relative_local
#print axioms A211384Rounding.end_relative
#print axioms A211384Rounding.end_relative_both
#print axioms A211384Rounding.end_third_growth_of_gain
