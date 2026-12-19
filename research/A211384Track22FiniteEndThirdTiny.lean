import A211384Track22FiniteEndThirdRepeat
import A211384Track22SevenSmall

/-!
# Exact ratios and missing prime powers for the smallest even triples
-/
namespace A211384Rounding

variable {q s t b : Nat}

theorem Widest.end_small_power (hw : Widest 2 q (2*(s*t))) (h : Peak 2 q (2*(s*t)))
    (hs : IsPrime s) (ht : IsPrime t) (hi : 2<s) (hl : s<q)
    (hj : JumpThree 2 q (2*(s*t))) (hd : a (2*(s*2))∣Nat.lcm b (Nat.lcm (a (2*s)) (a 4))) :
    ¬b∣a (2*(2*t)) ∧ ¬b∣a (2*(s*t)) := by
  have he := (hw.end_repeat h twoPrime hs ht hi hl hj).2.2.2
  have hh : ¬b∣L 2 s (2*t) := by
    intro hb
    apply he
    apply Nat.dvd_trans hd
    apply Nat.lcm_dvd hb
    unfold L
    rw [Nat.mul_left_comm s 2,←Nat.mul_assoc 2 s,←Nat.mul_assoc 2 2]
    exact Nat.lcm_dvd (Nat.dvd_trans (divides (Nat.dvd_mul_right ..)) (Nat.dvd_lcm_right ..))
      (Nat.dvd_trans (divides (Nat.dvd_mul_right ..)) (Nat.dvd_lcm_left ..))
  rw [Nat.mul_left_comm 2 s]
  exact ⟨fun hv => hh (Nat.dvd_trans hv (Nat.dvd_lcm_left ..)),
    fun hv => hh (Nat.dvd_trans hv (Nat.dvd_lcm_right ..))⟩

theorem Widest.end_six (hw : Widest 2 q (2*(3*t))) (h : Peak 2 q (2*(3*t)))
    (ht : IsPrime t) (hl : 3<q) (hj : JumpThree 2 q (2*(3*t))) :
    G 2 3 (2*t)=1 ∧ H 2 3 (2*t)=2 ∧ Q 2 (2*(3*t))=2*Q 2 (2*t) ∧
      ¬8∣a (2*(2*t)) ∧ ¬8∣a (2*(3*t)) := by
  have hs : IsPrime 3 := threePrime
  obtain ⟨ha,hd,he,_⟩ := hw.end_repeat h twoPrime hs ht (by decide) hl hj
  rw [show multiplier (2*(3*2))=2 by decide +kernel] at hd
  have hh := Nat.le_of_dvd (by decide : 0<2) hd
  have ht' := ht.large
  have hg : 0<G 2 3 (2*t) := Nat.gcd_pos_of_pos_left _ (q_pos (by decide) (by omega))
  rw [show G 2 3 (2*t)=1 by omega,show H 2 3 (2*t)=2 by omega,Nat.one_mul] at he
  exact ⟨by omega,by omega,he,hw.end_small_power h hs ht (by decide) hl hj (by decide +kernel)⟩

theorem Widest.end_ten (hw : Widest 2 q (2*(5*t))) (h : Peak 2 q (2*(5*t)))
    (ht : IsPrime t) (hl : 5<q) (hj : JumpThree 2 q (2*(5*t))) :
    G 2 5 (2*t)≤2 ∧ H 2 5 (2*t)=3 ∧ G 2 5 (2*t)*Q 2 (2*(5*t))=3*Q 2 (2*t) ∧
      ¬9∣a (2*(2*t)) ∧ ¬9∣a (2*(5*t)) := by
  have hs : IsPrime 5 := fivePrime
  obtain ⟨ha,hd,he,_⟩ := hw.end_repeat h twoPrime hs ht (by decide) hl hj
  rw [show multiplier (2*(5*2))=3 by decide +kernel] at hd
  have ht' := ht.large
  have hg : 0<G 2 5 (2*t) := Nat.gcd_pos_of_pos_left _ (q_pos (by decide) (by omega))
  have hh := threePrime.factors _ hd |>.resolve_left (by omega)
  rw [hh] at he
  exact ⟨by omega,hh,he,hw.end_small_power h hs ht (by decide) hl hj (by decide +kernel)⟩

theorem Widest.end_fourteen (hw : Widest 2 q (2*(7*t))) (h : Peak 2 q (2*(7*t)))
    (ht : IsPrime t) (hl : 7<q) (hj : JumpThree 2 q (2*(7*t))) :
    G 2 7 (2*t)<H 2 7 (2*t) ∧ H 2 7 (2*t)∣4 ∧
      G 2 7 (2*t)*Q 2 (2*(7*t))=H 2 7 (2*t)*Q 2 (2*t) ∧
      ¬8∣a (2*(2*t)) ∧ ¬8∣a (2*(7*t)) := by
  have hs : IsPrime 7 := sevenPrime
  obtain ⟨ha,hd,he,_⟩ := hw.end_repeat h twoPrime hs ht (by decide) hl hj
  rw [show multiplier (2*(7*2))=4 by decide +kernel] at hd
  exact ⟨ha,hd,he,hw.end_small_power h hs ht (by decide) hl hj (by decide +kernel)⟩

end A211384Rounding
#print axioms A211384Rounding.Widest.end_small_power
#print axioms A211384Rounding.Widest.end_six
#print axioms A211384Rounding.Widest.end_ten
#print axioms A211384Rounding.Widest.end_fourteen
