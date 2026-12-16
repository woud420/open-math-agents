import A211384ShortSquareDivisor

/-!
# Quadratic descent tests with no cutoff on any prime divisor
-/
namespace A211384Short
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
set_option maxHeartbeats 5000000
set_option maxRecDepth 48000

variable {m n h b N : ℕ}

theorem every_modulus (hp : h.Prime) (hd : 7 ≤ h*m) (hv : mult 2 (h*m)=2)
    (ha : a (h*m)=M (h*m) ∨ a (h*m)=2*M (h*m)) (he : ¬Earlier (2*(h*m))) :
    h^2*a m<M (h*m) := by
  have hm := Nat.pos_of_mul_pos_left (by omega : 0<h*m)
  have hs := Nat.mul_lt_mul_of_pos_right (every_prime hp hd hv he) (pos m hm)
  rw [←mult_eq,mul_assoc] at hs
  rcases ha with ha|ha <;> omega

theorem every_cut (hc : Cut h 2 m 2 2 b) (hp : h.Prime)
    (hd : 7 ≤ h*m) (hb : 0<b) (hb' : b ≤ h^2)
    (hv : mult 2 (h*m)=2) (ha : a (h*m)=M (h*m) ∨ a (h*m)=2*M (h*m)) :
    Earlier (2*(h*m)) := by
  by_contra he
  have hm := Nat.pos_of_mul_pos_left (by omega : 0<h*m)
  have hs := every_modulus hp hd hv ha he
  have ht : M (h*m) ∣ a m*b := by
    rcases ha with ha|ha
    · exact (hc.weaken hp (by decide) (by decide : 2*1 ∣ 2*2)).bound hp hm (by omega)
        (by decide) hb (by simpa using ha) hv
    exact hc.bound hp hm (by omega) (by decide) hb ha hv
  have hx := Nat.le_of_dvd (Nat.mul_pos (pos m hm) hb) ht
  rw [mul_comm (a m) b] at hx
  exact hs.not_ge (hx.trans (Nat.mul_le_mul_right _ hb'))

theorem all_factors (hn : 8≤n) (hv : mult 2 n=2) (hw : 2 < mult 2 (n-1))
    (he : ¬Earlier (2*n)) :
    ∀ p ∈ n.primeFactors, 2*p^2 < mult p (n/p) ∧ p^2*a (n/p)<M n ∧
      ∀ b, 0<b → b≤p^2 → ¬ Cut p 2 (n/p) 2 2 b := by
  intro p hp
  obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hp
  have hl := Nat.mul_div_cancel' hd
  have ha := (drop_two hn hv hw).2.1
  have he' : ¬Earlier (2*(p*(n/p))) := by rwa [hl]
  have hv' : mult 2 (p*(n/p))=2 := by rwa [hl]
  have ha' : a (p*(n/p))=M (p*(n/p)) ∨ a (p*(n/p))=2*M (p*(n/p)) := by rwa [hl]
  refine ⟨every_prime hp (by omega) hv' he',?_,fun b hb hb' hc => ?_⟩
  · have := every_modulus hp (by omega) hv' ha' he'
    rwa [hl] at this
  exact he' (every_cut hc hp (by omega) hb hb' hv' ha')

theorem every_entry (hn : 8≤n) (hv : mult 2 n=2) (he : ¬Earlier (2*n)) :
    ∃ j, 2500000<j ∧ j≤n ∧ 2 < mult 2 (j-1) ∧
      (∀ t, j≤t → t≤n → mult 2 t=2 ∧ 3∣a t ∧ ¬t.Prime) ∧
      (∀ p ∈ j.primeFactors, 2*p^2 < mult p (j/p) ∧ p^2*a (j/p)<M j ∧
        ∀ b, 0<b → b≤p^2 → ¬ Cut p 2 (j/p) 2 2 b) := by
  obtain ⟨j,hj,hu,hw,h⟩ := entry hn hv
  have hv' := (h j le_rfl hu).1
  have he' : ¬Earlier (2*j) := fun ⟨i,hi,hb⟩ => he ⟨i,by omega,hb⟩
  exact ⟨j,low_double (by omega) hv',hu,hw,h,all_factors hj hv' hw he'⟩

end A211384Short
#print axioms A211384Short.every_modulus
#print axioms A211384Short.every_cut
#print axioms A211384Short.all_factors
#print axioms A211384Short.every_entry
