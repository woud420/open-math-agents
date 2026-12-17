import A211384Reflect19Alternatives
import A211384GlobalPlateau

/-!
# A long prime-free progression forced by a tight prime-power term

Unless n is a prime square, take its two least prime factors p < q.
If y = n/(pq), the interval ((q-1)y,qy) contains no prime congruent
to 1 modulo p-1. In terms of X=qy, the length y satisfies y^37 ≥ X^36
and the modulus satisfies (p-1)^37 < X.
-/

namespace A211384Reflect19
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
set_option maxHeartbeats 2500000

variable {n p q x b m X Y Z U G K T : ℕ}

variable {r E : ℕ}

private theorem factors {L : List ℕ} (h : ∀ i∈L,q ≤ i) : q^L.length ≤ L.prod := by
  induction L with
  | nil => simp
  | cons i L ih =>
    rw [List.length_cons,pow_succ',List.prod_cons]
    exact Nat.mul_le_mul (h i List.mem_cons_self) (ih (List.forall_mem_of_forall_mem_cons h))

theorem power_progression (h : Tight n) (he : ¬Earlier n)
    (hr : r.Prime) (hs : a n=r^E) :
    (∃ p, p.Prime ∧ n=p^2 ∧ a n=(a p)^2) ∨
      (38 ≤ n.primeFactors.card ∧ ∃ p q y, p.Prime ∧ q.Prime ∧ p<q ∧ n=p*(q*y) ∧
       (p-1)^37 < q*y ∧ (q*y)^36 ≤ y^37 ∧
       ∀ i, (q-1)*y < i → i < q*y → p-1∣i-1 → ¬ i.Prime) := by
  obtain hx|hx := power_alternatives h he hr hs
  · exact Or.inl hx
  refine .inr ⟨hx,?_⟩
  have hl : 38 ≤ n.primeFactorsList.length := hx.trans (List.toFinset_card_le _)
  have hn : n≠0 := by have := h.bad.1;omega
  have hv := Nat.prod_primeFactorsList hn
  have ho := (Nat.primeFactorsList_sorted n).pairwise
  cases hm : n.primeFactorsList with
  | nil => simp [hm] at hl
  | cons p L =>
    cases L with
    | nil => simp [hm] at hl
    | cons q L =>
      rw [hm,List.length_cons,List.length_cons] at hl
      rw [hm,List.prod_cons,List.prod_cons] at hv
      rw [hm,List.pairwise_cons,List.pairwise_cons] at ho
      have hp := Nat.prime_of_mem_primeFactorsList (show p∈n.primeFactorsList by simp [hm])
      have hq := Nat.prime_of_mem_primeFactorsList (show q∈n.primeFactorsList by simp [hm])
      have hd : p*q∣n := by rw [←hv,←mul_assoc];exact dvd_mul_right ..
      have hc : 3≤n.primeFactorsList.length := by rw [hm,List.length_cons,List.length_cons];omega
      have h₀ := (relative_pair h he hc hr hs hq hp hd).1
      have h₁ := (ho.1 q List.mem_cons_self).lt_of_ne (fun hh => h₀ (by rw [hh]))
      have h₂ : q^36 ≤ L.prod :=
        (Nat.pow_le_pow_right hq.pos (by omega : 36≤L.length)).trans (factors ho.2.1)
      refine ⟨p,q,L.prod,hp,hq,h₁,hv.symm,?_,?_,?_⟩
      · have h₃ := Nat.pow_lt_pow_left (show p-1<q by omega) (by decide : 37≠0)
        rw [show q^37=q*q^36 by rw [←pow_succ']] at h₃
        exact h₃.trans_le (Nat.mul_le_mul_left _ h₂)
      · rw [mul_pow,show L.prod^37=L.prod*L.prod^36 by rw [←pow_succ']]
        exact Nat.mul_le_mul_right _ h₂
      intro i hi hj hi' hi''
      exact he (A211384Global.prime_inside h hp hq h₁ (dvd_of_eq hv) hi hj hi'' hi').2

end A211384Reflect19
#print axioms A211384Reflect19.power_progression
