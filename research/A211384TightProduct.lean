import A211384Super

/-!
# A product bound using all primes in an interval

For n<t≤v prime, compare the multipliers at k(t−1) and kt relative
to t−1 and t. If the second one has not increased, the width is at
most that multiplier. It is a positive multiple of a(k), so the
product bound holds at t. Otherwise charge the width at least a(n).
-/

namespace A211384Product
open Finset SuperGrowth OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
set_option maxHeartbeats 1500000

variable {u v k t : ℕ}

theorem step (hk : 0<k) (ht : t.Prime) (ht₃ : 3≤t) :
    a k*a t ≤ a (k*t) ∨ a (k*(t-1))+a t ≤ a (k*t) := by
  have hw := increasing (Nat.mul_lt_mul_of_pos_left (by omega : t-1<t) hk)
  have hd : a k ∣ a (k*t)-a (k*(t-1)) :=
    Nat.dvd_sub (term_dvd (dvd_mul_right k t)) (term_dvd (dvd_mul_right k (t-1)))
  have hm := Nat.le_of_dvd (Nat.sub_pos_of_lt hw) hd
  have h₁ := mul_Q k (t-1)
  have h₂ := mul_Q k t
  have he := OMA.A211384.prime_increment t ht₃ ht
  rcases le_or_gt (Q k t) (Q k (t-1)) with h|h
  · left
    rw [←h₂]
    apply Nat.mul_le_mul_right
    have hq := Nat.mul_le_mul_right (a (t-1)) h
    rw [he,mul_add,mul_one] at h₂
    omega
  right
  have hq := Nat.mul_le_mul_right (a t) h
  simp only [Nat.succ_mul,he,mul_add,mul_one] at hq
  rw [he,mul_add,mul_one] at h₂
  omega

theorem sum_cost (hk : 0<k) (hu : 2≤u) (huv : u≤v) {S : Finset ℕ}
    (hS : ∀ t∈S, t.Prime ∧ u<t ∧ t≤v) :
    a k*(a u+1) ≤ a (k*v) ∨ a (k*u)+∑ t∈S, a t ≤ a (k*v) := by
  by_cases h : a k*(a u+1) ≤ a (k*v)
  · exact Or.inl h
  right
  suffices ∀ r : ℕ, u≤r → (∀ t∈S, t≤r) → a (k*u)+∑ t∈S, a t ≤ a (k*r) from
    this v huv (fun t ht => (hS _ ht).2.2)
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro r hr hr'
    rcases S.eq_empty_or_nonempty with he|he
    · rw [he,sum_empty,add_zero]
      exact increasing.monotone (Nat.mul_le_mul_left _ hr)
    let t := S.max' he
    have ht : t ∈ S := max'_mem S he
    obtain ⟨hpr,ht₀,ht₁⟩ := hS t ht
    have h₂ := ih (S.erase t) (erase_ssubset ht)
      (fun i hi => hS i (mem_erase.mp hi).2) (t-1) (by omega) (by
        intro i hi
        obtain ⟨hne,hi⟩ := mem_erase.mp hi
        have hh := le_max' S i hi
        change i≤t at hh
        omega)
    have h₃ := (step hk hpr (by omega)).resolve_left fun hh => h
      ((Nat.mul_le_mul_left (a k) (increasing ht₀)).trans
        (hh.trans (increasing.monotone (Nat.mul_le_mul_left k ht₁))))
    rw [←sum_erase_add _ _ ht,←add_assoc]
    exact (Nat.add_le_add_right h₂ _).trans (h₃.trans
      (increasing.monotone (Nat.mul_le_mul_left _ (hr' t ht))))

theorem bound (hk : 0<k) (hu : 2≤u) (huv : u≤v) {S : Finset ℕ}
    (hS : ∀ t∈S, t.Prime ∧ u<t ∧ t≤v) :
    min (a k) (#S+k) * a u ≤ a (k*v) := by
  rcases sum_cost hk hu huv hS with h|h
  · exact (Nat.mul_le_mul (min_le_left ..) (Nat.le_succ _)).trans h
  have he : #S*a u ≤ ∑ t∈S, a t := by
    rw [←smul_eq_mul,←sum_const]
    exact sum_le_sum fun t ht => (increasing (hS _ ht).2.1).le
  have hm (j : ℕ) : j*a u ≤ a (j*u) := by
    induction j with
    | zero => simp
    | succ j ih =>
      have h₁ := increasing (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self j)
        (by omega : 0<u))
      obtain ⟨r,hr⟩ := term_dvd (dvd_mul_left u (j+1))
      rw [hr,mul_comm (a u)] at h₁ ⊢
      exact Nat.mul_le_mul_right _ (Nat.lt_of_mul_lt_mul_right (ih.trans_lt h₁))
  apply le_trans (Nat.mul_le_mul_right _ (min_le_right ..))
  rw [add_mul,add_comm]
  exact (Nat.add_le_add (hm _) he).trans h

end A211384Product

#print axioms A211384Product.bound
