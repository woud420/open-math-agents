import A211384ScaleRough

/-!
# Counting all prime factors of a tight index

The large factors are separated on the logarithmic scale. Every 278
successive transitions square the lower bound on the prime. For large n the
separation holds at every prime divisor by Tight.rough.
-/

namespace A211384Greedy
open Filter OMA.S_oeis_a211384 A211384ABC
set_option maxHeartbeats 1800000
set_option exponentiation.threshold 450

private theorem iterate {l : List ℕ}
    (hs : l.Pairwise (fun p q => p^401 < q^400))
    {i j : ℕ} (hj : i+j < l.length) :
    l[i]'(by omega) ^ (401^j) ≤ l[i+j] ^ (400^j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h := List.pairwise_iff_getElem.mp hs (i+j) (i+j.succ)
      (by omega) hj (by omega)
    rw [pow_succ 401,pow_mul,pow_succ' 400,pow_mul]
    apply (Nat.pow_le_pow_left (ih (by omega)) 401).trans
    rw [←pow_mul,mul_comm (400^j),pow_mul]
    exact Nat.pow_le_pow_left h.le _

private theorem squaring {l : List ℕ}
    (hs : l.Pairwise (fun p q => p^401 < q^400)) {i : ℕ}
    (hi : i+278 < l.length) (h₀ : 2 ≤ l[i]'(by omega)) :
    l[i]'(by omega)^2 ≤ l[i+278] := by
  have h : 2*400^278 ≤ (401:ℕ)^278 := by decide +kernel
  apply (Nat.pow_le_pow_iff_left (by decide : (400:ℕ)^278≠0)).mp
  rw [←pow_mul]
  exact (Nat.pow_le_pow_right (by omega) h).trans (iterate hs hi)

private theorem double_exp {l : List ℕ}
    (hs : l.Pairwise (fun p q => p^401 < q^400)) (hp : ∀ p ∈ l, 2 ≤ p)
    (t : ℕ) (ht : 278*t < l.length) :
    2^(2^t) ≤ l[278*t] := by
  induction t with
  | zero => simpa using hp _ (List.getElem_mem ht)
  | succ t ih =>
    have hl : 278*t+278 < l.length := by omega
    rw [pow_succ,pow_mul]
    simpa only [Nat.mul_succ] using (Nat.pow_le_pow_left (ih (by omega)) 2).trans
      (squaring hs hl (hp _ (List.getElem_mem (by omega))))

private theorem large_count {n : ℕ} {l : List ℕ}
    (hs : l.Pairwise (fun p q => p^401 < q^400))
    (hp : ∀ p ∈ l, 2 ≤ p ∧ p ≤ n) :
    l.length ≤ 278*(Nat.log 2 (Nat.log 2 n)+1) := by
  by_contra! h
  let t := Nat.log 2 (Nat.log 2 n)+1
  have h₀ : 278*t < l.length := h
  have h₁ := (double_exp hs (fun p hx => (hp p hx).1) t h₀).trans
    (hp _ (List.getElem_mem h₀)).2
  have h₂ := Nat.le_log_of_pow_le (by decide : 1<2) h₁
  have h₃ := Nat.le_log_of_pow_le (by decide : 1<2) h₂
  unfold t at h₃
  omega

private theorem list_order {n : ℕ} {l : List ℕ}
    (hs : ∀ {p b : ℕ}, p.Prime → p*b ∣ n →
      min p b ^ 401 < max p b ^ 400)
    (hl : l.Pairwise (· ≤ ·)) (hp : ∀ p ∈ l, p.Prime) (hd : l.prod ∣ n) :
    l.Pairwise (fun p q => p^401 < q^400) := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons p l ih =>
    rw [List.prod_cons] at hd
    have h₀ := hp p (by simp)
    obtain ⟨hr,hl⟩ := List.pairwise_cons.mp hl
    apply List.pairwise_cons.mpr
    refine ⟨?_,ih hl (fun q hq => hp q (by simp [hq])) ((dvd_mul_left ..).trans hd)⟩
    intro q hq
    have hh := hr q hq
    have h₂ := hs h₀ ((Nat.mul_dvd_mul_left p (List.dvd_prod hq)).trans hd)
    rwa [min_eq_left hh,max_eq_right hh] at h₂

/-- Counts prime factors including multiplicity, with no minimality assumption. -/
theorem Tight.count :
    ∀ᶠ n : ℕ in atTop, Tight n →
      n.primeFactorsList.length ≤ 278*(Nat.log 2 (Nat.log 2 n)+1) := by
  filter_upwards [Tight.uniform] with n hn h
  have hn₀ : n≠0 := by have := h.bad.1;omega
  have h₀ := list_order (n:=n) (l:=n.primeFactorsList) (fun hp hd => hn h _ _ hp hd)
    (Nat.primeFactorsList_sorted n).pairwise (fun _ hp => Nat.prime_of_mem_primeFactorsList hp)
    (dvd_of_eq (Nat.prod_primeFactorsList hn₀))
  apply large_count h₀
  intro p hp
  obtain ⟨hp',hd⟩ := (Nat.mem_primeFactorsList hn₀).mp hp
  exact ⟨hp'.two_le,Nat.le_of_dvd (by omega) hd⟩

end A211384Greedy
#print axioms A211384Greedy.Tight.count
