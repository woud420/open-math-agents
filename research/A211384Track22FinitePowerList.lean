import A211384Track22FinitePowerCollision

/-!
# Summing the prime exponents in decreasing order

If three primes occur then every second exponent drops by a
factor of at least two. Summing in pairs gives a strict bound
by four times the leading exponent.
-/

namespace A211384Rounding.PowerLoss.ExactFactors

variable {n p q t r s e f g y u v i j k l : ℕ} {L : List ℕ}

def weight (r p : ℕ) : ℕ := Nat.log r (a p)

theorem weight_eq (hr : r.Prime) (hs : a n = r^s) (hd : p ∣ n) :
    a p = r^(weight r p) := by
  have ha := divides hd
  rw [hs] at ha
  obtain ⟨e,_,he⟩ := (Nat.dvd_prime_pow hr).mp ha
  rw [weight,he,Nat.log_pow hr.one_lt]

theorem weight_pos (hr : r.Prime) (hs : a n = r^s) (hp : p.Prime) (hd : p ∣ n) :
    0 < weight r p := by
  have ha := weight_eq hr hs hd
  have hb := above hp.one_lt
  by_contra! hl
  rw [show weight r p = 0 by omega,pow_zero] at ha
  have := hp.one_lt
  omega

theorem weight_sum (h : ExactFactors n) (hr : r.Prime) (hs : a n = r^s)
    (hd : L.prod ∣ n) : a L.prod = r^(L.map (weight r)).sum := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    rw [List.prod_cons] at hd ⊢
    rw [h.mul p _ hd,weight_eq hr hs (Nat.dvd_trans (Nat.dvd_mul_right ..) hd),
      ih (Nat.dvd_trans (Nat.dvd_mul_left ..) hd),List.map_cons,List.sum_cons,pow_add]

def Desc (L : List ℕ) : Prop :=
  (∀ x ∈ L, x.Prime) ∧ L.Pairwise (fun x y => y ≤ x)

theorem Desc.tail (hl : Desc (t::L)) : Desc L :=
  ⟨(List.forall_mem_cons.mp hl.1).2,hl.2.of_cons⟩

theorem Desc.head (hl : Desc (t::L)) : t.Prime :=
  hl.1 _ List.mem_cons_self

theorem Desc.next (hl : Desc (t::q::L)) : q ≤ t :=
  (List.pairwise_cons.mp hl.2).1 _ List.mem_cons_self

theorem Desc.of_factors (n : ℕ) : Desc n.primeFactorsList.reverse := by
  refine ⟨fun p hp => Nat.prime_of_mem_primeFactorsList (List.mem_reverse.mp hp),?_⟩
  rw [List.pairwise_reverse]
  exact (Nat.primeFactorsList_sorted n).pairwise

theorem weight_bound (h : ExactFactors n) (hn : ¬Earlier n)
    (hr : r.Prime) (hs : a n = r^s) (hl : Desc L) (hd : L.prod ∣ n)
    (hb : ∀ p ∈ L, weight r p ≤ e) (he : 0 < e) :
    (L.map (weight r)).sum < 4*e := by
  induction L using List.twoStepInduction generalizing e with
  | nil => simp;omega
  | singleton p =>
    have hh := hb p List.mem_cons_self
    simp only [List.map_singleton,List.sum_singleton]
    omega
  | cons_cons t q L ih _ =>
    have h₁ := hb t List.mem_cons_self
    have h₂ := hb q (by simp)
    simp only [List.map_cons,List.sum_cons]
    cases L with
    | nil => simp;omega
    | cons p l =>
      have hv : p*q*t ∣ n := by
        apply Nat.dvd_trans _ hd
        simp only [List.prod_cons]
        rw [Nat.mul_comm (p*q),Nat.mul_comm p q,← Nat.mul_assoc q p,← Nat.mul_assoc t (q*p)]
        exact Nat.dvd_mul_right ..
      have dp := Nat.dvd_trans (Nat.dvd_trans (Nat.dvd_mul_right ..) (Nat.dvd_mul_right ..)) hv
      have dq := Nat.dvd_trans (Nat.dvd_trans (Nat.dvd_mul_left ..) (Nat.dvd_mul_right ..)) hv
      have dt := Nat.dvd_trans (Nat.dvd_mul_left ..) hv
      have h₃ := h.triple hn hl.tail.tail.head hl.tail.head hl.head hl.tail.next hl.next hv
        hr.one_lt hs (weight_eq hr hs dp) (weight_eq hr hs dq) (weight_eq hr hs dt)
      have hv' : (p::l).prod ∣ n := by
        rw [List.prod_cons,List.prod_cons] at hd
        exact Nat.dvd_trans (Nat.dvd_trans (Nat.dvd_mul_left ..) (Nat.dvd_mul_left ..)) hd
      have h₄ := ih hl.tail.tail hv' (e:=weight r p) (by
        intro x hx
        have hx' : x ≤ p := by
          rcases List.mem_cons.mp hx with he'|hs'
          · exact he'.le
          exact (List.pairwise_cons.mp hl.tail.tail.2).1 x hs'
        have hd' := Nat.dvd_trans (List.dvd_prod hx) hv'
        have hlt := term_mono hx'
        rw [weight_eq hr hs hd',weight_eq hr hs dp] at hlt
        exact (Nat.pow_le_pow_iff_right hr.one_lt).mp hlt)
        (weight_pos hr hs hl.tail.tail.head dp)
      omega

end A211384Rounding.PowerLoss.ExactFactors

#print axioms A211384Rounding.PowerLoss.ExactFactors.weight_sum
#print axioms A211384Rounding.PowerLoss.ExactFactors.weight_bound
