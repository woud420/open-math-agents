import A211384Track22FinitePowerBudget

/-!
# Excluding exact products of three or more primes

There is no least counterexample in this branch. The only
remaining composite possibility under exact products and a
prime-power term is a square of a prime.
-/

namespace A211384Rounding.PowerLoss.ExactFactors

variable {n p q t r s e f g b k v : ℕ} {L : List ℕ}

theorem no_three (h : ExactFactors n) (hn : ¬Earlier n)
    (hr : r.Prime) (hs : a n = r^s)
    (hl : Desc (t::q::p::L)) (hd : (t::q::p::L).prod = n) : False := by
  have hd' := dvd_of_eq hd
  have ht := hl.head
  have ht' := Nat.dvd_trans (List.dvd_prod (List.mem_cons_self (a:=t) (l:=q::p::L))) hd'
  have ht₀ := weight_pos hr hs ht ht'
  have ht₁ := weight_eq hr hs ht'
  have ht₂ := h.exponent_dvd ht ht' hr.one_lt hs ht₁
  have ht₃ : t < n := by
    have hv : t*q ∣ n := by
      apply Nat.dvd_trans _ hd'
      rw [List.prod_cons,List.prod_cons,← Nat.mul_assoc]
      exact Nat.dvd_mul_right ..
    have h₁ := Nat.le_of_dvd h.pos hv
    have h₂ := Nat.mul_lt_mul_of_pos_left hl.tail.head.one_lt ht.pos
    rw [Nat.mul_one] at h₂
    omega
  have ht₄ := strict_index ht₃
  rw [ht₁,hs] at ht₄
  have ht₅ := (Nat.pow_lt_pow_iff_right hr.one_lt).mp ht₄
  have ha := h.weight_sum hr hs hd'
  rw [hd,hs] at ha
  have he := (Nat.pow_right_inj hr.one_lt).mp ha.symm
  have hb := h.weight_bound hn hr hs hl hd' (e:=weight r t) (by
    intro x hx
    have hx' := Nat.dvd_trans (List.dvd_prod hx) hd'
    have hxt : x ≤ t := by
      rcases List.mem_cons.mp hx with he'|he'
      · exact he'.le
      exact (List.pairwise_cons.mp hl.2).1 x he'
    have hc := term_mono hxt
    rw [weight_eq hr hs hx',ht₁] at hc
    exact (Nat.pow_le_pow_iff_right hr.one_lt).mp hc) ht₀
  rw [he] at hb
  rw [List.map_cons,List.sum_cons] at he
  refine sum_contradiction ht₀ he ?_ ht₂ ht₅ hb
  intro f hf
  obtain ⟨x,hx,hf⟩ := List.mem_map.mp hf
  subst f
  have hx' := List.mem_cons_of_mem t hx
  have hp := hl.1 x hx'
  have hv := Nat.dvd_trans (List.dvd_prod hx') hd'
  have hv' := weight_eq hr hs hv
  have hxt : x*t ∣ n := by
    apply Nat.dvd_trans _ hd'
    rw [List.prod_cons,Nat.mul_comm x]
    exact Nat.mul_dvd_mul_left _ (List.dvd_prod hx)
  have hxt' : x*t < n := by
    have hlt : x < (q::p::L).prod := by
      rw [List.prod_cons]
      have hh : 1 < (p::L).prod := lt_of_lt_of_le hl.tail.tail.head.one_lt
        (Nat.le_of_dvd (List.prod_pos (fun i hi => (hl.tail.tail.1 i hi).pos))
          (List.dvd_prod List.mem_cons_self))
      have hxq : x ≤ q := by
        rcases List.mem_cons.mp hx with h'|h'
        · exact h'.le
        exact (List.pairwise_cons.mp hl.tail.2).1 _ h'
      have := Nat.mul_lt_mul_of_pos_left hh hl.tail.head.pos
      rw [Nat.mul_one] at this
      omega
    rw [← hd,List.prod_cons,Nat.mul_comm x]
    exact Nat.mul_lt_mul_of_pos_left hlt ht.pos
  exact ⟨h.exponent_dvd hp hv hr.one_lt hs hv',
    h.pair_incomparable hn hp ht ((List.pairwise_cons.mp hl.2).1 x hx) hxt hxt' hv' ht₁⟩

theorem classification (h : ExactFactors n) (hn : ¬Earlier n)
    (hr : r.Prime) (hs : a n = r^s) (hl : 1 < n) (hc : ¬n.Prime) :
    ∃ p, p.Prime ∧ n = p^2 ∧ a n = a p^2 := by
  have hd : n.primeFactorsList.reverse.prod = n := by
    rw [List.prod_reverse,Nat.prod_primeFactorsList h.pos.ne']
  have hf := Desc.of_factors n
  cases hm : n.primeFactorsList.reverse with
  | nil => rw [hm,List.prod_nil] at hd;omega
  | cons t L =>
    rw [hm] at hd hf
    cases L with
    | nil =>
      rw [List.prod_singleton] at hd
      exact False.elim (hc (hd ▸ hf.head))
    | cons q L =>
      cases L with
      | nil =>
        have ht := hf.head
        have hq := hf.tail.head
        have hqt := hf.next
        rw [List.prod_cons,List.prod_singleton] at hd
        have ht' : t ∣ n := ⟨q,hd.symm⟩
        have hb := h.align t ht ht'
        rw [← hd] at hb
        have h₁ := Nat.dvd_sub hb (Nat.dvd_mul_right (t-1) q)
        have h₂ := Nat.le_mul_of_pos_left q ht.pos
        rw [Nat.sub_mul,Nat.one_mul,show t*q-1-(t*q-q) = q-1 by
          have := hq.one_lt
          omega] at h₁
        have h₃ := Nat.le_of_dvd (by have := hq.one_lt;omega : 0 < q-1) h₁
        have heq : t = q := by have := hq.one_lt; omega
        subst q
        exact ⟨t,ht,by rw [sq,hd],by rw [← hd,h.mul _ _ (dvd_of_eq hd),sq]⟩
      | cons p L => exact (h.no_three hn hr hs hf hd).elim

end A211384Rounding.PowerLoss.ExactFactors

#print axioms A211384Rounding.PowerLoss.ExactFactors.no_three
#print axioms A211384Rounding.PowerLoss.ExactFactors.classification
