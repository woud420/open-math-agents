import A211384Track22JointTailTripleAll

/-!
# Separation at scale five on either side of a large common factor
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

variable {s : Nat}

theorem Prior.tail_five_primes (h : Prior n)
    (hd : 1<d) (hg : b^4<Q 2 d) (hb : 3≤b)
    (hy : IsPrime y) (hs : 12*d≤x) (hl : 2*x<y) (ht : ¬3∣y)
    (hc : Q 2 x≤b) (hh : Q 2 y≤b) (hc' : Q 2 (5*x)≤b) (hh' : Q 2 (5*y)≤b)
    (hn : 2*(5*y)<n) : 5*x<2*y := by
  have ha := tail_predecessor (by omega) hh (by have := prime_ratio hy (by omega);omega)
  have ha' := tail_predecessor (by omega) hh' (h.joint_semi fivePrime hy (by omega))
  have he := Nat.mul_le_mul_left b (by omega : 2≤b)
  rw [Nat.mul_comm b 2] at he
  have hv := Nat.mul_le_mul he he
  rw [←Nat.pow_two (b*b),←Nat.pow_two b,←Nat.pow_mul] at hv
  exact h.tail_space ht hl hn (by omega : Q 2 x≤2*b) (by omega) ha ha' hd hs (Nat.lt_of_le_of_lt hv hg)

theorem Prior.tail_five_ratio (h : Prior (2*(5*(q*w)))) (hq : IsPrime q)
    (ht : ¬3∣q*w) (hc : JointLow b (5*(q*w))) (hd : 1<d) (hb : 3≤b)
    (hs : 400*d≤q) (hg : b^11<Q 2 d) (hu : IsPrime s) (hr : 7≤r) (hl : 2*r<s)
    (hrw : r∣q*w) (hsw : s∣q*w) (hh : q*w=r*(s*t)) (hv : 0<t) :
    5*r<2*s := by
  apply Nat.lt_of_not_ge
  intro he
  have h₁ := Nat.le_mul_of_pos_right s hv
  have h₂ := lt_index (by omega : 1<r) (by omega : 0<s*t)
  have h₃ := Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by omega : 0<b)
    (by decide : 4≤11)) hg
  by_cases hx : 12*d≤r
  · have hy : ¬3∣s := fun h => ht (Nat.dvd_trans h hsw)
    exact Nat.not_lt_of_le he (h.tail_five_primes hd h₃ hb hu hx hl hy
      (hc _ (by omega) (Nat.dvd_mul_left_of_dvd hrw _))
      (hc _ (by omega) (Nat.dvd_mul_left_of_dvd hsw _))
      (hc _ (by omega) (Nat.mul_dvd_mul_left _ hrw))
      (hc _ (by omega) (Nat.mul_dvd_mul_left _ hsw)) (by omega))
  have hr' : ¬q∣r := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  have hs' : ¬q∣s := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  have h₄ : q∣t := (hq.coprime_of_not_dvd hs').dvd_of_dvd_mul_left
    ((hq.coprime_of_not_dvd hr').dvd_of_dvd_mul_left ⟨w,hh.symm⟩)
  obtain ⟨u,hu'⟩ := h₄
  have h₅ : w=r*(s*u) := by
    apply Nat.mul_left_cancel (by omega : 0<q)
    rw [hh,hu']
    ac_rfl
  have h₆ := Nat.le_mul_of_pos_right s (Nat.pos_of_mul_pos_left (by omega : 0<q*u))
  have h₇ := lt_index (by omega : 1<r) (by omega : 0<s*u)
  have h₈ : s∣w := by rw [h₅];exact Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_right ..) _
  have h₉ : r∣w := ⟨_,h₅⟩
  obtain ⟨ha,ha'⟩ := h.tail_range hq (by omega) hb hc hd (by omega)
    hg hu (by omega) (by omega) h₈ (by omega)
  have hy : ¬3∣q*s := fun h => ht (Nat.dvd_trans h (Nat.mul_dvd_mul_left _ h₈))
  have hi := Nat.mul_lt_mul_of_pos_left hl (by omega : 0<q)
  rw [Nat.mul_left_comm q 2] at hi
  have hj := Nat.mul_lt_mul_of_pos_left (by omega : s<w) (by omega : 0<q)
  have hk := Nat.le_mul_of_pos_right q (by omega : 0<r)
  have hv' := Nat.mul_dvd_mul_left q h₉
  have hg' : b*b<Q 2 d := Nat.lt_of_le_of_lt
    (by rw [←Nat.pow_two];exact Nat.pow_le_pow_right (by omega) (by decide)) hg
  have hm := h.tail_space hy hi (by omega)
    (hc _ (by omega) (Nat.dvd_mul_left_of_dvd hv' _))
    (hc _ (by omega) (Nat.mul_dvd_mul_left _ hv')) ha ha' hd (by omega) hg'
  rw [Nat.mul_left_comm 5 q,Nat.mul_left_comm 2 q] at hm
  exact Nat.not_lt_of_le he (Nat.lt_of_mul_lt_mul_left hm)

end A211384Rounding
#print axioms A211384Rounding.Prior.tail_five_primes
#print axioms A211384Rounding.Prior.tail_five_ratio
