import A211384Track22JointFive

/-!
# Spacing of deleted primes at the last step
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem AboveTwo.joint_five_ratio (hg : AboveTwo) (b : Nat) :
    ∃ w, ∀ x q r t, Prior (2*(5*x)) → ¬2∣x → ¬3∣x → JointLow b (5*x) →
      IsPrime q → IsPrime r → 7≤q → q<r → x=q*(r*t) → w≤q*t → 5*q<2*r := by
  obtain ⟨u,hu⟩ := hg.space_from_previous b
  obtain ⟨v,hv⟩ := hg.low_previous b
  obtain ⟨w,hw⟩ := hg.no_large_five b
  obtain ⟨z,hz⟩ := hg.triples.large_factor b (5*(u+v)+u+v+w+7)
  refine ⟨(u+v)*z+1,?_⟩
  intro x q r t h ho ht hc hq hr hh hl he hx
  have hy := Nat.pos_of_mul_pos_left (by omega : 0<q*t)
  have h₀ := Nat.mul_lt_mul_of_pos_right hl hy
  have h₁ := lt_index hq.large (by omega : 0<r*t)
  have h₂ := hc.five (show t∣x by rw [he,←Nat.mul_assoc];exact Nat.dvd_mul_left ..)
    (by have := lt_index hr.large hy;omega) ho ht h
  by_cases hs : u+v≤q
  · have hr' := lt_index hr.large hy
    have hq' := lt_index hq.large hy
    have h₄ := hc.five (show q∣x from ⟨_,he⟩)
      (by have := Nat.le_mul_of_pos_right q hy;omega) ho ht h
    have h₅ := hc.five (show r∣x from ⟨_,he.trans (Nat.mul_left_comm ..)⟩)
      (by have := Nat.le_mul_of_pos_right r hy;omega) ho ht h
    have hn := h₅.below
    have hb := h₅.base_low (by omega)
    exact hu _ q r h (by omega) hl h₅.third hn (h₄.base_low (by omega)) hb h₄.low h₅.low
      (hv _ r h (by omega) (by omega) hb (no_three_prime hr))
      (hv _ _ h (by omega) hn h₅.low (no_three_pair fivePrime hr))
  apply Nat.lt_of_not_ge
  intro hf
  have ha : z<t := Nat.lt_of_not_ge fun hm =>
    Nat.not_lt_of_le (Nat.mul_le_mul (by omega : q≤u+v) hm) (by omega)
  obtain ⟨s,hp,hd,hg'⟩ := hz _ _ h (by omega) h₂.below
    (by have := h₂.odd;omega) h₂.low
  have hd' : s∣t := (hp.coprime_of_not_dvd
    (by intro hi;have := Nat.le_of_dvd (by decide : 0<5) hi;omega : ¬s∣5)).dvd_of_dvd_mul_left hd
  have hi := Nat.le_of_dvd hy hd'
  have hj := Nat.mul_le_mul_left r hi
  have hk := Nat.mul_lt_mul_of_pos_right hl (by omega : 0<s)
  have h₃ := hc.five (show q*s∣x by
    rw [he,Nat.mul_left_comm]
    exact Nat.dvd_mul_left_of_dvd (Nat.mul_dvd_mul_left q hd') _)
    (by omega) ho ht h
  have h₄ := hc.five (show r*s∣x by
    rw [he]
    exact Nat.dvd_mul_left_of_dvd (Nat.mul_dvd_mul_left r hd') _)
    (by omega) ho ht h
  have := Nat.le_mul_of_pos_left s (by omega : 0<q)
  have hn := h₄.below
  have hb := h₄.base_low (by omega)
  have h₅ : Q 2 (5*(r*s)-1)≤b := by
    apply Nat.le_of_not_lt
    intro h₆
    have := hw _ r s h hr hp (by omega) (by omega) hn h₄.low (step_small (by omega) h₄.low h₆)
    omega
  have h₇ := hu _ _ _ h (by omega : u≤q*s) hk h₄.third hn
    (h₃.base_low (by omega)) hb h₃.low h₄.low
    (hv _ _ h (by omega) (by omega) hb (no_three_pair hr hp)) h₅
  rw [←Nat.mul_assoc,←Nat.mul_assoc 2] at h₇
  exact Nat.not_lt_of_le hf (Nat.lt_of_mul_lt_mul_right h₇)

end A211384Rounding
#print axioms A211384Rounding.AboveTwo.joint_five_ratio
