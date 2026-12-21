import A211384Track22FiniteJointLossMildMarginGap

/-!
# Controlling all prime deletions above three simultaneously
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def jointMarginSet (d : Nat) := d.primeFactors.filter (fun p=>3<p)

theorem joint_margin_mem (hp : p∈jointMarginSet d) :
    IsPrime p ∧ p∣d ∧ 3<p := by
  obtain ⟨hu,hh⟩ := Finset.mem_filter.mp hp
  obtain ⟨ha,hb,_⟩ := Nat.mem_primeFactors.mp hu
  exact ⟨prime_iff.mpr ha,hb,hh⟩

theorem joint_margin_prod (he : z.primeFactors={5,7,11,13,17,19})
    (hl : 5*((q*(z/5))/5)<d) (ht : d<q*(z/5)) (hu : q*(z/5)≤d+3)
    (hm : q≤47) :
    (∏ p∈jointMarginSet d,a (d/p))≤jointMargin z^(jointMarginSet d).card := by
  rw [←Finset.prod_const]
  refine Finset.prod_le_prod' fun p hp=>?_
  obtain ⟨ha,hb,hc⟩ := joint_margin_mem hp
  exact joint_margin_term (joint_margin_gap he rfl hl ht hu ha hc hb) hm ht (Nat.mul_div_cancel' hb).symm

theorem joint_margin_bound (he : z.primeFactors={5,7,11,13,17,19})
    (hl : 5*((q*(z/5))/5)<d) (ht : d<q*(z/5)) (hu : q*(z/5)≤d+3)
    (hm : q≤47) (ha : a d=modulus d) (hi : 0< i)
    (hp : ∀ x,d=2*x ∨ d=3*x→a x∣ i) :
    a d≤ i*jointMargin z^(jointMarginSet d).card := by
  have hj : 0<d := Nat.zero_lt_of_lt hl
  have hh : a d∣ i*(∏ p∈jointMarginSet d,a (d/p)) := by
    rw [ha]
    by_contra hg
    obtain ⟨p,x,hp',hx,hb⟩ := missing_modulus hg
    have hv := hp'.large
    apply hb
    by_cases hc : 3<p
    · apply Nat.dvd_mul_left_of_dvd
      have hk : p∈jointMarginSet d := Finset.mem_filter.mpr
        ⟨Nat.mem_primeFactors.mpr ⟨prime_iff.mp hp',⟨x,hx⟩,hj.ne'⟩,hc⟩
      have he : d/p=x := by rw [hx,Nat.mul_div_cancel_left _ (by omega)]
      rw [←he];exact Finset.dvd_prod_of_mem (fun p=>a (d/p)) hk
    apply Nat.dvd_mul_right_of_dvd
    exact hp _ (by rcases (by omega : p=2 ∨ p=3) with rfl|rfl <;>simp [hx])
  have hg : 0<∏ p∈jointMarginSet d,a (d/p) := by
    apply Finset.prod_pos
    intro p hp'
    obtain ⟨_,hb,hc⟩ := joint_margin_mem hp'
    exact positive (Nat.div_pos (Nat.le_of_dvd hj hb) (by omega))
  exact le_trans (Nat.le_of_dvd (Nat.mul_pos hi hg) hh)
    (Nat.mul_le_mul_left _ (joint_margin_prod he hl ht hu hm))

end A211384Rounding
#print axioms A211384Rounding.joint_margin_bound
