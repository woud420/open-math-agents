import A211384Track22FiniteEndThirdInherit

/-!
# Bounding the shifted cost by the unshifted cost and greedy multipliers
-/
namespace A211384Rounding

variable {q z r s t x y b c : Nat}

theorem end_pair_mono (hd : y∣x) : L r s y∣L r s x := by
  unfold L
  exact Nat.lcm_dvd (Nat.dvd_trans (divides (Nat.mul_dvd_mul_left _ hd)) (Nat.dvd_lcm_left ..))
    (Nat.dvd_trans (divides (Nat.mul_dvd_mul_left _ hd)) (Nat.dvd_lcm_right ..))

def endCharges (q r s x : Nat) := ∏ d ∈ Nat.divisors x, multiplier (q*(r*(s*d)))

theorem end_pair_budget (hq : q=1 ∨ IsPrime q) (hr : IsPrime r) (hs : IsPrime s)
    (hx : 0<x) (hb : q≠1 → H r s x∣b) :
    H r s (q*x)∣b * endCharges q r s x := by
  have hr' := hr.large
  have hs' := hs.large
  have hqp : 0<q := by rcases hq with h|h; omega; exact Nat.zero_lt_of_lt h.large
  have hrp : 0<r := by omega
  have hsp : 0<s := by omega
  let f := fun d => multiplier (q*(r*(s*d)))
  suffices ∀ y, 0<y → y∣x →
      a (q*(r*(s*y))) ∣ (∏ d ∈ Nat.divisors y, f d)*(b*L r s (q*x)) by
    apply Nat.dvd_of_mul_dvd_mul_right (pair_pos hrp hsp (Nat.mul_pos hqp hx))
    rw [end_pair_mul hr' hs' (Nat.mul_pos hqp hx),Nat.mul_left_comm s q,
      Nat.mul_left_comm r q,Nat.mul_comm b,Nat.mul_assoc]
    exact this x hx (Nat.dvd_refl _)
  intro y
  induction y using Nat.strong_induction_on with
  | h y ih =>
    intro hy hd
    have hy' := Nat.mul_pos hrp (Nat.mul_pos hsp hy)
    rw [←multiplier_eq (Nat.mul_pos hqp hy'),
      ←Finset.prod_erase_mul _ f (Nat.mem_divisors.mpr
        ⟨Nat.dvd_refl y,by omega⟩),Nat.mul_comm _ (f y),Nat.mul_assoc]
    apply Nat.mul_dvd_mul_left
    apply (part_spec ..).mpr
    intro i _ hl he
    by_cases hv : q≠1 ∧ i∣r*(s*y)
    · have hi := Nat.dvd_trans hv.2 (Nat.mul_dvd_mul_left _ (Nat.mul_dvd_mul_left _ hd))
      apply Nat.dvd_trans (divides hi)
      rw [←end_pair_mul hr' hs' hx]
      exact Nat.dvd_trans (Nat.mul_dvd_mul (hb hv.1) (end_pair_mono (Nat.dvd_mul_left ..)))
        (Nat.dvd_mul_left ..)
    obtain ⟨t,w,ht,hw,hj⟩ : ∃ t w, IsPrime t ∧ r*(s*y)=t*w ∧ i∣q*w := by
      rcases hq with hq|hq
      · rw [hq,Nat.one_mul] at hl he
        simpa only [hq,Nat.one_mul] using prime_deletion hl he
      obtain ⟨t,w,ht,_,hw,hj⟩ := side_delete hq hl he (fun h => hv ⟨Nat.ne_of_gt hq.large,h⟩)
      exact ⟨t,w,ht,hw,hj⟩
    have ht' := ht.large
    apply Nat.dvd_trans (divides hj)
    by_cases hi : t=r
    · subst t
      rw [←Nat.mul_left_cancel hrp hw,Nat.mul_left_comm q s]
      exact Nat.dvd_trans (divides (Nat.mul_dvd_mul_left s (Nat.mul_dvd_mul_left q hd)))
        (Nat.dvd_trans (Nat.dvd_lcm_right ..)
          (Nat.dvd_trans (Nat.dvd_mul_left ..) (Nat.dvd_mul_left ..)))
    by_cases hj' : t=s
    · subst t
      rw [Nat.mul_left_comm r s] at hw
      rw [←Nat.mul_left_cancel hsp hw,Nat.mul_left_comm q r]
      exact Nat.dvd_trans (divides (Nat.mul_dvd_mul_left r (Nat.mul_dvd_mul_left q hd)))
        (Nat.dvd_trans (Nat.dvd_lcm_left ..)
          (Nat.dvd_trans (Nat.dvd_mul_left ..) (Nat.dvd_mul_left ..)))
    have hu : Nat.Coprime t r := ht.coprime_of_not_dvd fun hb =>
      hi ((hr.factors _ hb).resolve_left (by omega))
    have hv' : Nat.Coprime t s := ht.coprime_of_not_dvd fun hb =>
      hj' ((hs.factors _ hb).resolve_left (by omega))
    obtain ⟨d,hg⟩ := hv'.dvd_of_dvd_mul_left (hu.dvd_of_dvd_mul_left
      (show t∣r*(s*y) from ⟨w,hw⟩))
    have hd' := Nat.pos_of_mul_pos_left (show 0<t*d by omega)
    have hl' := lt_index ht' hd'
    have hf : d∣y := by rw [hg]; exact Nat.dvd_mul_left ..
    have hh : w=r*(s*d) := by
      apply Nat.mul_left_cancel (by omega : 0<t)
      rw [←hw,hg,Nat.mul_left_comm t r,Nat.mul_left_comm t s]
    rw [hh]
    apply Nat.dvd_trans (ih d (by omega) hd' (Nat.dvd_trans hf hd))
    apply Nat.mul_dvd_mul_right
    apply Finset.prod_dvd_prod_of_subset
    intro i hi
    have hi' := Nat.le_of_dvd hd' (Nat.mem_divisors.mp hi).1
    exact Finset.mem_erase.mpr ⟨by omega,Nat.divisors_subset_of_dvd (by omega) hf hi⟩

theorem end_pair_ledger (hq : IsPrime q) (hr : IsPrime r) (hs : IsPrime s)
    (hx : 0<x) :
    H r s (q*x)∣H r s x * endCharges q r s x :=
  end_pair_budget (.inr hq) hr hs hx fun _ => Nat.dvd_refl _

theorem end_pair_product (hr : IsPrime r) (hs : IsPrime s) (hx : 0<x) :
    H r s x∣∏ d ∈ Nat.divisors x, multiplier (r*(s*d)) := by
  have hh := end_pair_budget (q:=1) (b:=1) (.inl rfl) hr hs hx fun he => False.elim (he rfl)
  simpa only [endCharges,Nat.one_mul] using hh

end A211384Rounding
#print axioms A211384Rounding.end_pair_mono
#print axioms A211384Rounding.end_pair_budget
#print axioms A211384Rounding.end_pair_ledger
#print axioms A211384Rounding.end_pair_product
