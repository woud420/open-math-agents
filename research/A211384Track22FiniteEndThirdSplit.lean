import A211384Track22FiniteEndThird

/-!
# Two coprime factors of the endpoint quotient
-/
namespace A211384Rounding

variable {p q r x b c u v : Nat}

theorem end_third_lcm (hp : IsPrime p) (hq : IsPrime q) (hr : IsPrime r)
    (hx : 0<x) (he : ∀ s, IsPrime s → s∣x → s=p ∨ s=q ∨ s=r) :
    K p (q*(r*x)) = Nat.lcm (deleted p q (r*x)) (deleted p r (q*x)) := by
  have hq' := hq.large
  have hr' := hr.large
  have hv := Nat.mul_pos (by omega : 0<r) hx
  have hu := Nat.mul_pos (by omega : 0<q) hx
  refine Nat.dvd_antisymm ?_ (Nat.lcm_dvd (residual_into_pitch hp.large hq' hv) ?_)
  · apply Classical.byContradiction
    intro hh
    obtain ⟨s,z,hs,hs',hd,hn⟩ := factor_missing hp (Nat.mul_pos (by omega) hv) hh
    have hi := hs.large
    have hk : s=q ∨ s=r := by
      by_cases h₁ : s∣q
      · exact .inl ((hq.factors _ h₁).resolve_left (by omega))
      have h₂ := (hs.coprime_of_not_dvd h₁).dvd_of_dvd_mul_left (show s∣q*(r*x) from ⟨z,hd⟩)
      by_cases h₃ : s∣r
      · exact .inr ((hr.factors _ h₃).resolve_left (by omega))
      exact (he s hs ((hs.coprime_of_not_dvd h₃).dvd_of_dvd_mul_left h₂)).resolve_left hs'
    apply hn
    rcases hk with rfl|rfl
    · rw [←Nat.mul_left_cancel (by omega : 0<s) hd]
      exact Nat.dvd_lcm_left ..
    rw [Nat.mul_left_comm q s] at hd
    rw [←Nat.mul_left_cancel (by omega : 0<s) hd]
    exact Nat.dvd_lcm_right ..
  rw [Nat.mul_left_comm q r]
  exact residual_into_pitch hp.large hr' hu

theorem end_third_cancel (hu : 0<u) (he : u*x=Nat.lcm u v) : x=residual v u := by
  apply Nat.eq_of_mul_eq_mul_left hu
  apply Nat.eq_of_mul_eq_mul_left (Nat.gcd_pos_of_pos_left v hu)
  rw [he,Nat.gcd_mul_lcm,Nat.mul_left_comm (Nat.gcd ..) u,
    Nat.mul_comm (Nat.gcd ..),Nat.gcd_comm u v,residual_mul]

theorem end_third_identify (hp : IsPrime p) (hq : IsPrime q) (hr : IsPrime r)
    (hx : 0<x) (he : ∀ s, IsPrime s → s∣x → s=p ∨ s=q ∨ s=r)
    (hm : a (p*(q*(r*x)))=modulus (p*(q*(r*x)))) :
    H p q (r*x)=residual (deleted p r (q*x)) (deleted p q (r*x)) ∧
    H p r (q*x)=residual (deleted p q (r*x)) (deleted p r (q*x)) := by
  have hi := hp.large
  have hu := Nat.lt_of_lt_of_le hq.large (Nat.le_mul_of_pos_right _ hx)
  have hv := Nat.lt_of_lt_of_le hr.large (Nat.le_mul_of_pos_right _ hx)
  have hh := (reset_quotient hm).trans (end_third_lcm hp hq hr hx he)
  constructor
  · apply end_third_cancel (u:=deleted p q (r*x)) (Nat.pos_of_dvd_of_pos (residual_dvd ..) (q_pos (by omega) (by omega)))
    rwa [delete_quot hi hq.large hv]
  apply end_third_cancel (u:=deleted p r (q*x)) (Nat.pos_of_dvd_of_pos (residual_dvd ..) (q_pos (by omega) (by omega)))
  rwa [delete_quot hi hr.large hu,Nat.mul_left_comm r q,Nat.lcm_comm]

theorem end_third_gain (hp : 1<p) (hq : 1<q) (hx : 1<x)
    (he : c*Q p x<Q p (q*x)) : c*G p q x<H p q x := by
  apply Nat.lt_of_mul_lt_mul_left (a:=deleted p q x)
  rw [delete_quot hp hq hx,Nat.mul_left_comm,deleted,G,residual_mul]
  exact he

theorem end_third_coprime (hp : IsPrime p) (hq : IsPrime q) (hr : IsPrime r)
    (hx : 0<x) (he : ∀ s, IsPrime s → s∣x → s=p ∨ s=q ∨ s=r)
    (hm : a (p*(q*(r*x)))=modulus (p*(q*(r*x)))) :
    Nat.Coprime (H p q (r*x)) (H p r (q*x)) ∧
    H p q (r*x)*H p r (q*x)∣Q p (q*(r*x)) := by
  obtain ⟨h₁,h₂⟩ := end_third_identify hp hq hr hx he hm
  have hi := hp.large
  have hu := Nat.lt_of_lt_of_le hq.large (Nat.le_mul_of_pos_right _ hx)
  have hv := Nat.lt_of_lt_of_le hr.large (Nat.le_mul_of_pos_right _ hx)
  constructor
  · rw [h₁,h₂,residual,residual,Nat.gcd_comm (deleted p q ..)]
    have hd : 0<deleted p r (q*x) := Nat.pos_of_dvd_of_pos (residual_dvd ..)
      (q_pos (by omega) (by omega))
    exact Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left _ hd)
  rw [←delete_quot hi hq.large hv,Nat.mul_comm (H p q ..),h₂]
  exact Nat.mul_dvd_mul_right (residual_dvd ..) _

theorem end_third_split_local (h : Prior (2*(p*(q*(r*x)))))
    (hp : IsPrime p) (hq : IsPrime q) (hr : IsPrime r)
    (hi : p≠q) (hj : p≠r) (hx : 0<x)
    (he : ∀ s, IsPrime s → s∣x → s=p ∨ s=q ∨ s=r)
    (hm : a (p*(q*(r*x)))=modulus (p*(q*(r*x))))
    (hb : Q 2 (p*(q*(r*x)))≤b)
    (h₁ : EndHigh (r*x) (p*(q*(r*x))) (max p q) (b*c))
    (h₂ : EndHigh (q*x) (p*(q*(r*x))) (max p r) (b*c)) :
    c*G p q (r*x)<H p q (r*x) ∧ c*G p r (q*x)<H p r (q*x) ∧
    Nat.Coprime (H p q (r*x)) (H p r (q*x)) ∧
    H p q (r*x)*H p r (q*x)∣Q p (q*(r*x)) := by
  have hu := Nat.lt_of_lt_of_le hq.large (Nat.le_mul_of_pos_right _ hx)
  have hv := Nat.lt_of_lt_of_le hr.large (Nat.le_mul_of_pos_right _ hx)
  refine ⟨end_third_gain hp.large hq.large hv
    (end_relative_local h hp hq hi (by omega) hb h₁),?_,end_third_coprime hp hq hr hx he hm⟩
  rw [Nat.mul_left_comm q r] at h hb h₂
  exact end_third_gain hp.large hr.large hu (end_relative_local h hp hr hj (by omega) hb h₂)

theorem end_third_split (b c : Nat) :
    ∃ w, ∀ p q r x, Prior (2*(p*(q*(r*x)))) → IsPrime p → IsPrime q → IsPrime r →
      p≠q → p≠r → 0<x → (∀ s, IsPrime s → s∣x → s=p ∨ s=q ∨ s=r) →
      w≤p*(q*(r*x)) → Q 2 (p*(q*(r*x)))≤b →
      c*G p q (r*x)<H p q (r*x) ∧ c*G p r (q*x)<H p r (q*x) ∧
      Nat.Coprime (H p q (r*x)) (H p r (q*x)) ∧
      H p q (r*x)*H p r (q*x)∣Q p (q*(r*x)) := by
  obtain ⟨u,hu⟩ := end_relative_both b c
  obtain ⟨v,hv⟩ := low_end_jump b 2
  refine ⟨u+v,?_⟩
  intro p q r x h hp hq hr hi hj hx he hn hb
  obtain ⟨ha,hd⟩ := hu p q r x h hp hq hr hi hj hx (by omega) hb
  have hm := (hv _ h (by omega) hb).2.1
  rw [Nat.mul_left_comm q r] at hd
  exact ⟨end_third_gain hp.large hq.large (Nat.lt_of_lt_of_le hr.large
    (Nat.le_mul_of_pos_right _ hx)) ha, end_third_gain hp.large hr.large
    (Nat.lt_of_lt_of_le hq.large (Nat.le_mul_of_pos_right _ hx)) hd,
    end_third_coprime hp hq hr hx he hm⟩

end A211384Rounding
#print axioms A211384Rounding.end_third_lcm
#print axioms A211384Rounding.end_third_cancel
#print axioms A211384Rounding.end_third_identify
#print axioms A211384Rounding.end_third_gain
#print axioms A211384Rounding.end_third_coprime
#print axioms A211384Rounding.end_third_split_local
#print axioms A211384Rounding.end_third_split
