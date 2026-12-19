import A211384Track22FiniteEndThirdPrice

/-!
# Three-prime support, with arbitrary multiplicities
-/
namespace A211384Rounding

variable {q z r s t u x y b c : Nat}

theorem end_triple_inherit (hq : IsPrime q) (hr : IsPrime r) (hs : IsPrime s)
    (ht : IsPrime t) (hx : 0<x)
    (hc : ∀ d, IsPrime d → d∣r*(s*(t*x)) → d=r ∨ d=s ∨ d=t)
    (hz : a (r*(s*(t*x)))=modulus (r*(s*(t*x))))
    (hm : a (q*(r*(s*(t*x))))=modulus (q*(r*(s*(t*x))))) :
    H r s (q*(t*x))∣H r s (q*x) := by
  have ht' := ht.large
  apply end_pair_inherit hq hr hs (Nat.mul_pos (by omega) hx) hz hm
  intro d y hd hi hj he
  have hd' := hd.large
  have hh := hc d hd (Nat.dvd_trans (show d∣t*x from ⟨y,he⟩)
    (Nat.dvd_trans (Nat.dvd_mul_left ..) (Nat.dvd_mul_left ..)))
  have ha : d=t := by omega
  subst d
  rw [←Nat.mul_left_cancel (by omega : 0<t) he]

theorem end_triple_factors (hq : IsPrime q) (hr : IsPrime r) (hs : IsPrime s)
    (ht : IsPrime t) (hx : 0<x)
    (hc : ∀ d, IsPrime d → d∣r*(s*(t*x)) → d=r ∨ d=s ∨ d=t)
    (hz : a (r*(s*(t*x)))=modulus (r*(s*(t*x))))
    (hm : a (q*(r*(s*(t*x))))=modulus (q*(r*(s*(t*x))))) :
    H r s (q*(t*x))*H r t (q*(s*x))*H s t (q*(r*x)) ∣
      Nat.lcm (Nat.lcm (H r s (q*x)) (H r t (q*x))) (H s t (q*x)) := by
  obtain ⟨h₁,h₂,h₃⟩ := end_three_pairs hq hr.large hs.large ht.large hx hc hz hm
  apply (h₂.mul_left h₃).mul_dvd_of_dvd_of_dvd
  · apply Nat.dvd_trans _ (Nat.dvd_lcm_left ..)
    apply h₁.mul_dvd_of_dvd_of_dvd
    · exact Nat.dvd_trans (end_triple_inherit hq hr hs ht hx hc hz hm) (Nat.dvd_lcm_left ..)
    rw [Nat.mul_left_comm s t] at hc hz hm
    have hh : ∀ d, IsPrime d → d∣r*(t*(s*x)) → d=r ∨ d=t ∨ d=s := by
      intro d hd he
      rcases hc d hd he with h|h|h <;> omega
    exact Nat.dvd_trans (end_triple_inherit hq hr ht hs hx hh hz hm) (Nat.dvd_lcm_right ..)
  rw [Nat.mul_left_comm r s,Nat.mul_left_comm r t] at hc hz hm
  have hh : ∀ d, IsPrime d → d∣s*(t*(r*x)) → d=s ∨ d=t ∨ d=r := by
    intro d hd he
    rcases hc d hd he with h|h|h <;> omega
  exact Nat.dvd_trans (end_triple_inherit hq hs ht hr hx hh hz hm) (Nat.dvd_lcm_right ..)

theorem end_pair_balance (hr : 1<r) (hs : 1<s) (hx : 0<x) :
    H r s x*(a (r*x)*a (s*x))=G r s x*(a (r*(s*x))*a x) := by
  rw [←end_pair_mul hr hs hx,Nat.mul_assoc (H r s x),Nat.mul_left_comm (G ..),
    ←Nat.mul_assoc (G ..),pair_eq,Nat.mul_assoc (Q r x),quot,Nat.mul_right_comm (Q r x),quot]

theorem end_triple_cost (hr : 1<r) (hs : 1<s) (ht : 1<t) (hu : 0<u)
    (hd : H r s (t*u)∣H r s u) :
    a (r*(s*(t*u)))*a (r*u)*a (s*u)*a (t*u)∣
      G r s u*(a u*a (r*(s*u))*a (r*(t*u))*a (s*(t*u))) := by
  have hv := Nat.mul_pos (by omega : 0<t) hu
  have hh : 0<H r s (t*u) := Nat.pos_of_mul_pos_right (by
    rw [end_pair_mul hr hs hv]
    exact positive (Nat.mul_pos (by omega) (Nat.mul_pos (by omega) hv))
    : 0<H r s (t*u)*L r s (t*u))
  apply Nat.dvd_of_mul_dvd_mul_left hh
  have hf := congrArg₂ (fun x y : Nat => x*y) (end_pair_balance hr hs hu) (end_pair_balance hr hs hv).symm
  have he :
      (H r s u * G r s (t*u))*(a (r*(s*(t*u)))*a (r*u)*a (s*u)*a (t*u)) =
      H r s (t*u)*(G r s u*(a u*a (r*(s*u))*a (r*(t*u))*a (s*(t*u)))) := by
    exact Eq.trans (by ac_rfl) (hf.trans (by ac_rfl))
  rw [←he]
  exact Nat.mul_dvd_mul_right (Nat.dvd_trans hd (Nat.dvd_mul_right ..)) _

end A211384Rounding
#print axioms A211384Rounding.end_triple_inherit
#print axioms A211384Rounding.end_triple_factors
#print axioms A211384Rounding.end_pair_balance
#print axioms A211384Rounding.end_triple_cost
