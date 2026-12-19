import A211384Track22FiniteEndThirdProduct

/-!
# Coprimality when two pairs cover the prime divisors
-/
namespace A211384Rounding

variable {q z r s t x y b c u v : Nat}

def EndDelete (q z b t : Nat) :=
  ∀ x, z=t*x → b*a (q*x)∣a (q*z)

theorem end_pair_deletes (hq : 0<q) (hr : 1<r) (hs : 1<s) (hx : 0<x) :
    EndDelete q (r*(s*x)) (H r s (q*x)) r ∧ EndDelete q (r*(s*x)) (H r s (q*x)) s := by
  constructor
  · intro y hy
    rw [←Nat.mul_left_cancel (by omega : 0<r) hy]
    exact end_pair_left hq hr hs hx
  intro y hy
  rw [Nat.mul_left_comm r s] at hy
  rw [←Nat.mul_left_cancel (by omega : 0<s) hy]
  exact end_pair_right hq hr hs hx

theorem end_delete_gcd (hq : IsPrime q) (hz : 1<z)
    (hc : ∀ t, IsPrime t → t∣z → EndDelete q z b t ∨ EndDelete q z c t) :
    Nat.gcd b c∣multiplier (q*z)*multiplier z := by
  apply end_cover_cap hq hz
  intro t x ht he
  rcases hc t ht ⟨x,he⟩ with hh|hh
  · exact Nat.dvd_trans (Nat.mul_dvd_mul_right (Nat.gcd_dvd_left ..) _) (hh x he)
  exact Nat.dvd_trans (Nat.mul_dvd_mul_right (Nat.gcd_dvd_right ..) _) (hh x he)

theorem end_two_pairs (hq : IsPrime q) (hr : 1<r) (hs : 1<s) (hu : 1<u) (hv : 1<v)
    (hx : 0<x) (hy : 0<y) (he : r*(s*x)=u*(v*y))
    (hc : ∀ t, IsPrime t → t∣r*(s*x) → t=r ∨ t=s ∨ t=u ∨ t=v)
    (hz : a (r*(s*x))=modulus (r*(s*x)))
    (hm : a (q*(r*(s*x)))=modulus (q*(r*(s*x)))) :
    Nat.Coprime (H r s (q*x)) (H u v (q*y)) := by
  have hq' := hq.large
  have hh := Nat.lt_of_lt_of_le hs (Nat.le_mul_of_pos_right _ hx)
  have ht := lt_index hr (by omega : 0<s*x)
  have ha := end_pair_deletes (by omega : 0<q) hr hs hx
  have hd := end_pair_deletes (by omega : 0<q) hu hv hy
  rw [←he] at hd
  have hg : Nat.gcd (H r s (q*x)) (H u v (q*y))∣
      multiplier (q*(r*(s*x)))*multiplier (r*(s*x)) := by
    apply end_delete_gcd hq (by omega)
    intro t h₁ h₂
    rcases hc t h₁ h₂ with rfl|rfl|rfl|rfl
    · exact .inl ha.1
    · exact .inl ha.2
    · exact .inr hd.1
    · exact .inr hd.2
  rw [multiplier,multiplier,hm,hz,Nat.div_self (modulus_pos _),Nat.div_self (modulus_pos _)] at hg
  exact Nat.eq_one_of_dvd_one hg

theorem end_three_pairs (hq : IsPrime q) (hr : 1<r) (hs : 1<s) (ht : 1<t)
    (hx : 0<x) (hc : ∀ d, IsPrime d → d∣r*(s*(t*x)) → d=r ∨ d=s ∨ d=t)
    (hz : a (r*(s*(t*x)))=modulus (r*(s*(t*x))))
    (hm : a (q*(r*(s*(t*x))))=modulus (q*(r*(s*(t*x))))) :
    Nat.Coprime (H r s (q*(t*x))) (H r t (q*(s*x))) ∧
    Nat.Coprime (H r s (q*(t*x))) (H s t (q*(r*x))) ∧
    Nat.Coprime (H r t (q*(s*x))) (H s t (q*(r*x))) := by
  have h₁ := Nat.mul_pos (by omega : 0<r) hx
  have h₂ := Nat.mul_pos (by omega : 0<s) hx
  have h₃ := Nat.mul_pos (by omega : 0<t) hx
  refine ⟨end_two_pairs hq hr hs hr ht h₃ h₂ (by ac_rfl) ?_ hz hm,
    end_two_pairs hq hr hs hs ht h₃ h₁ (by ac_rfl) ?_ hz hm,?_⟩
  · intro d hd he
    rcases hc d hd he with h|h|h <;> omega
  · intro d hd he
    rcases hc d hd he with h|h|h <;> omega
  rw [Nat.mul_left_comm s t] at hc hz hm
  apply end_two_pairs hq hr ht hs ht h₂ h₁ (by ac_rfl) _ hz hm
  intro d hd he
  rcases hc d hd he with h|h|h <;> omega

end A211384Rounding
#print axioms A211384Rounding.end_pair_deletes
#print axioms A211384Rounding.end_delete_gcd
#print axioms A211384Rounding.end_two_pairs
#print axioms A211384Rounding.end_three_pairs
