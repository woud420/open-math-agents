import A211384Track22FiniteTieFundCap
import A211384Track22DebtRatio
import A211384Track22PrimeTouch

/-!
# Spending a prime source also pays its entire prime power
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem SideSource.tie_clean (h : SideSource p x t i u) (hp : 0<p)
    (hi : i∣d) (hd : d∣x) :
    Nat.Coprime t (residual (Q p x) (Q p d*b)) := by
  have hx := Nat.mul_pos (show 0<u by have := h.larger;omega) h.positive
  rw [←h.base] at hx
  have hh : Q p x∣Q u (p*i)*(Q p d*b) := by
    apply Nat.dvd_of_mul_dvd_mul_right (A211384Rounding.positive hx)
    rw [quot,Nat.mul_assoc,Nat.mul_right_comm (Q p d),←Nat.mul_assoc _ _ b]
    apply Nat.dvd_trans _ (Nat.dvd_mul_right ..)
    have h₁ : a (p*i)∣Q p d*a x := by
      apply Nat.dvd_trans (divides (Nat.mul_dvd_mul_left p hi))
      rw [←quot]
      exact Nat.mul_dvd_mul_left _ (divides hd)
    have h₂ := Nat.mul_dvd_mul_left (Q u (p*i)) h₁
    rw [quot,Nat.mul_left_comm,←h.base] at h₂
    exact h₂
  exact (coprime_sub ((residual_spec (q_pos hp hx)).mpr hh) h.clean.symm).symm

theorem tie_fund_drop (hp : 0<p) (hx : 0<x) :
    residual (Q p x) (Q p d*b)∣residual (Q p x) b := by
  rw [Nat.mul_comm,residual_cancel (q_pos hp hx)]
  exact residual_dvd ..

theorem SideSource.tie_missing (h : SideSource p x t i u) (hp : 0<p) (ht : IsPrime t)
    (hd : d∣x) (hc : t∣residual (Q p x) (Q p d*b)) : ¬i∣d := by
  intro hi
  have hh := h.tie_clean hp hi hd (b:=b)
  have hm := Nat.eq_one_of_dvd_one (hh.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_refl t) hc :
    t∣1)
  have := ht.large
  omega

theorem SideSource.tie_removed (h : SideSource p x t i u) :
    ∃ r d, IsPrime r ∧ r∣u ∧ x=r*d ∧ Removed p x d ∧ i∣d := by
  obtain ⟨r,hr,hr'⟩ := prime_factor h.larger
  obtain ⟨y,hy⟩ := hr'
  have hv : r≠p := by rintro rfl;exact h.missing ⟨y,hy⟩
  have he : x=r*(y*i) := by rw [h.base,hy,Nat.mul_assoc]
  exact ⟨r,y*i,hr,⟨y,hy⟩,he,⟨r,hr,hv,he⟩,Nat.dvd_mul_left ..⟩

end A211384Rounding
#print axioms A211384Rounding.SideSource.tie_clean
#print axioms A211384Rounding.tie_fund_drop
#print axioms A211384Rounding.SideSource.tie_missing
#print axioms A211384Rounding.SideSource.tie_removed
