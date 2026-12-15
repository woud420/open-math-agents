import A211384EdgePower

/-!
# A large step just before a bad double
-/
namespace A211384Greedy
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC
set_option maxHeartbeats 2000000

variable {d : ℕ}

theorem odd_modulus {q r e : ℕ} (hq : 1<q) (ho : ¬2∣q)
    (hr : r.Prime) (he : q=r^e) :
    3*(M q)≤a q ∧ ∃ t, 3*t≤q ∧ M q≤a t := by
  cases e with
  | zero => simp at he;omega
  | succ e =>
    have h : 3≤r := by
      have := hr.two_le
      have h' : r≠2 := by
        intro hz
        apply ho
        rw [he,pow_succ,hz]
        exact dvd_mul_left ..
      omega
    have h₀ := A211384Prong.power_modulus hr e
    rw [←he] at h₀
    have h₁ : 3*r^e≤q := by
      rw [he,pow_succ,mul_comm]
      exact Nat.mul_le_mul_left _ h
    have h₂ : 3*a (r^e)≤a (3*r^e) := by
      rw [mult_eq 3 (r^e)]
      exact Nat.mul_le_mul_right _ (mult_lower (by positivity) 3)
    exact ⟨(Nat.mul_le_mul_left 3 h₀).trans
      (h₂.trans (increasing.monotone (by omega))),r^e,h₁,h₀⟩

theorem double_cost (hd : 3≤d) (hu : Bad (2*d))
    (hv : mult 2 d=2) (hw : mult 2 (d-1)=3) :
    2*a d≤3*a (d-1)+M (2*d-1)+1 := by
  have h₀ := hu.2.2.2.2
  have h₁ := greedy (2*d-1) (by omega)
  rw [show 2*d-1-1=2*(d-1) by omega,mult_eq 2 (d-1),hw] at h₁
  rw [mult_eq 2 d,hv] at h₀
  omega

theorem double_order (hd : 3≤d) (hv : mult 2 d=2)
    (ha : 2*a d≤5*a (d-1)) (h : ¬3∣a (d-1)) :
    mult 2 (d-1)=3 := by
  have h₀ := increasing (show 2*(d-1)<2*d by omega)
  rw [mult_eq 2 (d-1),mult_eq 2 d,hv] at h₀
  have h₁ : 3∣a (2*(d-1)) := (show 3∣a 2 by decide).trans (term_dvd (dvd_mul_right ..))
  rw [mult_eq 2 (d-1)] at h₁
  have h₂ := Nat.prime_three.dvd_mul.mp h₁ |>.resolve_right h
  have h₃ := mult_lower (show 0<d-1 by omega) 2
  have h₄ : mult 2 (d-1)<5 :=
    Nat.lt_of_mul_lt_mul_right (h₀.trans_le ha)
  omega

theorem doubled_edge_obstruction (hd : 3≤d) (hu : Bad (2*d))
    (hv : mult 2 d=2) (he : a d=2*a (d-1)+1) :
    a (d-1)<M (2*d-1) ∧ ∀ r e : ℕ, r.Prime → 2*d-1≠r^e := by
  have h₀ : 3∣a (2*d) := (show 3∣a 2 by decide).trans (term_dvd (dvd_mul_right ..))
  rw [mult_eq 2 d,hv] at h₀
  have h₁ : d-1≤a (d-1) := increasing.id_le _
  have h₂ := double_order hd hv (by omega) (by omega)
  have h₃ := double_cost hd hu hv h₂
  refine ⟨by omega,?_⟩
  intro r e hr hh
  obtain ⟨t,ht,ht'⟩ := (odd_modulus (by omega : 1<2*d-1) (by omega) hr hh).2
  have := increasing.monotone (show t≤d-1 by omega)
  omega

end A211384Greedy
#print axioms A211384Greedy.double_cost
#print axioms A211384Greedy.double_order
#print axioms A211384Greedy.doubled_edge_obstruction
