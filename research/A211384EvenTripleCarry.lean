import A211384EvenTripleTwice

/-!
# A shared prime power in the three maximal proper divisors

If the extra doubling at 2q takes the exponent of an odd prime l
past everything available at 2p and 2q, it must already be present
at pq. This gives a small cofactor test at the factor two.
-/
namespace A211384EvenTriple
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC A211384Greedy A211384Prong A211384Short
set_option maxHeartbeats 2200000
set_option maxRecDepth 48000

variable {p q m k h i b T R j z : ℕ}


open A211384Edge A211384GreedyTable.Fifth
variable {l t n N : ℕ}

theorem two_bound (hp : p.Prime) (hq : q.Prime)
    (hl : l.Prime) (hlp : ¬l∣a p) (hlq : ¬l∣a q)
    (h₁ : mult 2 p ∣ b*l^k) (h₂ : mult 2 q ∣ b*l^k) (hk : j≤k)
    (hj : l^j ∣ a (p*q)) :
    M (2*(p*q)) ∣ b*l^(k-j)*a (p*q) := by
  have hw (s : ℕ) (hs : s∣p*q) (ht : ¬l∣a s) (hu : mult 2 s ∣ b*l^k) :
      a (2*s) ∣ b*l^(k-j)*a (p*q) := by
    have hg := ((hl.coprime_iff_not_dvd.mpr ht).pow_left j).mul_dvd_of_dvd_of_dvd
      hj (term_dvd hs)
    rw [mult_eq]
    calc
      _ ∣ b*l^k*a s := Nat.mul_dvd_mul_right hu _
      _ = b*l^(k-j)*(l^j*a s) := by
        rw [←mul_assoc (b*_),mul_assoc b (l^(k-j)) _,←pow_add,Nat.sub_add_cancel hk]
      _ ∣ _ := Nat.mul_dvd_mul_left _ hg
  have hp' := hw p (dvd_mul_right ..) hlp h₁
  have hq' := hw q (dvd_mul_left ..) hlq h₂
  have hc : core p q ∣ b*l^(k-j)*a (p*q) := Nat.lcm_dvd hq' (dvd_mul_left ..)
  obtain ⟨s,hs⟩ := hc
  rw [hs,exact hp hq]
  rw [hs] at hp'
  exact Nat.mul_dvd_mul_left _ ((lift_iff (pos _ (by have := hp.pos;omega : 0<2*p))).mp hp')

theorem two_carry (hp : p.Prime) (hq : q.Prime)
    (hl : l.Prime) (hlp : ¬l∣a p) (hlq : ¬l∣a q) (hb : ¬l∣b)
    (h₁ : mult 2 p ∣ b*l^k) (h₂ : mult 2 q ∣ b*l^k)
    (hh : l^(k+1)∣M (2*(p*q))) :
    l^(k+1) ∣ a (p*q) ∧ M (2*(p*q)) ∣ b*a (p*q) := by
  have h (i : ℕ) (hi : i≤k+1) : l^i ∣ a (p*q) := by
    induction i with
    | zero => simp
    | succ i ih =>
      have hx := hh.trans (two_bound hp hq hl hlp hlq h₁ h₂
        (show i≤k by omega) (ih (by omega)))
      rw [show k+1=k-i+(i+1) by omega,pow_add,mul_comm b,mul_assoc] at hx
      have hy := Nat.dvd_of_mul_dvd_mul_left (pow_pos hl.pos (k-i)) hx
      exact ((hl.coprime_iff_not_dvd.mpr hb).pow_left (i+1)).dvd_of_dvd_mul_left hy
  have hz := two_bound hp hq hl hlp hlq h₁ h₂ le_rfl (h k (by omega))
  rw [Nat.sub_self,pow_zero,mul_one] at hz
  exact ⟨h _ le_rfl,hz⟩

theorem carry_descent (hp : p.Prime) (hq : q.Prime)
    (hl : l.Prime) (hl' : l≠2) (hlp : ¬l∣a p) (hlq : ¬l∣a q)
    (hb : ¬l∣b) (hb' : b≤4)
    (h₁ : mult 2 p ∣ b*l^k) (h₂ : mult 2 q ∣ b*l^k)
    (hh : l^(k+1)∣a (4*q))
    (hv : mult 2 (2*(p*q))=2) (hw : 2 < mult 2 (2*(p*q)-1)) :
    Earlier (2*(2*(p*q))) := by
  by_contra he
  have hd := Nat.mul_le_mul hp.two_le hq.two_le
  have hs := half_nine (by omega) hv (by rw [show 4*(p*q)=2*(2*(p*q)) by omega];exact he)
  have hx := hh.trans (term_dvd (show 4*q ∣ 2*(2*(p*q)) by
    rw [show 2*(2*(p*q))=p*(4*q) by ring];exact dvd_mul_left ..))
  have hh' : l^(k+1) ∣ M (2*(p*q)) := by
    have hc := (hl.coprime_iff_not_dvd.mpr fun h =>
      hl' ((Nat.prime_dvd_prime_iff_eq hl Nat.prime_two).mp h)).pow_left (k+1)
    rw [mult_eq 2 (2*(p*q)),hv] at hx
    have h := hc.dvd_of_dvd_mul_left hx
    rcases (drop_two (by omega) hv hw).2.1 with ha|ha
    · rwa [ha] at h
    rw [ha] at h
    exact hc.dvd_of_dvd_mul_left h
  have ht := (two_carry hp hq hl hlp hlq hb h₁ h₂ hh').2
  have hu := Nat.le_of_dvd (Nat.mul_pos (Nat.pos_of_ne_zero (by intro h;apply hb;rw [h];simp))
    (pos (p*q) (by omega))) ht
  have hh₁ := Nat.mul_le_mul_right (a (p*q)) hb'
  have hh₂ := Nat.mul_le_mul_right (a (p*q)) hs
  have hs' := pos (p*q) (by omega)
  rw [←mult_eq] at hh₂
  rcases (drop_two (by omega) hv hw).2.1 with ha|ha <;> omega

end A211384EvenTriple
#print axioms A211384EvenTriple.two_bound
#print axioms A211384EvenTriple.two_carry
#print axioms A211384EvenTriple.carry_descent
