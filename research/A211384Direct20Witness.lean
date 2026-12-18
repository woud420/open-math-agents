import A211384Direct20Binary
import A211384Aligned20Cap

/-!
# A strict decrease at a prime dividing half the gap

The bases are consecutive multiples of an even divisor of q-p.
The strict decrease is between these bases, rather than between
a base and a prime multiple of it as in Decrease.
-/

namespace A211384Direct20
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC A211384Greedy
set_option maxHeartbeats 3000000
variable {X Y G k l n p q t U V A B H g d i u v x y : ℕ}

open A211384GrowthTriple A211384Reflect19
variable {r s z : ℕ}

private theorem extract (hr : 0<r) (hd : 0<d) (hl : 0<l)
    (h : mult r ((l+1)*d)< mult r (l*d)) :
    ∃ s z, s.Prime ∧ s*z∣r ∧
      mult s ((l+1)*(z*d)) < mult s (l*(z*d)) := by
  induction r using Nat.strong_induction_on with
  | h r ih =>
    have hs : r≠1 := by
      intro he
      rw [he,mult,mult,one_mul,one_mul,Nat.div_self
        (pos _ (Nat.mul_pos (Nat.succ_pos _) hd)),Nat.div_self (pos _ (Nat.mul_pos hl hd))] at h
      omega
    obtain ⟨s,hp,z,hz⟩ := Nat.exists_prime_and_dvd hs
    have hz' : 0<z := Nat.pos_of_mul_pos_left (by rwa [←hz] : 0 < s*z)
    have hlt : z<r := by rw [hz];simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt hz'
    have identity (x : ℕ) (hx : 0<x) :
        mult r (x*d)=mult s (x*(z*d))*mult z (x*d) := by
      apply Nat.eq_of_mul_eq_mul_right (pos _ (Nat.mul_pos hx hd))
      rw [mul_assoc (mult s _),←mult_eq z,mul_left_comm x z d,←mult_eq,←mult_eq,hz,mul_assoc]
    by_cases hh : mult s ((l+1)*(z*d)) < mult s (l*(z*d))
    · exact ⟨s,z,hp,by rw [hz],hh⟩
    have h₀ : mult z ((l+1)*d) < mult z (l*d) := by
      rw [identity _ hl,identity _ (Nat.succ_pos _)] at h
      exact lt_of_not_ge fun h' => h.not_ge (Nat.mul_le_mul (le_of_not_gt hh) h')
    obtain ⟨a,b,ha,hb,h₁⟩ := ih z hlt hz' h₀
    exact ⟨a,b,ha,hb.trans (by rw [hz];exact dvd_mul_left ..),h₁⟩

theorem aligned_binary (h : Aligned n p q l V) (he : ¬Decrease n)
    (hr : q-p=r*2) :
    mult r ((l+1)*2)< mult r (l*2) ∧
    ∃ s d, s.Prime ∧ 2 ∣ d ∧ s*d∣q-p ∧
      mult s ((l+1)*d)< mult s (l*d) := by
  obtain ⟨_,hl,hn⟩ := h.limits
  obtain ⟨ht,hq⟩ := h.strong_gap he
  obtain ⟨_,ha,hb⟩ := h.grid_split he
  have hg := h.cofactor.2.1
  rw [hr] at hg ha hb hq
  have hh := binary_strict he hl (by omega : 2≤r) (by omega : (l+1)*(r*2)<n) ha hb (by omega)
  obtain ⟨s,z,hs,hz,hh'⟩ := extract (by omega) (by omega) (by omega) hh
  exact ⟨hh,s,z*2,hs,dvd_mul_left ..,by rw [←mul_assoc,hr];exact Nat.mul_dvd_mul_right hz _,hh'⟩

theorem aligned_divisor (h : Aligned n p q l V) (he : ¬Decrease n) (hm : ¬Earlier n)
    (hr : q-p=r*d) (hd : 3≤d) (hd' : d≤14) (hs : 26≤l*d) :
    mult r (l*d) ≤ mult (l+1) d*(mult r (l*d)-mult r ((l+1)*d)) ∧
    ∃ s z, s.Prime ∧ s*z∣r ∧
      mult s ((l+1)*(z*d))< mult s (l*(z*d)) := by
  obtain ⟨_,hl,hn⟩ := h.limits
  obtain ⟨_,ha,hb⟩ := h.grid_split he
  have h₀ := h.cofactor.2.1
  have hp := Nat.sub_pos_of_lt h.order
  rw [hr] at ha hb h₀ hp
  have hr' := Nat.pos_of_mul_pos_right hp
  obtain ⟨h₁,h₂,_⟩ := row_compare he h.size (by omega : 1<d) hr' (by omega) ha hb
  have h₃ := Nat.mul_le_mul_left (l+1) (Nat.le_mul_of_pos_left d hr')
  have h₄ := small_two hm hd hd' _ hs (by rw [←Nat.succ_mul];exact h₃.trans_lt (by omega)) (dvd_mul_left ..)
  rw [←Nat.succ_mul,mult_eq l d,mult_eq (l+1) d] at h₄
  have h₅ := Nat.le_of_mul_le_mul_right (by rw [add_mul];exact h₄ :
    (mult l d+2)*a d ≤ mult (l+1) d*a d) (pos _ (by omega))
  have h₆ := Nat.mul_le_mul_right (mult r (l*d)) (show 2≤ mult (l+1) d-mult l d by omega)
  have h₇ := hr'.trans_le (mult_lower (Nat.mul_pos h.size (by omega : 0<d)) r)
  refine ⟨by omega,extract hr' (by omega) h.size ?_⟩
  by_contra! h'
  rw [Nat.sub_eq_zero_of_le h',mul_zero] at h₂
  omega

end A211384Direct20
#print axioms A211384Direct20.aligned_binary
#print axioms A211384Direct20.aligned_divisor
