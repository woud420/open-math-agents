import A211384TriNine

/-!
# Every low doubling quotient forces a threshold crossing by a different prime
-/

namespace A211384Tri
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC A211384Greedy A211384Edge A211384Prong
set_option maxHeartbeats 3000000

variable {n N : ℕ}

def TwoCross (N : ℕ) : Prop := ∃ q z : ℕ, q.Prime ∧ q≠2 ∧ q*z≤N ∧
  7≤z ∧ mult 2 (q*z)=2 ∧ 3 ≤ mult 2 z

theorem two_floor (hmin : ¬Earlier (2*N)) (he : ¬TwoCross N) (ht : ¬ThreeCross (N/2))
    (hn : 7≤n) (hl : n≤N) :
    3 ≤ mult 2 n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_contra! h
    have hv := Nat.le_antisymm (show mult 2 n≤2 by omega)
      (mult_lower (show 0<n by omega) 2)
    have h₀ := low_double hn hv
    have hw := ih (n-1) (by omega) (by omega) (by omega)
    have h₁ := (drop_two (by omega) hv hw).2.2.1
    have h₂ : ∃ p, p.Prime ∧ p∣n ∧ p≠2 := by
      by_contra! h'
      exact h₁ 2 _ Nat.prime_two (Nat.eq_prime_pow_of_unique_prime_dvd (by omega) (h' _))
    obtain ⟨p,hp,⟨d,hd⟩,h₃⟩ := h₂
    have bound (r s : ℕ) (hr : r.Prime) (hr' : r≠2) (hs : n=r*s) :
        s≤6 := by
      by_contra! hh
      have h₄ : s<n := by
        rw [hs]
        simpa using Nat.mul_lt_mul_of_pos_right hr.one_lt (show 0<s by omega)
      have h₅ := ih s h₄ hh (by omega)
      exact he ⟨r,s,hr,hr',by omega,hh,by rw [←hs]; exact hv,h₅⟩
    have h₄ := bound p d hp h₃ hd
    have h₅ := Nat.pos_of_mul_pos_left (show 0<p*d by omega)
    have h₆ : 7≤p := by
      by_contra! h'
      have := Nat.mul_le_mul (show p≤6 by omega) h₄
      omega
    have h₇ : d=2 := by
      have h₈ : d≠1 := by
        intro h'
        exact h₁ p 1 hp (by rw [hd,h',mul_one,pow_one])
      have h₉ : d≠4 := by
        intro h'
        rw [hd,h',mul_comm p 4] at hl hv hw
        exact hmin (four_descent hp (by omega) hv hw)
      by_contra! h'
      have h₁₀ : ∃ r : ℕ, r.Prime ∧ r∣d ∧ r≠2 := by
        rcases (show d=3 ∨ d=5 ∨ d=6 by omega) with h|h|h <;> rw [h] <;>
          first | exact ⟨3,by decide,by decide,by decide⟩ | exact ⟨5,by decide,by decide,by decide⟩
      obtain ⟨r,hr,⟨s,hs⟩,hr'⟩ := h₁₀
      have hh := bound r (p*s) hr hr' (by rw [hd,hs,mul_left_comm p])
      have hh' := Nat.le_mul_of_pos_right p (Nat.pos_of_mul_pos_left (show 0<r*s by omega))
      omega
    rw [hd,h₇,mul_comm p 2] at hv hw hl
    have h₈ := (twice_prime hp (by omega) hv hw).2.2.2.2.1
    have h₉ := Nat.mul_le_mul_right (a p) ((nine ht (by omega : 6≤p) (by omega)).2
      (fun h => ((Nat.dvd_prime hp).mp h).elim (by omega) (by omega)))
    rw [←mult_eq] at h₉
    rcases (twice_prime hp (by omega) hv hw).1 with h'|h' <;> rw [h'] at h₈ <;> omega


theorem cross (hn : 7≤n) (hv : mult 2 n=2) :
    Earlier (2*n) ∨ TwoCross n ∨ ThreeCross (n/2) := by
  by_contra! h
  have := two_floor h.1 h.2.1 h.2.2 hn le_rfl
  omega

theorem descent_cross (hn : 7≤n) (hv : mult 2 n=2) (hl : 2*n≤N)
    (he : ¬TwoCross n) (ht : ¬ThreeCross (n/2)) : Earlier N := by
  obtain ⟨i,h,hb⟩ := (cross hn hv).resolve_right (fun h => h.elim he ht)
  exact ⟨i,by omega,hb⟩

theorem different (hn : 7≤n) (hv : mult 2 n=2) (hl : 2*n≤N) (hmin : ¬Earlier N) :
    ∃ p q z : ℕ, (p=2 ∨ p=3) ∧ q.Prime ∧ q≠p ∧ 6≤z ∧ p*q*z≤2*n ∧
      mult p (q*z) < mult p z := by
  rcases cross hn hv with ⟨i,hi,hb⟩|⟨q,z,hq,hr,hl',hz,ha,hb⟩|⟨q,z,hq,hr,hl',h⟩
  · exact (hmin ⟨i,by omega,hb⟩).elim
  · exact ⟨2,q,z,.inl rfl,hq,hr,by omega,by rw [mul_assoc];omega,by omega⟩
  exact ⟨3,q,z,.inr rfl,hq,hr,by omega,by rw [mul_assoc];omega,by omega⟩

end A211384Tri
#print axioms A211384Tri.two_floor
#print axioms A211384Tri.cross
#print axioms A211384Tri.descent_cross
#print axioms A211384Tri.different
