import A211384ScaleEarlier

/-!
# A product lower bound from the largest prime power of a term

Let p be an odd prime and d<p. If U=a(dp)/a(p)<a(d), any prime
power dividing a(d) is at most U.
Every earlier factor i≤d with a(i) a prime power thus yields
U≥a(i)+d−i. If i divides d this improves to U≥(d/i)a(i).
-/

namespace A211384Global
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC A211384Greedy
set_option maxHeartbeats 2000000

variable {d p q j : ℕ}

theorem power_split (hp : 3≤p) (hp' : p.Prime)
    (hq : q.Prime) (hj : q^j ∣ a d) :
    q^j∣mult d p ∨ q^j∣mult d (p-1) := by
  by_cases h : q∣a p
  · have h₃ : ¬q∣a (p-1) := by
      intro h'
      have h₄ := Nat.dvd_sub h h'
      rw [OMA.A211384.prime_increment _ hp hp',Nat.add_sub_cancel_left] at h₄
      exact hq.not_dvd_one h₄
    right
    apply ((hq.coprime_iff_not_dvd.mpr h₃).pow_left j).dvd_of_dvd_mul_right
    rw [←mult_eq]
    exact hj.trans (term_dvd (dvd_mul_right ..))
  left
  apply ((hq.coprime_iff_not_dvd.mpr h).pow_left j).dvd_of_dvd_mul_right
  rw [←mult_eq]
  exact hj.trans (term_dvd (dvd_mul_right ..))

theorem power_floor (hd : 2≤d) (hp : 3≤p) (hp' : p.Prime) (hl : d<p)
    (hq : q.Prime) (hj : q^j ∣ a d) : q^j≤mult d p := by
  rcases le_or_gt (a d) (mult d p) with h|h
  · exact (Nat.le_of_dvd (pos d (by omega)) hj).trans h
  rcases power_split hp hp' hq hj with hh|hh
  · exact Nat.le_of_dvd ((show 0<d by omega).trans_le (mult_lower hp'.pos _)) hh
  exact (Nat.le_of_dvd ((show 0<d by omega).trans_le (mult_lower (by omega) _)) hh).trans
    (product_step hd hp hp' hl h).le

theorem propagated_floor {i : ℕ} (hi : 2 ≤ i) (hp : 3≤p) (hp' : p.Prime)
    (hl : i < p) (hid : i∣d)
    (hq : q.Prime) (hj : q^j ∣ a i) : d/i*q^j≤mult d p := by
  have h₀ := power_floor hi hp hp' hl hq hj
  have h₁ := mult_lower (Nat.mul_pos (show 0 < i by omega) hp'.pos) (d/i)
  have h₂ := Nat.mul_le_mul_right (a (i*p)) h₁
  rw [←mult_eq,←mul_assoc,Nat.div_mul_cancel hid] at h₂
  rw [mult_eq i,mult_eq d,←mul_assoc] at h₂
  exact (Nat.mul_le_mul_left _ h₀).trans (Nat.le_of_mul_le_mul_right h₂ (pos _ hp'.pos))

theorem preceding_floor {i : ℕ} (hi : 2 ≤ i) (hp : 3≤p) (hp' : p.Prime)
    (hl : i < p) (hid : i≤d)
    (hq : q.Prime) (hj : q^j ∣ a i) : q^j+(d-i)≤mult d p := by
  have h₀ := power_floor hi hp hp' hl hq hj
  induction d with
  | zero => omega
  | succ d ih =>
    rcases hid.eq_or_lt with h|h
    · rw [←h,Nat.sub_self,add_zero]
      exact h₀
    have h₁ := ih (by omega)
    have h₂ : mult d p<mult (d+1) p := mult_increasing hp'.pos (Nat.lt_succ_self d)
    omega

theorem power_descent (hu : Bad (d*p)) (hd : 26≤d) (hc : ¬d.Prime)
    (hp : 3≤p) (hp' : p.Prime) (hl : d<p)
    (hy : h∣a (d-1)) (hz : h∣a (p-1)) (hn : h∣a (d*p-1))
    (hc' : 0<C) (hv : a d∣C*mult d p)
    (hs : C*mult d p*(a d-a (d-1))<a d*(C+h))
    {i : ℕ} (hi : 2 ≤ i) (hid : i≤d) (hq : q.Prime) (hj : q^j∣a i)
    (hw : a d<2*(q^j+(d-i))) :
    Bad d ∧ Earlier (d*p) := by
  have h₀ := (offset_split hu (by omega) hp hp' hy hz hn hc' hv).resolve_right hs.not_ge
  have h₁ := preceding_floor hi hp hp' (by omega) hid hq hj
  have h₂ := increasing (by omega : d-1<d)
  have h₃ : a d=a (d-1)+1 := by
    by_contra! h
    have h₄ := Nat.mul_le_mul h₁ (show 2≤a d-a (d-1) by omega)
    rw [mul_comm _ 2] at h₄
    omega
  have h₄ : Bad d := ⟨by omega,hc,by omega,by omega,h₃⟩
  have h₅ : d<d*p := by
    simpa using Nat.mul_lt_mul_of_pos_left (by omega : 1<p) (by omega : 0<d)
  exact ⟨h₄,d,h₅,h₄⟩

end A211384Global
#print axioms A211384Global.power_floor
#print axioms A211384Global.power_descent
