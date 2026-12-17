import A211384Reflect19Split

/-!
# Restrictions on a semiprime just before a unit step

Every prime power dividing any of a(p), a(p−1), a(q), a(q−1) has
small relative size. Also, no prime t ≡ 1 mod (p−1) can lie in the
interval from q through (pq−1)/(p−1).
-/

namespace A211384Reflect19
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Edge
set_option maxHeartbeats 2500000

variable {n p q x b m X Y Z U G K T r l d : ℕ}


variable {s t H J : ℕ}

theorem coprime_factor (hc : H.Coprime J) (hd : H*J∣X) (hr : r.Prime)
    (hs : r^s∣X) : H*r^s∣X ∨ J*r^s∣X := by
  have h₀ := (dvd_mul_right H J).trans hd
  have h₁ := (dvd_mul_left J H).trans hd
  by_cases hh : r∣H
  · have h₂ : r.Coprime J := hc.of_dvd_left hh
    exact Or.inr (h₂.symm.pow_right s |>.mul_dvd_of_dvd_of_dvd h₁ hs)
  exact Or.inl (((hr.coprime_iff_not_dvd.mpr hh).symm.pow_right s).mul_dvd_of_dvd_of_dvd h₀ hs)

theorem prime_power_share (hn : 4≤n) (hu : a n=a (n-1)+1) (h₆ : 6∣a n)
    (hj : 5*a (n-2)<4*a (n-1))
    (hp : p.Prime) (hq : q.Prime) (he : n-1=p*q) (hr : r.Prime) (s : ℕ) :
    let g := (a p).gcd (a q)
    (r^s∣a p → g*r^s≤a p) ∧ (r^s∣a (p-1) → 5*g*r^s<4*a (p-1)) := by
  intro g
  obtain ⟨_,_,h₀,h₁,h₂,h₃,h₄,h₅,h₇⟩ := all_splits hn hu h₆ hj hp hq he
  have h₈ := pos _ hp.pos
  have h₉ := pos (p-1) (by have := hp.two_le;omega)
  constructor
  · intro hs
    rcases coprime_factor h₃ h₄ hr hs with h | h
    · exact Nat.le_of_dvd h₈ h
    exact (Nat.mul_le_mul_right _ (show g≤(a p).gcd (a (q-1)) by unfold g;omega)).trans
      (Nat.le_of_dvd h₈ h)
  intro hs
  have aux {x : ℕ} (hx : 5*g<4*x) (hd : x*r^s∣a (p-1)) : 5*g*r^s<4*a (p-1) := by
    have h := Nat.mul_lt_mul_of_pos_right hx (pow_pos hr.pos s)
    rw [mul_assoc 4] at h
    exact h.trans_le (Nat.mul_le_mul_left _ (Nat.le_of_dvd h₉ hd))
  exact (coprime_factor h₅ h₇ hr hs).elim (aux h₁) (aux h₂)

theorem gap (hn : 4≤n) (hu : a n=a (n-1)+1) (h₆ : 6∣a n)
    (hj : 5*a (n-2)<4*a (n-1))
    (hp : p.Prime) (hq : q.Prime) (he : n-1=p*q)
    (ht : q ≤ t) (hl : (p-1)*t≤n-2) (hd : p-1∣t-1) (ht' : a t=a (t-1)+1) : False := by
  have h₀ := near_split hn hu h₆ hj hp hq he le_rfl ((Nat.sub_le q 1).trans ht) hl
  have h₁ : (a (p-1)).Coprime (a t) :=
    (show (a (t-1)).Coprime (a t) by rw [ht'];simp).of_dvd_left (term_dvd hd)
  rw [Nat.Coprime.gcd_eq_one h₁] at h₀
  have := Nat.gcd_pos_of_pos_left (a q) (pos p hp.pos)
  omega

theorem prime_gap (hn : 4≤n) (hu : a n=a (n-1)+1) (h₆ : 6∣a n)
    (hj : 5*a (n-2)<4*a (n-1))
    (hp : p.Prime) (hq : q.Prime) (he : n-1=p*q)
    (ht : q ≤ t) (hl : (p-1)*t≤n-2) (hd : p-1∣t-1) : ¬t.Prime := by
  intro h
  have h₀ : ¬2∣q := by
    intro hh
    have h₁ := (by decide : 3∣a 2).trans (term_dvd (show 2∣n-1 by
      rw [he];exact dvd_mul_of_dvd_right hh p))
    omega
  have h₁ := hq.two_le
  exact gap hn hu h₆ hj hp hq he ht hl hd (OMA.A211384.prime_increment t (by omega) h)

theorem no_one_mod (hn : 4≤n) (hu : a n=a (n-1)+1) (h₆ : 6∣a n)
    (hj : 5*a (n-2)<4*a (n-1))
    (hp : p.Prime) (hq : q.Prime) (he : n-1=p*q) :
    ¬p-1∣q-1 ∧ ¬p-1∣q+1 := by
  refine ⟨fun hd => prime_gap hn hu h₆ hj hp hq he le_rfl ?_ hd hq,
    fun hd => Nat.not_lt_of_ge (fifth_both hn hu h₆ hp hq he (Or.inl hd)) hj⟩
  rw [Nat.sub_mul,one_mul]
  have := hq.pos
  omega

end A211384Reflect19
#print axioms A211384Reflect19.prime_power_share
#print axioms A211384Reflect19.prime_gap
#print axioms A211384Reflect19.no_one_mod
