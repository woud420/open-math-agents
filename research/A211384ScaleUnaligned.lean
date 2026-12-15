import A211384ScaleCancel

/-!
# Descent via a common divisor of the three predecessor terms

Write n=dp, p an odd prime, U=a(n)/a(p), K=a(d), Y=a(d−1), G=K−Y.
Let h divide Y, a(p−1) and a(n−1). The index d−1 need not divide n−1.
Then U is one modulo h. If K divides U, then (U/K)G is also one
modulo h. In particular U G<K(h+1) forces a unit step at d.

More generally any C with K dividing C U gives (C U/K)G congruent
to C modulo h. Thus either U G≤K or C U G≥K(C+h).
-/

namespace A211384Global
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC A211384Greedy
set_option maxHeartbeats 2000000

variable {d p h C : ℕ}

theorem common_offset (hu : Bad (d*p)) (hp : 3≤p) (hp' : p.Prime)
    (hz : h∣a (p-1)) (hn : h∣a (d*p-1)) :
    mult d p ≡ 1 [MOD h] := by
  have h₀ := (Nat.modEq_zero_iff_dvd.mpr hn).add_right 1
  rw [←hu.2.2.2.2,zero_add,mult_eq] at h₀
  have h₁ := (Nat.modEq_zero_iff_dvd.mpr hz).add_right 1
  rw [←OMA.A211384.prime_increment _ hp hp',zero_add] at h₁
  have h₂ := h₁.mul_left (mult d p)
  rw [mul_one] at h₂
  exact h₂.symm.trans h₀

theorem scaled_offset (hu : Bad (d*p)) (hd : 2≤d) (hp : 3≤p) (hp' : p.Prime)
    (hy : h∣a (d-1)) (hz : h∣a (p-1)) (hn : h∣a (d*p-1))
    (hv : a d∣C*mult d p) :
    ∃ b, a d*b=C*mult d p ∧ b*(a d-a (d-1)) ≡ C [MOD h] := by
  obtain ⟨b,hb⟩ := hv
  have h₀ := (common_offset hu hp hp' hz hn).mul_left C
  rw [hb,mul_one,mul_comm (a d)] at h₀
  have h₁ := (Nat.modEq_zero_iff_dvd.mpr hy).add_right (a d-a (d-1))
  rw [Nat.add_sub_of_le (increasing.monotone (by omega : d-1≤d)),zero_add] at h₁
  exact ⟨b,hb.symm,(h₁.symm.mul_left b).trans h₀⟩

theorem offset_split (hu : Bad (d*p)) (hd : 2≤d) (hp : 3≤p) (hp' : p.Prime)
    (hy : h∣a (d-1)) (hz : h∣a (p-1)) (hn : h∣a (d*p-1))
    (hc : 0<C) (hv : a d∣C*mult d p) :
    mult d p*(a d-a (d-1))≤a d ∨
    a d*(C+h) ≤ C*mult d p*(a d-a (d-1)) := by
  obtain ⟨b,hb,hm⟩ := scaled_offset hu hd hp hp' hy hz hn hv
  rcases le_or_gt (b*(a d-a (d-1))) C with h₀|h₀
  · have h₁ := Nat.mul_le_mul_left (a d) h₀
    rw [←mul_assoc,hb,mul_assoc,mul_comm (a d)] at h₁
    exact .inl (Nat.le_of_mul_le_mul_left h₁ hc)
  have h₁ := Nat.le_of_dvd (Nat.sub_pos_of_lt h₀) ((Nat.modEq_iff_dvd' h₀.le).mp hm.symm)
  right
  rw [←hb,mul_assoc]
  exact Nat.mul_le_mul_left _ (by omega)

theorem divisibility_descent (hu : Bad (d*p)) (hd : 26≤d) (hc : ¬d.Prime)
    (hp : 3≤p) (hp' : p.Prime)
    (hy : h∣a (d-1)) (hz : h∣a (p-1)) (hn : h∣a (d*p-1))
    (hv : a d∣mult d p) (hg : mult d p*(a d-a (d-1))<a d*(1+h)) :
    Bad d ∧ Earlier (d*p) := by
  have h₀ := offset_split hu (by omega) hp hp' hy hz hn (by decide : 0<1)
    (by rw [one_mul];exact hv)
  rw [one_mul] at h₀
  have h₁ := h₀.resolve_right hg.not_ge
  have h₂ := Nat.le_of_dvd ((by omega : 0<d).trans_le (mult_lower hp'.pos _)) hv
  have h₃ := increasing (by omega : d-1<d)
  have h₄ := Nat.mul_le_mul_right (a d-a (d-1)) h₂
  have h₅ : a d-a (d-1)≤1 := by
    apply Nat.le_of_mul_le_mul_left _ (pos _ (by omega : 0<d))
    rw [mul_one]
    exact h₄.trans h₁
  have h₆ : Bad d := ⟨by omega,hc,by omega,by omega,by omega⟩
  have h₇ : d<d*p := by
    simpa using Nat.mul_lt_mul_of_pos_left (by omega : 1<p) (by omega : 0<d)
  exact ⟨h₆,d,h₇,h₆⟩

theorem cancel_descent (hu : Bad (d*p)) (hd : 26≤d) (hc : ¬d.Prime)
    (hp : 3≤p) (hp' : p.Prime)
    (hy : h∣a (d-1)) (hz : h∣a (p-1)) (hn : h∣a (d*p-1))
    (hs : mult d p < spacing d p*a (p-1)+d)
    (hw : window d p < mult d p+spacing d p*a (p-1))
    (hg : mult d p*M d<a d*(1+h)) :
    Bad d ∧ Earlier (d*p) := by
  exact divisibility_descent hu hd hc hp hp' hy hz hn
    (cancel_product hu (by omega) hp hp' hs hw)
    ((Nat.mul_le_mul_left _ (greedy d (by omega))).trans_lt hg)

end A211384Global
#print axioms A211384Global.offset_split
#print axioms A211384Global.cancel_descent
