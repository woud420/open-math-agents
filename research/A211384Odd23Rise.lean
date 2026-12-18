import A211384Odd23Box

namespace A211384Odd23
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17
open A211384Dual18 A211384Edge18 A211384Bit19
set_option maxHeartbeats 12000000
set_option maxRecDepth 48000
variable {d p q r t k x y z i u v m n : ℕ}


open A211384Reflect19.Aligned

open A211384Tri A211384Odd22
variable {s : ℕ}

theorem localize (hp : p.Prime) (hq : q.Prime) (hp' : 5≤p) (ho : p≤q)
    (hd : 2*d-1=p*q) (hm : a d≤M (p*q)+1) :
    (Low p q ∧ 2500000<q-1 ∧ SmallDrop (2*(q-1)+1)) ∨ Box p q := by
  by_cases he : Low p q
  · exact .inl ⟨he,he.drop ho⟩
  exact .inr (box hp hq hp' ho hd hm he)

theorem decrease (hp : p.Prime) (hq : q.Prime) (hp' : 5≤p) (ho : p≤q)
    (hd : 2*d-1=p*q) (hm : a d≤M (p*q)+1) : Decrease d := by
  rcases localize hp hq hp' ho hd hm with ⟨_,_,r,s,z,hr,hs,hn,hz,hl,h⟩|h
  · have := Nat.mul_le_mul_right q hp'
    exact ⟨r,s,z,hr.elim (by rintro rfl;exact Nat.prime_two)
      (by rintro rfl;exact Nat.prime_three),hs,by omega,hz,by omega,h⟩
  exact h.decrease hp' ho hd

/-- The adjacent even terms suffice to force a large odd modulus. -/
theorem rise_bound (hu : Bad (2*d)) (hd : 3≤d) (hr : mult 2 (d-1)< mult 2 d) :
    (mult 2 d-mult 2 (d-1))*a d+mult 2 (d-1)*(a d-a (d-1))≤M (2*d-1)+1 := by
  have h₀ := greedy (2*d-1) (by omega)
  rw [show 2*d-1-1=2*(d-1) by omega,mult_eq 2 (d-1)] at h₀
  have h₁ := increasing (by omega : d-1<d)
  have h₂ := Nat.mul_le_mul_left (mult 2 (d-1)) h₁.le
  have h₃ := Nat.mul_le_mul_right (a d) hr.le
  rw [←mult_eq 2 d,hu.2.2.2.2] at h₃
  rw [Nat.sub_mul,Nat.mul_sub,←mult_eq 2 d,hu.2.2.2.2]
  omega

theorem rise (hu : Bad (2*d)) (hp : p.Prime) (hq : q.Prime) (hp' : 5≤p) (ho : p≤q)
    (hd : 2*d-1=p*q) (hr : mult 2 (d-1)< mult 2 d) :
    Decrease d ∧
      ((Low p q ∧ 2500000<q-1 ∧ SmallDrop (2*(q-1)+1)) ∨ Box p q) := by
  have h₀ := Nat.mul_le_mul_right q hp'
  have h₁ := rise_bound hu (by omega) hr
  rw [hd] at h₁
  have h₂ := Nat.le_mul_of_pos_left (a d) (Nat.sub_pos_of_lt hr)
  have hm : a d≤M (p*q)+1 := by omega
  exact ⟨decrease hp hq hp' ho hd hm,localize hp hq hp' ho hd hm⟩

end A211384Odd23
#print axioms A211384Odd23.localize
#print axioms A211384Odd23.decrease
#print axioms A211384Odd23.rise_bound
#print axioms A211384Odd23.rise
