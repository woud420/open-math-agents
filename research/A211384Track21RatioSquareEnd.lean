import A211384Track21RatioSquareLower

/-!
# Descent at an odd product with a repeated prime
-/
namespace A211384Track20
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17 Finset
open A211384Dual18 A211384Edge18
set_option maxHeartbeats 22500000
set_option maxRecDepth 48000
variable {N n p q r d u v z m x y t k C H i B : ℕ}

open A211384Bit19
open A211384Reflect19
variable {l V s : ℕ}


theorem odd_square_restrictions (he : ¬Decrease N) (ht : p*q*p<N)
    (hp : p.Prime) (hq : q.Prime) (ho : ¬2∣p) (ho' : ¬2∣q)
    (hj : 2*a (p*q*p-1)<a (p*q*p)) :
    2236<p ∧ 3*a p<2*a (p+1) ∧
    (a (p+1)=M (p+1) ∨ a (p+1)=2*M (p+1)) ∧
    (∀ r k : ℕ, r.Prime → p+1≠r^k) ∧
    (∀ r s : ℕ, r.Prime → s.Prime → p+1≠r*s) := by
  have hl := flat_square_lower he ht hp hq ho ho' hj
  have h₀ : 2236<p := by
    by_contra! hh
    have := Nat.mul_le_mul hh hh
    omega
  obtain ⟨hg,hm,hn,hs⟩ := odd_square_jump he ht hp hq ho ho' hj
  refine ⟨h₀,hg,hm,hn,?_⟩
  intro r s hr hs' h
  have h₁ := hs r s hr hs' h
  have h₂ := hs s r hs' hr (h.trans (mul_comm ..))
  have h₃ := Nat.prime_two.dvd_mul.mp (show 2∣r*s by omega)
  rcases h₃ with h₃|h₃
  · have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hr).mp h₃
    rw [←this] at h
    omega
  have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hs').mp h₃
  rw [←this] at h
  omega

theorem First.odd_square_descent (h : First p q z)
    (hx : x.Prime) (hy : y.Prime) (he : z=x*y*x) (ho : ¬2∣z)
    (hr : 2*upperG p q z≤factorG p q z) (hp : narrow p z) (hq : narrow q z)
    (hw : x≤2236 ∨ 2*a (x+1)≤3*a x ∨ 3*M (x+1)≤a (x+1) ∨
      (∃ r k : ℕ, r.Prime ∧ x+1=r^k) ∨ (∃ r s : ℕ, r.Prime ∧ s.Prime ∧ x+1=r*s)) :
    Bad z ∧ Earlier (p*q*z) := by
  have hx' : ¬2∣x := by intro hh; rw [he] at ho;exact ho (dvd_mul_of_dvd_right hh _)
  have hy' : ¬2∣y := by
    intro hh
    rw [he] at ho
    exact ho (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hh _) _)
  have hz : 26≤z := by
    rw [he]
    exact (by decide : 26≤3*3*3).trans (Nat.mul_le_mul
      (Nat.mul_le_mul (by have := hx.two_le;omega : 3≤x) (by have := hy.two_le;omega : 3≤y))
      (by have := hx.two_le;omega))
  have hc : ¬z.Prime := by
    intro hh
    have h₁ : x∣z := by rw [he];exact dvd_mul_left ..
    have := (Nat.prime_dvd_prime_iff_eq hx hh).mp h₁
    have h₂ := Nat.mul_le_mul_right x (Nat.mul_le_mul hx.two_le hy.two_le)
    omega
  apply (h.ratio_descent hz hc hr hp hq).resolve_right
  intro hh
  have h₀ : 1<p*q := h.hp.one_lt.trans_le (Nat.le_mul_of_pos_right p h.hq.pos)
  have h₁ : z<p*q*z := by simpa using Nat.mul_lt_mul_of_pos_right h₀ (show 0<z by omega)
  obtain ⟨hl,hg,hm,hn,hs⟩ := odd_square_restrictions h.prior (he.symm.trans_lt h₁)
    hx hy hx' hy' (by rw [←he];exact hh.2.1)
  have := pos _ (Nat.succ_pos x)
  rcases hw with hw|hw|hw|⟨r,k,hr,hw⟩|⟨r,s,hr,hs',hw⟩
  · omega
  · omega
  · omega
  · exact hn r k hr hw
  exact hs r s hr hs' hw

end A211384Track20
#print axioms A211384Track20.odd_square_restrictions
#print axioms A211384Track20.First.odd_square_descent
