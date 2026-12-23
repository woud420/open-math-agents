import A211384Track22ActualNeighborBalance

/-!
# A congruence test for descent at either lower index
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open PowerLoss

theorem spaced_step (hx : 26 ≤ x) (hn : x < n) (hc : ¬x.Prime)
    (hb : 0 < b) (hd : b ∣ u*(a x-(a (x-1)+1)))
    (hw : a x-a (x-1) ≤ residual b u) :
    Earlier n := by
  have hl := strict_index (show x-1 < x by omega)
  have ht := (residual_spec (v:=u) hb).mpr (by rw [Nat.mul_comm] at hd;exact hd :
    b ∣ (a x-(a (x-1)+1))*u)
  have he : a x = a (x-1)+1 := by
    by_contra! ha
    have := Nat.le_of_dvd (by omega : 0 < a x-(a (x-1)+1)) ht
    omega
  exact ⟨x,hn,by omega,hc,by omega,by omega,by rw [←a_eq,←a_eq];exact he⟩

theorem neighbor_residue_left (ht : p*x ≤ q*y)
    (hx : 26 ≤ x) (hn : x < n) (hc : ¬x.Prime) (hq : 0 < q) (hy : 0 < y)
    (hd : Q q y ∣ a (q*y)-a (p*x)+Q p x*(a (x-1)+1))
    (hw : a x-a (x-1) ≤ residual (Q q y) (Q p x)) :
    Earlier n := by
  apply spaced_step hx hn hc (q_pos hq hy) _ hw
  have hh := Nat.dvd_sub (show Q q y ∣ a (q*y) by rw [←quot];exact Nat.dvd_mul_right ..) hd
  have hl := term_mono ht
  rw [Nat.mul_sub (Q p x),quot]
  rwa [show a (q*y)-(a (q*y)-a (p*x)+Q p x*(a (x-1)+1)) =
    a (p*x)-Q p x*(a (x-1)+1) by omega] at hh

theorem neighbor_residue_right (ht : p*x ≤ q*y)
    (hy : 26 ≤ y) (hn : y < n) (hc : ¬y.Prime) (hp : 0 < p) (hx : 0 < x)
    (hd : Nat.ModEq (Q p x) (a (q*y)-a (p*x)) (Q q y*(a (y-1)+1)))
    (hw : a y-a (y-1) ≤ residual (Q p x) (Q q y)) :
    Earlier n := by
  apply spaced_step hy hn hc (q_pos hp hx) _ hw
  have hl := term_mono ht
  have ha : Nat.ModEq (Q p x) (a (q*y)) (a (q*y)-a (p*x)) := by
    have hv : Q p x ∣ a (p*x) := by rw [←quot];exact Nat.dvd_mul_right ..
    exact (Nat.modEq_iff_dvd' (Nat.sub_le ..)).mpr (by rwa [Nat.sub_sub_self hl]) |>.symm
  have hh := Nat.mul_le_mul_left (Q q y) (show a (y-1)+1 ≤ a y from
    strict_index (by omega))
  rw [quot] at hh
  rw [Nat.mul_sub (Q q y),quot]
  exact (Nat.modEq_iff_dvd' hh).mp (ha.trans hd).symm

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.spaced_step
#print axioms A211384Rounding.LastFall.neighbor_residue_left
#print axioms A211384Rounding.LastFall.neighbor_residue_right
