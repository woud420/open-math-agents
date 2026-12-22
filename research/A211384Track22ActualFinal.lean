import A211384Track22ActualLarge

/-!
# Locating the missing factors at each deletion from the predecessor
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open PowerLoss

def extraFactor (j v d : ℕ) := Q j d / Nat.gcd (Q j d) (Q v d)

theorem extra_dvd (hd : 0 < d) (j v : ℕ) (hv : 0 < v) :
    extraFactor j v d ∣ Q j (v*d) := by
  apply reduced_dvd (q_pos hv hd)
  apply Nat.dvd_of_mul_dvd_mul_right (positive hd)
  rw [quot,Nat.mul_assoc,quot,quot]
  exact divides (Nat.mul_dvd_mul_left _ (Nat.dvd_mul_left ..))

theorem extra_square (hp : p.Prime) (hl : 3 ≤ p) (he : a (p^2)=a p^2)
    (hv : v*d=p-1) (hj : j ∣ p+1) :
    extraFactor j v d ∣ a (p-1)+2 ∧ Nat.gcd (extraFactor j v d) (a (p-1)) ∣ 2 := by
  have hd : 0 < v*d := by omega
  have hf := extra_dvd (Nat.pos_of_mul_pos_left hd) j v (Nat.pos_of_mul_pos_right hd)
  rw [hv] at hf
  have hc := hf.trans ((quotient_dvd (by omega : 0 < p-1) hj).trans
    (dvd_of_eq (rows_end hp hl he).2))
  rw [prime_step (prime_iff.mpr hp) hl, Nat.add_assoc] at hc
  have hg := Nat.dvd_sub ((Nat.gcd_dvd_left _ _).trans hc)
    (Nat.gcd_dvd_right (extraFactor j v d) (a (p-1)))
  rw [Nat.add_sub_cancel_left] at hg
  exact ⟨hc,hg⟩

theorem double_deleted (hp : p.Prime) (hl : 3 ≤ p) (he : a (p^2)=a p^2)
    (hv : v*d=p-1) (ho : 2 < v) :
    2*d < p-1 ∧ extraFactor 2 v d ∣ a (p-1)+2 ∧
      Nat.gcd (extraFactor 2 v d) (a (p-1)) ∣ 2 := by
  have he' := orbit_even_pred (prime_iff.mpr hp) hl
  have ht := Nat.pos_of_mul_pos_left (show 0 < v*d by omega)
  exact ⟨(Nat.mul_lt_mul_of_pos_right ho ht).trans_eq hv,extra_square hp hl he hv (by omega)⟩

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.extra_dvd
#print axioms A211384Rounding.LastFall.extra_square
#print axioms A211384Rounding.LastFall.double_deleted
