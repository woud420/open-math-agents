import A211384Track22FinitePowerBalanceGrid

/-!
# Descent at consecutive dividing indices

At x dividing n and x+1 dividing n−1, use the two jumps around x.
The split can use any earlier term a(z), not just a(x−1).
-/

namespace A211384Rounding.PowerLoss

variable {n x y z j k H r : ℕ}

theorem opposite_of_step (hn : a n = a (n-1)+1) (hx : x ∣ n) (hy : y ∣ n-1)
    (hz : z < x) (hk : 0 < k) (ht : k*a x < a y)
    (hs : a n / a x = a z*H+r) :
    Opposite (a x) (a z) (a x-a z) (a n / a x) H r k (a y-k*a x)
      (a (n-1) / a y) := by
  have ha := strict_index hz
  refine ⟨(Nat.add_sub_of_le ha.le).symm,Nat.sub_pos_of_lt ha,
    Nat.sub_pos_of_lt ht,hk,hs,?_⟩
  rw [Nat.add_sub_of_le ht.le,Nat.div_mul_cancel (divides hy),
    Nat.mul_comm,Nat.div_mul_cancel (divides hx),hn]

theorem descent_at_neighbor (h₀ : 1 < n) (hn : a n = a (n-1)+1) (hx : x ∣ n) (hy : y ∣ n-1)
    (hz : z < x) (ht : x < y) (hl : 26 ≤ y) (hc : ¬ y.Prime)
    (hs : a n / a x = a z*H+r)
    (hu : H*(a y-a x)*(a y-a z) < (a y-a x)*r+1+a y)
    (hd : (a y-a x)*r+1 < H*(a y-a x)*(a y-a z)+a y) :
    Earlier n := by
  have ha := strict_index hz
  have hb := strict_index ht
  have ht₀ : 0 < n-1 := by omega
  have b := opposite_of_step hn hx hy hz (k:=1) (by decide)
    (by simpa only [Nat.one_mul] using hb) hs
  have he := b.near (Nat.dvd_refl 1) (Nat.one_dvd _)
  simp only [Nat.one_mul,show a y-a x+(a x-a z) = a y-a z by omega,
    Nat.add_sub_of_le hb.le] at he
  have h₁ := Nat.eq_one_of_dvd_one (he hu hd)
  have h₂ := gap ht.le
  have h₃ := Nat.le_of_dvd ht₀ hy
  refine ⟨y,by omega,by omega,hc,by omega,by omega,?_⟩
  rw [← a_eq,← a_eq,show y-1 = x by omega]
  omega

end A211384Rounding.PowerLoss

#print axioms A211384Rounding.PowerLoss.descent_at_neighbor
