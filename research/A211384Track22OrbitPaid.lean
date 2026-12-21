import A211384Track22OrbitCover

/-!
# An upper bound for the exceptional factor retaining the exact cancelled divisor
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.orbit_paid (h : Peak p q (r*x)) (hp : 60≤p) (hq : 60≤q)
    (hz : 25≤r*x) (hr : 1<r) (hd : Q p (r*x)*k<b*Q p (r*x-1))
    (hk : 0<k) (ht : q*x≤2^t*(r*x-1)) :
    cofaceFree q (r*x) x*Nat.gcd (a (q*x)) (a (r*x))*(k*a (r*x-1))^t≤
      (b*a (3*(r*x-1)))^t*a (r*x-1) := by
  rw [cofaceFree,residual_mul]
  have he : q*x≤q*(r*x) :=
    Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by omega))
  generalize r*x=z at *
  obtain ⟨w,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : z≠0)
  rw [show w.succ-1=w by omega] at hd ht ⊢
  exact h.orbit_cover hp hq (by omega) hd hk he ht

end A211384Rounding
#print axioms A211384Rounding.Peak.orbit_paid
