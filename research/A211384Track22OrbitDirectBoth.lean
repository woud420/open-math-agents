import A211384Track22OrbitDirectStep

/-!
# Any two cancelling quotients may be combined at the same earlier index
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem orbit_direct_both (hd : d ∣ n) (ht : t ∣ n) (hi : j+1 ∣ n-1)
    (hn : 1 < n) (hj : 2 ≤ j) (hs : a n=a (n-1)+1)
    (hk : 0 < k) (hc : c ≤ k) (he : a d=k*a j+c)
    (hu : 0 < u) (hv : v ≤ u) (hw : a t=u*a j+v)
    (h₁ : a (j+1) ∣ (k-c)*Q (n/d) d+1)
    (h₂ : a (j+1) ∣ (u-v)*Q (n/t) t+1)
    (hb : Nat.gcd (a (j+1)) (Nat.gcd k u)*modulus (j+1) ≤ a (j+1)) :
    a (j+1)=a j+1 := by
  have h₃ := (orbit_direct_full hd hi hn (by omega) hs hk hc he).mp h₁
  have h₄ := (orbit_direct_full ht hi hn (by omega) hs hu hv hw).mp h₂
  have he' := positive (by omega : 0 < j+1)
  have h₅ := Nat.dvd_gcd ((residual_spec he').mp h₃) ((residual_spec he').mp h₄)
  rw [Nat.gcd_mul_left] at h₅
  have hg := step_le (by omega : 3 ≤ j+1)
  rw [Nat.add_sub_cancel] at hg
  exact orbit_direct_budget (increases j) ((residual_spec he').mpr h₅) hg hb

end A211384Rounding
#print axioms A211384Rounding.orbit_direct_both
