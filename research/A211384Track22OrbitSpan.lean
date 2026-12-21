import A211384Track22OrbitAfter
import A211384Track22Spacing

/-!
# Every pair of close odd divisors bounds all smaller doubling quotients
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.orbit_span (h : Prior n) (hh : 2*c<n)
    (hu : c=r*u) (hv : c=s*v) (hr : ¬2∣r) (hs : ¬2∣s) (hl : 1<u)
    (ht : v≤2*u) (hd : 1<d) (he : u+2*d≤v) :
    Q 2 d≤Q 2 c^2 := by
  have hr' : 0<r := by omega
  have hs' : 0<s := by omega
  have hv' := Nat.le_mul_of_pos_left v hs'
  have h₁ := h.row (by decide : 0<2) hr' hl (.inr hr) (by rw [←hu];exact hh)
  have h₂ := h.row (by decide : 0<2) hs' (by omega : 1<v) (.inr hs) (by rw [←hv];exact hh)
  rw [←hu] at h₁
  rw [←hv] at h₂
  obtain ⟨j,hj,ho,ha,hb⟩ := odd_above (by omega : 0<d) (by omega : 0<u)
  rw [Nat.pow_two]
  exact Nat.le_trans (h.row (by decide : 0<2) hj hd (.inr ho) (by omega))
    (low_middle (by omega) ht ha (by omega) h₁ h₂)

end A211384Rounding
#print axioms A211384Rounding.Prior.orbit_span
