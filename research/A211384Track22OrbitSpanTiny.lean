import A211384Track22OrbitSpan

/-!
# Four intervening positions suffice to control a long prefix of doubling quotients
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.orbit_tiny (h : Prior n) (hh : 2*c<n)
    (hu : c=r*u) (hv : c=s*v) (hr : ¬2∣r) (hs : ¬2∣s) (hl : 40≤u)
    (ht : v≤2*u) (hk : u+4≤v) (hd : 1<d) (he : 24*d≤u) :
    Q 2 d≤Q 2 c^4 := by
  have hr' : 0<r := by omega
  have hs' : 0<s := by omega
  have hv' := Nat.le_mul_of_pos_left v hs'
  have h₁ := h.row (by decide : 0<2) hr' (by omega : 1<u) (.inr hr) (by rw [←hu];exact hh)
  have h₂ := h.row (by decide : 0<2) hs' (by omega : 1<v) (.inr hs) (by rw [←hv];exact hh)
  rw [←hu] at h₁
  rw [←hv] at h₂
  obtain ⟨x,hx,hh',hb⟩ := h.spacing hl hk ht (by omega : 2*v<n) h₁ h₂
  obtain ⟨j,hj,ho,ha,hb'⟩ := odd_above (by omega : 0<d) (by omega : 0<x)
  have h₃ := h.row (by decide : 0<2) hj hd (.inr ho) (by omega)
  apply Nat.le_trans h₃
  apply Nat.le_of_mul_le_mul_right _ (positive (Nat.mul_pos hj (by omega : 0<d)))
  rw [quot,show Q 2 c^4=Q 2 c*Q 2 c*(Q 2 c*Q 2 c) by
    rw [show (4:Nat)=2+2 by decide,Nat.pow_add,Nat.pow_two]]
  have h₄ := Nat.mul_le_mul hb (term_mono ha)
  rw [quot] at h₄
  exact Nat.le_trans (term_mono (by omega)) h₄

end A211384Rounding
#print axioms A211384Rounding.Prior.orbit_tiny
