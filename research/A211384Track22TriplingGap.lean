import A211384Track22FiveQR

/-!
# Transferring tripling between divisors of a low odd multiple of three
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}


theorem windows_wide (hx : 5≤x) (ht : 6*x≤t ∨ t=5*x) :
    two_windows x (3*x) t := by
  rcases ht with ht|ht
  · let u := (3*x+1)/2
    have hu : 3*x≤2*u ∧ 2*u≤3*x+1 := by unfold u;omega
    by_cases he : 4*u≤t
    · obtain ⟨k,hk,hh,hl,hv⟩ := two_odd_above (by omega : 0<u) he
      exact ⟨u,u,k,2*k+1,by omega,by omega,hk,by omega,hh,by omega,
        by omega,by omega,by omega,by omega,hl,by rw [Nat.add_mul,Nat.mul_assoc];omega,hv⟩
    exact ⟨u,u,5,11,by omega,by omega,by omega,by omega,by omega,by omega,
      by omega,by omega,by omega,by omega,by omega,by omega,by omega⟩
  exact ⟨2*x,2*x,3,7,by omega,by omega,by omega,by omega,by omega,by omega,
    by omega,by omega,by omega,by omega,by omega,by omega,by omega⟩

structure LowThree (n b x : Nat) : Prop where
  prior : Prior n
  odd : ¬2∣x
  below : 2*(3*x)<n
  low : Q 2 (3*x)≤b

theorem LowThree.pos (h : LowThree n b x) : 0<x := by have := h.odd;omega

theorem LowThree.part (h : LowThree n b x) (hd : d∣x) : LowThree n b d := by
  have ho : ¬2∣d := fun e => h.odd (Nat.dvd_trans e hd)
  have hh := Nat.le_of_dvd h.pos hd
  have hn := h.below
  refine ⟨h.prior,ho,by omega,Nat.le_trans (h.prior.odd_divisor
    (by omega : 1<3*d) ?_ (Nat.mul_dvd_mul_left 3 hd) hn) h.low⟩
  have := h.odd
  omega

theorem LowThree.base_low (h : LowThree n b x) (hx : 1<x) : Q 2 x≤b :=
  Nat.le_trans (h.prior.scale twoPrime hx (by decide : 0<3)
    (.inr (by decide)) h.below) h.low

theorem LowThree.wide (h : LowThree n b x) (hd : d∣x) (hy : y∣x)
    (hl : 5≤d) (ht : 6*d≤y ∨ y=5*d) : Q 3 d*Q 3 d≤b^5*Q 3 y := by
  have h₁ := h.part hd
  have h₂ := h.part hy
  exact h.prior.amplify (by omega) h₂.pos h₂.below (h₁.base_low (by omega)) h₁.low
    (by omega) h₂.low (windows_wide hl ht)

end A211384Rounding
#print axioms A211384Rounding.windows_wide
#print axioms A211384Rounding.LowThree.part
#print axioms A211384Rounding.LowThree.base_low
#print axioms A211384Rounding.LowThree.wide
