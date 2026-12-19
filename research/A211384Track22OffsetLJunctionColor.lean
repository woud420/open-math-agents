import A211384Track22OffsetLJunctionBill

/-!
# Any short gap is unique and all other interior centers have a low third
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

variable {A s : Nat} {l : List Nat}


theorem OffJunction.pale (f : OffJunction n b p A t) (hd : Removed p A d)
    (hy : Removed p A y) (ht : 24*t*t≤d) (hl : d<y) (hv : y≤6*d)
    (hx : Removed p A x) (hz : Removed p A z) (hl' : x<z)
    (hne : z≠d) (hne' : z≠y) : (p*z)%3=1 := by
  obtain ⟨s,hs,_,hh⟩ := hx
  obtain ⟨q,hq,_,he⟩ := hz
  have h₀ := fixed_cmp f.pos hh he hl'
  have h₁ := f.trial.one
  rw [he,Nat.mul_left_comm] at h₁
  have h₂ := row_inverse h₁
  have h₃ := f.trial.unit (Nat.dvd_mul_left_of_dvd (show q∣A from ⟨_,he⟩) p)
  by_cases h : q%3=1
  · omega
  exfalso
  have h₄ := hq.large
  rcases f.limit hd hy ht hl hv ⟨hq,z,he⟩ ⟨hs,x,hh⟩ h₀ (by omega) with h'|h'
  · exact hne (Nat.mul_left_cancel (by omega : 0<q) (he.symm.trans h'))
  exact hne' (Nat.mul_left_cancel (by omega : 0<q) (he.symm.trans h'))

theorem OffJunction.close (f : OffJunction n b p A t) (hd : Removed p A d)
    (hy : Removed p A y) (ht : 24*t*t≤d) (hl : d<y) (hv : y≤6*d)
    (hq : Factor A q) (hr : Factor A r) (hs : Factor A s)
    (hu : q<r) (hw : r< s) (he : q%3=2) (he' : r%3=2) :
    A=q*y ∧ A=r*d := by
  have h₀ := f.limit hd hy ht hl hv hq hr hu he
  have h₁ := f.limit hd hy ht hl hv hr hs hw he'
  have hh := f.large
  have := Nat.le_mul_of_pos_right (24*t) (by omega : 0<t)
  have := Nat.mul_lt_mul_of_pos_right hu (by omega : 0<d)
  have := Nat.mul_lt_mul_of_pos_right hu (by omega : 0<y)
  have := Nat.mul_lt_mul_of_pos_left hl (by omega : 0<r)
  omega

theorem OffJunction.before_short (f : OffJunction n b p A t) (hx : Removed p A x)
    (hd : Removed p A d) (hy : Removed p A y)
    (ht : 24*t*t≤x) (hl : x<d) (hu : d<y) (hv : y≤6*d) : 6*x<d := by
  obtain ⟨q,r,s,hq,hr,hs,_,h₁,h₂,h₃,h₄⟩ := f.color
  have hh := f.close hd hy (by omega) hu hv hq hr hs h₁ h₂ h₃ h₄
  apply Nat.lt_of_not_ge
  intro he
  have hg := f.close hx hd ht hl he hq hr hs h₁ h₂ h₃ h₄
  have := Nat.mul_lt_mul_of_pos_left hu (by have := hq.prime.large;omega : 0<q)
  omega

end A211384Rounding
#print axioms A211384Rounding.OffJunction.pale
#print axioms A211384Rounding.OffJunction.close
#print axioms A211384Rounding.OffJunction.before_short
