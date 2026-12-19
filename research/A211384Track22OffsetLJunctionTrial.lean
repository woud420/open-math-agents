import A211384Track22OffsetLJunctionPush
import A211384Track22JointFixedAdjacent

/-!
# Only the two exceptional interior primes can define a short gap
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

variable {A s : Nat} {l : List Nat}


structure OffJunction (n b p A t : Nat) extends SingleSet n b p A where
  trial : SpreadTrial n b (p*A) t 0
  large : 10000≤t
  bound : p≤t
  res : p%3=1
  color : ∃ q r s, Factor A q ∧ Factor A r ∧ Factor A s ∧
    p<q ∧ q<r ∧ r< s ∧ q%3=2 ∧ r%3=2

theorem OffJunction.limit (f : OffJunction n b p A t) (hd : Removed p A d)
    (hy : Removed p A y) (ht : 24*t*t≤d) (hl : d<y) (hv : y≤6*d)
    (hq : Factor A q) (hs : Factor A s) (hr : q< s) (he : q%3=2) :
    A=q*d ∨ A=q*y := by
  have ht' := f.large
  have hp := f.lo
  have hu := Nat.le_mul_of_pos_right (24*t) (by omega : 0<t)
  have hh := f.trial.multiple (Nat.mul_dvd_mul_left p hd.dvd) (Nat.mul_dvd_mul_left p hy.dvd)
    (Nat.mul_lt_mul_of_pos_left (hy.lt f.pos) (by omega)) (by
      have := Nat.le_mul_of_pos_left d (by omega : 0<p);omega) (by omega) hl hv
  obtain ⟨i,hi,_,hd'⟩ := hd
  obtain ⟨j,hj,_,hy'⟩ := hy
  have h₁ := fixed_cmp f.pos hd' hy' hl
  by_cases h₂ : q=i
  · exact .inl (by rwa [h₂])
  by_cases h₃ : q=j
  · exact .inr (by rwa [h₃])
  obtain ⟨m,hm⟩ := factor_of_other hq hd' hi h₂
  obtain ⟨k,hk⟩ := factor_of_other hq hy' hj h₃
  have h₄ := hq.prime.large
  have h₅ := Nat.pos_of_mul_pos_left (by omega : 0<q*m)
  have h₆ : q≤6*m := by
    by_cases hs' : s=i
    · have h₇ : i≤6*j := by
        apply Nat.le_of_mul_le_mul_right _ (by omega : 0<d)
        rw [Nat.mul_assoc,Nat.mul_left_comm 6 j]
        exact Nat.le_trans (Nat.le_of_eq (hd'.symm.trans hy')) (Nat.mul_le_mul_left _ hv)
      have := Nat.le_of_dvd h₅ (factor_of_other (show Factor d j from
        ⟨hj,factor_of_other ⟨hj,y,hy'⟩ hd' hi (by omega)⟩) hm hq.prime (by omega))
      omega
    have := Nat.le_of_dvd h₅ (factor_of_other (show Factor d s from
      ⟨hs.prime,factor_of_other hs hd' hi hs'⟩) hm hq.prime (by omega))
    omega
  have h₇ : 2*t≤m := by
    apply Nat.le_of_not_gt
    intro h
    have := Nat.mul_lt_mul_of_lt_of_lt (by omega : q<12*t) h
    rw [←Nat.mul_assoc,Nat.mul_right_comm 12 t 2,show 12*2=24 by decide] at this
    omega
  have h₈ := Nat.lt_of_mul_lt_mul_left (by omega : q*m<q*k)
  have h₉ : k≤6*m := Nat.le_of_mul_le_mul_left
    (by rw [Nat.mul_left_comm q 6];omega : q*k≤q*(6*m)) (by omega)
  have h₁₀ : m∣A := Nat.dvd_trans (by rw [hm];exact Nat.dvd_mul_left .. : m∣d) ⟨i,by rw [hd',Nat.mul_comm]⟩
  have h₁₁ : k∣A := Nat.dvd_trans (by rw [hk];exact Nat.dvd_mul_left .. : k∣y) ⟨j,by rw [hy',Nat.mul_comm]⟩
  have h₁₂ := Nat.le_mul_of_pos_left k (by omega : 0<q)
  have h₁₃ := lt_index hj.large (by omega : 0<y)
  have h₁₄ := f.trial.multiple (Nat.mul_dvd_mul_left p h₁₀) (Nat.mul_dvd_mul_left p h₁₁)
    (Nat.mul_lt_mul_of_pos_left (by omega) (by omega)) (by
      have := Nat.le_mul_of_pos_left m (by omega : 0<p);omega) (by omega) h₈ h₉
  rw [hk,Nat.mul_left_comm,Nat.mul_mod,he,h₁₄] at hh
  omega

end A211384Rounding
#print axioms A211384Rounding.OffJunction.limit
