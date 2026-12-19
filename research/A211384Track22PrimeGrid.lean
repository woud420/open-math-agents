import A211384Track22PrimeChain

/-!
# A first reduced denominator propagates across both sets of removed primes
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}


theorem PriorAvoids.first (h : PriorAvoids t (p*q*z)) (hp : Pair p q) :
    FirstSupport p q z t := by
  intro w hw _ hl
  have h₁ := hp.left.large
  have h₂ := hp.right.large
  exact h p q w hp hw (Nat.mul_lt_mul_of_pos_left hl (Nat.mul_pos (by omega) (by omega)))

theorem loss_cross {s : Nat} (ha : PriorAvoids t (p*q*(r*(s*w))))
    (hp : Pair p q) (hr : IsPrime r) (hs : IsPrime s) (hn : p≠r)
    (hw : 0<w) (ht : IsPrime t) (hd : t^k∣lossDiv p q (r*(s*w)))
    (h₁ : Nat.Coprime t (Q r (p*(s*w)))) (h₂ : Nat.Coprime t (Q s (q*(r*w)))) :
    t^k∣lossDiv r s (p*(q*w)) := by
  have hu := hp.left.large
  have hv := hp.right.large
  have h₃ := hr.large
  have h₄ := hs.large
  have hx := lt_index h₄ hw
  have hy := lt_index hv hw
  have hz := Nat.mul_pos (by omega : 0<s) hw
  have h₅ := shift_loss ha hp hr (by omega) ht h₁ hd
  have h₆ := loss_flip (by omega : 0<p) (by omega : 0<r)
    (Nat.mul_pos (by omega : 0<q) hz) h₅
  rw [Nat.mul_left_comm q s] at h₆
  have he : p*q*(r*(s*w))=r*p*(s*(q*w)) := by ac_rfl
  rw [he] at ha
  rw [Nat.mul_left_comm q r] at h₂
  exact shift_loss ha ⟨hr,hp.left,by omega⟩ hs (by omega) ht h₂ h₆

theorem sources_grid {s : Nat} (ha : PriorAvoids t (p*q*z)) (hp : Pair p q)
    (hl : SideSource p z t x u) (hg : SideSource q z t y v) (hz : 0<z)
    (ht : IsPrime t) (hd : t^k∣lossDiv p q z)
    (hr : IsPrime r) (hs : IsPrime s) (h₁ : r∣u) (h₂ : s∣v) (he : z=r*(s*w)) :
    t^k∣lossDiv r s (p*(q*w)) := by
  have hu := hp.left.large
  have hv := hp.right.large
  have h₃ := hr.large
  have h₄ := hs.large
  have hx := hl.clean_prime (by omega : 0<p) h₁ (by omega) he
  have hy := hg.clean_prime (by omega : 0<q) h₂ (by omega)
    (he.trans (Nat.mul_left_comm r s w))
  have hn : p≠r := fun h => hl.missing (h.symm ▸ h₁)
  subst z
  exact loss_cross ha hp hr hs hn (Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_left hz))
    ht hd hx hy

end A211384Rounding
#print axioms A211384Rounding.PriorAvoids.first
#print axioms A211384Rounding.loss_cross
#print axioms A211384Rounding.sources_grid
