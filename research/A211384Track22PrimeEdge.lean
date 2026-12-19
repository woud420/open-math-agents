import A211384Track22PrimeRoute

/-!
# Transferring a prime power to a different pair at the same product
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}


theorem loss_flip (hp : 0<p) (hq : 0<q) (hx : 0<x)
    (hd : t∣lossDiv p q x) : t∣lossDiv q p x := by
  have hm : Q q x∣lossDiv q p x*Q q (p*x) :=
    (residual_spec (q_pos hq hx)).mp (Nat.dvd_refl _)
  apply Nat.dvd_trans hd
  apply (residual_spec (q_pos hp hx)).mpr
  apply Nat.dvd_of_mul_dvd_mul_right (q_pos hq hx)
  rw [Nat.mul_assoc,ratio_swap hx,←Nat.mul_assoc,Nat.mul_comm (Q p x) (Q q x)]
  exact Nat.mul_dvd_mul_right hm _

theorem SideSource.clean_part (hs : SideSource p z t x u)
    (hp : 0<p) (he : u=r*v) : Nat.Coprime t (Q r (p*(v*x))) := by
  have hv := Nat.pos_of_mul_pos_left (show 0<r*v by rw [←he];have := hs.larger;omega)
  have hh := hs.clean
  rw [he,q_mul hv (Nat.mul_pos hp hs.positive),Nat.mul_left_comm v p] at hh
  exact Nat.Coprime.coprime_dvd_right (Nat.dvd_mul_right ..) hh

theorem move_loss (hp : 0<p) (hq : 0<q) (hr : 0<r) (hx : 0<x)
    (hc : Nat.Coprime t (Q r (p*x))) (hd : t^k∣lossDiv p q (r*x))
    (hn : Nat.Coprime t (lossDiv p q x)) :
    t^k∣lossDiv p r (q*x) := by
  apply (hn.pow_left k).dvd_of_dvd_mul_left
  apply (hc.pow_left k).dvd_of_dvd_mul_left
  exact Nat.dvd_trans hd (denominator_split hp hq hr hx)

def PriorAvoids (t n : Nat) :=
  ∀ p q x, Pair p q → 1<x → p*q*x<n → ¬t∣lossDiv p q x

theorem shift_loss (ha : PriorAvoids t (p*q*(r*x))) (hp : Pair p q)
    (hr : IsPrime r) (hx : 1<x) (ht : IsPrime t)
    (hc : Nat.Coprime t (Q r (p*x))) (hd : t^k∣lossDiv p q (r*x)) :
    t^k∣lossDiv p r (q*x) := by
  have h₁ := hp.left.large
  have h₂ := hp.right.large
  have h₃ := hr.large
  apply move_loss (by omega) (by omega) (by omega) (by omega) hc hd
  apply ht.coprime_of_not_dvd
  exact ha p q x hp hx (Nat.mul_lt_mul_of_pos_left (lt_index h₃ (by omega))
    (Nat.mul_pos (by omega) (by omega)))

end A211384Rounding
#print axioms A211384Rounding.loss_flip
#print axioms A211384Rounding.SideSource.clean_part
#print axioms A211384Rounding.move_loss
#print axioms A211384Rounding.shift_loss
