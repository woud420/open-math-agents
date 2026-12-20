import A211384Track22FiniteCofaceForwardFourth
import A211384Track22CofaceForwardMixed

/-!
# Every odd deletion fits after a single doubling correction
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Prior.forward_odd (h : Prior n) (hw : w<n) (ht : TieLeast p (p*x))
    (hs : SmallFour (p*x)) (hx : 0<x) (hp : 3≤p)
    (hd : 3*(p*x)≤4*w) (hi : Removed p x i) :
    Q p i^2*a i≤Q 2 x*a w := by
  have hi' := lt_of_lt_of_le ht.1.large (ht.large hs hx hi)
  obtain ⟨r,hr,hne,he⟩ := hi
  have h₀ := ht.2 r ⟨hr,Nat.dvd_mul_left_of_dvd (show r∣x from ⟨i,he⟩) _⟩
  have h₁ := odd_prime_not_even ht.1 hp
  have h₂ := odd_prime_not_even hr (by omega)
  have h₃ := Nat.mul_le_mul_right x hp
  have ha := h.scale twoPrime hi' (Nat.zero_lt_of_lt hr.large) (.inr h₂)
    (by rw [←he];omega)
  rw [←he] at ha
  rw [he] at hd
  by_cases hl : 4*p≤3*r
  · have hu := Nat.mul_le_mul_left p (Nat.mul_le_mul_right i hl)
    rw [Nat.mul_assoc 4,Nat.mul_assoc 3,Nat.mul_left_comm p 4,Nat.mul_left_comm p 3] at hu
    exact le_trans (h.forward_square hw hi' ht.1.large h₁ (by omega))
      (Nat.le_mul_of_pos_left _ (q_pos (by decide) hx))
  obtain ⟨u,v,hu,hv,ho,h₄,h₅,h₆⟩ := forward_coeff (by omega : 5≤p) (by omega : p+2≤r)
  have hb := Nat.mul_le_mul_right i h₆
  rw [Nat.mul_assoc 4,Nat.mul_assoc 3,Nat.mul_assoc p] at hb
  exact le_trans (h.forward_mixed hw hi' hu hv ho h₄ h₅ (by omega))
    (Nat.mul_le_mul_right _ ha)

theorem Prior.forward_odd_small (h : Prior n) (hw : w<n) (ht : TieLeast p (p*x))
    (hs : SmallFour (p*x)) (hx : 0<x) (hp : 3≤p)
    (hd : 3*(p*x)≤4*w) (hi : Removed p x i) (he : 4*(p*i)≤3*x) :
    Q p i^2*a i≤a w := by
  have hi' := lt_of_lt_of_le ht.1.large (ht.large hs hx hi)
  have hu := Nat.mul_le_mul_left p he
  rw [Nat.mul_left_comm p 4,Nat.mul_left_comm p 3] at hu
  exact h.forward_square hw hi' ht.1.large (odd_prime_not_even ht.1 hp) (by omega)

end A211384Rounding
#print axioms A211384Rounding.Prior.forward_odd
#print axioms A211384Rounding.Prior.forward_odd_small
