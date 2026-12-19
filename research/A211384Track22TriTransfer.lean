import A211384Track22TriShift

/-!
# Packing the two endpoint quotients and a power of an odd quotient
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem Prior.tri_endpoints (h : Prior n) (hp : 17≤p.log2) (hl : p<q) (hk : q<r)
    (hq : 1<q) (hn : 600002*(600002*(q*r))<n) :
    triFee p q r*a (q*r)≤a (600002*(600002*(q*r))) := by
  obtain ⟨h₁,h₂,_⟩ := tri_end_fit hp hq
  obtain ⟨h₃,h₄,_⟩ := tri_end_fit hp (by omega : 1<r)
  have h₅ := Nat.mul_le_mul_right r (Nat.le_of_lt hl)
  have h₆ := Nat.mul_le_mul_left p (Nat.le_of_lt hk)
  have h₇ := Nat.le_mul_of_pos_left r (by omega : 0<q)
  have ha := h.tri_move (by decide : 0<300001) (by decide) h₁ (by omega : 0<q*r)
    (by omega : 300001*(q*r+triEnd p q)≤600002*(q*r)) (by omega)
  have hb := h.tri_move (by decide : 0<300001) (by decide) h₃
    (by omega : 0<600002*(q*r)) (by omega) hn
  rw [triFee,Nat.mul_comm (Q 300001 (triEnd p q)),Nat.mul_assoc]
  exact Nat.le_trans (Nat.mul_le_mul_left _ ha) hb

theorem tri_room (hp : 2^(56*t+40)≤p) (hz : z≤y) (hu : u^m≤2^(56*t)) :
    u^m*(600002*(600002*y)+z)≤p*y := by
  have hv : 600002*(600002*y)+z≤2^40*y := by
    rw [show (2:Nat)^40=1099511627776 by decide]
    omega
  have hi := Nat.mul_le_mul hu hv
  rw [←Nat.mul_assoc (2^(56*t)),←Nat.pow_add] at hi
  exact Nat.le_trans hi (Nat.mul_le_mul_right _ hp)

theorem Prior.tri_pack (h : Prior n) (hq : 1<q) (hl : p<q) (hk : q<r)
    (hp : 2^(56*t+40)≤p) (hh : 17≤p.log2)
    (hn : 2*(p*(q*r))<n) (hz : 1<z) (hv : z≤q*r) (hu : 0<u)
    (ho : ¬2∣u) (hm : u^m≤2^(56*t)) :
    Q u z^m*triFee p q r≤Q p (q*r) := by
  have hs := tri_room hp hv hm
  have hi := Nat.le_mul_of_pos_left (600002*(600002*(q*r))+z) (Nat.pow_pos hu (n:=m))
  have ha := h.tri_endpoints hh hl hk hq (by omega)
  have hb := h.tri_shift hu ho hz (by omega : 0<600002*(600002*(q*r))) hs (by omega)
  apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<q*r))
  rw [Nat.mul_assoc,quot]
  exact Nat.le_trans (Nat.mul_le_mul_left _ ha) hb

end A211384Rounding
#print axioms A211384Rounding.Prior.tri_endpoints
#print axioms A211384Rounding.tri_room
#print axioms A211384Rounding.Prior.tri_pack
