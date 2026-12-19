import A211384Track22OffsetLSevenMiddle

/-!
# The pair estimate when a low third is available before the final doubling
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem Prior.off_seven_short (h : Prior n) (hp : 61≤p) (hq : p≤67) (hy : 10000≤y)
    (hz : 2*y+100≤z) (ht : 6*(p*z)+100≤t) (hn : 2*(p*t)<n)
    (hf : Q 2 y≤b) (hg : Q 2 (p*y)≤b) (hh : Q 2 z≤b) (hi : Q 2 (p*z)≤b)
    (hu : Q 2 ((t-1)/3)≤b) (hj : Q 2 t≤b) (hk : Q 2 (p*t)≤b) :
    Q p y^2*Q p z≤b^18*Q p t := by
  have hpz := Nat.mul_le_mul_right z hp
  have hpt := Nat.mul_le_mul_right t hp
  have ha := h.off_seven_middle hp hq hy hz ht (by omega) hf hg hi hu hj
  have hb := h.off_six_last (by omega) hq (by omega) (by omega) (by omega) hh hi hj
  have hc := h.off_seven_pack (by omega) (by omega) hj
  have hd := Nat.mul_le_mul ha hb
  rw [Nat.mul_mul_mul_comm,←Nat.pow_add] at hd
  have he := Nat.mul_le_mul_right (a (p*t)) hk
  rw [quot] at he
  have hs := Nat.le_trans hc (Nat.mul_le_mul_left _ (Nat.le_trans (term_mono (by omega)) he))
  apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<t))
  apply Nat.le_trans (Nat.mul_le_mul_right _ hd)
  rw [Nat.mul_assoc (b^(12+4)),Nat.mul_assoc (b^18),quot,
    show 18=(12+4)+2 by decide,Nat.pow_add b (12+4),Nat.mul_assoc (b^(12+4))]
  rw [Nat.pow_two b, Nat.mul_assoc b]
  exact Nat.mul_le_mul_left _ hs

end A211384Rounding
#print axioms A211384Rounding.Prior.off_seven_short
