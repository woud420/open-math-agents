import A211384Track22FourOddBoth

/-!
# Excluding a large last prime when the first two primes are bounded
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s l : Nat}

theorem Prior.fo_far (h : Prior n) (hf : FoPlan p k m)
    (hp : 7≤p) (hy : 1<y) (hz : 1<z) (hx : 1000000*(2^k*(2*z))≤w)
    (hi : 1<i) (hh : 1000000*i≤w) (hw : 3*w≤y) (hw' : Q 2 w≤b)
    (hg : t+10*(2^k*z)≤3*(p*y) ∨ 3*(p*y)+10*(2^k*z)≤t)
    (ht : 2*(p*y)+10*(2^k*z)≤t) (hn : 2*(p*t)<n)
    (ha : Q 2 z≤b) (hb : Q 2 y≤b) (hc : Q 2 (p*y)≤b) (hd : Q 2 t≤b)
    (hu : Q 2 (p*t)≤b) (hm : Q p t≤b*(Q p y*Q p z)) :
    Q 2 i≤b^(2*k+8) := by
  have h₁ := Nat.mul_le_mul_right y hp
  obtain ⟨d,he⟩ := high_exists (by omega : 1<2*t/3)
  have hs := h.fo_both hf he hp hy hz hx hi hh hw hw' hg ht hn ha hb hc hd
  obtain ⟨w,hw,h₀,h₄⟩ := h.fo_transfer_end hf he (by omega : 2*(p*y)≤t)
    hy (by omega) hn
  have hu' := Nat.mul_le_mul_right (Q 2 i) hm
  rw [Nat.mul_assoc b] at hu'
  have h₅ := Nat.mul_le_mul_right (a t) (Nat.le_trans hu' (Nat.mul_le_mul_left _ hs))
  rw [Nat.mul_right_comm (Q p t),quot,Nat.mul_assoc b,Nat.mul_assoc (b^(2*k+6))] at h₅
  have h₆ := Nat.mul_le_mul_right (a (p*t)) hu
  rw [quot] at h₆
  have h₇ := Nat.le_trans h₅ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h₄))
  have h₈ := Nat.le_trans h₇ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
    (Nat.le_trans (term_mono (by omega : w≤2*(p*t))) h₆)))
  have h₉ := Nat.le_mul_of_pos_left t (by omega : 0<p)
  apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<p*t))
  rw [Nat.mul_comm (Q 2 i),Nat.pow_succ' (n:=2*k+7),Nat.pow_succ' (n:=2*k+6),
    Nat.mul_assoc,Nat.mul_assoc]
  exact Nat.le_trans h₈ (Nat.le_of_eq (by ac_rfl))

end A211384Rounding
#print axioms A211384Rounding.Prior.fo_far
