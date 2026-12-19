import A211384Track22JointFixedBetterPack

/-!
# A five-halves transfer at every wide gap
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

theorem Prior.fixed_wider_gap (h : Prior n) (hp : 41≤p) (hp' : p≤47)
    (hx : 10000≤x) (ht : 2*(p*x)+100≤t) (hn : 2*(p*t)<n)
    (hc : Q 2 x≤b) (hf : Q 2 (p*x)≤b) (hh : Q 2 t≤b) (hg : Q 2 (p*t)≤b) :
    Q p x^5≤b^23*Q p t^2 := by
  have h₁ := Nat.mul_le_mul_right t hp
  have h₂ := Nat.mul_le_mul_right x hp
  have h₃ := Nat.mul_le_mul_right x hp'
  obtain ⟨y,hy,hy',hz,ha⟩ := h.off_five_five (by omega) ht
    (by omega : 5*(p*x)+100≤24*(5*(2*x))) (by omega) hh
  have h₄ := h.off_five_steps (by omega : 1<2*x) hy (by omega) (by omega) hf hh hz
    (by rw [Nat.pow_one];omega : y≤5^(0+1)*(2*x))
  rw [Nat.pow_one] at h₄
  have h₅ := Nat.mul_le_mul_right (a x) hc
  rw [quot] at h₅
  have h₆ := Nat.le_trans ha (Nat.mul_le_mul_left _ (Nat.le_trans h₄
    (Nat.mul_le_mul_left _ h₅)))
  have h₇ : Q p x≤b^4*(Q 2 ((t+1)/2)*Q 3 ((t+2)/3)) := by
    apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<x))
    rw [quot]
    apply Nat.le_trans h₆
    rw [show 4=2+2 by decide,Nat.pow_add,Nat.pow_two]
    exact Nat.le_of_eq (by ac_rfl)
  have h₈ := Nat.pow_le_pow_left h₇ 5
  rw [Nat.mul_pow,←Nat.pow_mul] at h₈
  have h₉ := Nat.mul_le_mul_right (a (p*t)) hg
  rw [quot] at h₉
  have h₁₀ := Nat.le_trans (h.fixed_pack_5 (by omega : 10000≤t) (by omega) hh)
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_trans (term_mono (by omega)) h₉) 2))
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (positive (by omega : 0<t)) (n:=2))
  apply Nat.le_trans (Nat.mul_le_mul_right _ h₈)
  rw [Nat.mul_assoc,Nat.mul_assoc _ (Q p t ^2),←Nat.mul_pow,quot,show 23=4*5+(1+2) by decide,
    Nat.pow_add,Nat.mul_assoc (b^(4*5)),Nat.pow_add b 1,Nat.pow_one,Nat.mul_assoc b,←Nat.mul_pow]
  exact Nat.mul_le_mul_left _ h₁₀

end A211384Rounding
#print axioms A211384Rounding.Prior.fixed_wider_gap
