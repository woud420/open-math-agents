import A211384Track22FourOddResult

/-!
# Squaring a quotient when the ratio between the bases need not be integral
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s l : Nat}

theorem FixPlan.fo_fit (hf : FixPlan p k m) (hh : 1000*(p*p)*r≤t) (hr : p<r) :
      let x := 2^k*(2*r)
    1000*(p*r)≤t ∧ x≤p*r ∧ 9*t≤3*m*t+100*x ∧
      2^k*(3*m*t+100*x+8*p)≤2*(p*t) := by
  let x := 2^k*(2*r)
  have hl := hf.lower
  have hk := hf.room
  have h₁ := Nat.pow_pos (by decide : 0<2) (n:=k)
  have h₂ := Nat.le_mul_of_pos_right p (by omega : 0<p)
  have h₃ := Nat.le_trans (Nat.mul_le_mul_right r (Nat.mul_le_mul_left 1000 h₂)) hh
  rw [Nat.mul_assoc] at h₃
  have h₄ := Nat.mul_le_mul_right r (by omega : 2*2^k≤p)
  rw [Nat.mul_comm 2,Nat.mul_assoc] at h₄
  have h₅ := Nat.mul_le_mul_right t (by omega : 9≤3*m)
  refine ⟨h₃,h₄,Nat.le_trans h₅ (Nat.le_add_right ..),?_⟩
  have h₆ := Nat.le_mul_of_pos_right p (by omega : 0<r)
  have h₇ := Nat.mul_le_mul (by omega : 2^k≤p)
    (by omega : 100*x+8*p≤1000*(p*r))
  rw [Nat.mul_left_comm p 1000,←Nat.mul_assoc p p r,←Nat.mul_assoc 1000] at h₇
  have h₈ := Nat.le_trans h₇ hh
  have hs := hf.slack
  have h₉ := Nat.mul_le_mul_right t (show 3*m*2^k+1≤2*p by omega)
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm (3*m),Nat.mul_assoc,
    Nat.mul_assoc 2 p] at h₉
  change 2^k*(3*m*t+100*x+8*p)≤2*(p*t)
  rw [Nat.add_assoc,Nat.mul_add]
  exact Nat.le_trans (Nat.add_le_add_left h₈ _) h₉


theorem Prior.fo_stretch (h : Prior n) (hf : FixPlan p k m)
    (hh : 1000*(p*p)*r≤t) (hr : p<r) (hn : 2*(p*t)<n)
    (h₁ : Q 2 r≤b) (h₂ : Q 2 (p*r)≤b)
    (h₃ : Q 2 t≤b) (h₄ : Q 2 (p*t)≤b) :
    Q p r^2≤b^(2*k+4)*Q p t := by
  let x := 2^k*(2*r)
  let y := 3*m*t+100*x
  obtain ⟨ht,hx,hy,hu⟩ := hf.fo_fit hh hr
  have hk := hf.room
  have hi := Nat.pow_pos (by decide : 0<2) (n:=k)
  have hj := Nat.le_mul_of_pos_left (2*r) hi
  have h₅ := Nat.le_mul_of_pos_left r (by omega : 0<p)
  have h₆ := Nat.le_mul_of_pos_left (y+8*p) hi
  have h₇ : y<n := Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right y (8*p))
    (Nat.le_trans h₆ hu)) hn
  have ha := h.fix_last hf.lower hf.upper (by omega : 1<2^k*(2*r))
    (by omega : 1000*(2^k*(2*r))≤t) h₇ h₃
  have hv := Nat.mul_le_mul_right r hk
  rw [Nat.mul_assoc] at hv
  obtain ⟨w,_,hw,hb⟩ := h.fix_dyadic_pack (by omega) hv ht hy hu hn h₂ h₃
  have hc := Nat.mul_le_mul_right (a (p*t)) h₄
  rw [quot] at hc
  have hd := Nat.le_trans hb (Nat.mul_le_mul_left _ (Nat.le_trans
    (term_mono (by omega : w≤2*(p*t))) hc))
  have he := Nat.pow_le_pow_left (hf.split (by omega) h₁) 2
  rw [Nat.mul_pow,Nat.mul_pow] at he
  apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<t))
  rw [Nat.mul_assoc (b^_),quot]
  apply Nat.le_trans (Nat.mul_le_mul_right _ he)
  rw [Nat.mul_assoc,Nat.mul_assoc]
  apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ha))
  rw [Nat.mul_left_comm _ b]
  apply Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hd))
  rw [←Nat.mul_assoc (b^(2*k)),←Nat.pow_succ,←Nat.mul_assoc b,
    Nat.mul_comm b (b^_),←Nat.pow_succ,←Nat.mul_assoc,Nat.mul_comm (b^2),
    ←Nat.pow_add]
  exact Nat.le_refl _

end A211384Rounding
#print axioms A211384Rounding.FixPlan.fo_fit
#print axioms A211384Rounding.Prior.fo_stretch
