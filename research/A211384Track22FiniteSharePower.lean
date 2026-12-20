import A211384Track22FiniteSharePart

/-!
# A large prime power in each of two greedy multipliers
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def SharePower (v r d c t : Nat) :=
  ∃ k, r^k∣v ∧ r^k∣multiplier d ∧ a (t/2)<c*r^k

theorem ShareOrigins.power (h : ShareOrigins (15*t) b r s i j u v)
    (hh : Prior n) (ht : 0<t) (hn : 15*t≤n)
    (hu : a (15*t-1)<c*residual (Q 2 (15*t)) b)
    (hi : i=3*t ∧ j=5*t ∨ i=5*t ∧ j=3*t) :
    SharePower (residual (Q 2 (15*t)) b) r (2*i) c t := by
  let V := residual (Q 2 (15*t)) b
  let y := residual V (Q 2 j)
  let g := Nat.gcd y (multiplier (2*i))
  obtain ⟨hy,hy',hw,he⟩ := h.part (by omega) hu
  have hg : g∣y := Nat.gcd_dvd_left ..
  have hg' : 0<g := Nat.gcd_pos_of_pos_left _ hy
  obtain ⟨k,hk⟩ := share_only_power hg' h.first (fun _ hp hd=>hw _ hp (Nat.dvd_trans hd hg))
  refine ⟨k,?_,?_,?_⟩
  · rw [←hk]
    exact Nat.dvd_trans hg (residual_dvd ..)
  · rw [←hk]
    exact Nat.gcd_dvd_right ..
  rw [←hk]
  by_contra! hc
  rcases share_multiplier_part (by omega : 0< i) hy hy' h.first hw with h₁|⟨p,d,hp,hp',hd,h₁⟩
  · rw [h₁] at he
    have hv := Nat.le_trans hc (term_mono (by omega : t/2≤j))
    have hf := Nat.le_trans (Nat.mul_le_mul_right (Q 2 j) hv)
      (by rw [Nat.mul_comm,quot];exact term_mono (by omega) : a j*Q 2 j≤a (15*t-1))
    exact Nat.not_lt_of_ge hf he
  have hpos := Nat.pos_of_mul_pos_left (by omega : 0<p*d)
  have hl := Nat.le_of_dvd (Nat.mul_pos (q_pos (by decide : 0<2) hpos) hg') h₁
  have hf := Nat.le_trans (Nat.mul_le_mul_right (Q 2 j) (Nat.mul_le_mul_left c hl))
    (Nat.le_of_eq (show c*(Q 2 d*g)*Q 2 j=c*g*(Q 2 j*Q 2 d) by ac_rfl))
  exact Nat.not_lt_of_ge (Nat.le_trans hf (share_inner_price hh ht hn hi hp hp' hd hc)) he

theorem SharePower.smooth {V : Nat} (h : SharePower V r d c t) (hd : 3≤d)
    (hb : c*b≤a (t/2)) : b<multiplier d ∧ b*a d≤(b+1)*a (d-1) := by
  obtain ⟨k,_,hh,hl⟩ := h
  have hv := Nat.lt_of_mul_lt_mul_left (Nat.lt_of_le_of_lt hb hl)
  have hu := Nat.lt_of_lt_of_le hv (Nat.le_of_dvd (mul_pos_of_step (by omega)) hh)
  exact ⟨hu,shift_mult_le hd hu⟩

end A211384Rounding
#print axioms A211384Rounding.ShareOrigins.power
#print axioms A211384Rounding.SharePower.smooth
