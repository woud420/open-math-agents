import A211384Dyn19AllShift

/-!
# Covering all widths in the last reverse case

Put t=q−p, so lt=3p+1. For small l, one link with twice its common
multiple below n suffices. For large l use stride ⌈t/3⌉ from p−1.
In the intervening region use a stride (t+c)/3 and start at multiplier
l−h. Both endpoint tests become linear in l and t for fixed c and h.
-/
namespace A211384Dyn19.Uniform
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC A211384Greedy A211384Global A211384Adjacent
open A211384GreedyTable.Fifth
set_option maxHeartbeats 4000000
variable {p q n k l m u b c C X Y d t U V : ℕ}

theorem Reverse.small (h : Reverse n p q l V) (ht : 3*l≤q-p) : False := by
  obtain ⟨_,hl,_,hv⟩ := h.parameters
  let m := l/2
  have h₀ : 2≤ m ∧ 2*m≤l ∧ 2*l+m≤6*m := by unfold m;omega
  have h₁ := Nat.mul_le_mul_right (q-p) h₀.2.2
  rw [add_mul,mul_assoc,mul_assoc,←hv] at h₁
  have h₂ := Nat.mul_le_mul_left m (show 6*m≤q-p by omega)
  rw [mul_left_comm] at h₂
  obtain ⟨u,hu,hw⟩ := step_fit h.left.pos (by omega : 0< m)
    (by omega : p+m*m≤ m*(q-p))
  have h₃ := h.sep
  rw [show p+(q-p)=q by omega] at hw
  have h₄ : 0< m*u := h.left.pos.trans_le hu
  have h₅ : 0< m*((m+1)*u) := Nat.mul_pos (by omega)
    (Nat.mul_pos (by omega) (Nat.pos_of_mul_pos_left h₄))
  have h₆ : 2*(m*((m+1)*u))≤n := by
    rw [←mul_assoc,h.n_eq]
    exact Nat.mul_le_mul h₀.2.1 hw
  have h₇ := Nat.mul_le_mul_right (a (m*((m+1)*u))) (mult_lower h₅ 2)
  rw [←mult_eq] at h₇
  exact (lt_irrefl _) (h.toPair.from_grid hu hw le_rfl (h₇.trans (increasing.monotone h₆)))

theorem Reverse.exclude (h : Reverse n p q l V) (hu : 2≤u)
    (hm : p-1≤ m*u) (hj : (m+2)*u≤q) (hl : m+1≤l) : False := by
  have h₀ := h.odd
  have h₁ : (m+2)*u<q := by
    rcases hj.eq_or_lt with e|e
    · have h₂ := (Nat.dvd_prime h.right).mp (show u∣q by rw [←e];exact dvd_mul_left ..)
      have := Nat.mul_le_mul_right u (show 2≤ m+2 by omega)
      omega
    exact e
  exact h.no_chain hm (by omega) hl

theorem Reverse.large (h : Reverse n p q l V) (hu : 0<c) (hc : c≤2)
    (he : 3*u=q-p+c) (hl : 3*u≤l*c+4) : False := by
  have h₀ := h.odd
  have h₁ := h.parameters.2.2.2
  have h₂ := h.separated
  have h₃ := congrArg (l * ·) he
  rw [mul_left_comm,mul_add,←h₁] at h₃
  have h₄ : 0<u := by omega
  let m := (p-2)/u+1
  have h₅ := Nat.lt_div_mul_add (a:=p-2) h₄
  have h₆ := Nat.div_mul_le_self (p-2) u
  have h₇ : p-1≤ m*u ∧ (m+2)*u≤q := by
    unfold m
    rw [add_mul,one_mul,add_mul,add_mul,one_mul]
    omega
  have h₈ : m+1≤l := by
    by_contra! hh
    have := Nat.mul_le_mul_right u (show l≤ m by omega)
    unfold m at this
    rw [add_mul,one_mul] at this
    omega
  exact h.exclude (by omega) h₇.1 h₇.2 h₈

theorem Reverse.middle (h : Reverse n p q l V) (hu : 0<c) (hm : 1≤d)
    (hl : d≤l) (he : 3*u=q-p+c)
    (hx : d*(q-p+c)≤l*c+4) (hy : l*c+2*c≤q-p+d*(q-p+c)+1) : False := by
  have h₀ := h.odd
  have h₁ := h.parameters.2.2.2
  have h₂ := h.separated
  have h₃ := congrArg (l * ·) he
  rw [mul_left_comm,mul_add,←h₁] at h₃
  rw [←he,mul_left_comm] at hx hy
  apply h.exclude (by omega : 2≤u) (m:=l-d) _ _ (by omega)
  · rw [Nat.sub_mul]
    omega
  rw [add_mul,Nat.sub_mul]
  omega

theorem Reverse.impossible (h : Reverse n p q l V) : False := by
  by_cases ht : 3*l≤q-p
  · exact h.small ht
  obtain ⟨_,hl,_,hv⟩ := h.parameters
  have ht' : (q-p)%3≠0 := by
    intro hc
    have hd := dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero hc) l
    rw [←hv] at hd
    omega
  rcases (show (q-p)%3=1 ∨ (q-p)%3=2 by omega) with hc|hc
  · by_cases hs : q-p+2≤l*2+4
    · exact h.large (by decide : 0<2) le_rfl (by omega : 3*((q-p+2)/3)=q-p+2) (by omega)
    have hu : 200≤q-p := by
      by_contra! hh
      have h₀ := Nat.mul_le_mul (show l≤100 by omega) hh.le
      have h₁ := Nat.mul_le_mul (show l+3≤103 by omega) (show p≤6700 by omega)
      have := h.prev
      exact bounded n (by omega) h.bad
    by_cases hx : l*5+4<2*(q-p+5)
    · by_cases hy : l*5+10≤q-p+1*(q-p+5)+1
      · exact h.middle (by decide : 0<5) (by decide : 1≤1) (by omega)
          (by omega : 3*((q-p+5)/3)=q-p+5) (by omega) hy
      exact h.middle (by decide : 0<8) (by decide : 1≤3) (by omega)
        (by omega : 3*((q-p+8)/3)=q-p+8) (by omega) (by omega)
    exact h.middle (by decide : 0<5) (by decide : 1≤2) (by omega)
      (by omega : 3*((q-p+5)/3)=q-p+5) (by omega) (by omega)
  by_cases hs : q-p+1≤l*1+4
  · exact h.large (by decide : 0<1) (by decide) (by omega : 3*((q-p+1)/3)=q-p+1) (by omega)
  have hu : 200≤q-p := by
    by_contra! hh
    have h₀ := Nat.mul_le_mul (show l≤200 by omega) hh.le
    have h₁ := Nat.mul_le_mul (show l+3≤203 by omega) (show p≤13400 by omega)
    have := h.prev
    exact bounded n (by omega) h.bad
  by_cases hx : l*4+4<2*(q-p+4)
  · by_cases hy : l*4+8≤q-p+1*(q-p+4)+1
    · exact h.middle (by decide : 0<4) (by decide : 1≤1) (by omega)
        (by omega : 3*((q-p+4)/3)=q-p+4) (by omega) hy
    exact h.middle (by decide : 0<7) (by decide : 1≤3) (by omega)
      (by omega : 3*((q-p+7)/3)=q-p+7) (by omega) (by omega)
  by_cases hy : l*4+8≤q-p+2*(q-p+4)+1
  · exact h.middle (by decide : 0<4) (by decide : 1≤2) (by omega)
      (by omega : 3*((q-p+4)/3)=q-p+4) (by omega) hy
  by_cases hz : l*4+4<3*(q-p+4)
  · exact h.middle (by decide : 0<7) (by decide : 1≤5) (by omega)
      (by omega : 3*((q-p+7)/3)=q-p+7) (by omega) (by omega)
  exact h.middle (by decide : 0<4) (by decide : 1≤3) (by omega)
    (by omega : 3*((q-p+4)/3)=q-p+4) (by omega) (by omega)

end A211384Dyn19.Uniform
#print axioms A211384Dyn19.Uniform.Reverse.impossible
