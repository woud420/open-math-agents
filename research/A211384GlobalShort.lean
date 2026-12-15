import A211384GlobalPrimes
import A211384GreedyFive

/-!
# Scales up to half the difference for short cofactor gaps

Suppose 2s<k−l≤49, s≤20, p<q<2p and kp,lq differ by one.
For l≥s(k−l) use the grid of step ⌈(q−p)/2⌉. Otherwise k≤1029,
so the initial computation ensures p>4800. The grid of step
⌈p/m⌉ for m=⌊l/s⌋ then has two consecutive multiples in [p,q].
-/
namespace A211384Global
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC A211384Greedy A211384Adjacent
set_option maxHeartbeats 4500000

private theorem fitting {p q l d s : ℕ} (hpq : p<q) (hs : 0<s) (h : 2*s<d) (hd : d≤49)
    (h₁ : d≤l) (h₂ : l<s*d) (h₃ : 4800≤p) (h₄ : d*p≤l*(q-p)+1) :
    ∃ m u, p≤ m*u ∧ (m+1)*u≤q ∧ s*m≤l := by
  let m := l/s
  have hm₀ : 2≤ m := (Nat.le_div_iff_mul_le hs).mpr (by omega)
  have hm₁ : m<d := (Nat.div_lt_iff_lt_mul hs).mpr (by rwa [mul_comm])
  have hm₂ : l< m*s+s := Nat.lt_div_mul_add (a:=l) hs
  have hm₃ : s*m≤l := Nat.mul_div_le l s
  have h₅ : 2*(m*s)+m≤ m*d := by
    have := Nat.mul_le_mul_left m h
    rw [Nat.mul_succ,mul_left_comm] at this
    exact this
  have h₆ : l*(m*m)+m≤(m*d-l)*p := by
    have h₆₀ := Nat.mul_le_mul_right s hm₀
    have h₆₁ := Nat.mul_le_mul_left (m*d-l) h₃
    by_cases hsmall : m≤4
    · have h₆₂ := Nat.mul_le_mul_left l (Nat.mul_le_mul hsmall hsmall)
      omega
    have h₆₂ := Nat.mul_le_mul_right s (show 5≤ m by omega)
    have h₆₃ := Nat.mul_le_mul_left l (Nat.mul_le_mul (show m≤48 by omega) (show m≤48 by omega))
    omega
  have h₇ : p+m*m≤ m*(q-p) := by
    have h₈ := Nat.mul_le_mul_left m h₄
    rw [mul_add,mul_one,mul_left_comm m l,←mul_assoc m d] at h₈
    rw [Nat.sub_mul] at h₆
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0<l)
    rw [mul_add]
    omega
  let u := (p-1)/m+1
  have h₈ : p≤ m*u ∧ m*u≤p+m-1 := by
    have := Nat.lt_div_mul_add (a:=p-1) (show 0< m by omega)
    have := Nat.div_mul_le_self (p-1) m
    unfold u
    rw [mul_add,mul_one,mul_comm m]
    omega
  refine ⟨m,u,h₈.1,?_,hm₃⟩
  have h₉ := Nat.mul_le_mul_left m h₈.2
  rw [Nat.mul_sub,mul_one,mul_add m p m] at h₉
  rw [Nat.mul_sub] at h₇
  apply Nat.le_of_mul_le_mul_left _ (by omega : 0< m)
  rw [add_mul,one_mul,mul_add]
  have h₁₀ := Nat.mul_le_mul_left m hpq.le
  have h₁₁ := Nat.le_mul_of_pos_left p (by omega : 0< m)
  have h₁₂ := Nat.le_mul_of_pos_right m (by omega : 0< m)
  omega

private theorem fitting_large {p q l d s : ℕ} (hp : 0<p) (hpq : p<q)
    (h : 2*s<d) (h₁ : s*d≤l) (h₂ : d*p≤l*(q-p)+1) :
    ∃ m u, p≤ m*u ∧ (m+1)*u≤q ∧ s*m≤l := by
  let u := (q-p+1)/2
  have h₃ : 0<u := by unfold u;omega
  let m := (p-1)/u+1
  have h₄ := Nat.lt_div_mul_add (a:=p-1) h₃
  have h₅ := Nat.div_mul_le_self (p-1) u
  have h₆ : p≤ m*u ∧ (m+1)*u≤q := by
    have h' := (show 2*u≤q-p+1 by unfold u;omega)
    unfold m
    simp only [add_mul,one_mul]
    omega
  have h₇ : d*m≤2*l+d := by
    have h' := Nat.mul_le_mul_left l (show q-p≤2*u by unfold u;omega)
    have h'' : d*(p-1)≤l*(q-p) := by rw [Nat.mul_sub,mul_one];omega
    rw [←mul_assoc,mul_comm l 2] at h'
    have he := Nat.mul_le_mul_left d h₅
    rw [←mul_assoc] at he
    have he' := Nat.le_of_mul_le_mul_right (he.trans (h''.trans h')) h₃
    unfold m
    rw [mul_add,mul_one]
    exact Nat.add_le_add_right he' _
  refine ⟨m,u,h₆.1,h₆.2,?_⟩
  apply Nat.le_of_mul_le_mul_left _ (by omega : 0<d)
  have h₈ := Nat.mul_le_mul_left s h₇
  rw [mul_add s (2*l) d,mul_left_comm s 2,mul_left_comm s d] at h₈
  have h₉ := Nat.mul_le_mul_right l h
  rw [Nat.succ_mul,mul_assoc] at h₉
  omega

private theorem short_grid {p q k l n s : ℕ} (hp : 2≤p) (hpq : p<q)
    (hu : Bad n) (hn : n-1≤k*p) (he : k*p≤l*q+1) (h : q<2*p)
    (hs : 0<s) (hs' : s≤20) (hd : 2*s<k-l) (hd' : k-l≤49) :
    ∃ m u, p≤ m*u ∧ (m+1)*u≤q ∧ s*m≤l := by
  have h₀ : 0<l := by
    have h₀ := Nat.le_mul_of_pos_right k (by omega : 0<p)
    by_contra! hh
    rw [show l=0 by omega,zero_mul] at he
    omega
  have h₁ : k≤2*l := by
    have := Nat.mul_lt_mul_of_pos_left h h₀
    rw [←mul_assoc,mul_comm l 2] at this
    exact Nat.le_of_mul_le_mul_right (by omega : k*p≤2*l*p) (by omega)
  have h₂ : (k-l)*p≤l*(q-p)+1 := by
    rw [Nat.sub_mul,Nat.mul_sub]
    omega
  by_cases h₃ : s*(k-l)≤l
  · exact fitting_large (by omega) hpq hd h₃ h₂
  have h₄ : 4800≤p := by
    by_contra! hh
    have h₅ := Nat.mul_le_mul hs' hd'
    have h₆ := Nat.mul_le_mul (show k≤1029 by omega) hh.le
    exact A211384GreedyTable.Fifth.bounded n (by omega) hu
  exact fitting hpq hs hd hd' (by omega) (by omega) h₄ h₂

theorem short_gap {p q k l n U V s C : ℕ} (hp : 2≤p) (hpq : p<q)
    (hu : Bad n) (hn : n-1≤k*p) (he : k*p≤l*q+1) (hl : l*q≤n)
    (ha : a (n-1)≤a p*U) (hb : k*p≤n)
    (hv : a q*V≤a p*U+1) (hu' : a n≤a q*V+1)
    (hs : 0<s) (hs' : s≤20) (hd : 2*s<k-l) (hd' : k-l≤49) (hC : Scale s C) :
    V+C≤U := by
  have hp₀ : p≤a p := increasing.id_le p
  by_cases h : q<2*p
  · obtain ⟨m,u,hm,hj,h₀⟩ := short_grid hp hpq hu hn he h hs hs' hd hd'
    have h₁ : s*(m*((m+1)*u))≤n := by
      rw [←mul_assoc]
      exact (Nat.mul_le_mul h₀ hj).trans hl
    have h₂ : 0< m*u := by omega
    have h₃ := Nat.pos_of_mul_pos_right h₂
    have h₄ := Nat.pos_of_mul_pos_left h₂
    have h₅ : 0< m*((m+1)*u) := by positivity
    have h₆ : a p*a q≤a (m*((m+1)*u))*(a q-a p) := by
      have h₇ := chain (n:=m*((m+1)*u)+1) h₃ h₄ 1 (by rw [Nat.add_sub_cancel];omega)
      rw [Nat.add_sub_cancel,one_mul] at h₇
      simpa only [one_mul] using widen (r:=1) (pos _ h₂) (pos _ (by positivity))
        (increasing.monotone hm) (increasing.monotone hj) (by rwa [one_mul])
    have h₇ := Nat.mul_le_mul_left C h₆
    have h₈ := (hC _ h₅).trans (increasing.monotone h₁)
    rw [←mul_assoc,←mul_assoc C (a (m*((m+1)*u)))] at h₇
    have h₉ := h₇.trans (Nat.mul_le_mul_right _ (h₈.trans hu'))
    rw [add_mul,one_mul,mul_comm (a q) V,mul_right_comm V] at h₉
    have h₁₀ : C*a p≤V*(a q-a p) := by
      by_contra! hn'
      have := Nat.mul_le_mul_right (a q) hn'
      rw [Nat.succ_mul] at this
      have := increasing hpq
      omega
    rw [Nat.mul_sub,mul_comm V (a q),mul_comm V (a p),mul_comm C] at h₁₀
    have h₁₁ := Nat.mul_le_mul_right V (increasing hpq).le
    by_contra! h'
    have h₁₂ := Nat.mul_le_mul_left (a p) h'
    rw [mul_add,Nat.mul_succ] at h₁₂
    omega
  have h₀ : 2*a p≤a q := by
    have h₁ := Nat.mul_le_mul_right (a p) (mult_lower (by omega : 0<p) 2)
    rw [←mult_eq] at h₁
    exact h₁.trans (increasing.monotone (le_of_not_gt h))
  have h₁ : 2*V≤U := by
    by_contra! h'
    have h₂ := Nat.mul_le_mul_left (a p) h'
    rw [Nat.mul_succ,←mul_assoc,mul_comm (a p) 2] at h₂
    have := Nat.mul_le_mul_right V h₀
    omega
  have h₂ : 2*C≤U := by
    apply Nat.le_of_mul_le_mul_right _ (pos p (by omega))
    rw [mul_comm U,mul_assoc]
    have h₃ := Nat.mul_le_mul_right (a (s*p)) (mult_lower (by positivity : 0<s*p) 2)
    rw [←mult_eq] at h₃
    apply ((Nat.mul_le_mul_left 2 (hC p (by omega))).trans h₃).trans
    rw [←mul_assoc]
    apply le_trans _ ha
    apply increasing.monotone
    have h₄ := Nat.mul_le_mul_right p (show 2*s+1≤k by omega)
    rw [add_mul,one_mul] at h₄
    omega
  omega

#print axioms short_gap
end A211384Global
