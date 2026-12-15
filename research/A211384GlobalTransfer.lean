import A211384GreedyDivide

/-!
# Comparing weighted increments for arbitrary index quotients

Suppose n=kp, n−1=lq, with k>l≥2. Write U=a(n)/a(p), V=a(n−1)/a(q).
At the previous multiples n−k and n−1−l the corresponding multipliers
are restricted to multiples of the strides there. The two nearest
possible changes in the adverse directions give explicit thresholds.
When the thresholds are met we get U g(p) ≥ V g(q) + k−l, where
g(i)=a(i)−a(i−1), and hence descent to composite q under a gap bound.
-/

namespace A211384Global
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC A211384Greedy
set_option maxHeartbeats 2000000

def down (k p : ℕ) :=
  (mult k p-1)%stride k (p-1)+1

def up (k p : ℕ) :=
  stride k (p-1)-mult k p%stride k (p-1)

private theorem next_down {k p : ℕ} (hk : 2≤k) (hp : 3≤p)
    (h : mult k (p-1)<mult k p) :
    mult k (p-1)+down k p≤mult k p := by
  have h₀ := stride_dvd hk (show 2≤p-1 by omega)
  have h₁ := Nat.pos_of_dvd_of_pos h₀
    (lt_of_lt_of_le (by omega : 0<k) (mult_lower (by omega) _))
  have h₂ := spacing_quotient (L:=mult k p-1) h₁ h₀
  have := Nat.mod_lt (mult k p-1) h₁
  unfold down
  omega

private theorem next_up {k p : ℕ} (hk : 2≤k) (hp : 3≤p)
    (h : mult k p<mult k (p-1)) :
    mult k p+up k p≤mult k (p-1) := by
  have h₀ := stride_dvd hk (show 2≤p-1 by omega)
  have h₁ := Nat.pos_of_dvd_of_pos h₀
    (lt_of_lt_of_le (by omega : 0<k) (mult_lower (by omega) _))
  exact (spacing_quotient (L:=mult k p) h₁ h₀).resolve_left (by omega)

private theorem span {i j : ℕ} (h : i≤j) : a i+(j-i)≤a j := by
  suffices h' : ∀ t, a i+t≤a (i+t) by
    simpa only [Nat.add_sub_of_le h] using h' (j-i)
  intro t
  induction t with
  | zero => simp
  | succ t ih =>
    have := increasing (show i+t< i+t+1 by omega)
    rw [←Nat.add_assoc i t 1]
    omega

def weighted (k p : ℕ) := mult k p*(a p-a (p-1))

private theorem diffs {k p : ℕ} (hp : 3≤p) :
    a (k*p)=mult k p*a (p-1)+weighted k p := by
  have h₀ := increasing (show p-1<p by omega)
  rw [weighted,mult_eq,←mul_add,Nat.add_sub_of_le h₀.le]

private theorem bounded_left {k p : ℕ} (hk : 2≤k) (hp : 3≤p)
    (hu : Bad (k*p))
    (hw : window k p<down k p*a (p-1)+weighted k p) :
    a (k*p)≤a (k*(p-1))+weighted k p := by
  by_cases h : mult k p≤mult k (p-1)
  · rw [diffs hp,mult_eq k (p-1)]
    exact Nat.add_le_add_right (Nat.mul_le_mul_right _ h) _
  have h₀ := Nat.mul_le_mul_right (a (p-1)) (next_down hk hp (by omega))
  rw [add_mul,←mult_eq] at h₀
  have h₁ := (window_test hp hk hu).2.1
  unfold left at h₁
  rw [diffs hp] at h₁
  omega

private theorem bounded_right {l q : ℕ} (hl : 2≤l) (hq : 3≤q)
    (hw : weighted l q<up l q*a (q-1)+l) :
    a (l*(q-1))+weighted l q≤a (l*q) := by
  by_cases h : mult l (q-1)≤mult l q
  · rw [diffs hq,mult_eq l (q-1)]
    exact Nat.add_le_add_right (Nat.mul_le_mul_right _ h) _
  have h₀ := Nat.mul_le_mul_right (a (q-1)) (next_up hl hq (by omega))
  rw [add_mul,←mult_eq] at h₀
  have h₁ := Nat.le_mul_of_pos_right l (by omega : 0<q)
  have h₂ := span (show l*(q-1)≤l*q by rw [Nat.mul_sub,mul_one];omega)
  rw [show l*q-l*(q-1)=l by rw [Nat.mul_sub,mul_one];omega,diffs hq] at h₂
  omega

theorem weighted_gap {p q k l : ℕ} (hp : 3≤p) (hq : 3≤q) (hl : 2≤l)
    (hk : l<k) (he : k*p-1=l*q) (hu : Bad (k*p))
    (hw : window k p<down k p*a (p-1)+weighted k p)
    (hs : weighted l q<up l q*a (q-1)+l) :
    weighted l q+(k-l)≤weighted k p := by
  have h₀ := bounded_left (by omega) hp hu hw
  have h₁ := bounded_right hl hq hs
  have h₂ := Nat.le_mul_of_pos_right k (by omega : 0<p)
  have h₃ := Nat.le_mul_of_pos_right l (by omega : 0<q)
  have h₄ := span (show k*(p-1)≤l*(q-1) by
    rw [Nat.mul_sub,mul_one,Nat.mul_sub,mul_one];omega)
  rw [show l*(q-1)-k*(p-1)=k-l-1 by
    rw [Nat.mul_sub,mul_one,Nat.mul_sub,mul_one];omega] at h₄
  have h₅ := hu.2.2.2.2
  rw [he] at h₅
  omega

theorem descend {p q k l : ℕ} (hp : 3≤p) (hq : 26≤q) (hl : 2≤l)
    (hk : l<k) (he : k*p-1=l*q) (hu : Bad (k*p)) (hc : ¬q.Prime)
    (hw : window k p<down k p*a (p-1)+weighted k p)
    (hs : weighted l q<up l q*a (q-1)+l)
    (hg : weighted k p<2*mult l q+(k-l)) : Bad q ∧ Earlier (k*p) := by
  have h₀ := weighted_gap hp (by omega) hl hk he hu hw hs
  have h₁ := increasing (show q-1<q by omega)
  have h₂ : a q=a (q-1)+1 := by
    by_contra! h
    have h₃ := Nat.mul_le_mul_left (mult l q) (show 2≤a q-a (q-1) by omega)
    rw [mul_comm _ 2] at h₃
    unfold weighted at *
    omega
  have h₃ : Bad q := ⟨by omega,hc,by omega,by omega,h₂⟩
  have h₄ := Nat.le_mul_of_pos_left q (by omega : 0<l)
  exact ⟨h₃,q,by omega,h₃⟩

theorem prime_descent {p q k l : ℕ} (hp : 3≤p) (hq : 26≤q) (hl : 2≤l)
    (hk : l<k) (he : k*p-1=l*q) (hu : Bad (k*p)) (hp' : p.Prime) (hc : ¬q.Prime)
    (hw : window k p<a (p-1)+mult k p)
    (hs : mult l q*M q<a (q-1)+l)
    (hg : mult k p<2*mult l q+(k-l)) : Bad q ∧ Earlier (k*p) := by
  have h₀ : weighted k p=mult k p := by
    rw [weighted,OMA.A211384.prime_increment _ hp hp',Nat.add_sub_cancel_left,mul_one]
  have h₁ := Nat.le_mul_of_pos_left (a (p-1)) (show 0<down k p by unfold down;omega)
  have h₂ := stride_dvd hl (show 2≤q-1 by omega)
  have h₃ := Nat.pos_of_dvd_of_pos h₂
    (lt_of_lt_of_le (by omega : 0<l) (mult_lower (by omega) _))
  have h₄ := Nat.mod_lt (mult l q) h₃
  have h₅ := Nat.le_mul_of_pos_left (a (q-1)) (show 0<up l q by unfold up;omega)
  have h₆ : weighted l q≤mult l q*M q :=
    Nat.mul_le_mul_left _ (greedy q (by omega))
  exact descend hp hq hl hk he hu hc (by omega) (by omega) (by omega)

#print axioms weighted_gap
#print axioms descend
#print axioms prime_descent
end A211384Global
