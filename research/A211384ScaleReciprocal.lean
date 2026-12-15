import A211384ScaleGlobal

/-!
# Amplifying reciprocal separation

The idea of placing consecutive multiples of ⌈(q−p)/2⌉ between
p and q is from A211384GlobalLink. We allow the relative spacing
to vary independently of any unit step.
-/

namespace A211384Scale
open Filter OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
set_option maxHeartbeats 2000000

private theorem ratio_cost {p q i j b : ℕ} (_hp : 0<p) (hi : p ≤ i) (hj : j≤q)
    (hij : i<j) (hb : 0<b) (hd : i∣b) (hd' : j∣b) :
    a p*a q ≤ a b*(a q-a p) := by
  obtain ⟨e,he⟩ := term_dvd hd
  obtain ⟨f,hf⟩ := term_dvd hd'
  have hf₀ : 0<f := Nat.pos_of_mul_pos_left (by rw [←hf];exact pos _ hb)
  have h₀ := increasing hij
  have h₁ : f<e := Nat.lt_of_mul_lt_mul_left (show a i*f<a i*e by
    rw [←he,hf];exact Nat.mul_lt_mul_of_pos_right h₀ hf₀)
  have h₂ := Nat.mul_le_mul_left (a i) (show f+1≤e by omega)
  have h₃ := Nat.mul_le_mul_right (f+1) (increasing.monotone hi)
  have h₄ := Nat.mul_le_mul_right f (increasing.monotone hj)
  rw [mul_add,mul_one] at h₃
  have h₅ := Nat.mul_le_mul_left (a q) (show a p*f + a p≤a b by omega)
  have h₆ := Nat.mul_le_mul_right (a p) (show a b≤a q*f by omega)
  have h₇ := Nat.mul_le_mul_left (a b) ((increasing.monotone hi).trans
    (h₀.le.trans (increasing.monotone hj)))
  rw [mul_add,mul_left_comm, mul_comm (a q) (a p),mul_comm (a q) (a b)] at h₅
  rw [mul_comm (a q*f)] at h₆
  rw [Nat.mul_sub]
  omega

private theorem pair_cost {p q l d : ℕ} (hp : 0<p) (hpq : p<q) (hq : q<2*p)
    (h : d*p≤2*l*(q-p)) :
    ∃ b, 0<b ∧ d*b≤6*(l*q) ∧ a p*a q≤a b*(a q-a p) := by
  let u := (q-p+1)/2
  let m := (p-1)/u+1
  have hu : 0<u := by unfold u;omega
  have hm : 0<m := Nat.succ_pos _
  have hm₁ : p≤m*u := by
    have := Nat.lt_div_mul_add (a:=p-1) hu
    unfold m
    rw [add_mul,one_mul]
    omega
  have hm₂ : (m+1)*u≤q := by
    have := Nat.div_mul_le_self (p-1) u
    have : 2*u≤q-p+1 := by unfold u;omega
    unfold m
    rw [add_mul,add_mul,one_mul]
    omega
  have h₀ : d≤2*l := Nat.le_of_mul_le_mul_right
    (h.trans (Nat.mul_le_mul_left _ (show q-p≤p by omega))) hp
  have h₁ : d*m≤6*l := by
    have h₂ : d*((p-1)/u)*u ≤ 4*l*u := by
      rw [mul_assoc]
      apply (Nat.mul_le_mul_left d ((Nat.div_mul_le_self (p-1) u).trans (Nat.sub_le ..))).trans
      apply h.trans
      have h' := Nat.mul_le_mul_left (2*l) (show q-p≤2*u by unfold u;omega)
      rwa [show 2*l*(2*u)=4*l*u by ring] at h'
    have := Nat.le_of_mul_le_mul_right h₂ hu
    unfold m
    rw [mul_add,mul_one]
    omega
  refine ⟨m*((m+1)*u),by positivity,?_,ratio_cost hp hm₁ hm₂
    (Nat.mul_lt_mul_of_pos_right (by omega) hu) (by positivity) ?_ (dvd_mul_left ..)⟩
  · rw [←mul_assoc,←mul_assoc 6]
    exact Nat.mul_le_mul h₁ hm₂
  rw [mul_left_comm]
  exact dvd_mul_left ..

theorem reciprocal_bound {F d : ℕ}
    (hg : ∀ b n : ℕ, 0<b → d*b≤6*n → F*a b < a n)
    (p q l : ℕ) (hp : 0<p) (hpq : p<q) (hq : q<2*p) (h : d*p≤2*l*(q-p)) :
    F*a p < mult l q*(a q-a p) := by
  obtain ⟨b,hb,hb',h₀⟩ := pair_cost hp hpq hq h
  have h₁ := Nat.mul_lt_mul_of_pos_right (hg b _ hb hb') (Nat.sub_pos_of_lt (increasing hpq))
  have h₂ := Nat.mul_le_mul_left F h₀
  rw [mul_assoc F (a b),mult_eq l,mul_right_comm (mult l q)] at h₁
  rw [←mul_assoc F (a p)] at h₂
  exact Nat.lt_of_mul_lt_mul_right (h₂.trans_lt h₁)

theorem reciprocal (A k : ℕ) :
    ∀ᶠ d : ℕ in atTop, ∀ p q l : ℕ, 0<p → p<q → q<2*p → d*p≤2*l*(q-p) →
      A*d^k*a p < mult l q*(a q-a p) := by
  filter_upwards [uniform_growth A k 6 (by decide)] with d hg
  exact reciprocal_bound hg

end A211384Scale
#print axioms A211384Scale.reciprocal
