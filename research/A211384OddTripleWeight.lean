import A211384OddTripleAll

/-!
# Charging a fixed multiplicative error for each prime scale
-/

namespace A211384OddTriple.Weighted

open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC A211384Greedy A211384Global A211384Edge A211384Prong
open A211384Drop A211384Short
set_option maxHeartbeats 3000000

variable {p q r n u v R k b : ℕ}

variable {m l x y d N : ℕ}

variable {s t z B e : ℕ}

def Below (N r B : ℕ) : Prop :=
  ∃ s t z, s.Prime ∧ t.Prime ∧ ¬2∣s ∧ ¬2∣t ∧ t≠s ∧ r∣z ∧ ¬2∣z ∧
    1<z ∧ s*(t*z)<N ∧ B*mult s (t*z) < mult s z

def Repeated (p q r B : ℕ) : Prop :=
  ∃ t z, (t=3 ∨ t=5 ∨ t=7) ∧ ¬2∣z ∧ r≤z ∧
    (r∣z ∨ (p=3 ∧ q=7 ∧ 7*r≤5*z ∧ 17*z≤24*r)) ∧
    t*(t*z)<2*(p*q*r) ∧ B*mult t (t*z) < mult t z

structure Row (p q r B : ℕ) : Prop where
  hp : p.Prime
  hq : q.Prime
  hr : r.Prime
  op : ¬2∣p
  oq : ¬2∣q
  or' : ¬2∣r
  hv : mult 2 (p*q*r)=2
  hw : 2 < mult 2 (p*q*r-1)
  he : ¬Below (2*(p*q*r)) r B
  hb : 1≤B

noncomputable def tax (B : ℕ) := Real.log (B:ℝ)

theorem Row.tax_nonneg (h : Row p q r B) : 0 ≤ tax B :=
  Real.log_nonneg (by exact_mod_cast h.hb)

theorem bound_log (hx : 0<x) (hy : 0<y) (hd : 0<d) (hb : 0<B)
    (hh : mult x d ≤ B*mult x (y*d)) :
    Real.log (a (x*d) : ℝ) + Real.log (a (y*d) : ℝ) ≤
      Real.log (a (x*(y*d)) : ℝ) + Real.log (a d : ℝ) + tax B := by
  have ha := Nat.mul_le_mul_right (a (y*d)) (Nat.mul_le_mul_right (a d) hh)
  rw [←mult_eq x d,mul_right_comm (B*mult x (y*d)),mul_assoc B,←mult_eq x] at ha
  have hx' := pos _ (Nat.mul_pos hx hd)
  have hy' := pos _ (Nat.mul_pos hy hd)
  have hz := pos _ (Nat.mul_pos hx (Nat.mul_pos hy hd))
  have ht := logmul_le hx' hy' (Nat.mul_pos hb hz) (pos _ hd) ha
  rw [logmul hb hz] at ht
  unfold tax
  linarith

theorem Row.atom (h : Row p q r B) (hs : s.Prime) (ht : t.Prime) (ho : ¬2∣s*t*d)
    (hne : t≠s) (hl : s*t*d<2*(p*q)) :
    w r (s*d)+w r (t*d) ≤ w r (s*t*d)+w r d+tax B := by
  have hd : 0<d := by by_contra! he;rw [show d=0 by omega,mul_zero] at ho;simp at ho
  have hz := h.hr.pos
  have hm : mult s (d*r) ≤ B*mult s (t*(d*r)) := by
    by_contra! hh
    exact h.he ⟨s,t,d*r,hs,ht,fun hu => ho (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hu _) _),
      fun hu => ho (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hu _) _),hne,dvd_mul_left ..,
      no_two (fun hu => ho (dvd_mul_of_dvd_right hu _)) h.or',
      h.hr.one_lt.trans_le (Nat.le_mul_of_pos_left _ hd),
      by rw [←mul_assoc s,←mul_assoc (s*t),←mul_assoc 2]
         exact Nat.mul_lt_mul_of_pos_right hl hz,hh⟩
  unfold w
  rw [mul_assoc s d,mul_assoc t d,mul_assoc (s*t),mul_assoc s]
  exact bound_log hs.pos ht.pos (Nat.mul_pos hd hz) h.hb hm

theorem log_step (hs : 3≤ s) (hx : 0<x) : Nat.log 3 x+1 ≤ Nat.log 3 (s*x) := by
  rw [←Nat.log_mul_base (by decide : 1<3) hx.ne',mul_comm x]
  exact Nat.log_mono_right (Nat.mul_le_mul_right _ hs)

theorem Row.left_prime (h : Row p q r B) (hs : s.Prime) (ho : ¬2∣s*y*d)
    (hc : ¬s∣y) (hl : s*y*d<2*(p*q)) :
    w r (s*d)+w r (y*d) ≤ w r (s*y*d)+w r d+Nat.log 3 y * tax B := by
  induction y using Nat.strong_induction_on with
  | h y ih =>
    by_cases hy : y=1
    · subst y
      simp
    obtain ⟨t,ht,u,hu⟩ := Nat.exists_prime_and_dvd hy
    have hy' : 0<y := by by_contra! he;rw [show y=0 by omega,mul_zero,zero_mul] at ho;simp at ho
    have hu' := Nat.pos_of_mul_pos_left (show 0<t*u by omega)
    have hu₀ : u<y := by rw [hu];simpa using Nat.mul_lt_mul_of_pos_right ht.one_lt hu'
    have hu₁ : u∣y := hu ▸ dvd_mul_left ..
    have ht' : t≠s := by rintro rfl;exact hc (hu ▸ dvd_mul_right ..)
    have hx : s*u*d ∣ s*y*d := Nat.mul_dvd_mul_right (Nat.mul_dvd_mul_left _ hu₁) _
    have h₀ := ih u hu₀ (fun hh => ho (hh.trans hx)) (fun hh => hc (hh.trans hu₁))
      ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hu₀.le)).trans_lt hl)
    have hx' : s*t*(u*d)=s*y*d := by rw [hu];ring
    have h₁ := h.atom hs ht (show ¬2∣s*t*(u*d) by rwa [hx']) ht' (by rwa [hx'])
    have ht₀ : 3≤t := by
      have := ht.two_le
      have : ¬2∣t := fun hh => ho (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
        (hh.trans (hu ▸ dvd_mul_right ..)) _) _)
      omega
    have h₂ := log_step ht₀ hu'
    rw [←hu] at h₂
    have h₃ := mul_le_mul_of_nonneg_right
      (show (Nat.log 3 u : ℝ)+1≤Nat.log 3 y by exact_mod_cast h₂) h.tax_nonneg
    rw [hx',←mul_assoc t,←hu,←mul_assoc s] at h₁
    linarith


theorem Row.super (h : Row p q r B) (ho : ¬2∣x*y*d)
    (hc : ∀ t,t.Prime → t∣x → ¬t∣y) (hl : x*y*d<2*(p*q)) :
    w r (x*d)+w r (y*d) ≤ w r (x*y*d)+w r d+(Nat.log 3 x : ℝ)*Nat.log 3 y*tax B := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases hx : x=1
    · subst x
      simp [add_comm]
    obtain ⟨t,ht,u,hu⟩ := Nat.exists_prime_and_dvd hx
    have hx' : 0<x := by by_contra! he;rw [show x=0 by omega,zero_mul,zero_mul] at ho;simp at ho
    have hu' := Nat.pos_of_mul_pos_left (show 0<t*u by omega)
    have hu₀ : u<x := by rw [hu];simpa using Nat.mul_lt_mul_of_pos_right ht.one_lt hu'
    have hu₁ : u∣x := hu ▸ dvd_mul_left ..
    have hw : u*y*d ∣ x*y*d := Nat.mul_dvd_mul_right (Nat.mul_dvd_mul_right hu₁ _) _
    have h₀ := ih u hu₀ (fun hh => ho (hh.trans hw))
      (fun s hs hd => hc s hs (hd.trans hu₁))
      ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hu₀.le)).trans_lt hl)
    have hw' : t*y*(u*d)=x*y*d := by rw [hu];ring
    have h₁ := h.left_prime ht (show ¬2∣t*y*(u*d) by rwa [hw'])
      (hc t ht (hu ▸ dvd_mul_right ..)) (by rwa [hw'])
    have ht₀ : 3≤t := by
      have := ht.two_le
      have : ¬2∣t := fun hh => ho (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (hh.trans (hu ▸ dvd_mul_right ..)) _) _)
      omega
    have h₂ := log_step ht₀ hu'
    rw [←hu] at h₂
    have h₃ := mul_le_mul_of_nonneg_right
      (show (Nat.log 3 u : ℝ)+1≤Nat.log 3 x by exact_mod_cast h₂)
      (mul_nonneg (Nat.cast_nonneg (Nat.log 3 y)) h.tax_nonneg)
    rw [hw',←mul_assoc t,←hu,←mul_assoc y,mul_comm y u] at h₁
    linarith

end A211384OddTriple.Weighted
#print axioms A211384OddTriple.Weighted.Row.super
#print axioms A211384OddTriple.Weighted.Row.left_prime
