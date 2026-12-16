import A211384OddTripleShift

/-!
# An earlier large decrease over every odd shifted base
-/

namespace A211384OddTriple.Weighted

open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC A211384Greedy A211384Global A211384Edge A211384Prong
open A211384Drop A211384Short
set_option maxHeartbeats 3000000

variable {p q r n u v R k b : ℕ}

variable {m l x y d N : ℕ}

variable {s t z B e : ℕ}

variable {j i : ℕ}

variable {P : ℕ}

structure NoLower (N r B : ℕ) : Prop where
  hr : 1<r
  or' : ¬2∣r
  he : ¬Below N r B
  hb : 1≤B

theorem NoLower.atom (h : NoLower N r B) (hs : s.Prime) (ht : t.Prime) (ho : ¬2∣s*t*d)
    (hne : t≠s) (hl : s*t*d*r<N) :
    w r (s*d)+w r (t*d) ≤ w r (s*t*d)+w r d+tax B := by
  have hd : 0<d := by by_contra! he;rw [show d=0 by omega,mul_zero] at ho;simp at ho
  have hz := (show 0<r by have := h.hr;omega)
  have hm : mult s (d*r) ≤ B*mult s (t*(d*r)) := by
    by_contra! hh
    exact h.he ⟨s,t,d*r,hs,ht,fun hu => ho (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hu _) _),
      fun hu => ho (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hu _) _),hne,dvd_mul_left ..,
      no_two (fun hu => ho (dvd_mul_of_dvd_right hu _)) h.or',
      h.hr.trans_le (Nat.le_mul_of_pos_left _ hd),
      by rw [←mul_assoc s,←mul_assoc (s*t)];exact hl,hh⟩
  unfold w
  rw [mul_assoc s d,mul_assoc t d,mul_assoc (s*t),mul_assoc s]
  exact bound_log hs.pos ht.pos (Nat.mul_pos hd hz) h.hb hm

theorem NoLower.left_prime (h : NoLower N r B) (hs : s.Prime) (ho : ¬2∣s*y*d)
    (hc : ¬s∣y) (hl : s*y*d*r<N) :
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
      ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hu₀.le))).trans_lt hl)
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
      (show (Nat.log 3 u : ℝ)+1≤Nat.log 3 y by exact_mod_cast h₂) (Real.log_nonneg (by exact_mod_cast h.hb) : 0≤tax B)
    rw [hx',←mul_assoc t,←hu,←mul_assoc s] at h₁
    unfold tax at h₀ h₁ ⊢
    linarith only [h₀,h₁,h₃]



noncomputable def W (n : ℕ) := Real.log (a n : ℝ)

theorem W_mono (hx : 0<x) (hxy : x≤y) : W x ≤ W y := by
  apply Real.log_le_log
  · exact_mod_cast pos _ hx
  exact_mod_cast increasing.monotone hxy

theorem Base.logbound (h : Base p q r B) :
    W (2*(p*q*r)) + W r ≤ price p q r + W (p*r) + W (q*r) := by
  have hn := pos _ (Nat.mul_pos (by decide : 0<2)
    (Nat.mul_pos (Nat.mul_pos h.hp.pos h.hq.pos) h.hr.pos))
  have ht := pos _ h.hr.pos
  have hp' := pos _ (Nat.mul_pos h.hp.pos h.hr.pos)
  have hq' := pos _ (Nat.mul_pos h.hq.pos h.hr.pos)
  have hg : 0<shared p q r := Nat.gcd_pos_of_pos_left _ (h.hp.pos.trans_le
    (mult_lower h.hr.pos p))
  have hc : 0<4*part p q r := Nat.mul_pos (show 0<4 by decide)
    (missing_pos ((a (p*r)).lcm (a (q*r))) (pos _ (Nat.mul_pos h.hp.pos h.hq.pos)))
  have hh := logmul_le hg (Nat.mul_pos hn ht) hc (Nat.mul_pos hp' hq')
    (drop_bound h.hp h.hq h.hr h.hv h.hw)
  rw [logmul hn ht,logmul hp' hq'] at hh
  unfold W price
  linarith

theorem Base.move (h : Base p q r B) (hp : 2000≤p) (hq : p<q)
    (hf : First p P) (hm : Mid p P x)
    (hd : Shift p P r d) (hu : NoLower (2*(p*q*r)) d B)
    (hl : l=5 ∨ l=7) :
    W (x*l*d) ≤ price p q r + (2*(Nat.log 3 (2*q):ℝ))*tax B + W (P*l*d) := by
  obtain ⟨y,ht⟩ := hm.last hp hf hl q
  obtain ⟨h₁,h₂,h₃⟩ := ht.product hp hq hf hm hd h.hr.pos
  have h₄ : l.Prime := by rcases hl with rfl|rfl <;> decide
  have h₅ : ¬l∣P := by rcases hl with rfl|rfl;exact hf.2.2.2.1;exact hf.2.2.2.2
  have h₆ : ¬2∣x := fun hh => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hm.1).mp hh
    have := hf.1
    have := hm.2.1
    omega
  have h₇ : P≤2*q := by have := hf.2.1;omega
  have he₁ := hu.left_prime hm.1 (no_two (no_two h₆ ht.1) (by omega : ¬2∣l)) ht.2.1 h₂
  have he₂ : l*P*1*d<2*(p*q*r) := by
    rw [mul_one,mul_assoc]
    have hc := Nat.mul_le_mul_left l hd.2
    have hh := Nat.mul_le_mul_right (p*r) (show 2000≤q by omega)
    rcases hl with rfl|rfl <;> nlinarith only [hc,hh,Nat.mul_pos h.hp.pos h.hr.pos]
  have he₃ := hu.left_prime h₄
    (show ¬2∣l*P*1 by rw [mul_one];exact no_two (by omega) hf.2.2.1) h₅ he₂
  simp only [mul_one] at he₃
  rw [mul_comm l P] at he₃
  have hv := Nat.le_mul_of_pos_right y h₄.pos
  have hs := mul_le_mul_of_nonneg_right
    (Nat.cast_le (α:=ℝ) |>.mpr (Nat.log_mono_right (b:=3) h₇))
    (show 0≤tax B by exact Real.log_nonneg (by exact_mod_cast h.hb))
  have hs' := mul_le_mul_of_nonneg_right
    (Nat.cast_le (α:=ℝ) |>.mpr (Nat.log_mono_right (b:=3) (hv.trans h₃)))
    (show 0≤tax B by exact Real.log_nonneg (by exact_mod_cast h.hb))
  have h₈ := W_mono (Nat.mul_pos h.hp.pos h.hr.pos) hd.1
  have h₉ := W_mono (Nat.mul_pos h.hq.pos h.hr.pos) h₁
  have hd' := hu.hr
  have h₁₀ := W_mono (by omega : 0<d) (hd.d_range hp hf)
  have h₁₁ := W_mono (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hm.1.pos (by
    have := ht.1;omega : 0<y)) h₄.pos) (by omega : 0<d)) h₂.le
  have ht' := h.logbound
  unfold w at he₁ he₃
  rw [one_mul] at he₃
  unfold tax at he₁ he₃ ⊢
  simp only [tax] at hs hs'
  unfold W at h₈ h₉ h₁₀ h₁₁ ht' ⊢
  linarith only [he₁,he₃,h₈,h₉,h₁₀,h₁₁,hs,hs',ht']

end A211384OddTriple.Weighted
#print axioms A211384OddTriple.Weighted.Base.move
