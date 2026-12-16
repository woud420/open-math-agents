import A211384OddTripleSet

/-!
# One fixed finite list covers a whole interval of bases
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

open Finset
theorem Base.combine (h : Base p q r B) (hp : 2000≤p)
    (hf : First p P) (hm : Mid p P x) (hd' : 1<d)
    (h₁ : W (x*5*d) ≤ price p q r + (2*(Nat.log 3 (2*q):ℝ))*tax B + W (P*5*d))
    (h₂ : W (x*7*d) ≤ price p q r + (2*(Nat.log 3 (2*q):ℝ))*tax B + W (P*7*d)) :
    shared p q r^2*a (7*((1009*P/700+1)*d)) ≤
      (4*part p q r)^2*B^(4*Nat.log 3 (2*q))*a (5*(P*d)) := by
  have hf' := hf.1
  have hm' := hm.2.1
  have h₄ := W_mono (Nat.mul_pos (by omega : 0<P*7) (by omega : 0<d))
    (Nat.mul_le_mul_right d (by omega : P*7≤x*5))
  have h₅ : 1009*P/700+1≤x := by
    have h₆ := hf.2.2.1
    omega
  have h₆ := W_mono (Nat.mul_pos (by omega : 0<(1009*P/700+1)*7) (by omega : 0<d))
    (Nat.mul_le_mul_right d (Nat.mul_le_mul_right 7 h₅))
  have hg : 0<shared p q r := Nat.gcd_pos_of_pos_left _ (h.hp.pos.trans_le
    (mult_lower h.hr.pos p))
  have hc : 0<4*part p q r := Nat.mul_pos (show 0<4 by decide)
    (missing_pos ((a (p*r)).lcm (a (q*r))) (pos _ (Nat.mul_pos h.hp.pos h.hq.pos)))
  have hb := Nat.pow_pos h.hb (n:=4*Nat.log 3 (2*q))
  have h₇ := pos _ (Nat.mul_pos (by omega : 0<(1009*P/700+1)*7) (by omega : 0<d))
  have h₈ := pos _ (Nat.mul_pos (by omega : 0<P*5) (by omega : 0<d))
  rw [mul_left_comm 7,←mul_assoc,mul_left_comm 5,←mul_assoc P]
  have hs := Nat.pow_pos hg (n:=2)
  have ht := Nat.pow_pos hc (n:=2)
  have h₀ := (Real.log_le_log_iff
    (by exact_mod_cast Nat.mul_pos hs h₇ :
      (0:ℝ) < ((shared p q r^2*a ((1009*P/700+1)*7*d) : ℕ) : ℝ))
    (by exact_mod_cast Nat.mul_pos (Nat.mul_pos ht hb) h₈ :
      (0:ℝ) < (((4*part p q r)^2*B^(4*Nat.log 3 (2*q))*a (P*5*d) : ℕ) : ℝ)))
  suffices h₉ : Real.log ((shared p q r^2*a ((1009*P/700+1)*7*d) : ℕ) : ℝ) ≤
      Real.log (((4*part p q r)^2*B^(4*Nat.log 3 (2*q))*a (P*5*d) : ℕ) : ℝ) by
    exact_mod_cast h₀.mp h₉
  rw [logmul hs h₇,logmul (Nat.mul_pos ht hb) h₈,logmul ht hb,
      Nat.cast_pow,Nat.cast_pow,Nat.cast_pow,Real.log_pow,Real.log_pow,Real.log_pow]
  push_cast
  unfold W at h₁ h₂ h₄ h₆
  unfold price tax at h₁ h₂
  push_cast at h₁ h₂
  linarith only [h₁,h₂,h₄,h₆]

theorem Base.fixed (h : Base p q r B) (hp : 2000≤p) (hq : p<q)
    (hf : First p P)
    (hg : ∀ u v, r≤u → 1009*u≤500*v →
      (4*pair p q)^2*B^(4*Nat.log 3 (2*q))*a u < a v) :
    ∃ S : Finset Entry, S.card ≤ 4*Nat.log 3 (2*q) ∧ ∀ d, Shift p P r d → 1<d →
      ∃ u ∈ S, u.sound (2*(p*q)) ∧ u.s*u.t*u.w*d<2*(p*q*r) ∧ u.dip B d := by
  obtain ⟨x,hm⟩ := hf.mid hp
  obtain ⟨S,hs,ha⟩ := h.lines hp hq hf hm (.inl rfl)
  obtain ⟨T,ht,hb⟩ := h.lines hp hq hf hm (.inr rfl)
  refine ⟨S∪T,(card_union_le ..).trans (by omega),?_⟩
  intro d hd hd'
  obtain ⟨he₁,he₂,he₃⟩ := ha d hd hd'
  obtain ⟨hf₁,hf₂,hf₃⟩ := hb d hd hd'
  by_contra! hh
  have hm₁ := he₃ (fun u hu => hh u (mem_union_left _ hu) (he₂ u hu) (he₁ u hu))
  have hm₂ := hf₃ (fun u hu => hh u (mem_union_right _ hu) (hf₂ u hu) (hf₁ u hu))
  have hh := h.combine hp hf hm hd' hm₁ hm₂
  have hk : 0<pair p q := Nat.pos_of_mul_pos_left (by
    rw [←pair_eq h.hp h.hq]
    exact pos _ (Nat.mul_pos h.hp.pos h.hq.pos) : 0<M (p*q)*pair p q)
  have ht : 0 < shared p q r :=
    Nat.gcd_pos_of_pos_left _ (h.hp.pos.trans_le (mult_lower h.hr.pos p))
  have hp₀ := Nat.pow_le_pow_left (Nat.mul_le_mul_left 4
    (Nat.le_of_dvd hk (part_dvd h.hp h.hq r))) 2
  have hu := Nat.mul_le_mul_right (B^(4*Nat.log 3 (2*q))) hp₀
  have h₁ : r≤5*(P*d) := by have := hd.1;have := Nat.le_mul_of_pos_left r h.hp.pos;omega
  have h₂ : 1009*(5*(P*d))≤500*(7*((1009*P/700+1)*d)) := by
    rw [←mul_assoc 5,←mul_assoc 7,←mul_assoc 1009,←mul_assoc 500]
    exact Nat.mul_le_mul_right d (by omega)
  exact (hg _ _ h₁ h₂).not_ge ((Nat.le_mul_of_pos_left _ (Nat.pow_pos ht)).trans
    (hh.trans (Nat.mul_le_mul_right _ hu)))

end A211384OddTriple.Weighted
#print axioms A211384OddTriple.Weighted.Base.fixed
