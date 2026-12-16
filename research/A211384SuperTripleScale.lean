import A211384SuperTriplePlan

/-!
# Scaling the second prime by three
-/
namespace SuperGrowth.Triple
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 Filter
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000

variable {p q r x y z d N G C l B t : ℕ}

namespace Seven

variable {A i j u v : ℕ}

def Strict (p q : ℕ) := ∃ A i j x y u v, Fit p q A i j x y u v ∧ q<y*i ∧ q<v*j

theorem Strict.step {m : ℕ} (h : Strict p q) (hm : m/3=q) : Strict p m := by
  obtain ⟨A,i,j,x,y,u,v,h,h₁,h₂⟩ := h
  have h₀ : q≤m := by omega
  have h₃ := Nat.mul_le_mul_left (2*p) (show 3*q≤m by omega)
  have h₄ := Nat.mul_le_mul_left (2*p) h₀
  have h₅ := h.top
  have h₆ := h.top'
  have h₇ : m<3*y*i := by rw [mul_assoc]; omega
  have h₈ : m<3*v*j := by rw [mul_assoc]; omega
  refine ⟨A,i,j,x,3*y,u,3*v,⟨h.sa,h.si,h.sj,h.sx,smooth_mul three h.sy,
    h.su,smooth_mul three h.sv,h.oi,h.oj,?_,?_,h.le,h₇.le,h₈.le,
    h.hi.trans_le h₄,h.hi'.trans_le h₄,?_,?_,h.meet,h.endgap⟩,h₇,h₈⟩
  · exact h.ox.imp_right fun hn hd => hn ((Nat.prime_two.dvd_mul.mp hd).resolve_left (by decide))
  · exact h.ou.imp_right fun hn hd => hn ((Nat.prime_two.dvd_mul.mp hd).resolve_left (by decide))
  · rw [show x*(3*y)*i=3*(x*y*i) by ring]
    exact (Nat.mul_lt_mul_of_pos_left h₅ (by decide : 0<3)).trans_le
      ((show 3*(2*p*q) = 2*p*(3*q) by ring).le.trans h₃)
  rw [show u*(3*v)*j=3*(u*v*j) by ring]
  exact (Nat.mul_lt_mul_of_pos_left h₆ (by decide : 0<3)).trans_le
    ((show 3*(2*p*q) = 2*p*(3*q) by ring).le.trans h₃)

theorem scale {b : ℕ} (hb : 0<b) (hq : b≤q)
    (hs : ∀ m, b≤m → m<3*b → Strict p m) : Plan p q := by
  suffices Strict p q by
    obtain ⟨A,i,j,x,y,u,v,h,_,_⟩ := this
    exact ⟨A,i,j,x,y,u,v,h⟩
  induction q using Nat.strong_induction_on with
  | ind q ih =>
    by_cases hh : q<3*b
    · exact hs _ hq hh
    exact (ih (q/3) (by omega) (by omega)).step rfl

abbrev supported (x : ℕ) := x ∣ 210^12

theorem smooth (h : supported x) : Smooth x := by
  refine ⟨Nat.pos_of_dvd_of_pos h (by decide),fun p hp hd => ?_⟩
  have he : p∣210 := hp.dvd_of_dvd_pow (hd.trans h)
  rw [show 210=2*3*5*7 by decide] at he
  simp only [hp.dvd_mul] at he
  rcases he with ((h|h)|h)|h
  all_goals exact (Nat.le_of_dvd (by decide) h).trans (by decide)

end Seven

end SuperGrowth.Triple
#print axioms SuperGrowth.Triple.Seven.scale
#print axioms SuperGrowth.Triple.Seven.smooth
