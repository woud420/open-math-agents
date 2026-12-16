import A211384TriFiveGrid

/-!
# Three possible half-index quotients with a predecessor of the form 25q
-/
namespace A211384Edge
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy A211384GreedyTable.Fifth
set_option maxHeartbeats 8000000
set_option maxRecDepth 48000

variable {m s q : ℕ}

theorem five_half (hm : 13 ≤ m) (hu : Bad (2*(2*m))) (hv : mult 2 (2*m)=2)
    (he : a (2*m)=2*a (2*m-1)+1) (hq : q.Prime) (hs : s=5*q)
    (h : 2*(2*m)-1=5*s) (hmin : ¬Earlier (2*(2*m))) :
    (mult 2 m=7 ∨ mult 2 m=11 ∨ mult 2 m=15) ∧ mult 3 m=mult 2 m+1 ∧
    a (3*m)=a (2*m)+a m ∧ mult 2 (2*s)∈({3,6} : Finset ℕ) := by
  obtain ⟨_,ha,_,hb,hc,hd⟩ := five_grid hm hu hv he hq hs h
  have hw := (exact_before (by omega) hu hv he).2.2.1
  have h₀ := (seven_floor hm he hw (by omega : 4*m-2 < 2*(2*m)) hmin).1
  have h₁ := (half_facts hm he).2.2.1
  obtain ⟨h₂,_,h₃⟩ := triple_between hm he hw
  have h₄ := increasing (show s < m by omega)
  have h₅ := increasing (show 3*s < 3*m by omega)
  have h₆ := increasing (show 3*m < 4*s by omega)
  rw [mult_eq 3 s,hc] at h₅
  rw [mult_eq 4 s,hd] at h₆
  have hh := increasing.id_le s
  have h₇ := Nat.lt_of_mul_lt_mul_right (show mult 2 m*a m < 16*a m by rw [←mult_eq];omega)
  have h₈ : (mult 2 m=7 ∨ mult 2 m=11 ∨ mult 2 m=15) ∧ mult 3 m=mult 2 m+1 := by
    have h₉ := Nat.lt_of_mul_lt_mul_right (show (2*mult 3 m)*a m < (3*mult 2 m)*a m by
      rw [mul_assoc,mul_assoc,←mult_eq,←mult_eq];omega)
    rw [mult_eq 3 m] at h₅ h₆
    rw [mult_eq 2 m] at he
    have hupper : mult 3 m < 24 := by omega
    have hb : 3 < a s := by
      have hb₁ : 5000000 < 2*(2*m) := lt_of_not_ge fun H => bounded _ H hu
      exact lt_of_lt_of_le (by omega : 3 < s) hh
    clear * - h₀ h₁ h₂ h₃ h₇ h₅ h₆ he ha hupper hb
    rcases (show mult 2 m=7 ∨ mult 2 m=9 ∨ mult 2 m=11 ∨ mult 2 m=13 ∨ mult 2 m=15 by omega)
      with hT|hT|hT|hT|hT <;>
      rcases (show mult 3 m=8 ∨ mult 3 m=12 ∨ mult 3 m=16 ∨ mult 3 m=20 by omega)
        with hV|hV|hV|hV <;> rw [hT] at he <;> rw [hV] at h₅ h₆ <;> omega
  refine ⟨h₈.1,h₈.2,?_,?_⟩
  · rw [mult_eq 3 m,h₈.2,add_mul,one_mul,←mult_eq]
  have h₉ := mult_eq 2 (2*s)
  rw [show 2*(2*s)=4*s by omega,mult_eq 4 s,hd,mult_eq 2 s,←mul_assoc] at h₉
  have h₁₀ := Nat.eq_of_mul_eq_mul_right (pos s (by omega)) h₉
  simp only [Finset.mem_insert,Finset.mem_singleton]
  rcases hb with h|h <;> rw [h] at h₁₀ <;> omega

end A211384Edge
#print axioms A211384Edge.five_half
