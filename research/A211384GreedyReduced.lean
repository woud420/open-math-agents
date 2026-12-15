import A211384GreedyDisjoint

/-!
# Descent after reducing both interval lengths modulo the second divisor
-/
namespace A211384Greedy
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC
set_option maxHeartbeats 2000000

variable {n i j t S R G X Y u r m : ℕ}

theorem reduced_unit (h : r ≡ G*u [MOD Y]) (hg : 0 < G) (hm : G ≤ m)
    (h₀ : r%Y < 2*(u%Y)) (h₁ : m*(u%Y) < Y+r%Y) : G = 1 := by
  have h' : r%Y ≡ G*(u%Y) [MOD Y] := by
    unfold Nat.ModEq at *
    rwa [Nat.mod_mod, Nat.mul_mod_mod]
  by_contra! hn
  have h₂ := h₀.trans_le (Nat.mul_le_mul_right _ (show 2 ≤ G by omega))
  have h₃ := Nat.le_of_dvd (Nat.sub_pos_of_lt h₂) ((Nat.modEq_iff_dvd' h₂.le).mp h')
  have := Nat.mul_le_mul_right (u%Y) hm
  omega

theorem reduced_repeat (hs : X∣S) (hr : X∣R) (hs' : Y∣S-1)
    (hr' : Y∣R-G) (hs₀ : 0 < S) (hg : G ≤ R) :
    R/X ≡ G*(S/X) [MOD Y] := by
  obtain ⟨v,hv⟩ := hs'
  obtain ⟨s,hs'⟩ := hr'
  rw [mul_comm] at hv hs'
  have h := Nat.div_mul_cancel hs
  have h' := Nat.div_mul_cancel hr
  exact (block_transfer (show S/X*X=v*Y+1 by omega)
    (show R/X*X=s*Y+G by omega)).1

theorem reduced_descent (hu : Bad n) (hi : i < n) (hj : 26 ≤ j)
    (hl : j < n) (ht : j ≤ t) (hc : ¬j.Prime)
    (h₀ : X∣a n-a i) (h₁ : X∣a t-a (j-1))
    (h₂ : Y∣a (n-1)-a i) (h₃ : Y∣a t-a j)
    (hr : (a t-a (j-1))/X%Y < 2*((a n-a i)/X%Y))
    (hb : M j*((a n-a i)/X%Y) < Y+(a t-a (j-1))/X%Y) :
    Bad j ∧ Earlier n := by
  have h₄ := increasing hi
  have h₅ := increasing (show j-1 < j by omega)
  have h₆ := increasing.monotone ht
  have h₇ := hu.2.2.2.2
  have h := reduced_repeat (Y:=Y) (G:=a j-a (j-1)) h₀ h₁
    (by rwa [show a n-a i-1=a (n-1)-a i by omega])
    (by rwa [show a t-a (j-1)-(a j-a (j-1))=a t-a j by omega])
    (by omega) (by omega)
  have he := reduced_unit h (by omega) (greedy j (by omega)) hr hb
  have hbad : Bad j := ⟨by omega,hc,by omega,by omega,by omega⟩
  exact ⟨hbad,j,hl,hbad⟩

end A211384Greedy
#print axioms A211384Greedy.reduced_descent
