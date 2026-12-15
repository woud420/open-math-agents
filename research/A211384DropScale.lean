import A211384DropCarry

/-!
# A quantitative restriction at every decrease of a dilation quotient
-/
namespace A211384Drop
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
set_option maxHeartbeats 2000000

/-- A fall by at least h to v allows at most ceil(v/h) multiples of the modulus. -/
theorem falling {n k v h : ℕ} (hn : 3≤n) (hk : 0<k) (_hh : 0<h)
    (hv : mult k n=v) (hw : v+h ≤ mult k (n-1)) :
    ∃ r, 0<r ∧ a n=r*M n ∧ h*(r-1)<v ∧ carry k n ∣ v*r ∧
      h*a (n-1)<v*(a n-a (n-1)) := by
  let r := a n/M n
  have h₀ : a n=r*M n := (Nat.div_mul_cancel (modulus_dvd hn)).symm
  have h₁ := pos _ (show 0<n by omega)
  have h₂ : 0<r := Nat.pos_of_mul_pos_right (by omega : 0<r*M n)
  have h₃ := (Nat.mul_le_mul_right (a (n-1)) hw).trans_lt (show
      mult k (n-1)*a (n-1)<v*a n by
    rw [←mult_eq,←hv,←mult_eq];exact increasing (Nat.mul_lt_mul_of_pos_left (by omega) hk))
  have h₄ : h*a (n-1)<v*(a n-a (n-1)) := by rw [Nat.mul_sub];rw [add_mul] at h₃;omega
  have h₅ := greedy n hn
  have h₆ : (r-1)*M n≤a (n-1) := by rw [Nat.sub_mul,one_mul];omega
  have h₇ := ((Nat.mul_le_mul_left h h₆).trans_lt h₄).trans_le (Nat.mul_le_mul_left v h₅)
  rw [←mul_assoc] at h₇
  refine ⟨r,h₂,h₀,Nat.lt_of_mul_lt_mul_right h₇,?_,h₄⟩
  rw [←hv]
  exact at_step hk hn

theorem bound {n k v h : ℕ} (hn : 3≤n) (hk : 0<k) (hh : 0<h)
    (hv : mult k n=v) (hw : v+h ≤ mult k (n-1)) :
    carry k n ≤ v*((v-1)/h+1) := by
  obtain ⟨r,hr,_,hl,hc,_⟩ := falling hn hk hh hv hw
  have hv₀ := (mult_lower (by omega : 0<n) k).trans_eq hv
  have hl' : r-1≤(v-1)/h := by rw [Nat.le_div_iff_mul_le hh,mul_comm];omega
  exact (Nat.le_of_dvd (Nat.mul_pos (by omega) hr) hc).trans
    (Nat.mul_le_mul_left v (by omega))

theorem two {n : ℕ} (hn : 3≤n) (hv : mult 2 n=2) (hw : 2 < mult 2 (n-1)) :
    carry 2 n ∣ 4 ∧ (carry 2 n ∣ 2 ∨ (carry 2 n=4 ∧
      a n=2*M n ∧ mult 2 (n-1)=3)) := by
  obtain ⟨r,hr,ha,hl,hc,_⟩ := falling hn (by decide : 0<2) (by decide : 0<1) hv hw
  have h₀ : r=1 ∨ r=2 := by omega
  rcases h₀ with h|h
  · subst r
    exact ⟨hc.trans (by decide),.inl hc⟩
  subst r
  refine ⟨hc,?_⟩
  by_cases hd : carry 2 n∣2
  · exact .inl hd
  have he : carry 2 n=4 := by
    have := Nat.le_of_dvd (by decide : 0<2*2) hc
    generalize carry 2 n=c at *
    interval_cases c <;> first | rfl | contradiction
  refine .inr ⟨he,ha,?_⟩
  by_contra! h
  have hg := bound hn (by decide : 0<2) (by decide : 0<2) hv (by omega)
  omega

theorem shared {n g : ℕ} (hn : 3≤n) (hv : mult 2 n=2) (hw : 2 < mult 2 (n-1))
    (h : ∀ p ∈ n.primeFactors, g ∣ mult 2 (n/p)) : g∣4 :=
  (common (by decide : 0<2) hn h).trans (two hn hv hw).1

#print axioms falling
#print axioms bound
#print axioms two
#print axioms shared
end A211384Drop
