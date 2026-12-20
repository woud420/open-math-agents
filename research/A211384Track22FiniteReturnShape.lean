import A211384Track22FiniteReturnPairRange
import A211384Track22FiniteSpanGridProducts

/-!
# Only adjacent prime deletions survive the interpolation test
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem ReturnRough.fourth (h : ReturnRough p z 1) (hh : SmallFour z) (hz : 0<z) : p^4≤z := by
  obtain ⟨i,j,f,g,hi,hj,hf',hg,h₁,h₂,h₃⟩ := hh
  have hi' : p≤ i := by
    by_cases he : i=p
    · omega
    have hv := h i (Nat.mem_primeFactors.mpr ⟨prime_iff.mp hi.prime,hi.dvd,hz.ne'⟩) he
    simp at hv;omega
  have he' := span_root_dvd (z:=z) (e:={i,j,f,g}) (by
    intro p hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl <;> assumption)
  have hb := Nat.le_of_dvd hz he'
  simp [spanRoot,show i≠j by omega,show i≠f by omega,show i≠g by omega,
    show j≠f by omega,show j≠g by omega,show f≠g by omega] at hb
  apply Nat.le_trans _ hb
  rw [show p^4=p*(p*(p*p)) by ring]
  exact Nat.mul_le_mul hi' (Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (by omega)))

theorem Prior.return_middle_rise (h : Prior n) (hp : IsPrime p) (h₁ : 5≤p)
    (hr : r∈z.primeFactors) (ht : p<r) (hl : r+3<2*p)
    (hs : 2*p+3≤s) (hz : 4*(p*p)≤z) (hn : z≤n) :
    Q p (z/r)*Q p (z/s)*a (z/(p-1)+1)*a (z/s)≤a (z-1)^2 := by
  have hy := Nat.mul_div_cancel' (Nat.mem_primeFactors.mp hr).2.1
  have hv := (tie_mass_div hr).1
  have hw := Nat.mul_lt_mul_of_pos_right ht hv
  rw [hy] at hw
  obtain ⟨ha,hb,hc,hd⟩ := return_scale_indices h₁ hz hs
  have ho : ¬2∣p := odd_prime_not_even hp (by omega)
  have he : ¬2∣(p-2) := by omega
  have hx : Q p (z/r)*a (z/(2*p-3)+1)≤a (z-1) := by
    have h₀ := Nat.mul_lt_mul_of_pos_left (show r<2*p-3 by omega) hv
    rw [Nat.mul_comm _ r,hy] at h₀
    exact le_trans (Nat.mul_le_mul_left _ (term_mono
      ((Nat.div_lt_iff_lt_mul (by omega : 0<2*p-3)).mpr h₀))) (by
      rw [quot];exact term_mono (by omega))
  have hy' := h.product (by decide : 0<2) (by omega : 0<p-2) ha (.inr he) (lt_of_lt_of_le hc hn)
  have hj := le_trans (Nat.mul_le_mul (term_mono hb) (term_mono hd))
    (le_trans hy' (Nat.mul_le_mul_right _ (term_mono (Nat.le_sub_one_of_lt hc))))
  rw [Nat.mul_right_comm (Q p ..*_) (a ..),Nat.mul_assoc (Q p ..) (Q p ..),quot,Nat.mul_assoc]
  rw [Nat.pow_two]
  exact le_trans (Nat.mul_le_mul_left _ (le_trans (Nat.le_of_eq (Nat.mul_comm ..)) hj))
    (by rw [Nat.mul_left_comm];exact Nat.mul_le_mul_left _ hx)

end A211384Rounding
#print axioms A211384Rounding.ReturnRough.fourth
#print axioms A211384Rounding.Prior.return_middle_rise
