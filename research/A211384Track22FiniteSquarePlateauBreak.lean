import A211384Track22FiniteSquarePlateauTwo

/-!
# A tripling record cannot last beyond a factor independent of its location
-/
namespace A211384Rounding

variable {D i j t m M k B b z r w n p : ℕ}

def gridFactor (r k : ℕ) := 576*(4*(r*r+1)+1)^5 + gridCost k * (4*(r*r+1)+1)

theorem prime_not_binary_power (hp : Nat.Prime p) (hh : 3≤p) (hj : Q 2 p=2^j) : False := by
  obtain ⟨hp₁,hp₂⟩ := Nat.prime_def.mp hp
  have h₁ := odd_prime_not_even ⟨hp₁,hp₂⟩ hh
  have h₂ := prime_step ⟨hp₁,hp₂⟩ hh
  have h₃ := divides (by omega : 2∣p-1)
  have h₄ := divides (Nat.dvd_mul_right (2:ℕ) p)
  rw [show a 2=3 by decide] at h₃ h₄
  rw [←quot 2,hj] at h₄
  rcases Nat.prime_three.dvd_mul.mp h₄ with ht|ht
  · have := Nat.prime_three.dvd_of_dvd_pow ht
    omega
  omega

theorem TripleCap.grid_break (h : TripleCap r w) (hn : Prior n)
    (hz : 1<z) (hr : Q 3 z=r) (hk : 1≤k) (hs : r≤3^k)
    (hw : gridFactor r k*z≤w) (hl : w<n) : False := by
  let b := 4*(r*r+1)+1
  have hb : 2*(2*(r*r+1))*z<b*z := Nat.mul_lt_mul_of_pos_right
    (by unfold b;omega) (by omega)
  have h₀ : 576*b^5*z + gridCost k*(b*z)≤w := by
    unfold gridFactor at hw
    rw [Nat.add_mul,Nat.mul_assoc (gridCost k)] at hw
    exact hw
  have h₁ := Nat.le_mul_of_pos_left z (by omega : 0<2*(r*r+1))
  obtain ⟨p,hp,ha,hc⟩ := Nat.exists_prime_lt_and_le_two_mul (2*(r*r+1)*z) (by omega)
  rw [←Nat.mul_assoc] at hc
  have hd := h.grid_tail hn hz hr ha.le (by omega : p<b*z) (by omega) hl
  have he := Nat.mul_le_mul_left (gridCost k) (by omega : p≤b*z)
  have hr' : 1≤r := by
    have := q_pos (by decide : 0<3) (by omega : 0<z)
    omega
  have hr₁ : (1:ℝ)≤r := by exact_mod_cast hr'
  have hr₀ : (0:ℝ)<r := by linarith
  have hs₀ := Real.logb_nonneg (by norm_num : (1:ℝ)<3) hr₁
  have hs₁ : Real.logb 3 r≤k := by
    rw [Real.logb_le_iff_le_rpow (by norm_num) hr₀,Real.rpow_natCast]
    exact_mod_cast hs
  have hm := Real.rpow_logb (by norm_num : (0:ℝ)<3) (by norm_num) hr₀
  obtain ⟨j,hj⟩ := h.grid_two hn hp.one_lt hd hk hs₀ hs₁ hm (by omega) hl
  exact prime_not_binary_power hp (by omega) hj

end A211384Rounding
#print axioms A211384Rounding.prime_not_binary_power
#print axioms A211384Rounding.TripleCap.grid_break
