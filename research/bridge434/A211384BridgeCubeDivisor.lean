import A211384BridgeCubeHalf

/-!
# Small divisors near a third root of unity

Assume V=(H+1)r⁶ with V≡1 modulo H. If a large divisor Q of V
satisfies ZQ≡−1 modulo H for small Z, then H+1 has to be a square.
The three possible exponents of r in Q give two positive sums of
cubes and one difference of squares.
-/

namespace A211384Bridge.UpperCube
open A211384ABC
set_option maxHeartbeats 2200000

variable {H r Q S T Z R : ℕ}

private theorem cubes (h : 1<H) (hl : 100000*L 2≤L H)
    (hz : 0<Z) (hs : 0<S) (hz' : L Z≤L H/10) (hs' : L S≤L H/10)
    (ht : T^3 ≡ 1 [MOD H]) (hd : H ∣ Z*T+S) : False := by
  have h₀ : H ∣ Z^3+S^3 := by
    have h₁ := (ZMod.natCast_eq_zero_iff ..).mpr hd
    have h₂ := (ZMod.natCast_eq_natCast_iff ..).mpr ht
    apply (ZMod.natCast_eq_zero_iff ..).mp
    push_cast at *
    linear_combination (↑Z^2*↑T^2-↑Z*↑T*↑S+↑S^2)*h₁ - ↑Z^3*h₂
  have h₁ : Z^3+S^3<H-1 := by
    apply log_small h (by positivity) hl
    have h₂ := lmono (show 0<Z^3+S^3 by positivity)
      (show Z^3+S^3≤2*max (Z^3) (S^3) by omega)
    rw [lmul (by decide) (by positivity)] at h₂
    have h₃ : L (max (Z^3) (S^3))≤3*L H/10 := by
      apply log_max <;> rw [lpow] <;> norm_num <;> linarith only [hz',hs']
    linarith only [h₂,h₃,hl,lpos h]
  have h₂ := Nat.le_of_dvd (show 0<Z^3+S^3 by positivity) h₀
  omega

private theorem squares
    (hz : 0<Z) (hz' : Z^2<S) (hs : S<H) (hs' : S ∣ H+1)
    (ht : T^2 ≡ 1 [MOD H]) (hd : H ∣ Z*T+S) :
    ∃ u : ℕ, H+1=u^2 := by
  have h₀ : Z^2 ≡ S^2 [MOD H] := by
    have h₁ := (ZMod.natCast_eq_zero_iff ..).mpr hd
    have h₂ := (ZMod.natCast_eq_natCast_iff ..).mpr ht
    apply (ZMod.natCast_eq_natCast_iff ..).mp
    push_cast at *
    linear_combination (↑Z*↑T-↑S)*h₁ - ↑Z^2*h₂
  have h₁ : S≤S^2 := Nat.le_self_pow (by decide : 2≠0) _
  obtain ⟨A,hA⟩ := h₀.dvd'
  have h₂ : S^2+A=(H+1)*A+Z^2 := by rw [add_mul,one_mul];omega
  have h₃ : A<S := by
    by_contra! ha
    have h₄ := Nat.mul_le_mul hs.le ha
    rw [←sq] at h₄
    have h₅ := pow_pos hz 2
    omega
  have h₄ : A ≡ Z^2 [MOD S] := by
    have h₅ : S^2 ≡ 0 [MOD S] := (dvd_pow_self _ (by decide : 2≠0)).modEq_zero_nat
    have h₆ := h₅.add_right A
    rw [h₂,zero_add] at h₆
    simpa using (h₆.symm.trans ((hs'.modEq_zero_nat.mul_right A).add_right (Z^2)))
  have h₅ : S^2=Z^2*(H+1) := by
    rw [h₄.eq_of_lt_of_lt h₃ hz',mul_comm (H+1)] at h₂
    exact Nat.add_right_cancel h₂
  obtain ⟨u,hu⟩ := (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp
    (show Z^2 ∣ S^2 from ⟨_,h₅⟩)
  rw [hu,mul_pow] at h₅
  exact ⟨u,(Nat.eq_of_mul_eq_mul_left (pow_pos hz 2) h₅).symm⟩

private theorem complementary (he : H+1=R*S) (hd : H ∣ Z*(R*T)+1) :
    H ∣ Z*T+S := by
  apply (ZMod.natCast_eq_zero_iff ..).mp
  have h₁ := (ZMod.natCast_eq_zero_iff ..).mpr hd
  have h₂ := congrArg (fun x : ℕ => (x : ZMod H)) he
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_one,ZMod.natCast_self,zero_add] at *
  linear_combination ↑S*h₁+↑Z*↑T*h₂

theorem square_of_large_divisor (h : 1<H) (hl : 100000*L 2≤L H)
    (hr : r.Prime) (hr' : 49*L H≤100*L r) (hr'' : 100*L r≤51*L H)
    (hz : 0<Z) (hz' : 50*L Z≤L H) (hq : Q ∣ (H+1)*r^6)
    (hq' : 197*L H≤100*L Q) (hq'' : 100*L Q≤202*L H)
    (ht : r^6 ≡ 1 [MOD H]) (hd : H ∣ Z*Q+1) :
    ∃ u : ℕ, H+1=u^2 := by
  obtain ⟨R,w,hR,hw,he⟩ := Nat.dvd_mul.mp hq
  obtain ⟨k,hk,rfl⟩ := (Nat.dvd_prime_pow hr).mp hw
  obtain ⟨S,hS⟩ := hR
  have h₀ := lpos h
  have hp := hr.pos
  have h₁ := lpos hr.one_lt
  have h₂ := lmono (show 0<H by omega) (show H≤H+1 by omega)
  have h₃ := lmono (Nat.succ_pos H) (show H+1≤2*H by omega)
  rw [lmul (by decide) (by omega)] at h₃
  have hpR : 0<R := Nat.pos_of_mul_pos_right (show 0<R*S by omega)
  have hpS : 0<S := Nat.pos_of_mul_pos_left (show 0<R*S by omega)
  have h₄ := congrArg L hS
  rw [lmul hpR hpS] at h₄
  have h₅ := congrArg L he
  rw [lmul hpR (pow_pos hp k),lpow] at h₅
  have h₆ : 0≤L R := by simpa [L] using lmono (show 0<1 by decide) hpR
  have h₇ : 0≤L S := by simpa [L] using lmono (show 0<1 by decide) hpS
  have h₈ : 2≤k := by
    by_contra! hk'
    have h₉ : (k:ℝ)≤1 := by exact_mod_cast (show k≤1 by omega)
    linarith only [mul_le_mul_of_nonneg_right h₉ h₁.le,h₅,h₇,h₄,h₃,hr'',h₀,hl,hq']
  have h₉ : k≤4 := by
    by_contra! hk'
    have ha : (5:ℝ)≤k := by exact_mod_cast (show 5≤k by omega)
    linarith only [mul_le_mul_of_nonneg_right ha h₁.le,h₅,h₆,hr',h₀,hq'']
  rw [←he] at hd
  interval_cases k
  · norm_num at h₅
    exfalso
    apply cubes h hl hz hpS (by linarith only [hz',h₀]) _ _ (complementary hS hd)
    · linarith only [h₅,h₄,h₃,hq',hr'',hl,h₀]
    rw [←pow_mul]
    exact ht
  · norm_num at h₅
    apply squares hz _ _ ⟨_,hS.trans (mul_comm ..)⟩ _ (complementary hS hd)
    · by_contra! hs
      have ha := lmono hpS hs
      rw [lpow] at ha
      norm_num at ha
      linarith only [h₅,h₄,h₂,hq'',hr',hz',h₀,ha]
    · by_contra! hs
      have ha := lmono (show 0<H by omega) hs
      linarith only [h₅,h₄,h₃,hq',hr'',h₀,hl,ha]
    rw [←pow_mul]
    exact ht
  norm_num at h₅
  rw [←mul_assoc] at hd
  exfalso
  apply cubes h hl (Nat.mul_pos hz hpR) (by decide) _ _ _ hd
  · rw [lmul hz hpR]
    linarith only [h₅,hq'',hr',hz',h₀]
  · simp only [L,Nat.cast_one,Real.log_one]
    unfold L at h₀
    linarith only [h₀]
  rw [show (r^4)^3=(r^6)^2 by ring]
  simpa using ht.pow 2

#print axioms square_of_large_divisor

end A211384Bridge.UpperCube
