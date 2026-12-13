import A211384SixthScaled

/-!
# A common denominator for cube classes

Suppose NU=(H−1)C³ and NV=(H+1)D³, where U=YH+1 and V=U+H.
Set M=C+D and d=C−D. Then

    (3Hd−M)M² + Hd³ + 4HN = 3Md².

The two sides force M < 3d² or H < N except at exact cancellation.
There N=2d³ and 16U=(H−1)(3H+1)³, whence H divides 17.
-/

namespace A211384Sixth
set_option maxHeartbeats 2400000

private theorem exact_cube {H N C D d M Y : ℕ} (hh : 1 < H) (hd : 0 < d)
    (hm : M = C+D) (hc : C = D+d)
    (hu : N*(Y*H+1)=(H-1)*C^3)
    (he : 3*H*d*M^2 + H*d^3 + 4*H*N = M^3 + 3*M*d^2)
    (hz : 3*H*d=M) : H=17 := by
  have hN : N=2*d^3 := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < 4*H by omega)
    have h₁ : 3*H*d*M^2=M^3 := by rw [hz]; ring
    have h₂ : 3*M*d^2 = 9*H*d^3 := by rw [← hz];ring
    rw [h₁,h₂] at he
    nlinarith only [he]
  have hC : 2*C=d*(3*H+1) := by
    have h₁ : d*(3*H+1)=3*H*d+d := by ring
    omega
  have hA : 16*(Y*H+1)=(H-1)*(3*H+1)^3 := by
    apply Nat.eq_of_mul_eq_mul_left (pow_pos hd 3)
    rw [hN] at hu
    calc
      _ = 8*(2*d^3*(Y*H+1)) := by ring
      _ = (H-1)*(2*C)^3 := by rw [hu]; ring
      _ = _ := by rw [hC]; ring
  have hd₁ : (17 : ℕ) ≡ 0 [MOD H] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    have hA' := congrArg (fun n : ℕ => (n : ZMod H)) hA
    have hmin : ((H-1:ℕ) : ZMod H) = -1 := by
      rw [Nat.cast_sub (by omega),ZMod.natCast_self,Nat.cast_one,zero_sub]
    push_cast at hA' ⊢
    simp only [ZMod.natCast_self,hmin,mul_zero,zero_add,one_pow,mul_one] at hA'
    linear_combination hA'
  have h₀ := (Nat.dvd_prime (by decide : Nat.Prime 17)).mp (Nat.modEq_zero_iff_dvd.mp hd₁)
  omega

private theorem nonzero_cube {H N d M : ℕ} (hh : 1 < H)
    (hd : 0 < d) (_hM : 0 < M)
    (he : 3*H*d*M^2 + H*d^3 + 4*H*N = M^3 + 3*M*d^2)
    (hz : 3*H*d≠M) : M < 3*d^2 ∨ H < N := by
  rcases lt_or_gt_of_ne hz with h|h
  · right
    have h₁ := Nat.mul_le_mul_right (M^2) (show 3*H*d+1 ≤ M by omega)
    rw [add_mul,one_mul,← pow_succ'] at h₁
    change 3*H*d*M^2+M^2 ≤ M^3 at h₁
    have h₂ := Nat.mul_le_mul_right (d^2) (show H*d ≤ 3*M by nlinarith only [h])
    rw [show H*d*d^2=H*d^3 by ring] at h₂
    have h₃ : 3*H < M := (Nat.le_mul_of_pos_right (3*H) hd).trans_lt h
    have h₄ := Nat.pow_lt_pow_left h₃ (by decide : 2 ≠ 0)
    have h₅ : 4*H*H < 4*H*N := by
      have hl : 4*H*H < M^2 := by nlinarith only [h₄,sq_nonneg H]
      omega
    exact Nat.lt_of_mul_lt_mul_left h₅
  left
  have h₁ := Nat.mul_le_mul_right (M^2) (show M+1 ≤ 3*H*d by omega)
  rw [add_mul,one_mul,← pow_succ'] at h₁
  change M^3+M^2 ≤ 3*H*d*M^2 at h₁
  have h₂ := Nat.mul_pos (show 0 < H by omega) (pow_pos hd 3)
  have h₃ : M^2 < 3*M*d^2 := by omega
  rw [sq,mul_comm 3 M,mul_assoc] at h₃
  exact Nat.lt_of_mul_lt_mul_left h₃


theorem cube {H N C D Y : ℕ} (hh : 1 < H) (hN : 0 < N) (hY : H ≤ Y+1)
    (hu : N*(Y*H+1)=(H-1)*C^3)
    (hv : N*((Y+1)*H+1)=(H+1)*D^3) :
    H=17 ∨ H<N ∨ H^6 ≤ 3456*N*(Y+1) := by
  have ht : (H-1)*C^3+C^3=H*C^3 := by
    rw [← add_one_mul,Nat.sub_add_cancel (by omega)]
  have he : H*C^3+H*N = H*D^3+D^3+C^3 := by nlinarith only [ht,hu,hv]
  have hC : H*N ≤ C^3 := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < H-1 by omega)
    rw [← hu,mul_comm N]
    rw [← mul_assoc (H-1)]
    exact Nat.mul_le_mul_right _ ((Nat.mul_le_mul_right H (show H-1 ≤ Y by omega)).trans (by omega))
  have hdc : D^3 < C^3 := by
    by_contra! hn
    have hd₁ := Nat.mul_le_mul_left H hn
    have hn₁ := Nat.mul_pos (show 0 < H by omega) hN
    omega
  have hcd : D<C := lt_of_not_ge fun h => hdc.not_ge (Nat.pow_le_pow_left h 3)
  let M := C+D
  obtain ⟨d,hc⟩ := Nat.exists_eq_add_of_le hcd.le
  have hd : 0<d := by omega
  have hM : 0<M := by unfold M;omega
  have hr : 3*H*d*M^2 + H*d^3 + 4*H*N = M^3 + 3*M*d^2 := by
    unfold M
    rw [hc] at he ⊢
    nlinarith only [he]
  by_cases hz : 3*H*d=M
  · exact .inl (exact_cube hh hd rfl hc hu hr hz)
  rcases nonzero_cube hh hd hM hr hz with h|h
  · right;right
    have hh₁ : H*d ≤ 2*C := by
      apply Nat.le_of_mul_le_mul_right _ (pow_pos (show 0 < C by omega) 2)
      have hsub : d*C^2+D^3 ≤ C^3 := by
        rw [hc]
        nlinarith only [Nat.zero_le (D^2*d),Nat.zero_le (D*d^2)]
      have hsub' := Nat.mul_le_mul_left H hsub
      nlinarith only [hsub',he,hdc,Nat.zero_le (H*N)]
    have hh₂ : H^2 ≤ 12*C := by
      apply Nat.le_of_mul_le_mul_right _ (pow_pos hd 2)
      have hm : C ≤ 3*d^2 := by unfold M at h; omega
      have hs := Nat.pow_le_pow_left hh₁ 2
      have hb := Nat.mul_le_mul_left C hm
      nlinarith only [hs,hb]
    have hh₃ : C^3 ≤ 2*N*(Y+1) := by
      apply Nat.le_of_mul_le_mul_left _ (show 0<H-1 by omega)
      rw [← hu]
      have h₁ := Nat.mul_le_mul_left N (show Y*H+1 ≤ H*(Y+1) by nlinarith)
      have h₂ := Nat.mul_le_mul_right (N*(Y+1)) (show H ≤ 2*(H-1) by omega)
      nlinarith only [h₁,h₂]
    have hh₄ := Nat.pow_le_pow_left hh₂ 3
    nlinarith only [hh₄,hh₃]
  exact .inr (.inl h)

end A211384Sixth
