import A211384HalfMultiplier

/-!
# A cubic bound at an upper prime half-index

Let p+1 = 2q, both prime, E = a(q), K = a(p−1)/(E−1), L = a(p+1)/E.
Under a(p²) = a(p)² and 2 < K < E, reducing twice modulo L gives

    L ∣ (R−d²) (R−d²−2d),   R = K(K−2)/E,   d = L−K.

Here d is 0, 1 or 2. The case d = 0 forces K to divide R < K.
The exceptional roots at d = 1,2 can be analyzed separately.
-/

namespace A211384ExactHalf
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384Prefix A211384Research

set_option maxHeartbeats 2000000

private theorem residue {X E K L R : ℕ}
    (hE : 0 < E) (hX : X+K = K*E+1)
    (hR : E*R + 2*K = K^2)
    (hdiv : L*E ∣ X^2-1) (hx : 0 < X) :
    L ∣ K^2*E+2*K+R-2*K^2 ∧
    (K : ZMod L)^2*E + 2*K + R = 2*(K : ZMod L)^2 := by
  have hh : X^2-1 + E*(2*K^2) = E*(K^2*E+2*K+R) := by
    have h₀ : X^2-1+1=X^2 := Nat.sub_add_cancel (Nat.one_le_pow _ _ hx)
    have h₁ : X^2+2*X*K+K^2=(K*E+1)^2 := by rw [← hX]; ring
    have h₂ := congrArg (fun v => 2*K*v) hX
    have h₃ := congrArg (fun v => E*v) hR
    nlinarith only [h₀,h₁,h₂,h₃]
  obtain ⟨w,hw⟩ := hdiv
  have he : K^2*E+2*K+R = L*w+2*K^2 := by
    apply Nat.eq_of_mul_eq_mul_left hE
    rw [← hh,hw]; ring
  refine ⟨⟨w,by rw [he,Nat.add_sub_cancel]⟩,?_⟩
  have hz := congrArg (fun n : ℕ => (n : ZMod L)) he
  push_cast at hz
  simpa using hz

theorem polynomial {X E K L R d : ℕ}
    (hE : 0 < E) (hX : X+K = K*E+1)
    (hR : E*R + 2*K = K^2) (hd : L=K+d)
    (hdiv : L*E ∣ X^2-1) (hx : 0 < X) :
    (L : ℤ) ∣ ((R : ℤ)-d^2)*(R-d^2-2*d) := by
  have hm := (residue hE hX hR hdiv hx).2
  have hz := congrArg (fun n : ℕ => (n : ZMod L)) hR
  push_cast at hz
  have hd' : (K : ZMod L) = -d := by
    apply eq_neg_of_add_eq_zero_left
    rw [← Nat.cast_add,← hd,ZMod.natCast_self]
  rw [hd'] at hm hz
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp
  push_cast
  linear_combination (R : ZMod L)*hm - (d : ZMod L)^2*hz

private theorem roots {X E K L R d : ℕ}
    (hE : 0 < E) (hX : X+K = K*E+1)
    (hR : E*R + 2*K = K^2) (hd : L=K+d) (hd' : d ≤ 2)
    (hdiv : L*E ∣ X^2-1) (hx : 0 < X)
    (hE₃ : E%3=1) (hL₃ : 3 ∣ L) (hR₀ : 0 < R)
    (hz : ((R : ℤ)-d^2)*(R-d^2-2*d)=0) :
    R=8 ∧ d=2 := by
  have hm := (residue hE hX hR hdiv hx).2
  have hd₁ (a b : ℕ) (ha : a%3=b%3) : (a^2)%3=(b^2)%3 := by
    rw [Nat.pow_mod,ha,← Nat.pow_mod]
  have hd₂ : (E*R)%3 = R%3 := by
    rw [Nat.mul_mod,hE₃,one_mul,Nat.mod_mod]
  rcases show d=0 ∨ d=1 ∨ d=2 by omega with rfl|rfl|rfl
  · simp only [Nat.cast_zero,zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
      sub_zero,mul_zero,mul_eq_zero,or_self,Nat.cast_eq_zero] at hz
    omega
  · have hk : K%3 = 2%3 := by omega
    have h₁ := hd₁ K 2 hk
    have h₂ : R=1 ∨ R=3 := by
      rcases mul_eq_zero.mp hz with h|h <;> norm_num at h <;> omega
    have h₃ : R=3 := by omega
    have hk' : (K : ZMod L) = -1 := by
      apply eq_neg_of_add_eq_zero_left
      rw [← Nat.cast_one (R:=ZMod L),← Nat.cast_add,← hd,ZMod.natCast_self]
    rw [hk',h₃] at hm
    push_cast at hm
    have h₄ : (E : ZMod L) = 1 := by linear_combination hm
    have h₅ : 1 ≡ E [MOD L] := by
      rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_one,h₄]
    obtain ⟨u,hu⟩ := (Nat.modEq_iff_dvd' hE).mp h₅
    have he : E=L*u+1 := by omega
    have hs : L*(3*u+3)=L*K := by
      rw [h₃] at hR
      nlinarith only [hR,he,congrArg (fun n => n*K) hd,congrArg (fun n => n*3) hd]
    have := Nat.eq_of_mul_eq_mul_left (by omega : 0 < L) hs
    omega
  have hk : K%3 = 1%3 := by omega
  have h₁ := hd₁ K 1 hk
  rcases mul_eq_zero.mp hz with h|h <;> norm_num at h <;> omega

private theorem estimate {K L R d : ℕ} (hk : 32 < K)
    (hd : L=K+d) (hd' : d ≤ 2)
    (hm : (L : ℤ) ∣ ((R : ℤ)-d^2)*(R-d^2-2*d))
    (hz : ((R : ℤ)-d^2)*(R-d^2-2*d) ≠ 0) :
    K ≤ R^2 := by
  have hl := Int.natAbs_le_of_dvd_ne_zero hm hz
  rcases show d=0 ∨ d=1 ∨ d=2 by omega with rfl|rfl|rfl
  · rw [show ((R : ℤ)- (0 : ℕ)^2)*(R-(0 : ℕ)^2-2*(0 : ℕ))=↑(R^2) by push_cast; ring] at hl
    simp at hl
    omega
  · rw [show ((R : ℤ)- (1 : ℕ)^2)*(R-(1 : ℕ)^2-2*(1 : ℕ))=↑(R^2)-4*R+3 by push_cast; ring] at hl
    have h : (4:ℤ)*R ≤ ↑(R^2)+4 := by push_cast; nlinarith [sq_nonneg ((R:ℤ)-2)]
    by_cases h₀ : R = 0
    · subst R; norm_num at hl; omega
    omega
  rw [show ((R : ℤ)- (2 : ℕ)^2)*(R-(2 : ℕ)^2-2*(2 : ℕ))=↑(R^2)-12*R+32 by push_cast; ring] at hl
  have h : (12:ℤ)*R ≤ ↑(R^2)+36 := by push_cast; nlinarith [sq_nonneg ((R:ℤ)-6)]
  by_cases h₀ : R < 3
  · interval_cases R <;> norm_num at hl <;> omega
  omega

theorem bound {X E K L R d : ℕ}
    (hE : 0 < E) (hX : X+K = K*E+1)
    (hR : E*R + 2*K = K^2) (hd : L=K+d) (hd' : d ≤ 2)
    (hdiv : L*E ∣ X^2-1) (hx : 0 < X)
    (hE₃ : E%3=1) (hL₃ : 3 ∣ L) (hR₀ : 0 < R) (hk : 32 < K) :
    (8*E=K*(K-2) ∧ L=K+2) ∨ E^2 < K^3 := by
  by_cases hz : ((R : ℤ)-d^2)*(R-d^2-2*d)=0
  · obtain ⟨h₁,h₂⟩ := roots hE hX hR hd hd' hdiv hx hE₃ hL₃ hR₀ hz
    left
    rw [h₁,mul_comm E 8,sq] at hR
    rw [Nat.mul_sub,mul_comm K 2]
    rw [h₂] at hd
    omega
  have hm := estimate hk hd hd' (polynomial hE hX hR hd hdiv hx) hz
  right
  apply Nat.lt_of_mul_lt_mul_right (a:=K)
  calc
    E^2*K ≤ E^2*R^2 := Nat.mul_le_mul_left _ hm
    _ = (E*R)^2 := (mul_pow ..).symm
    _ < (K^2)^2 := Nat.pow_lt_pow_left (by omega) (by decide)
    _ = K^3*K := by ring

theorem half {p q K : ℕ} (hp : p.Prime) (hq : q.Prime) (hq₀ : 3 ≤ q)
    (h : p+1 = 2*q) (he : a (p^2) = (a p)^2)
    (hK : a (p-1) = K*a (q-1)) (hk : 2 < K) (hE : 1024 ≤ a q) :
    (8*a q = K*(K-2) ∧ a (p+1) = (K+2)*a q) ∨ (a q)^2 < K^3 := by
  have hp₀ : 3 ≤ p := by omega
  have hu := A211384GapDescent.equality hp hp₀ he
  have hb := (A211384SquareInterval.equality hp hp₀ hu he).2.1
  have hq' := OMA.A211384.prime_increment q hq₀ hq
  have hp' := OMA.A211384.prime_increment p hp₀ hp
  obtain ⟨_,hd,_⟩ := A211384HalfMultiplier.residue hp hq.two_le h
    (by decide : 0 < 1) hK (by simpa using hb)
  rw [show a q-a (q-1)=1 by omega,mul_one,one_mul,show K-1-1=K-2 by omega] at hd
  obtain ⟨R,hR⟩ := hd
  have hR₀ : 0 < R := Nat.pos_of_mul_pos_left
    (show 0 < a q*R by rw [← hR]; exact Nat.mul_pos (by omega) (by omega))
  have hR' : a q*R + 2*K = K^2 := by
    rw [← hR,Nat.mul_sub,sq,mul_comm K 2]
    have := Nat.mul_le_mul_right K (show 2 ≤ K by omega)
    omega
  have hk' : 32 < K := by
    have hh := Nat.le_mul_of_pos_right (a q) hR₀
    by_contra! hn
    have := Nat.pow_le_pow_left hn 2
    norm_num at this
    omega
  by_cases hsmall : a q ≤ K
  · right
    exact (Nat.pow_le_pow_left hsmall 2).trans_lt
      (Nat.pow_lt_pow_right (by omega) (by decide))
  obtain ⟨L,hL⟩ := term_dvd (dvd_mul_left q 2)
  rw [mul_comm _ L] at hL
  have hX : a p + K = K*a q+1 := by rw [hp',hK,hq']; ring
  have hE₃ : a q%3 = 1 := by
    obtain ⟨n,hn⟩ := hq.odd_of_ne_two (by omega)
    have hh := (show 3 ∣ a 2 by decide).trans (term_dvd (show 2 ∣ q-1 by omega))
    omega
  have hL₃ : 3 ∣ L := by
    have hh := (show 3 ∣ a 2 by decide).trans (term_dvd (dvd_mul_right 2 q))
    rw [hL] at hh
    exact (Nat.prime_three.dvd_mul.mp hh).resolve_right (by omega)
  have hK' : a (2*(q-1)) = K*a (q-1) := by rwa [show 2*(q-1)=p-1 by omega]
  have h₁ := (A211384Jump.window hq hq₀ hL hK').2.2.2.1
  unfold A211384Jump.jump at h₁
  rw [show 2*q-1 = p by omega,show 2*(q-1)=p-1 by omega] at h₁
  have h₂ := increasing (show p < 2*q by omega)
  have h₃ : K ≤ L := by
    by_contra! hn
    have := Nat.mul_le_mul_right (a q) (show L+1 ≤ K by omega)
    rw [add_mul,one_mul] at this
    omega
  have h₄ : L ≤ K+2 := by
    by_contra! hn
    have := Nat.mul_le_mul_right (a q) (show K+3 ≤ L by omega)
    rw [add_mul] at this
    omega
  have hdiv : L * a q ∣ (a p)^2-1 := by
    rw [← he,hu,Nat.add_sub_cancel,← hL,← h]
    exact term_dvd (show p+1 ∣ p^2-1 by
      rw [show p^2-1=(p+1)*(p-1) by simpa using Nat.pow_two_sub_pow_two p 1]
      exact dvd_mul_right ..)
  rcases bound (positive _ hq.pos) hX hR' (by omega : L=K+(L-K))
    (by omega) hdiv (positive _ hp.pos) hE₃ hL₃ hR₀ hk' with h₅|h₅
  · left; exact ⟨h₅.1,by rw [h,hL,h₅.2]⟩
  exact Or.inr h₅

end A211384ExactHalf
