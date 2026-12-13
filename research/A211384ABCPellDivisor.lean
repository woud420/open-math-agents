import A211384ABCPellDivRatio

/-!
# Divisors near the two consecutive terms

A short rational multiple of Y cannot be close to a divisor of the
preceding square term Y(XH+1). The analogous statement for the
square term X(YH+1) uses the center X and the same modulus.
-/

namespace A211384ABC
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Effective DivGap

set_option maxHeartbeats 1900000
set_option exponentiation.threshold 120000000

private theorem cast_div {b Y t V : ℕ} (hv : 0<V)
    (hdiv : b*Y+t∣V ∨ b*Y-t∣V) :
    ∃ T : ℤ, T.natAbs=t ∧ (b:ℤ)*Y+T∣(V:ℤ) := by
  rcases hdiv with h|h
  · exact ⟨t,Int.natAbs_natCast t,by exact_mod_cast h⟩
  have ht : t≤b*Y := by
    by_contra! h₀
    rw [Nat.sub_eq_zero_of_le h₀.le,zero_dvd_iff] at h
    exact hv.ne' h
  refine ⟨-(t:ℤ),by simp,?_⟩
  rw [←sub_eq_add_neg,←Nat.cast_mul,←Nat.cast_sub ht]
  exact_mod_cast h

private theorem upper {N H X Y t b s D B Z : ℕ} {T : ℤ}
    (hn : 100≤N) (hn' : N^100000000≤H)
    (hη : (heightThreshold (1/1000):ℝ) ≤ L H / 10)
    (hav : A211384Bridge.Avoid X H ∨ (b=1 ∧ T<0))
    (hx : X=Y+1) (hx₁ : H^3≤N*X)
    (hd : 0<D) (hd' : D≤N) (hb' : B≤N)
    (hmod : H^2-1∣D*(H*(X+Y)+1)) (hv : D*(X*H+1)=(H+1)*B*Z^6)
    (hb₀ : 0<b) (hb₁ : b≤N) (hs : 0<s) (hs' : s≤N) (ht : 1≤t) (ht' : t≤N*H)
    (hT : T.natAbs=t) (hdiv : (b:ℤ)*Y+T∣((s*Y*(X*H+1):ℕ):ℤ)) : False := by
  have h₀ : 0<(H+1)*B*Z^6 := by rw [←hv];positivity
  have h₁ := Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_right h₀)
  have h₂ : 0<Z := Nat.pos_of_ne_zero (fun h => by simp [h] at h₀)
  refine rational_gap (E:=Y) (W:=H) hn hn' hη ?_ hx hx₁ hd hd' h₁ hb'
    (Int.natAbs_natCast B) h₂ hmod ?_ hb₀ hb₁ hs hs' ht ht' hT (.inl ⟨rfl,rfl⟩) ?_
  · exact hav.imp_right fun h => ⟨h.1,rfl,h.2⟩
  · rw [show (Y:ℤ)+1=X by omega]
    exact_mod_cast hv
  rw [show (Y:ℤ)+1=X by omega]
  push_cast at hdiv
  exact hdiv

theorem rational_divisor_gap {N H X Y t b s D B Z : ℕ}
    (hn : 100≤N) (hn' : N^100000000≤H)
    (hη : (heightThreshold (1/1000):ℝ) ≤ L H / 10)
    (hav : A211384Bridge.Avoid X H)
    (hx : X=Y+1) (hx₁ : H^3≤N*X)
    (hd : 0<D) (hd' : D≤N) (hb' : B≤N)
    (hmod : H^2-1∣D*(H*(X+Y)+1)) (hv : D*(X*H+1)=(H+1)*B*Z^6)
    (hb₀ : 0<b) (hb₁ : b≤N) (hs : 0<s) (hs' : s≤N) (ht : 1≤t) (ht' : t≤N*H)
    (hdiv : b*Y+t∣s*Y*(X*H+1) ∨ b*Y-t∣s*Y*(X*H+1)) : False := by
  have hy : 0<Y := by
    have h₀ : N≤H := (Nat.le_self_pow (by decide) _).trans hn'
    by_contra! h
    rw [show X=1 by omega,mul_one] at hx₁
    have h₁ : H<H^3 := by
      simpa using Nat.pow_lt_pow_right (by omega : 1<H) (by decide : 1<3)
    omega
  obtain ⟨T,hT,hdiv⟩ := cast_div (by positivity) hdiv
  exact upper hn hn' hη (.inl hav) hx hx₁ hd hd' hb' hmod hv hb₀ hb₁ hs hs' ht ht' hT hdiv

theorem rational_dual_gap {N H X Y t b s D A C : ℕ}
    (hn : 100≤N) (hn' : N^100000000≤H)
    (hη : (heightThreshold (1/1000):ℝ) ≤ L H / 10)
    (hav : A211384Bridge.Avoid X H)
    (hx : X=Y+1) (hx₁ : H^3≤N*X)
    (hd : 0<D) (hd' : D≤N) (ha' : A≤N)
    (hmod : H^2-1∣D*(H*(X+Y)+1)) (hu : D*(Y*H+1)=(H-1)*A*C^6)
    (hb₀ : 0<b) (hb₁ : b≤N) (hs : 0<s) (hs' : s≤N) (ht : 1≤t) (ht' : t≤N*H)
    (hdiv : b*X+t∣s*X*(Y*H+1) ∨ b*X-t∣s*X*(Y*H+1)) : False := by
  have hX : 0<X := by omega
  have hH : N≤H := (Nat.le_self_pow (by decide) _).trans hn'
  have h₀ : 0<(H-1)*A*C^6 := by rw [←hu];positivity
  have h₁ := Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_right h₀)
  have h₂ : 0<C := Nat.pos_of_ne_zero (fun h => by simp [h] at h₀)
  obtain ⟨T,hT,hdiv⟩ := cast_div (by positivity) hdiv
  refine rational_gap (E:= -(X:ℤ)) (W:= -(H:ℤ)) (T:= -T) hn hn' hη (.inl hav)
    hx hx₁ hd hd' h₁ ha' (k₀:= -(A:ℤ)) (by simp) h₂ hmod ?_ hb₀ hb₁ hs hs' ht ht'
    (by rw [Int.natAbs_neg,hT]) (.inr ⟨rfl,rfl⟩) ?_
  · rw [show -(X:ℤ)+1= -(Y:ℤ) by omega,neg_mul_neg,show -(H:ℤ)+1= -((H-1:ℕ):ℤ) by omega,
      neg_mul_neg]
    exact_mod_cast hu
  rw [show -(X:ℤ)+1= -(Y:ℤ) by omega,neg_mul_neg,mul_neg,←neg_add,mul_neg,neg_mul]
  push_cast at hdiv
  simpa only [neg_dvd,dvd_neg] using hdiv

theorem divisor_gap {N H X Y t s D B Z : ℕ} (hn : 100≤N) (hn' : N^100000000≤H)
    (hη : (heightThreshold (1/1000):ℝ) ≤ L H / 10)
    (hav : A211384Bridge.Avoid X H)
    (hx : X=Y+1) (hx₁ : H^3≤N*X) (_hx₂ : X≤N*H^3)
    (hd : 0<D) (hd' : D≤N) (_hb : 0<B) (hb' : B≤N)
    (hmod : H^2-1∣D*(H*(X+Y)+1)) (hv : D*(X*H+1)=(H+1)*B*Z^6)
    (hs : 0<s) (hs' : s≤N) (ht : 2≤t) (ht' : t≤N*H) (hdiv : Y+t∣s*Y*(X*H+1)) :
    False := by
  exact rational_divisor_gap hn hn' hη hav hx hx₁ hd hd' hb' hmod hv (b:=1) (by decide)
    (by omega) hs hs' (by omega) ht' (.inl (by simpa using hdiv))

theorem negative_divisor_gap {N H X Y t s D B Z : ℕ}
    (hn : 100≤N) (hn' : N^100000000≤H)
    (hη : (heightThreshold (1/1000):ℝ) ≤ L H / 10)
    (hx : X=Y+1) (hx₁ : H^3≤N*X)
    (hd : 0<D) (hd' : D≤N) (hb' : B≤N)
    (hmod : H^2-1∣D*(H*(X+Y)+1)) (hv : D*(X*H+1)=(H+1)*B*Z^6)
    (hs : 0<s) (hs' : s≤N) (ht : 1≤t) (ht' : t≤N*H) (hdiv : Y-t∣s*Y*(X*H+1)) :
    False := by
  have h₀ : N≤H := (Nat.le_self_pow (by decide) _).trans hn'
  have h₁ : 4*t<X := by
    apply lt_of_mul_lt_mul_left _ (show 0≤N by omega)
    calc
      _ ≤ N*(4*(N*H)) := by gcongr
      _ = 4*N^2*H := by ring
      _ ≤ 4*H*H := by
        have : N^2≤H := (Nat.pow_le_pow_right (by omega) (by decide)).trans hn'
        gcongr
      _ < H*H*H := by gcongr <;> omega
      _ = H^3 := by ring
      _ ≤ _ := hx₁
  exact upper hn hn' hη (b:=1) (T:= -(t:ℤ)) (.inr ⟨rfl,by omega⟩)
    hx hx₁ hd hd' hb' hmod hv (by decide) (by omega) hs hs' ht ht' (by simp)
    (by rw [Nat.cast_one,one_mul,←sub_eq_add_neg,←Nat.cast_sub (show t≤Y by omega)]
        exact_mod_cast hdiv)

theorem dual_divisor_gap {N H X Y t s D A C : ℕ}
    (hn : 100≤N) (hn' : N^100000000≤H)
    (hη : (heightThreshold (1/1000):ℝ) ≤ L H / 10)
    (hav : A211384Bridge.Avoid X H)
    (hx : X=Y+1) (hx₁ : H^3≤N*X)
    (hd : 0<D) (hd' : D≤N) (ha' : A≤N)
    (hmod : H^2-1∣D*(H*(X+Y)+1)) (hu : D*(Y*H+1)=(H-1)*A*C^6)
    (hs : 0<s) (hs' : s≤N) (ht : 1≤t) (ht' : t≤N*H)
    (hdiv : X+t∣s*X*(Y*H+1) ∨ X-t∣s*X*(Y*H+1)) : False := by
  exact rational_dual_gap hn hn' hη hav hx hx₁ hd hd' ha' hmod hu (b:=1) (by decide)
    (by omega) hs hs' ht ht' (by simpa using hdiv)

end A211384ABC

#print axioms A211384ABC.rational_divisor_gap
#print axioms A211384ABC.rational_dual_gap
#print axioms A211384ABC.divisor_gap
#print axioms A211384ABC.negative_divisor_gap
#print axioms A211384ABC.dual_divisor_gap
