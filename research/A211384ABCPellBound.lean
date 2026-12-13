import A211384ABCPellNormal
import A211384ABCPellTransfer

/-!
# Fresh simple primes on a certified orbit

Take the product of the primes occurring once in the certified
cubic. The Bézout identity bounds the overlap with its cofactor,
so only a bounded factor is lost on passing to the square pair.
-/

namespace A211384ABC
open Filter

set_option maxHeartbeats 1800000

private theorem orbit_mass {P F J D V X Y H S T C : ℕ}
    (hx : X=Y+1) (hy : 0<Y) (hv : V=X*H+1)
    (hs : S=X*(Y*H+1)) (ht : T=Y*V)
    (hf : 0<F) (hj : 0<J) (hd : 0<D) (he : D*V=F*J)
    (hs' : S ≤ P^33) (hg : F.gcd J ≤ C)
    (hl : ((H+1)*(D*C))^8 ≤ P) (hm : P^7 < mass F 1 1 ^ 8) :
    S < mass (S*T) (X*Y) 1 ^ 44 := by
  have hV : 0<V := by omega
  have h₀ := transfer_mass hf hj (by decide : 0<1) hd hV (j:=0) (by simpa using he) 1
  rw [one_mul] at h₀
  have h₁ := h₀.trans (Nat.mul_dvd_mul (mass_v_sharp hx hy hv hs ht 1) dvd_rfl)
  have h₂ := Nat.le_of_dvd
    (Nat.mul_pos (Nat.mul_pos (mass_pos ..) (Nat.succ_pos H))
      (Nat.mul_pos hd (Nat.gcd_pos_of_pos_left J hf))) h₁
  have h₃ := h₂.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left D hg))
  rw [mul_assoc (mass ..)] at h₃
  have h₄ := hm.trans_le (Nat.pow_le_pow_left h₃ 8)
  rw [mul_pow] at h₄
  have h₅ : P^6 < mass (S*T) (X*Y) 1 ^ 8 := by
    apply Nat.lt_of_mul_lt_mul_right
    rw [← pow_succ]
    exact h₄.trans_le (Nat.mul_le_mul_left _ hl)
  apply (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp
  apply (Nat.pow_le_pow_left hs' 2).trans_lt
  rw [← pow_mul,← pow_mul,show 33*2=6*11 by decide,show 44*2=8*11 by decide,
    pow_mul P,pow_mul (mass ..)]
  exact Nat.pow_lt_pow_left h₅ (by decide : 11≠0)

private theorem orbit_gcd {F J M N R : ℤ} (hr : R ≠ 0)
    (he : R = M*F + N*J) :
    F.natAbs.gcd J.natAbs ≤ R.natAbs := by
  let g := F.natAbs.gcd J.natAbs
  have hf : (g:ℤ) ∣ F := Int.natAbs_dvd_natAbs.mp (by
    simpa only [Int.natAbs_natCast] using (show g ∣ F.natAbs from Nat.gcd_dvd_left ..))
  have hj : (g:ℤ) ∣ J := Int.natAbs_dvd_natAbs.mp (by
    simpa only [Int.natAbs_natCast] using (show g ∣ J.natAbs from Nat.gcd_dvd_right ..))
  have h : (g:ℤ) ∣ R := by
    rw [he]
    exact dvd_add (dvd_mul_of_dvd_right hf _) (dvd_mul_of_dvd_right hj _)
  apply Nat.le_of_dvd (Int.natAbs_pos.mpr hr)
  simpa only [Int.natAbs_natCast,g] using Int.natAbs_dvd_natAbs.mpr h

theorem certified_eventual {H d c A B α m : ℕ}
    (hc : 0<c) (ha : 0<A) (hd : 0<d) (hm : 3 ≤ m)
    (hr : OrbitCertificate m A B α) :
    ∀ᶠ P : ℕ in atTop, ∀ V X Y S T : ℕ,
      X=Y+1 → 0<Y → V=X*H+1 → S=X*(Y*H+1) → T=Y*V → S≤P^33 →
      orbitValue m P c A B α=(A:ℤ)*d*c^(2*m-1)*V →
      S < mass (S*T) (X*Y) 1 ^ 44 := by
  obtain ⟨a,b,e,f,r,ha',hb,hq,hr,hs,hr',h⟩ := hr
  let D := A*d*c^(2*m-3)
  let R := r*(c:ℤ)^(2*m-4)
  have hD : 0<D := by unfold D; positivity
  have hR : R ≠ 0 := mul_ne_zero hr' (by positivity)
  filter_upwards [normal_eventual hc ha' hb hq hr hs,
    eventually_ge_atTop (((H+1)*(D*R.natAbs))^8)]
    with P h₀ hl V X Y S T hx hy hv ht ht' hs' hval
  let F := orbitCubic a b e f P c
  obtain ⟨J,M,N,h₁,h₂⟩ := h P c
  have h₃ : (D:ℤ)*V=F*J := by
    apply mul_left_cancel₀ (show (c:ℤ)^2≠0 by positivity)
    rw [hval,show 2*m-1=2+(2*m-3) by omega,pow_add] at h₁
    unfold D F
    push_cast
    linear_combination h₁
  have h₄ : D*V=F.natAbs*J.natAbs := by
    simpa only [Int.natAbs_mul,Int.natAbs_natCast] using congrArg Int.natAbs h₃
  have h₅ := orbit_gcd hR h₂
  have hJ : 0<J.natAbs := Nat.pos_of_mul_pos_left (show 0<F.natAbs*J.natAbs by rw [← h₄,hv]; positivity)
  exact orbit_mass hx hy hv ht ht' h₀.1 hJ hD h₄ hs' h₅ hl h₀.2

end A211384ABC

#print axioms A211384ABC.certified_eventual
