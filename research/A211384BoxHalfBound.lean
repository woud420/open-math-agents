import A211384BoxFactors

/-!
# Sizes of prime-power divisors in the exceptional families

At the two roots, K²≤14 E and every prime power dividing E is
smaller than 2H² K. At the second root there is a similar bound
for the predecessor F. At the first root every prime power
dividing HX+1 is at most 16H³K.
-/

namespace A211384BoxHalf
open Filter SuperGrowth A211384BoxUpper
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1

set_option maxHeartbeats 1000000

theorem root_size {E F K L H : ℕ} (hx : Root E F K L H)
    (hh : 2 ≤ H) (hk : 4 ≤ K) : K^2 ≤ 14*E := by
  obtain ⟨d,R,_,hd,_,hR,hr⟩ := hx
  have h₁ : H*d^2 ≤ 4*H := by
    rw [mul_comm 4]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hd 2)
  have h₂ := Nat.mul_le_mul_right (H+1) hd
  have h₃ : R ≤ 7*H := by rcases hr with h|h <;> omega
  have hlo : 2*(H+1) ≤ H*K := by nlinarith
  have hm := Nat.mul_le_mul_left K hlo
  refine Nat.le_of_mul_le_mul_left ?_ (show 0 < H by omega)
  nlinarith only [hm,hR,Nat.mul_le_mul_left E h₃]

theorem power_E_bound {E F K L H r n : ℕ} (hx : Root E F K L H)
    (hh : 2 ≤ H) (hk : 4 ≤ K) (hr : r.Prime) (hd : r^n ∣ E) :
    (r^n)^2 < 56*H^4*E := by
  have hs := root_size hx hh hk
  obtain ⟨_,_,_,_,_,hR,_⟩ := hx
  have h₁ := power_E hr (by omega) hh hR hd
  calc
    (r^n)^2 < (H*K*(H+1))^2 := Nat.pow_lt_pow_left h₁ (by decide)
    _ ≤ (H*K*(2*H))^2 := Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (by omega)) 2
    _ = 4*H^4*K^2 := by ring
    _ ≤ 4*H^4*(14*E) := Nat.mul_le_mul_left _ hs
    _ = 56*H^4*E := by ring

theorem power_F_bound {E F H K L R d r n : ℕ} (hE : E=F+1) (hR : E*R+K*(H+1)=H*K^2)
    (hd : L=K+d) (hz : R=H*d^2+d*(H+1)) (hK : 4 ≤ K) (hH : 2 ≤ H) (hd' : d ≤ 2)
    (hr : r.Prime) (h : r^n ∣ F) : r^n ≤ 6*H^2*K := by
  have hl : L ≤ H*K := by nlinarith
  have ht : H*d+(H+1) < H*K := by nlinarith
  have hw : 2*H*d+H+1 ≤ 6*H := by nlinarith
  have hp : 0 < L := by omega
  have hu := Nat.sub_pos_of_lt ht
  obtain h₁|h₁ := second_factors hE hR hd hz (by omega) hr h
  · exact (Nat.le_of_dvd (by positivity) h₁).trans
      ((Nat.mul_le_mul hl hw).trans (by ring_nf; exact le_rfl))
  exact (Nat.le_of_dvd (by positivity) h₁).trans
    ((Nat.mul_le_mul (Nat.sub_le ..) hw).trans (by ring_nf; exact le_rfl))

theorem power_V_bound {E F X K H d r n : ℕ} (hE : E=F+1) (hX : X=K*F+1)
    (hR : E*(H*d^2)+K*(H+1)=H*K^2) (hk : 4 ≤ K) (hd : d ≤ 2)
    (hh : 2 ≤ H) (hd₀ : 0 < d)
    (hr : r.Prime) (h : r^n ∣ H*X+1) : r^n ≤ 16*H^3*K := by
  let U := if d=1 then 1 else H*(d-1)-1
  have ha : 0 < H*K-(H+1) := Nat.sub_pos_of_lt (by nlinarith)
  have hb : 0 < K-d := by omega
  have hU : 0 < U ∧ U ≤ 4*H := by
    rcases show d=1 ∨ d=2 by omega with hd|hd <;> norm_num [U,hd] <;> omega
  have hV : H*(d+1)+1 ≤ 4*H := by nlinarith
  have hW : 2*d ≤ 4*H := by omega
  have hB : K-d ≤ H*K := by nlinarith [Nat.sub_le K d]
  have hC : K+d ≤ H*K := by nlinarith
  have he : H*K*(4*H*(4*H))=16*H^3*K := by ring
  rw [← he]
  have hu := hU.1
  rcases first_factors hE hX hR (by omega) hd hh hd₀ hr h with h₁|h₁|h₁
  · change r^n ∣ (H*K-(H+1))*(U*(H*(d+1)+1)) at h₁
    exact (Nat.le_of_dvd (by positivity) h₁).trans
      (Nat.mul_le_mul (Nat.sub_le ..) (Nat.mul_le_mul hU.2 hV))
  · change r^n ∣ (K-d)*(U*(2*d)) at h₁
    exact (Nat.le_of_dvd (by positivity) h₁).trans (Nat.mul_le_mul hB (Nat.mul_le_mul hU.2 hW))
  exact (Nat.le_of_dvd (by positivity) h₁).trans (Nat.mul_le_mul hC (Nat.mul_le_mul hV hW))


theorem large_K {E F K L H : ℕ} (hx : Root E F K L H) (hh : 2 ≤ H)
    (h : 784*H^5 ≤ E) : 28*H^2 < K := by
  obtain ⟨d,R,hd₀,hd,hL,hR,hr⟩ := hx
  have hr₀ : 0 < R := by rcases hr with h|h <;> rw [h.1] <;> positivity
  have he : 0 < E := lt_of_lt_of_le (by positivity) h
  have hk₀ : 0 < K := by
    by_contra! h'
    rw [show K=0 by omega] at hR
    have := Nat.mul_pos he hr₀
    simp at hR
    omega
  exact lt_of_not_ge (fun hk => h.not_gt (small hk hR hr₀ hk₀))

theorem improved {E F K L H r n : ℕ} (hx : Root E F K L H) (hh : 2 ≤ H)
    (h : 784*H^5 ≤ E) (hr : r.Prime) (hd : r^n ∣ E) : r^n < E := by
  have hk := large_K hx hh h
  have hk₀ : 4 ≤ K := by nlinarith [Nat.pow_le_pow_left hh 2]
  have h₁ := power_E_bound hx hh hk₀ hr hd
  have h₂ : 56*H^4 < E := by
    have h₃ := Nat.mul_le_mul_left (H^4) hh
    rw [show H^5 = H^4*H by ring] at h
    have := pow_pos (show 0 < H by omega) 4
    omega
  by_contra! hn
  exact h₁.not_ge (by rw [sq (r^n)]; exact Nat.mul_le_mul (h₂.le.trans hn) hn)

theorem asymptotic_power (D : ℕ) :
    ∀ᶠ p : ℕ in atTop, ∀ q K L H : ℕ, p+1=2*q → q.Prime → p.Prime →
      a (p-1) = K * a (q-1) → a (p+1) = L*a q → 2 ≤ H → H ≤ p^D →
      a (p^2-1) = a (p-1)*(a p*H+1) →
      (a q)^2 < H^2*K^3 ∨ (∀ r n : ℕ, r.Prime → r^n ∣ a q →
        (r^n)^2 < 56*H^4*a q ∧ r^n < a q) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (superpolynomial (1+2*D*5))
  filter_upwards [asymptotic D,eventually_gt_atTop (2*N),eventually_gt_atTop 1568]
    with p ha hn hp' q K L H hpq hq hp hK hL hH hH' hb
  refine (ha q K L H hpq hq hp hK hL hH hH' hb).imp_right ?_
  intro hx r n hr hd
  have h₁ := hN q (by omega)
  rw [pow_add,pow_one,pow_mul,pow_mul] at h₁
  have h₂ : p ≤ q^2 := by nlinarith
  have he := (Nat.mul_le_mul (show 784 ≤ q by omega)
    (Nat.pow_le_pow_left (hH'.trans (Nat.pow_le_pow_left h₂ D)) 5)).trans h₁.le
  have hk := large_K hx hH he
  have hk₀ : 4 ≤ K := by nlinarith [Nat.pow_le_pow_left hH 2]
  exact ⟨power_E_bound hx hH hk₀ hr hd,improved hx hH he hr hd⟩

end A211384BoxHalf
