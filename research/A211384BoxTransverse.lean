import A211384ShiftInterval

/-!
# Common factors of the earlier terms in the small-square branch

Put X=a(p), A(q)=a(pq)/X. For a prime q below p, the difference
A(q)/a(q)−A(q−1)/a(q−1) has denominator dividing
g=gcd(X,a(q)a(q−1)). The shifted interval estimate guarantees that
the numerator cannot vanish if a(q) ≥ X/p^D and a(p²) ≤ p^T X²,
for fixed T,D and q at least a fixed proportion of p. Each such
prime q therefore costs at least a(q)/g in the total increase of A.
-/

namespace A211384Transverse
open Filter Finset SuperGrowth A211384Shift
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 2000

def common (p q : ℕ) := (a q*a (q-1)).gcd (a p)

private theorem pos (i : ℕ) (hi : 0 < i) : 0 < a i :=
  (Nat.zero_le _).trans_lt (increasing hi)

theorem positive {p : ℕ} (hp : 0 < p) (q : ℕ) : 0 < common p q :=
  Nat.gcd_pos_of_pos_right _ (pos p hp)

private theorem cost {U V X f g J : ℕ}
    (hv : 0 < V) (hu : U = V+1)
    (h₁ : U ∣ X*f) (h₂ : V ∣ X*g)
    (hj : J < f-g) (hf : f ≤ U*J) :
    U ≤ (U*V).gcd X * (f-g) := by
  have h₃ : g < V*(f-g) := by
    rw [hu,add_mul,one_mul] at hf
    have := Nat.mul_le_mul_left V hj.le
    omega
  have h₄ : 0 < V*f-U*g := by
    rw [hu,add_mul,one_mul]
    rw [Nat.mul_sub] at h₃
    omega
  have hd : U*V ∣ X*(V*f-U*g) := by
    rw [Nat.mul_sub,show X*(V*f)=X*f*V by ring,show X*(U*g)=U*(X*g) by ring]
    exact Nat.dvd_sub (Nat.mul_dvd_mul h₁ dvd_rfl) (Nat.mul_dvd_mul dvd_rfl h₂)
  have hm := Nat.le_of_dvd (Nat.mul_pos (Nat.gcd_pos_of_pos_left _ (Nat.mul_pos
    (by omega : 0<U) hv)) h₄) (Nat.dvd_gcd_mul_iff_dvd_mul.mpr hd)
  have hd' : V*f-U*g ≤ V*(f-g) := by rw [hu,add_mul,one_mul,Nat.mul_sub];omega
  apply Nat.le_of_mul_le_mul_right _ hv
  refine hm.trans ((Nat.mul_le_mul_left _ hd').trans ?_)
  exact le_of_eq (by ring)

theorem pointwise {p q J : ℕ} (hp : 0 < p) (hq : q.Prime) (hq' : 3 ≤ q)
    (hw : J*a p < a (p*q)-a (p*(q-1))) (ha : a (p*q) ≤ a p*(a q*J)) :
    a q ≤ common p q * (Q q p-Q (q-1) p) := by
  have he (i : ℕ) : a p*Q i p = a (p*i) := by
    rw [mul_comm (a p),mul_Q,mul_comm]
  have h₀ := pos p hp
  have h₁ := OMA.A211384.prime_increment q hq' hq
  apply cost (J:=J) (pos (q-1) (by omega)) h₁
  · rw [he]; exact term_dvd (dvd_mul_left ..)
  · rw [he]; exact term_dvd (dvd_mul_left ..)
  · apply Nat.lt_of_mul_lt_mul_left
    rw [Nat.mul_sub,he,he,mul_comm (a p) J]
    exact hw
  apply Nat.le_of_mul_le_mul_left _ h₀
  rwa [he]


theorem cost_large {Q₀ D T : ℕ} (hq₀ : 0<Q₀) :
    ∀ᶠ p : ℕ in atTop, ∀ q : ℕ, q.Prime → q<p → p≤Q₀*q →
      a (p^2) ≤ p^T * a p ^ 2 → a p ≤ p^D*a q →
      a q ≤ common p q * (Q q p-Q (q-1) p) := by
  filter_upwards [polynomial_interval (D+T),eventually_ge_atTop (Q₀^1601),
    eventually_gt_atTop (2*Q₀)] with p hi hp hp' q hq hq₁ hq₂ hA ha
  have hp₀ : 0<p := by omega
  have hq₃ : 3≤q := by
    by_contra! hh
    have := Nat.mul_le_mul_left Q₀ (show q≤2 by omega)
    rw [mul_comm Q₀ 2] at this
    omega
  have hu : p*q < p^2 := by rw [sq]; exact Nat.mul_lt_mul_of_pos_left hq₁ hp₀
  have hv : p^2 ≤ Q₀*(p*q+1) := by
    rw [sq]
    exact (Nat.mul_le_mul_left p hq₂).trans
      (by rw [mul_left_comm p Q₀ q];exact Nat.mul_le_mul_left _ (Nat.le_succ _))
  have h := hi Q₀ (p*q) p hq₀ hp hv hu (Nat.le_mul_of_pos_left _ (by positivity))
  rw [show p*q-p=p*(q-1) by rw [Nat.mul_sub,mul_one]] at h
  have hA' := (increasing.monotone hu.le).trans hA
  have h₁ : p^T ≤ (p^(D+T))^2 := (Nat.pow_le_pow_right hp₀ (Nat.le_add_left ..)).trans
    (Nat.le_self_pow (by decide) _)
  have h₂ : a (p*q) ≤ (p^(D+T)*a p)^2 := by
    rw [mul_pow]
    exact hA'.trans (Nat.mul_le_mul_right _ h₁)
  apply pointwise hp₀ hq hq₃ (h.resolve_left h₂.not_gt)
  calc
    _ ≤ p^T*a p^2 := hA'
    _ = a p*(a p*p^T) := by ring
    _ ≤ a p*(p^D*a q*p^T) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ ha)
    _ = _ := by rw [pow_add];ring

theorem budget {p : ℕ} (hp : 0<p) {s : Finset ℕ}
    (hs : ∀ q ∈ s, 0<q ∧ q<p) :
    (∑ q ∈ s, (Q q p-Q (q-1) p)) * a p ≤ a (p^2) := by
  have hm : Monotone (fun q => Q q p) := by
    intro i j hij
    apply Nat.le_of_mul_le_mul_right _ (pos p hp)
    rw [mul_Q,mul_Q]
    exact increasing.monotone (Nat.mul_le_mul_right _ hij)
  have h₁ : (∑ q ∈ s, (Q q p-Q (q-1) p)) ≤ ∑ q ∈ range p, (Q (q+1) p-Q q p) := by
    have hsub := sum_le_sum_of_subset_of_nonneg
      (show s.image (fun q => q-1) ⊆ range p by
        intro i hi
        obtain ⟨q,hq,rfl⟩ := mem_image.mp hi
        exact mem_range.mpr ((Nat.sub_le ..).trans_lt (hs q hq).2))
      (f:=fun q => Q (q+1) p-Q q p) (fun i _ _ => Nat.zero_le _)
    refine le_trans ?_ hsub
    rw [sum_image (by
      intro i hi j hj hij
      have := (hs i hi).1
      have := (hs j hj).1
      dsimp at hij
      omega)]
    apply sum_le_sum
    intro q hq
    have h₃ := hs q hq
    rw [Nat.sub_add_cancel h₃.1]
  rw [sum_range_tsub hm] at h₁
  exact (Nat.mul_le_mul_right _ (h₁.trans (Nat.sub_le ..))).trans (by rw [mul_Q,sq])

theorem transverse (Q₀ T : ℕ) (hq₀ : 0<Q₀) :
    ∀ᶠ p : ℕ in atTop, ∀ n H G : ℕ, ∀ s : Finset ℕ,
      H≤p^T → a (p^2) ≤ H * a p ^ 2 → p≤Q₀*n →
      (∀ q ∈ s, q.Prime ∧ n≤q ∧ q<p ∧ common p q ≤ G) →
      s.card*a n ≤ G*H*a p := by
  filter_upwards [cost_large (D:=1) (T:=T) hq₀, eventually_gt_atTop 0]
    with p hi hp n H G s hH ha hn hs
  have hx := pos p hp
  have hH₀ : 0<H := Nat.pos_of_mul_pos_right ((pos (p^2) (by positivity)).trans_le ha)
  by_cases hg : G=0
  · have hz : s=∅ := eq_empty_iff_forall_notMem.mpr fun q hq =>
      (positive hp q).not_ge ((hs q hq).2.2.2.trans hg.le)
    simp [hz]
  have hg₀ : 0<G := by omega
  have hs₀ : s ⊆ range p := fun q hq => mem_range.mpr (hs q hq).2.2.1
  by_cases hnp : a p ≤ p*a n
  · have hb (q : ℕ) (hq : q ∈ s) : 0<q ∧ q<p ∧
        a q ≤ common p q * (Q q p-Q (q-1) p) := by
      obtain ⟨hpr,hnq,hqp,_⟩ := hs q hq
      exact ⟨hpr.pos,hqp,hi q hpr hqp (hn.trans (Nat.mul_le_mul_left _ hnq))
        (ha.trans (Nat.mul_le_mul_right _ hH))
        (by rw [pow_one];exact hnp.trans (Nat.mul_le_mul_left _ (increasing.monotone hnq)))⟩
    have hc := budget (s:=s) hp (fun q hq => ⟨(hb q hq).1,(hb q hq).2.1⟩)
    have hsum : (∑ _q ∈ s, a n) ≤ G * ∑ q ∈ s, (Q q p-Q (q-1) p) := by
      rw [mul_sum]
      exact sum_le_sum fun q hq => (increasing.monotone (hs q hq).2.1).trans
        ((hb q hq).2.2.trans (Nat.mul_le_mul_right _ (hs q hq).2.2.2))
    rw [sum_const,smul_eq_mul] at hsum
    apply hsum.trans
    rw [mul_assoc]
    exact Nat.mul_le_mul_left G (Nat.le_of_mul_le_mul_right
      ((hc.trans ha).trans (by rw [sq,mul_assoc])) hx)
  have h₂ := card_le_card hs₀
  rw [card_range] at h₂
  exact (Nat.mul_le_mul_right _ h₂).trans ((le_of_not_ge hnp).trans
    (Nat.le_mul_of_pos_left _ (Nat.mul_pos hg₀ hH₀)))



open A211384Box

theorem interval {b c : ℝ} (hb : 0<b) (hc : b<c) (hc' : c<1) :
    ∀ᶠ p : ℕ in atTop, (c-b)/2*p < ((primes b c p).card:ℝ)*Real.log p := by
  filter_upwards [(mass hb hc).eventually_const_lt (by linarith : (c-b)/2 < c-b),
    eventually_gt_atTop 0] with p hm hp
  have hp₀ : (0:ℝ)<p := by positivity
  have hi : ∑ q ∈ primes b c p, weight p q ≤ ∑ _ ∈ primes b c p, Real.log p / p := by
    apply sum_le_sum
    intro q hq
    obtain ⟨hq,_,hu⟩ := prime_mem hb hq
    exact div_le_div_of_nonneg_right (Real.log_le_log (by exact_mod_cast hq.pos)
      (hu.trans (mul_le_of_le_one_left hp₀.le hc'.le))) hp₀.le
  rw [sum_const,nsmul_eq_mul,←mul_div_assoc] at hi
  exact (lt_div_iff₀ hp₀).mp (hm.trans_le hi)

theorem prime_multiplier (T : ℕ) :
    ∀ᶠ p : ℕ in atTop, ∀ m H G : ℕ, p≤2*m → 3*m≤2*p →
      H≤p^T → a (p^2) ≤ H * a p ^ 2 →
      (∀ q : ℕ, q.Prime → m ≤ q → q<p → common p q ≤ G) →
      (p:ℝ)*a m < 24*(G:ℝ)*H*a p*Real.log p := by
  filter_upwards [transverse 2 T (by decide),interval (by norm_num : (0:ℝ)<2/3)
    (by norm_num : (2:ℝ)/3<3/4) (by norm_num),eventually_gt_atTop 1]
    with p ht hi hp m H G h₁ h₂ hH hA hg
  have hp₀ : (1:ℝ)<p := by exact_mod_cast hp
  have hs : ∀ q ∈ primes (2/3) (3/4) p, q.Prime ∧ m≤q ∧ q<p ∧ common p q ≤ G := by
    intro q hq
    obtain ⟨hpr,hl,hu⟩ := prime_mem (by norm_num) hq
    have hm : m ≤ q := by
      have h₂' : 3*(m:ℝ) ≤ 2*p := by exact_mod_cast h₂
      exact_mod_cast (show (m:ℝ) ≤ q by linarith)
    have hqp : q < p := by exact_mod_cast (show (q:ℝ) < p by linarith)
    exact ⟨hpr,hm,hqp,hg q hpr hm hqp⟩
  have hb := ht m H G _ hH hA h₁ hs
  have hb' : ((primes (2/3) (3/4) p).card:ℝ)*a m ≤ (G:ℝ)*H*a p := by exact_mod_cast hb
  have hm₀ : (0:ℝ)<a m := by exact_mod_cast pos m (by omega)
  linarith only [mul_lt_mul_of_pos_right hi hm₀,
    mul_le_mul_of_nonneg_right hb' (Real.log_pos hp₀).le]

theorem value_prime {p q : ℕ} (hp : (a p).Prime) (hq : 2≤q) (hq' : q<p) :
    common p q=1 := by
  have h (i : ℕ) (hi : 0 < i) (hip : i<p) : (a p).Coprime (a i) :=
    hp.coprime_iff_not_dvd.mpr fun hd => (increasing hip).not_ge (Nat.le_of_dvd (pos i hi) hd)
  exact ((h q (by omega) hq').mul_right (h (q-1) (by omega) (by omega))).symm

theorem half_index (T : ℕ) :
    ∀ᶠ p : ℕ in atTop, ∀ m H K : ℕ, p+1=2*m → (a p).Prime →
      H≤p^T → a (p^2) ≤ H * a p ^ 2 → a p ≤ K*a m →
      (p:ℝ) < 24*H*K*Real.log p := by
  filter_upwards [prime_multiplier T,eventually_gt_atTop 3] with p hi hp m H K he hpr hH hA hK
  have h := hi m H 1 (by omega) (by omega) hH hA
    (fun q hq _ hqp => (value_prime hpr hq.two_le hqp).le)
  rw [Nat.cast_one] at h
  have hk : (a p:ℝ) ≤ K*(a m:ℝ) := by exact_mod_cast hK
  have hpos : (0:ℝ)<a m := by exact_mod_cast pos m (by omega)
  have hl : 0<Real.log p := Real.log_pos (by exact_mod_cast (show 1<p by omega))
  apply lt_of_mul_lt_mul_right _ hpos.le
  linarith only [h,mul_le_mul_of_nonneg_right hk (by positivity : (0:ℝ)≤H*Real.log p)]

end A211384Transverse

#print axioms A211384Transverse.transverse
#print axioms A211384Transverse.half_index
