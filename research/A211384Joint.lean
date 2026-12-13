import A211384GapDescent

/-!
# Joint residues along the last interval at a prime square

In the equality case a(p²) = a(p)² put X = a(p). For all i with
i² < p the gap g = X² - a(p²-i²) lies in (0,X). The two terms at
p−i and p+i reduce g to the squares of the corresponding gaps from X.
If the two terms are close to X the residues must agree as integers,
forcing exact symmetry. More generally there is only one possible g.
-/

namespace A211384Joint
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384Prefix A211384Research
set_option maxHeartbeats 1300000
set_option maxRecDepth 12000

def gap (p i : ℕ) : ℕ := a (p^2)-a (p^2-i^2)
def left (p i : ℕ) : ℕ := a p-a (p-i)
def right (p i : ℕ) : ℕ := a (p+i)-a p

theorem residues {p i : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (he : a (p^2) = (a p)^2) (hi : 0 < i) (his : i^2 < p) :
    i^2 ≤ gap p i ∧ gap p i < a p ∧
    gap p i ≡ (left p i)^2 [MOD a (p-i)] ∧
    gap p i = (right p i)^2 % a (p+i) := by
  have hp2 : p ≤ p^2 := by nlinarith
  have hi' : i < p := by nlinarith
  have hf := Nat.pow_two_sub_pow_two p i
  have hd := term_dvd (show p-i ∣ p^2-i^2 by rw [hf]; exact dvd_mul_left ..)
  have hd' := term_dvd (show p+i ∣ p^2-i^2 by rw [hf]; exact dvd_mul_right ..)
  have hu := (A211384Strict.product hp.one_lt hp hp3 (dvd_refl _)).2
    (by simpa [sq] using he.symm)
  have hl := increasing (show p*p-p < p^2-i^2 by rw [← sq]; omega)
  rw [hu,Nat.mul_sub,mul_one,← sq,← he] at hl
  have h₁ : gap p i < a p := by
    have : 0 < a p := positive _ hp.pos
    unfold gap; omega
  have h₂ : gap p i ≤ a p^2 := by unfold gap; omega
  have h₃ : a p ≤ a (p+i) := increasing.monotone (by omega)
  have h₄ : a (p-i) ≤ a p := increasing.monotone (by omega)
  have h₅ : gap p i ≡ (a p)^2 [MOD a (p-i)] := by
    apply (Nat.modEq_iff_dvd' h₂).mpr
    rwa [show a p^2-gap p i=a (p^2-i^2) by
      unfold gap
      have := increasing.monotone (show p^2-i^2 ≤ p^2 by omega); omega]
  have h₆ : gap p i ≡ (a p)^2 [MOD a (p+i)] := by
    apply (Nat.modEq_iff_dvd' h₂).mpr
    rwa [show a p^2-gap p i=a (p^2-i^2) by
      unfold gap
      have := increasing.monotone (show p^2-i^2 ≤ p^2 by omega); omega]
  have hleft : left p i ≡ a p [MOD a (p-i)] := by
    apply (Nat.modEq_iff_dvd' (Nat.sub_le ..)).mpr
    rw [Nat.sub_sub_self h₄]
  have hright : (a p)^2 ≡ (right p i)^2 [MOD a (p+i)] := by
    rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_pow,Nat.cast_pow]
    have h : (a p:ZMod (a (p+i))) = -(right p i:ZMod (a (p+i))) := by
      apply eq_neg_of_add_eq_zero_left
      rw [← Nat.cast_add,show a p + right p i = a (p+i) from Nat.add_sub_of_le h₃]
      exact (ZMod.natCast_eq_zero_iff ..).mpr dvd_rfl
    rw [h,neg_sq]
  refine ⟨?_,h₁,h₅.trans (hleft.pow 2).symm,?_⟩
  · have hinc : ∀ k n : ℕ, a n + k ≤ a (n+k) := by
      intro k n
      induction k with
      | zero => simp
      | succ j ih =>
        rw [← Nat.add_assoc,← Nat.add_assoc]
        exact Nat.succ_le_of_lt (ih.trans_lt (increasing (by omega)))
    have hi₁ := hinc (i^2) (p^2-i^2)
    rw [Nat.sub_add_cancel (by omega : i^2 ≤ p^2)] at hi₁
    unfold gap; omega
  · have hh := h₆.trans hright
    rw [Nat.ModEq,Nat.mod_eq_of_lt (h₁.trans_le h₃)] at hh
    exact hh


theorem symmetric {p i : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (he : a (p^2) = (a p)^2) (hi : 0 < i) (his : i^2 < p)
    (hr : (right p i)^2 < a (p-i)) (hl : (left p i)^2 < a (p-i)) :
    right p i = left p i ∧ a (p^2-i^2) = a (p+i)*a (p-i) := by
  obtain ⟨_,_,hv,hw⟩ := residues hp hp3 he hi his
  have hz := increasing (show p-i < p+i by omega)
  rw [Nat.mod_eq_of_lt (hr.trans hz)] at hw
  rw [hw] at hv
  have hh := (Nat.pow_left_injective (show 2 ≠ 0 by decide)) (hv.eq_of_lt_of_lt hr hl)
  refine ⟨hh,?_⟩
  have ht := increasing.monotone (show p^2-i^2 ≤ p^2 by omega)
  have h₁ := increasing.monotone (show p ≤ p+i by omega)
  have h₂ := increasing.monotone (show p-i ≤ p by omega)
  have h₃ : a (p+i) = a p + right p i := by unfold right; omega
  have h₄ : a (p-i) = a p - right p i := by rw [hh,left,Nat.sub_sub_self h₂]
  rw [h₃,h₄,← Nat.pow_two_sub_pow_two,← he,← hw,gap,Nat.sub_sub_self ht]


/-- At a prime p+i the multiplier at p²−i² is exactly one less than the
multiplier at p²−(i−1)² relative to a(p+i−1). -/
theorem adjacent {p i : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    (he : a (p^2) = (a p)^2) (hi : 2 ≤ i) (his : i^2 < p)
    (ht : (p+i).Prime) :
    ∃ u, 0 < u ∧ u < a p ∧
      a (p^2-i^2) = a (p+i)*u ∧
      a (p^2-(i-1)^2) = a (p+i-1)*(u+1) ∧
      a (p-i) ∣ a (p+i)*u ∧
      gap p i + u = gap p (i-1) + a (p+i-1) := by
  have his' := Nat.pow_lt_pow_left (by omega : i-1 < i) (show 2 ≠ 0 by decide)
  have h₁ := (residues hp hp3 he (by omega : 0 < i) his).2.1
  have h₃ := increasing (show p^2-i^2 < p^2-(i-1)^2 by
    have : p ≤ p^2 := by nlinarith
    omega)
  have h₄ := increasing (show p^2-(i-1)^2 < p^2 by
    have hh := pow_pos (by omega : 0 < i-1) 2
    have : p ≤ p^2 := by nlinarith
    omega)
  have h₅ := increasing (show p < p+i-1 by omega)
  have h₆ := OMA.A211384.prime_increment (p+i) (by omega) ht
  have hc : a (p-i) ∣ a (p^2-i^2) := term_dvd (by
    rw [Nat.pow_two_sub_pow_two]
    exact dvd_mul_left ..)
  obtain ⟨u,hu⟩ := term_dvd (show p+i ∣ p^2-i^2 by
    rw [Nat.pow_two_sub_pow_two]
    exact dvd_mul_right ..)
  obtain ⟨v,hv⟩ := term_dvd (show p+i-1 ∣ p^2-(i-1)^2 by
    rw [Nat.pow_two_sub_pow_two,show p+(i-1)=p+i-1 by omega]
    exact dvd_mul_right ..)
  have hu0 : 0 < u := Nat.pos_of_mul_pos_left (show 0 < a (p+i)*u by
    rw [← hu]
    have hh : p ≤ p^2 := by nlinarith
    exact positive _ (by omega))
  have hu' : u < a p := Nat.lt_of_mul_lt_mul_left
    (show a (p+i)*u < a (p+i)*a p by
      rw [← hu]
      exact (h₃.trans h₄).trans_le (by rw [he,sq]; exact Nat.mul_le_mul_right _ (by omega)))
  have hv' : u < v := Nat.lt_of_mul_lt_mul_left
    (show a (p+i-1)*u < a (p+i-1)*v by
      rw [← hv]
      exact (Nat.mul_le_mul_right _ (by omega : a (p+i-1) ≤ a (p+i))).trans_lt (hu ▸ h₃))
  rw [hu,h₆,add_mul,one_mul] at h₃
  have hu'': a (p+i)*u = a (p+i-1)*u+u := by rw [h₆,add_mul,one_mul]
  have hv'' : v < u+2 := Nat.lt_of_mul_lt_mul_left (show a (p+i-1)*v < a (p+i-1)*(u+2) by
    rw [mul_add]
    unfold gap at h₁
    omega)
  rw [show v=u+1 by omega] at hv
  refine ⟨u,hu0,hu',hu,hv,by rwa [← hu],?_⟩
  unfold gap
  rw [mul_add,mul_one] at hv
  omega

private theorem odd_sq {n : ℕ} (h : Odd n) : 8 ∣ n^2-1 := by
  obtain ⟨k,hk⟩ := h
  rw [hk,show (2*k+1)^2=4*(k*(k+1))+1 by ring,Nat.add_sub_cancel]
  change 4*2 ∣ _
  apply mul_dvd_mul dvd_rfl
  rcases Nat.even_or_odd k with h|h
  · exact dvd_mul_of_dvd_left (even_iff_two_dvd.mp h) _
  · rw [Nat.odd_iff] at h; exact dvd_mul_of_dvd_right (show 2 ∣ k+1 by omega) _

/-- At twin primes the left multiplier absorbs the forced factor 4.
All the earlier multipliers over the upper term must be odd. -/
theorem twin {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (he : a (p^2) = (a p)^2) (ht : (p+2).Prime) :
    ∃ u, 0 < u ∧ 4 ∣ u ∧ u+1 < a p ∧
      a (p^2-4) = a (p+2)*u ∧
      a (p^2-1) = a (p+1)*(u+1) ∧
      a (p-2) ∣ a (p+2)*u ∧
      8 ∣ a (p+1) ∧
      ∀ d c, d ∣ p-1 → a (d*(p+1)) = a (p+1)*c → Odd c := by
  have hp3 : 3 ≤ p := by omega
  obtain ⟨u,hu,hu',h₁,h₂,hd,_⟩ := adjacent hp hp3 he (by decide : 2 ≤ 2) (by omega) ht
  norm_num only [show (2:ℕ)^2=4 by decide,show (2:ℕ)-1=1 by decide,one_pow,
    show p+2-1=p+1 by omega] at h₁ h₂
  have h₃ : 3 ∣ p+1 := by
    have ha : ¬ 3 ∣ p := fun h => by have := (Nat.dvd_prime hp).mp h; omega
    have hb : ¬ 3 ∣ p+2 := fun h => by have := (Nat.dvd_prime ht).mp h; omega
    omega
  have h₄ : 4 ∣ a (p-2) := (show 4 ∣ a 3 by decide).trans
    (term_dvd (by omega : 3 ∣ p-2))
  have h₅ : 4 ∣ a (p+1) := (show 4 ∣ a 3 by decide).trans (term_dvd h₃)
  have h₆ := OMA.A211384.prime_increment (p+2) (by omega) ht
  rw [show p+2-1=p+1 by omega] at h₆
  have hcop : (4:ℕ).Coprime (a (p+2)) := by
    rw [h₆]
    exact ((Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _))).of_dvd_left h₅
  have hu4 := hcop.dvd_of_dvd_mul_left (h₄.trans hd)
  have h₇ := A211384GapDescent.equality hp hp3 he
  have h₈ := odd_sq (hp.odd_of_ne_two (by omega))
  have h₂' : 2 ∣ a (p^2-1) := (show 2 ∣ a 8 by decide).trans (term_dvd h₈)
  have hodd : Odd (a p) := by
    rw [Nat.odd_iff]
    by_contra hh
    have := (show 2 ∣ a p by omega).trans (dvd_pow_self _ (by decide : 2 ≠ 0))
    omega
  have h8 : 8 ∣ a (p^2-1) := by
    rw [← Nat.add_sub_cancel (a (p^2-1)) 1,← h₇,he]
    exact odd_sq hodd
  have huodd : Odd (u+1) := Nat.odd_iff.mpr (by omega)
  rw [h₂] at h8
  have ht8 := (huodd.coprime_two_left.pow_left 3).dvd_of_dvd_mul_right h8
  have hv := increasing (show p < p+1 by omega)
  have hlt := Nat.lt_of_mul_lt_mul_left (show a p*(u+1) < a p*a p by
    apply (Nat.mul_le_mul_right _ hv.le).trans_lt
    rw [← h₂,← sq]
    omega)
  refine ⟨u,hu,hu4,hlt,h₁,h₂,hd,ht8,?_⟩
  intro d c hd' hc
  have hv' : d*(p+1) ∣ p^2-1 := by
    rw [show p^2-1=(p-1)*(p+1) by simpa [mul_comm] using Nat.pow_two_sub_pow_two p 1]
    exact mul_dvd_mul hd' dvd_rfl
  have hcd := term_dvd hv'
  rw [hc,h₂] at hcd
  have hcd' := Nat.dvd_of_mul_dvd_mul_left (positive _ (by omega : 0 < p+1)) hcd
  rw [Nat.odd_iff]
  by_contra hh
  have := (show 2 ∣ c by omega).trans hcd'
  omega

end A211384Joint
