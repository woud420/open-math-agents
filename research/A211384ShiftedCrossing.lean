import A211384CrossingLeft

/-!
# A gap in earlier term values at square equality

Suppose X=a(p), a(p²)=X² and i < p with 2a(i) ≥ X−1.
When a(i), a(i−1) are both coprime to X and the increment at i
is no larger than a(i)/gcd(a(i),X−1), the values at i(p−1) and ip
are forced to be the products. This includes every earlier prime
i≥3 in this range when X is prime.

For s ≥ 2 with s(p−i+s) ≤ i and p+s prime, shifted crossings
inside [i(p−1),ip] each cost at least a(p+s)−a(i)+1.
If there are K such primes, (K+1)a(i) > KX.
-/

namespace A211384ShiftedCrossing
open Finset OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384Prefix A211384Research A211384CrossingLeft A211384Joint

set_option maxHeartbeats 1200000

private theorem cancel {q x w : ℕ} (hq : 0 < q) (h : q ∣ w*x) :
    q / q.gcd x ∣ w := by
  have hg := Nat.gcd_pos_of_pos_left x hq
  apply (Nat.coprime_div_gcd_div_gcd hg).dvd_of_dvd_mul_right
  apply Nat.dvd_of_mul_dvd_mul_left hg
  rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left ..),mul_left_comm,
    Nat.mul_div_cancel' (Nat.gcd_dvd_right ..)]
  exact h

theorem ends {p i : ℕ} (hp : p.Prime) (hi : 2 ≤ i) (hip : i < p)
    (he : a (p^2) = (a p)^2) (hhalf : a (p-1) ≤ 2*a i)
    (hc : (a i).Coprime (a p)) (hc' : (a (i-1)).Coprime (a p))
    (hj : a i-a (i-1) ≤ a i / (a i).gcd (a (p-1))) :
    a (i*p) = a i*a p ∧ a (i*(p-1)) = a i*a (p-1) := by
  have hp3 : 3 ≤ p := by omega
  have hp' := OMA.A211384.prime_increment p hp3 hp
  have h₀ := positive p hp.pos
  have h₁ := positive i (by omega)
  have h₂ := positive (i*p) (Nat.mul_pos (by omega) hp.pos)
  have h₃ := (A211384SquareInterval.equality hp hp3
    (A211384GapDescent.equality hp hp3 he) he).1
  have hright : a (i*p) = a i*a p := by
    rcases eq_or_lt_of_le (show i ≤ p-1 by omega) with he'|hlt
    · rw [he',mul_comm (p-1),h₃]
    obtain ⟨u,hu⟩ := hc.mul_dvd_of_dvd_of_dvd
      (term_dvd (dvd_mul_right i p)) (term_dvd (dvd_mul_left p i))
    have hlt' := increasing (Nat.mul_lt_mul_of_pos_right hlt hp.pos)
    rw [hu,mul_comm (p-1),h₃] at hlt'
    have hu' := hlt'.trans_le (Nat.mul_le_mul_right (a p) hhalf)
    rw [mul_assoc 2,mul_comm 2] at hu'
    have := Nat.lt_of_mul_lt_mul_left hu'
    have := Nat.pos_of_mul_pos_left (hu ▸ h₂ : 0 < a i*a p*u)
    rw [hu,show u=1 by omega,mul_one]
  refine ⟨hright,?_⟩
  have hprev := Nat.le_of_dvd (positive _ (Nat.mul_pos (by omega : 0 < i-1) hp.pos))
    (hc'.mul_dvd_of_dvd_of_dvd (term_dvd (dvd_mul_right ..)) (term_dvd (dvd_mul_left ..)))
  have h₄ := (Nat.mul_le_mul_left (a (i-1)) (show a (p-1) ≤ a p by omega)).trans_lt
    (hprev.trans_lt (increasing (show (i-1)*p < i*(p-1) by
      rw [Nat.sub_mul,Nat.mul_sub,one_mul,mul_one]
      have : p ≤ i*p := Nat.le_mul_of_pos_left _ (by omega)
      omega)))
  have h₅ := increasing (Nat.mul_lt_mul_of_pos_left (show p-1 < p by omega) (by omega : 0 < i))
  obtain ⟨k,hk⟩ := term_dvd (dvd_mul_left (p-1) i)
  have hi' := increasing.monotone (show i ≤ p-1 by omega)
  rw [hk,mul_comm] at h₄
  rw [hk,hright,hp',mul_add,mul_one,mul_comm (a i)] at h₅
  have hk₁ := Nat.lt_of_mul_lt_mul_left h₄
  have hk₂ := Nat.lt_of_mul_lt_mul_left (show a (p-1)*k < a (p-1)*(a i+1) by
    rw [mul_add,mul_one]
    omega)
  have hdiv := term_dvd (dvd_mul_right i (p-1))
  rw [hk,mul_comm] at hdiv
  have hg := cancel h₁ hdiv
  have hg' : a i / (a i).gcd (a (p-1)) ∣ a i :=
    Nat.div_dvd_of_dvd (Nat.gcd_dvd_left ..)
  have hke : k = a i := by
    by_contra hh
    have := Nat.le_of_dvd (by omega : 0 < a i-k) (Nat.dvd_sub hg' hg)
    omega
  rw [hk,hke,mul_comm]

def offset (p i s : ℕ) := s*(p-i+s)
def width (p i s : ℕ) := a (i*p-offset p i (s-1)) - a (i*p-offset p i s)
def shifts (p r : ℕ) := (Icc 2 r).filter (fun s => (p+s).Prime)

private theorem strict (p i : ℕ) : StrictMono (offset p i) := by
  intro s t h
  unfold offset
  nlinarith

private theorem fact {p i s : ℕ} (h : i < p) (hs : s ≤ i) :
    p+s ∣ i*p-offset p i s := by
  have he : i*p = (p+s)*(i-s) + offset p i s := by
    have h₁ := Nat.sub_add_cancel h.le
    have h₂ := Nat.sub_add_cancel hs
    unfold offset
    nlinarith [congrArg (fun x => s*x) h₁,congrArg (fun x => (p+s)*x) h₂]
  rw [he,Nat.add_sub_cancel]
  exact dvd_mul_right ..

private theorem telescope (p i k : ℕ) (hk : 1 ≤ k) :
    (∑ s ∈ Icc 2 k, width p i s) + a (i*p-offset p i k) = a (i*p-offset p i 1) := by
  induction k, hk using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [sum_Icc_succ_top (by omega),add_assoc,width,Nat.add_sub_cancel]
    have h := increasing.monotone (Nat.sub_le_sub_left ((strict p i) (Nat.lt_succ_self k)).le (i*p))
    rw [Nat.sub_add_cancel h]
    exact ih

private theorem cost {p i s : ℕ} (hip : i < p)
    (hs : 2 ≤ s) (hs' : offset p i s ≤ i) (ht : (p+s).Prime)
    (hright : a (i*p) = a i*a p) :
    a (p+s)-a i+1 ≤ width p i s := by
  have hsi : s ≤ i := (Nat.le_mul_of_pos_right _ (by omega : 0 < p-i+s)).trans hs'
  have h₁ := strict p i (show s-1 < s by omega)
  have h₂ := strict p i (show 0 < s-1 by omega)
  have h₃ : offset p i 0 = 0 := by simp [offset]
  have h₄ : i ≤ i*p := Nat.le_mul_of_pos_right _ (by omega)
  have hd := fact hip hsi
  have he : p+s-1 ∣ i*p-offset p i (s-1) := by
    rw [show p+s-1 = p+(s-1) by omega]
    exact fact hip (by omega)
  have hlt : i*p-offset p i s < i*p-offset p i (s-1) := by omega
  have hu := increasing (show i*p-offset p i (s-1) < i*p by omega)
  have hc := (A211384Crossing.lower ht (by omega) hd he hlt
    (W:=width p i s) (by unfold width; omega)).trans_lt hu
  rw [hright,mul_comm (a i)] at hc
  have h₅ := increasing.monotone (show p ≤ p+s-1 by omega)
  have h₆ : a (p+s)-width p i s < a i := by
    by_contra! h
    exact hc.not_ge (Nat.mul_le_mul h₅ h)
  have h₇ := increasing (show i < p+s by omega)
  omega

theorem shifted {p i r : ℕ} (hi : 2 ≤ i) (hip : i < p)
    (hr : 1 ≤ r) (hr' : offset p i r ≤ i) (hp : p.Prime)
    (hright : a (i*p) = a i*a p) (hleft : a (i*(p-1)) = a i*a (p-1)) :
    (∑ s ∈ shifts p r, (a (p+s)-a i+1)) < a i := by
  have h₁ := sum_le_sum (s:=shifts p r) (f:=fun s => a (p+s)-a i+1) (g:=width p i) (by
    intro s hs
    obtain ⟨hs,ht⟩ := mem_filter.mp hs
    obtain ⟨hs₁,hs₂⟩ := mem_Icc.mp hs
    exact cost hip hs₁ (((strict p i).monotone hs₂).trans hr') ht hright)
  have h₂ := h₁.trans (sum_le_sum_of_subset (filter_subset ..))
  have h₃ := telescope p i r hr
  have h₄ := increasing.monotone (show i*(p-1) ≤ i*p-offset p i r by
    rw [Nat.mul_sub,mul_one]; omega)
  have h₅ := increasing (show i*p-offset p i 1 < i*p by
    have : 0 < offset p i 1 := by simp [offset]
    exact Nat.sub_lt (Nat.mul_pos (by omega) hp.pos) this)
  rw [hleft] at h₄
  rw [hright,OMA.A211384.prime_increment p (by omega) hp,mul_add,mul_one] at h₅
  omega

theorem dichotomy {p i r : ℕ} (hp : p.Prime) (hx : (a p).Prime)
    (hi : i.Prime) (hi3 : 3 ≤ i) (hip : i < p) (hr : 1 ≤ r)
    (hr' : offset p i r ≤ i) (he : a (p^2) = (a p)^2) :
    2*a i < a (p-1) ∨ #(shifts p r)*(a (p+1)-a i+1) < a i := by
  by_cases hh : a (p-1) ≤ 2*a i
  · right
    have hcop : ∀ j, 0 < j → j < p → (a j).Coprime (a p) := by
      intro j hj hj'
      exact (hx.coprime_iff_not_dvd.mpr (fun hd => (increasing hj').not_ge
        (Nat.le_of_dvd (positive j hj) hd))).symm
    have hj : a i-a (i-1) ≤ a i / (a i).gcd (a (p-1)) := by
      rw [OMA.A211384.prime_increment i hi3 hi,Nat.add_sub_cancel_left]
      exact Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left ..))
        (Nat.gcd_pos_of_pos_left _ (by omega))
    obtain ⟨h₁,h₂⟩ := ends hp (by omega) hip he hh (hcop i hi.pos hip)
      (hcop _ (by omega) (by omega)) hj
    have hsum : ∑ _ ∈ shifts p r, (a (p+1)-a i+1) ≤ ∑ s ∈ shifts p r, (a (p+s)-a i+1) := by
      apply sum_le_sum
      intro s hs
      have := (mem_Icc.mp (mem_filter.mp hs).1).1
      have := increasing.monotone (show p+1 ≤ p+s by omega)
      omega
    rw [sum_const,smul_eq_mul] at hsum
    exact hsum.trans_lt (shifted (by omega) hip hr hr' hp h₁ h₂)
  · exact Or.inl (by omega)

end A211384ShiftedCrossing
