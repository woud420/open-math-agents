import A211384CrossingLeft

/-!
# Crossing costs on both sides of p

For a lower prime t=p+1−s with s² < p, s≥2, write U=a(t)=V+1
and X=a(p). At square equality the interval from p²−s² to
p²−(s−1)² has values mV < nU between X²−X and X².
This gives a cost n−(m−n)V depending only on which division
intervals contain n. The lower-prime intervals and upper-prime
intervals are disjoint by parity.
-/

namespace A211384CrossingBoth
open Finset OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384Prefix A211384Research A211384CrossingSum A211384CrossingLeft
open A211384Joint

set_option maxHeartbeats 1200000

def lower (p : ℕ) := (Icc 2 p.sqrt).filter (fun s => (p-(s-1)).Prime)

def floorCost (X U : ℕ) :=
  ((X^2-X)/U+1) - (((X^2-1)/U-1)/(U-1))*(U-1)

def lowCost (p s : ℕ) := floorCost (a p) (a (p-(s-1)))

def highCost (p s : ℕ) := right p s - 1 + (a p * right p s / a (p+s) + 1)

private theorem small {p s : ℕ} (hp : p.Prime) (hs : s ∈ Icc 2 p.sqrt) :
    2 ≤ s ∧ s^2 < p ∧ s+2 ≤ p := by
  obtain ⟨hs₁,hs₂⟩ := mem_Icc.mp hs
  have hs₃ : s^2 < p := by
    refine lt_of_le_of_ne (by rw [sq]; exact Nat.le_sqrt.mp hs₂) ?_
    exact fun h => Nat.Prime.not_prime_pow (by decide : 2 ≤ 2) (by rwa [h])
  exact ⟨hs₁,hs₃,by nlinarith⟩

theorem disjoint {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) :
    Disjoint (lower p) (offsets p) := by
  rw [disjoint_left]
  intro s hs hs'
  obtain ⟨h₁,h₂⟩ := mem_filter.mp hs
  have h₃ := (mem_filter.mp hs').2
  obtain ⟨hs₁,_,hs₃⟩ := small hp h₁
  have h₄ := Nat.odd_iff.mp (h₂.odd_of_ne_two (by omega))
  have h₅ := Nat.odd_iff.mp (h₃.odd_of_ne_two (by omega))
  omega

private theorem bounds {X U V m n : ℕ} (hu : 0 < V) (huv : U=V+1)
    (hx : U < X) (h : X^2-X < m*V) (h' : m*V < n*U) (h'' : n*U < X^2) :
    X+(X-U) ≤ n ∧ n < m ∧ floorCost X U ≤ n*U-m*V := by
  have h₁ : X+(X-U) ≤ n := by
    by_contra! hl
    have hmn := Nat.mul_le_mul_right U (show n+1 ≤ X+(X-U) by omega)
    have hxu : X = U+(X-U) := by omega
    have he : (X+(X-U))*U+(X-U)^2=X^2 := by rw [hxu, Nat.add_sub_cancel_left]; ring
    have hx' := Nat.le_self_pow (by decide : 2 ≠ 0) (X-U)
    rw [add_mul,one_mul] at hmn
    omega
  have h₂ : n < m := by
    by_contra! hl
    have hmn := Nat.mul_le_mul_right V hl
    rw [huv,mul_add,mul_one] at h''
    omega
  have h₃ := Nat.div_lt_iff_lt_mul (show 0 < U by omega) |>.mpr (h.trans h')
  have h₄ : n ≤ (X^2-1)/U :=
    (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have h₅ : (m-n)*V ≤ n-1 := by
    rw [huv,mul_add,mul_one] at h'
    rw [Nat.sub_mul]
    omega
  have h₆ : m-n ≤ ((X^2-1)/U-1)/V := (Nat.le_div_iff_mul_le hu).mpr (by omega)
  have h₇ := Nat.mul_le_mul_right V h₆
  rw [Nat.sub_mul] at h₇
  refine ⟨h₁,h₂,?_⟩
  unfold floorCost
  rw [show U-1=V by omega]
  have he : n*U=n*V+n := by rw [huv,mul_add,mul_one]
  omega

/-- An earlier prime supplies a lower bound even when its term
is too small for an adjacent-multiplier identity. -/
theorem lower_cost {p s : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hs : s ∈ lower p)
    (he : a (p^2) = (a p)^2) :
    lowCost p s ≤ width p s ∧
      ((a p)^2 ≤ 2*a (p-(s-1))*a (p-s) →
       2*left p (s-1)+1 ≤ width p s) := by
  obtain ⟨hs,hq⟩ := mem_filter.mp hs
  obtain ⟨hs₁,hs₂,hs₃⟩ := small hp hs
  have hq' := OMA.A211384.prime_increment _ (by omega) hq
  rw [show p-(s-1)-1=p-s by omega] at hq'
  have hv := positive (p-s) (by omega)
  have hu := increasing (show p-(s-1) < p by omega)
  obtain ⟨m,hm⟩ := term_dvd (show p-s ∣ p^2-s^2 by
    rw [Nat.pow_two_sub_pow_two]; exact dvd_mul_left ..)
  obtain ⟨n,hn⟩ := term_dvd (show p-(s-1) ∣ p^2-(s-1)^2 by
    rw [Nat.pow_two_sub_pow_two]; exact dvd_mul_left ..)
  rw [mul_comm] at hm hn
  have h₁ := increasing (show p*(p-1) < p^2-s^2 by
    rw [Nat.mul_sub,mul_one,← sq]
    have : p ≤ p^2 := by nlinarith
    omega)
  have h₂ := increasing (show p^2-s^2 < p^2-(s-1)^2 by
    have := Nat.pow_lt_pow_left (by omega : s-1 < s) (show 2 ≠ 0 by decide)
    have : p ≤ p^2 := by nlinarith
    omega)
  have h₃ := increasing (show p^2-(s-1)^2 < p^2 by
    have := pow_pos (by omega : 0 < s-1) 2
    have : p ≤ p^2 := by nlinarith
    omega)
  have hc := (A211384SquareInterval.equality hp hp3 (A211384GapDescent.equality hp hp3 he) he).1
  have h₄ : a (p^2) = a (p*(p-1))+a p := by
    rw [he,hc,OMA.A211384.prime_increment p hp3 hp]; ring
  rw [hm] at h₁
  rw [hm,hn] at h₂
  rw [he,hn] at h₃
  obtain ⟨hn₁,hn₂,hn₃⟩ := bounds hv hq' hu
    (show (a p)^2-a p < m*a (p-s) by omega) h₂ h₃
  unfold width lowCost
  rw [hm,hn]
  refine ⟨hn₃,?_⟩
  intro hx
  have hn₄ : n < 2*a (p-s) := Nat.lt_of_mul_lt_mul_right
    (show n*a (p-(s-1)) < 2*a (p-s)*a (p-(s-1)) by rw [mul_right_comm 2]; omega)
  have hn₅ : n+2 > m := by
    by_contra! h
    have hh := Nat.mul_le_mul_right (a (p-s)) h
    rw [add_mul] at hh
    rw [hq',mul_add,mul_one] at h₂
    omega
  unfold left
  rw [show m=n+1 by omega, hq',mul_add,mul_one,add_mul,one_mul]
  omega

theorem upper_cost {p s : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hs : s ∈ offsets p)
    (he : a (p^2) = (a p)^2) :
    highCost p s ≤ width p s := by
  obtain ⟨hs₁,hs₂,_⟩ := small hp (mem_filter.mp hs).1
  have hg := (residues hp hp3 he (by omega) hs₂).1
  have hi := identity hp hp3 hs he
  have hs₃ : 0 < s^2 := pow_pos (by omega) _
  have h : a p*right p s/a (p+s) < width p s-(right p s-1) :=
    (Nat.div_lt_iff_lt_mul (positive _ (by omega))).mpr (by omega)
  have : 0 ≤ a p*right p s/a (p+s) := Nat.zero_le _
  unfold highCost
  omega

private theorem telescope (p k : ℕ) (hk : 1 ≤ k) :
    (∑ s ∈ Icc 2 k, width p s) + a (p^2-k^2) = a (p^2-1) := by
  induction k, hk using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [sum_Icc_succ_top (by omega),add_assoc,width,Nat.add_sub_cancel]
    have h := increasing.monotone (Nat.sub_le_sub_left (Nat.pow_le_pow_left (Nat.le_succ k) 2) (p^2))
    rw [Nat.sub_add_cancel h]
    exact ih

theorem combined {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (he : a (p^2) = (a p)^2) :
    (∑ s ∈ lower p, lowCost p s) + (∑ s ∈ offsets p, highCost p s) < a p := by
  have h₁ := sum_le_sum (fun _ hs => (lower_cost hp hp3 hs he).1)
  have h₂ := sum_le_sum (fun _ hs => upper_cost hp hp3 hs he)
  have h := Nat.add_le_add h₁ h₂
  rw [← sum_union (disjoint hp hp3)] at h
  have hsub : lower p ∪ offsets p ⊆ Icc 2 p.sqrt := union_subset
    (filter_subset ..) (filter_subset ..)
  have hw := h.trans (sum_le_sum_of_subset hsub)
  have h₃ : 1 ≤ p.sqrt := Nat.le_sqrt.mpr (by omega)
  have h₄ : p*(p-1) ≤ p^2-p.sqrt^2 := by
    rw [Nat.mul_sub,mul_one,sq,sq]
    exact Nat.sub_le_sub_left (Nat.sqrt_le _) _
  have h₅ := increasing.monotone h₄
  have hc := (A211384SquareInterval.equality hp hp3 (A211384GapDescent.equality hp hp3 he) he).1
  have h₆ : a (p^2) = a (p*(p-1))+a p := by
    rw [he,hc,OMA.A211384.prime_increment p hp3 hp]; ring
  have h₇ := telescope p _ h₃
  have h₈ := increasing (show p^2-1 < p^2 by exact Nat.sub_lt (pow_pos hp.pos _) (by decide))
  omega

end A211384CrossingBoth
