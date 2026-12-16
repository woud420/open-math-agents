import A211384Odd17Small

/-!
# Overlap at denominators up to one fortieth of the middle factor
-/
namespace A211384Short.Mid.Small
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short.Triple
set_option maxHeartbeats 5000000
set_option maxRecDepth 48000

variable {p q r w u v i j k m n x y z N B C G H : ℕ}

variable {d t b s c : ℕ}

def Bridge (p q r G C d k : ℕ) :=
  ∃ v, 180*(p*q*r) ≤ 200*v ∧ v<2*(p*q*r) ∧
    G^k*a v ≤ C^k*a (p*left q d*r)

theorem start_bridge (hp : 5≤p) (ho : ¬2∣p) (hq : 80≤q)
    (hr : 1<r) (he : ¬Decrease (2*(p*q*r)))
    (hb : Bound (2*(p*q*r)) p q r G C) : Bridge p q r G C 2 1 := by
  obtain ⟨v,hv,hu,h₁⟩ := interval_at hp ho (by omega) (by decide : 0<2) hq hr he hb
  exact ⟨v,hv,hu,by rwa [pow_one,pow_one]⟩

private theorem left_ok (hd : 0<d) (hq : 0<q) : d*left q d<q+d := by
  have := Nat.mul_div_le (q+d-1) d
  unfold left
  omega

private theorem overlap_bound
    (hd : 0<d) (ht : 0<t) (hq : b≤q)
    (ha : 100*t*(b+d)≤180*b*d) (hv : 180*(p*q*r) ≤ 100*t*v) :
    p*left q d*r ≤ v := by
  have h₀ : 100*t*(q+d)≤180*q*d := by
    have h₁ := Nat.mul_le_mul_right q ha
    have h₂ := Nat.mul_le_mul_left (100*t*d) hq
    by_cases h : 0<b
    · apply Nat.le_of_mul_le_mul_right _ h
      nlinarith only [h₁,h₂]
    have : 0<100*t*d := by positivity
    rw [show b=0 by omega] at ha
    simp at ha
    omega
  have h₁ : 100*t*(d*left q d) ≤ 180*q*d := by
    have hq' : 0<q := by
      by_contra! h
      rw [show b=0 by omega] at ha
      simp at ha
      omega
    exact (Nat.mul_le_mul_left _ (left_ok hd hq').le).trans h₀
  apply Nat.le_of_mul_le_mul_left _ (show 0<100*t*d by positivity)
  calc
    _ = p*(100*t*(d*left q d))*r := by ring
    _ ≤ p*(180*q*d)*r := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h₁)
    _ = 180*(p*q*r)*d := by ring
    _ ≤ 100*t*v*d := Nat.mul_le_mul_right _ hv
    _ = _ := by ring

theorem advance_bridge (hp : 5≤p) (ho : ¬2∣p) (hq : b≤q)
    (hr : 1<r) (he : ¬Decrease (2*(p*q*r)))
    (hb : Bound (2*(p*q*r)) p q r G C)
    (hd : 0<d) (ht : 0<t) (hl : 40*t≤b)
    (ha : 100*t*(b+d)≤180*b*d) (hg : Bridge p q r G C d k) :
    Bridge p q r G C t (k+1) := by
  obtain ⟨v,hv,hu,h₁⟩ := interval_at hp ho (by omega) ht (by omega) hr he hb
  obtain ⟨w,hw,h₂,h₃⟩ := hg
  have h₄ := overlap_bound hd ht hq ha hv
  have h₅ := (Nat.mul_le_mul_left G (increasing.monotone h₄)).trans h₁
  refine ⟨w,hw,h₂,?_⟩
  rw [pow_succ' G,pow_succ C,mul_assoc,mul_assoc (C^k)]
  apply (Nat.mul_le_mul_left G h₃).trans
  rw [mul_left_comm]
  exact Nat.mul_le_mul_left _ h₅

end A211384Short.Mid.Small
#print axioms A211384Short.Mid.Small.start_bridge
#print axioms A211384Short.Mid.Small.advance_bridge
