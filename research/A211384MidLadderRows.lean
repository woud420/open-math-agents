import A211384MidLadder
import A211384Jump17Top

/-!
# A simultaneous bound on all earlier quotients at growing scales
-/
namespace A211384Short.Mid
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short.Triple
set_option maxHeartbeats 5000000
set_option maxRecDepth 48000

variable {p q r w u v i j k m n x y z N B C G H : ℕ}

variable {d t : ℕ} {l : List (ℕ × ℕ)}

theorem ladder_rows (hp : 4*(2*2^k+1)^2≤p)
    (hq : p≤q) (ho : ¬2∣p) (hd : 1<d) (he : ¬Decrease (2*(p*q*d)))
    (hv : mult 2 (p*q*d)=2) (hs : scales l ≤ 2^k) (ht : small_rows l (2^k) (p*q*d)) :
    common p q d^(k+1)*quotients l < (2*A211384Jump17.top p q d)^(k+1) ∧
    mult p d^(k+1)*quotients l < (2*mult p (q*d))^(k+1) := by
  have hp' : 0<p := lt_of_lt_of_le (by positivity) hp
  have hd' : 0<d := by omega
  constructor
  · refine ladder_bound hp hq ho hd he ?_ (common_pos hp' _ hd') hs ht
    unfold Bound
    rw [mult_eq 2,hv,mul_assoc 2 (A211384Jump17.top ..),←A211384Jump17.gcd_identity]
    exact le_of_eq (by ring)
  refine ladder_bound hp hq ho hd he ?_ (hp'.trans_le (mult_lower hd' p)) hs ht
  unfold Bound
  rw [mult_eq 2,hv,mul_assoc p q d,mult_eq p (q*d),mult_eq p d]
  exact le_of_eq (by ring)

theorem ladder_cost (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hk : 4*(2*2^k+1)^2≤p) (hpq : p≤q) (he : ¬Decrease (2*(p*q*r)))
    (hv : mult 2 (p*q*r)=2) (hs : scales l ≤ 2^k) (ht : small_rows l (2^k) (p*q*r)) :
    common p q r^(k+1)*quotients l < (2*cost p q r)^(k+1) := by
  have hn := low_double ((show 7≤8 by decide).trans (eight hp hq hr)) hv
  have ho : ¬2∣p := by
    intro h
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h
    have h₁ : 0<(2:ℕ)^k := by positivity
    nlinarith only [hk,this,h₁]
  exact ladder_bound hk hpq ho hr.one_lt he (charge hp hq hr he (by omega) hv)
    (common_pos hp.pos _ hr.pos) hs ht

theorem ladder_double (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hk : 4*(2*2^k+1)^2≤p) (hpq : p≤q) (he : ¬Decrease (2*(p*q*r)))
    (hv : mult 2 (p*q*r)=2) (ht : 1<t) (hs : 40*2^k*t≤p*q*r) :
    common p q r^(k+1)*mult 2 t^k < (2*cost p q r)^(k+1) := by
  let rows := List.replicate k ((2,t) : ℕ × ℕ)
  have h₁ : scales rows ≤ 2^k := by simp [scales,rows,List.prod_replicate]
  have h₂ : small_rows rows (2^k) (p*q*r) := by
    rintro j hj
    have h₃ := (List.mem_replicate.mp hj).2
    subst j
    exact ⟨le_rfl,ht,hs⟩
  simpa [quotients,rows,List.prod_replicate] using ladder_cost hp hq hr hk hpq he hv h₁ h₂

end A211384Short.Mid
#print axioms A211384Short.Mid.ladder_rows
#print axioms A211384Short.Mid.ladder_cost
#print axioms A211384Short.Mid.ladder_double
