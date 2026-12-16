import A211384MidOddWindows

/-!
# A second bound up to a fixed proportion of the large factor
-/
namespace A211384Short.Mid
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short.Triple
set_option maxHeartbeats 5000000
set_option maxRecDepth 48000

variable {p q r w u v i j k m n x y z N B C G H : ℕ}

variable {d t : ℕ} {l : List (ℕ × ℕ)}

theorem long_bound (hp : 2≤p) (hq : 140*2^k≤q)
    (hr : 1<r) (he : ¬Decrease (2*(p*q*r)))
    (hb : Bound (2*(p*q*r)) p q r G C) (hg : 0<G)
    (hs : scales l ≤ 2^k) (ht : small_rows l (2^k) (p*q*r/2)) :
    G^(2*k+1)*quotients l < C^(2*k+1) := by
  obtain ⟨u,v,hu,h₁,h₂,h₃⟩ := total_ceiling hp hq hr he hb
  have he' : ¬Decrease (2*(p*q*r/2)) := by
    rintro ⟨i,j,d,hi,hj,ho,hd,hl,h⟩
    exact he ⟨i,j,d,hi,hj,ho,hd,by omega,h⟩
  obtain ⟨w,h₄,h₅⟩ := ladder h₁ he' hs ht
  have hw : w<v := by
    apply Nat.lt_of_mul_lt_mul_left (a:=20*2^k)
    have hi := Nat.mul_le_mul_right (p*q*r/2) (Nat.mul_le_mul_left 12 hs)
    have hj : 12*2^k*(p*q*r/2)≤20*2^k*v := by
      convert Nat.mul_le_mul_left (4*2^k) (show 3*(p*q*r/2)≤5*v by omega) using 1 <;> ring
    omega
  apply Nat.lt_of_mul_lt_mul_right (a:=a u)
  rw [mul_assoc]
  exact (Nat.mul_lt_mul_of_pos_left (h₅.trans_lt (increasing hw)) (pow_pos hg _)).trans_le h₃

theorem long_rows (hp : 2≤p) (hq : 140*2^k≤q)
    (hd : 1<d) (he : ¬Decrease (2*(p*q*d)))
    (hv : mult 2 (p*q*d)=2) (hs : scales l ≤ 2^k) (ht : small_rows l (2^k) (p*q*d/2)) :
    common p q d^(2*k+1)*quotients l < (2*A211384Jump17.top p q d)^(2*k+1) ∧
    mult p d^(2*k+1)*quotients l < (2*mult p (q*d))^(2*k+1) := by
  have hp' : 0<p := by omega
  have hd' : 0<d := by omega
  constructor
  · refine long_bound hp hq hd he ?_ (common_pos hp' _ hd') hs ht
    unfold Bound
    rw [mult_eq 2,hv,mul_assoc 2 (A211384Jump17.top ..),←A211384Jump17.gcd_identity]
    exact le_of_eq (by ring)
  refine long_bound hp hq hd he ?_ (hp'.trans_le (mult_lower hd' p)) hs ht
  unfold Bound
  rw [mult_eq 2,hv,mul_assoc p q d,mult_eq p (q*d),mult_eq p d]
  exact le_of_eq (by ring)

theorem long_cost (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hk : 140*2^k≤q) (he : ¬Decrease (2*(p*q*r)))
    (hv : mult 2 (p*q*r)=2) (hs : scales l ≤ 2^k) (ht : small_rows l (2^k) (p*q*r/2)) :
    common p q r^(2*k+1)*quotients l < (2*cost p q r)^(2*k+1) := by
  have hn := low_double ((show 7≤8 by decide).trans (eight hp hq hr)) hv
  exact long_bound hp.two_le hk hr.one_lt he (charge hp hq hr he (by omega) hv)
    (common_pos hp.pos _ hr.pos) hs ht

theorem long_double (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hk : 140*2^k≤q) (he : ¬Decrease (2*(p*q*r)))
    (hv : mult 2 (p*q*r)=2) (ht : 1<t) (hs : 80*2^k*t≤p*q*r) :
    common p q r^(2*k+1)*mult 2 t^k < (2*cost p q r)^(2*k+1) := by
  let rows := List.replicate k ((2,t) : ℕ × ℕ)
  have h₁ : scales rows ≤ 2^k := by simp [scales,rows,List.prod_replicate]
  have h₂ : small_rows rows (2^k) (p*q*r/2) := by
    rintro j hj
    have h₃ := (List.mem_replicate.mp hj).2
    subst j
    rw [show 80*2^k*t=2*(40*2^k*t) by ring] at hs
    exact ⟨le_rfl,ht,by change 40*2^k*t≤_;omega⟩
  simpa [quotients,rows,List.prod_replicate] using long_cost hp hq hr hk he hv h₁ h₂

end A211384Short.Mid
#print axioms A211384Short.Mid.long_bound
#print axioms A211384Short.Mid.long_rows
#print axioms A211384Short.Mid.long_cost
#print axioms A211384Short.Mid.long_double
