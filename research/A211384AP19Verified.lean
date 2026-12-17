import A211384AP19Scanned
import A211384Bit19Three
import A211384Offset19At64
import A211384Dyn19All

/-!
# Growth, all-divisor recovery and both quotient comparisons without minimality
-/
namespace A211384AP19
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17 Finset
open A211384Dual18 A211384Edge18
set_option maxHeartbeats 3500000
set_option maxRecDepth 48000
variable {N n p q r d u v z m x y t k C H i B : ℕ}

open A211384Bit19
open A211384Short.Triple (singles)

theorem primes (hm : 2^127≤ m) (hk : k≤100001) :
    ∃ f : Fin k ↪o ℕ, ∀ i, (f i).Prime ∧ m<f i ∧ 5*f i<6*m ∧ f i%24=17 :=
  supply scanned hm hk

theorem six : Six := @rise scanned

theorem divisor (hd : 7≤d) (hv : mult 2 d=2) (hp : 2≤p) (h : p∣d) :
    2*p^2 < mult p (d/p) := each_divisor six hd hv hp h

theorem modulus (hd : 7≤d) (hv : mult 2 d=2) (hw : 2< mult 2 (d-1))
    (hp : p∈d.primeFactors) : p^2*a (d/p) < M d :=
  drop_M four six hd hv hw hp

theorem lower (hd : 7≤d) (hv : mult 2 d=2) (hw : 2< mult 2 (d-1))
    (hp : p∈d.primeFactors) (ha : a d=B*M d) (j : ℕ) :
    p^2 < AnyJump.lowerTerms p (d/p) 2 2 B j :=
  recovered four six hd hv hw hp ha j

theorem three (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hv : mult 2 (p*q*r)=2) (ha : a (p*q*r)=M (p*q*r)) :
    2*p^2*singles p q r*A211384Dual18.charge p q r < a (p*q)*a (p*r)*g3 p q r ∧
    (3≤p → 3≤q → 3≤r → Ladder (q*r) (p*r) (p*q) →
      2*p^2*singles p q r*jointCharge p q r < a (p*q)*a (p*r)*g3 p q r) :=
  charges six hp hq hr hv ha

theorem adjacent {l : ℕ} (hp : 3≤p) (ho : p<q) (hp' : p.Prime) (hq' : q.Prime)
    (hu : Bad n) (hn : (n=k*p ∧ n-1=l*q) ∨ (n-1=k*p ∧ n=l*q)) :
    mult l q+(k-l)< mult k p ∨ (mult k p=mult l q+1 ∧ k=l+1 ∧ n=k*p) :=
  A211384Dyn19.Uniform.all_pairs scanned hp ho hp' hq' hu hn

theorem both (hn : 8≤n) (hv : mult 2 n=2) (hw : 2< mult 2 (n-1)) :
    Simultaneous 243 n ∨
    ∃ q : ℕ, q.Prime ∧ mult 2 (n-1)=3 ∧ 2^128<n/2 ∧ a n=2*M n ∧
      ((n=64*q ∧ mult 2 (32*q)=28 ∧
        (mult 3 (32*q)=32 ∨ mult 3 (32*q)=40 ∨ mult 3 (32*q)=48)) ∨
       (n=128*q ∧ mult 2 (64*q)=18 ∧ mult 3 (64*q)=27)) := by
  rcases joint six hn hv hw with h|⟨q,hq,rfl,hm,ha,ht,_⟩
  · rcases lift_pair hn hv hw h with h|⟨q,hq,rfl⟩
    · exact .inl h
    have hd := low_double (by omega) hv
    obtain ⟨hm,ha,hb,ht,_⟩ := at128 hq hv hw
    have hu : 2^128<64*q := by
      by_contra! he
      have hh := A211384Universal.Budget.effective (m:=64*q) (z:=2*(128*q))
        (by omega) he (by omega)
      rw [mult_eq 2 (128*q),hv] at hh
      omega
    refine .inr ⟨q,hq,ht,by omega,by omega,.inr ⟨rfl,?_,?_⟩⟩
    · exact Nat.eq_of_mul_eq_mul_right (pos _ (by omega : 0<64*q))
        (by rw [←mult_eq,show 2*(64*q)=128*q by omega,ha])
    exact Nat.eq_of_mul_eq_mul_right (pos _ (by omega : 0<64*q))
      (by rw [←mult_eq,show 3*(64*q)=192*q by omega,hb])
  obtain ⟨hu,hh,_⟩ := A211384Offset19.row64 hq hv hw
  exact .inr ⟨q,hq,ht,by omega,by omega,.inl ⟨rfl,
    Nat.eq_of_mul_eq_mul_right (pos _ (by omega : 0<32*q))
      (by rw [←mult_eq,show 2*(32*q)=64*q by omega,ha]),hh⟩⟩

end A211384AP19
#print axioms A211384AP19.primes
#print axioms A211384AP19.six
#print axioms A211384AP19.divisor
#print axioms A211384AP19.modulus
#print axioms A211384AP19.lower
#print axioms A211384AP19.three
#print axioms A211384AP19.adjacent
#print axioms A211384AP19.both
