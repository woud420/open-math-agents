import A211384Track20Square

/-!
# A reduction below every exact prime square and a lower bound for the other squares
-/
namespace A211384Track20
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17 Finset
open A211384Dual18 A211384Edge18
set_option maxHeartbeats 25000000
set_option maxRecDepth 48000
variable {N n p q r d u v z m x y t k C H i B : ℕ}

open A211384Bit19
variable {c : ℕ}

theorem earlier_loss (hp : p.Prime) (hp₀ : 5≤p)
    (hc : a (p*(p-1))=a (p-1)*(a p*c)) (hh : 3*c< mult 2 p) :
    Decrease (p^2) := by
  obtain ⟨q,z,hq,he,hd,hl,_⟩ := binary_loss hp hp₀ hc hh
  have hz := Nat.pos_of_mul_pos_left (Nat.pos_of_dvd_of_pos hd (show 0<p-1 by omega))
  have hs := pos p hp.pos
  refine ⟨p,q,z,hp,hq,.inl (by omega),by omega,?_,by omega⟩
  rw [mul_assoc,sq]
  exact Nat.mul_lt_mul_of_pos_left ((Nat.le_of_dvd (by omega : 0<p-1) hd).trans_lt
    (by omega)) hp.pos

theorem square_branch (hp : p.Prime) (hp₀ : 5≤p)
    (hu : Bad (p^2)) (ha : a (p^2)=a p^2) :
    (∃ q z, q.Prime ∧ 2∣z ∧ q*z∣p-1 ∧
      a p+mult p (q*z)≤ mult p z ∧ mult q (p*z)< mult q z) ∨
    (mult 2 p=3 ∧ mult 2 (p-1)=2 ∧ A211384Tri.OddCross (p-1)) := by
  have hp' : 8≤p := by
    by_contra! h
    exact bounded _ ((Nat.pow_le_pow_left (show p≤7 by omega) 2).trans (by decide)) hu
  have hc : a (p*(p-1))=a (p-1)*(a p*1) := by rw [mul_one,exact_start hp (by omega) ha]
  by_cases hh : 3*1< mult 2 p
  · exact .inl (binary_loss hp hp₀ hc hh)
  obtain ⟨_,hz,_,_,he,_⟩ := two_factors hp hp₀ hu ha
  exact .inr ⟨by omega,by omega,A211384Tri.only_odd (by omega) (by omega)⟩

theorem scale_lower (hp : p.Prime) (hp₀ : 26≤p) (hu : Bad (p^2))
    (hm : ¬Earlier (p^2)) (he : ¬Decrease (p^2)) :
    ∃ c, a (p*(p-1))=a (p-1)*(a p*c) ∧ c≤ scale p ∧
      512≤3*c ∧ (12000≤p → 2^36≤3*c) ∧
      ∀ d, 1<d → d∣p-1 → mult p d ≤ a p*c := by
  have hp' : 2200<p := by
    by_contra! h
    exact bounded _ ((Nat.pow_le_pow_left h 2).trans (by decide)) hu
  have hl : 2*p<p^2 := by rw [sq];exact Nat.mul_lt_mul_of_pos_right (by omega) hp.pos
  obtain ⟨c,_,_,_,hc,_,_,hc',_⟩ := two_squares hp hp₀ hu hm
  have h : mult 2 p≤3*c := le_of_not_gt (mt (earlier_loss hp (by omega) hc') he)
  refine ⟨c,hc',hc,(double_floor (small he) (by omega) hl).trans h,
    fun h' => (high_double he h' hl).trans h,?_⟩
  intro d hd hh
  rw [←endpoint hp (by omega) hc']
  obtain ⟨v,hv⟩ := hh
  rw [hv,mul_comm d v]
  apply mono_prime he hp hd (Nat.pos_of_mul_pos_left (show 0<d*v by omega))
    (.inl (by have := hp.eq_two_or_odd;omega))
  rw [mul_assoc,mul_comm v,←hv,sq]
  exact Nat.mul_lt_mul_of_pos_left (by omega) hp.pos

theorem exact_reduction (hp : p.Prime) (hp₀ : 5≤p)
    (ha : a (p^2)=a p^2) : Decrease (p^2) := by
  have h₁ := prime_exact_large hp (by rw [←sq,←sq,ha])
  have hu : Bad (p^2) := by
    have h₂ := Nat.pow_le_pow_left h₁ 2
    exact ⟨by omega,Nat.Prime.not_prime_pow (by decide),by omega,by omega,
      square_exact_unit hp (by omega) ha⟩
  rcases square_branch hp hp₀ hu ha with ⟨q,z,hq,he,hd,hl,_⟩|⟨_,_,q,z,hq,ho,hz,hd,ht,hs⟩
  · have hz := Nat.pos_of_mul_pos_left (Nat.pos_of_dvd_of_pos hd (show 0<p-1 by omega))
    have hs := pos p hp.pos
    refine ⟨p,q,z,hp,hq,.inl (by omega),by omega,?_,by omega⟩
    rw [mul_assoc,sq]
    exact Nat.mul_lt_mul_of_pos_left ((Nat.le_of_dvd (by omega : 0<p-1) hd).trans_lt
      (by omega)) hp.pos
  refine ⟨2,q,z,Nat.prime_two,hq,.inr ho,by omega,?_,ht.trans_le hs⟩
  rw [mul_assoc,sq]
  have h := Nat.mul_lt_mul_of_pos_right (show 2<p by omega) hp.pos
  omega

end A211384Track20
#print axioms A211384Track20.square_branch
#print axioms A211384Track20.scale_lower
#print axioms A211384Track20.exact_reduction
