import A211384Edge18Front
import A211384Low18Blocked
import A211384Six18Scanned

/-!
# Growth, simultaneous losses and actual descent after evaluating the certificate
-/
namespace A211384Edge18
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short A211384EvenTriple A211384Jump17 Finset
set_option maxHeartbeats 3000000
set_option maxRecDepth 4800
variable {N n p q r d u v z m x y t k C H i B : ℕ}

open A211384Six18

theorem short_primes (hm : 2^127≤ m) (hk : k≤100001) :
    ∃ f : Fin k ↪o ℕ, ∀ i, (f i).Prime ∧ m<f i ∧ 5*f i<6*m ∧ f i%16=11 :=
  A211384Six18.supply scanned hm hk

theorem all_classes (hc : C%2=1) (hm : 2^127≤ m) (hk : k≤100001) :
    ∃ f : Fin k ↪o ℕ, ∀ i, (f i).Prime ∧ m<f i ∧ 5*f i<6*m ∧ (C*f i)%16=11 :=
  A211384Low18.Rotate.supply hc scanned hm hk

theorem first9 (hl : FirstLow (9*q)) (hq : q.Prime) : Earlier (18*q) :=
  A211384Low18.nine_descent scanned hl hq

theorem sixfold (hm : 600≤ m) (hlow : ∀ i, m≤ i → i<3*m → 4≤ mult 2 i)
    (he : ¬Earlier (6*m)) : 49*a m < a (6*m) :=
  A211384Low18.sixth_prior scanned hm hlow he

theorem short_growth (hm : 600≤ m) (hₙ : 18*m ≤ 5*n) (hl : FirstLow d)
    (hu : n ≤ 2*d) : 28*a m < a n :=
  A211384Low18.short_prior scanned hm hₙ hl hu

theorem semi_cut (hl : FirstLow (p*q)) (hp : p.Prime) (hq : q.Prime)
    (hh : 3≤p) (he : ¬Earlier (2*(p*q))) : 127<p :=
  A211384Low18.semi127 scanned hl hp hq hh he

theorem first16 (hl : FirstLow (16*q)) (hq : q.Prime) (he : ¬Earlier (32*q)) :
    ∃ g : Fin 100001 ↪o ℕ, (∀ i, (g i).Prime ∧ 8*q<g i ∧ 5*g i<48*q ∧ g i%16=11) ∧
      ∀ b : Fin 1332 ↪o Fin 100001, ∃ i, A211384Low18.Pattern (g (b i)) ((3*g (b i)-1)/2) :=
  A211384Low18.sixteen_patterns scanned hl hq he

theorem interior_checked (hm : 2^128≤ m)
    (he : ¬Earlier (4*m-1)) : 28*a m < a (4*m-1) :=
  fourth_interior scanned hm he

theorem twenty_eight (hm : 200≤ m) (he : ¬Earlier (4*m)) : 28*a m < a (4*m) :=
  four_prior scanned hm he

theorem fifteen (hm : 4≤ m) (hv : mult 2 (2*m)=2) (he : ¬Earlier (4*m)) :
    15≤ mult 2 m :=
  doubled_floor scanned hm hv he

theorem sixty_four (hq : q.Prime) (hv : mult 2 (64*q)=2) (hw : 2< mult 2 (64*q-1))
    (he : ¬Earlier (128*q)) :
    M (64*q)=14*a (32*q) ∧ a (64*q)=28*a (32*q) ∧
    mult 2 (64*q-1)=3 ∧ 9∣mult q 32 ∧ (mult q 32).Coprime 14 :=
  case64 scanned hq hv hw he

theorem tenfold (hm : 600≤ m) (hu : 10*m≤N) (he : ¬Earlier N) :
    220*a m < a (10*m) :=
  ten_220 scanned hm hu he

theorem descent110 (hn : 7≤n) (hv : mult 2 n=2)
    (ha : a n≤110*a (n/5)) : Earlier (2*n) :=
  fifth_descent scanned hn hv ha

theorem first25 (hl : FirstLow (25*q)) (hq : q.Prime) : Earlier (50*q) :=
  twenty_five scanned hl hq

theorem first27 (hl : FirstLow (27*q)) (hq : q.Prime) : Earlier (54*q) :=
  twenty_seven scanned hl hq

theorem large16 (hl : FirstLow d) (he : ¬Earlier (2*d)) : Simultaneous 16 d :=
  enlarged scanned hl he

theorem large121 (hl : FirstLow d) (he : ¬Earlier (2*d)) :
    Simultaneous 121 d ∨ ∃ q : ℕ, q.Prime ∧
      (d=16*q ∨ d=32*q ∨ d=49*q ∨ d=64*q ∨ d=81*q) :=
  joint121 scanned hl he

theorem growth13 (hl : FirstLow d) (hm : 600≤ m) (hu : 13*m≤2*d) :
    784*a m < a (13*m) :=
  thirteen scanned hl hm hu

theorem first49 (hl : FirstLow (49*q)) (hq : q.Prime) :
    M (49*q)=100*a (7*q) ∧ a (49*q)=300*a (7*q) ∧ a (98*q)=900*a (7*q) ∧
    mult 2 (49*q-1)=4 ∧ (a (7*q)).Coprime 100 :=
  seven_force scanned hl hq

theorem triple121 (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p≠q) (hpr : p≠r) (hqr : q≠r) (ho : ¬2∣p*q*r)
    (hl : FirstLow (p*q*r)) (he : ¬Earlier (2*(p*q*r))) :
    TwoLoss 121 4 (p*q*r) :=
  odd_triple scanned hp hq hr hpq hpr hqr ho hl he

theorem two_crossings (hn : 7≤n) (hv : mult 2 n=2) (he : ¬Earlier (2*n)) :
    ∃ d, 2500000<d ∧ d≤n ∧ Failure 2 7 3 d ∧ mult 2 d=2 ∧
      TwoLoss 64 3 d ∧
      ((Failure 2 8 4 d ∧ a d=M d ∧ 2*a (d-1)<a d ∧ TwoLoss 81 4 d) ∨
        ∃ m, 2500000< m ∧ m<d ∧ Failure 2 8 4 m ∧ mult 2 m=3 ∧
          TwoLoss 16 4 m ∧ (TwoLoss 121 4 m ∨
            ∃ q : ℕ, q.Prime ∧ (m=16*q ∨ m=32*q ∨ m=49*q ∨ m=64*q ∨ m=81*q))) :=
  front scanned hn hv he

theorem sparse16 (hq : q.Prime) (hl : FirstLow (16*q)) (S : Finset ℕ)
    (hS : ∀ t ∈ S, 48*q+4<5*t ∧ t.Prime ∧ A211384Low18.Blocked t ∧ 3*t<32*q) :
    S.card≤7 :=
  A211384Low18.blocked_seven scanned hq hl S hS

end A211384Edge18
#print axioms A211384Edge18.short_primes
#print axioms A211384Edge18.all_classes
#print axioms A211384Edge18.first9
#print axioms A211384Edge18.sixfold
#print axioms A211384Edge18.short_growth
#print axioms A211384Edge18.semi_cut
#print axioms A211384Edge18.first16
#print axioms A211384Edge18.interior_checked
#print axioms A211384Edge18.twenty_eight
#print axioms A211384Edge18.fifteen
#print axioms A211384Edge18.sixty_four
#print axioms A211384Edge18.tenfold
#print axioms A211384Edge18.descent110
#print axioms A211384Edge18.first25
#print axioms A211384Edge18.first27
#print axioms A211384Edge18.large16
#print axioms A211384Edge18.large121
#print axioms A211384Edge18.growth13
#print axioms A211384Edge18.first49
#print axioms A211384Edge18.triple121
#print axioms A211384Edge18.two_crossings
#print axioms A211384Edge18.sparse16
