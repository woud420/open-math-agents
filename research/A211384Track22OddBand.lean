import A211384Track22FourPlace

/-!
# Simultaneous low quotients at products of distinct prime divisors
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}


variable {s : Nat}

structure OddBand (n b x : Nat) : Prop where
  before : Prior n
  low : Band n b x
  odd : ¬2∣x

structure Factor (x p : Nat) : Prop where
  prime : IsPrime p
  dvd : p∣x

theorem Factor.coprime (hp : Factor x p) (hq : Factor x q) (hl : p≠q) :
    Nat.Coprime p q :=
  hp.prime.coprime_of_not_dvd (fun he =>
    hl ((hq.prime.factors p he).resolve_left (by have := hp.prime.large;omega)))

theorem Factor.pair (hp : Factor x p) (hq : Factor x q) (hl : p<q) : p*q∣x :=
  (hp.coprime hq (by omega)).mul_dvd_of_dvd_of_dvd hp.dvd hq.dvd

theorem Factor.triple (hp : Factor x p) (hq : Factor x q) (hr : Factor x r)
    (hl : p<q) (hi : q<r) : p*(q*r)∣x :=
  ((hp.coprime hq (by omega)).mul_right (hp.coprime hr (by omega))).mul_dvd_of_dvd_of_dvd
    hp.dvd (hq.pair hr hi)

theorem Factor.four (hp : Factor x p) (hq : Factor x q) (hr : Factor x r) (hs : Factor x s)
    (hl : p<q) (hi : q<r) (hj : r<s) : p*(q*(r*s))∣x :=
  ((hp.coprime hq (by omega)).mul_right ((hp.coprime hr (by omega)).mul_right
    (hp.coprime hs (by omega)))).mul_dvd_of_dvd_of_dvd hp.dvd (hq.triple hr hs hi hj)

theorem OddBand.part (h : OddBand n b x) (hd : y∣x) (hy : 1<y) : Band n b y :=
  h.low.restrict h.before h.odd hd hy

theorem OddBand.factor (h : OddBand n b x) (hp : Factor x p) : Band n b p :=
  h.part hp.dvd hp.prime.large

theorem OddBand.pair (h : OddBand n b x) (hp : Factor x p) (hq : Factor x q)
    (hl : p<q) : Band n b (p*q) :=
  h.part (hp.pair hq hl) (Nat.lt_of_lt_of_le hp.prime.large
    (Nat.le_mul_of_pos_right p (by have := hq.prime.large;omega)))

theorem OddBand.triple (h : OddBand n b x) (hp : Factor x p) (hq : Factor x q)
    (hr : Factor x r) (hl : p<q) (hi : q<r) : Band n b (p*(q*r)) :=
  h.part (hp.triple hq hr hl hi) (Nat.lt_of_lt_of_le hp.prime.large
    (Nat.le_mul_of_pos_right p (Nat.mul_pos (by have := hq.prime.large;omega) (by omega))))

theorem OddBand.four (h : OddBand n b x) (hp : Factor x p) (hq : Factor x q)
    (hr : Factor x r) (hs : Factor x s) (hl : p<q) (hi : q<r) (hj : r<s) :
    Band n b (p*(q*(r*s))) :=
  h.part (hp.four hq hr hs hl hi hj) (Nat.lt_of_lt_of_le hp.prime.large
    (Nat.le_mul_of_pos_right p (Nat.mul_pos (by have := hq.prime.large;omega)
      (Nat.mul_pos (by omega) (by omega)))))

end A211384Rounding
#print axioms A211384Rounding.Factor.four
#print axioms A211384Rounding.OddBand.part
#print axioms A211384Rounding.OddBand.four
