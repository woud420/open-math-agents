import A211384MidShare

/-!
# Three explicit multiplicative coverings with disjoint supports
-/
namespace A211384Short.Mid
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short.Triple
set_option maxHeartbeats 5000000
set_option maxRecDepth 48000

variable {p q r w u v i j k m n x y z N B C G H : ℕ}

def Select (M T x : ℕ) : Prop := T≤1000*x ∧ 125000*x≤131*T ∧ ∃ e, x ∣ M^e

def tiles (M hi i : ℕ) : List ℕ → Bool
  | [] => decide (hi ≤ i)
  | j::tail => decide (125*j≤131*i ∧ j∣M^6) && tiles M hi j tail

theorem tiles_sound {M hi T d : ℕ} {xs : List ℕ}
    (hc : tiles M hi i xs=true) (h : d*i<T) (hl : T≤d*hi) :
    ∃ j, T≤d*j ∧ 125*(d*j)≤131*T ∧ j∣M^6 := by
  induction xs generalizing i with
  | nil =>
    rw [tiles, decide_eq_true_eq] at hc
    exact (h.not_ge (hl.trans (Nat.mul_le_mul_left _ hc))).elim
  | cons j xs ih =>
    rw [tiles,Bool.and_eq_true,decide_eq_true_eq] at hc
    by_cases hx : d*j<T
    · exact ih hc.2 hx
    refine ⟨j,by omega,?_,hc.1.2⟩
    have := Nat.mul_le_mul_left d hc.1.1
    rw [mul_left_comm d 125,mul_left_comm d 131] at this
    omega

theorem select_grid {M b T : ℕ} {xs : List ℕ}
    (hb : 1<b) (hm : b∣M) (hc : tiles M (b*i) i xs=true)
    (hi : 0 < i) (ht : 1000*i<T) :
    ∃ j, Select M T j := by
  have h₀ := Nat.div_pos (show 1000*i≤T-1 by omega) (by omega)
  let k := Nat.log b ((T-1)/(1000*i))
  have h₁ : b^k ≤ (T-1)/(1000*i) := Nat.pow_log_le_self _ (by omega)
  have h₂ : (T-1)/(1000*i) < b^(k+1) := Nat.lt_pow_succ_log_self hb _
  have h₃ := (Nat.le_div_iff_mul_le (by omega : 0<1000*i)).mp h₁
  have h₄ := (Nat.div_lt_iff_lt_mul (by omega : 0<1000*i)).mp h₂
  rw [mul_left_comm (b^k),←mul_assoc] at h₃
  rw [pow_succ,show b^k*b*(1000*i)=1000*b^k*(b*i) by ring] at h₄
  obtain ⟨j,hj,hu,hd⟩ := tiles_sound hc (show 1000*b^k*i<T by omega) (by omega)
  refine ⟨b^k*j,?_,?_,k+6,?_⟩
  · rw [←mul_assoc];exact hj
  · convert hu using 1
    ring
  · rw [pow_add]; exact Nat.mul_dvd_mul (pow_dvd_pow_of_dvd hm k) hd


def support1 : ℕ := 19093251290425107

theorem select_1 {T : ℕ} (ht : 5043000 < T) :
    ∃ j, Select support1 T j :=
  select_grid (b:=3) (i:=5043) (xs:=[5043,5251,5487,5723,5959,6213,6431,6627,6859,7011,7257,
    7533,7857,8181,8319,8649,9021,9409,9797,10201,10573,11009,11439,
    11931,12423,12549,13113,13677,14241,14801,15129])
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) ht


def support2 : ℕ := 11553786277135355

theorem select_2 {T : ℕ} (ht : 7225000 < T) :
    ∃ j, Select support2 T j :=
  select_grid (b:=5) (i:=7225) (xs:=[7225,7381,7625,7975,8137,8453,8845,9251,9605,9875,10295,
    10625,11021,11455,11639,12091,12463,12947,13375,13673,14297,14935,15625,
    15895,16385,16775,17545,18125,18605,19459,20009,20519,21131,21725,22649,
    23375,24389,25205,25925,27115,28325,29425,30175,31415,32857,34375,35003,
    36125])
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) ht


def support3 : ℕ := 9099022809813209

theorem select_3 {T : ℕ} (ht : 10541000 < T) :
    ∃ j, Select support3 T j :=
  select_grid (b:=7) (i:=10541) (xs:=[10541,10787,11137,11557,11753,12167,12691,12943,13363,13727,14027,
    14651,14749,15379,15953,16129,16807,17353,18179,18907,19663,20447,20683,
    21497,21973,22981,24037,25039,25921,27083,28037,28561,29627,30793,32227,
    33761,35113,36593,38227,39923,41699,43561,45103,47117,48461,50653,52871,
    55223,57187,59731,62123,64897,67183,69277,72557,73787])
    (by decide) (by decide +kernel) (by decide +kernel) (by decide) ht

end A211384Short.Mid
#print axioms A211384Short.Mid.select_1
#print axioms A211384Short.Mid.select_2
#print axioms A211384Short.Mid.select_3
#print axioms A211384Short.Mid.tiles_sound
#print axioms A211384Short.Mid.select_grid
