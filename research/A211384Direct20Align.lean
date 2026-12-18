import A211384Direct20Long

/-!
# At least two multiples on aligned blocks

When 3 ≤ c ≤ 14, consecutive multiples of c past 25 and below n
cannot occupy consecutive multiples of a(c), unless a bad step has
already occurred below n. A product lemma propagates the test to
larger multiples of any previously established scale.
-/

namespace A211384Direct20
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC A211384Greedy
set_option maxHeartbeats 3000000
variable {X Y G k l n p q t U V A B H g d i u v x y : ℕ}

variable {c r s : ℕ}

theorem round_up (hi : c∣ i) (hg : a i+a c<a (i+c)) :
    a i+2*a c≤a (i+c) := by
  have h₀ := term_dvd hi
  have h₁ := term_dvd (dvd_add hi (dvd_refl c))
  have h₂ := Nat.le_of_dvd (Nat.sub_pos_of_lt hg) (Nat.dvd_sub h₁ (dvd_add h₀ dvd_rfl))
  omega

def Two (n c : ℕ) : Prop :=
  ∀ i, 26≤ i → i+c<n → c∣ i → a i+2*a c≤a (i+c)

theorem product_two (hw : Two n c) (he : 2*r*a c>a (r*c)) :
    Two n (r*c) := by
  intro i hi hl hd
  apply round_up hd
  have run (s : ℕ) (hs : s≤r) : a i+2*s*a c≤a (i+s*c) := by
    induction s with
    | zero => simp
    | succ s ih =>
      have h₀ := ih (by omega)
      have h₁ := Nat.mul_le_mul_right c hs
      rw [Nat.succ_mul] at h₁
      have h₂ := hw (i+s*c) (by omega) (by omega)
        (dvd_add ((dvd_mul_left c r).trans hd) (dvd_mul_left ..))
      rw [Nat.succ_mul s c,←add_assoc i,Nat.mul_succ 2 s,add_mul]
      omega
  exact (Nat.add_lt_add_left he _).trans_le (run r le_rfl)

theorem small_two (hm : ¬Earlier n) (hc : 3≤c) (hu : c≤14) :
    Two n c := by
  have h₃ : Two n 3 := by
    intro i hi hl hd
    apply round_up hd
    have hp : ¬(i+3).Prime :=
      fun h => ((Nat.dvd_prime h).mp (by omega : 3∣ i+3)).elim (by omega) (by omega)
    have := three_steps hm hi hl hp
    rw [show a 3=4 by decide]
    omega
  have h₇ : Two n 7 := by
    intro i hi hl hd
    apply round_up hd
    have hp : ¬(i+7).Prime :=
      fun h => ((Nat.dvd_prime h).mp (by omega : 7∣ i+7)).elim (by omega) (by omega)
    have := seven_steps hm hi hl hp
    rw [show a 7=13 by decide]
    omega
  have h₄ : Two n 4 := by
    intro i hi hl hd
    rw [show a 4=6 by decide]
    exact four hm hi hl hd
  have h₆ : Two n 6 := by
    intro i hi hl hd
    rw [show a 6=12 by decide]
    exact six hm hi hl hd
  interval_cases c
  · exact h₃
  · exact h₄
  · intro i hi hl hd
    apply round_up hd
    rw [show a 5=7 by decide]
    have := five_steps hm hi hl
    omega
  · exact h₆
  · exact h₇
  · exact product_two (r:=2) h₄ (by decide)
  · exact product_two (r:=3) h₃ (by decide)
  · intro i hi hl hd
    apply round_up hd
    rw [show a 10=21 by decide]
    have := ten_even hm hi hl (by omega)
    omega
  · intro i hi hl hd
    apply round_up hd
    rw [show a 11=22 by decide]
    have := eleven_steps hm hi hl
    omega
  · exact product_two (r:=2) h₆ (by decide)
  · intro i hi hl hd
    apply round_up hd
    rw [show a 13=25 by decide]
    have h₀ := eleven_steps hm hi (by omega)
    have h₁ := increasing (show i+11< i+13 by omega)
    omega
  exact product_two (r:=2) h₇ (by decide)

end A211384Direct20
#print axioms A211384Direct20.product_two
#print axioms A211384Direct20.small_two
