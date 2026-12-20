import A211384Track22FiniteCofaceForwardOdd

/-!
# At most one exceptional deletion for a small odd least prime
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def forwardWeight (p x i : Nat) := if 4*(p*i)≤3*x then 1 else Q 2 x

theorem Prior.forward_odd_weight (h : Prior n) (hw : w<n) (ht : TieLeast p (p*x))
    (hs : SmallFour (p*x)) (hx : 0<x) (hp : 3≤p)
    (hd : 3*(p*x)≤4*w) (hi : Removed p x i) :
    Q p i^2*a i≤forwardWeight p x i*a w := by
  rw [forwardWeight]
  split
  · rename_i he
    rw [Nat.one_mul]
    exact h.forward_odd_small hw ht hs hx hp hd hi he
  exact h.forward_odd hw ht hs hx hp hd hi

theorem forward_weight_small (ht : TieLeast p (p*x)) (hp : 3≤p)
    (hi : Removed p x i) (hc : p≤19) (hh : ¬4*(p*i)≤3*x) :
    (p=11 ∧ x=13*i) ∨ (p=13 ∧ x=17*i) ∨ (p=17 ∧ x=19*i) ∨ (p=19 ∧ x=23*i) := by
  obtain ⟨r,hr,hne,he⟩ := hi
  have h₀ := ht.2 r ⟨hr,Nat.dvd_mul_left_of_dvd (show r∣x from ⟨i,he⟩) _⟩
  have h₁ := odd_prime_not_even ht.1 hp
  have h₂ := odd_prime_not_even hr (by omega)
  have h₃ : 3*r<4*p := by
    apply Nat.lt_of_mul_lt_mul_right (a:=i)
    rw [Nat.mul_assoc,Nat.mul_assoc,←he]
    omega
  have h₄ : p≠9 ∧ p≠15 := by
    constructor <;> intro h <;> subst p <;> have := ht.1.factors 3 (by decide) <;> omega
  have h₅ : r≠9 ∧ r≠15 ∧ r≠21 ∧ r≠25 := by
    refine ⟨?_,?_,?_,?_⟩ <;> intro h <;> subst r <;>
      first | (have := hr.factors 3 (by decide);omega) | (have := hr.factors 5 (by decide);omega)
  have h₆ : (p=11 ∧ r=13) ∨ (p=13 ∧ r=17) ∨ (p=17 ∧ r=19) ∨ (p=19 ∧ r=23) := by omega
  rcases h₆ with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [he]

end A211384Rounding
#print axioms A211384Rounding.Prior.forward_odd_weight
#print axioms A211384Rounding.forward_weight_small
