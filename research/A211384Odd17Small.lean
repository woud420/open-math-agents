import A211384Odd17Big

/-!
# An interval with a uniform endpoint for every odd first prime
-/
namespace A211384Short.Mid.Small
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384Edge A211384Prong A211384GreedyTable.Fifth
open A211384GrowthTriple A211384Short.Triple
set_option maxHeartbeats 5000000
set_option maxRecDepth 48000

variable {p q r w u v i j k m n x y z N B C G H : ℕ}

variable {d t b s c : ℕ}

private theorem left_bounds (hd : 0<d) (hq : 0<q) :
    0<left q d ∧ q≤d*left q d ∧ d*left q d<q+d := by
  have h₀ := Nat.mul_div_le (q+d-1) d
  have h₁ := Nat.lt_mul_div_succ (q+d-1) hd
  rw [mul_add,mul_one] at h₁
  have h₂ : q≤d*left q d := by unfold left; omega
  exact ⟨Nat.pos_of_mul_pos_left (hq.trans_le h₂),h₂,by unfold left; omega⟩

private theorem right (hp : 5≤p) (ho : ¬2∣p) (hq : 0<q) (hd : 0<d) (ht : 40*d≤q) :
    ∃ x, 0<x ∧ ¬2∣x ∧ x*d*left q d < 2*p*q ∧ 180*(p*q)≤100*(x*d*left q d) := by
  obtain ⟨x,hx,hx₁,hx₂,hx₃⟩ : ∃ x : ℕ, 0<x ∧ ¬2∣x ∧ 9*p≤5*x ∧ 20*x≤39*p := by
    by_cases h : 14≤p
    · exact ⟨2*((9*p+4)/10)+1,by omega,by omega,by omega,by omega⟩
    exact ⟨2*p-1,by omega,by omega,by omega,by omega⟩
  obtain ⟨_,h₀,h₁⟩ := left_bounds hd hq
  have h₂ : 39*(d*left q d)<40*q := by omega
  refine ⟨x,hx,hx₁,?_,?_⟩
  · nlinarith only [Nat.mul_le_mul_right (d*left q d) hx₃,
      Nat.mul_lt_mul_of_pos_left h₂ (show 0<p by omega)]
  nlinarith only [Nat.mul_le_mul hx₂ h₀,Nat.zero_le (p*q)]

theorem interval_at (hp : 5≤p) (ho : ¬2∣p) (hq : 0<q) (hd : 0<d) (ht : 40*d≤q)
    (hr : 1<r) (he : ¬Decrease (2*(p*q*r)))
    (hb : Bound (2*(p*q*r)) p q r G C) :
    ∃ v, 180*(p*q*r) ≤ 100*d*v ∧ v<2*(p*q*r) ∧
      G*a v ≤ C*a (p*left q d*r) := by
  obtain ⟨x,hx,ho',h₁,h₂⟩ := right hp ho hq hd ht
  obtain ⟨hl,hl₀,hl₁⟩ := left_bounds hd hq
  have hr' : 0<r := by omega
  have h₃ : x*d*left q d*r<2*(p*q*r) := by
    rw [←mul_assoc 2,←mul_assoc 2]
    exact Nat.mul_lt_mul_of_pos_right h₁ hr'
  refine ⟨x*left q d*r,?_,?_,?_⟩
  · convert Nat.mul_le_mul_right r h₂ using 1 <;> ring
  · exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ hd))).trans_lt h₃
  have h₄ : left q d<2*q := (Nat.le_mul_of_pos_left _ hd).trans_lt (hl₁.trans_le (by omega))
  exact interval he hb (by omega) hr hl hx hd (.inl ho) (.inl ho') (by
    rw [←mul_assoc 2,←mul_assoc 2,mul_comm 2 p,mul_assoc p 2]
    exact Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left h₄ (by omega)) hr')
    h₃ hl₀

end A211384Short.Mid.Small
#print axioms A211384Short.Mid.Small.interval_at
