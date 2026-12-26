import A211384Track22RecoverStepTranslate

/-!
# A conditional count with an arbitrary periodic weight
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

open Finset

variable {N J m B D : ℕ}

theorem hit_weight_eq (hN : 0 < N) (hl : 12*l ∣ N)
    (g : ℕ → ℕ) (hp : ∀ p, g (p%N)=g p)
    (hg : ∀ p i, g (p+m*B*i)=g p) :
    (∑ p ∈ range N, g p * ∑ i ∈ range d, hit k l J (p+m*B*i)) =
      d * ∑ p ∈ range N, g p * hit k l J p := by
  let f := fun p => g p * hit k l J p
  have hf (p : ℕ) : f (p%N)=f p := by unfold f;rw [hp,hit_period hl]
  simp only [mul_sum]
  rw [sum_comm]
  calc
    _ = ∑ _ ∈ range d, ∑ p ∈ range N, f p := by
      apply sum_congr rfl
      intro i _
      refine Eq.trans (sum_congr rfl ?_) (step_translate hN f hf (m*B*i))
      intro p _
      unfold f
      rw [hg]
    _ = _ := by rw [sum_const,smul_eq_mul,card_range];simp only [f,mul_sum]

theorem hit_weight (hN : 0 < N) (hl : 12*l ∣ N)
    (hd : 0 < d) (hm : 0 < m) (hj : 0 < J) (ht : D*J ≤ d)
    (he : 12*l=m*d) (hc : d.Coprime (k*B))
    (g : ℕ → ℕ) (hp : ∀ p, g (p%N)=g p)
    (hg : ∀ p i, g (p+m*B*i)=g p) :
    let S := ∑ p ∈ range N, g p * hit k l J p
    let T := ∑ p ∈ range N, g p
    D*T ≤ D*J*S + T ∧ D*J*S ≤ (D+1)*T := by
  let f := fun p => ∑ i ∈ range d, hit k l J (p+m*B*i)
  have hf : ∑ p ∈ range N, g p * f p =
      d * ∑ p ∈ range N, g p * hit k l J p := hit_weight_eq hN hl g hp hg
  have H (p) : D*d*g p ≤ D*J*(g p*f p)+d*g p ∧
      D*J*(g p*f p) ≤ (D+1)*d*g p := by
    obtain ⟨hh,hu⟩ := hit_run hd hm hj he hc p
    have ha := (Nat.mul_le_mul_left D (show d ≤ J*f p+J from hh)).trans
      (by rw [Nat.mul_add,←Nat.mul_assoc];exact Nat.add_le_add_left ht _ :
        D*(J*f p+J) ≤ D*J*f p+d)
    have hb := Nat.mul_le_mul_left D (show J*f p ≤ d+J from hu)
    rw [←Nat.mul_assoc,Nat.mul_add] at hb
    have hl' := Nat.mul_le_mul_right (g p) ha
    rw [Nat.add_mul,Nat.mul_assoc (D*J),Nat.mul_comm (f p)] at hl'
    have hu' := Nat.mul_le_mul_right (g p) (hb.trans (Nat.add_le_add_left ht _))
    rw [Nat.mul_assoc (D*J),Nat.mul_comm (f p),←Nat.succ_mul] at hu'
    exact ⟨hl',hu'⟩
  have hh := sum_le_sum (s:=range N) (fun p _ => (H p).1)
  have hu := sum_le_sum (s:=range N) (fun p _ => (H p).2)
  rw [sum_add_distrib,←mul_sum,←mul_sum,←mul_sum,hf] at hh
  rw [←mul_sum,←mul_sum,hf] at hu
  dsimp only
  constructor
  · apply Nat.le_of_mul_le_mul_left _ hd
    rwa [Nat.mul_add,Nat.mul_left_comm d (D*J),Nat.mul_left_comm d D,←Nat.mul_assoc D d]
  apply Nat.le_of_mul_le_mul_left _ hd
  rwa [Nat.mul_left_comm d (D*J),Nat.mul_left_comm d (D+1),←Nat.mul_assoc (D+1)]

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.hit_weight_eq
#print axioms A211384Rounding.LastFall.hit_weight
