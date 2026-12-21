import A211384Track22FiniteGreedyOriginWideOuter

/-!
# Every row pays a full main term after squaring the residual product
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {S L : Finset Nat}

def originOuterSheet (n x : Nat) (L : Finset Nat) :=
  (n.properDivisors \ x.divisors).filter (fun d=>(L.filter (fun r=>d∣r)).card≤2)

theorem OriginManyRows.pressure (o : OriginManyRows p z i L)
    (h : Peak p p z) (hz : 27≤z) (hs : (test p p z).oneSided (a (z-1)+2))
    (hf : (test p p z).fits (a (z-1)+2)) (hh : a (z-1)<2*(slots p p z+1))
    (hi : L.card*L.card+1≤ i) (hr : r∈L)
    (hu : a (Nat.gcd r (p*z))^2≤a (p*z)*a (z-1))
    (hd : 0<d) (hc : a r∣originOuterCost L z (p*z) r*d) :
    a (p*z)*a (z-1)^(2*(i-L.card*L.card)-1)≤d^2 := by
  have hp := h.pair.left.large
  have hx := positive (by omega : 0<z)
  have hp' := positive (by positivity : 0<p*z)
  have hy := positive (by omega : 0<z-1)
  have h₁ := (origin_many_cost h.base L r)
  have h₂ := h.equal_cube hz hs hf hh
  rw [←(h.step_resets (by omega) (by omega) hs hf).1] at h₂
  have h₃ : a (z-1)^2≤a z := by
    apply Nat.le_of_mul_le_mul_right _ hy
    rw [←Nat.pow_succ]
    have hv : 36≤a (z-1) := by have := step_base_size (by omega : 26≤z);omega
    exact le_trans h₂.le (le_trans (Nat.mul_le_mul_right _ hv) (le_of_eq (Nat.mul_comm ..)))
  have h₄ : a (z-1)^i*a (p*z)≤a r := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n:=i) hy)
    rw [←Nat.mul_assoc,←Nat.mul_pow,←Nat.pow_two]
    exact le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h₃ _)) (o.gain r hr)
  have h₅ := positive (Nat.gcd_pos_of_pos_left (p*z) (o.row _ hr).1)
  have h₆ := Nat.pow_le_pow_left (le_trans h₄ (Nat.le_of_dvd
    (Nat.mul_pos (Nat.mul_pos h₁.1 h₅) hd) hc)) 2
  rw [Nat.mul_pow,Nat.mul_pow,Nat.mul_pow] at h₆
  have h₇ := le_trans h₆ (Nat.mul_le_mul_right _
    (Nat.mul_le_mul (Nat.pow_le_pow_left h₁.2 _) hu))
  apply Nat.le_of_mul_le_mul_left _ (Nat.mul_pos (Nat.pow_pos (Nat.pow_pos (n:=L.card*L.card) hy) (n:=2)) (Nat.mul_pos hp' hy))
  apply le_trans _ h₇
  rw [←Nat.pow_mul,←Nat.pow_mul]
  have h₈ : a (z-1)^(L.card*L.card*2)*a (z-1)*a (z-1)^(2*(i-L.card*L.card)-1)=
      a (z-1)^(i*2) := by rw [←Nat.pow_succ,←Nat.pow_add];congr 1;omega
  rw [←h₈]
  exact le_of_eq (by ring)

end A211384Rounding
#print axioms A211384Rounding.OriginManyRows.pressure
