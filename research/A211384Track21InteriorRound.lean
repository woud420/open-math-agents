import A211384Track21Interior

/-!
# Bounding an earlier quotient by rounding up into a constant interval
-/
namespace A211384Track20
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
open A211384Global A211384GrowthTriple A211384Reflect19 A211384Direct20
set_option maxHeartbeats 6000000
set_option maxRecDepth 48000
variable {n p q r d u x y t i j l V s : ℕ}


theorem flat_round (f : ExactWidth n l V (r*d)) (g : ExactWidth n l V d)
    (he : ¬Decrease n) (hd : 4≤ d) (hv : 2∣d)
    (hr : 2≤ r) (ho : ¬2∣r) (hs : r≤ l+1)
    (hx : 1< x) (hx' : x≤ d) :
    mult r x≤ mult r d := by
  let m := l*d/x+1
  have hm : 0< m := Nat.succ_pos _
  have h₀ : l*d< m*x := by
    unfold m
    rw [add_mul,one_mul]
    exact Nat.lt_div_mul_add (by omega)
  have h₁ : m*x≤(l+1)*d := by
    unfold m
    rw [add_mul,one_mul,add_mul,one_mul]
    have := Nat.div_mul_le_self (l*d) x
    omega
  have h₂ := Nat.mul_le_mul_left r h₁
  rw [mul_left_comm r (l+1)] at h₂
  have hl := f.height
  have ht := (Nat.le_mul_of_pos_left ((l+1)*(r*d)) (by omega : 0< l)).trans_lt
    (by rw [←mul_assoc];exact f.top)
  have h₃ := mono_product he (by omega : 0< r) hx hm (.inl ho)
    (by rw [mul_assoc];exact h₂.trans_lt ht)
  exact h₃.trans_eq (interior_row f g he hd hv hr ho hs h₀.le h₁)

theorem round_pair (h : Aligned n p q l V) (he : ¬Decrease n)
    (ht : q-p=(l+1)*(s*d)) (ho : ¬2∣l+1) (hs : ¬2∣s)
    (hf : ∀ r, r.Prime → r∣s → r∣l+1) :
    105105≤ d ∧ 2^122≤ mult 2 d ∧ ExactWidth n l V d ∧
    ∀ x, 1< x → x≤ s*d → mult (l+1) x≤V+1 := by
  have hh : q-p=((l+1)*s)*d := by rwa [mul_assoc]
  have hs₁ : ¬2∣(l+1)*s := fun h => (Nat.prime_two.dvd_mul.mp h).elim ho hs
  have hf₁ (r) (hr : Nat.Prime r) (hd : r∣(l+1)*s) : r∣l+1 :=
    (hr.dvd_mul.mp hd).elim id (hf r hr)
  obtain ⟨hd,hb,g,_⟩ := reduced_width h he hh hs₁ hf₁
  obtain ⟨hd',_,g',_⟩ := reduced_width h he ht ho (fun _ _ hh => hh)
  have hv : 2∣s*d := by
    have := h.left.eq_two_or_odd
    have := h.right.eq_two_or_odd
    have := h.odd
    have := h.order
    exact (Nat.prime_two.dvd_mul.mp (show 2∣(l+1)*(s*d) by omega)).resolve_left ho
  have f := width_start h he
  rw [ht] at f
  have := g.height
  exact ⟨hd,hb,g,fun _ hx hx' =>
    (flat_round f g' he (by omega) hv (by omega) ho le_rfl hx hx').trans_eq g'.high⟩

end A211384Track20
#print axioms A211384Track20.flat_round
#print axioms A211384Track20.round_pair
