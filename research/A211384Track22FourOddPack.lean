import A211384Track22FourOddCenters

/-!
# Upper and lower comparison at the same doubling maximum
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s l : Nat}

theorem fo_power_bound (hm : 1<m) (hf : ∀ d, 1<d → d≤t → Q m d≤b)
    (hx : 1<x) (ht : m^k*x≤t) :
    Q (m^k) x≤b^k := by
  induction k with
  | zero =>
    rw [Nat.pow_zero,Q,Nat.one_mul,Nat.div_self (positive (by omega : 0<x)),Nat.pow_zero]
    exact Nat.le_refl _
  | succ k ih =>
    have hl := Nat.le_mul_of_pos_left x (Nat.pow_pos (by omega : 0<m) (n:=k))
    have hi := Nat.mul_le_mul_right x (Nat.pow_le_pow_of_le hm (by omega : k≤k+1))
    have hu := Nat.le_trans hi ht
    rw [Nat.pow_succ',q_mul (Nat.pow_pos (by omega)) (by omega : 0<x),Nat.pow_succ' (m:=b)]
    exact Nat.mul_le_mul (hf _ (by omega) hu) (ih hu)

theorem fo_transfer (hr : 1<r) (hm : 1<m)
    (hs : p≤u*m^k) (hu : 400000*m^k≤p)
    (hf : ∀ d, 1<d → 400000*d≤p*r → Q m d≤b) :
    Q p r≤Q u (m^k*r)*b^k := by
  have hi := Nat.mul_le_mul_right r hu
  rw [Nat.mul_assoc] at hi
  have hh := fo_power_bound hm (t:=p*r/400000) (fun d hd ht => hf d hd (by omega))
    hr (by omega : m^k*r≤p*r/400000)
  apply Nat.le_of_mul_le_mul_right _ (positive (by omega : 0<r))
  rw [quot,Nat.mul_assoc]
  have hv := Nat.mul_le_mul_right (a r) hh
  rw [quot] at hv
  apply Nat.le_trans _ (Nat.mul_le_mul_left _ hv)
  rw [quot,←Nat.mul_assoc]
  exact term_mono (Nat.mul_le_mul_right r hs)

theorem Prior.fo_pack (h : Prior n) (hd : 1<d) (hx : 0<x) (ht : d≤x)
    (hl : 2^k*(4*x)≤y) (hn : y<n) : Q 2 d^k*a x≤a y := by
  obtain ⟨i,hi,ho,h₁,h₂⟩ := odd_above (by omega : 0<d) hx
  have hu : (i+1)*d≤4*x := by rw [Nat.add_mul,Nat.one_mul];omega
  have hh := Nat.le_trans (Nat.mul_le_mul_left _ hu) hl
  exact Nat.le_trans (Nat.mul_le_mul_left _ (term_mono h₁))
    (h.repeat_odd hd hi ho (Nat.le_trans hh (Nat.le_add_right ..)) hn)

end A211384Rounding
#print axioms A211384Rounding.fo_power_bound
#print axioms A211384Rounding.fo_transfer
#print axioms A211384Rounding.Prior.fo_pack
