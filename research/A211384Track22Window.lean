import A211384Track22Last

/-!
# A unit step forces strict growth at every multiple
-/
namespace A211384Rounding

variable {a : Nat → Nat} {x y z i j d b c k m p q u v t : Nat}


/-- If a(i) is one above a(i−1), equality a(mi)=m a(i) would
force the difference at the two consecutive multiples to be m.
Both terms are divisible by a(m), which is greater than m. -/
theorem strict_scale (hu : x+1=y) (hm : m<k) (hl : m*x≤u)
    (hd : k ∣ u) (he : k ∣ v) (hv : y ∣ v) (hg : u<v) :
    (m+1)*y≤v := by
  have h₁ := Nat.le_of_dvd (Nat.sub_pos_of_lt hg) (Nat.dvd_sub he hd)
  have h₂ : m*y<v := by rw [←hu,Nat.mul_succ];omega
  have h₃ := Nat.le_of_dvd (Nat.sub_pos_of_lt h₂)
    (Nat.dvd_sub hv (Nat.dvd_mul_left _ _))
  rw [Nat.succ_mul]
  omega

structure Growth (a : Nat → Nat) : Prop where
  gap : ∀ {i j}, i≤j → a i+(j-i) ≤ a j
  above : ∀ {i}, 1<i → i<a i
  divides : ∀ {i j}, i ∣ j → a i ∣ a j

theorem Growth.scale (h : Growth a) (hi : 0<i) (m : Nat) :
    m*a i ≤ a (m*i) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hm : m*i < (m+1)*i := by rw [Nat.succ_mul];omega
    have hh := h.gap (Nat.le_of_lt hm)
    have hd := Nat.dvd_sub (h.divides (Nat.dvd_mul_left i (m+1)))
      (h.divides (Nat.dvd_mul_left i m))
    have := Nat.le_of_dvd (show 0 < a ((m+1)*i)-a (m*i) by omega) hd
    rw [Nat.succ_mul m (a i)]
    omega

theorem Growth.unit_scale (h : Growth a) (hi : 1<i) (hm : 1<m)
    (hu : a i=a (i-1)+1) : (m+1)*a i ≤ a (m*i) := by
  have hl := Nat.mul_lt_mul_of_pos_left (by omega : i-1<i) (by omega : 0<m)
  have := h.gap (Nat.le_of_lt hl)
  exact strict_scale (u:=a (m*(i-1))) (v:=a (m*i)) hu.symm (h.above hm)
    (h.scale (by omega : 0<i-1) m)
    (h.divides (Nat.dvd_mul_right ..)) (h.divides (Nat.dvd_mul_right ..))
    (h.divides (Nat.dvd_mul_left ..)) (by omega)

theorem Growth.half (h : Growth a) (hi : 1<i) (hl : 2*i≤z)
    (hd : d ∣ a i) : proposal a i d z ≤ a z := by
  have he := h.gap (by omega : i-1≤i)
  have hh : a (i-1)<a i := by omega
  have hg := h.gap (by omega : i≤z)
  have hf := budget_full (z:=z) hh hd
  unfold proposal at hf
  rw [next_full hh] at hf
  unfold proposal
  split at hf
  · rename_i hu
    have hb := h.unit_scale hi (by decide : 1<2) hu
    have := h.gap hl
    have := h.above hi
    omega
  omega

theorem Test.window {r : Test} (hf : r.fits (a z)) (h : Growth a)
    (hi : 1<i) (hl : i≤z) (hd : d ∣ a i) (hx : ¬r.fits (proposal a i d z)) :
    z < 2*i ∧ a i=a (i-1)+1 ∧ a z-(a i+(z-i))<d := by
  have hh := h.gap (by omega : i-1≤i)
  have he := Nat.lt_of_not_ge (fun h₀ => hx (Test.down hf proposal_pos h₀))
  refine ⟨?_,(proposal_excess (by omega) hd (h.gap hl)).mp he⟩
  exact Nat.lt_of_not_ge fun hu => Nat.not_le_of_gt he (h.half hi hu hd)

end A211384Rounding
#print axioms A211384Rounding.strict_scale
#print axioms A211384Rounding.Growth.scale
#print axioms A211384Rounding.Growth.unit_scale
#print axioms A211384Rounding.Growth.half
#print axioms A211384Rounding.Test.window
