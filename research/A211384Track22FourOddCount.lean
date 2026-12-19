import A211384Track22FourOddPack

/-!
# A saving of one doubling per 304 powers of two
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s l : Nat}

set_option exponentiation.threshold 1024

def foWidth := 2^332+1

theorem fo_range (_hm : 1<m) (hl : m≤16)
    (hr : 2^304≤m^j) (hp : 2^(304*k+28)≤p) (hu : p≤2^(304*k+332)) :
    ∃ l, l≤j*k ∧ p≤foWidth*m^l ∧ 400000*m^l≤p := by
  have hi := Nat.pow_le_pow_left hr k
  rw [←Nat.pow_mul,←Nat.pow_mul] at hi
  obtain ⟨l,hx,hh⟩ := least_of_exists (P:=fun i => 2^(304*k)≤m^i) ⟨_,hi⟩
  have ha := Nat.le_of_not_lt (fun he => hh (j*k) he hi)
  refine ⟨l,ha,?_,?_⟩
  · apply Nat.le_trans hu
    rw [Nat.add_comm, Nat.pow_add]
    exact Nat.mul_le_mul (Nat.le_succ _) hx
  have he : m^l≤16*2^(304*k) := by
    cases l with
    | zero =>
      have := Nat.pow_pos (by decide : 0<2) (n:=304*k)
      rw [Nat.pow_zero];omega
    | succ l =>
      have hv : m^l≤2^(304*k) := Nat.le_of_not_lt fun he =>
        hh l (by omega) (Nat.le_of_lt he)
      rw [Nat.pow_succ']
      exact Nat.mul_le_mul hl hv
  apply Nat.le_trans _ hp
  rw [Nat.add_comm,Nat.pow_add,show 2^28=268435456 by decide]
  omega

theorem fo_endpoint (hr : 1<r) (hm : 1<m) (hl : m≤16)
    (hj : 2^304≤m^j) (hp : 2^(304*k+28)≤p) (hu : p≤2^(304*k+332))
    (ht : p*r≤t) (hb : 0<b)
    (hf : ∀ d, 1<d → 400000*d≤p*r → Q m d≤b) :
    ∃ u, 1<u ∧ u≤t ∧ Q p r≤Q foWidth u*b^(j*k) := by
  obtain ⟨l,he,h₁,h₂⟩ := fo_range hm hl hj hp hu
  have hi := Nat.le_mul_of_pos_left r (Nat.pow_pos (by omega : 0<m) (n:=l))
  have hv := Nat.mul_le_mul_right r (by omega : m^l≤p)
  exact ⟨m^l*r,by omega,by omega,Nat.le_trans (fo_transfer hr hm h₁ h₂ hf)
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hb he))⟩

end A211384Rounding
#print axioms A211384Rounding.fo_range
#print axioms A211384Rounding.fo_endpoint
