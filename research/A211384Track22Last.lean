import A211384Track22Budget

/-!
# The largest earlier bound comes from the last unit step
-/
namespace A211384Rounding

variable {a : Nat → Nat} {x y z i j d b c k m p q u v t : Nat}


structure Test where
  left : Nat
  top : Nat
  value : Nat
  gcd : Nat
  xp : Nat
  xq : Nat
  kp : Nat
  kq : Nat

def roundTo (x k : Nat) := x/k*k
def side (x k g b : Nat) := roundTo ((x/(k*b)+1)*k) (Nat.lcm g k)
def Test.fits (r : Test) (b : Nat) :=
  r.left ≤ r.top * (side r.xp r.kp r.gcd b * side r.xq r.kq r.gcd b * r.value)

theorem side_anti (hb : 0<b) (h : b≤c) : side x k d c ≤ side x k d b := by
  by_cases he : k=0
  · simp [he, side, roundTo]
  have h₁ := Nat.mul_pos (by omega : 0<k) hb
  have h₂ : x/(k*c) ≤ x/(k*b) := Nat.div_le_div_left (Nat.mul_le_mul_left k h) h₁
  exact Nat.mul_le_mul_right _ (Nat.div_le_div_right
    (Nat.mul_le_mul_right k (Nat.add_le_add_right h₂ 1)))

variable {r : Test}

theorem Test.down (hf : r.fits c) (hb : 0<b) (h : b≤c) : r.fits b :=
  Nat.le_trans hf (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
    (Nat.mul_le_mul (side_anti hb h) (side_anti hb h))))

theorem proposal_pos : 0 < proposal a i d z := by
  unfold proposal next
  omega

theorem Test.full (hi : a (i-1) < a i) :
    (∃ d, d ∣ a i ∧ ¬r.fits (proposal a i d z)) ↔
      ¬r.fits (proposal a i (a i) z) := by
  constructor
  · rintro ⟨d,hd,hf⟩ hh
    exact hf (Test.down hh proposal_pos (budget_full hi hd))
  exact fun hf => ⟨a i, Nat.dvd_refl _,hf⟩

def unitBound (a : Nat → Nat) (i z : Nat) := 2*a i+(z-i)

theorem Test.at_step (hf : r.fits (a z)) (hi : a (i-1)<a i)
    (hg : a i+(z-i) ≤ a z) :
    (∃ d, d ∣ a i ∧ ¬r.fits (proposal a i d z)) ↔
    a i = a (i-1)+1 ∧ ¬r.fits (unitBound a i z) := by
  rw [Test.full hi, proposal, next_full hi]
  split
  · rename_i he
    exact ⟨fun h => ⟨he,h⟩,fun h => h.2⟩
  rename_i he
  exact ⟨fun h => False.elim (h (Test.down hf (by omega) hg)),fun h => False.elim (he h.1)⟩

theorem unitBound_mono (h : i≤j) (hl : j≤z) (hg : a i+(j-i) ≤ a j) :
    unitBound a i z ≤ unitBound a j z := by
  unfold unitBound
  omega

theorem Test.last (hf : r.fits (a z)) (hi : a (i-1)<a i)
    (hg : a i+(z-i) ≤ a z) (h : i≤j) (hl : j≤z)
    (hu : a j = a (j-1)+1) (hw : a i+(j-i) ≤ a j)
    (he : ∃ d, d ∣ a i ∧ ¬r.fits (proposal a i d z)) :
    ¬r.fits (proposal a j (a j) z) := by
  have h₁ := ((Test.at_step hf hi hg).mp he).2
  rw [proposal, next_full (show a (j-1)<a j by omega),if_pos hu]
  intro hh
  apply h₁
  exact Test.down (c := unitBound a j z) hh (by unfold unitBound;omega) (unitBound_mono h hl hw)

end A211384Rounding
#print axioms A211384Rounding.side_anti
#print axioms A211384Rounding.Test.full
#print axioms A211384Rounding.Test.at_step
#print axioms A211384Rounding.Test.last
