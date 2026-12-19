import A211384Track22Grid

/-!
# A sufficient condition for failure using the two interior intervals
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}


def interior (p z : Nat) := a (p*z-1)-a (p*(z-1))

/-- The gap to the next grid point after subtracting the pitch. -/
def margin (p z g : Nat) := afterGrid (Q p (z-1)) (span p z g)-K p z

def room (p z g w : Nat) :=
  interior p z + Q p (z-1)*a (z-1) < margin p z g*(a (z-1)+w)

theorem room_iff (hp : 1<p) (_hz : 3≤z) :
    room p z d w ↔ a (p*z-1)<cutoff p z d (Q p (z-1)) (a (z-1)+w) := by
  have he : p*(z-1)≤p*z-1 := by
    rw [Nat.mul_sub,Nat.mul_one]
    omega
  rw [room,interior,quot,Nat.sub_add_cancel (term_mono he)]
  exact Iff.rfl

theorem Crossing.fail_at (h : Crossing p q z)
    (h₁ : room p z (G p q z) w)
    (h₂ : room q z (G p q z) w)
    (h₃ : T p q z*(a z-a (z-1))≤(G p q z-T p q z)*a (z-1))
    (hb : a (z-1)+w≤proposal a i d z) :
    ¬(test p q z).fits (proposal a i d z) := by
  have hz := h.hz
  have ha := positive (by omega : 0<z-1)
  have hl := term_mono (by omega : z-1≤z)
  have ht : T p q z<G p q z := Nat.lt_of_le_of_lt
    (Nat.div_mul_le_self _ _) (by have := h.gpos;omega : G p q z-1<G p q z)
  have he := Nat.mul_le_mul_right (a (z-1)) (Nat.le_of_lt ht)
  rw [Nat.mul_sub,Nat.sub_mul] at h₃
  intro hf
  exact h.before_exclude (by omega) ((room_iff h.hp hz).mp h₁)
    ((room_iff h.hq hz).mp h₂) (by omega) (Test.down hf (by omega) hb)

theorem Crossing.base_failure (h : Crossing p q z)
    (h₁ : room p z (G p q z) 2)
    (h₂ : room q z (G p q z) 2)
    (h₃ : T p q z*modulus z≤(G p q z-T p q z)*a (z-1)) :
    ∀ d, 0<d → ¬(test p q z).fits (proposal a z d z) := by
  intro d hd
  apply h.fail_at h₁ h₂
  · exact Nat.le_trans (Nat.mul_le_mul_left _ (by have := step_le h.hz;omega)) h₃
  have hm : (a (z-1)+1)%d<d := Nat.mod_lt _ hd
  unfold proposal next
  omega

end A211384Rounding
#print axioms A211384Rounding.room_iff
#print axioms A211384Rounding.Crossing.fail_at
#print axioms A211384Rounding.Crossing.base_failure
