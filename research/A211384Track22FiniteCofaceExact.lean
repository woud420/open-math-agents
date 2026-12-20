import A211384Track22CofaceException
import A211384Track22FiniteCofaceCut
import A211384Track22FiniteCornerRisePrivate

/-!
# Comparing the same exceptional factors before and after multiplication
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l e : Finset Nat}

def faceOld (p z : Nat) (l : Finset Nat) := l.lcm (cofaceFree p z)
def faceNext (p q z : Nat) (l : Finset Nat) := l.lcm (cofaceAsk q p z)

theorem face_old_exact (hp : IsPrime p) (hz : 1<z)
    (he : a z=modulus z) (ha : a (p*z)=modulus (p*z)) :
    Q p z=faceOld p z (primeRows z) := by
  have hp' := Nat.zero_lt_of_lt hp.large
  have hz' := Nat.zero_lt_of_lt hz
  apply Nat.dvd_antisymm
  · apply Nat.dvd_of_mul_dvd_mul_right (positive hz')
    rw [quot]
    suffices h : RungCover z p (faceOld p z (primeRows z)*a z) from h.one hp he ha
    intro r w hr hw
    have hw' := Nat.pos_of_mul_pos_left (show 0<r*w by omega)
    have hi : CornerIndex z w :=
      ⟨hw',by rw [hw];exact lt_index hr.large hw',by rw [hw];exact Nat.dvd_mul_left ..⟩
    apply (residual_spec (positive (Nat.mul_pos hp' hw'))).mp
    exact Finset.dvd_lcm (f:=cofaceFree p z)
      ((prime_rows_iff hz').mpr (prime_cut_of_eq hr hw hi))
  apply Finset.lcm_dvd
  intro w hw
  exact coface_free_dvd hp' hz' ((prime_rows_iff hz').mp hw).1.2.2

theorem face_new_exact (hp : IsPrime p) (hq : IsPrime q) (hz : 1<z)
    (he : a z=modulus z) (ha : a (p*z)=modulus (p*z)) (hb : a (q*z)=modulus (q*z)) :
    K p (q*z)=faceNext p q z (primeRows z) := coface_pitch_exact hq hp hz he hb ha

theorem face_old_pos (hp : 0<p) (hz : 0<z) (hl : l⊆primeRows z) : 0<faceOld p z l :=
  Nat.pos_of_dvd_of_pos (Finset.lcm_dvd (fun _ hi =>
    coface_free_dvd hp hz ((prime_rows_iff hz).mp (hl hi)).1.2.2)) (q_pos hp hz)

theorem face_new_pos (hp : 1<p) (hq : 0<q) (hz : 0<z) (hl : l⊆primeRows z) :
    0<faceNext p q z l := by
  apply Nat.pos_of_dvd_of_pos _ (pitch_pos hp (Nat.mul_pos hq hz))
  apply Finset.lcm_dvd
  intro w hw
  have hi := ((prime_rows_iff hz).mp (hl hw)).1
  exact coface_ask_dvd hq hp hz hi.1 hi.2.1 hi.2.2

end A211384Rounding
#print axioms A211384Rounding.face_old_exact
#print axioms A211384Rounding.face_new_exact
#print axioms A211384Rounding.face_old_pos
#print axioms A211384Rounding.face_new_pos
