import A211384Track22FiniteGreedyOriginBlocSource

/-!
# A private contribution must appear in a different lifted quotient or in the top quotient
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : Finset Nat}

def originOther (p q z : Nat) (l : Finset Nat) (i : Nat) :=
  Nat.lcm (Q q z) ((l.erase i).lcm (fun j=>Q q (p*j)))

theorem origin_other_pos (hp : 0<p) (hq : 0<q) (hz : 0<z)
    (hl : l⊆primeRows z) (i : Nat) : 0<originOther p q z l i := by
  apply Nat.lcm_pos (q_pos hq hz)
  apply Nat.pos_of_ne_zero
  rw [Finset.lcm_ne_zero_iff]
  exact fun j hj=>(q_pos hq (Nat.mul_pos hp
    ((prime_rows_iff hz).mp (hl (Finset.mem_erase.mp hj).2)).1.1)).ne'

theorem origin_other_cover (hp : 0<p) (hq : 0<q) (hz : 0<z)
    (hl : l⊆primeRows z) (i : Nat) :
    faceNext p q z (l.erase i)*a (q*z) ∣ originOther p q z l i *
      (faceOld p z (l.erase i)*a z) := by
  let x := faceOld p z (l.erase i)
  have hv : a (q*z)∣originOther p q z l i*(x*a z) := by
    rw [←quot q z,←Nat.mul_assoc]
    exact Nat.mul_dvd_mul_right (Nat.dvd_mul_right_of_dvd (Nat.dvd_lcm_left ..) _) _
  obtain ⟨u,hu⟩ := hv
  rw [show originOther p q z l i*(faceOld p z (l.erase i)*a z)=_ from hu,Nat.mul_comm (a (q*z))]
  apply Nat.mul_dvd_mul_right
  apply Finset.lcm_dvd
  intro j hj
  have hj' := ((prime_rows_iff hz).mp (hl (Finset.mem_erase.mp hj).2)).1
  apply (coface_ask_spec hq hp hz hj'.1 hj'.2.2).mpr
  rw [Nat.mul_comm u,←hu,Nat.mul_assoc q p,←quot q (p*j)]
  exact Nat.mul_dvd_mul (Nat.dvd_trans (Finset.dvd_lcm (f:=fun j=>Q q (p*j)) hj)
    (Nat.dvd_lcm_right ..)) ((residual_spec (positive (Nat.mul_pos hp hj'.1))).mp
      (Finset.dvd_lcm (f:=cofaceFree p z) hj))

theorem origin_tag_route (hp : 0<p) (hq : 0<q) (hz : 0<z)
    (hl : l⊆primeRows z) (hi : i∈l) :
    originRowTag p q z l i ∣ residual (originOther p q z l i) (Q q (p*i)) := by
  have hi' := ((prime_rows_iff hz).mp (hl hi)).1
  have ht := positive (Nat.mul_pos hp hi'.1)
  have hv : 0<cofaceAsk q p z i := Nat.pos_of_dvd_of_pos (Finset.dvd_lcm hi)
    (by
      apply Nat.pos_of_ne_zero
      rw [Finset.lcm_ne_zero_iff]
      intro j hj
      have hh := ((prime_rows_iff hz).mp (hl hj)).1
      rw [←hh.complement.2.2,coface_ask_eq hq hp (Nat.zero_lt_of_lt hh.complement.1) hh.1]
      exact (Nat.pos_of_dvd_of_pos (residual_dvd ..)
        (q_pos hp (Nat.mul_pos hq hh.1))).ne')
  have hw := origin_other_cover hp hq hz hl i
  have hx := origin_other_pos hp hq hz hl i
  rw [originRowTag,origin_tag_eq (coface_free_pos hp hi'.1),cofaceFree,←residual_cancel ht,
    residual_spec ht]
  apply Nat.dvd_of_mul_dvd_mul_left (q_pos hq (Nat.mul_pos hp hi'.1))
  rw [quot,←Nat.mul_assoc q p]
  apply Nat.dvd_trans ((coface_ask_spec hq hp hz hi'.1 hi'.2.2).mp
    ((residual_spec (v:=faceNext p q z (l.erase i)) hv).mp (Nat.dvd_refl _)))
  rw [Nat.mul_assoc]
  apply Nat.dvd_trans (Nat.mul_dvd_mul_left _ hw)
  have h₁ := (residual_spec (v:=Q q (p*i)) hx).mp (Nat.dvd_refl _)
  apply Nat.dvd_trans (Nat.mul_dvd_mul_left _ (Nat.mul_dvd_mul_right h₁ _))
  unfold originRear originDelta faceOld faceNext
  apply dvd_of_eq
  ac_rfl

end A211384Rounding
#print axioms A211384Rounding.origin_tag_route
