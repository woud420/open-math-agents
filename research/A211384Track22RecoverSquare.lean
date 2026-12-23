import A211384Track22RecoverBefore

/-!
# A positive remainder after clearing the common divisor in the two prime gaps
-/

namespace A211384Rounding.LastFall

variable {n p q z x y i j u v t b d c k l r s w : ℕ}

theorem square_residue (hu : v < u) (hd : 0 < d)
    (hc : c = b*v+d)
    (hh : c ∣ (t+1)*(b*u)*(b*u+1)+3*(b*u)+4) :
    let j := d*u
    c ∣ (max j (2*v)-min j (2*v))^2 + t*j*(j-v) := by
  intro j
  have hj : v < j := hu.trans_le (Nat.le_mul_of_pos_left u hd)
  have hs : (max j (2*v)-min j (2*v))^2+4*(j*v)=j^2+4*v^2 := by
    rcases le_total j (2*v) with he|he
    · rw [max_eq_right he,min_eq_left he]
      have ht := Nat.sub_add_cancel he
      calc
        _ = (2*v-j+j)^2+j^2+4*j*v-2*(2*v-j+j)*j := by
          apply Nat.eq_sub_of_add_eq
          ring
        _ = _ := by
          rw [ht]
          rw [show (2*v)^2+j^2+4*j*v = (j^2+4*v^2)+2*(2*v)*j by ring,
            Nat.add_sub_cancel]
    rw [max_eq_left he,min_eq_right he]
    have ht := Nat.sub_add_cancel he
    have hg : (j-2*v)^2+4*((j-2*v+2*v)*v)=(j-2*v+2*v)^2+4*v^2 := by ring
    rwa [ht] at hg
  have he : ((t+1)*(b*u)*(b*u+1)+3*(b*u)+4)*v^2 + c*((t+1)*d*u^2) =
      ((max j (2*v)-min j (2*v))^2+t*j*(j-v)) +
      c*((t+1)*b*u^2*v+(t+4)*(u*v)) := by
    have hr : t*j*(j-v)+t*j*v=t*j*j := by
      rw [←Nat.mul_add,Nat.sub_add_cancel hj.le]
    apply Nat.add_right_cancel (m:=4*(j*v)+t*j*v)
    rw [show ((max j (2*v)-min j (2*v))^2+t*j*(j-v)) +
          c*((t+1)*b*u^2*v+(t+4)*(u*v)) + (4*(j*v)+t*j*v) =
          ((max j (2*v)-min j (2*v))^2+4*(j*v))+(t*j*(j-v)+t*j*v)+
          c*((t+1)*b*u^2*v+(t+4)*(u*v)) by ac_rfl,hs,hr,hc]
    unfold j
    ring
  have ht := Nat.dvd_add (Nat.dvd_mul_right_of_dvd hh (v^2))
    (Nat.dvd_mul_right c ((t+1)*d*u^2))
  rw [he] at ht
  exact (Nat.dvd_add_left (Nat.dvd_mul_right ..)).mp ht

end A211384Rounding.LastFall

#print axioms A211384Rounding.LastFall.square_residue
