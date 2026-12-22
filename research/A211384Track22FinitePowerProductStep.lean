import A211384Track22FinitePowerProductMultiple

/-!
# Two rows for every common divisor

For n=pz and c dividing both p−1 and z−1, write
L=p(z−1)/c, R=(n−1)/c. If z<L then the whole rise
on (L,R] can be used in the comparison, even when R−L>1.
-/

namespace A211384Rounding.PowerLoss

variable {p z c L R U V J D q w v b e : ℕ}

theorem two_rows (hp : 1 < p) (hz : 1 < z) (hL : c*L=p*(z-1))
    (hR : c*R=p*z-1) (hl : z < L)
    (hu : a (p*z)=a (p*z-1)+1) (hj : a z=a (z-1)+J)
    (hd : a R=a L+D) (hg : 1 < J) :
    TwoSteps (a (z-1)) (a L) J D (Q p z) (Q p (z-1)) (Q c L) (Q c R) := by
  have hc := Nat.pos_of_mul_pos_right (by rw [hL];exact Nat.mul_pos (by omega) (by omega) : 0 < c*L)
  refine ⟨positive (by omega),by rw [←hj];exact strict_index hl,hg,q_pos hc (by omega),
    by rw [quot,quot,hL],by rw [←hj,←hd,quot,quot,hu,hR],?_⟩
  rw [←hj,quot,quot]
  exact strict_index (Nat.mul_lt_mul_of_pos_left (by omega) (by omega))

theorem TwoSteps.det (t : TwoSteps U V J D q w v b) (hd : D ≤ J) :
    v*q < w*b ∧ (w*b-v*q)*U = v*(q*J-(b*D+1)) ∧
      (w*b-v*q)*V = w*(q*J-(b*D+1)) := by
  obtain ⟨e,he,he',h₀,_⟩ := t.difference hd
  have h₁ : v*q*U + v*e = w*b*U := by
    rw [Nat.mul_assoc,← Nat.mul_add,h₀,Nat.mul_left_comm v b,← t.lower]
    ring
  have h₂ : v*q*V + w*e = w*b*V := by
    rw [Nat.mul_right_comm,← t.lower, Nat.mul_right_comm w U q,Nat.mul_assoc,
      ← Nat.mul_add,h₀,Nat.mul_assoc]
  have := Nat.mul_pos t.nonzero he
  have h₃ := Nat.lt_of_mul_lt_mul_right (show v*q*U < w*b*U by omega)
  rw [←he',Nat.add_sub_cancel]
  exact ⟨h₃,by rw [Nat.sub_mul];omega,by rw [Nat.sub_mul];omega⟩

end A211384Rounding.PowerLoss

#print axioms A211384Rounding.PowerLoss.TwoSteps.det
