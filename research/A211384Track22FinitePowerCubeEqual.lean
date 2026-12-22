import A211384Track22FinitePowerCubeGrowth

/-!
# Two overlapping multiples of p(p−1)

If a(p³)=Xa(p²) and a(p²)=X^(m+1), then a(p(p−1))=X(X−1)v
where v divides X^m. On the other hand at p³−p we have
a(p³−p)=Xu(X^m−1) for some u≤X, so v divides u.
This does not require a unit step at p³.
-/

namespace A211384Rounding.PowerLoss

variable {p X m k b D h Z u : ℕ}

theorem cube_left (hp : p.Prime) (hp₃ : 3 ≤ p)
    (ha : a (p^2) = a p^(m+1)) (ht : a (p^3) = a p^(m+2)) :
    ∃ v, 0 < v ∧ a (p*(p-1)) = a p*(a p-1)*v ∧ v ∣ a p^m := by
  have h₁ := prime_step (prime_iff.mpr hp) hp₃
  have hx := hp.one_lt.trans (above hp.one_lt)
  have h₂ : a (p-1) = a p-1 := by omega
  have hl := prev_exact hp hp₃ (Nat.pow_pos (n:=2) hp.pos)
    (by rw [ha,h₂];exact (cop_prev hx).pow_left _)
    (by rw [←pow_succ',ht,ha,pow_succ' (a p) (m+1)])
  have hd := divides (Nat.mul_dvd_mul (dvd_pow_self p (by decide : 2 ≠ 0))
    (Nat.dvd_refl (p-1)))
  rw [Nat.mul_comm (p^2),hl,ha,h₂] at hd
  have h₃ := divides (Nat.dvd_mul_left (p-1) p)
  rw [h₂] at h₃
  obtain ⟨v,hv⟩ := (cop_prev hx).mul_dvd_of_dvd_of_dvd
    (divides (Nat.dvd_mul_right p (p-1))) h₃
  have hv₀ := positive (Nat.mul_pos hp.pos (by omega : 0 < p-1))
  rw [hv] at hd hv₀
  rw [pow_succ' (a p),←Nat.mul_assoc,Nat.mul_comm (a p-1) (a p)] at hd
  exact ⟨v,Nat.pos_of_mul_pos_left hv₀,hv,(Nat.mul_dvd_mul_iff_left
    (Nat.mul_pos (positive hp.pos) (by omega))).mp hd⟩

theorem cube_right {v : ℕ} (hp : 1 < p)
    (hv : a (p*(p-1)) = a p*(a p-1)*v) (hd : v ∣ a p^m)
    (hr : a (p^3-p) = a p*(u*(a p^m-1))) :
    v ∣ u := by
  have hh : p*(p-1) ∣ p^3-p := by
    refine ⟨p+1,?_⟩
    rw [Nat.mul_assoc,Nat.mul_comm (p-1),← Nat.pow_two_sub_pow_two,one_pow,
      Nat.mul_sub,Nat.mul_one,←pow_succ']
  have h₁ := divides hh
  rw [hv,hr,Nat.mul_assoc] at h₁
  have h₂ := Nat.dvd_trans (Nat.dvd_mul_left v (a p-1))
    ((Nat.mul_dvd_mul_iff_left (positive (by omega : 0 < p))).mp h₁)
  have h₃ := hp.trans (above hp)
  by_cases hm : m = 0
  · rw [hm,pow_zero] at hd
    exact hd.trans (Nat.one_dvd u)
  exact ((cop_prev (one_lt_pow₀ h₃ hm)).of_dvd_left hd).dvd_of_dvd_mul_right h₂

end A211384Rounding.PowerLoss

#print axioms A211384Rounding.PowerLoss.cube_left
#print axioms A211384Rounding.PowerLoss.cube_right
