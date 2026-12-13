import A211384BridgePowerHalf

/-!
# The residual equation when the upper term is an exact sixth power

If XH+1=(H+1)x⁶, stripping off the sixth power leaves the residual
factor on the lower side. Any part of x missing from the product
of new primes must itself occur to the sixth power in R.
-/

namespace A211384Bridge
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC Filter
set_option maxHeartbeats 2200000

namespace Covered
variable {p H G P R D x : ℕ}

theorem split (h : Covered p H G P R D) (hp : p.Prime) (hp₀ : 3≤p) :
    (a (p-1)*H+1)*(a p*H+1)=G*P^6*R ∧ G ∣ (a (p-1)*H+1)*(H+1) := by
  let U := a (p-1)*H+1
  let V := a p*H+1
  have h₀ : U*V=G*P^6*R := by
    apply Nat.eq_of_mul_eq_mul_left h.hs
    rw [←h.product,h.ha,h.hb]
    unfold U V
    ring
  have h₁ : G ∣ U*V := by rw [h₀];exact dvd_mul_of_dvd_left (dvd_mul_right ..) _
  have h₂ : G ∣ U*a (p-1) := by
    apply (Nat.dvd_add_right (dvd_mul_of_dvd_left h.hG (U*H))).mp
    rw [show a p*a (p-1)*(U*H)+U*a (p-1)=U*V*a (p-1) by unfold V;ring]
    exact dvd_mul_of_dvd_left h₁ _
  refine ⟨h₀,?_⟩
  apply (Nat.dvd_add_right (dvd_mul_of_dvd_left h₂ H)).mp
  rw [show U*a (p-1)*H+(a (p-1)*H+1)*(H+1)=U*V by
    unfold U V;rw [OMA.A211384.prime_increment p hp₀ hp];ring]
  exact h₁

theorem power_split (h : Covered p H G P R D) (hp : p.Prime) (hp₀ : 3≤p)
    (hv : a p*H+1=(H+1)*x^6) :
    ∃ f u c w : ℕ, 0<f ∧ 0<u ∧ 0<c ∧ 0<w ∧
      x=f*u ∧ P=f*c ∧ R=u^6*w ∧ u.Coprime c ∧
      D*(a (p-1)*H+1)=(H-1)*w*c^6 ∧
      (∀ t : ℕ, w*D≠t^2) ∧ (∀ t : ℕ, w^2*D≠t^3) := by
  have hx : 0<x := Nat.pos_of_ne_zero fun e => by simp [e] at hv
  obtain ⟨h₀,h₁⟩ := h.split hp hp₀
  obtain ⟨b,hb⟩ := h₁
  have hg := Nat.pos_of_dvd_of_pos h.hG h.hs
  have h₂ : b*x^6=P^6*R := by
    apply Nat.eq_of_mul_eq_mul_left hg
    rw [←mul_assoc,←hb,mul_assoc,←hv,h₀,mul_assoc]
  let f := x.gcd P
  let u := x/f
  let c := P/f
  have hf : 0<f := Nat.gcd_pos_of_pos_left _ hx
  have hu : 0<u := Nat.div_pos (Nat.le_of_dvd hx (Nat.gcd_dvd_left ..)) hf
  have hc : 0<c := Nat.div_pos (Nat.le_of_dvd h.hp (Nat.gcd_dvd_right ..)) hf
  have he : f*u=x := Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)
  have he' : f*c=P := Nat.mul_div_cancel' (Nat.gcd_dvd_right ..)
  have huc : u.Coprime c := Nat.coprime_div_gcd_div_gcd hf
  have h₃ : u^6*b=c^6*R := by
    apply Nat.eq_of_mul_eq_mul_left (pow_pos hf 6)
    rw [←mul_assoc,←mul_assoc,←mul_pow,←mul_pow,he,he',←h₂,mul_comm]
  have h₄ : u^6 ∣ R := ((huc.pow_left 6).pow_right 6).dvd_of_dvd_mul_left
    (show u^6 ∣ c^6*R by rw [←h₃];exact dvd_mul_right ..)
  obtain ⟨w,hw⟩ := h₄
  have hw₀ := Nat.pos_of_mul_pos_left (show 0<u^6*w by rw [←hw];exact h.hr)
  have h₅ : b=w*c^6 := by
    apply Nat.eq_of_mul_eq_mul_left (pow_pos hu 6)
    rw [h₃,hw];ring
  have h₆ : D*(a (p-1)*H+1)=(H-1)*w*c^6 := by
    apply Nat.eq_of_mul_eq_mul_right (show 0<H+1 from Nat.succ_pos H)
    rw [mul_assoc D,hb,h₅,show D*(G*(w*c^6))=G*D*w*c^6 by ring,←h.shared,
      show H^2-1=(H-1)*(H+1) by simpa [mul_comm] using Nat.pow_two_sub_pow_two H 1]
    ring
  have h₇ : (w*D)^10<H := by
    have h₇ : w≤R := by rw [hw];exact Nat.le_mul_of_pos_left _ (pow_pos hu 6)
    exact ((Nat.pow_le_pow_left (Nat.mul_le_mul_right D h₇) 10).trans
      (Nat.pow_le_pow_right (Nat.mul_pos h.hr h.hd) (by decide : 10≤100))).trans_lt h.small
  refine ⟨f,u,c,w,hf,hu,hc,hw₀,he.symm,he'.symm,hw,huc,h₆,?_⟩
  exact A211384Sixth.obstruction (F:=x) (OMA.A211384.prime_increment p hp₀ hp)
    h.big h.lt h.gt hw₀ h.hd h.hd (Nat.le_mul_of_pos_left _ hw₀) h₇ h₆ (by rw [hv];ring)

theorem fresh_split (h : Covered p H G P R D) (hp : p.Prime) (hp₀ : 3≤p)
    (hv : a p*H+1=(H+1)*x^6) (hd : x ∣ P) :
    ∃ c : ℕ, 0<c ∧ P=x*c ∧ D*(a (p-1)*H+1)=(H-1)*R*c^6 ∧
      (∀ t : ℕ, R*D≠t^2) ∧ (∀ t : ℕ, R^2*D≠t^3) := by
  obtain ⟨f,u,c,w,hf,_,hc,_,he,he',hw,huc,h₁,h₂⟩ := h.power_split hp hp₀ hv
  rw [he,he'] at hd
  have hu := Nat.dvd_of_mul_dvd_mul_left hf hd
  have hu' : u=1 := Nat.dvd_one.mp (huc.dvd_of_dvd_mul_left
    (show u ∣ c*1 by rwa [mul_one]))
  rw [hu',mul_one] at he
  rw [hu',one_pow,one_mul] at hw
  exact ⟨c,hc,by rw [he,he'],by rw [hw];exact h₁,by rw [hw];exact h₂⟩

end Covered

theorem cube_fresh_half :
    ∀ᶠ p : ℕ in atTop, p.Prime → a (p^2)=a (p^2-1)+1 →
      ∀ q r : ℕ, q.Prime → p+1=2*q → r.Prime → a q=r^3 →
        let E := a q
        let K := a (p-1)/a (q-1)
        large_five p ∨ ∃ H G P R D : ℕ, Covered p H G P R D ∧
          ¬r ∣ a p*a (p-1) ∧ ¬r ∣ H^2-1 ∧ ¬r ∣ R*D ∧
          (a (p^2-1)).factorization r=6 ∧ (a p*H+1).factorization r=6 ∧
          (E^20<(a p)^9 ∨
            ∃ m c : ℕ, 0 < m ∧ E+1=m*H ∧ K=m*(H+1) ∧ K=E+m+1 ∧
              E^2≤a p ∧ a p*H+1=(H+1)*E^2 ∧ 48*L H<100*L m ∧ 100*L m<51*L H ∧
              a (p+1)=K*E ∧ 3 ∣ K ∧ 0<c ∧ P=r*c ∧ D*(a (p-1)*H+1)=(H-1)*R*c^6 ∧
              (∀ t : ℕ, R*D≠t^2) ∧ (∀ t : ℕ, R^2*D≠t^3)) := by
  filter_upwards [covered,eventually_ge_atTop 5] with p ha hp₀ hp hu q r hq hpq hr her E K
  rcases ha hp hu with h|⟨H,G,P,R,D,h⟩
  · exact .inl h
  obtain ⟨_,h₀,hp',_,h₁,h₂,h₃,h₄⟩ := h.half_fresh hp hq (by omega) hpq hr (by decide) her
  refine .inr ⟨H,G,P,R,D,h,h₀,h₂,h₁,h₃,h₄,?_⟩
  obtain ⟨_,_,_,_,_,z⟩ := h.twist
  have h₅ := (UpperPower.shared h.toEarly hp hq (by omega) hpq hr her h.hb h.high z).resolve_left
    (fun he => h₀ (dvd_mul_of_dvd_right he.1 _))
  rcases UpperPower.pattern h.toEarly hp hq (by omega) hpq h.hb h.high z h₅ with
    he|⟨m,hm,hmH,hK,hK',hs,hv,h₆,h₇,h₈,h₉⟩
  · exact .inl he
  have hv' : a p*H+1=(H+1)*r^6 := by rw [hv,her,←pow_mul]
  obtain ⟨c,hc,hP,hU,h₁₀⟩ := h.fresh_split hp (by omega) hv' hp'
  exact .inr ⟨m,c,hm,hmH,hK,hK',hs,hv,h₆,h₇,h₈,h₉,hc,hP,hU,h₁₀⟩

#print axioms cube_fresh_half

end A211384Bridge
