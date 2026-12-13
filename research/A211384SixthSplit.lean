import Mathlib

/-!
# Splitting the common divisor and the sixth powers

Coprimality splits G into a factor of H−1 dividing U, and a factor
of H+1 dividing V. Removing these leaves coprime factors of P⁶R.
Splitting P similarly gives the two individual sixth powers.
-/

namespace A211384Sixth
set_option maxHeartbeats 1700000

private theorem power_split {u v P R : ℕ} (hc : u.Coprime v)
    (hpos : 0 < u*v) (huv : u*v = P^6*R) :
    ∃ C F r s : ℕ, C*F=P ∧ r*s=R ∧ u=C^6*r ∧ v=F^6*s := by
  have hP : P ∣ u*v := by
    rw [huv]
    exact dvd_mul_of_dvd_left (dvd_pow_self P (by decide : 6≠0)) _
  let C := P.gcd u
  let F := P.gcd v
  have hC : C ∣ u := Nat.gcd_dvd_right ..
  have hF : F ∣ v := Nat.gcd_dvd_right ..
  have hCF : C*F=P := (Nat.gcd_mul_gcd_eq_iff_dvd_mul_of_coprime hc).mpr hP
  have hc₁ : C^6 ∣ u := by
    apply ((hc.of_dvd_left hC).pow_left 6).dvd_of_dvd_mul_right
    rw [huv,← hCF,mul_pow]
    exact dvd_mul_of_dvd_left (dvd_mul_right ..) _
  have hc₂ : F^6 ∣ v := by
    apply ((hc.symm.of_dvd_left hF).pow_left 6).dvd_of_dvd_mul_left
    rw [huv,← hCF,mul_pow]
    exact dvd_mul_of_dvd_left (dvd_mul_left ..) _
  obtain ⟨r,hr⟩ := hc₁
  obtain ⟨s,hs⟩ := hc₂
  refine ⟨C,F,r,s,hCF,?_,hr,hs⟩
  have hp : 0<P^6 := Nat.pos_of_mul_pos_right (show 0 < P^6*R by rwa [← huv])
  apply Nat.eq_of_mul_eq_mul_left hp
  rw [←huv,hr,hs,←hCF]
  ring

private theorem shared_split {X Y H G : ℕ} (hx : X = Y+1)
    (hg : G ∣ X*Y) (hd : G ∣ (Y*H+1)*(X*H+1)) :
    ∃ g f : ℕ, g*f = G ∧ g ∣ Y*H+1 ∧ f ∣ X*H+1 ∧
      g ∣ H-1 ∧ f ∣ H+1 ∧ Nat.Coprime (Y*H+1) (X*H+1) := by
  let U := Y*H+1
  let V := X*H+1
  have hU : U = Y*H+1 := rfl
  have hV : V = X*H+1 := rfl
  have hc : Nat.Coprime U V := by
    rw [hV,hx,add_mul,one_mul,add_right_comm,← hU,Nat.coprime_self_add_right]
    rw [hU,Nat.coprime_mul_right_add_left]
    exact Nat.coprime_one_left _
  let g := G.gcd U
  let f := G.gcd V
  have hgf : g*f = G := (Nat.gcd_mul_gcd_eq_iff_dvd_mul_of_coprime hc).mpr hd
  have hgu : g ∣ U := Nat.gcd_dvd_right ..
  have hfv : f ∣ V := Nat.gcd_dvd_right ..
  have hg₀ : g ∣ X*Y := (Nat.gcd_dvd_left G U).trans hg
  have hf₀ : f ∣ X*Y := (Nat.gcd_dvd_left G V).trans hg
  have hc₁ : U.Coprime Y := by
    rw [hU,mul_comm Y,Nat.coprime_mul_right_add_left]
    exact Nat.coprime_one_left _
  have hc₂ : V.Coprime X := by
    rw [hV,mul_comm X,Nat.coprime_mul_right_add_left]
    exact Nat.coprime_one_left _
  have hgX := (hc₁.of_dvd_left hgu).dvd_of_dvd_mul_right hg₀
  have hfY := (hc₂.of_dvd_left hfv).dvd_of_dvd_mul_left hf₀
  refine ⟨g,f,hgf,hgu,hfv,?_,?_,hc⟩
  · have hsub := Nat.dvd_sub (dvd_mul_of_dvd_left hgX H) hgu
    rw [hx,add_mul,one_mul,hU,Nat.add_sub_add_left] at hsub
    exact hsub
  rw [hV,hx,add_mul,one_mul,add_assoc] at hfv
  exact (Nat.dvd_add_right (dvd_mul_of_dvd_left hfY H)).mp hfv

theorem split {X Y H G P R D : ℕ} (hx : X = Y+1) (hh : 1 < H)
    (hg : G ∣ X*Y)
    (huv : (Y*H+1)*(X*H+1) = G*P^6*R) (hd : H^2-1 = G*D) :
    ∃ A B C F : ℕ, 0<A ∧ 0<B ∧ 0<C ∧ 0<F ∧ A*B=R*D ∧ C*F=P ∧
      D*(Y*H+1)=(H-1)*A*C^6 ∧ D*(X*H+1)=(H+1)*B*F^6 := by
  have hgp : 0<G := Nat.pos_of_mul_pos_right (show 0<G*D by
    rw [← hd]
    exact Nat.sub_pos_of_lt (one_lt_pow₀ hh (by decide)))
  have hg₀ : G ∣ (Y*H+1)*(X*H+1) := by
    rw [huv,mul_assoc]
    exact dvd_mul_right ..
  obtain ⟨g,f,hgf,⟨u,hu⟩,⟨v,hv⟩,⟨a,ha⟩,⟨b,hb⟩,hc⟩ := shared_split hx hg hg₀
  have hc₀ : u.Coprime v :=
    (hc.of_dvd_left (show u ∣ Y*H+1 by rw [hu]; exact dvd_mul_left ..)).of_dvd_right
    (by rw [hv]; exact dvd_mul_left ..)
  have hu₀ : 0<u := Nat.pos_of_mul_pos_left (show 0<g*u by rw [←hu];omega)
  have hv₀ : 0<v := Nat.pos_of_mul_pos_left (show 0<f*v by rw [←hv];omega)
  have hr : u*v = P^6*R := by
    apply Nat.eq_of_mul_eq_mul_left hgp
    rw [←mul_assoc G (P^6),← huv,hu,hv,←hgf]
    ring
  obtain ⟨C,F,r,s,hCF,hrs,hur,hvs⟩ := power_split hc₀ (Nat.mul_pos hu₀ hv₀) hr
  have hD : a*b=D := by
    apply Nat.eq_of_mul_eq_mul_left hgp
    have hdiff : (H-1)*(H+1)=H^2-1 := by
      rw [Nat.sub_mul,one_mul,mul_add,mul_one,←sq]
      omega
    rw [←hd,←hdiff,ha,hb,←hgf]
    ring
  have ha₀ := Nat.pos_of_mul_pos_left (show 0<g*a by omega)
  have hb₀ := Nat.pos_of_mul_pos_left (show 0<f*b by omega)
  rw [hur] at hu₀
  rw [hvs] at hv₀
  have hr₀ := Nat.pos_of_mul_pos_left hu₀
  have hs₀ := Nat.pos_of_mul_pos_left hv₀
  have hC : 0<C := by
    by_contra! h
    rw [show C=0 by omega] at hu₀
    simp at hu₀
  have hF : 0<F := by
    by_contra! h
    rw [show F=0 by omega] at hv₀
    simp at hv₀
  refine ⟨b*r,a*s,C,F,Nat.mul_pos hb₀ hr₀,Nat.mul_pos ha₀ hs₀,hC,hF,?_,hCF,?_,?_⟩
  · rw [←hrs,←hD]
    ring
  · rw [hu,ha,←hD,hur]
    ring
  rw [hv,hb,←hD,hvs]
  ring

end A211384Sixth
