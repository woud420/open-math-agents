import A211384WideArcTop

/-!
# The exact tangent controls every intermediate even term

When the lower terms fill a subinterval of the affine line
Qx+2X=Qy+2=2T, each doubled term is forced by its own index
divisor and the available width. All corresponding deficits in
the upper interval are then perfect squares.
-/

namespace A211384Wide
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384BoxUpper
set_option maxHeartbeats 2200000

theorem large_start {X e Q x y : ℕ} (hx : 6≤X) (he : 4≤e) (hxy : x<y)
    (hl : Q*x+2*X=2*X^e) (hr : Q*y+2=2*X^e) : 4*X^2≤x := by
  have h₀ := Nat.mul_le_mul_left Q (show x+1≤y by omega)
  rw [mul_add,mul_one] at h₀
  have h₁ := Nat.mul_le_mul_right x (show Q≤2*X by omega)
  have h₂ : X^4 ≤ X^e := Nat.pow_le_pow_right (by omega) he
  have h₃ : X^3≤x+1 := by
    apply Nat.le_of_mul_le_mul_left _ (show 0<X by omega)
    rw [←pow_succ',show (3:ℕ)+1=4 by rfl,mul_add,mul_one]
    rw [mul_assoc] at h₁
    omega
  have h₄ := Nat.mul_le_mul_right (X^2) hx
  rw [pow_succ' X 2] at h₃
  have : 0<X^2 := by positivity
  omega

theorem square_deficit {T X Q z w : ℕ} (hz : 4*X^2≤z)
    (hw : z∣w) (hl : 2*T≤Q*z+2*X) (hr : Q*z+2≤2*T)
    (h₀ : w<T^2) (h₁ : T^2≤w+X^2) :
    ∃ E : ℕ, 0<E ∧ E≤X ∧ Q*z+2*E=2*T ∧ w+E^2=T^2 := by
  let D := 2*T-Q*z
  have hd₀ : 2≤D := by unfold D;omega
  have hd₁ : D≤2*X := by unfold D;omega
  have hd₂ : Q*z+D=2*T := by unfold D;omega
  have hd₃ : D^2≤4*X^2 := (Nat.pow_le_pow_left hd₁ 2).trans_eq (by ring)
  have hd₄ : 0<D^2 := by positivity
  have he : D^2+Q*z*(Q*z+2*D)=4*T^2 := by
    nlinarith only [congrArg (·^2) hd₂]
  have hd : z∣Q*z*(Q*z+2*D) := dvd_mul_of_dvd_left (dvd_mul_left ..) _
  have h₂ : 4*w=Q*z*(Q*z+2*D) := unique_multiple (X:=4*X^2) (A:=4*T^2)
    hz (dvd_mul_of_dvd_right hw 4) hd (by omega) (by omega) (by omega) (by omega)
  have h₃ : 4*w+D^2=4*T^2 := by omega
  have h₄ : 2∣D := (Nat.pow_dvd_pow_iff (by decide : 2≠0)).mp
    (by rw [show (2:ℕ)^2=4 by decide];omega)
  obtain ⟨E,hE⟩ := h₄
  refine ⟨E,by omega,by omega,by omega,?_⟩
  rw [hE,mul_pow] at h₃
  norm_num at h₃
  omega


def Arc (p j e Q : ℕ) : Prop :=
  ∀ n : ℕ, p*j≤n → n≤p*j+j →
    ∃ E : ℕ, 0<E ∧ E≤a p ∧ Q*a n+2*E=2*(a p)^e ∧ a (2*n)+E^2=a (p^2)

theorem arc_forced {p j e Q : ℕ}
    (hp : 15≤p) (hj : p-1=2*j) (he : 4≤e)
    (hw : window p=(a p)^2) (ha : a (p^2)=(a p)^(2*e))
    (hl : Q*a (p*j)+2*a p=2*(a p)^e) (hr : Q*a (p*j+j)+2=2*(a p)^e) :
    Arc p j e Q := by
  have hxy := SuperGrowth.increasing (show p*j<p*j+j by omega)
  have hx := large_start ((show 6≤p by omega).trans (SuperGrowth.increasing.id_le _)) he hxy hl hr
  have h₀ : 2*(p*j)=p*(p-1) := by rw [hj];ring
  have h₁ : p^2-1=2*(p*j+j) := by
    rw [show p=2*j+1 by omega,add_sq,one_pow,Nat.add_sub_cancel];ring
  have h₂ : a (p^2)=(a p^e)^2 := by rw [ha,←pow_mul,mul_comm e]
  intro n hn hn'
  have h₃ := SuperGrowth.increasing.monotone hn
  have h₄ := SuperGrowth.increasing.monotone hn'
  have h₅ := Nat.mul_le_mul_left Q h₃
  have h₆ := Nat.mul_le_mul_left Q h₄
  have h₇ := SuperGrowth.increasing.monotone (Nat.mul_le_mul_left 2 hn)
  have h₈ := SuperGrowth.increasing (show 2*n<p^2 by
    have h₉ := Nat.mul_le_mul_left 2 hn'
    have : 0<p^2 := by positivity
    omega)
  rw [h₀] at h₇
  unfold window at hw
  rw [h₂]
  exact square_deficit (hx.trans h₃) (term_dvd (dvd_mul_left ..))
    (by omega) (by omega) (by omega) (by omega)

#print axioms arc_forced
end A211384Wide
