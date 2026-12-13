import A211384ABCPhiWindow

/-!
# A variable increment at p²+p+1

Let D be the increment at the earlier index and write the cofactor
as b with bD+1=tX. For t>1, the two linear forms are now tX−1
and Xj−D(t−1). Their product is D(t−1)V.
-/

namespace A211384Bridge.Phi
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC Filter A211384Composite OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Effective
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 8000

variable {X Y U V Z t b j D A w : ℕ}

theorem split_general (hx : X=Y+1) (hy : 0<Y) (ht : 1<t) (hD : 0<D)
    (hb : D*b+1=t*X) (he : Y*V=(X*Z+D)*b) :
    ∃ j w, 0<j ∧ 0<w ∧ Y*j=(t-1)*(Z+D) ∧
      w+D*(t-1)=X*j ∧ (t-1)*(D*V)=w*(D*b) := by
  have h₀ : 1 ≡ X [MOD Y] := (Nat.modEq_iff_dvd' (by omega)).mpr (by rw [hx];simp)
  have h₁ : t-1 ≡ D*b [MOD Y] := by
    apply Nat.ModEq.add_right_cancel' 1
    rw [Nat.sub_add_cancel (by omega),hb]
    simpa using h₀.mul_left t
  have h₂ : Z+D ≡ X*Z+D [MOD Y] := by simpa using (h₀.mul_right Z).add_right D
  have hd : Y∣(t-1)*(Z+D) := Nat.modEq_zero_iff_dvd.mp ((h₁.mul h₂).trans
    (by rw [mul_assoc,mul_comm b,←he];exact (dvd_mul_of_dvd_right (dvd_mul_right ..) _).modEq_zero_nat))
  have ht₀ : 0<t-1 := by omega
  obtain ⟨j,hj⟩ := hd
  have hj₀ : 0<j := Nat.pos_of_mul_pos_left (show 0<Y*j by rw [←hj];positivity)
  have h₃ : (t-1)*(X*Z+D)+Y*(D*(t-1))=Y*(X*j) := by
    rw [hx] at *
    nlinarith only [hj,congrArg (Y*·) hj]
  have h₄ : Y*(D*(t-1))<Y*(X*j) := by
    have h : 0<(t-1)*(X*Z+D) := by positivity
    omega
  have h₅ : D*(t-1)<X*j := Nat.lt_of_mul_lt_mul_left h₄
  let w := X*j-D*(t-1)
  have hw : w+D*(t-1)=X*j := by unfold w;omega
  have h₆ : (t-1)*(X*Z+D)=Y*w := by rw [←hw,mul_add Y] at h₃;omega
  refine ⟨j,w,hj₀,by omega,hj.symm,hw,?_⟩
  apply Nat.eq_of_mul_eq_mul_left hy
  calc
    _ = D*((t-1)*(Y*V)) := by ring
    _ = D*(Y*w*b) := by rw [he,←mul_assoc (t-1),h₆]
    _ = _ := by ring

theorem size_general (hx : X=Y+1) (hy : 0<Y) (hl : 1000*L 2≤L X)
    (hu : A=X*U) (he : A=(X*Z+D)*b+1) (hz : X≤Z)
    (hb : D*b+1=t*X) (ht : 1<t) (hj : 0<j) (hD : 0<D)
    (hd : 1000*L D≤L X)
    (hj' : Y*j=(t-1)*(Z+D)) (hs : 33*L U≤67*L X) :
    26*L j≤L X ∧ 26*L t≤L X := by
  have hx₀ : 0<X := by omega
  have hz₀ : 0<Z := by omega
  have ht₀ : 0<t := by omega
  have hb₀ : 0<b := Nat.pos_of_mul_pos_left (show 0<D*b by
    have := Nat.le_mul_of_pos_right t hx₀;omega)
  have h₀ : Z*b≤U := by
    apply Nat.le_of_mul_le_mul_left _ hx₀
    rw [←hu,he,←mul_assoc,add_mul];omega
  have h₁ : t*X≤2*D*b := by
    have := Nat.mul_pos hD hb₀
    rw [mul_assoc];omega
  have h₂ : X*(Z*t)≤2*D*U := calc
    _ = Z*(t*X) := by ring
    _ ≤ Z*(2*D*b) := Nat.mul_le_mul_left Z h₁
    _ = 2*D*(Z*b) := by ring
    _ ≤ 2*D*U := Nat.mul_le_mul_left _ h₀
  have h₃ := lmono (Nat.mul_pos hx₀ (Nat.mul_pos hz₀ ht₀)) h₂
  have hu₀ : 0<U := Nat.pos_of_mul_pos_left (show 0<X*U by omega)
  rw [lmul hx₀ (Nat.mul_pos hz₀ ht₀),lmul hz₀ ht₀,lmul (Nat.mul_pos (by decide) hD) hu₀,
    lmul (by decide) hD] at h₃
  have h₄ := lmono hx₀ hz
  have h₅ := lpos (show 1<X by omega)
  have h₆ : D≤Z := by
    by_contra! h
    linarith only [h₄,h₅,hd,lmono hz₀ h.le]
  have h₇ : X*j≤2*(2*(Z*t)) := calc
    _ ≤ 2*Y*j := Nat.mul_le_mul_right _ (by omega)
    _ = 2*((t-1)*(Z+D)) := by rw [mul_assoc,hj']
    _ ≤ 2*(t*(2*Z)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (by omega))
    _ = _ := by ring
  have h₈ := lmono (Nat.mul_pos hx₀ hj) h₇
  rw [lmul hx₀ hj,lmul (by decide) (Nat.mul_pos (by decide) (Nat.mul_pos hz₀ ht₀)),
    lmul (by decide) (Nat.mul_pos hz₀ ht₀),lmul hz₀ ht₀] at h₈
  constructor <;> linarith only [hl,hs,hd,h₃,h₄,h₅,h₈]

#print axioms size_general
end A211384Bridge.Phi
