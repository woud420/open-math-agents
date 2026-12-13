import A211384BridgeNonexactBound

/-!
# Two remainders in the upper square case

When V=XH+1, DV=(H+1)nE², and E−1 divides X−1, set
w=(H+1)(n−D)/(E−1). Reduction modulo H and H−1 produces
the two positive integers z and b used in the discriminant test.
-/

namespace A211384Bridge.UpperRemainder
set_option maxHeartbeats 2200000

variable {X H E F K D n w z b : ℕ}

theorem first (he : E=F+1) (hx : X=K*F+1)
    (hv : D*(X*H+1)=(H+1)*n*E^2) :
    F ∣ (H+1)*n-(H+1)*D ∧ F ∣ (H+1)*D-(H+1)*n := by
  have h₁ : E ≡ 1 [MOD F] := by rw [he];simp
  have h₂ : X ≡ 1 [MOD F] := by rw [hx];simp
  have h₃ := ((h₂.mul_right H).add_right 1).mul_left D
  rw [hv,one_mul,mul_comm D] at h₃
  have h₄ := ((h₁.pow 2).mul_left ((H+1)*n)).symm.trans h₃
  rw [one_pow,mul_one] at h₄
  exact ⟨h₄.symm.dvd',h₄.dvd'⟩

theorem second (he : E=F+1) (hf : 0<F) (hx : X=K*F+1) (hn : D<n)
    (hv : D*(X*H+1)=(H+1)*n*E^2) (hw : w*F=(H+1)*(n-D)) :
    ∃ z : ℕ, 0<z ∧ (n+w)^2=n*D+z*H := by
  have h₀ : w*F+(H+1)*D=(H+1)*n := by
    rw [hw,←mul_add,Nat.sub_add_cancel hn.le]
  have h₁ : D*K*H=(H+1)*n*(E+1)+w := by
    apply Nat.eq_of_mul_eq_mul_right hf
    rw [hx,he] at hv
    rw [he]
    linarith only [h₀,hv]
  have h₂ : (n+w)^2 ≡ n*D [MOD H] := by
    have h₃ := congrArg (fun x : ℕ => (x : ZMod H)) h₀
    have h₄ := congrArg (fun x : ℕ => (x : ZMod H)) h₁
    rw [he] at h₄
    apply (ZMod.natCast_eq_natCast_iff ..).mp
    push_cast at *
    simp only [ZMod.natCast_self,mul_zero,zero_add,one_mul] at h₃ h₄
    linear_combination -(w:ZMod H)*h₄ - ↑n*h₃
  have h₃ : n*D<(n+w)^2 := by
    rw [sq]; exact (Nat.mul_lt_mul_of_pos_left (show D<n+w by omega)
      (show 0<n by omega)).trans_le (Nat.mul_le_mul_right _ (by omega))
  obtain ⟨u,hu⟩ := h₂.symm.dvd'
  exact ⟨u,Nat.pos_of_mul_pos_left (show 0<H*u by omega),by rw [mul_comm u];omega⟩

def rem (n w D z : ℕ) :=
  10*n*w^2+8*w^3+7*w^2*D+8*z*(n-(D+w))

theorem third (he : E=F+1) (hd : H-1 ∣ D*X)
    (hv : D*(X*H+1)=(H+1)*n*E^2) (hw : w*F=(H+1)*(n-D))
    (hw' : 0<w) (hn : D+w≤n)
    (hz : (n+w)^2=n*D+z*H) (hh : 1<H) :
    ∃ b : ℕ, 0<b ∧ rem n w D z = b*(H-1) := by
  have h₀ : w*F+(H+1)*D=(H+1)*n := by
    rw [hw,←mul_add,Nat.sub_add_cancel (by omega)]
  have h₁ : H-1 ∣ rem n w D z := by
    have H₁ : (H:ZMod (H-1))=1 := by
      have h := congrArg (fun x : ℕ => (x : ZMod (H-1))) (show H=H-1+1 by omega)
      rw [Nat.cast_add,Nat.cast_one,ZMod.natCast_self,zero_add] at h
      exact h
    have h₂ := (ZMod.natCast_eq_zero_iff ..).mpr hd
    have h₃ := congrArg (fun x : ℕ => (x : ZMod (H-1))) h₀
    have h₄ := congrArg (fun x : ℕ => (x : ZMod (H-1))) hv
    have h₅ := congrArg (fun x : ℕ => (x : ZMod (H-1))) hz
    rw [he] at h₄
    apply (ZMod.natCast_eq_zero_iff ..).mp
    unfold rem
    push_cast [Nat.cast_sub hn] at *
    rw [H₁] at h₃ h₄ h₅
    have h₆ : 2*(n:ZMod (H-1))*(w+2*(n-(D:ZMod (H-1))))^2-(D:ZMod (H-1))*w^2=0 := by
      linear_combination -(w:ZMod (H-1))^2*h₄ + (w:ZMod (H-1))^2*h₂ -
        2*↑n*(↑w*(↑F+1)+(↑w+2*(↑n-↑D)))*h₃
    linear_combination h₆-8*(↑n-↑D-↑w)*h₅
  obtain ⟨b,hb⟩ := h₁
  have h₂ : 0<(H-1)*b := by rw [←hb];unfold rem; positivity
  exact ⟨b,Nat.pos_of_mul_pos_left h₂,by rw [mul_comm b];exact hb⟩

theorem relation (hn : D+w≤n)
    (hz : (n+w)^2=n*D+z*H) (hh : 1<H) (hb : rem n w D z=b*(H-1)) :
    (b:ℤ)*((n+w)^2-(n:ℤ)*D-z) =
       z*(10*(n:ℤ)*w^2+8*(w:ℤ)^3+7*(w:ℤ)^2*D+8*(z:ℤ)*(n-D-(w:ℤ))) := by
  have h₀ := congrArg (fun x : ℕ => (x:ℤ)) hz
  have h₁ := congrArg (fun x : ℕ => (x:ℤ)) hb
  unfold rem at h₁
  push_cast [Nat.cast_sub hn,Nat.cast_sub hh.le] at h₀ h₁
  linear_combination (b:ℤ)*h₀-↑z*h₁

end A211384Bridge.UpperRemainder
