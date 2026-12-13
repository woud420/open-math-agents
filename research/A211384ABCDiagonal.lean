import A211384ABCDiagonalCore
import A211384ABCDiagonalFinal

/-!
# Excluding large diagonal solutions

The two cubic approximations determine the slope exactly, leaving
a low-degree equation with no large integral root.
-/

namespace A211384Bridge.Diagonal
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 50000

private theorem exclude_int {N r s j z d M B : ℤ} (hn : 100≤N)
    (hr : N^10000≤r) (hs : 0<s) (hs' : s≤N*r)
    (hj : 0<j) (hj' : j≤N) (hz : 0<z) (hz' : z≤N) (hd : 0<d) (hd' : d≤N)
    (hm : 0<M) (hm' : M≤N) (hb : 0<B) (hb' : B≤N) :
    let T := d*(4*r*s+j^2)+z-d*(2*j*s)
    B*(T*s*((T+z)*r-z*j)+j^2*z^2) ≠ M*r^6 := by
  intro T hf
  have hd₀ : 0<16*d^2*B := by positivity
  have hd₁ : 16*d^2*B≤N^4 := calc
    _ ≤ N*N^2*N := by gcongr;omega
    _ = _ := by ring
  obtain ⟨a,b,ha,hb₀,ha',hb₁,hab,h₁⟩ :=
    rational_solution hn hr hs hs' hj hj' hz hz' hd hd' hd₀ hd₁ hm hm' (by
      change 16*d^2*B*(T*s*((T+z)*r-z*j)+j^2*z^2)=16*M*d^2*r^6
      rw [mul_assoc _ B,hf]
      ring)
  apply final_absurd hn hr hj hj' hz hz' hd hd' ha ha' hb₀ hb₁ h₁
  change b^3*(T*s*((T+z)*r-z*j)+j^2*z^2)=16*d^2*a^3*r^6
  apply mul_left_cancel₀ hb.ne'
  linear_combination b^3*hf-r^6*hab

theorem exclude_general {N r s j z d M B : ℕ} (hn : 100≤N) (_hr₀ : 0<r)
    (hr : N^10000≤r) (hs : 0<s) (hs' : s≤N*r)
    (hj : 0<j) (hj' : j≤N) (hz : 0<z) (hz' : z≤N) (hd : 0<d) (hd' : d≤N)
    (hm : 0<M) (hm' : M≤N) (hb : 0<B) (hb' : B≤N) :
    let T := d*(4*r*s+j^2)+z-d*(2*j*s)
    B*(T*s*((T+z)*r-z*j)+j^2*z^2) ≠ M*r^6 := by
  intro T hf
  have h₀ : j≤r := hj'.trans ((Nat.le_self_pow (by decide : 10000≠0) N).trans hr)
  have h₁ : d*(2*j*s)≤d*(4*r*s+j^2)+z := by
    have h₂ : 2*j*s≤4*r*s := by gcongr;omega
    exact (Nat.mul_le_mul_left _ (h₂.trans (Nat.le_add_right ..))).trans (Nat.le_add_right ..)
  have h₂ : z*j≤(T+z)*r := by
    exact (Nat.mul_le_mul (Nat.le_add_left ..) h₀)

  have hi := exclude_int (N:=(N:ℤ)) (M:=M) (j:=j) (d:=d) (z:=z) (s:=s) (r:=r) (B:=B)
    (by omega) (by exact_mod_cast hr) (by omega) (by exact_mod_cast hs') (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  apply hi
  have he := congrArg (fun x : ℕ => (x:ℤ)) hf
  rw [Nat.cast_mul,Nat.cast_add,Nat.cast_mul,Nat.cast_sub h₂] at he
  unfold T at he
  push_cast [Nat.cast_sub h₁] at he
  exact he

theorem exclude {N r s j z d M B : ℕ} (hn : 100≤N) (_hr₀ : 0<r)
    (hr : N^10000≤r) (hs : 0<s) (hs' : s≤4*r)
    (hj : 0<j) (hj' : j≤N) (hz : 0<z) (hz' : z≤N) (hd : 0<d) (hd' : d≤N)
    (hm : 0<M) (hm' : M≤N) (hb : 0<B) (hb' : B≤N) :
    let T := d*(4*r*s+j^2)+z-d*(2*j*s)
    B*(T*s*((T+z)*r-z*j)+j^2*z^2) ≠ M*r^6 :=
  exclude_general hn _hr₀ hr hs (hs'.trans (Nat.mul_le_mul_right r (by omega)))
    hj hj' hz hz' hd hd' hm hm' hb hb'

end A211384Bridge.Diagonal

#print axioms A211384Bridge.Diagonal.exclude
