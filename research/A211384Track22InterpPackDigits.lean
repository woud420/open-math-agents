import A211384Track22Growth

/-!
# A checked representation of finite prefixes for kernel evaluation
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

/- Store a finite prefix in radix 2^64 and return zero on overflow. -/
def psget (D i : Nat) := (D >>> (64*i)) % 18446744073709551616

def psmod (D n : Nat) : Nat → Nat
  | 0 => 1
  | k+1 =>
    let d := k+2
    let prev := psmod D n k
    if n%d=0 then Nat.lcm prev (Nat.lcm (psget D d) (psget D (n/d))) else prev

def psnext (D i : Nat) :=
  let m := psmod D i (Nat.sqrt i-1)
  (psget D (i-1)/m+1)*m

def pscompute : Nat → Nat
  | 0 => (1 <<< 64) + (3 <<< 128)
  | j+1 =>
    let D := pscompute j
    let x := psnext D (j+3)
    if 0<D ∧ x<18446744073709551616 then D + (x <<< (64*(j+3))) else 0

theorem psget_as_div (D i : Nat) :
    psget D i=D / 18446744073709551616^i % 18446744073709551616 := by
  rw [psget,Nat.shiftRight_eq_div_pow,Nat.pow_mul,show 2^64=18446744073709551616 by decide]

theorem ps_append (hx : x<18446744073709551616) (hy : y<18446744073709551616^n) :
    y+(x <<< (64*n))<18446744073709551616^(n+1) ∧
    psget (y+(x <<< (64*n))) n=x ∧
    ∀ i, i<n → psget (y+(x <<< (64*n))) i=psget y i := by
  let B := 18446744073709551616
  have hp : 0<B := by decide
  rw [Nat.shiftLeft_eq,Nat.pow_mul,show 2^64=B by decide,Nat.mul_comm x]
  refine ⟨?_,?_,?_⟩
  · rw [Nat.pow_succ]
    exact Nat.lt_of_lt_of_le (by rw [Nat.mul_succ,Nat.add_comm];exact Nat.add_lt_add_left hy _ :
      y+B^n*x<B^n*(x+1)) (Nat.mul_le_mul_left _ hx)
  · rw [psget_as_div,Nat.add_mul_div_left _ _ (Nat.pow_pos hp),Nat.div_eq_of_lt hy,
      Nat.zero_add,Nat.mod_eq_of_lt hx]
  intro i hi
  rw [psget_as_div,psget_as_div,←Nat.mod_mul_right_div_self,←Nat.mod_mul_right_div_self y,
    ←Nat.pow_succ]
  obtain ⟨m,hm⟩ := Nat.pow_dvd_pow B hi
  rw [hm,Nat.mul_assoc,Nat.add_mul_mod_self_left]

end A211384Rounding
#print axioms A211384Rounding.psget_as_div
#print axioms A211384Rounding.ps_append
