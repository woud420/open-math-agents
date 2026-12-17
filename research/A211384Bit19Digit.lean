import A211384Bit19Vector

/-!
# Carry-free addition and reading runs of equal words
-/
namespace A211384Bit19
open A211384Short
set_option maxHeartbeats 4500000
set_option maxRecDepth 48000
set_option exponentiation.threshold 1024

variable {b x y i j k n : ℕ}

def read (b x : ℕ) : ℕ → ℕ
  | 0 => x%b
  | i+1 => read b (x/b) i

theorem read_div (b x i : ℕ) : read b x i = x/b^i%b := by
  induction i generalizing x with
  | zero => simp [read]
  | succ i ih => rw [read,ih,Nat.div_div_eq_div_mul,pow_succ']

theorem read_add (h : ∀ i, i<k → read b x i + read b y i < b) :
    ∀ i, i<k → read b (x+y) i = read b x i + read b y i := by
  intro i
  induction i generalizing k x y with
  | zero =>
    intro hi
    rw [read,read,read,Nat.add_mod,Nat.mod_eq_of_lt (show x%b+y%b<b from h 0 hi)]
  | succ i ih =>
    intro hi
    have h₀ : x%b+y%b<b := h 0 (by omega)
    rw [read,read,read,Nat.add_div (by omega : 0<b),if_neg (not_le.mpr h₀),add_zero]
    exact ih (k:=k-1) (fun j hj => h (j+1) (by omega)) (by omega)

theorem pad_succ (k : ℕ) : pad (k+1) = 1+word*pad k := by
  have aux (j : ℕ) : (word-1)*pad j+1 = word^j := by
    induction j with
    | zero => simp [pad]
    | succ j ih =>
      have e : word^(j+1)-1=(word-1)*(1+word*pad j) := by
        rw [pow_succ,←ih]
        unfold word
        omega
      have h : pad (j+1)=1+word*pad j := by
        rw [pad,Nat.shiftLeft_eq,one_mul,pow_mul]
        exact (congrArg (·/(word-1)) e).trans (Nat.mul_div_cancel_left _ (by decide))
      rw [h,pow_succ,←ih]
      unfold word
      omega
  have h₀ := aux (k+1)
  rw [pow_succ,←aux k] at h₀
  unfold word at *
  omega

theorem read_run (hx : x<word) (hi : i<k) :
    read word (x*pad k + y*word^k) i = x := by
  induction k generalizing i with
  | zero => omega
  | succ k ih =>
    have he : x*pad (k+1)+y*word^(k+1)=x+word*(x*pad k+y*word^k) := by
      rw [pad_succ,pow_succ]; ring
    rw [he]
    cases i with
    | zero => rw [read,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hx]
    | succ i =>
      rw [read,Nat.add_mul_div_left _ _ (by decide : 0<word), Nat.div_eq_of_lt hx,zero_add]
      exact ih (by omega)

theorem read_pad (hx : x<word) (hi : i<k) : read word (x*pad k) i = x := by
  simpa only [zero_mul,add_zero] using read_run (y:=0) hx hi

theorem read_rest (hx : x<word) (k i : ℕ) :
    read word (x*pad k + y*word^k) (k+i) = read word y i := by
  induction k with
  | zero => simp [pad]
  | succ k ih =>
    have he : x*pad (k+1)+y*word^(k+1)=x+word*(x*pad k+y*word^k) := by
      rw [pad_succ,pow_succ]; ring
    rw [he,Nat.succ_add,read,Nat.add_mul_div_left _ _ (by decide : 0<word),
      Nat.div_eq_of_lt hx,zero_add,ih]

end A211384Bit19
#print axioms A211384Bit19.read_add
#print axioms A211384Bit19.read_pad
#print axioms A211384Bit19.read_rest
