import A211384EdgeSpan

/-!
# Short certificates for primes of the form 1+2^j q

When 0 < q < 2^j one modular exponentiation suffices. If a prime
divides 1+2^j q then 3^q has order 2^j modulo that prime, so even the
least prime divisor has square greater than 1+2^j q.
-/
namespace A211384Universal.Proth
open A211384Edge
set_option maxHeartbeats 3000000
set_option maxRecDepth 48000
variable {j q m n b p : ℕ}

def powMod (m : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | k+1, r =>
    let x := powMod m k (r/2)
    (x*x * (if r%2=0 then 1 else 3)) % m

def squareMod (m b : ℕ) : ℕ → ℕ
  | 0 => b
  | j+1 =>
    let v := squareMod m b j
    (v*v)%m

theorem powMod_eq (hm : p∣m) (hq : q < 2^j) :
    (powMod m j q : ZMod p) = 3^q := by
  induction j generalizing q with
  | zero => simp at hq; simp [powMod,hq]
  | succ j ih =>
    have hc (n : ℕ) : ((n%m:ℕ) : ZMod p) = n :=
      (ZMod.natCast_eq_natCast_iff _ _ _).mpr
        ((show n%m ≡ n [MOD m] from Nat.mod_mod ..).of_dvd hm)
    rw [powMod,hc,Nat.cast_mul,Nat.cast_mul,ih (by rw [pow_succ] at hq;omega),←pow_add]
    split
    · rw [Nat.cast_one,mul_one,show q/2+q/2=q by omega]
    · rw [Nat.cast_ofNat,←pow_succ,show q/2+q/2+1=q by omega]

theorem squareMod_eq (hm : p∣m) :
    (squareMod m b j : ZMod p) = (b:ZMod p)^(2^j) := by
  induction j with
  | zero => simp [squareMod]
  | succ j ih =>
    have hc (n : ℕ) : ((n%m:ℕ) : ZMod p) = n :=
      (ZMod.natCast_eq_natCast_iff _ _ _).mpr
        ((show n%m ≡ n [MOD m] from Nat.mod_mod ..).of_dvd hm)
    rw [squareMod,hc,Nat.cast_mul,ih,pow_succ,pow_mul,sq]

def check (j q : ℕ) : Bool :=
  let n := 2^j*q+1
  decide (0<j ∧ 0<q ∧ q<2^j) && squareMod n (powMod n j q) (j-1)+1 == n

theorem certified (h : check j q=true) : (2^j*q+1).Prime := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  obtain ⟨⟨hj,hq,hq'⟩,he⟩ := h
  let n := 2^j*q+1
  have hn : 1<n := by unfold n;exact Nat.succ_lt_succ (by positivity)
  let p := n.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpd : p∣n := Nat.minFac_dvd _
  have hp' : p≠2 := by
    have h₀ : 2∣2^j*q := dvd_mul_of_dvd_left (dvd_pow_self _ hj.ne') _
    intro hh
    rw [hh] at hpd
    unfold n at hpd
    omega
  have h₂ : (2:ZMod p) ≠ 0 := by
    intro h
    have hd : p∣2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
    have := hp.two_le
    have := Nat.le_of_dvd (by decide) hd
    omega
  have : Fact p.Prime := ⟨hp⟩
  let x := (3:ZMod p)^q
  have hx : x^(2^(j-1)) = -1 := by
    have h₁ := congrArg (fun z : ℕ => (z : ZMod p)) he
    have hd : p∣2^j*q+1 := hpd
    simp only [Nat.cast_add,Nat.cast_one,squareMod_eq hd,powMod_eq hd hq'] at h₁
    have hh := (ZMod.natCast_eq_zero_iff _ _).mpr hpd
    rw [show n=2^j*q+1 from rfl,Nat.cast_add,Nat.cast_one] at hh
    exact eq_neg_of_add_eq_zero_left (h₁.trans hh)
  have hxn : x≠0 := by
    intro h
    rw [h,zero_pow (by positivity)] at hx
    exact neg_ne_zero.mpr one_ne_zero hx.symm
  have ho : orderOf x=2^j := by
    refine orderOf_eq_of_pow_and_pow_div_prime (by positivity) ?_ ?_
    · rw [show 2^j=2^(j-1)*2 by rw [←pow_succ, Nat.sub_add_cancel hj],pow_mul,hx]
      norm_num
    intro r hr hd
    have hr' := hr.dvd_of_dvd_pow hd
    have hh := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp hr'
    rw [hh,show 2^j/2=2^(j-1) by rw [Nat.pow_sub_one ..];decide;omega,hx]
    exact fun h => h₂ (by linear_combination -h)
  have h₃ : 2^j∣p-1 := by rw [←ho]; exact ZMod.orderOf_dvd_card_sub_one hxn
  have h₄ := Nat.le_of_dvd (Nat.sub_pos_of_lt hp.one_lt) h₃
  change Nat.Prime n
  by_contra h
  have h₅ : p^2≤n := Nat.minFac_sq_le_self (by omega) h
  unfold n at h₅
  have h₆ := Nat.mul_lt_mul_of_pos_left hq' (Nat.two_pow_pos j)
  have h₇ := Nat.pow_lt_pow_left (show 2^j<p by omega) (by decide : 2≠0)
  rw [sq] at h₇
  omega

end A211384Universal.Proth
#print axioms A211384Universal.Proth.certified
