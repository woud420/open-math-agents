import A211384Track22ListBack

/-!
# Elementary order bounds for Mersenne factors
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}

/-- Reducing the exponent modulo an earlier exponent with residue one. -/
theorem mersenne_mod (hp : 1<p) (hd : 2^d%p=1) (k : Nat) :
    2^(k%d)%p=2^k%p := by
  have hs : 2^(k%d)%p=2^(k%d+d*(k/d))%p := by
    rw [Nat.pow_add,Nat.pow_mul,Nat.mul_mod,Nat.pow_mod (2^d),hd,
      Nat.one_pow,Nat.mod_eq_of_lt hp,Nat.mul_one,Nat.mod_mod]
  rwa [Nat.mod_add_div] at hs

theorem mersenne_gcd (hp : 1<p) (hi : 2^i%p=1) (hj : 2^j%p=1) :
    2^(Nat.gcd i j)%p=1 := by
  induction i,j using Nat.gcd.induction with
  | H0 n => rw [Nat.gcd_zero_left];exact hj
  | H1 m n _ ih =>
    rw [Nat.gcd_rec]
    exact ih ((mersenne_mod hp hi n).trans hj) hi

theorem mersenne_distinct (hr : IsPrime r) (hp : 1<p) (hd : 2^r%p=1)
    (hi : i<j) (hj : j<r) : 2^i%p≠2^j%p := by
  intro he
  have hh : 2^(j-i)%p=1 := by
    have hb := congrArg (fun x => (2^(r-i)%p*x)%p) he
    change 2^(r-i)%p*(2^i%p)%p=2^(r-i)%p*(2^j%p)%p at hb
    rw [←Nat.mul_mod,←Nat.mul_mod,←Nat.pow_add,←Nat.pow_add,show r-i+i=r by omega,
        show r-i+j=r+(j-i) by omega,Nat.pow_add,Nat.mul_mod,hd,Nat.one_mul,Nat.mod_mod] at hb
    exact hb.symm
  have hg := mersenne_gcd hp hd hh
  rw [(hr.coprime_of_not_dvd (fun h => by have := Nat.le_of_dvd (by omega : 0<j-i) h;omega)).gcd_eq_one,Nat.pow_one] at hg
  by_cases he : p=2
  · rw [he] at hg;contradiction
  rw [Nat.mod_eq_of_lt (by omega)] at hg
  contradiction

/-- An elementary size bound, avoiding the use of an order library. -/
theorem mersenne_large (hr : IsPrime r) (hp : 1<p) (hd : p∣2^r-1) :
    r≤p := by
  have h₀ := Nat.lt_two_pow_self (n:=r)
  have hh : 2^r%p=1 := by
    rw [show 2^r=2^r-1+1 by omega,Nat.add_mod,Nat.mod_eq_zero_of_dvd hd,
        Nat.zero_add,Nat.mod_mod,Nat.mod_eq_of_lt hp]
  let l := (List.range r).map (fun i => 2^i%p)
  have hl : l.Nodup := by
    apply List.pairwise_map.mpr
    apply List.pairwise_lt_range.imp_of_mem
    intro i j _ hj hi
    exact mersenne_distinct hr hp hh hi (List.mem_range.mp hj)
  have hs : l ⊆ List.range p := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    exact List.mem_range.mpr (Nat.mod_lt _ (by omega))
  simpa [l] using hl.length_le_of_subset hs

theorem mersenne_dvd (hd : d∣k) (hd' : 1<d) : 2^d-1∣2^k-1 := by
  have h₀ := Nat.lt_two_pow_self (n:=k)
  have h₁ := Nat.lt_two_pow_self (n:=d)
  have hs : 1<2^d-1 := by
    have := Nat.pow_le_pow_of_le (by decide : 1<2) (by omega : 2≤d); omega
  have ht : 2^d%(2^d-1)=1 := by
    conv => lhs; lhs; rw [show 2^d=1+(2^d-1)*1 by omega]
    rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hs]
  have hh := mersenne_mod hs ht k
  rw [Nat.mod_eq_zero_of_dvd hd,Nat.pow_zero,Nat.mod_eq_of_lt hs] at hh
  exact (show 2^d-1∣2^k-1 from by simpa [←hh] using (Nat.dvd_sub_mod (n:=2^d-1) (2^k)))

end A211384Rounding
#print axioms A211384Rounding.mersenne_mod
#print axioms A211384Rounding.mersenne_gcd
#print axioms A211384Rounding.mersenne_distinct
#print axioms A211384Rounding.mersenne_large
#print axioms A211384Rounding.mersenne_dvd
