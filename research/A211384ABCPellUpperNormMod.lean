import A211384ABCPellUpperNorm

/-!
# Nonvanishing of the tangent quadratic norm

The homogeneous norm has degree 24 and no nontrivial zero modulo 5.
We check the residue pairs, then descend through powers of 5.
-/

namespace A211384ABC.UpperSlope

set_option maxHeartbeats 2600000

def qa (b : ℤ) := 9*b^4
def qb (a b z : ℤ) := 3*b^2*(z-6*a*b)
def qc (a b z : ℤ) := -9*b^3-(z-3*a*b)^2

def tangentNorm (a b z M : ℤ) : ℤ :=
  form (qa b-qb a b z*a+qc a b z*a^2)
    (qb a b z-2*qc a b z*a) (qc a b z) M

private theorem residue (d j : ZMod 5) :
    let a := d+j
    let b := 12*d*j-a^2
    let M := 54*d*j^2
    let z := M-a^3
    let c := -9*b^3-(z-3*a*b)^2
    let q := 3*b^2*(z-6*a*b)
    let u := 9*b^4-q*a+c*a^2
    let v := q-2*c*a
    u^3+M*v^3+M^2*c^3-3*M*u*v*c=0 → d=0 ∧ j=0 := by
  revert d j
  decide

private theorem scale (a b z M : ℤ) :
    tangentNorm (5*a) (5^2*b) (5^3*z) (5^3*M)=5^24*tangentNorm a b z M := by
  unfold tangentNorm
  rw [show qa (5^2*b) = 5^8*qa b by unfold qa;ring,
    show qb (5*a) (5^2*b) (5^3*z)=5^7*qb a b z by unfold qb;ring,
    show qc (5*a) (5^2*b) (5^3*z)=5^6*qc a b z by unfold qc;ring]
  unfold form
  ring

theorem tangent_norm {d j : ℤ} (hd : 0<d) (hj : 0<j) :
    let a:=d+j
    let b:=12*d*j-a^2
    let M:=54*d*j^2
    tangentNorm a b (M-a^3) M ≠ 0 := by
  obtain ⟨d,rfl⟩ := Int.eq_ofNat_of_zero_le hd.le
  obtain ⟨j,rfl⟩ := Int.eq_ofNat_of_zero_le hj.le
  induction d using Nat.strong_induction_on generalizing j with
  | h d ih =>
    intro a b M he
    have h₀ := congrArg (Int.castRingHom (ZMod 5)) he
    unfold tangentNorm form qa qb qc M b a at h₀
    simp only [map_zero,map_mul,map_pow,map_add,map_sub,map_neg,map_natCast,map_ofNat] at h₀
    obtain ⟨h₁,h₂⟩ := residue d j h₀
    obtain ⟨j',hj'⟩ := (ZMod.natCast_eq_zero_iff ..).mp h₂
    obtain ⟨d',hd'⟩ := (ZMod.natCast_eq_zero_iff ..).mp h₁
    apply ih d' (by omega) (j:=j') (by omega) (by omega)
    let a' := (d':ℤ)+j'
    let b' := 12*(d':ℤ)*j'-a'^2
    let M' := 54*(d':ℤ)*j'^2
    apply mul_left_cancel₀ (by decide : (5:ℤ)^24≠0)
    change 5^24*tangentNorm a' b' (M'-a'^3) M'=_
    rw [←scale,mul_zero]
    convert he using 2
    all_goals dsimp only [M,b,a,M',b',a'];rw [hd',hj'];push_cast;ring

end A211384ABC.UpperSlope

#print axioms A211384ABC.UpperSlope.tangent_norm
