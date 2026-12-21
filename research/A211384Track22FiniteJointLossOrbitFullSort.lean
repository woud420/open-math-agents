import A211384Track22FiniteJointLossOrbitFullThree

/-!
# The seven ordered factors when three is absent
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

structure JointFull (z p r s t u v w : Nat) : Prop where
  fp : p∈z.primeFactors
  fr : r∈z.primeFactors
  fs : s∈z.primeFactors
  ft : t∈z.primeFactors
  fu : u∈z.primeFactors
  fv : v∈z.primeFactors
  fw : w∈z.primeFactors
  hl : 5≤p
  hr : p<r
  hs : r<s
  ht : s<t
  hu : t<u
  hv : u<v
  hw : v<w
  hset : z.primeFactors={p,r,s,t,u,v,w}


theorem joint_full_sort (ho : ¬2∣z) (h₃ : ¬3∣z) (hc : z.primeFactors.card=7) :
    ∃ p r s t u v w, JointFull z p r s t u v w := by
  let f := z.primeFactors.orderEmbOfFin hc
  have hf (i : Fin 7) : f i∈z.primeFactors := z.primeFactors.orderEmbOfFin_mem hc i
  have hp : 5≤f 0 := by
    obtain ⟨ha,hb,_⟩ := Nat.mem_primeFactors.mp (hf 0)
    have hu := ha.two_le
    have he : f 0≠2 := by rintro h;rw [h] at hb;exact ho hb
    have ht : f 0≠3 := by rintro h;rw [h] at hb;exact h₃ hb
    have := odd_prime_not_even (prime_iff.mpr ha) (by omega)
    omega
  refine ⟨f 0,f 1,f 2,f 3,f 4,f 5,f 6,hf _,hf _,hf _,hf _,hf _,hf _,hf _,
    hp,f.strictMono (by decide),f.strictMono (by decide),f.strictMono (by decide),
    f.strictMono (by decide),f.strictMono (by decide),f.strictMono (by decide),?_⟩
  have hh : Finset.univ.image f=z.primeFactors := Finset.image_orderEmbOfFin_univ _ hc
  have hx : (Finset.univ : Finset (Fin 7))={0,1,2,3,4,5,6} := by decide
  rw [hx] at hh
  simp only [Finset.image_insert,Finset.image_singleton] at hh
  exact hh.symm

theorem JointFull.pos (o : JointFull z p r s t u v w) : 0<z :=
  Nat.pos_of_ne_zero (Nat.mem_primeFactors.mp o.fp).2.2

theorem JointFull.decomp (o : JointFull z p r s t u v w) :
    ∃ x, 0<x ∧ z=p*(r*(s*(t*(u*(v*(w*x)))))) := by
  have hd : ∏ i∈z.primeFactors,i∣z := Nat.prod_primeFactors_dvd _
  rw [o.hset] at hd
  have hi := o.hr
  have hj := o.hs
  have hk := o.ht
  have hl := o.hu
  have hm := o.hv
  have hn := o.hw
  repeat rw [Finset.prod_insert (by simp;omega)] at hd
  rw [Finset.prod_singleton] at hd
  obtain ⟨x,hx⟩ := hd
  refine ⟨x,Nat.pos_of_mul_pos_left (hx ▸ o.pos : 0<p*(r*(s*(t*(u*(v*w)))))*x),?_⟩
  simpa only [Nat.mul_assoc] using hx

end A211384Rounding
#print axioms A211384Rounding.joint_full_sort
#print axioms A211384Rounding.JointFull.decomp
