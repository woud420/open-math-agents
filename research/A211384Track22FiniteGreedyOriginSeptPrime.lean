import A211384Track22FiniteGreedyOriginOrbitResult
import A211384Track22FiniteJointLossMildTotal

/-!
# The seven primes in the remaining equal-side cluster
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

structure OriginSept (z p r s t u v w : Nat) : Prop where
  fp : p ∈ z.primeFactors
  fr : r ∈ z.primeFactors
  fs : s ∈ z.primeFactors
  ft : t ∈ z.primeFactors
  fu : u ∈ z.primeFactors
  fv : v ∈ z.primeFactors
  fw : w ∈ z.primeFactors
  hl : 5 ≤ p
  hr : p < r
  hs : r < s
  ht : s < t
  hu : t < u
  hv : u < v
  hw : v < w
  hset : z.primeFactors = {p,r,s,t,u,v,w}

theorem SevenCluster.origin_sept (h : SevenCluster z) :
    ∃ p r s t u v w, OriginSept z p r s t u v w := by
  obtain ⟨p,r,s,t,u,v,w,x,hp,hr,hs,ht,hu,hv,hw,h₁,h₂,h₃,h₄,h₅,h₆,hx,hz,hc,hl,_⟩ := h
  let y := r*(s*(t*(u*(v*(w*x)))))
  have hy : 0<y := by unfold y;repeat' first | apply Nat.mul_pos | omega
  change z=p*y at hz
  change SevenCover p r s t u v w y at hc
  have hz' : z≠0 := by rw [hz]; exact (Nat.mul_pos (by omega) hy).ne'
  have hi : p∈z.primeFactors := Nat.mem_primeFactors.mpr ⟨prime_iff.mp hp,⟨y,hz⟩,hz'⟩
  have hm {i : Nat} (hh : IsPrime i) (hd : i∣y) : i∈z.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨prime_iff.mp hh,by rw [hz];exact Nat.dvd_mul_left_of_dvd hd _,hz'⟩
  have hi₁ := hm hr (Nat.dvd_mul_right ..)
  have hi₂ := hm hs (Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_right ..) _)
  have hi₃ := hm ht (by unfold y;repeat' first | exact Nat.dvd_mul_right .. | apply Nat.dvd_mul_left_of_dvd)
  have hi₄ := hm hu (by unfold y;repeat' first | exact Nat.dvd_mul_right .. | apply Nat.dvd_mul_left_of_dvd)
  have hi₅ := hm hv (by unfold y;repeat' first | exact Nat.dvd_mul_right .. | apply Nat.dvd_mul_left_of_dvd)
  have hi₆ := hm hw (by unfold y;repeat' first | exact Nat.dvd_mul_right .. | apply Nat.dvd_mul_left_of_dvd)
  refine ⟨p,r,s,t,u,v,w,hi,hi₁,hi₂,hi₃,hi₄,hi₅,hi₆,hl,h₁,h₂,h₃,h₄,h₅,h₆,?_⟩
  ext i
  simp only [Finset.mem_insert,Finset.mem_singleton]
  constructor
  · intro h
    obtain ⟨hf,hd,_⟩ := Nat.mem_primeFactors.mp h
    by_cases he : i=p
    · exact .inl he
    rw [hz] at hd
    exact .inr (hc i (prime_iff.mpr hf) he ((hf.dvd_mul.mp hd).resolve_left
      (fun hh=>he ((hp.factors i hh).resolve_left hf.ne_one))))
  rintro (rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> assumption

end A211384Rounding
#print axioms A211384Rounding.SevenCluster.origin_sept
