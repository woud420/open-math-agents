import A211384Track22FiniteGreedyOriginFiveLimit

/-!
# The first seven prime divisors must all be at least seven
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem Peak.origin_tail_away (h : Peak p p z) (hz : 27≤z)
    (hs : (test p p z).oneSided (a (z-1)+2)) (hf : (test p p z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p p z+1)) (he : SevenCluster z) :
    ∃ q r s t u v w, OriginSept z q r s t u v w ∧ 7≤q ∧ u≤q*q ∧
      ¬OriginTailRoom q t u v w := by
  obtain ⟨q,r,s,t,u,v,w,x,hq,hr,hs',ht,hu,hv,hw,h₁,h₂,h₃,h₄,h₅,h₆,hx,hy,hc,hl,hu',ho⟩ := he
  have hp := h.pair.left.large
  have hh₀ : ¬OriginTailRoom q t u v w := fun hd=>
    Nat.not_lt_of_ge (h.before.origin_tail_limit hq hr hs' ht (by omega) h₁ h₂ h₃ h₄ h₅ h₆
      hx hd hc hy (Nat.le_mul_of_pos_left _ (Nat.mul_pos (by omega) (by omega))))
      (h.equal_cube hz hs hf hh)
  have hl' : 7≤q := by
    have := joint_orbit_primes hq hl
    by_contra! hf'
    obtain rfl : q=5 := by omega
    have := joint_orbit_primes hr (by omega)
    have := joint_orbit_primes hs' (by omega)
    have := joint_orbit_primes ht (by omega)
    exact hh₀ (origin_five_room ht hu hv hw (by omega) h₄ h₅ h₆ hu')
  have hz' : z≠0 := by omega
  have hi : q∈z.primeFactors := Nat.mem_primeFactors.mpr
    ⟨prime_iff.mp hq,by rw [hy];exact Nat.dvd_mul_right ..,hz'⟩
  let y := r*(s*(t*(u*(v*(w*x)))))
  change z=q*y at hy
  change SevenCover q r s t u v w y at hc
  have hm {i : Nat} (hh : IsPrime i) (hd : i∣y) : i∈z.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨prime_iff.mp hh,by rw [hy];exact Nat.dvd_mul_left_of_dvd hd _,hz'⟩
  have hi₁ := hm hr (Nat.dvd_mul_right ..)
  have hi₂ := hm hs' (Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_right ..) _)
  have hi₃ := hm ht (by unfold y;repeat' first | exact Nat.dvd_mul_right .. | apply Nat.dvd_mul_left_of_dvd)
  have hi₄ := hm hu (by unfold y;repeat' first | exact Nat.dvd_mul_right .. | apply Nat.dvd_mul_left_of_dvd)
  have hi₅ := hm hv (by unfold y;repeat' first | exact Nat.dvd_mul_right .. | apply Nat.dvd_mul_left_of_dvd)
  have hi₆ := hm hw (by unfold y;repeat' first | exact Nat.dvd_mul_right .. | apply Nat.dvd_mul_left_of_dvd)
  refine ⟨q,r,s,t,u,v,w,⟨hi,hi₁,hi₂,hi₃,hi₄,hi₅,hi₆,hl,h₁,h₂,h₃,h₄,h₅,h₆,?_⟩,hl',hu',hh₀⟩
  ext i
  simp only [Finset.mem_insert,Finset.mem_singleton]
  constructor
  · intro h
    obtain ⟨hf,hd,_⟩ := Nat.mem_primeFactors.mp h
    by_cases he : i=q
    · exact .inl he
    rw [hy] at hd
    exact .inr (hc i (prime_iff.mpr hf) he ((hf.dvd_mul.mp hd).resolve_left
      (fun hh=>he ((hq.factors i hh).resolve_left hf.ne_one))))
  rintro (rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> assumption

theorem OriginSept.le (o : OriginSept z p r s t u v w) (hi : i∈z.primeFactors) : p≤ i := by
  rw [o.hset] at hi
  simp only [Finset.mem_insert,Finset.mem_singleton] at hi
  have := o.hr
  have := o.hs
  have := o.ht
  have := o.hu
  have := o.hv
  have := o.hw
  omega

theorem Peak.origin_five_descent (h : Peak p p z) (hz : 27≤z)
    (hs : (test p p z).oneSided (a (z-1)+2)) (hh : a (z-1)<2*(slots p p z+1))
    (hn : ¬Nat.Prime z) (hc : ¬EightFactors z) (hp : 5∣z) :
    FailedComposite p p z ∧ Earlier (p*p*z) := by
  apply h.test_descent (by omega) hn
  intro hf
  have he := (h.eight_or_cluster (by omega) hs hf hh (.inl rfl)).resolve_left hc
  obtain ⟨q,r,s,t,u,v,w,o,hq,_⟩ := h.origin_tail_away hz hs hf hh he
  have := o.le (Nat.mem_primeFactors.mpr ⟨by decide,hp,by omega⟩)
  omega

end A211384Rounding
#print axioms A211384Rounding.Peak.origin_tail_away
#print axioms A211384Rounding.OriginSept.le
#print axioms A211384Rounding.Peak.origin_five_descent
