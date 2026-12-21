import A211384Track22FiniteOrbitCodeSeparate

/-!
# Reconstructing a divisor as the lcm of one source per prime
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem orbit_code_max (S : Finset Nat) (f : Nat → Nat) (y : Nat) :
    ∃ x, x∈insert 1 S ∧ x∣y ∧ (∀ v∈S,v∣y → f v≤f x) := by
  let T := (insert 1 S).filter (·∣y)
  have ht : T.Nonempty := ⟨1,Finset.mem_filter.mpr ⟨Finset.mem_insert_self ..,one_dvd _⟩⟩
  obtain ⟨x,hx,hf⟩ := T.exists_max_image f ht
  exact ⟨x,(Finset.mem_filter.mp hx).1,(Finset.mem_filter.mp hx).2,
    fun v hv hd=>hf _ (Finset.mem_filter.mpr ⟨Finset.mem_insert_of_mem hv,hd⟩)⟩

theorem Peak.orbit_code_recover (h : Peak p q z) (hz : 27≤z)
    (hs : (test p q z).oneSided (a (z-1)+2)) (hf : (test p q z).fits (a (z-1)+2))
    (hh : a (z-1)<2*(slots p q z+1))
    (hi : 2≤ i) (hp : 144*(i*i)≤p) (hq : 72*(i*i)≤q) (hw : 12*i≤z-1)
    (ht : 0<t) (hb : t*Nat.lcmUpto b^(z.log2+2)≤a (z-1)^(i-2))
    (hy : y∣z) (hl : 24*i*(z/y)≤q) :
    ∃ f : Nat → Nat, (∀ u, f u∈insert 1 (orbitCodeSites q z b u)) ∧
      (residual (Q q z) t).primeFactors.lcm f=y := by
  choose f hf₀ hd hm using fun u=>orbit_code_max (orbitCodeSites q z b u)
    (fun w=>(a (q*w)).factorization u) y
  let D := (residual (Q q z) t).primeFactors
  let x := D.lcm f
  have hx : x∣y := Finset.lcm_dvd fun u _=>hd u
  refine ⟨f,hf₀,Nat.dvd_antisymm hx ?_⟩
  change y∣x
  by_contra hn
  obtain ⟨u,hu,v,hv,hv',he⟩ := h.orbit_code_separate hz hs hf hh hi hp hq hw ht hb hy hl hn
  have h₀ := Nat.dvd_gcd (hd u) (show f u∣x from Finset.dvd_lcm hu)
  have h₁ := Nat.pos_of_dvd_of_pos hy (by omega : 0<z)
  have h₂ := Nat.zero_lt_of_lt h.pair.right.large
  have h₃ := joint_value_dvd
    (positive (Nat.mul_pos h₂ (Nat.pos_of_dvd_of_pos (hd u) h₁)))
    (positive (Nat.mul_pos h₂ (Nat.gcd_pos_of_pos_left x h₁)))
    (divides (Nat.mul_dvd_mul_left q h₀)) u
  exact (Nat.not_lt_of_ge (le_trans (hm u v hv hv') h₃)) he

end A211384Rounding
#print axioms A211384Rounding.orbit_code_max
#print axioms A211384Rounding.Peak.orbit_code_recover
