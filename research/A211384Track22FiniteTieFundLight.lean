import A211384Track22FiniteTieFundProduct

/-!
# The combined polynomial cost of any number of distinct prime deletions
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

variable {l : List Nat}

def tiePrimes (x : Nat) (l : List Nat) := (l.map fun d=>x/d).prod

theorem tie_primes_divide (hp : 0<x) (ho : l.Pairwise (· > ·))
    (hl : ∀ d∈l, Removed p x d) (he : ∀ d∈l, x/d∣b) :
    tiePrimes x l∣b := by
  induction l generalizing b with
  | nil => simp [tiePrimes]
  | cons d l ih =>
    obtain ⟨hd,hl⟩ := List.forall_mem_cons.mp hl
    obtain ⟨hd',he⟩ := List.forall_mem_cons.mp he
    obtain ⟨ho,hs⟩ := List.pairwise_cons.mp ho
    obtain ⟨r,hr,_,hx⟩ := hd
    obtain ⟨w,rfl⟩ := hd'
    rw [show tiePrimes x (d::l)=x/d*tiePrimes x l by simp [tiePrimes]]
    apply Nat.mul_dvd_mul_left
    refine ih hs hl ?_
    intro i hi
    obtain ⟨s,hv,_,hy⟩ := hl i hi
    have hh : x/i=s := by rw [hy,Nat.mul_div_cancel _ (Nat.pos_of_mul_pos_left (by omega : 0<s*i))]
    have ha : x/d=r := by rw [hx,Nat.mul_div_cancel _ (Nat.pos_of_mul_pos_left (by omega : 0<r*d))]
    have hu : ¬s∣r := by
      intro hn
      have hs' := hv.large
      have hf := (hr.factors s hn).resolve_left (by omega)
      rw [hf] at hy
      exact (Nat.ne_of_gt (ho i hi)) (Nat.mul_left_cancel
        (by omega : 0<r) (hx.symm.trans hy))
    rw [hh]
    apply (hv.coprime_of_not_dvd hu).dvd_of_dvd_mul_left
    rw [←ha,←hh]
    exact he _ hi

theorem tie_primes_bound (hx : 0<x) (ho : l.Pairwise (· > ·))
    (hl : ∀ d∈l, Removed p x d) :
    tiePrimes x l≤x := by
  apply Nat.le_of_dvd hx
  refine tie_primes_divide hx ho hl ?_
  intro d hd
  exact Nat.div_dvd_of_dvd (hl d hd).dvd

theorem tie_light_product (f : Nat → Nat) (hx : 0<x) (ho : l.Pairwise (· > ·))
    (hl : ∀ d∈l, Removed p x d) (hf : ∀ d∈l, f d≤(x/d)^k) :
    (l.map f).prod≤x^k := by
  apply Nat.le_trans _ (Nat.pow_le_pow_left (tie_primes_bound hx ho hl) k)
  clear ho hl
  induction l with
  | nil => simp [tiePrimes]
  | cons d l ih =>
    obtain ⟨hd,hf⟩ := List.forall_mem_cons.mp hf
    rw [List.map_cons,List.prod_cons,
      show tiePrimes x (d::l)=x/d*tiePrimes x l by simp [tiePrimes],Nat.mul_pow]
    exact Nat.mul_le_mul hd (ih hf)

end A211384Rounding
#print axioms A211384Rounding.tie_primes_divide
#print axioms A211384Rounding.tie_primes_bound
#print axioms A211384Rounding.tie_light_product
