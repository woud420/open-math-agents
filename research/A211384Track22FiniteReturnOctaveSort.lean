import A211384Track22FiniteReturnOctaveList

/-!
# Dyadic bands and the multiplicity of pair products
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

theorem return_octave_sort {S : Finset Nat} (hc : m<S.card)
    (hh : ∀ r∈S, 1<r ∧ ¬2∣r ∧ r∣z ∧ Nat.log 2 r=k) :
    ReturnOctave z (2^(k+1)) m := by
  let l := (S.sort (· ≤ ·)).take (m+1)
  have hl : l.length=m+1 := by
    dsimp only [l]
    rw [List.length_take,Finset.length_sort,min_eq_left hc]
  have ht : l.Pairwise (· < ·) := S.sortedLT_sort.pairwise.take
  have hu (r : Nat) (hr : r∈l) : 1<r ∧ 2^(k+1)≤2*r ∧ r≤2^(k+1) ∧ ¬2∣r ∧ r∣z := by
    obtain ⟨hp,ho,hd,he⟩ := hh r ((Finset.mem_sort _).mp (List.mem_of_mem_take hr))
    rw [←he]
    refine ⟨hp,?_,Nat.le_of_lt (Nat.lt_pow_succ_log_self (by decide) _),ho,hd⟩
    rw [Nat.pow_succ']
    exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ (by omega))
  clear_value l
  cases l with
  | nil => simp at hl
  | cons r l =>
    refine ⟨r,l,ht,Nat.succ.inj hl,(hu r (.head _)).2.1,fun y hy=>?_⟩
    exact ⟨(hu y hy).1,(hu y hy).2.2⟩

theorem return_octave_fiber {F : Finset (Nat × Nat)}
    (hp : ∀ r∈F, Nat.Prime r.1 ∧ Nat.Prime r.2) :
    F.card≤2*(F.image (fun x=>x.1*x.2)).card := by
  refine Finset.card_le_mul_card_image F 2 ?_
  intro b hb
  obtain ⟨⟨x,y⟩,hv,rfl⟩ := Finset.mem_image.mp hb
  have hx := (hp _ hv).1
  have hy := (hp _ hv).2
  apply Nat.le_trans (Finset.card_le_card (t:={ (x,y), (y,x) }) ?_)
  · simpa only [Finset.card_singleton] using Finset.card_insert_le (x,y) {(y,x)}
  rintro ⟨u,v⟩ hw
  obtain ⟨hr,he⟩ := Finset.mem_filter.mp hw
  change u*v=x*y at he
  have hu : Nat.Prime u := (hp _ hr).1
  rcases hu.dvd_mul.mp (show u∣x*y by rw [←he];exact Nat.dvd_mul_right ..) with hd|hd
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hu hx).mp hd
    obtain rfl := Nat.eq_of_mul_eq_mul_left hu.pos he
    exact Finset.mem_insert_self ..
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hu hy).mp hd
  rw [Nat.mul_comm x u] at he
  obtain rfl := Nat.eq_of_mul_eq_mul_left hu.pos he
  exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)

end A211384Rounding
#print axioms A211384Rounding.return_octave_sort
#print axioms A211384Rounding.return_octave_fiber
