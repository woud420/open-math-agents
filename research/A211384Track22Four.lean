import A211384Track22Cubes

/-!
# Excluding high powers at odd prime factors of low indices
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w : Nat}


theorem prime_four_three (hp : IsPrime p) (hn : p≠3) : p^4%3=1 := by
  have hl : ¬3∣p := fun hd => hn ((hp.factors _ hd).resolve_left (by decide)).symm
  rw [Nat.pow_mod]
  have h : p%3=1 ∨ p%3=2 := by omega
  rcases h with he|he <;> rw [he] <;> decide

theorem prime_four_five (hp : IsPrime p) (hn : p≠5) : p^4%5=1 := by
  have hl : ¬5∣p := fun hd => hn ((hp.factors _ hd).resolve_left (by decide)).symm
  rw [Nat.pow_mod]
  have h : p%5=1 ∨ p%5=2 ∨ p%5=3 ∨ p%5=4 := by omega
  rcases h with he|he|he|he <;> rw [he] <;> decide

theorem Prior.multiple_four (h : Prior n) (hp : IsPrime p) (ho : 3≤p)
    (he : j+1=4*k) (hl : 2*(p*p^j)<n) (hw : 20≤p^j)
    (ha : Q 2 (p^j)≤b) (hb : Q 2 (p*p^j)≤b) (hg : b<Q 3 (p^j)) :
    ∃ u, p^j≤5*u ∧ Q 3 u≤b*b := by
  have hc := back_power hp ho hb hg
  have hh := Nat.mul_le_mul_right (p^j) ho
  have hu : ∃ u, p*p^j-1≤5*u ∧ 5*u≤p*p^j ∧ Q 2 u≤b := by
    by_cases he' : p=5
    · exact ⟨p^j,by rw [he'];omega,by rw [he'];omega,ha⟩
    have hm : (p*p^j)%5=1 := by
      rw [←Nat.pow_succ',Nat.succ_eq_add_one,he,Nat.pow_mul,Nat.pow_mod,prime_four_five hp he',Nat.one_pow]
    have hd : 5∣p*p^j-1 := by omega
    exact ⟨(p*p^j-1)/5,by omega,by omega,h.low_div hd (by decide)
      (by omega) (by omega) hc⟩
  have hv : ∃ v, p*p^j-1≤3*v ∧ 3*v≤p*p^j ∧ Q 2 v≤b := by
    by_cases he' : p=3
    · exact ⟨p^j,by rw [he'];omega,by rw [he'];omega,ha⟩
    have hm : (p*p^j)%3=1 := by
      rw [←Nat.pow_succ',Nat.succ_eq_add_one,he,Nat.pow_mul,Nat.pow_mod,prime_four_three hp he',Nat.one_pow]
    have hd : 3∣p*p^j-1 := by omega
    exact ⟨(p*p^j-1)/3,by omega,by omega,h.low_div hd (by decide)
      (by omega) (by omega) hc⟩
  obtain ⟨u,hu,hu',hu''⟩ := hu
  obtain ⟨v,hv,hv',hv''⟩ := hv
  exact ⟨u,by omega,low_thirds (by omega) hu hu' hv hv' hu'' hv''⟩

end A211384Rounding
#print axioms A211384Rounding.prime_four_three
#print axioms A211384Rounding.prime_four_five
#print axioms A211384Rounding.Prior.multiple_four
