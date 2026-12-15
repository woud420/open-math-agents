import A211384GlobalEven113

/-!
# Excluding 113-smooth even members with prescribed divisors
-/
namespace A211384GreedyTable.Fifth
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy

private theorem even_exclude {P S D : List ℕ} {e c : ℕ} (hc : closed P S D=true) (h₁ : 1∈S)
    (hb : (S.all fun d => c*d<5000000)=true)
    (he : 5000000≤e) (hd : c∣e)
    (hp : ∀ q : ℕ, q.Prime → q∣e → q∈P)
    (ha : ∀ d∈D, ¬c*d∣e) : False := by
  obtain ⟨t,ht⟩ := hd
  have hl : 0<t := Nat.pos_of_mul_pos_left (by omega : 0<c*t)
  have h : t∈S := by
    have he' := closure hc hl h₁
      (fun q hq hd => hp q hq (hd.trans (by rw [ht];exact dvd_mul_left ..))) (by
        rw [one_mul]
        exact fun d hv hh => ha d hv (by rw [ht]; exact Nat.mul_dvd_mul_left _ hh))
    rwa [one_mul] at he'
  exact he.not_gt (ht.symm ▸ (of_decide_eq_true (List.all_eq_true.mp hb t h) : c*t<5000000))

private theorem scaled_exclude {P S D : List ℕ} {e c g : ℕ} (hc : closed P S D=true) (h₁ : 1∈S)
    (hb : (S.all fun d => c*d<5000000)=true) (hr : checks c g D=true)
    (he : 5000000≤e) (hd : c∣e) (ha : (a e).Coprime g)
    (hp : ∀ q : ℕ, q.Prime → q∣e → q∈P) : False := by
  refine even_exclude hc h₁ hb he hd hp ?_
  intro d hh hv
  obtain ⟨t,ht⟩ := hv
  rw [ht,mul_assoc] at ha
  exact avoid hr ha d hh (dvd_mul_right ..)

theorem exclude6 {e : ℕ} (he : 5000000≤e) (hs : Smooth 113 e)
    (ha : (a e).Coprime 35) : ¬6∣e :=
  fun hd => scaled_exclude evenClosed6 (by decide) evenSmall6 evenRead6 he hd ha
    (fun q hq hh => allPrime113 ⟨q,Nat.lt_succ_of_le (hs q hq hh)⟩ hq)

theorem exclude4 {e : ℕ} (he : 5000000≤e) (hs : Smooth 113 e)
    (ha : (a e).Coprime 35) : ¬4∣e := by
  intro hd
  refine even_exclude evenClosed4 (by decide) evenSmall4 he hd
    (fun q hq hh => allPrime113 ⟨q,Nat.lt_succ_of_le (hs q hq hh)⟩ hq) ?_
  have hh : ∀ d∈[683467,846683], ¬d∣e :=
    avoid (c:=1) (g:=35) (m:=e) (by decide +kernel) (by rwa [one_mul])
  intro d hh' hv
  rcases List.mem_cons.mp hh' with rfl|hx
  · have h₀ := oddExtra
    exact absurd (Nat.eq_one_of_dvd_coprimes ha (h₀.trans (term_dvd hv))
      (by decide : 5∣35)) (by decide)
  rcases List.mem_cons.mp hx with rfl|hx'
  · exact hh _ (by exact List.mem_cons_self) ((dvd_mul_left ..).trans hv)
  rcases List.mem_cons.mp hx' with rfl|hx''
  · exact hh 846683 (by decide) ((dvd_mul_left ..).trans hv)
  obtain ⟨t,ht⟩ := hv
  rw [ht,mul_assoc] at ha
  exact avoid evenRead4 ha d hx'' (dvd_mul_right ..)
where
  oddExtra : 5∣a 4121204 := by
    rw [←readTerm_eq (by decide) (by decide) extra35.1]
    exact extra35.2

theorem exclude59 {e : ℕ} (he : 5000000≤e) (hs : Smooth 113 e)
    (ha : (a e).Coprime 1547) (h₀ : ¬67∣e) (h₁ : ¬109∣e) : ¬6∣e :=
  fun hd => scaled_exclude evenClosed59 (by decide) evenSmall59 evenRead59 he hd ha
    (fun q hq hh => smallPrime59 ⟨q,Nat.lt_succ_of_le (hs q hq hh)⟩ hq
      (by change q≠67; rintro rfl; exact h₀ hh) (by change q≠109; rintro rfl; exact h₁ hh))

#print axioms exclude4
#print axioms exclude6
#print axioms exclude59
end A211384GreedyTable.Fifth
