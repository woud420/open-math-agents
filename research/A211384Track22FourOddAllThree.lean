import A211384Track22FourOddSupport

/-!
# A uniform bound with three distinct odd prime divisors and arbitrary multiplicities
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s l : Nat}

theorem AboveTwo.fo_all_three (hg : AboveTwo) (b c : Nat) :
    ∃ w, ∀ n p q r x, Prior n → IsPrime p → IsPrime q → IsPrime r →
      3≤p → p<q → q<r → 0<x → FoSupported p q r x →
      w≤p*(q*(r*x)) → 2*(p*(q*(r*x)))<n → Q 2 (p*(q*(r*x)))≤b →
      c*modulus (p*(q*(r*x)))<a (p*(q*(r*x))) := by
  obtain ⟨l,hl⟩ := hg.fo_three_second b c
  obtain ⟨s,hs⟩ := hg.odd_small b c
  obtain ⟨v,hv⟩ := hg.fo_far_bound (b+c) l
  obtain ⟨w,hw'⟩ := hg.fo_small_part b l
  obtain ⟨u,hu⟩ := hg.third_large (b+c) (l*(l*w)+1)
  obtain ⟨d,hd⟩ := hg.fo_far_square (b+c) (l+w)
  obtain ⟨t,ht⟩ := hg.triples.cube_bound b
  obtain ⟨j,hj'⟩ := hg.triples.large_factor b (l+v+d+t)
  refine ⟨u+s+j+1,?_⟩
  intro n p q r x h hp hq hr ho hi hj hx hf ht' hn hc
  apply Nat.lt_of_not_ge
  intro hm
  have hw := hl n p q r x h hp hq hr ho hi hj (by omega) hf hn hc hm
  have hb : 7≤p := by
    apply Nat.le_of_not_lt
    intro h₂
    have h₃ := odd_prime_not_even hp ho
    have hd : 3∣p*(q*(r*x)) ∨ 5∣p*(q*(r*x)) := by
      rcases (by omega : p=3 ∨ p=5) with he'|he' <;> subst p
      · exact .inl (Nat.dvd_mul_right ..)
      · exact .inr (Nat.dvd_mul_right ..)
    exact Nat.not_le_of_lt (hs n _ h (by omega) hn (fo_odd hp hq hr ho hi hj hf) hd hc) hm
  have hm' := Nat.le_trans hm (Nat.mul_le_mul_right _ (by omega : c≤b+c))
  have hO := fo_odd hp hq hr ho hi hj hf
  have hE := hf.extend hp hq hr
  obtain ⟨i,hi',h₁,h₂⟩ := hj' n _ h (by omega) hn hO hc
  have h₃ := hE i hi' h₁
  have h₄ : l+v+d+t≤r := by omega
  have hS := hw' n _ p q r h hi hw hE (by omega) hO hn hc
  by_cases he' : r∣x
  · obtain ⟨z,hz⟩ := he'
    subst x
    have hz' : ¬r∣z := by
      intro hr'
      obtain ⟨a',ha'⟩ := hr'
      have hd' : r^3∣p*(q*(r*(r*z))) := ⟨p*(q*a'),by rw [ha',Nat.pow_succ,Nat.pow_two];ac_rfl⟩
      have := ht n _ _ h hr hO hd' hn hc
      omega
    have hd' : z∣p*(q*(r*(r*z))) := ⟨p*(q*(r*r)),by ac_rfl⟩
    have hlz := hS z hd' hz'
    by_cases he'' : z=1
    · rw [he'',Nat.mul_one] at hn hc hm'
      have := hv n p q r h hp hq hr hb hi (by omega) hj hn (by omega) hm'
      omega
    have hoz : ¬2∣z := fun he => hO (Nat.dvd_trans he hd')
    have := hd n p q r z h hp hq hr hb hi (by omega) hj (by omega) (by omega)
      hf hn (by omega) hm'
    omega
  have hL := hS x ⟨p*(q*r),by ac_rfl⟩ he'
  obtain ⟨d',t',hd',he₁,he₂,he₃,he₄⟩ := hu n _ p q h (by omega) hn (by omega) hm' hp hq hi
    (Nat.dvd_mul_right ..) (Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_right ..) _)
  have he₅ := hE d' hd' ⟨t',he₁⟩
  have he₆ : d'=r := by omega
  subst d'
  have h₆ := Nat.mul_left_cancel (by omega : 0<r)
    (show r*(p*(q*x))=r*t' by rw [←he₁];ac_rfl)
  have := Nat.mul_le_mul (by omega : p≤l) (Nat.mul_le_mul (by omega : q≤l) (by omega : x≤w))
  omega

end A211384Rounding
#print axioms A211384Rounding.AboveTwo.fo_all_three
