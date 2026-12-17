import A211384Dyn19Jumps
import A211384Six18Scanned
import A211384Six18Count

/-!
# A long interval of large doubling quotients following one small value
-/
namespace A211384Dyn19
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1
open A211384ABC A211384Greedy A211384Global A211384Edge18
set_option maxHeartbeats 3000000
variable {m z k C r t x y : ℕ}

theorem rebound (hm : 2^127≤ m) (hz : 18*m≤5*z)
    (hb : a (9*m/5)≤2*a m) : 50000*a m<a z := by
  obtain ⟨f,hf⟩ := A211384Six18.supply A211384Six18.scanned hm (k:=100001) (by decide)
  have hm₀ : 2≤ m := (by decide : 2≤2^127).trans hm
  have h₀ (i : Fin 100001) :
      (f i).Prime ∧ m<f i ∧ 3*f i<z ∧
      2∣a ((3*f i-1)/2) ∧ 2∣a ((3*f i-1)/2-1) ∧ a ((3*f i-1)/2)≤2*a m := by
    obtain ⟨hp,hl,ht,hc⟩ := hf i
    exact ⟨hp,hl,by omega,(by decide +kernel : 2∣a 8).trans (term_dvd (by omega)),
      (by decide : 2∣a 3).trans (term_dvd (by omega)),
      (increasing.monotone (by omega)).trans hb⟩
  have := jumps hm₀ (by decide) (by decide) f h₀
  omega

theorem group (hm : 2^127≤ m) (hv : mult 2 m=2)
    (hl : 9*m≤5*y) (hu : y≤2*m) : 25000< mult 2 y := by
  have hb : a (2*m)=2*a m := by rw [mult_eq,hv]
  have ht := rebound (m:=m) (z:=2*y) hm (by omega)
    ((increasing.monotone (by omega)).trans_eq hb)
  have := increasing.monotone hu
  exact Nat.lt_of_mul_lt_mul_right (show 25000*a y< mult 2 y*a y by rw [←mult_eq];omega)

end A211384Dyn19
#print axioms A211384Dyn19.rebound
#print axioms A211384Dyn19.group
