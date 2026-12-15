import A211384ProngComplete
import A211384ProngConstant

/-!
# No change of quotient under both rise bounds through p = 2,500,001
-/
namespace A211384Prong
open OMA.S_oeis_a211384 OMA.R_oeis_a211384_R1_H1_R1 A211384ABC A211384Greedy
set_option maxHeartbeats 2000000

open A211384GreedyTable.Fifth

theorem through_limit {p j : ℕ} (hp : p.Prime) (hj₁ : j≤1250000)
    (hu : Bad (p^2)) (hj : p-1=2*j)
    (hw : a (p*(p-1))+a p=a (p^2))
    (hs : scale p*(a (p*j+j)-a (p*j))≤2*a j^2)
    (hs' : a (p*j+j)-a (p*j)≤a (p-1)) :
    let v := mult 2 (p*j+j)
    v∣(mult 2 j).gcd (scale p+1) ∧ 2≤v ∧
    v*(a (p*j+j)-a (p*j))=a (p-1) ∧
      ∀ t, p*j≤t → t≤p*j+j → mult 2 t=v := by
  have hj₀ : 35≤j := by
    by_contra! h
    exact bounded _ ((Nat.pow_le_pow_left (show p≤69 by omega) 2).trans (by decide)) hu
  apply constant hp (by omega) hu hj hw
  by_contra hn
  obtain ⟨_,_,_,_,he⟩ := bracket hp (by omega) hu hj hw hn hs hs'
  apply not_factor uniform hj₀ (by omega) (by omega) hj₁
  exact ⟨scale p,by rw [Nat.sub_mul,one_mul];omega⟩

theorem dichotomy {p j : ℕ} (hp : p.Prime) (hp₁ : p≤2500001)
    (hu : Bad (p^2)) (hj : p-1=2*j)
    (hw : a (p*(p-1))+a p=a (p^2))
    (hc : (mult 2 j).Coprime (scale p+1)) :
    let rise := a (p*j+j)-a (p*j)
    2*a j^2<scale p*rise ∨ a (p-1)<rise := by
  intro rise
  by_contra! h
  obtain ⟨hd,hl,_⟩ := through_limit hp (by omega) hu hj hw h.1 h.2
  rw [hc.gcd_eq_one] at hd
  have := Nat.eq_one_of_dvd_one hd
  omega

#print axioms through_limit
#print axioms dichotomy
end A211384Prong
