import A211384Track22FiniteReturnSilentBound

/-!
# Parity certificates for an omitted odd prime on the opposite side
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def returnSilentRightSheet (f : Nat → Nat) : Prop :=
  (List.range 181).all (fun r=>decide (
    Nat.Prime r → 2<r → (f (r*2)/3)%2 = 1 → (f (r*3)/4)%2 = 1 →
      (f (r*6)/12)%2 = 1 → r=43))=true ∧
  2∣(f (43*4)/6) ∧ 2∣(f (43*5)/7) ∧ 2∣(f (43*7)/13) ∧ 2∣(f (43*9)/20) ∧
  2∣(f (2*9)/20) ∧ 2∣(f (2*15)/56) ∧ 2∣(f (2*21)/156)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 180000000 in
theorem return_silent_right_certificate : returnSilentRightSheet (psget (pscompute 2866)) := by
  unfold returnSilentRightSheet
  decide +kernel

end A211384Rounding
#print axioms A211384Rounding.return_silent_right_certificate
