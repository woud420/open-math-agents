import A211384Track22InterpPackThirtySeven

/-!
# Numerical bounds for the first 69 bases and for four comparison quotients
-/
namespace A211384Rounding

variable {x y z i j d b c k m p q u v t r n w s : Nat}

def returnSheet (f : Nat → Nat) : Prop :=
  2400*f 570 ≤ f 1140 ∧ 43000*f 1389 ≤ f 2778 ∧
  8292284*f 924 ≤ f 2772 ∧ 30000000*f 573 ≤ f 2865 ∧
  (List.range 1140).all (fun i=>decide (26≤i → f i≤2*f (i-1)))=true ∧
  (List.range 70).all (fun i=>decide (f (2*i)≤33*f i ∧ f (4*i)≤2400*f i ∧
    f (6*i)≤43000*f i ∧ f (5*i)≤8288*f i ∧ f (12*i)≤30000000*f i ∧
    f (37*i)≤8292284^2*f i))=true

set_option maxRecDepth 50000 in
set_option maxHeartbeats 180000000 in
theorem return_certificate : returnSheet (psget (pscompute 2866)) := by
  unfold returnSheet
  decide +kernel

end A211384Rounding
#print axioms A211384Rounding.return_certificate
