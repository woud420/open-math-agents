import A211384MidAPData

/-!
# Checking both inequalities at denominator changes
-/
noncomputable section
namespace A211384AP.MidAP
set_option maxHeartbeats 70000000
set_option maxRecDepth 25000

theorem sample_2400 : ∀ n : Fin 100,
    passes (9*(2400+n.val)) && passes (10*(2400+n.val)) := by decide +kernel

theorem sample_2500 : ∀ n : Fin 100,
    passes (9*(2500+n.val)) && passes (10*(2500+n.val)) := by decide +kernel

theorem sample_2600 : ∀ n : Fin 100,
    passes (9*(2600+n.val)) && passes (10*(2600+n.val)) := by decide +kernel

theorem sample_2700 : ∀ n : Fin 100,
    passes (9*(2700+n.val)) && passes (10*(2700+n.val)) := by decide +kernel

theorem sample_2800 : ∀ n : Fin 100,
    passes (9*(2800+n.val)) && passes (10*(2800+n.val)) := by decide +kernel

theorem sample_2900 : ∀ n : Fin 100,
    passes (9*(2900+n.val)) && passes (10*(2900+n.val)) := by decide +kernel

theorem sample_3000 : ∀ n : Fin 100,
    passes (9*(3000+n.val)) && passes (10*(3000+n.val)) := by decide +kernel

theorem sample_3100 : ∀ n : Fin 100,
    passes (9*(3100+n.val)) && passes (10*(3100+n.val)) := by decide +kernel

end A211384AP.MidAP
