import A211384MidAPData

/-!
# Checking both inequalities at denominator changes
-/
noncomputable section
namespace A211384AP.MidAP
set_option maxHeartbeats 70000000
set_option maxRecDepth 25000

theorem sample_5600 : ∀ n : Fin 100,
    passes (9*(5600+n.val)) && passes (10*(5600+n.val)) := by decide +kernel

theorem sample_5700 : ∀ n : Fin 100,
    passes (9*(5700+n.val)) && passes (10*(5700+n.val)) := by decide +kernel

theorem sample_5800 : ∀ n : Fin 100,
    passes (9*(5800+n.val)) && passes (10*(5800+n.val)) := by decide +kernel

theorem sample_5900 : ∀ n : Fin 100,
    passes (9*(5900+n.val)) && passes (10*(5900+n.val)) := by decide +kernel

theorem sample_6000 : ∀ n : Fin 100,
    passes (9*(6000+n.val)) && passes (10*(6000+n.val)) := by decide +kernel

theorem sample_6100 : ∀ n : Fin 100,
    passes (9*(6100+n.val)) && passes (10*(6100+n.val)) := by decide +kernel

theorem sample_6200 : ∀ n : Fin 100,
    passes (9*(6200+n.val)) && passes (10*(6200+n.val)) := by decide +kernel

theorem sample_6300 : ∀ n : Fin 100,
    passes (9*(6300+n.val)) && passes (10*(6300+n.val)) := by decide +kernel

end A211384AP.MidAP
