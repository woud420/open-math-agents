import A211384AP19Sweep

/-!
# Kernel check of the packed inequalities on indices from 172500 through 179999
-/
namespace A211384AP19
set_option maxHeartbeats 200000000
set_option maxRecDepth 48000

private theorem sub_5750 : window 5750 5 := by decide +kernel
private theorem sub_5755 : window 5755 5 := by decide +kernel
private theorem sub_5760 : window 5760 5 := by decide +kernel
private theorem sub_5765 : window 5765 5 := by decide +kernel
private theorem sub_5770 : window 5770 5 := by decide +kernel
private theorem sub_5775 : window 5775 5 := by decide +kernel
private theorem sub_5780 : window 5780 5 := by decide +kernel
private theorem sub_5785 : window 5785 5 := by decide +kernel
private theorem sub_5790 : window 5790 5 := by decide +kernel
private theorem sub_5795 : window 5795 5 := by decide +kernel
private theorem sub_5800 : window 5800 5 := by decide +kernel
private theorem sub_5805 : window 5805 5 := by decide +kernel
private theorem sub_5810 : window 5810 5 := by decide +kernel
private theorem sub_5815 : window 5815 5 := by decide +kernel
private theorem sub_5820 : window 5820 5 := by decide +kernel
private theorem sub_5825 : window 5825 5 := by decide +kernel
private theorem sub_5830 : window 5830 5 := by decide +kernel
private theorem sub_5835 : window 5835 5 := by decide +kernel
private theorem sub_5840 : window 5840 5 := by decide +kernel
private theorem sub_5845 : window 5845 5 := by decide +kernel
private theorem sub_5850 : window 5850 5 := by decide +kernel
private theorem sub_5855 : window 5855 5 := by decide +kernel
private theorem sub_5860 : window 5860 5 := by decide +kernel
private theorem sub_5865 : window 5865 5 := by decide +kernel
private theorem sub_5870 : window 5870 5 := by decide +kernel
private theorem sub_5875 : window 5875 5 := by decide +kernel
private theorem sub_5880 : window 5880 5 := by decide +kernel
private theorem sub_5885 : window 5885 5 := by decide +kernel
private theorem sub_5890 : window 5890 5 := by decide +kernel
private theorem sub_5895 : window 5895 5 := by decide +kernel
private theorem sub_5900 : window 5900 5 := by decide +kernel
private theorem sub_5905 : window 5905 5 := by decide +kernel
private theorem sub_5910 : window 5910 5 := by decide +kernel
private theorem sub_5915 : window 5915 5 := by decide +kernel
private theorem sub_5920 : window 5920 5 := by decide +kernel
private theorem sub_5925 : window 5925 5 := by decide +kernel
private theorem sub_5930 : window 5930 5 := by decide +kernel
private theorem sub_5935 : window 5935 5 := by decide +kernel
private theorem sub_5940 : window 5940 5 := by decide +kernel
private theorem sub_5945 : window 5945 5 := by decide +kernel
private theorem sub_5950 : window 5950 5 := by decide +kernel
private theorem sub_5955 : window 5955 5 := by decide +kernel
private theorem sub_5960 : window 5960 5 := by decide +kernel
private theorem sub_5965 : window 5965 5 := by decide +kernel
private theorem sub_5970 : window 5970 5 := by decide +kernel
private theorem sub_5975 : window 5975 5 := by decide +kernel
private theorem sub_5980 : window 5980 5 := by decide +kernel
private theorem sub_5985 : window 5985 5 := by decide +kernel
private theorem sub_5990 : window 5990 5 := by decide +kernel
private theorem sub_5995 : window 5995 5 := by decide +kernel

theorem sweep_23 : window 5750 250 :=
  (window.add (window.add (window.add (window.add (window.add sub_5750 (window.add sub_5755 sub_5760))
    (window.add sub_5765 (window.add sub_5770 sub_5775)))
    (window.add (window.add sub_5780 (window.add sub_5785 sub_5790))
    (window.add sub_5795 (window.add sub_5800 sub_5805))))
    (window.add (window.add (window.add sub_5810 (window.add sub_5815 sub_5820))
    (window.add sub_5825 (window.add sub_5830 sub_5835)))
    (window.add (window.add sub_5840 (window.add sub_5845 sub_5850))
    (window.add (window.add sub_5855 sub_5860)
    (window.add sub_5865 sub_5870)))))
    (window.add (window.add (window.add (window.add sub_5875 (window.add sub_5880 sub_5885))
    (window.add sub_5890 (window.add sub_5895 sub_5900)))
    (window.add (window.add sub_5905 (window.add sub_5910 sub_5915))
    (window.add sub_5920 (window.add sub_5925 sub_5930))))
    (window.add (window.add (window.add sub_5935 (window.add sub_5940 sub_5945))
    (window.add sub_5950 (window.add sub_5955 sub_5960)))
    (window.add (window.add sub_5965 (window.add sub_5970 sub_5975))
    (window.add (window.add sub_5980 sub_5985)
    (window.add sub_5990 sub_5995))))))

end A211384AP19
#print axioms A211384AP19.sweep_23
