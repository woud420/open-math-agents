import A211384AP19Sweep

/-!
# Kernel check of the packed inequalities on indices from 202500 through 209999
-/
namespace A211384AP19
set_option maxHeartbeats 200000000
set_option maxRecDepth 48000

private theorem sub_6750 : window 6750 5 := by decide +kernel
private theorem sub_6755 : window 6755 5 := by decide +kernel
private theorem sub_6760 : window 6760 5 := by decide +kernel
private theorem sub_6765 : window 6765 5 := by decide +kernel
private theorem sub_6770 : window 6770 5 := by decide +kernel
private theorem sub_6775 : window 6775 5 := by decide +kernel
private theorem sub_6780 : window 6780 5 := by decide +kernel
private theorem sub_6785 : window 6785 5 := by decide +kernel
private theorem sub_6790 : window 6790 5 := by decide +kernel
private theorem sub_6795 : window 6795 5 := by decide +kernel
private theorem sub_6800 : window 6800 5 := by decide +kernel
private theorem sub_6805 : window 6805 5 := by decide +kernel
private theorem sub_6810 : window 6810 5 := by decide +kernel
private theorem sub_6815 : window 6815 5 := by decide +kernel
private theorem sub_6820 : window 6820 5 := by decide +kernel
private theorem sub_6825 : window 6825 5 := by decide +kernel
private theorem sub_6830 : window 6830 5 := by decide +kernel
private theorem sub_6835 : window 6835 5 := by decide +kernel
private theorem sub_6840 : window 6840 5 := by decide +kernel
private theorem sub_6845 : window 6845 5 := by decide +kernel
private theorem sub_6850 : window 6850 5 := by decide +kernel
private theorem sub_6855 : window 6855 5 := by decide +kernel
private theorem sub_6860 : window 6860 5 := by decide +kernel
private theorem sub_6865 : window 6865 5 := by decide +kernel
private theorem sub_6870 : window 6870 5 := by decide +kernel
private theorem sub_6875 : window 6875 5 := by decide +kernel
private theorem sub_6880 : window 6880 5 := by decide +kernel
private theorem sub_6885 : window 6885 5 := by decide +kernel
private theorem sub_6890 : window 6890 5 := by decide +kernel
private theorem sub_6895 : window 6895 5 := by decide +kernel
private theorem sub_6900 : window 6900 5 := by decide +kernel
private theorem sub_6905 : window 6905 5 := by decide +kernel
private theorem sub_6910 : window 6910 5 := by decide +kernel
private theorem sub_6915 : window 6915 5 := by decide +kernel
private theorem sub_6920 : window 6920 5 := by decide +kernel
private theorem sub_6925 : window 6925 5 := by decide +kernel
private theorem sub_6930 : window 6930 5 := by decide +kernel
private theorem sub_6935 : window 6935 5 := by decide +kernel
private theorem sub_6940 : window 6940 5 := by decide +kernel
private theorem sub_6945 : window 6945 5 := by decide +kernel
private theorem sub_6950 : window 6950 5 := by decide +kernel
private theorem sub_6955 : window 6955 5 := by decide +kernel
private theorem sub_6960 : window 6960 5 := by decide +kernel
private theorem sub_6965 : window 6965 5 := by decide +kernel
private theorem sub_6970 : window 6970 5 := by decide +kernel
private theorem sub_6975 : window 6975 5 := by decide +kernel
private theorem sub_6980 : window 6980 5 := by decide +kernel
private theorem sub_6985 : window 6985 5 := by decide +kernel
private theorem sub_6990 : window 6990 5 := by decide +kernel
private theorem sub_6995 : window 6995 5 := by decide +kernel

theorem sweep_27 : window 6750 250 :=
  (window.add (window.add (window.add (window.add (window.add sub_6750 (window.add sub_6755 sub_6760))
    (window.add sub_6765 (window.add sub_6770 sub_6775)))
    (window.add (window.add sub_6780 (window.add sub_6785 sub_6790))
    (window.add sub_6795 (window.add sub_6800 sub_6805))))
    (window.add (window.add (window.add sub_6810 (window.add sub_6815 sub_6820))
    (window.add sub_6825 (window.add sub_6830 sub_6835)))
    (window.add (window.add sub_6840 (window.add sub_6845 sub_6850))
    (window.add (window.add sub_6855 sub_6860)
    (window.add sub_6865 sub_6870)))))
    (window.add (window.add (window.add (window.add sub_6875 (window.add sub_6880 sub_6885))
    (window.add sub_6890 (window.add sub_6895 sub_6900)))
    (window.add (window.add sub_6905 (window.add sub_6910 sub_6915))
    (window.add sub_6920 (window.add sub_6925 sub_6930))))
    (window.add (window.add (window.add sub_6935 (window.add sub_6940 sub_6945))
    (window.add sub_6950 (window.add sub_6955 sub_6960)))
    (window.add (window.add sub_6965 (window.add sub_6970 sub_6975))
    (window.add (window.add sub_6980 sub_6985)
    (window.add sub_6990 sub_6995))))))

end A211384AP19
#print axioms A211384AP19.sweep_27
