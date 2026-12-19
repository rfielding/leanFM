import PrismExamples.Proofs.WlanTable

/-! # wlan: the kernel's check of the abstract states, part 3 of 4

For `Proofs/Wlan.lean`: the table's rows 10 to 14 (`rows10` .. `rows14`), in slices of 100,
each its own kernel check (`decide +kernel`). The check is split over 4 files so that no one Lean process
holds the kernel's work for all of them. -/

namespace PrismExamples.Proofs.Wlan
open LeanFM.Probabilistic LeanFM.Probabilistic.Exact.Mdp PrismExamples.Wlan

theorem slice10_0 : ((rows10.drop 0).take 100).all rowOk = true := by decide +kernel
theorem slice10_1 : ((rows10.drop 100).take 100).all rowOk = true := by decide +kernel
theorem slice10_2 : ((rows10.drop 200).take 100).all rowOk = true := by decide +kernel
theorem slice10_3 : ((rows10.drop 300).take 100).all rowOk = true := by decide +kernel
theorem chunk10 : rows10.all rowOk = true :=
  all_of_drop (all_drop_step 0 100 slice10_0 (all_drop_step 100 100 slice10_1
    (all_drop_step 200 100 slice10_2 (all_drop_step 300 100 slice10_3 (all_drop_end 400 (by decide +kernel))))))

theorem slice11_0 : ((rows11.drop 0).take 100).all rowOk = true := by decide +kernel
theorem slice11_1 : ((rows11.drop 100).take 100).all rowOk = true := by decide +kernel
theorem slice11_2 : ((rows11.drop 200).take 100).all rowOk = true := by decide +kernel
theorem slice11_3 : ((rows11.drop 300).take 100).all rowOk = true := by decide +kernel
theorem chunk11 : rows11.all rowOk = true :=
  all_of_drop (all_drop_step 0 100 slice11_0 (all_drop_step 100 100 slice11_1
    (all_drop_step 200 100 slice11_2 (all_drop_step 300 100 slice11_3 (all_drop_end 400 (by decide +kernel))))))

theorem slice12_0 : ((rows12.drop 0).take 100).all rowOk = true := by decide +kernel
theorem slice12_1 : ((rows12.drop 100).take 100).all rowOk = true := by decide +kernel
theorem slice12_2 : ((rows12.drop 200).take 100).all rowOk = true := by decide +kernel
theorem slice12_3 : ((rows12.drop 300).take 100).all rowOk = true := by decide +kernel
theorem chunk12 : rows12.all rowOk = true :=
  all_of_drop (all_drop_step 0 100 slice12_0 (all_drop_step 100 100 slice12_1
    (all_drop_step 200 100 slice12_2 (all_drop_step 300 100 slice12_3 (all_drop_end 400 (by decide +kernel))))))

theorem slice13_0 : ((rows13.drop 0).take 100).all rowOk = true := by decide +kernel
theorem slice13_1 : ((rows13.drop 100).take 100).all rowOk = true := by decide +kernel
theorem slice13_2 : ((rows13.drop 200).take 100).all rowOk = true := by decide +kernel
theorem slice13_3 : ((rows13.drop 300).take 100).all rowOk = true := by decide +kernel
theorem chunk13 : rows13.all rowOk = true :=
  all_of_drop (all_drop_step 0 100 slice13_0 (all_drop_step 100 100 slice13_1
    (all_drop_step 200 100 slice13_2 (all_drop_step 300 100 slice13_3 (all_drop_end 400 (by decide +kernel))))))

theorem slice14_0 : ((rows14.drop 0).take 100).all rowOk = true := by decide +kernel
theorem slice14_1 : ((rows14.drop 100).take 100).all rowOk = true := by decide +kernel
theorem slice14_2 : ((rows14.drop 200).take 100).all rowOk = true := by decide +kernel
theorem slice14_3 : ((rows14.drop 300).take 100).all rowOk = true := by decide +kernel
theorem chunk14 : rows14.all rowOk = true :=
  all_of_drop (all_drop_step 0 100 slice14_0 (all_drop_step 100 100 slice14_1
    (all_drop_step 200 100 slice14_2 (all_drop_step 300 100 slice14_3 (all_drop_end 400 (by decide +kernel))))))

end PrismExamples.Proofs.Wlan
