import LeanFM.Drawing.Chart

/-! Tests of LeanFM.Drawing.Chart's idle-gap compression (clause selfhost.session.load). -/

namespace LeanFM.Drawing.ChartTests

open LeanFM.Drawing.Chart

-- overlapping intervals merge; only gaps longer than `over` are idle stretches
#guard idleGaps [(0, 10), (5, 20), (100, 110), (112, 120)] 5 == [(20, 100)]
#guard idleGaps [(0, 10), (5, 20), (100, 110), (112, 120)] 0 == [(20, 100), (110, 112)]
#guard idleGaps [] 1 == []

-- the warp keeps the ends, keeps order, and draws an idle stretch gapPx wide
def xs : List Float := [0, 10, 20, 60, 100, 110, 120].map (warpX 0 120 10 300 12 [(20, 100)])
#guard xs.head? == some 10 && xs.getLast? == some 310
#guard (xs.zip (xs.drop 1)).all fun (a, b) => a ≤ b
#guard let w := warpX 0 120 10 300 12 [(20, 100)]; (w 100 - w 20 - 12).abs < 0.001
-- with no gaps it is the plain linear scale
#guard (warpX 0 100 0 200 12 [] 50 - 100).abs < 0.001

end LeanFM.Drawing.ChartTests
