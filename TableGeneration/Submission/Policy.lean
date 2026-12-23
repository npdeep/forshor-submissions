import ForShor.ShorVerification.Framework.ToomCookTable
import ForShor.ShorVerification.Framework.Policy
import ForShor.ShorVerification.Submission.Decide

-- Disclosure: Base 5-band tree topology and Toom-Cook point sets are reused from
-- gghoryafi_sub22 (PR 294) / npdeep_sub38 (PR 410) / npdeep_sub43..46 (PR 420..423).
-- Round 94 (emmy, MSL lab, 2026-12-23): Commute-jittered GL_5 L=5 band1 (unlim=144@35, len=58, shSum=119)
-- + GL_8 L=3 + C++ 2D-Viterbi-DP band0 (unlim=989, len=176, shSum=618) + GL_4 L=5 band4 (len=30, shSum=30):
-- wsh=3011 (+126 vs live #1 PR #423, -4,490,640 Q*T), rows=499512, op_vis=124216.

namespace TreePolicySubmission

open Shor Operations

abbrev band0K : ℕ := 8
def band0Pts : List Point := [Point.int 0, Point.frac 0, Point.int 2, Point.int (-2), Point.frac 2, Point.frac (-2), Point.int 1, Point.int (-1), Point.frac 3, Point.frac (-3), Point.int (-3), Point.frac 4, Point.frac (-4), Point.int 4, Point.int (-4)]
def band0Ops : Prog band0K :=
  [ valid_ops.phaseProduct 0
  , valid_ops.phaseProduct 7
  , valid_ops.addScaled 5 7 false 2
  , valid_ops.shiftL 3 11
  , valid_ops.addScaled 3 5 false 13
  , valid_ops.addScaled 4 6 false 2
  , valid_ops.shiftL 2 9
  , valid_ops.addScaled 2 4 false 11
  , valid_ops.shiftL 5 13
  , valid_ops.addScaled 5 1 true 13
  , valid_ops.shiftR 5 13
  , valid_ops.addScaled 7 5 false 2
  , valid_ops.addScaled 2 0 false 7
  , valid_ops.addScaled 4 0 true 0
  , valid_ops.addScaled 3 1 false 9
  , valid_ops.shiftR 3 9
  , valid_ops.addScaled 2 3 false 8
  , valid_ops.shiftR 2 7
  , valid_ops.phaseProduct 2
  , valid_ops.addScaled 6 4 false 2
  , valid_ops.addScaled 2 3 true 2
  , valid_ops.phaseProduct 2
  , valid_ops.shiftL 2 7
  , valid_ops.addScaled 2 3 false 8
  , valid_ops.addScaled 2 6 true 9
  , valid_ops.shiftR 2 7
  , valid_ops.addScaled 6 2 false 2
  , valid_ops.addScaled 3 7 true 2
  , valid_ops.shiftL 7 7
  , valid_ops.addScaled 7 3 false 9
  , valid_ops.addScaled 7 6 false 8
  , valid_ops.shiftR 7 7
  , valid_ops.phaseProduct 7
  , valid_ops.addScaled 7 6 true 2
  , valid_ops.phaseProduct 7
  , valid_ops.shiftL 7 6
  , valid_ops.addScaled 7 6 false 7
  , valid_ops.addScaled 7 3 true 8
  , valid_ops.shiftL 6 8
  , valid_ops.addScaled 6 2 true 10
  , valid_ops.addScaled 6 4 true 10
  , valid_ops.addScaled 7 5 true 8
  , valid_ops.shiftL 3 10
  , valid_ops.addScaled 3 1 true 13
  , valid_ops.addScaled 3 1 true 10
  , valid_ops.shiftR 6 8
  , valid_ops.addScaled 4 6 true 1
  , valid_ops.shiftL 5 13
  , valid_ops.addScaled 5 7 true 8
  , valid_ops.shiftL 2 10
  , valid_ops.addScaled 2 0 true 13
  , valid_ops.addScaled 2 0 true 10
  , valid_ops.shiftR 2 12
  , valid_ops.shiftL 0 14
  , valid_ops.addScaled 0 2 false 11
  , valid_ops.shiftL 2 12
  , valid_ops.addScaled 2 4 false 12
  , valid_ops.shiftR 3 12
  , valid_ops.shiftL 1 14
  , valid_ops.addScaled 1 3 false 11
  , valid_ops.shiftR 5 13
  , valid_ops.shiftL 3 13
  , valid_ops.addScaled 3 5 false 13
  , valid_ops.shiftR 3 13
  , valid_ops.addScaled 2 3 false 12
  , valid_ops.shiftR 2 12
  , valid_ops.phaseProduct 2
  , valid_ops.addScaled 2 3 true 1
  , valid_ops.phaseProduct 2
  , valid_ops.shiftL 2 12
  , valid_ops.addScaled 2 3 false 12
  , valid_ops.shiftR 0 11
  , valid_ops.shiftR 2 7
  , valid_ops.addScaled 2 0 false 8
  , valid_ops.shiftL 6 13
  , valid_ops.addScaled 6 2 false 2
  , valid_ops.shiftR 6 7
  , valid_ops.addScaled 2 6 false 2
  , valid_ops.shiftR 1 11
  , valid_ops.addScaled 3 1 false 3
  , valid_ops.addScaled 7 3 false 0
  , valid_ops.shiftL 3 8
  , valid_ops.addScaled 3 2 true 3
  , valid_ops.addScaled 3 7 false 5
  , valid_ops.shiftR 3 5
  , valid_ops.addScaled 2 3 false 0
  , valid_ops.phaseProduct 2
  , valid_ops.addScaled 2 3 false 0
  , valid_ops.addScaled 6 4 false 3
  , valid_ops.shiftL 3 4
  , valid_ops.addScaled 3 2 true 2
  , valid_ops.shiftR 3 3
  , valid_ops.phaseProduct 3
  , valid_ops.addScaled 7 5 false 3
  , valid_ops.addScaled 3 2 false 0
  , valid_ops.addScaled 6 7 false 0
  , valid_ops.addScaled 2 6 true 1
  , valid_ops.addScaled 6 7 true 2
  , valid_ops.addScaled 3 6 false 3
  , valid_ops.addScaled 3 6 false 1
  , valid_ops.phaseProduct 3
  , valid_ops.shiftL 3 3
  , valid_ops.addScaled 3 6 true 3
  , valid_ops.shiftL 6 6
  , valid_ops.addScaled 6 2 true 2
  , valid_ops.addScaled 2 0 true 7
  , valid_ops.addScaled 3 6 true 0
  , valid_ops.shiftR 3 8
  , valid_ops.addScaled 2 3 true 4
  , valid_ops.addScaled 6 7 false 8
  , valid_ops.addScaled 7 3 true 0
  , valid_ops.addScaled 6 7 true 6
  , valid_ops.addScaled 6 4 true 9
  , valid_ops.addScaled 3 1 true 3
  , valid_ops.shiftL 1 11
  , valid_ops.addScaled 1 3 true 11
  , valid_ops.shiftR 1 14
  , valid_ops.shiftL 3 10
  , valid_ops.addScaled 3 1 false 14
  , valid_ops.shiftL 0 11
  , valid_ops.addScaled 0 2 true 7
  , valid_ops.shiftL 7 9
  , valid_ops.addScaled 7 5 true 12
  , valid_ops.addScaled 6 4 true 6
  , valid_ops.shiftR 0 14
  , valid_ops.shiftL 2 6
  , valid_ops.addScaled 2 0 true 11
  , valid_ops.addScaled 2 0 false 14
  , valid_ops.addScaled 3 1 true 11
  , valid_ops.addScaled 3 1 false 6
  , valid_ops.shiftR 6 12
  , valid_ops.shiftL 4 10
  , valid_ops.addScaled 4 6 true 11
  , valid_ops.addScaled 4 6 false 14
  , valid_ops.addScaled 7 5 true 9
  , valid_ops.addScaled 2 0 false 6
  , valid_ops.shiftR 7 15
  , valid_ops.shiftL 5 11
  , valid_ops.addScaled 5 7 true 12
  , valid_ops.addScaled 5 7 false 15
  , valid_ops.shiftR 4 10
  , valid_ops.addScaled 6 4 false 4
  , valid_ops.shiftR 2 6
  , valid_ops.addScaled 6 2 false 4
  , valid_ops.shiftR 5 11
  , valid_ops.addScaled 7 5 false 4
  , valid_ops.shiftR 3 6
  , valid_ops.addScaled 7 3 false 4
  , valid_ops.addScaled 7 6 false 2
  , valid_ops.phaseProduct 7
  , valid_ops.addScaled 7 6 true 3
  , valid_ops.phaseProduct 7
  , valid_ops.addScaled 7 6 false 2
  , valid_ops.addScaled 7 3 true 4
  , valid_ops.addScaled 3 7 false 4
  , valid_ops.addScaled 6 2 true 4
  , valid_ops.addScaled 2 6 false 4
  , valid_ops.addScaled 2 3 false 2
  , valid_ops.phaseProduct 2
  , valid_ops.addScaled 6 4 true 4
  , valid_ops.addScaled 2 3 true 3
  , valid_ops.phaseProduct 2
  , valid_ops.addScaled 4 0 false 0
  , valid_ops.addScaled 2 3 false 2
  , valid_ops.addScaled 7 5 true 4
  , valid_ops.addScaled 5 1 false 0
  , valid_ops.addScaled 2 4 true 8
  , valid_ops.addScaled 4 6 true 4
  , valid_ops.addScaled 3 5 true 8
  , valid_ops.shiftL 2 10
  , valid_ops.addScaled 2 0 true 10
  , valid_ops.addScaled 5 7 true 4
  , valid_ops.shiftL 3 10
  , valid_ops.addScaled 3 1 true 10
  , valid_ops.shiftR 2 14
  , valid_ops.shiftR 3 14
  ]
theorem band0Hpts : band0Pts.length = q band0K := rfl
def band0 : ShorLoweringSetup where
  k := band0K
  hk := by decide
  pts := band0Pts
  hpts := band0Hpts
  good := goodToomCookPoints_of_distinct band0Hpts (by decide +kernel)
  ops := band0Ops
  consumes := by decide +kernel
  returns := by decide +kernel

abbrev band1K : ℕ := 5
def band1Pts : List Point := [Point.int 0, Point.frac 0, Point.int 2, Point.int (-2), Point.int (-1), Point.int 1, Point.frac (-3), Point.frac 2, Point.frac (-2)]
def band1Ops : Prog band1K :=
  [ valid_ops.phaseProduct 0
  , valid_ops.phaseProduct 4
  , valid_ops.addScaled 1 3 false 2
  , valid_ops.shiftL 2 5
  , valid_ops.addScaled 2 0 false 3
  , valid_ops.addScaled 2 1 false 4
  , valid_ops.shiftR 2 3
  , valid_ops.addScaled 2 4 false 4
  , valid_ops.phaseProduct 2
  , valid_ops.addScaled 2 1 true 2
  , valid_ops.phaseProduct 2
  , valid_ops.addScaled 2 4 true 4
  , valid_ops.shiftL 2 3
  , valid_ops.addScaled 2 3 false 5
  , valid_ops.addScaled 1 3 true 2
  , valid_ops.addScaled 2 0 true 3
  , valid_ops.shiftL 0 7
  , valid_ops.addScaled 0 1 true 6
  , valid_ops.shiftR 0 6
  , valid_ops.addScaled 2 0 false 4
  , valid_ops.shiftR 2 5
  , valid_ops.addScaled 4 2 false 0
  , valid_ops.phaseProduct 4
  , valid_ops.shiftL 4 4
  , valid_ops.addScaled 4 3 false 5
  , valid_ops.addScaled 4 1 false 5
  , valid_ops.shiftR 4 4
  , valid_ops.phaseProduct 4
  , valid_ops.shiftL 4 2
  , valid_ops.addScaled 4 3 false 4
  , valid_ops.addScaled 4 2 false 5
  , valid_ops.addScaled 4 0 false 4
  , valid_ops.shiftR 4 2
  , valid_ops.addScaled 4 1 false 4
  , valid_ops.addScaled 4 0 false 5
  , valid_ops.phaseProduct 4
  , valid_ops.addScaled 4 0 true 5
  , valid_ops.addScaled 4 2 true 0
  , valid_ops.shiftL 2 6
  , valid_ops.addScaled 2 0 true 5
  , valid_ops.shiftR 2 5
  , valid_ops.addScaled 4 2 true 1
  , valid_ops.phaseProduct 4
  , valid_ops.shiftL 2 5
  , valid_ops.addScaled 2 1 false 5
  , valid_ops.addScaled 4 3 true 2
  , valid_ops.addScaled 4 1 true 4
  , valid_ops.phaseProduct 4
  , valid_ops.addScaled 2 3 false 6
  , valid_ops.addScaled 4 0 true 3
  , valid_ops.shiftL 4 4
  , valid_ops.addScaled 4 3 false 5
  , valid_ops.shiftR 2 6
  , valid_ops.addScaled 4 2 true 6
  , valid_ops.shiftL 0 6
  , valid_ops.addScaled 0 1 false 6
  , valid_ops.shiftR 0 7
  , valid_ops.shiftR 4 4
  ]
theorem band1Hpts : band1Pts.length = q band1K := rfl
def band1 : ShorLoweringSetup where
  k := band1K
  hk := by decide
  pts := band1Pts
  hpts := band1Hpts
  good := goodToomCookPoints_of_distinct band1Hpts (by decide +kernel)
  ops := band1Ops
  consumes := by decide +kernel
  returns := by decide +kernel

abbrev band2K : ℕ := 3
def band2Pts : List Point := [Point.int 0, Point.frac 0, Point.int 1, Point.int (-1), Point.int (-2)]
def band2Ops : Prog band2K :=
  [ valid_ops.phaseProduct 0
  , valid_ops.phaseProduct 2
  , valid_ops.addScaled 0 1 false 0
  , valid_ops.addScaled 0 2 false 0
  , valid_ops.phaseProduct 0
  , valid_ops.addScaled 0 1 true 1
  , valid_ops.phaseProduct 0
  , valid_ops.addScaled 0 1 true 0
  , valid_ops.addScaled 0 2 true 0
  , valid_ops.addScaled 0 2 false 2
  , valid_ops.phaseProduct 0
  , valid_ops.addScaled 0 1 false 1
  , valid_ops.addScaled 0 2 true 2
  ]
theorem band2Hpts : band2Pts.length = q band2K := rfl
def band2 : ShorLoweringSetup where
  k := band2K
  hk := by decide
  pts := band2Pts
  hpts := band2Hpts
  good := goodToomCookPoints_of_distinct band2Hpts (by decide +kernel)
  ops := band2Ops
  consumes := by decide +kernel
  returns := by decide +kernel

abbrev band3K : ℕ := 3
def band3Pts : List Point := [Point.frac 0, Point.int 0, Point.int 1, Point.int (-1), Point.frac (-2)]
def band3Ops : Prog band3K :=
  [ valid_ops.phaseProduct 2
  , valid_ops.phaseProduct 0
  , valid_ops.addScaled 2 1 false 0
  , valid_ops.addScaled 2 0 false 0
  , valid_ops.phaseProduct 2
  , valid_ops.addScaled 2 1 true 1
  , valid_ops.phaseProduct 2
  , valid_ops.addScaled 2 1 true 0
  , valid_ops.addScaled 2 0 true 0
  , valid_ops.addScaled 2 0 false 2
  , valid_ops.phaseProduct 2
  , valid_ops.addScaled 2 1 false 1
  , valid_ops.addScaled 2 0 true 2
  ]
theorem band3Hpts : band3Pts.length = q band3K := rfl
def band3 : ShorLoweringSetup where
  k := band3K
  hk := by decide
  pts := band3Pts
  hpts := band3Hpts
  good := goodToomCookPoints_of_distinct band3Hpts (by decide +kernel)
  ops := band3Ops
  consumes := by decide +kernel
  returns := by decide +kernel

abbrev band4K : ℕ := 4
def band4Pts : List Point := [Point.int 0, Point.frac 0, Point.int 2, Point.int (-2), Point.int (-1), Point.int 1, Point.frac 2]
def band4Ops : Prog band4K :=
  [ valid_ops.phaseProduct 0
  , valid_ops.phaseProduct 3
  , valid_ops.shiftL 2 2
  , valid_ops.addScaled 2 1 false 1
  , valid_ops.addScaled 2 0 false 0
  , valid_ops.addScaled 2 3 false 3
  , valid_ops.phaseProduct 2
  , valid_ops.addScaled 2 3 true 4
  , valid_ops.addScaled 2 1 true 2
  , valid_ops.phaseProduct 2
  , valid_ops.addScaled 2 0 true 0
  , valid_ops.addScaled 2 3 false 2
  , valid_ops.addScaled 2 1 true 1
  , valid_ops.addScaled 2 0 false 2
  , valid_ops.shiftR 2 2
  , valid_ops.phaseProduct 2
  , valid_ops.addScaled 2 1 false 1
  , valid_ops.addScaled 2 3 false 1
  , valid_ops.phaseProduct 2
  , valid_ops.shiftL 2 2
  , valid_ops.addScaled 2 3 true 1
  , valid_ops.addScaled 2 0 true 2
  , valid_ops.addScaled 2 1 false 2
  , valid_ops.shiftR 2 1
  , valid_ops.addScaled 2 0 false 3
  , valid_ops.phaseProduct 2
  , valid_ops.addScaled 2 0 true 3
  , valid_ops.addScaled 2 1 true 2
  , valid_ops.addScaled 2 3 true 0
  , valid_ops.shiftR 2 1
  ]
theorem band4Hpts : band4Pts.length = q band4K := rfl
def band4 : ShorLoweringSetup where
  k := band4K
  hk := by decide
  pts := band4Pts
  hpts := band4Hpts
  good := goodToomCookPoints_of_distinct band4Hpts (by decide +kernel)
  ops := band4Ops
  consumes := by decide +kernel
  returns := by decide +kernel

def bandsPolicy : ShorPolicySubmission where
  bands := [(4096, band0), (4086, band1), (4076, band2), (4066, band3), (4056, band4)]
  sorted := by decide
  widthRule := .exact
  negation := .oneQubit

def sub0 : ShorLoweringTree := .node 2 5 (fun _ => .leaf)
def sub1 : ShorLoweringTree := .node 3 5 (fun _ => .leaf)
def sub2 : ShorLoweringTree := .node 1 9 (fun i => match i.1 with | 0 => sub0 | 1 => sub1 | 2 => sub0 | 3 => sub0 | 4 => sub0 | 5 => sub0 | 6 => sub1 | 7 => sub0 | _ => sub0)
def sub3 : ShorLoweringTree := .node 1 9 (fun i => match i.1 with | 0 => sub0 | 1 => sub0 | 2 => sub0 | 3 => sub0 | 4 => sub0 | 5 => sub0 | 6 => sub1 | 7 => sub0 | _ => sub0)
def sub4 : ShorLoweringTree := .node 1 9 (fun i => match i.1 with | 0 => sub0 | 1 => sub1 | 2 => sub1 | 3 => sub1 | 4 => sub1 | 5 => sub0 | 6 => sub0 | 7 => sub1 | _ => sub1)
def sub5 : ShorLoweringTree := .node 1 9 (fun i => match i.1 with | 0 => sub1 | 1 => sub0 | 2 => sub0 | 3 => sub0 | 4 => sub0 | 5 => sub1 | 6 => sub0 | 7 => sub0 | _ => sub0)
def sub6 : ShorLoweringTree := .node 4 7 (fun i => match i.1 with | 0 => sub1 | 1 => sub1 | 2 => sub0 | 3 => sub0 | 4 => sub0 | 5 => sub0 | _ => sub0)
def sub7 : ShorLoweringTree := .node 1 9 (fun i => match i.1 with | 0 => sub0 | 1 => sub1 | 2 => sub0 | 3 => sub0 | 4 => sub0 | 5 => sub0 | 6 => sub0 | 7 => sub0 | _ => sub1)
def tree : ShorLoweringTree := .node 0 15 (fun i => match i.1 with | 0 => sub2 | 1 => sub3 | 2 => sub4 | 3 => sub4 | 4 => sub4 | 5 => sub4 | 6 => sub5 | 7 => sub5 | 8 => sub6 | 9 => sub6 | 10 => sub7 | 11 => sub2 | 12 => sub2 | 13 => sub3 | _ => sub3)

def policy : ShorTreeSubmission where
  bands := bandsPolicy
  tree := tree
  wellFormed := by decide

def slicedAdd : Bool := true

end TreePolicySubmission
