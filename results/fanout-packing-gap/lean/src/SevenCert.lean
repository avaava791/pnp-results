module
public import SevenCore
@[expose] public section
namespace Seven
theorem fit0 : Covered 0 0 0 0 0 0 0 :=
  certify (row 0 1 2 3 4 5 6) (row 0 1 2 3 4 5 6) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit1 : Covered 1 0 0 0 0 0 (-1) :=
  certify (row 5 0 1 2 3 4 6) (row 6 0 1 2 3 4 5) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit2 : Covered 1 1 0 0 0 (-1) (-1) :=
  certify (row 3 5 0 1 2 4 6) (row 4 6 0 1 2 3 5) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit3 : Covered 1 1 0 0 0 0 (-2) :=
  certify (row 4 5 0 1 2 3 6) (row 5 6 0 1 2 3 4) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit4 : Covered 1 1 1 0 (-1) (-1) (-1) :=
  certify (row 1 3 5 0 2 4 6) (row 2 4 6 0 1 3 5) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit5 : Covered 1 1 1 0 0 (-1) (-2) :=
  certify (row 2 4 5 0 1 3 6) (row 3 5 6 0 1 2 4) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit6 : Covered 1 1 1 0 0 0 (-3) :=
  certify (row 3 4 5 0 1 2 6) (row 4 5 6 0 1 2 3) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit7 : Covered 1 1 1 1 (-1) (-1) (-2) :=
  certify (row 0 2 4 5 1 3 6) (row 1 3 5 6 0 2 4) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit8 : Covered 1 1 1 1 0 (-2) (-2) :=
  certify (row 1 2 4 5 0 3 6) (row 2 3 5 6 0 1 4) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit9 : Covered 1 1 1 1 0 (-1) (-3) :=
  certify (row 1 3 4 5 0 2 6) (row 2 4 5 6 0 1 3) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit10 : Covered 1 1 1 1 0 0 (-4) :=
  certify (row 2 3 4 5 0 1 6) (row 3 4 5 6 0 1 2) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit11 : Covered 1 1 1 1 1 (-2) (-3) :=
  certify (row 0 1 3 4 5 2 6) (row 1 2 4 5 6 0 3) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit12 : Covered 1 1 1 1 1 (-1) (-4) :=
  certify (row 0 2 3 4 5 1 6) (row 1 3 4 5 6 0 2) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit13 : Covered 1 1 1 1 1 0 (-5) :=
  certify (row 1 2 3 4 5 0 6) (row 2 3 4 5 6 0 1) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit14 : Covered 2 0 0 0 0 (-1) (-1) :=
  certify (row 4 0 1 2 3 5 6) (row 6 0 1 2 3 4 5) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit15 : Covered 2 0 0 0 0 0 (-2) :=
  certify (row 4 0 1 2 3 5 6) (row 6 0 1 2 3 5 4) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit16 : Covered 2 1 0 0 (-1) (-1) (-1) :=
  certify (row 4 2 0 1 3 5 6) (row 6 3 0 1 2 4 5) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit17 : Covered 2 1 0 0 0 (-1) (-2) :=
  certify (row 3 5 0 1 2 4 6) (row 5 6 0 1 2 3 4) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit18 : Covered 2 1 0 0 0 0 (-3) :=
  certify (row 4 3 0 1 2 5 6) (row 6 4 0 1 2 5 3) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit19 : Covered 2 1 1 (-1) (-1) (-1) (-1) :=
  certify (row 4 0 2 1 3 5 6) (row 6 1 3 0 2 4 5) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit20 : Covered 2 1 1 0 (-1) (-1) (-2) :=
  certify (row 3 1 5 0 2 4 6) (row 5 2 6 0 1 3 4) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit21 : Covered 2 1 1 0 0 (-2) (-2) :=
  certify (row 3 2 5 0 1 4 6) (row 5 3 6 0 1 2 4) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit22 : Covered 2 1 1 0 0 (-1) (-3) :=
  certify (row 2 4 5 0 1 3 6) (row 4 5 6 0 1 2 3) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit23 : Covered 2 1 1 0 0 0 (-4) :=
  certify (row 4 2 3 0 1 5 6) (row 6 3 4 0 1 5 2) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit24 : Covered 2 1 1 1 (-1) (-2) (-2) :=
  certify (row 3 0 2 5 1 4 6) (row 5 1 3 6 0 2 4) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit25 : Covered 2 1 1 1 (-1) (-1) (-3) :=
  certify (row 2 0 4 5 1 3 6) (row 4 1 5 6 0 2 3) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit26 : Covered 2 1 1 1 0 (-2) (-3) :=
  certify (row 2 1 4 5 0 3 6) (row 4 2 5 6 0 1 3) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit27 : Covered 2 1 1 1 0 (-1) (-4) :=
  certify (row 1 3 4 5 0 2 6) (row 3 4 5 6 0 1 2) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit28 : Covered 2 1 1 1 0 0 (-5) :=
  certify (row 4 1 2 3 0 5 6) (row 6 2 3 4 0 5 1) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit29 : Covered 2 1 1 1 1 (-3) (-3) :=
  certify (row 2 0 1 4 5 3 6) (row 4 1 2 5 6 0 3) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit30 : Covered 2 1 1 1 1 (-2) (-4) :=
  certify (row 1 0 3 4 5 2 6) (row 3 1 4 5 6 0 2) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit31 : Covered 2 1 1 1 1 (-1) (-5) :=
  certify (row 0 2 3 4 5 1 6) (row 2 3 4 5 6 0 1) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit32 : Covered 2 2 0 (-1) (-1) (-1) (-1) :=
  certify (row 1 4 0 2 3 5 6) (row 3 6 0 1 2 4 5) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit33 : Covered 2 2 0 0 (-1) (-1) (-2) :=
  certify (row 2 4 0 1 3 6 5) (row 4 6 0 1 2 5 3) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit34 : Covered 2 2 0 0 0 (-2) (-2) :=
  certify (row 3 4 0 1 2 5 6) (row 5 6 0 1 2 3 4) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit35 : Covered 2 2 0 0 0 (-1) (-3) :=
  certify (row 3 4 0 1 2 5 6) (row 5 6 0 1 2 4 3) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit36 : Covered 2 2 0 0 0 0 (-4) :=
  certify (row 2 4 0 1 3 5 6) (row 4 6 0 1 3 5 2) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit37 : Covered 2 2 1 (-1) (-1) (-1) (-2) :=
  certify (row 2 4 0 1 3 6 5) (row 4 6 1 0 2 5 3) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit38 : Covered 2 2 1 0 (-1) (-2) (-2) :=
  certify (row 3 4 1 0 2 5 6) (row 5 6 2 0 1 3 4) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit39 : Covered 2 2 1 0 (-1) (-1) (-3) :=
  certify (row 3 4 1 0 2 5 6) (row 5 6 2 0 1 4 3) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit40 : Covered 2 2 1 0 0 (-2) (-3) :=
  certify (row 2 3 5 0 1 4 6) (row 4 5 6 0 1 2 3) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit41 : Covered 2 2 1 0 0 (-1) (-4) :=
  certify (row 3 4 2 0 1 5 6) (row 5 6 3 0 1 4 2) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit42 : Covered 2 2 1 0 0 0 (-5) :=
  certify (row 2 4 1 0 3 5 6) (row 4 6 2 0 3 5 1) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit43 : Covered 2 2 1 1 (-2) (-2) (-2) :=
  certify (row 3 4 0 1 2 5 6) (row 5 6 1 2 0 3 4) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit44 : Covered 2 2 1 1 (-1) (-2) (-3) :=
  certify (row 2 3 0 5 1 4 6) (row 4 5 1 6 0 2 3) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit45 : Covered 2 2 1 1 (-1) (-1) (-4) :=
  certify (row 3 4 0 2 1 5 6) (row 5 6 1 3 0 4 2) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit46 : Covered 2 2 1 1 0 (-3) (-3) :=
  certify (row 2 3 1 5 0 4 6) (row 4 5 2 6 0 1 3) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit47 : Covered 2 2 1 1 0 (-2) (-4) :=
  certify (row 1 2 4 5 0 3 6) (row 3 4 5 6 0 1 2) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit48 : Covered 2 2 1 1 0 (-1) (-5) :=
  certify (row 3 4 1 2 0 5 6) (row 5 6 2 3 0 4 1) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit49 : Covered 2 2 1 1 1 (-3) (-4) :=
  certify (row 1 2 0 4 5 3 6) (row 3 4 1 5 6 0 2) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit50 : Covered 2 2 1 1 1 (-2) (-5) :=
  certify (row 0 1 3 4 5 2 6) (row 2 3 4 5 6 0 1) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit51 : Covered 2 2 2 (-1) (-1) (-2) (-2) :=
  certify (row 0 3 4 1 2 5 6) (row 2 5 6 0 1 3 4) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit52 : Covered 2 2 2 (-1) (-1) (-1) (-3) :=
  certify (row 0 3 4 1 2 5 6) (row 2 5 6 0 1 4 3) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit53 : Covered 2 2 2 0 (-2) (-2) (-2) :=
  certify (row 0 3 4 1 2 5 6) (row 2 5 6 1 0 3 4) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit54 : Covered 2 2 2 0 (-1) (-2) (-3) :=
  certify (row 1 3 4 0 2 6 5) (row 3 5 6 0 1 4 2) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit55 : Covered 2 2 2 0 (-1) (-1) (-4) :=
  certify (row 1 3 4 0 2 5 6) (row 3 5 6 0 1 4 2) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit56 : Covered 2 2 2 0 0 (-3) (-3) :=
  certify (row 2 3 4 0 1 5 6) (row 4 5 6 0 1 2 3) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit57 : Covered 2 2 2 0 0 (-2) (-4) :=
  certify (row 2 3 4 0 1 5 6) (row 4 5 6 0 1 3 2) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit58 : Covered 2 2 2 0 0 (-1) (-5) :=
  certify (row 1 3 4 0 2 5 6) (row 3 5 6 0 2 4 1) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit59 : Covered 2 2 2 1 (-2) (-2) (-3) :=
  certify (row 1 3 4 0 2 6 5) (row 3 5 6 1 0 4 2) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit60 : Covered 2 2 2 1 (-1) (-3) (-3) :=
  certify (row 2 3 4 0 1 5 6) (row 4 5 6 1 0 2 3) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit61 : Covered 2 2 2 1 (-1) (-2) (-4) :=
  certify (row 2 3 4 0 1 5 6) (row 4 5 6 1 0 3 2) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit62 : Covered 2 2 2 1 (-1) (-1) (-5) :=
  certify (row 0 3 4 2 1 5 6) (row 2 5 6 3 0 4 1) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit63 : Covered 2 2 2 1 0 (-3) (-4) :=
  certify (row 1 2 3 5 0 4 6) (row 3 4 5 6 0 1 2) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit64 : Covered 2 2 2 1 0 (-2) (-5) :=
  certify (row 2 3 4 1 0 5 6) (row 4 5 6 2 0 3 1) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit65 : Covered 2 2 2 1 1 (-4) (-4) :=
  certify (row 1 2 3 0 5 4 6) (row 3 4 5 1 6 0 2) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit66 : Covered 2 2 2 1 1 (-3) (-5) :=
  certify (row 0 1 2 4 5 3 6) (row 2 3 4 5 6 0 1) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit67 : Covered 2 2 2 2 (-2) (-2) (-4) :=
  certify (row 0 1 3 4 2 6 5) (row 2 3 5 6 0 4 1) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit68 : Covered 2 2 2 2 (-1) (-3) (-4) :=
  certify (row 0 2 3 4 1 6 5) (row 2 4 5 6 0 3 1) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit69 : Covered 2 2 2 2 (-1) (-2) (-5) :=
  certify (row 0 2 3 4 1 5 6) (row 2 4 5 6 0 3 1) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit70 : Covered 2 2 2 2 0 (-4) (-4) :=
  certify (row 1 2 3 4 0 5 6) (row 3 4 5 6 0 1 2) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit71 : Covered 2 2 2 2 0 (-3) (-5) :=
  certify (row 1 2 3 4 0 5 6) (row 3 4 5 6 0 2 1) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit72 : Covered 2 2 2 2 1 (-4) (-5) :=
  certify (row 0 1 2 3 5 4 6) (row 2 3 4 5 6 0 1) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit73 : Covered 3 0 0 0 (-1) (-1) (-1) :=
  certify (row 3 0 1 2 4 5 6) (row 6 0 1 2 3 4 5) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit74 : Covered 3 0 0 0 0 (-1) (-2) :=
  certify (row 3 0 1 2 5 4 6) (row 6 0 1 2 5 3 4) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit75 : Covered 3 0 0 0 0 0 (-3) :=
  certify (row 3 0 1 2 4 5 6) (row 6 0 1 2 4 5 3) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit76 : Covered 3 1 0 (-1) (-1) (-1) (-1) :=
  certify (row 3 1 0 2 4 5 6) (row 6 2 0 1 3 4 5) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit77 : Covered 3 1 0 0 (-1) (-1) (-2) :=
  certify (row 2 5 0 1 3 4 6) (row 5 6 0 1 2 3 4) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit78 : Covered 3 1 0 0 0 (-2) (-2) :=
  certify (row 3 4 0 1 2 5 6) (row 6 5 0 1 2 3 4) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit79 : Covered 3 1 0 0 0 (-1) (-3) :=
  certify (row 3 4 0 1 2 5 6) (row 6 5 0 1 2 4 3) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit80 : Covered 3 1 0 0 0 0 (-4) :=
  certify (row 3 2 0 1 4 5 6) (row 6 3 0 1 4 5 2) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit81 : Covered 3 1 1 (-1) (-1) (-1) (-2) :=
  certify (row 2 0 5 1 3 4 6) (row 5 1 6 0 2 3 4) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit82 : Covered 3 1 1 0 (-1) (-2) (-2) :=
  certify (row 3 1 4 0 2 5 6) (row 6 2 5 0 1 3 4) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit83 : Covered 3 1 1 0 (-1) (-1) (-3) :=
  certify (row 3 1 4 0 2 5 6) (row 6 2 5 0 1 4 3) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit84 : Covered 3 1 1 0 0 (-2) (-3) :=
  certify (row 2 3 5 0 1 4 6) (row 5 4 6 0 1 2 3) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit85 : Covered 3 1 1 0 0 (-1) (-4) :=
  certify (row 3 2 4 0 1 5 6) (row 6 3 5 0 1 4 2) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit86 : Covered 3 1 1 0 0 0 (-5) :=
  certify (row 3 1 2 0 4 5 6) (row 6 2 3 0 4 5 1) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit87 : Covered 3 1 1 1 (-2) (-2) (-2) :=
  certify (row 3 0 1 4 2 5 6) (row 6 1 2 5 0 3 4) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit88 : Covered 3 1 1 1 (-1) (-2) (-3) :=
  certify (row 2 0 3 5 1 4 6) (row 5 1 4 6 0 2 3) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit89 : Covered 3 1 1 1 (-1) (-1) (-4) :=
  certify (row 3 0 2 4 1 5 6) (row 6 1 3 5 0 4 2) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit90 : Covered 3 1 1 1 0 (-3) (-3) :=
  certify (row 2 1 3 5 0 4 6) (row 5 2 4 6 0 1 3) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit91 : Covered 3 1 1 1 0 (-2) (-4) :=
  certify (row 1 2 4 5 0 3 6) (row 4 3 5 6 0 1 2) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit92 : Covered 3 1 1 1 0 (-1) (-5) :=
  certify (row 3 1 2 4 0 5 6) (row 6 2 3 5 0 4 1) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit93 : Covered 3 1 1 1 1 (-3) (-4) :=
  certify (row 1 0 2 4 5 3 6) (row 4 1 3 5 6 0 2) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit94 : Covered 3 1 1 1 1 (-2) (-5) :=
  certify (row 0 1 3 4 5 2 6) (row 3 2 4 5 6 0 1) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit95 : Covered 3 2 (-1) (-1) (-1) (-1) (-1) :=
  certify (row 3 0 1 2 4 5 6) (row 6 2 0 1 3 4 5) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit96 : Covered 3 2 0 (-1) (-1) (-1) (-2) :=
  certify (row 1 4 0 2 3 6 5) (row 4 6 0 1 2 5 3) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit97 : Covered 3 2 0 0 (-1) (-2) (-2) :=
  certify (row 2 4 0 1 3 5 6) (row 5 6 0 1 2 3 4) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit98 : Covered 3 2 0 0 (-1) (-1) (-3) :=
  certify (row 2 4 0 1 3 5 6) (row 5 6 0 1 2 4 3) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit99 : Covered 3 2 0 0 0 (-2) (-3) :=
  certify (row 3 2 0 1 5 4 6) (row 6 4 0 1 5 2 3) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit100 : Covered 3 2 0 0 0 (-1) (-4) :=
  certify (row 2 4 0 1 3 5 6) (row 5 6 0 1 3 4 2) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit101 : Covered 3 2 0 0 0 0 (-5) :=
  certify (row 3 1 0 2 4 5 6) (row 6 3 0 2 4 5 1) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit102 : Covered 3 2 1 (-1) (-1) (-2) (-2) :=
  certify (row 2 4 0 1 3 5 6) (row 5 6 1 0 2 3 4) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit103 : Covered 3 2 1 (-1) (-1) (-1) (-3) :=
  certify (row 2 4 0 1 3 5 6) (row 5 6 1 0 2 4 3) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit104 : Covered 3 2 1 0 (-2) (-2) (-2) :=
  certify (row 2 4 1 0 3 5 6) (row 5 6 2 0 1 3 4) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit105 : Covered 3 2 1 0 (-1) (-2) (-3) :=
  certify (row 1 3 5 0 2 4 6) (row 4 5 6 0 1 2 3) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit106 : Covered 3 2 1 0 (-1) (-1) (-4) :=
  certify (row 3 1 4 0 2 5 6) (row 6 3 5 0 1 4 2) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit107 : Covered 3 2 1 0 0 (-3) (-3) :=
  certify (row 3 2 4 0 1 5 6) (row 6 4 5 0 1 2 3) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit108 : Covered 3 2 1 0 0 (-2) (-4) :=
  certify (row 3 2 4 0 1 5 6) (row 6 4 5 0 1 3 2) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit109 : Covered 3 2 1 0 0 (-1) (-5) :=
  certify (row 2 4 1 0 3 5 6) (row 5 6 2 0 3 4 1) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit110 : Covered 3 2 1 1 (-2) (-2) (-3) :=
  certify (row 1 3 0 5 2 4 6) (row 4 5 1 6 0 2 3) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit111 : Covered 3 2 1 1 (-1) (-3) (-3) :=
  certify (row 3 2 0 4 1 5 6) (row 6 4 1 5 0 2 3) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit112 : Covered 3 2 1 1 (-1) (-2) (-4) :=
  certify (row 3 2 0 4 1 5 6) (row 6 4 1 5 0 3 2) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit113 : Covered 3 2 1 1 (-1) (-1) (-5) :=
  certify (row 3 0 2 4 1 5 6) (row 6 2 3 5 0 4 1) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit114 : Covered 3 2 1 1 0 (-3) (-4) :=
  certify (row 2 1 3 5 0 4 6) (row 5 3 4 6 0 1 2) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit115 : Covered 3 2 1 1 0 (-2) (-5) :=
  certify (row 3 2 1 4 0 5 6) (row 6 4 2 5 0 3 1) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit116 : Covered 3 2 1 1 1 (-4) (-4) :=
  certify (row 2 1 0 3 5 4 6) (row 5 3 1 4 6 0 2) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit117 : Covered 3 2 1 1 1 (-3) (-5) :=
  certify (row 1 0 2 4 5 3 6) (row 4 2 3 5 6 0 1) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit118 : Covered 3 2 2 (-1) (-2) (-2) (-2) :=
  certify (row 2 0 4 1 3 5 6) (row 5 2 6 0 1 3 4) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit119 : Covered 3 2 2 (-1) (-1) (-2) (-3) :=
  certify (row 0 3 4 1 2 6 5) (row 3 5 6 0 1 4 2) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit120 : Covered 3 2 2 (-1) (-1) (-1) (-4) :=
  certify (row 0 3 4 1 2 5 6) (row 3 5 6 0 1 4 2) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit121 : Covered 3 2 2 0 (-2) (-2) (-3) :=
  certify (row 2 1 4 0 3 6 5) (row 5 3 6 0 1 4 2) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit122 : Covered 3 2 2 0 (-1) (-3) (-3) :=
  certify (row 1 3 4 0 2 5 6) (row 4 5 6 0 1 2 3) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit123 : Covered 3 2 2 0 (-1) (-2) (-4) :=
  certify (row 1 3 4 0 2 5 6) (row 4 5 6 0 1 3 2) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit124 : Covered 3 2 2 0 (-1) (-1) (-5) :=
  certify (row 2 1 4 0 3 5 6) (row 5 3 6 0 2 4 1) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit125 : Covered 3 2 2 0 0 (-3) (-4) :=
  certify (row 3 1 2 0 5 4 6) (row 6 3 4 0 5 1 2) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit126 : Covered 3 2 2 0 0 (-2) (-5) :=
  certify (row 1 3 4 0 2 5 6) (row 4 5 6 0 2 3 1) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit127 : Covered 3 2 2 1 (-2) (-3) (-3) :=
  certify (row 1 3 4 0 2 5 6) (row 4 5 6 1 0 2 3) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit128 : Covered 3 2 2 1 (-2) (-2) (-4) :=
  certify (row 1 3 4 0 2 5 6) (row 4 5 6 1 0 3 2) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit129 : Covered 3 2 2 1 (-1) (-3) (-4) :=
  certify (row 0 2 3 5 1 4 6) (row 3 4 5 6 0 1 2) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit130 : Covered 3 2 2 1 (-1) (-2) (-5) :=
  certify (row 3 0 2 4 1 5 6) (row 6 2 4 5 0 3 1) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit131 : Covered 3 2 2 1 0 (-4) (-4) :=
  certify (row 3 1 2 4 0 5 6) (row 6 3 4 5 0 1 2) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit132 : Covered 3 2 2 1 0 (-3) (-5) :=
  certify (row 3 1 2 4 0 5 6) (row 6 3 4 5 0 2 1) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit133 : Covered 3 2 2 1 1 (-4) (-5) :=
  certify (row 2 0 1 3 5 4 6) (row 5 2 3 4 6 0 1) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit134 : Covered 3 2 2 2 (-2) (-3) (-4) :=
  certify (row 1 0 3 4 2 6 5) (row 4 2 5 6 0 3 1) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit135 : Covered 3 2 2 2 (-2) (-2) (-5) :=
  certify (row 1 0 3 4 2 5 6) (row 4 2 5 6 0 3 1) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit136 : Covered 3 2 2 2 (-1) (-4) (-4) :=
  certify (row 0 2 3 4 1 5 6) (row 3 4 5 6 0 1 2) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit137 : Covered 3 2 2 2 (-1) (-3) (-5) :=
  certify (row 0 2 3 4 1 5 6) (row 3 4 5 6 0 2 1) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit138 : Covered 3 2 2 2 0 (-4) (-5) :=
  certify (row 3 0 1 2 5 4 6) (row 6 2 3 4 5 0 1) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit139 : Covered 3 3 (-1) (-1) (-1) (-1) (-2) :=
  certify (row 0 3 1 2 5 6 4) (row 3 6 0 1 4 5 2) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit140 : Covered 3 3 0 (-1) (-1) (-2) (-2) :=
  certify (row 1 3 0 2 6 4 5) (row 4 6 0 1 5 2 3) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit141 : Covered 3 3 0 (-1) (-1) (-1) (-3) :=
  certify (row 1 3 0 2 4 6 5) (row 4 6 0 1 3 5 2) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit142 : Covered 3 3 0 0 (-2) (-2) (-2) :=
  certify (row 2 3 0 1 4 5 6) (row 5 6 0 1 2 3 4) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit143 : Covered 3 3 0 0 (-1) (-2) (-3) :=
  certify (row 2 3 0 1 5 4 6) (row 5 6 0 1 4 2 3) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit144 : Covered 3 3 0 0 (-1) (-1) (-4) :=
  certify (row 2 3 0 1 4 5 6) (row 5 6 0 1 3 4 2) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit145 : Covered 3 3 0 0 0 (-3) (-3) :=
  certify (row 2 3 0 1 4 5 6) (row 5 6 0 1 4 2 3) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit146 : Covered 3 3 0 0 0 (-2) (-4) :=
  certify (row 2 3 0 1 4 5 6) (row 5 6 0 1 4 3 2) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit147 : Covered 3 3 0 0 0 (-1) (-5) :=
  certify (row 1 3 0 2 5 4 6) (row 4 6 0 2 5 3 1) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit148 : Covered 3 3 1 (-1) (-2) (-2) (-2) :=
  certify (row 2 3 0 1 4 5 6) (row 5 6 1 0 2 3 4) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit149 : Covered 3 3 1 (-1) (-1) (-2) (-3) :=
  certify (row 2 3 0 1 5 4 6) (row 5 6 1 0 4 2 3) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit150 : Covered 3 3 1 (-1) (-1) (-1) (-4) :=
  certify (row 2 3 0 1 4 5 6) (row 5 6 1 0 3 4 2) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit151 : Covered 3 3 1 0 (-2) (-2) (-3) :=
  certify (row 1 2 5 0 3 4 6) (row 4 5 6 0 1 2 3) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit152 : Covered 3 3 1 0 (-1) (-3) (-3) :=
  certify (row 1 3 4 0 2 5 6) (row 4 6 5 0 1 2 3) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit153 : Covered 3 3 1 0 (-1) (-2) (-4) :=
  certify (row 1 3 4 0 2 5 6) (row 4 6 5 0 1 3 2) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit154 : Covered 3 3 1 0 (-1) (-1) (-5) :=
  certify (row 2 3 1 0 4 5 6) (row 5 6 2 0 3 4 1) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit155 : Covered 3 3 1 0 0 (-3) (-4) :=
  certify (row 1 3 2 0 5 4 6) (row 4 6 3 0 5 1 2) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit156 : Covered 3 3 1 0 0 (-2) (-5) :=
  certify (row 2 3 1 0 4 5 6) (row 5 6 2 0 4 3 1) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit157 : Covered 3 3 1 1 (-2) (-3) (-3) :=
  certify (row 1 3 0 4 2 5 6) (row 4 6 1 5 0 2 3) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit158 : Covered 3 3 1 1 (-2) (-2) (-4) :=
  certify (row 1 3 0 4 2 5 6) (row 4 6 1 5 0 3 2) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit159 : Covered 3 3 1 1 (-1) (-3) (-4) :=
  certify (row 0 2 3 5 1 4 6) (row 3 5 4 6 0 1 2) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit160 : Covered 3 3 1 1 (-1) (-2) (-5) :=
  certify (row 0 2 3 5 1 4 6) (row 3 5 4 6 0 2 1) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit161 : Covered 3 3 1 1 0 (-4) (-4) :=
  certify (row 1 3 2 4 0 5 6) (row 4 6 3 5 0 1 2) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit162 : Covered 3 3 1 1 0 (-3) (-5) :=
  certify (row 1 3 2 4 0 5 6) (row 4 6 3 5 0 2 1) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit163 : Covered 3 3 1 1 1 (-4) (-5) :=
  certify (row 0 2 1 3 5 4 6) (row 3 5 2 4 6 0 1) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit164 : Covered 3 3 2 (-1) (-2) (-2) (-3) :=
  certify (row 0 2 4 1 3 6 5) (row 3 5 6 0 1 4 2) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit165 : Covered 3 3 2 (-1) (-1) (-3) (-3) :=
  certify (row 2 3 0 1 5 4 6) (row 5 6 2 0 4 1 3) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit166 : Covered 3 3 2 (-1) (-1) (-2) (-4) :=
  certify (row 0 2 4 1 5 3 6) (row 3 5 6 0 4 1 2) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit167 : Covered 3 3 2 (-1) (-1) (-1) (-5) :=
  certify (row 2 3 0 1 4 5 6) (row 5 6 2 0 3 4 1) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit168 : Covered 3 3 2 0 (-2) (-3) (-3) :=
  certify (row 1 2 4 0 3 5 6) (row 4 5 6 0 1 2 3) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit169 : Covered 3 3 2 0 (-2) (-2) (-4) :=
  certify (row 1 2 4 0 3 5 6) (row 4 5 6 0 1 3 2) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit170 : Covered 3 3 2 0 (-1) (-3) (-4) :=
  certify (row 2 3 1 0 5 4 6) (row 5 6 3 0 4 1 2) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit171 : Covered 3 3 2 0 (-1) (-2) (-5) :=
  certify (row 1 2 4 0 3 5 6) (row 4 5 6 0 2 3 1) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit172 : Covered 3 3 2 0 0 (-4) (-4) :=
  certify (row 2 3 1 0 4 5 6) (row 5 6 3 0 4 1 2) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit173 : Covered 3 3 2 0 0 (-3) (-5) :=
  certify (row 2 3 1 0 4 5 6) (row 5 6 3 0 4 2 1) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit174 : Covered 3 3 2 1 (-3) (-3) (-3) :=
  certify (row 1 2 4 0 3 5 6) (row 4 5 6 1 0 2 3) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit175 : Covered 3 3 2 1 (-2) (-3) (-4) :=
  certify (row 0 1 3 5 2 4 6) (row 3 4 5 6 0 1 2) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit176 : Covered 3 3 2 1 (-2) (-2) (-5) :=
  certify (row 1 3 0 4 2 5 6) (row 4 6 2 5 0 3 1) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit177 : Covered 3 3 2 1 (-1) (-4) (-4) :=
  certify (row 0 3 2 4 1 5 6) (row 3 6 4 5 0 1 2) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit178 : Covered 3 3 2 1 (-1) (-3) (-5) :=
  certify (row 0 3 2 4 1 5 6) (row 3 6 4 5 0 2 1) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit179 : Covered 3 3 2 1 0 (-4) (-5) :=
  certify (row 1 3 0 2 5 4 6) (row 4 6 2 3 5 0 1) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit180 : Covered 3 3 2 2 (-3) (-3) (-4) :=
  certify (row 1 2 0 4 3 6 5) (row 4 5 2 6 0 3 1) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit181 : Covered 3 3 2 2 (-2) (-4) (-4) :=
  certify (row 0 1 3 4 2 5 6) (row 3 4 5 6 0 1 2) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit182 : Covered 3 3 2 2 (-2) (-3) (-5) :=
  certify (row 0 1 3 4 2 5 6) (row 3 4 5 6 0 2 1) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit183 : Covered 3 3 2 2 (-1) (-4) (-5) :=
  certify (row 2 3 0 1 5 4 6) (row 5 6 2 3 4 0 1) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit184 : Covered 3 3 3 (-1) (-2) (-3) (-3) :=
  certify (row 0 2 3 1 6 4 5) (row 3 5 6 0 4 1 2) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit185 : Covered 3 3 3 (-1) (-2) (-2) (-4) :=
  certify (row 0 2 3 1 4 6 5) (row 3 5 6 0 2 4 1) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit186 : Covered 3 3 3 (-1) (-1) (-3) (-4) :=
  certify (row 0 2 3 1 5 4 6) (row 3 5 6 0 4 1 2) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit187 : Covered 3 3 3 (-1) (-1) (-2) (-5) :=
  certify (row 0 2 3 1 5 4 6) (row 3 5 6 0 4 2 1) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit188 : Covered 3 3 3 0 (-3) (-3) (-3) :=
  certify (row 1 2 3 0 4 5 6) (row 4 5 6 0 1 2 3) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit189 : Covered 3 3 3 0 (-2) (-3) (-4) :=
  certify (row 1 2 3 0 5 4 6) (row 4 5 6 0 3 1 2) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit190 : Covered 3 3 3 0 (-2) (-2) (-5) :=
  certify (row 1 2 3 0 4 5 6) (row 4 5 6 0 2 3 1) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit191 : Covered 3 3 3 0 (-1) (-4) (-4) :=
  certify (row 1 2 3 0 4 5 6) (row 4 5 6 0 3 1 2) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit192 : Covered 3 3 3 0 (-1) (-3) (-5) :=
  certify (row 1 2 3 0 4 5 6) (row 4 5 6 0 3 2 1) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit193 : Covered 3 3 3 0 0 (-4) (-5) :=
  certify (row 0 1 3 2 5 4 6) (row 3 4 6 2 5 0 1) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit194 : Covered 3 3 3 1 (-3) (-3) (-4) :=
  certify (row 0 1 2 5 3 4 6) (row 3 4 5 6 0 1 2) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit195 : Covered 3 3 3 1 (-2) (-4) (-4) :=
  certify (row 0 1 3 4 2 5 6) (row 3 4 6 5 0 1 2) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit196 : Covered 3 3 3 1 (-2) (-3) (-5) :=
  certify (row 0 1 3 4 2 5 6) (row 3 4 6 5 0 2 1) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit197 : Covered 3 3 3 1 (-1) (-4) (-5) :=
  certify (row 0 2 3 1 5 4 6) (row 3 5 6 2 4 0 1) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit198 : Covered 3 3 3 2 (-3) (-4) (-4) :=
  certify (row 0 1 2 4 3 5 6) (row 3 4 5 6 0 1 2) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit199 : Covered 3 3 3 2 (-3) (-3) (-5) :=
  certify (row 0 1 2 4 3 5 6) (row 3 4 5 6 0 2 1) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit200 : Covered 3 3 3 2 (-2) (-4) (-5) :=
  certify (row 1 2 3 0 5 4 6) (row 4 5 6 2 3 0 1) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit201 : Covered 4 0 0 (-1) (-1) (-1) (-1) :=
  certify (row 2 0 1 3 4 5 6) (row 6 0 1 2 3 4 5) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit202 : Covered 4 0 0 0 (-1) (-1) (-2) :=
  certify (row 2 0 1 5 3 4 6) (row 6 0 1 5 2 3 4) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit203 : Covered 4 0 0 0 0 (-2) (-2) :=
  certify (row 2 0 1 3 5 4 6) (row 6 0 1 3 5 2 4) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit204 : Covered 4 0 0 0 0 (-1) (-3) :=
  certify (row 2 0 1 4 5 3 6) (row 6 0 1 4 5 2 3) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit205 : Covered 4 0 0 0 0 0 (-4) :=
  certify (row 2 0 1 3 4 5 6) (row 6 0 1 3 4 5 2) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit206 : Covered 4 1 (-1) (-1) (-1) (-1) (-1) :=
  certify (row 2 0 1 3 4 5 6) (row 6 1 0 2 3 4 5) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit207 : Covered 4 1 0 (-1) (-1) (-1) (-2) :=
  certify (row 1 5 0 2 3 4 6) (row 5 6 0 1 2 3 4) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit208 : Covered 4 1 0 0 (-1) (-2) (-2) :=
  certify (row 2 4 0 1 3 5 6) (row 6 5 0 1 2 3 4) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit209 : Covered 4 1 0 0 (-1) (-1) (-3) :=
  certify (row 2 4 0 1 3 5 6) (row 6 5 0 1 2 4 3) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit210 : Covered 4 1 0 0 0 (-2) (-3) :=
  certify (row 2 3 0 1 5 4 6) (row 6 4 0 1 5 2 3) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit211 : Covered 4 1 0 0 0 (-1) (-4) :=
  certify (row 2 4 0 1 3 5 6) (row 6 5 0 1 3 4 2) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit212 : Covered 4 1 0 0 0 0 (-5) :=
  certify (row 2 1 0 3 4 5 6) (row 6 2 0 3 4 5 1) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit213 : Covered 4 1 1 (-1) (-1) (-2) (-2) :=
  certify (row 2 0 4 1 3 5 6) (row 6 1 5 0 2 3 4) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit214 : Covered 4 1 1 (-1) (-1) (-1) (-3) :=
  certify (row 2 0 4 1 3 5 6) (row 6 1 5 0 2 4 3) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit215 : Covered 4 1 1 0 (-2) (-2) (-2) :=
  certify (row 2 1 4 0 3 5 6) (row 6 2 5 0 1 3 4) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit216 : Covered 4 1 1 0 (-1) (-2) (-3) :=
  certify (row 1 3 5 0 2 4 6) (row 5 4 6 0 1 2 3) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit217 : Covered 4 1 1 0 (-1) (-1) (-4) :=
  certify (row 1 3 5 0 2 4 6) (row 5 4 6 0 1 3 2) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit218 : Covered 4 1 1 0 0 (-3) (-3) :=
  certify (row 2 3 4 0 1 5 6) (row 6 4 5 0 1 2 3) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit219 : Covered 4 1 1 0 0 (-2) (-4) :=
  certify (row 2 3 4 0 1 5 6) (row 6 4 5 0 1 3 2) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit220 : Covered 4 1 1 0 0 (-1) (-5) :=
  certify (row 2 1 4 0 3 5 6) (row 6 2 5 0 3 4 1) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit221 : Covered 4 1 1 1 (-2) (-2) (-3) :=
  certify (row 1 0 3 5 2 4 6) (row 5 1 4 6 0 2 3) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit222 : Covered 4 1 1 1 (-1) (-3) (-3) :=
  certify (row 2 0 3 4 1 5 6) (row 6 1 4 5 0 2 3) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit223 : Covered 4 1 1 1 (-1) (-2) (-4) :=
  certify (row 2 0 3 4 1 5 6) (row 6 1 4 5 0 3 2) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit224 : Covered 4 1 1 1 (-1) (-1) (-5) :=
  certify (row 0 2 4 5 1 3 6) (row 4 3 5 6 0 2 1) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit225 : Covered 4 1 1 1 0 (-3) (-4) :=
  certify (row 1 2 3 5 0 4 6) (row 5 3 4 6 0 1 2) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit226 : Covered 4 1 1 1 0 (-2) (-5) :=
  certify (row 2 1 3 4 0 5 6) (row 6 2 4 5 0 3 1) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit227 : Covered 4 1 1 1 1 (-4) (-4) :=
  certify (row 1 0 2 3 5 4 6) (row 5 1 3 4 6 0 2) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit228 : Covered 4 1 1 1 1 (-3) (-5) :=
  certify (row 0 1 2 4 5 3 6) (row 4 2 3 5 6 0 1) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit229 : Covered 4 2 (-1) (-1) (-1) (-1) (-2) :=
  certify (row 0 4 1 2 3 6 5) (row 4 6 0 1 2 5 3) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit230 : Covered 4 2 0 (-1) (-1) (-2) (-2) :=
  certify (row 1 4 0 2 3 5 6) (row 5 6 0 1 2 3 4) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit231 : Covered 4 2 0 (-1) (-1) (-1) (-3) :=
  certify (row 1 4 0 2 3 5 6) (row 5 6 0 1 2 4 3) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit232 : Covered 4 2 0 0 (-2) (-2) (-2) :=
  certify (row 2 3 0 1 4 5 6) (row 6 5 0 1 2 3 4) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit233 : Covered 4 2 0 0 (-1) (-2) (-3) :=
  certify (row 2 3 0 1 5 4 6) (row 6 5 0 1 4 2 3) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit234 : Covered 4 2 0 0 (-1) (-1) (-4) :=
  certify (row 2 3 0 1 4 5 6) (row 6 5 0 1 3 4 2) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit235 : Covered 4 2 0 0 0 (-3) (-3) :=
  certify (row 2 3 0 1 4 5 6) (row 6 5 0 1 4 2 3) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit236 : Covered 4 2 0 0 0 (-2) (-4) :=
  certify (row 2 3 0 1 4 5 6) (row 6 5 0 1 4 3 2) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit237 : Covered 4 2 0 0 0 (-1) (-5) :=
  certify (row 1 4 0 2 3 5 6) (row 5 6 0 2 3 4 1) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit238 : Covered 4 2 1 (-1) (-2) (-2) (-2) :=
  certify (row 2 3 0 1 4 5 6) (row 6 5 1 0 2 3 4) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit239 : Covered 4 2 1 (-1) (-1) (-2) (-3) :=
  certify (row 2 3 0 1 5 4 6) (row 6 5 1 0 4 2 3) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit240 : Covered 4 2 1 (-1) (-1) (-1) (-4) :=
  certify (row 2 3 0 1 4 5 6) (row 6 5 1 0 3 4 2) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit241 : Covered 4 2 1 0 (-2) (-2) (-3) :=
  certify (row 1 2 5 0 3 4 6) (row 5 4 6 0 1 2 3) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit242 : Covered 4 2 1 0 (-1) (-3) (-3) :=
  certify (row 1 4 3 0 2 5 6) (row 5 6 4 0 1 2 3) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit243 : Covered 4 2 1 0 (-1) (-2) (-4) :=
  certify (row 1 4 3 0 2 5 6) (row 5 6 4 0 1 3 2) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit244 : Covered 4 2 1 0 (-1) (-1) (-5) :=
  certify (row 2 3 1 0 4 5 6) (row 6 5 2 0 3 4 1) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit245 : Covered 4 2 1 0 0 (-3) (-4) :=
  certify (row 2 1 3 0 5 4 6) (row 6 3 4 0 5 1 2) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit246 : Covered 4 2 1 0 0 (-2) (-5) :=
  certify (row 2 3 1 0 4 5 6) (row 6 5 2 0 4 3 1) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit247 : Covered 4 2 1 1 (-2) (-3) (-3) :=
  certify (row 1 4 0 3 2 5 6) (row 5 6 1 4 0 2 3) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit248 : Covered 4 2 1 1 (-2) (-2) (-4) :=
  certify (row 1 4 0 3 2 5 6) (row 5 6 1 4 0 3 2) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit249 : Covered 4 2 1 1 (-1) (-3) (-4) :=
  certify (row 0 3 2 5 1 4 6) (row 4 5 3 6 0 1 2) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit250 : Covered 4 2 1 1 (-1) (-2) (-5) :=
  certify (row 2 0 3 4 1 5 6) (row 6 2 4 5 0 3 1) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit251 : Covered 4 2 1 1 0 (-4) (-4) :=
  certify (row 2 1 3 4 0 5 6) (row 6 3 4 5 0 1 2) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit252 : Covered 4 2 1 1 0 (-3) (-5) :=
  certify (row 2 1 3 4 0 5 6) (row 6 3 4 5 0 2 1) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit253 : Covered 4 2 1 1 1 (-4) (-5) :=
  certify (row 1 0 2 3 5 4 6) (row 5 2 3 4 6 0 1) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit254 : Covered 4 2 2 (-2) (-2) (-2) (-2) :=
  certify (row 1 0 4 2 3 5 6) (row 5 2 6 0 1 3 4) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit255 : Covered 4 2 2 (-1) (-2) (-2) (-3) :=
  certify (row 2 0 3 1 5 6 4) (row 6 2 5 0 3 4 1) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit256 : Covered 4 2 2 (-1) (-1) (-3) (-3) :=
  certify (row 0 3 4 1 2 5 6) (row 4 5 6 0 1 2 3) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit257 : Covered 4 2 2 (-1) (-1) (-2) (-4) :=
  certify (row 0 3 4 1 2 5 6) (row 4 5 6 0 1 3 2) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit258 : Covered 4 2 2 (-1) (-1) (-1) (-5) :=
  certify (row 2 0 3 1 4 5 6) (row 6 2 5 0 3 4 1) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit259 : Covered 4 2 2 0 (-2) (-3) (-3) :=
  certify (row 1 2 4 0 3 5 6) (row 5 4 6 0 1 2 3) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit260 : Covered 4 2 2 0 (-2) (-2) (-4) :=
  certify (row 1 2 4 0 3 5 6) (row 5 4 6 0 1 3 2) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit261 : Covered 4 2 2 0 (-1) (-3) (-4) :=
  certify (row 2 1 3 0 5 4 6) (row 6 3 5 0 4 1 2) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit262 : Covered 4 2 2 0 (-1) (-2) (-5) :=
  certify (row 1 2 4 0 3 5 6) (row 5 4 6 0 2 3 1) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit263 : Covered 4 2 2 0 0 (-4) (-4) :=
  certify (row 2 1 3 0 4 5 6) (row 6 3 5 0 4 1 2) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit264 : Covered 4 2 2 0 0 (-3) (-5) :=
  certify (row 2 1 3 0 4 5 6) (row 6 3 5 0 4 2 1) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit265 : Covered 4 2 2 1 (-3) (-3) (-3) :=
  certify (row 1 2 4 0 3 5 6) (row 5 4 6 1 0 2 3) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit266 : Covered 4 2 2 1 (-2) (-3) (-4) :=
  certify (row 0 1 3 5 2 4 6) (row 4 3 5 6 0 1 2) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit267 : Covered 4 2 2 1 (-2) (-2) (-5) :=
  certify (row 1 0 4 3 2 5 6) (row 5 2 6 4 0 3 1) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit268 : Covered 4 2 2 1 (-1) (-4) (-4) :=
  certify (row 0 3 4 2 1 5 6) (row 4 5 6 3 0 1 2) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit269 : Covered 4 2 2 1 (-1) (-3) (-5) :=
  certify (row 0 3 4 2 1 5 6) (row 4 5 6 3 0 2 1) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit270 : Covered 4 2 2 1 0 (-4) (-5) :=
  certify (row 2 0 1 3 5 4 6) (row 6 2 3 4 5 0 1) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit271 : Covered 4 2 2 2 (-3) (-3) (-4) :=
  certify (row 1 0 2 4 3 6 5) (row 5 2 4 6 0 3 1) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit272 : Covered 4 2 2 2 (-2) (-4) (-4) :=
  certify (row 0 1 3 4 2 5 6) (row 4 3 5 6 0 1 2) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit273 : Covered 4 2 2 2 (-2) (-3) (-5) :=
  certify (row 0 1 3 4 2 5 6) (row 4 3 5 6 0 2 1) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit274 : Covered 4 2 2 2 (-1) (-4) (-5) :=
  certify (row 2 0 1 3 5 4 6) (row 6 2 3 5 4 0 1) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit275 : Covered 4 3 (-1) (-1) (-1) (-2) (-2) :=
  certify (row 0 3 1 2 6 4 5) (row 4 6 0 1 5 2 3) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit276 : Covered 4 3 (-1) (-1) (-1) (-1) (-3) :=
  certify (row 0 3 1 2 4 6 5) (row 4 6 0 1 3 5 2) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit277 : Covered 4 3 0 (-1) (-2) (-2) (-2) :=
  certify (row 1 3 0 2 4 5 6) (row 5 6 0 1 2 3 4) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit278 : Covered 4 3 0 (-1) (-1) (-2) (-3) :=
  certify (row 1 3 0 2 5 4 6) (row 5 6 0 1 4 2 3) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit279 : Covered 4 3 0 (-1) (-1) (-1) (-4) :=
  certify (row 1 3 0 2 4 5 6) (row 5 6 0 1 3 4 2) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit280 : Covered 4 3 0 0 (-2) (-2) (-3) :=
  certify (row 2 1 0 5 3 4 6) (row 6 4 0 5 1 2 3) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit281 : Covered 4 3 0 0 (-1) (-3) (-3) :=
  certify (row 1 3 0 4 2 5 6) (row 5 6 0 4 1 2 3) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit282 : Covered 4 3 0 0 (-1) (-2) (-4) :=
  certify (row 1 3 0 4 2 5 6) (row 5 6 0 4 1 3 2) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit283 : Covered 4 3 0 0 (-1) (-1) (-5) :=
  certify (row 1 3 0 2 4 5 6) (row 5 6 0 2 3 4 1) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit284 : Covered 4 3 0 0 0 (-3) (-4) :=
  certify (row 2 1 0 3 5 4 6) (row 6 4 0 3 5 1 2) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit285 : Covered 4 3 0 0 0 (-2) (-5) :=
  certify (row 1 3 0 2 4 5 6) (row 5 6 0 2 4 3 1) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit286 : Covered 4 3 1 (-2) (-2) (-2) (-2) :=
  certify (row 1 3 0 2 4 5 6) (row 5 6 1 0 2 3 4) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit287 : Covered 4 3 1 (-1) (-2) (-2) (-3) :=
  certify (row 0 2 5 1 3 4 6) (row 4 5 6 0 1 2 3) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit288 : Covered 4 3 1 (-1) (-1) (-3) (-3) :=
  certify (row 0 3 4 1 2 5 6) (row 4 6 5 0 1 2 3) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit289 : Covered 4 3 1 (-1) (-1) (-2) (-4) :=
  certify (row 0 3 4 1 2 5 6) (row 4 6 5 0 1 3 2) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit290 : Covered 4 3 1 (-1) (-1) (-1) (-5) :=
  certify (row 2 0 4 1 3 5 6) (row 6 3 5 0 2 4 1) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit291 : Covered 4 3 1 0 (-2) (-3) (-3) :=
  certify (row 2 1 4 0 3 5 6) (row 6 4 5 0 1 2 3) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit292 : Covered 4 3 1 0 (-2) (-2) (-4) :=
  certify (row 2 1 4 0 3 5 6) (row 6 4 5 0 1 3 2) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit293 : Covered 4 3 1 0 (-1) (-3) (-4) :=
  certify (row 1 3 2 0 5 4 6) (row 5 6 3 0 4 1 2) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit294 : Covered 4 3 1 0 (-1) (-2) (-5) :=
  certify (row 2 1 4 0 3 5 6) (row 6 4 5 0 2 3 1) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit295 : Covered 4 3 1 0 0 (-4) (-4) :=
  certify (row 1 3 2 0 4 5 6) (row 5 6 3 0 4 1 2) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit296 : Covered 4 3 1 0 0 (-3) (-5) :=
  certify (row 1 3 2 0 4 5 6) (row 5 6 3 0 4 2 1) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit297 : Covered 4 3 1 1 (-3) (-3) (-3) :=
  certify (row 2 1 0 4 3 5 6) (row 6 4 1 5 0 2 3) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit298 : Covered 4 3 1 1 (-2) (-3) (-4) :=
  certify (row 1 0 3 5 2 4 6) (row 5 3 4 6 0 1 2) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit299 : Covered 4 3 1 1 (-2) (-2) (-5) :=
  certify (row 0 3 1 4 2 5 6) (row 4 6 2 5 0 3 1) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit300 : Covered 4 3 1 1 (-1) (-4) (-4) :=
  certify (row 2 0 3 4 1 5 6) (row 6 3 4 5 0 1 2) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit301 : Covered 4 3 1 1 (-1) (-3) (-5) :=
  certify (row 2 0 3 4 1 5 6) (row 6 3 4 5 0 2 1) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit302 : Covered 4 3 1 1 0 (-4) (-5) :=
  certify (row 2 0 1 3 5 4 6) (row 6 3 2 4 5 0 1) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit303 : Covered 4 3 2 (-2) (-2) (-2) (-3) :=
  certify (row 1 0 4 2 3 6 5) (row 5 3 6 0 1 4 2) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit304 : Covered 4 3 2 (-1) (-2) (-3) (-3) :=
  certify (row 0 2 4 1 3 5 6) (row 4 5 6 0 1 2 3) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit305 : Covered 4 3 2 (-1) (-2) (-2) (-4) :=
  certify (row 0 2 4 1 3 5 6) (row 4 5 6 0 1 3 2) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit306 : Covered 4 3 2 (-1) (-1) (-3) (-4) :=
  certify (row 2 0 3 1 5 4 6) (row 6 3 5 0 4 1 2) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit307 : Covered 4 3 2 (-1) (-1) (-2) (-5) :=
  certify (row 0 2 4 1 3 5 6) (row 4 5 6 0 2 3 1) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit308 : Covered 4 3 2 0 (-3) (-3) (-3) :=
  certify (row 2 1 3 0 4 5 6) (row 6 4 5 0 1 2 3) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit309 : Covered 4 3 2 0 (-2) (-3) (-4) :=
  certify (row 2 1 3 0 5 4 6) (row 6 4 5 0 3 1 2) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit310 : Covered 4 3 2 0 (-2) (-2) (-5) :=
  certify (row 2 1 3 0 4 5 6) (row 6 4 5 0 2 3 1) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit311 : Covered 4 3 2 0 (-1) (-4) (-4) :=
  certify (row 2 1 3 0 4 5 6) (row 6 4 5 0 3 1 2) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit312 : Covered 4 3 2 0 (-1) (-3) (-5) :=
  certify (row 2 1 3 0 4 5 6) (row 6 4 5 0 3 2 1) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit313 : Covered 4 3 2 0 0 (-4) (-5) :=
  certify (row 2 1 0 3 5 4 6) (row 6 4 2 3 5 0 1) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit314 : Covered 4 3 2 1 (-3) (-3) (-4) :=
  certify (row 1 0 2 5 3 4 6) (row 5 3 4 6 0 1 2) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit315 : Covered 4 3 2 1 (-2) (-4) (-4) :=
  certify (row 1 0 4 3 2 5 6) (row 5 3 6 4 0 1 2) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit316 : Covered 4 3 2 1 (-2) (-3) (-5) :=
  certify (row 1 0 4 3 2 5 6) (row 5 3 6 4 0 2 1) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit317 : Covered 4 3 2 1 (-1) (-4) (-5) :=
  certify (row 1 3 0 2 5 4 6) (row 5 6 2 3 4 0 1) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit318 : Covered 4 3 2 2 (-3) (-4) (-4) :=
  certify (row 1 0 2 4 3 5 6) (row 5 3 4 6 0 1 2) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit319 : Covered 4 3 2 2 (-3) (-3) (-5) :=
  certify (row 1 0 2 4 3 5 6) (row 5 3 4 6 0 2 1) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit320 : Covered 4 3 2 2 (-2) (-4) (-5) :=
  certify (row 2 1 0 3 5 4 6) (row 6 4 2 5 3 0 1) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit321 : Covered 4 3 3 (-2) (-2) (-3) (-3) :=
  certify (row 1 0 3 2 6 4 5) (row 5 3 6 0 4 1 2) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit322 : Covered 4 3 3 (-2) (-2) (-2) (-4) :=
  certify (row 1 0 3 2 4 6 5) (row 5 3 6 0 2 4 1) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit323 : Covered 4 3 3 (-1) (-3) (-3) (-3) :=
  certify (row 0 2 3 1 4 5 6) (row 4 5 6 0 1 2 3) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit324 : Covered 4 3 3 (-1) (-2) (-3) (-4) :=
  certify (row 0 2 3 1 5 4 6) (row 4 5 6 0 3 1 2) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit325 : Covered 4 3 3 (-1) (-2) (-2) (-5) :=
  certify (row 0 2 3 1 4 5 6) (row 4 5 6 0 2 3 1) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit326 : Covered 4 3 3 (-1) (-1) (-4) (-4) :=
  certify (row 0 2 3 1 4 5 6) (row 4 5 6 0 3 1 2) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit327 : Covered 4 3 3 (-1) (-1) (-3) (-5) :=
  certify (row 0 2 3 1 4 5 6) (row 4 5 6 0 3 2 1) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit328 : Covered 4 3 3 0 (-3) (-3) (-4) :=
  certify (row 2 0 1 5 3 4 6) (row 6 3 4 5 0 1 2) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit329 : Covered 4 3 3 0 (-2) (-4) (-4) :=
  certify (row 1 0 3 4 2 5 6) (row 5 3 6 4 0 1 2) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit330 : Covered 4 3 3 0 (-2) (-3) (-5) :=
  certify (row 1 0 3 4 2 5 6) (row 5 3 6 4 0 2 1) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit331 : Covered 4 3 3 0 (-1) (-4) (-5) :=
  certify (row 1 0 3 2 5 4 6) (row 5 3 6 2 4 0 1) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit332 : Covered 4 3 3 1 (-3) (-4) (-4) :=
  certify (row 2 0 1 4 3 5 6) (row 6 3 4 5 0 1 2) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit333 : Covered 4 3 3 1 (-3) (-3) (-5) :=
  certify (row 2 0 1 4 3 5 6) (row 6 3 4 5 0 2 1) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit334 : Covered 4 3 3 1 (-2) (-4) (-5) :=
  certify (row 0 2 3 1 5 4 6) (row 4 5 6 2 3 0 1) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit335 : Covered 4 4 (-1) (-1) (-2) (-2) (-2) :=
  certify (row 0 2 1 6 3 4 5) (row 4 6 0 5 1 2 3) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit336 : Covered 4 4 (-1) (-1) (-1) (-2) (-3) :=
  certify (row 0 2 1 4 6 3 5) (row 4 6 0 3 5 1 2) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit337 : Covered 4 4 (-1) (-1) (-1) (-1) (-4) :=
  certify (row 0 2 1 3 4 6 5) (row 4 6 0 2 3 5 1) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit338 : Covered 4 4 0 (-2) (-2) (-2) (-2) :=
  certify (row 1 2 0 3 4 5 6) (row 5 6 0 1 2 3 4) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit339 : Covered 4 4 0 (-1) (-2) (-2) (-3) :=
  certify (row 1 2 0 5 3 4 6) (row 5 6 0 4 1 2 3) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit340 : Covered 4 4 0 (-1) (-1) (-3) (-3) :=
  certify (row 1 2 0 3 5 4 6) (row 5 6 0 2 4 1 3) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit341 : Covered 4 4 0 (-1) (-1) (-2) (-4) :=
  certify (row 1 2 0 4 5 3 6) (row 5 6 0 3 4 1 2) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit342 : Covered 4 4 0 (-1) (-1) (-1) (-5) :=
  certify (row 1 2 0 3 4 5 6) (row 5 6 0 2 3 4 1) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit343 : Covered 4 4 0 0 (-2) (-3) (-3) :=
  certify (row 1 2 0 4 3 5 6) (row 5 6 0 4 1 2 3) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit344 : Covered 4 4 0 0 (-2) (-2) (-4) :=
  certify (row 1 2 0 4 3 5 6) (row 5 6 0 4 1 3 2) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit345 : Covered 4 4 0 0 (-1) (-3) (-4) :=
  certify (row 1 2 0 3 5 4 6) (row 5 6 0 3 4 1 2) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit346 : Covered 4 4 0 0 (-1) (-2) (-5) :=
  certify (row 1 2 0 4 3 5 6) (row 5 6 0 4 2 3 1) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit347 : Covered 4 4 0 0 0 (-4) (-4) :=
  certify (row 1 2 0 3 4 5 6) (row 5 6 0 3 4 1 2) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit348 : Covered 4 4 0 0 0 (-3) (-5) :=
  certify (row 1 2 0 3 4 5 6) (row 5 6 0 3 4 2 1) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit349 : Covered 4 4 1 (-2) (-2) (-2) (-3) :=
  certify (row 0 1 5 2 3 4 6) (row 4 5 6 0 1 2 3) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit350 : Covered 4 4 1 (-1) (-2) (-3) (-3) :=
  certify (row 0 2 4 1 3 5 6) (row 4 6 5 0 1 2 3) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit351 : Covered 4 4 1 (-1) (-2) (-2) (-4) :=
  certify (row 0 2 4 1 3 5 6) (row 4 6 5 0 1 3 2) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit352 : Covered 4 4 1 (-1) (-1) (-3) (-4) :=
  certify (row 0 2 4 1 3 6 5) (row 4 6 5 0 2 3 1) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit353 : Covered 4 4 1 (-1) (-1) (-2) (-5) :=
  certify (row 0 2 4 1 3 5 6) (row 4 6 5 0 2 3 1) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit354 : Covered 4 4 1 0 (-3) (-3) (-3) :=
  certify (row 1 2 3 0 4 5 6) (row 5 6 4 0 1 2 3) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit355 : Covered 4 4 1 0 (-2) (-3) (-4) :=
  certify (row 1 2 3 0 5 4 6) (row 5 6 4 0 3 1 2) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit356 : Covered 4 4 1 0 (-2) (-2) (-5) :=
  certify (row 1 2 3 0 4 5 6) (row 5 6 4 0 2 3 1) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit357 : Covered 4 4 1 0 (-1) (-4) (-4) :=
  certify (row 1 2 3 0 4 5 6) (row 5 6 4 0 3 1 2) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit358 : Covered 4 4 1 0 (-1) (-3) (-5) :=
  certify (row 1 2 3 0 4 5 6) (row 5 6 4 0 3 2 1) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit359 : Covered 4 4 1 0 0 (-4) (-5) :=
  certify (row 0 2 1 3 5 4 6) (row 4 6 2 3 5 0 1) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit360 : Covered 4 4 1 1 (-3) (-3) (-4) :=
  certify (row 0 1 2 5 3 4 6) (row 4 5 3 6 0 1 2) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit361 : Covered 4 4 1 1 (-2) (-4) (-4) :=
  certify (row 1 2 0 3 5 4 6) (row 5 6 1 4 3 0 2) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit362 : Covered 4 4 1 1 (-2) (-3) (-5) :=
  certify (row 0 2 1 4 5 3 6) (row 4 6 2 5 3 0 1) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit363 : Covered 4 4 1 1 (-1) (-4) (-5) :=
  certify (row 0 1 2 5 3 4 6) (row 4 5 3 6 2 0 1) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit364 : Covered 4 4 2 (-2) (-2) (-3) (-3) :=
  certify (row 0 1 4 2 3 5 6) (row 4 5 6 0 1 2 3) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit365 : Covered 4 4 2 (-2) (-2) (-2) (-4) :=
  certify (row 0 1 4 2 3 5 6) (row 4 5 6 0 1 3 2) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit366 : Covered 4 4 2 (-1) (-3) (-3) (-3) :=
  certify (row 0 2 3 1 4 5 6) (row 4 6 5 0 1 2 3) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit367 : Covered 4 4 2 (-1) (-2) (-3) (-4) :=
  certify (row 0 2 3 1 5 4 6) (row 4 6 5 0 3 1 2) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit368 : Covered 4 4 2 (-1) (-2) (-2) (-5) :=
  certify (row 0 2 3 1 4 5 6) (row 4 6 5 0 2 3 1) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit369 : Covered 4 4 2 (-1) (-1) (-4) (-4) :=
  certify (row 0 2 3 1 4 5 6) (row 4 6 5 0 3 1 2) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit370 : Covered 4 4 2 (-1) (-1) (-3) (-5) :=
  certify (row 0 2 3 1 4 5 6) (row 4 6 5 0 3 2 1) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit371 : Covered 4 4 2 0 (-3) (-3) (-4) :=
  certify (row 0 2 1 5 3 4 6) (row 4 6 3 5 0 1 2) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit372 : Covered 4 4 2 0 (-2) (-4) (-4) :=
  certify (row 0 1 4 3 2 5 6) (row 4 5 6 3 0 1 2) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit373 : Covered 4 4 2 0 (-2) (-3) (-5) :=
  certify (row 0 1 4 3 2 5 6) (row 4 5 6 3 0 2 1) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit374 : Covered 4 4 2 0 (-1) (-4) (-5) :=
  certify (row 1 2 0 3 5 4 6) (row 5 6 2 3 4 0 1) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit375 : Covered 4 4 2 1 (-3) (-4) (-4) :=
  certify (row 0 2 1 4 3 5 6) (row 4 6 3 5 0 1 2) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit376 : Covered 4 4 2 1 (-3) (-3) (-5) :=
  certify (row 0 2 1 4 3 5 6) (row 4 6 3 5 0 2 1) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit377 : Covered 4 4 2 1 (-2) (-4) (-5) :=
  certify (row 1 2 0 3 5 4 6) (row 5 6 2 4 3 0 1) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit378 : Covered 4 4 3 (-2) (-3) (-3) (-3) :=
  certify (row 0 1 3 2 4 5 6) (row 4 5 6 0 1 2 3) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit379 : Covered 4 4 3 (-2) (-2) (-3) (-4) :=
  certify (row 0 1 3 2 5 4 6) (row 4 5 6 0 3 1 2) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit380 : Covered 4 4 3 (-2) (-2) (-2) (-5) :=
  certify (row 0 1 3 2 4 5 6) (row 4 5 6 0 2 3 1) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit381 : Covered 4 4 3 (-1) (-3) (-3) (-4) :=
  certify (row 1 2 0 5 3 4 6) (row 5 6 3 4 0 1 2) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit382 : Covered 4 4 3 (-1) (-2) (-4) (-4) :=
  certify (row 0 1 3 4 2 5 6) (row 4 5 6 3 0 1 2) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit383 : Covered 4 4 3 (-1) (-2) (-3) (-5) :=
  certify (row 0 1 3 4 2 5 6) (row 4 5 6 3 0 2 1) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit384 : Covered 4 4 3 (-1) (-1) (-4) (-5) :=
  certify (row 1 2 0 3 5 4 6) (row 5 6 3 2 4 0 1) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit385 : Covered 4 4 3 0 (-3) (-4) (-4) :=
  certify (row 1 2 0 4 3 5 6) (row 5 6 3 4 0 1 2) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit386 : Covered 4 4 3 0 (-3) (-3) (-5) :=
  certify (row 1 2 0 4 3 5 6) (row 5 6 3 4 0 2 1) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit387 : Covered 4 4 3 0 (-2) (-4) (-5) :=
  certify (row 0 1 3 2 5 4 6) (row 4 5 6 2 3 0 1) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit388 : Covered 5 0 (-1) (-1) (-1) (-1) (-1) :=
  certify (row 1 0 2 3 4 5 6) (row 6 0 1 2 3 4 5) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit389 : Covered 5 0 0 (-1) (-1) (-1) (-2) :=
  certify (row 1 0 5 2 3 4 6) (row 6 0 5 1 2 3 4) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit390 : Covered 5 0 0 0 (-1) (-2) (-2) :=
  certify (row 1 0 3 5 2 4 6) (row 6 0 3 5 1 2 4) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit391 : Covered 5 0 0 0 (-1) (-1) (-3) :=
  certify (row 1 0 4 5 2 3 6) (row 6 0 4 5 1 2 3) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit392 : Covered 5 0 0 0 0 (-2) (-3) :=
  certify (row 1 0 2 4 5 3 6) (row 6 0 2 4 5 1 3) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit393 : Covered 5 0 0 0 0 (-1) (-4) :=
  certify (row 1 0 3 4 5 2 6) (row 6 0 3 4 5 1 2) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit394 : Covered 5 0 0 0 0 0 (-5) :=
  certify (row 1 0 2 3 4 5 6) (row 6 0 2 3 4 5 1) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit395 : Covered 5 1 (-1) (-1) (-1) (-1) (-2) :=
  certify (row 0 5 1 2 3 4 6) (row 5 6 0 1 2 3 4) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit396 : Covered 5 1 0 (-1) (-1) (-2) (-2) :=
  certify (row 1 4 0 2 3 5 6) (row 6 5 0 1 2 3 4) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit397 : Covered 5 1 0 (-1) (-1) (-1) (-3) :=
  certify (row 1 4 0 2 3 5 6) (row 6 5 0 1 2 4 3) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit398 : Covered 5 1 0 0 (-2) (-2) (-2) :=
  certify (row 1 4 0 2 3 5 6) (row 6 5 0 2 1 3 4) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit399 : Covered 5 1 0 0 (-1) (-2) (-3) :=
  certify (row 1 3 0 5 2 4 6) (row 6 4 0 5 1 2 3) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit400 : Covered 5 1 0 0 (-1) (-1) (-4) :=
  certify (row 1 4 0 3 2 5 6) (row 6 5 0 3 1 4 2) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit401 : Covered 5 1 0 0 0 (-3) (-3) :=
  certify (row 1 3 0 2 5 4 6) (row 6 4 0 2 5 1 3) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit402 : Covered 5 1 0 0 0 (-2) (-4) :=
  certify (row 1 2 0 4 5 3 6) (row 6 3 0 4 5 1 2) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit403 : Covered 5 1 0 0 0 (-1) (-5) :=
  certify (row 1 4 0 2 3 5 6) (row 6 5 0 2 3 4 1) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit404 : Covered 5 1 1 (-1) (-2) (-2) (-2) :=
  certify (row 0 2 5 1 3 4 6) (row 5 3 6 0 1 2 4) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit405 : Covered 5 1 1 (-1) (-1) (-2) (-3) :=
  certify (row 0 3 5 1 2 4 6) (row 5 4 6 0 1 2 3) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit406 : Covered 5 1 1 (-1) (-1) (-1) (-4) :=
  certify (row 0 3 5 1 2 4 6) (row 5 4 6 0 1 3 2) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit407 : Covered 5 1 1 0 (-2) (-2) (-3) :=
  certify (row 1 2 4 0 3 6 5) (row 6 3 5 0 1 4 2) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit408 : Covered 5 1 1 0 (-1) (-3) (-3) :=
  certify (row 1 3 4 0 2 5 6) (row 6 4 5 0 1 2 3) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit409 : Covered 5 1 1 0 (-1) (-2) (-4) :=
  certify (row 1 3 4 0 2 5 6) (row 6 4 5 0 1 3 2) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit410 : Covered 5 1 1 0 (-1) (-1) (-5) :=
  certify (row 1 2 4 0 3 5 6) (row 6 3 5 0 2 4 1) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit411 : Covered 5 1 1 0 0 (-3) (-4) :=
  certify (row 1 2 3 0 5 4 6) (row 6 3 4 0 5 1 2) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit412 : Covered 5 1 1 0 0 (-2) (-5) :=
  certify (row 1 3 4 0 2 5 6) (row 6 4 5 0 2 3 1) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit413 : Covered 5 1 1 1 (-2) (-3) (-3) :=
  certify (row 1 0 3 4 2 5 6) (row 6 1 4 5 0 2 3) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit414 : Covered 5 1 1 1 (-2) (-2) (-4) :=
  certify (row 1 0 3 4 2 5 6) (row 6 1 4 5 0 3 2) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit415 : Covered 5 1 1 1 (-1) (-3) (-4) :=
  certify (row 0 2 3 5 1 4 6) (row 5 3 4 6 0 1 2) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit416 : Covered 5 1 1 1 (-1) (-2) (-5) :=
  certify (row 0 2 3 5 1 4 6) (row 5 3 4 6 0 2 1) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit417 : Covered 5 1 1 1 0 (-4) (-4) :=
  certify (row 1 2 3 4 0 5 6) (row 6 3 4 5 0 1 2) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit418 : Covered 5 1 1 1 0 (-3) (-5) :=
  certify (row 1 2 3 4 0 5 6) (row 6 3 4 5 0 2 1) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit419 : Covered 5 1 1 1 1 (-4) (-5) :=
  certify (row 0 1 2 3 5 4 6) (row 5 2 3 4 6 0 1) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit420 : Covered 5 2 (-1) (-1) (-1) (-2) (-2) :=
  certify (row 0 4 1 2 3 5 6) (row 5 6 0 1 2 3 4) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit421 : Covered 5 2 (-1) (-1) (-1) (-1) (-3) :=
  certify (row 0 4 1 2 3 5 6) (row 5 6 0 1 2 4 3) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit422 : Covered 5 2 0 (-1) (-2) (-2) (-2) :=
  certify (row 1 3 0 2 4 5 6) (row 6 5 0 1 2 3 4) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit423 : Covered 5 2 0 (-1) (-1) (-2) (-3) :=
  certify (row 1 3 0 2 5 4 6) (row 6 5 0 1 4 2 3) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit424 : Covered 5 2 0 (-1) (-1) (-1) (-4) :=
  certify (row 1 3 0 2 4 5 6) (row 6 5 0 1 3 4 2) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit425 : Covered 5 2 0 0 (-2) (-2) (-3) :=
  certify (row 1 2 0 5 3 4 6) (row 6 4 0 5 1 2 3) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit426 : Covered 5 2 0 0 (-1) (-3) (-3) :=
  certify (row 1 3 0 4 2 5 6) (row 6 5 0 4 1 2 3) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit427 : Covered 5 2 0 0 (-1) (-2) (-4) :=
  certify (row 1 3 0 4 2 5 6) (row 6 5 0 4 1 3 2) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit428 : Covered 5 2 0 0 (-1) (-1) (-5) :=
  certify (row 1 3 0 2 4 5 6) (row 6 5 0 2 3 4 1) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit429 : Covered 5 2 0 0 0 (-3) (-4) :=
  certify (row 1 2 0 3 5 4 6) (row 6 4 0 3 5 1 2) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit430 : Covered 5 2 0 0 0 (-2) (-5) :=
  certify (row 1 3 0 2 4 5 6) (row 6 5 0 2 4 3 1) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit431 : Covered 5 2 1 (-2) (-2) (-2) (-2) :=
  certify (row 1 3 0 2 4 5 6) (row 6 5 1 0 2 3 4) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit432 : Covered 5 2 1 (-1) (-2) (-2) (-3) :=
  certify (row 0 2 5 1 3 4 6) (row 5 4 6 0 1 2 3) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit433 : Covered 5 2 1 (-1) (-1) (-3) (-3) :=
  certify (row 0 4 3 1 2 5 6) (row 5 6 4 0 1 2 3) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit434 : Covered 5 2 1 (-1) (-1) (-2) (-4) :=
  certify (row 0 4 3 1 2 5 6) (row 5 6 4 0 1 3 2) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit435 : Covered 5 2 1 (-1) (-1) (-1) (-5) :=
  certify (row 0 4 2 1 3 5 6) (row 5 6 3 0 2 4 1) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit436 : Covered 5 2 1 0 (-2) (-3) (-3) :=
  certify (row 1 2 4 0 3 5 6) (row 6 4 5 0 1 2 3) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit437 : Covered 5 2 1 0 (-2) (-2) (-4) :=
  certify (row 1 2 4 0 3 5 6) (row 6 4 5 0 1 3 2) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit438 : Covered 5 2 1 0 (-1) (-3) (-4) :=
  certify (row 1 3 2 0 5 4 6) (row 6 5 3 0 4 1 2) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit439 : Covered 5 2 1 0 (-1) (-2) (-5) :=
  certify (row 1 2 4 0 3 5 6) (row 6 4 5 0 2 3 1) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit440 : Covered 5 2 1 0 0 (-4) (-4) :=
  certify (row 1 3 2 0 4 5 6) (row 6 5 3 0 4 1 2) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit441 : Covered 5 2 1 0 0 (-3) (-5) :=
  certify (row 1 3 2 0 4 5 6) (row 6 5 3 0 4 2 1) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit442 : Covered 5 2 1 1 (-3) (-3) (-3) :=
  certify (row 1 2 0 4 3 5 6) (row 6 4 1 5 0 2 3) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit443 : Covered 5 2 1 1 (-2) (-3) (-4) :=
  certify (row 0 1 3 5 2 4 6) (row 5 3 4 6 0 1 2) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit444 : Covered 5 2 1 1 (-2) (-2) (-5) :=
  certify (row 1 0 3 4 2 5 6) (row 6 2 4 5 0 3 1) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit445 : Covered 5 2 1 1 (-1) (-4) (-4) :=
  certify (row 0 4 2 3 1 5 6) (row 5 6 3 4 0 1 2) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit446 : Covered 5 2 1 1 (-1) (-3) (-5) :=
  certify (row 0 4 2 3 1 5 6) (row 5 6 3 4 0 2 1) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit447 : Covered 5 2 1 1 0 (-4) (-5) :=
  certify (row 1 0 2 3 5 4 6) (row 6 2 3 4 5 0 1) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit448 : Covered 5 2 2 (-2) (-2) (-2) (-3) :=
  certify (row 0 1 4 2 3 6 5) (row 5 3 6 0 1 4 2) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit449 : Covered 5 2 2 (-1) (-2) (-3) (-3) :=
  certify (row 0 2 4 1 3 5 6) (row 5 4 6 0 1 2 3) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit450 : Covered 5 2 2 (-1) (-2) (-2) (-4) :=
  certify (row 0 2 4 1 3 5 6) (row 5 4 6 0 1 3 2) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit451 : Covered 5 2 2 (-1) (-1) (-3) (-4) :=
  certify (row 0 2 4 1 3 6 5) (row 5 4 6 0 2 3 1) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit452 : Covered 5 2 2 (-1) (-1) (-2) (-5) :=
  certify (row 0 2 4 1 3 5 6) (row 5 4 6 0 2 3 1) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit453 : Covered 5 2 2 0 (-3) (-3) (-3) :=
  certify (row 1 2 3 0 4 5 6) (row 6 4 5 0 1 2 3) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit454 : Covered 5 2 2 0 (-2) (-3) (-4) :=
  certify (row 1 2 3 0 5 4 6) (row 6 4 5 0 3 1 2) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit455 : Covered 5 2 2 0 (-2) (-2) (-5) :=
  certify (row 1 2 3 0 4 5 6) (row 6 4 5 0 2 3 1) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit456 : Covered 5 2 2 0 (-1) (-4) (-4) :=
  certify (row 1 2 3 0 4 5 6) (row 6 4 5 0 3 1 2) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit457 : Covered 5 2 2 0 (-1) (-3) (-5) :=
  certify (row 1 2 3 0 4 5 6) (row 6 4 5 0 3 2 1) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit458 : Covered 5 2 2 0 0 (-4) (-5) :=
  certify (row 1 0 2 3 5 4 6) (row 6 2 4 3 5 0 1) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit459 : Covered 5 2 2 1 (-3) (-3) (-4) :=
  certify (row 0 1 2 5 3 4 6) (row 5 3 4 6 0 1 2) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit460 : Covered 5 2 2 1 (-2) (-4) (-4) :=
  certify (row 0 1 4 3 2 5 6) (row 5 3 6 4 0 1 2) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit461 : Covered 5 2 2 1 (-2) (-3) (-5) :=
  certify (row 0 1 4 3 2 5 6) (row 5 3 6 4 0 2 1) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit462 : Covered 5 2 2 1 (-1) (-4) (-5) :=
  certify (row 1 0 3 2 5 4 6) (row 6 2 5 3 4 0 1) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit463 : Covered 5 2 2 2 (-3) (-4) (-4) :=
  certify (row 0 1 2 4 3 5 6) (row 5 3 4 6 0 1 2) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit464 : Covered 5 2 2 2 (-3) (-3) (-5) :=
  certify (row 0 1 2 4 3 5 6) (row 5 3 4 6 0 2 1) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit465 : Covered 5 2 2 2 (-2) (-4) (-5) :=
  certify (row 1 0 2 3 5 4 6) (row 6 2 4 5 3 0 1) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit466 : Covered 5 3 (-1) (-1) (-2) (-2) (-2) :=
  certify (row 0 3 1 2 4 5 6) (row 5 6 0 1 2 3 4) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit467 : Covered 5 3 (-1) (-1) (-1) (-2) (-3) :=
  certify (row 0 3 1 2 5 4 6) (row 5 6 0 1 4 2 3) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit468 : Covered 5 3 (-1) (-1) (-1) (-1) (-4) :=
  certify (row 0 3 1 2 4 5 6) (row 5 6 0 1 3 4 2) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit469 : Covered 5 3 0 (-2) (-2) (-2) (-2) :=
  certify (row 1 2 0 3 4 5 6) (row 6 5 0 1 2 3 4) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit470 : Covered 5 3 0 (-1) (-2) (-2) (-3) :=
  certify (row 1 2 0 5 3 4 6) (row 6 5 0 4 1 2 3) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit471 : Covered 5 3 0 (-1) (-1) (-3) (-3) :=
  certify (row 1 2 0 3 5 4 6) (row 6 5 0 2 4 1 3) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit472 : Covered 5 3 0 (-1) (-1) (-2) (-4) :=
  certify (row 1 2 0 4 5 3 6) (row 6 5 0 3 4 1 2) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit473 : Covered 5 3 0 (-1) (-1) (-1) (-5) :=
  certify (row 1 2 0 3 4 5 6) (row 6 5 0 2 3 4 1) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit474 : Covered 5 3 0 0 (-2) (-3) (-3) :=
  certify (row 1 2 0 4 3 5 6) (row 6 5 0 4 1 2 3) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit475 : Covered 5 3 0 0 (-2) (-2) (-4) :=
  certify (row 1 2 0 4 3 5 6) (row 6 5 0 4 1 3 2) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit476 : Covered 5 3 0 0 (-1) (-3) (-4) :=
  certify (row 1 2 0 3 5 4 6) (row 6 5 0 3 4 1 2) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit477 : Covered 5 3 0 0 (-1) (-2) (-5) :=
  certify (row 1 2 0 4 3 5 6) (row 6 5 0 4 2 3 1) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit478 : Covered 5 3 0 0 0 (-4) (-4) :=
  certify (row 1 2 0 3 4 5 6) (row 6 5 0 3 4 1 2) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit479 : Covered 5 3 0 0 0 (-3) (-5) :=
  certify (row 1 2 0 3 4 5 6) (row 6 5 0 3 4 2 1) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit480 : Covered 5 3 1 (-2) (-2) (-2) (-3) :=
  certify (row 0 1 5 2 3 4 6) (row 5 4 6 0 1 2 3) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit481 : Covered 5 3 1 (-1) (-2) (-3) (-3) :=
  certify (row 0 3 2 1 6 4 5) (row 5 6 3 0 4 1 2) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit482 : Covered 5 3 1 (-1) (-2) (-2) (-4) :=
  certify (row 0 3 2 1 4 6 5) (row 5 6 3 0 2 4 1) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit483 : Covered 5 3 1 (-1) (-1) (-3) (-4) :=
  certify (row 0 3 2 1 5 4 6) (row 5 6 3 0 4 1 2) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit484 : Covered 5 3 1 (-1) (-1) (-2) (-5) :=
  certify (row 0 3 2 1 5 4 6) (row 5 6 3 0 4 2 1) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit485 : Covered 5 3 1 0 (-3) (-3) (-3) :=
  certify (row 1 2 3 0 4 5 6) (row 6 5 4 0 1 2 3) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit486 : Covered 5 3 1 0 (-2) (-3) (-4) :=
  certify (row 1 2 3 0 5 4 6) (row 6 5 4 0 3 1 2) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit487 : Covered 5 3 1 0 (-2) (-2) (-5) :=
  certify (row 1 2 3 0 4 5 6) (row 6 5 4 0 2 3 1) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit488 : Covered 5 3 1 0 (-1) (-4) (-4) :=
  certify (row 1 2 3 0 4 5 6) (row 6 5 4 0 3 1 2) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit489 : Covered 5 3 1 0 (-1) (-3) (-5) :=
  certify (row 1 2 3 0 4 5 6) (row 6 5 4 0 3 2 1) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit490 : Covered 5 3 1 0 0 (-4) (-5) :=
  certify (row 1 0 3 2 5 4 6) (row 6 3 4 2 5 0 1) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit491 : Covered 5 3 1 1 (-3) (-3) (-4) :=
  certify (row 0 1 2 5 3 4 6) (row 5 4 3 6 0 1 2) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit492 : Covered 5 3 1 1 (-2) (-4) (-4) :=
  certify (row 1 0 3 4 2 5 6) (row 6 3 4 5 0 1 2) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit493 : Covered 5 3 1 1 (-2) (-3) (-5) :=
  certify (row 1 0 3 4 2 5 6) (row 6 3 4 5 0 2 1) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit494 : Covered 5 3 1 1 (-1) (-4) (-5) :=
  certify (row 0 3 1 2 5 4 6) (row 5 6 2 3 4 0 1) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit495 : Covered 5 3 2 (-2) (-2) (-3) (-3) :=
  certify (row 0 1 4 2 3 5 6) (row 5 4 6 0 1 2 3) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit496 : Covered 5 3 2 (-2) (-2) (-2) (-4) :=
  certify (row 0 1 4 2 3 5 6) (row 5 4 6 0 1 3 2) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit497 : Covered 5 3 2 (-1) (-3) (-3) (-3) :=
  certify (row 0 3 2 1 4 5 6) (row 5 6 4 0 1 2 3) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit498 : Covered 5 3 2 (-1) (-2) (-3) (-4) :=
  certify (row 0 3 2 1 5 4 6) (row 5 6 4 0 3 1 2) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit499 : Covered 5 3 2 (-1) (-2) (-2) (-5) :=
  certify (row 0 3 2 1 4 5 6) (row 5 6 4 0 2 3 1) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit500 : Covered 5 3 2 (-1) (-1) (-4) (-4) :=
  certify (row 0 3 2 1 4 5 6) (row 5 6 4 0 3 1 2) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit501 : Covered 5 3 2 (-1) (-1) (-3) (-5) :=
  certify (row 0 3 2 1 4 5 6) (row 5 6 4 0 3 2 1) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit502 : Covered 5 3 2 0 (-3) (-3) (-4) :=
  certify (row 1 0 2 5 3 4 6) (row 6 3 4 5 0 1 2) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit503 : Covered 5 3 2 0 (-2) (-4) (-4) :=
  certify (row 1 0 3 4 2 5 6) (row 6 3 5 4 0 1 2) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit504 : Covered 5 3 2 0 (-2) (-3) (-5) :=
  certify (row 1 0 3 4 2 5 6) (row 6 3 5 4 0 2 1) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit505 : Covered 5 3 2 0 (-1) (-4) (-5) :=
  certify (row 1 2 0 3 5 4 6) (row 6 5 2 3 4 0 1) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit506 : Covered 5 3 2 1 (-3) (-4) (-4) :=
  certify (row 1 0 2 4 3 5 6) (row 6 3 4 5 0 1 2) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit507 : Covered 5 3 2 1 (-3) (-3) (-5) :=
  certify (row 1 0 2 4 3 5 6) (row 6 3 4 5 0 2 1) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit508 : Covered 5 3 2 1 (-2) (-4) (-5) :=
  certify (row 1 2 0 3 5 4 6) (row 6 5 2 4 3 0 1) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit509 : Covered 5 3 3 (-2) (-3) (-3) (-3) :=
  certify (row 0 1 3 2 4 5 6) (row 5 4 6 0 1 2 3) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit510 : Covered 5 3 3 (-2) (-2) (-3) (-4) :=
  certify (row 0 1 3 2 5 4 6) (row 5 4 6 0 3 1 2) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit511 : Covered 5 3 3 (-2) (-2) (-2) (-5) :=
  certify (row 0 1 3 2 4 5 6) (row 5 4 6 0 2 3 1) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit512 : Covered 5 3 3 (-1) (-3) (-3) (-4) :=
  certify (row 1 0 2 5 3 4 6) (row 6 3 5 4 0 1 2) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit513 : Covered 5 3 3 (-1) (-2) (-4) (-4) :=
  certify (row 0 1 3 4 2 5 6) (row 5 4 6 3 0 1 2) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit514 : Covered 5 3 3 (-1) (-2) (-3) (-5) :=
  certify (row 0 1 3 4 2 5 6) (row 5 4 6 3 0 2 1) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit515 : Covered 5 3 3 (-1) (-1) (-4) (-5) :=
  certify (row 1 0 2 3 5 4 6) (row 6 3 5 2 4 0 1) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit516 : Covered 5 3 3 0 (-3) (-4) (-4) :=
  certify (row 1 0 2 4 3 5 6) (row 6 3 5 4 0 1 2) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit517 : Covered 5 3 3 0 (-3) (-3) (-5) :=
  certify (row 1 0 2 4 3 5 6) (row 6 3 5 4 0 2 1) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit518 : Covered 5 3 3 0 (-2) (-4) (-5) :=
  certify (row 0 1 3 2 5 4 6) (row 5 4 6 2 3 0 1) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit519 : Covered 5 4 (-1) (-2) (-2) (-2) (-2) :=
  certify (row 0 2 1 3 4 5 6) (row 5 6 0 1 2 3 4) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit520 : Covered 5 4 (-1) (-1) (-2) (-2) (-3) :=
  certify (row 0 2 1 5 3 4 6) (row 5 6 0 4 1 2 3) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit521 : Covered 5 4 (-1) (-1) (-1) (-3) (-3) :=
  certify (row 0 2 1 3 5 4 6) (row 5 6 0 2 4 1 3) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit522 : Covered 5 4 (-1) (-1) (-1) (-2) (-4) :=
  certify (row 0 2 1 4 5 3 6) (row 5 6 0 3 4 1 2) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit523 : Covered 5 4 (-1) (-1) (-1) (-1) (-5) :=
  certify (row 0 2 1 3 4 5 6) (row 5 6 0 2 3 4 1) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit524 : Covered 5 4 0 (-2) (-2) (-2) (-3) :=
  certify (row 1 0 5 2 3 4 6) (row 6 4 5 0 1 2 3) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit525 : Covered 5 4 0 (-1) (-2) (-3) (-3) :=
  certify (row 0 2 4 1 3 5 6) (row 5 6 4 0 1 2 3) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit526 : Covered 5 4 0 (-1) (-2) (-2) (-4) :=
  certify (row 0 2 4 1 3 5 6) (row 5 6 4 0 1 3 2) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit527 : Covered 5 4 0 (-1) (-1) (-3) (-4) :=
  certify (row 0 2 3 1 5 4 6) (row 5 6 3 0 4 1 2) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit528 : Covered 5 4 0 (-1) (-1) (-2) (-5) :=
  certify (row 0 2 4 1 3 5 6) (row 5 6 4 0 2 3 1) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit529 : Covered 5 4 0 0 (-3) (-3) (-3) :=
  certify (row 0 2 1 4 3 5 6) (row 5 6 1 4 0 2 3) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit530 : Covered 5 4 0 0 (-2) (-3) (-4) :=
  certify (row 1 0 3 5 2 4 6) (row 6 4 3 5 0 1 2) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit531 : Covered 5 4 0 0 (-2) (-2) (-5) :=
  certify (row 1 0 3 5 2 4 6) (row 6 4 3 5 0 2 1) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit532 : Covered 5 4 0 0 (-1) (-4) (-4) :=
  certify (row 0 2 3 4 1 5 6) (row 5 6 3 4 0 1 2) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit533 : Covered 5 4 0 0 (-1) (-3) (-5) :=
  certify (row 0 2 3 4 1 5 6) (row 5 6 3 4 0 2 1) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit534 : Covered 5 4 0 0 0 (-4) (-5) :=
  certify (row 1 0 2 3 5 4 6) (row 6 4 2 3 5 0 1) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit535 : Covered 5 4 1 (-2) (-2) (-3) (-3) :=
  certify (row 1 0 4 2 3 5 6) (row 6 4 5 0 1 2 3) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit536 : Covered 5 4 1 (-2) (-2) (-2) (-4) :=
  certify (row 1 0 4 2 3 5 6) (row 6 4 5 0 1 3 2) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit537 : Covered 5 4 1 (-1) (-3) (-3) (-3) :=
  certify (row 0 2 3 1 4 5 6) (row 5 6 4 0 1 2 3) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit538 : Covered 5 4 1 (-1) (-2) (-3) (-4) :=
  certify (row 0 2 3 1 5 4 6) (row 5 6 4 0 3 1 2) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit539 : Covered 5 4 1 (-1) (-2) (-2) (-5) :=
  certify (row 0 2 3 1 4 5 6) (row 5 6 4 0 2 3 1) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit540 : Covered 5 4 1 (-1) (-1) (-4) (-4) :=
  certify (row 0 2 3 1 4 5 6) (row 5 6 4 0 3 1 2) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit541 : Covered 5 4 1 (-1) (-1) (-3) (-5) :=
  certify (row 0 2 3 1 4 5 6) (row 5 6 4 0 3 2 1) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit542 : Covered 5 4 1 0 (-3) (-3) (-4) :=
  certify (row 1 0 2 5 3 4 6) (row 6 4 3 5 0 1 2) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit543 : Covered 5 4 1 0 (-2) (-4) (-4) :=
  certify (row 1 0 4 3 2 5 6) (row 6 4 5 3 0 1 2) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit544 : Covered 5 4 1 0 (-2) (-3) (-5) :=
  certify (row 1 0 4 3 2 5 6) (row 6 4 5 3 0 2 1) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit545 : Covered 5 4 1 0 (-1) (-4) (-5) :=
  certify (row 0 2 1 3 5 4 6) (row 5 6 2 3 4 0 1) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit546 : Covered 5 4 1 1 (-3) (-4) (-4) :=
  certify (row 1 0 2 4 3 5 6) (row 6 4 3 5 0 1 2) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit547 : Covered 5 4 1 1 (-3) (-3) (-5) :=
  certify (row 1 0 2 4 3 5 6) (row 6 4 3 5 0 2 1) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit548 : Covered 5 4 1 1 (-2) (-4) (-5) :=
  certify (row 0 2 1 3 5 4 6) (row 5 6 2 4 3 0 1) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit549 : Covered 5 4 2 (-2) (-3) (-3) (-3) :=
  certify (row 1 0 3 2 4 5 6) (row 6 4 5 0 1 2 3) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit550 : Covered 5 4 2 (-2) (-2) (-3) (-4) :=
  certify (row 1 0 3 2 5 4 6) (row 6 4 5 0 3 1 2) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit551 : Covered 5 4 2 (-2) (-2) (-2) (-5) :=
  certify (row 1 0 3 2 4 5 6) (row 6 4 5 0 2 3 1) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit552 : Covered 5 4 2 (-1) (-3) (-3) (-4) :=
  certify (row 0 2 1 5 3 4 6) (row 5 6 3 4 0 1 2) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit553 : Covered 5 4 2 (-1) (-2) (-4) (-4) :=
  certify (row 1 0 3 4 2 5 6) (row 6 4 5 3 0 1 2) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit554 : Covered 5 4 2 (-1) (-2) (-3) (-5) :=
  certify (row 1 0 3 4 2 5 6) (row 6 4 5 3 0 2 1) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit555 : Covered 5 4 2 (-1) (-1) (-4) (-5) :=
  certify (row 0 2 1 3 5 4 6) (row 5 6 3 2 4 0 1) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit556 : Covered 5 4 2 0 (-3) (-4) (-4) :=
  certify (row 0 2 1 4 3 5 6) (row 5 6 3 4 0 1 2) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit557 : Covered 5 4 2 0 (-3) (-3) (-5) :=
  certify (row 0 2 1 4 3 5 6) (row 5 6 3 4 0 2 1) (by unfold Rank.Fits Rank.Separate; decide)

theorem fit558 : Covered 5 4 2 0 (-2) (-4) (-5) :=
  certify (row 1 0 3 2 5 4 6) (row 6 4 5 2 3 0 1) (by unfold Rank.Fits Rank.Separate; decide)

theorem fail4 : Covered 2 2 2 2 (-3) (-3) (-3) := by
  intro A B C D E F G ord bound
  by_cases h3 : D < 2
  · exact fit60 _ _ _ _ _ _ _ ord (by omega)
  by_cases h6 : G < (-3)
  · exact fit68 _ _ _ _ _ _ _ ord (by omega)
  right
  rw [show A = 2 by omega, show B = 2 by omega, show C = 2 by omega, show D = 2 by omega, show E = (-3) by omega, show F = (-3) by omega, show G = (-3) by omega]
  unfold Bad
  right
  right
  right
  right
  rfl

theorem fail3 : Covered 3 3 3 (-2) (-2) (-2) (-3) := by
  intro A B C D E F G ord bound
  by_cases h2 : C < 3
  · exact fit164 _ _ _ _ _ _ _ ord (by omega)
  by_cases h5 : F < (-2)
  · exact fit184 _ _ _ _ _ _ _ ord (by omega)
  by_cases h6 : G < (-3)
  · exact fit185 _ _ _ _ _ _ _ ord (by omega)
  right
  rw [show A = 3 by omega, show B = 3 by omega, show C = 3 by omega, show D = (-2) by omega, show E = (-2) by omega, show F = (-2) by omega, show G = (-3) by omega]
  unfold Bad
  right
  right
  right
  left
  rfl

theorem fail2 : Covered 3 3 2 (-2) (-2) (-2) (-2) := by
  intro A B C D E F G ord bound
  by_cases h1 : B < 3
  · exact fit118 _ _ _ _ _ _ _ ord (by omega)
  by_cases h2 : C < 2
  · exact fit148 _ _ _ _ _ _ _ ord (by omega)
  by_cases h6 : G < (-2)
  · exact fit164 _ _ _ _ _ _ _ ord (by omega)
  right
  rw [show A = 3 by omega, show B = 3 by omega, show C = 2 by omega, show D = (-2) by omega, show E = (-2) by omega, show F = (-2) by omega, show G = (-2) by omega]
  unfold Bad
  right
  right
  left
  rfl

theorem fail1 : Covered 3 2 2 2 (-3) (-3) (-3) := by
  intro A B C D E F G ord bound
  by_cases h0 : A < 3
  · exact fail4 _ _ _ _ _ _ _ ord (by omega)
  by_cases h3 : D < 2
  · exact fit127 _ _ _ _ _ _ _ ord (by omega)
  by_cases h6 : G < (-3)
  · exact fit134 _ _ _ _ _ _ _ ord (by omega)
  right
  rw [show A = 3 by omega, show B = 2 by omega, show C = 2 by omega, show D = 2 by omega, show E = (-3) by omega, show F = (-3) by omega, show G = (-3) by omega]
  unfold Bad
  right
  left
  rfl

theorem fail0 : Covered 2 2 2 2 (-2) (-3) (-3) := by
  intro A B C D E F G ord bound
  by_cases h3 : D < 2
  · exact fit60 _ _ _ _ _ _ _ ord (by omega)
  by_cases h4 : E < (-2)
  · exact fail4 _ _ _ _ _ _ _ ord (by omega)
  by_cases h6 : G < (-3)
  · exact fit68 _ _ _ _ _ _ _ ord (by omega)
  right
  rw [show A = 2 by omega, show B = 2 by omega, show C = 2 by omega, show D = 2 by omega, show E = (-2) by omega, show F = (-3) by omega, show G = (-3) by omega]
  unfold Bad
  left
  rfl

theorem branch0 : C4 0 0 0 0 :=
  join4 0 0 0 0 0 0 (by decide) (last (join5 0 0 0 0 0 0 0 (by decide) (last (join6 0 0 0 0 0 0 0 fit0 (by decide)) (by decide))) (by decide))

theorem branch1 : C2 0 0 :=
  join2 0 0 0 0 (by decide) (last (join3 0 0 0 0 0 (by decide) (last branch0 (by decide))) (by decide))

theorem branch2 : C4 1 0 0 0 :=
  join4 1 0 0 0 0 0 (by decide) (last (join5 1 0 0 0 0 0 0 (by decide) (last (join6 1 0 0 0 0 0 (-1) fit1 (by decide)) (by decide))) (by decide))

theorem branch3 : C2 1 0 :=
  join2 1 0 0 0 (by decide) (last (join3 1 0 0 0 0 (by decide) (last branch2 (by decide))) (by decide))

theorem branch4 : C4 1 1 0 0 :=
  join4 1 1 0 0 0 0 (by decide) (last (join5 1 1 0 0 0 (-1) 0 (by decide) (prepend (join6 1 1 0 0 0 (-1) (-1) fit2 (by decide)) (last (join6 1 1 0 0 0 0 (-2) fit3 (by decide)) (by decide)))) (by decide))

theorem branch5 : C4 1 1 1 0 :=
  join4 1 1 1 0 (-1) 0 (by decide) (prepend (join5 1 1 1 0 (-1) (-1) (-1) (by decide) (last (join6 1 1 1 0 (-1) (-1) (-1) fit4 (by decide)) (by decide))) (last (join5 1 1 1 0 0 (-1) 0 (by decide) (prepend (join6 1 1 1 0 0 (-1) (-2) fit5 (by decide)) (last (join6 1 1 1 0 0 0 (-3) fit6 (by decide)) (by decide)))) (by decide)))

theorem branch6 : C4 1 1 1 1 :=
  join4 1 1 1 1 (-1) 1 (by decide) (prepend (join5 1 1 1 1 (-1) (-1) (-1) (by decide) (last (join6 1 1 1 1 (-1) (-1) (-2) fit7 (by decide)) (by decide))) (prepend (join5 1 1 1 1 0 (-2) 0 (by decide) (prepend (join6 1 1 1 1 0 (-2) (-2) fit8 (by decide)) (prepend (join6 1 1 1 1 0 (-1) (-3) fit9 (by decide)) (last (join6 1 1 1 1 0 0 (-4) fit10 (by decide)) (by decide))))) (last (join5 1 1 1 1 1 (-2) 0 (by decide) (prepend (join6 1 1 1 1 1 (-2) (-3) fit11 (by decide)) (prepend (join6 1 1 1 1 1 (-1) (-4) fit12 (by decide)) (last (join6 1 1 1 1 1 0 (-5) fit13 (by decide)) (by decide))))) (by decide))))

theorem branch7 : C2 1 1 :=
  join2 1 1 0 1 (by decide) (prepend (join3 1 1 0 0 0 (by decide) (last branch4 (by decide))) (last (join3 1 1 1 0 1 (by decide) (prepend branch5 (last branch6 (by decide)))) (by decide)))

theorem branch8 : C4 2 0 0 0 :=
  join4 2 0 0 0 0 0 (by decide) (last (join5 2 0 0 0 0 (-1) 0 (by decide) (prepend (join6 2 0 0 0 0 (-1) (-1) fit14 (by decide)) (last (join6 2 0 0 0 0 0 (-2) fit15 (by decide)) (by decide)))) (by decide))

theorem branch9 : C2 2 0 :=
  join2 2 0 0 0 (by decide) (last (join3 2 0 0 0 0 (by decide) (last branch8 (by decide))) (by decide))

theorem branch10 : C4 2 1 0 0 :=
  join4 2 1 0 0 (-1) 0 (by decide) (prepend (join5 2 1 0 0 (-1) (-1) (-1) (by decide) (last (join6 2 1 0 0 (-1) (-1) (-1) fit16 (by decide)) (by decide))) (last (join5 2 1 0 0 0 (-1) 0 (by decide) (prepend (join6 2 1 0 0 0 (-1) (-2) fit17 (by decide)) (last (join6 2 1 0 0 0 0 (-3) fit18 (by decide)) (by decide)))) (by decide)))

theorem branch11 : C4 2 1 1 (-1) :=
  join4 2 1 1 (-1) (-1) (-1) (by decide) (last (join5 2 1 1 (-1) (-1) (-1) (-1) (by decide) (last (join6 2 1 1 (-1) (-1) (-1) (-1) fit19 (by decide)) (by decide))) (by decide))

theorem branch12 : C4 2 1 1 0 :=
  join4 2 1 1 0 (-1) 0 (by decide) (prepend (join5 2 1 1 0 (-1) (-1) (-1) (by decide) (last (join6 2 1 1 0 (-1) (-1) (-2) fit20 (by decide)) (by decide))) (last (join5 2 1 1 0 0 (-2) 0 (by decide) (prepend (join6 2 1 1 0 0 (-2) (-2) fit21 (by decide)) (prepend (join6 2 1 1 0 0 (-1) (-3) fit22 (by decide)) (last (join6 2 1 1 0 0 0 (-4) fit23 (by decide)) (by decide))))) (by decide)))

theorem branch13 : C4 2 1 1 1 :=
  join4 2 1 1 1 (-1) 1 (by decide) (prepend (join5 2 1 1 1 (-1) (-2) (-1) (by decide) (prepend (join6 2 1 1 1 (-1) (-2) (-2) fit24 (by decide)) (last (join6 2 1 1 1 (-1) (-1) (-3) fit25 (by decide)) (by decide)))) (prepend (join5 2 1 1 1 0 (-2) 0 (by decide) (prepend (join6 2 1 1 1 0 (-2) (-3) fit26 (by decide)) (prepend (join6 2 1 1 1 0 (-1) (-4) fit27 (by decide)) (last (join6 2 1 1 1 0 0 (-5) fit28 (by decide)) (by decide))))) (last (join5 2 1 1 1 1 (-3) (-1) (by decide) (prepend (join6 2 1 1 1 1 (-3) (-3) fit29 (by decide)) (prepend (join6 2 1 1 1 1 (-2) (-4) fit30 (by decide)) (last (join6 2 1 1 1 1 (-1) (-5) fit31 (by decide)) (by decide))))) (by decide))))

theorem branch14 : C2 2 1 :=
  join2 2 1 0 1 (by decide) (prepend (join3 2 1 0 0 0 (by decide) (last branch10 (by decide))) (last (join3 2 1 1 (-1) 1 (by decide) (prepend branch11 (prepend branch12 (last branch13 (by decide))))) (by decide)))

theorem branch15 : C4 2 2 0 (-1) :=
  join4 2 2 0 (-1) (-1) (-1) (by decide) (last (join5 2 2 0 (-1) (-1) (-1) (-1) (by decide) (last (join6 2 2 0 (-1) (-1) (-1) (-1) fit32 (by decide)) (by decide))) (by decide))

theorem branch16 : C4 2 2 0 0 :=
  join4 2 2 0 0 (-1) 0 (by decide) (prepend (join5 2 2 0 0 (-1) (-1) (-1) (by decide) (last (join6 2 2 0 0 (-1) (-1) (-2) fit33 (by decide)) (by decide))) (last (join5 2 2 0 0 0 (-2) 0 (by decide) (prepend (join6 2 2 0 0 0 (-2) (-2) fit34 (by decide)) (prepend (join6 2 2 0 0 0 (-1) (-3) fit35 (by decide)) (last (join6 2 2 0 0 0 0 (-4) fit36 (by decide)) (by decide))))) (by decide)))

theorem branch17 : C4 2 2 1 (-1) :=
  join4 2 2 1 (-1) (-1) (-1) (by decide) (last (join5 2 2 1 (-1) (-1) (-1) (-1) (by decide) (last (join6 2 2 1 (-1) (-1) (-1) (-2) fit37 (by decide)) (by decide))) (by decide))

theorem branch18 : C4 2 2 1 0 :=
  join4 2 2 1 0 (-1) 0 (by decide) (prepend (join5 2 2 1 0 (-1) (-2) (-1) (by decide) (prepend (join6 2 2 1 0 (-1) (-2) (-2) fit38 (by decide)) (last (join6 2 2 1 0 (-1) (-1) (-3) fit39 (by decide)) (by decide)))) (last (join5 2 2 1 0 0 (-2) 0 (by decide) (prepend (join6 2 2 1 0 0 (-2) (-3) fit40 (by decide)) (prepend (join6 2 2 1 0 0 (-1) (-4) fit41 (by decide)) (last (join6 2 2 1 0 0 0 (-5) fit42 (by decide)) (by decide))))) (by decide)))

theorem branch19 : C4 2 2 1 1 :=
  join4 2 2 1 1 (-2) 1 (by decide) (prepend (join5 2 2 1 1 (-2) (-2) (-2) (by decide) (last (join6 2 2 1 1 (-2) (-2) (-2) fit43 (by decide)) (by decide))) (prepend (join5 2 2 1 1 (-1) (-2) (-1) (by decide) (prepend (join6 2 2 1 1 (-1) (-2) (-3) fit44 (by decide)) (last (join6 2 2 1 1 (-1) (-1) (-4) fit45 (by decide)) (by decide)))) (prepend (join5 2 2 1 1 0 (-3) (-1) (by decide) (prepend (join6 2 2 1 1 0 (-3) (-3) fit46 (by decide)) (prepend (join6 2 2 1 1 0 (-2) (-4) fit47 (by decide)) (last (join6 2 2 1 1 0 (-1) (-5) fit48 (by decide)) (by decide))))) (last (join5 2 2 1 1 1 (-3) (-2) (by decide) (prepend (join6 2 2 1 1 1 (-3) (-4) fit49 (by decide)) (last (join6 2 2 1 1 1 (-2) (-5) fit50 (by decide)) (by decide)))) (by decide)))))

theorem branch20 : C4 2 2 2 (-1) :=
  join4 2 2 2 (-1) (-1) (-1) (by decide) (last (join5 2 2 2 (-1) (-1) (-2) (-1) (by decide) (prepend (join6 2 2 2 (-1) (-1) (-2) (-2) fit51 (by decide)) (last (join6 2 2 2 (-1) (-1) (-1) (-3) fit52 (by decide)) (by decide)))) (by decide))

theorem branch21 : C4 2 2 2 0 :=
  join4 2 2 2 0 (-2) 0 (by decide) (prepend (join5 2 2 2 0 (-2) (-2) (-2) (by decide) (last (join6 2 2 2 0 (-2) (-2) (-2) fit53 (by decide)) (by decide))) (prepend (join5 2 2 2 0 (-1) (-2) (-1) (by decide) (prepend (join6 2 2 2 0 (-1) (-2) (-3) fit54 (by decide)) (last (join6 2 2 2 0 (-1) (-1) (-4) fit55 (by decide)) (by decide)))) (last (join5 2 2 2 0 0 (-3) (-1) (by decide) (prepend (join6 2 2 2 0 0 (-3) (-3) fit56 (by decide)) (prepend (join6 2 2 2 0 0 (-2) (-4) fit57 (by decide)) (last (join6 2 2 2 0 0 (-1) (-5) fit58 (by decide)) (by decide))))) (by decide))))

theorem branch22 : C4 2 2 2 1 :=
  join4 2 2 2 1 (-2) 1 (by decide) (prepend (join5 2 2 2 1 (-2) (-2) (-2) (by decide) (last (join6 2 2 2 1 (-2) (-2) (-3) fit59 (by decide)) (by decide))) (prepend (join5 2 2 2 1 (-1) (-3) (-1) (by decide) (prepend (join6 2 2 2 1 (-1) (-3) (-3) fit60 (by decide)) (prepend (join6 2 2 2 1 (-1) (-2) (-4) fit61 (by decide)) (last (join6 2 2 2 1 (-1) (-1) (-5) fit62 (by decide)) (by decide))))) (prepend (join5 2 2 2 1 0 (-3) (-2) (by decide) (prepend (join6 2 2 2 1 0 (-3) (-4) fit63 (by decide)) (last (join6 2 2 2 1 0 (-2) (-5) fit64 (by decide)) (by decide)))) (last (join5 2 2 2 1 1 (-4) (-3) (by decide) (prepend (join6 2 2 2 1 1 (-4) (-4) fit65 (by decide)) (last (join6 2 2 2 1 1 (-3) (-5) fit66 (by decide)) (by decide)))) (by decide)))))

theorem branch23 : C4 2 2 2 2 :=
  join4 2 2 2 2 (-2) 1 (by decide) (prepend (join5 2 2 2 2 (-2) (-3) (-2) (by decide) (prepend (join6 2 2 2 2 (-2) (-3) (-3) fail0 (by decide)) (last (join6 2 2 2 2 (-2) (-2) (-4) fit67 (by decide)) (by decide)))) (prepend (join5 2 2 2 2 (-1) (-3) (-2) (by decide) (prepend (join6 2 2 2 2 (-1) (-3) (-4) fit68 (by decide)) (last (join6 2 2 2 2 (-1) (-2) (-5) fit69 (by decide)) (by decide)))) (prepend (join5 2 2 2 2 0 (-4) (-3) (by decide) (prepend (join6 2 2 2 2 0 (-4) (-4) fit70 (by decide)) (last (join6 2 2 2 2 0 (-3) (-5) fit71 (by decide)) (by decide)))) (last (join5 2 2 2 2 1 (-4) (-4) (by decide) (last (join6 2 2 2 2 1 (-4) (-5) fit72 (by decide)) (by decide))) (by decide)))))

theorem branch24 : C2 2 2 :=
  join2 2 2 0 2 (by decide) (prepend (join3 2 2 0 (-1) 0 (by decide) (prepend branch15 (last branch16 (by decide)))) (prepend (join3 2 2 1 (-1) 1 (by decide) (prepend branch17 (prepend branch18 (last branch19 (by decide))))) (last (join3 2 2 2 (-1) 2 (by decide) (prepend branch20 (prepend branch21 (prepend branch22 (last branch23 (by decide)))))) (by decide))))

theorem branch25 : C4 3 0 0 0 :=
  join4 3 0 0 0 (-1) 0 (by decide) (prepend (join5 3 0 0 0 (-1) (-1) (-1) (by decide) (last (join6 3 0 0 0 (-1) (-1) (-1) fit73 (by decide)) (by decide))) (last (join5 3 0 0 0 0 (-1) 0 (by decide) (prepend (join6 3 0 0 0 0 (-1) (-2) fit74 (by decide)) (last (join6 3 0 0 0 0 0 (-3) fit75 (by decide)) (by decide)))) (by decide)))

theorem branch26 : C2 3 0 :=
  join2 3 0 0 0 (by decide) (last (join3 3 0 0 0 0 (by decide) (last branch25 (by decide))) (by decide))

theorem branch27 : C4 3 1 0 (-1) :=
  join4 3 1 0 (-1) (-1) (-1) (by decide) (last (join5 3 1 0 (-1) (-1) (-1) (-1) (by decide) (last (join6 3 1 0 (-1) (-1) (-1) (-1) fit76 (by decide)) (by decide))) (by decide))

theorem branch28 : C4 3 1 0 0 :=
  join4 3 1 0 0 (-1) 0 (by decide) (prepend (join5 3 1 0 0 (-1) (-1) (-1) (by decide) (last (join6 3 1 0 0 (-1) (-1) (-2) fit77 (by decide)) (by decide))) (last (join5 3 1 0 0 0 (-2) 0 (by decide) (prepend (join6 3 1 0 0 0 (-2) (-2) fit78 (by decide)) (prepend (join6 3 1 0 0 0 (-1) (-3) fit79 (by decide)) (last (join6 3 1 0 0 0 0 (-4) fit80 (by decide)) (by decide))))) (by decide)))

theorem branch29 : C4 3 1 1 (-1) :=
  join4 3 1 1 (-1) (-1) (-1) (by decide) (last (join5 3 1 1 (-1) (-1) (-1) (-1) (by decide) (last (join6 3 1 1 (-1) (-1) (-1) (-2) fit81 (by decide)) (by decide))) (by decide))

theorem branch30 : C4 3 1 1 0 :=
  join4 3 1 1 0 (-1) 0 (by decide) (prepend (join5 3 1 1 0 (-1) (-2) (-1) (by decide) (prepend (join6 3 1 1 0 (-1) (-2) (-2) fit82 (by decide)) (last (join6 3 1 1 0 (-1) (-1) (-3) fit83 (by decide)) (by decide)))) (last (join5 3 1 1 0 0 (-2) 0 (by decide) (prepend (join6 3 1 1 0 0 (-2) (-3) fit84 (by decide)) (prepend (join6 3 1 1 0 0 (-1) (-4) fit85 (by decide)) (last (join6 3 1 1 0 0 0 (-5) fit86 (by decide)) (by decide))))) (by decide)))

theorem branch31 : C4 3 1 1 1 :=
  join4 3 1 1 1 (-2) 1 (by decide) (prepend (join5 3 1 1 1 (-2) (-2) (-2) (by decide) (last (join6 3 1 1 1 (-2) (-2) (-2) fit87 (by decide)) (by decide))) (prepend (join5 3 1 1 1 (-1) (-2) (-1) (by decide) (prepend (join6 3 1 1 1 (-1) (-2) (-3) fit88 (by decide)) (last (join6 3 1 1 1 (-1) (-1) (-4) fit89 (by decide)) (by decide)))) (prepend (join5 3 1 1 1 0 (-3) (-1) (by decide) (prepend (join6 3 1 1 1 0 (-3) (-3) fit90 (by decide)) (prepend (join6 3 1 1 1 0 (-2) (-4) fit91 (by decide)) (last (join6 3 1 1 1 0 (-1) (-5) fit92 (by decide)) (by decide))))) (last (join5 3 1 1 1 1 (-3) (-2) (by decide) (prepend (join6 3 1 1 1 1 (-3) (-4) fit93 (by decide)) (last (join6 3 1 1 1 1 (-2) (-5) fit94 (by decide)) (by decide)))) (by decide)))))

theorem branch32 : C2 3 1 :=
  join2 3 1 0 1 (by decide) (prepend (join3 3 1 0 (-1) 0 (by decide) (prepend branch27 (last branch28 (by decide)))) (last (join3 3 1 1 (-1) 1 (by decide) (prepend branch29 (prepend branch30 (last branch31 (by decide))))) (by decide)))

theorem branch33 : C4 3 2 (-1) (-1) :=
  join4 3 2 (-1) (-1) (-1) (-1) (by decide) (last (join5 3 2 (-1) (-1) (-1) (-1) (-1) (by decide) (last (join6 3 2 (-1) (-1) (-1) (-1) (-1) fit95 (by decide)) (by decide))) (by decide))

theorem branch34 : C4 3 2 0 (-1) :=
  join4 3 2 0 (-1) (-1) (-1) (by decide) (last (join5 3 2 0 (-1) (-1) (-1) (-1) (by decide) (last (join6 3 2 0 (-1) (-1) (-1) (-2) fit96 (by decide)) (by decide))) (by decide))

theorem branch35 : C4 3 2 0 0 :=
  join4 3 2 0 0 (-1) 0 (by decide) (prepend (join5 3 2 0 0 (-1) (-2) (-1) (by decide) (prepend (join6 3 2 0 0 (-1) (-2) (-2) fit97 (by decide)) (last (join6 3 2 0 0 (-1) (-1) (-3) fit98 (by decide)) (by decide)))) (last (join5 3 2 0 0 0 (-2) 0 (by decide) (prepend (join6 3 2 0 0 0 (-2) (-3) fit99 (by decide)) (prepend (join6 3 2 0 0 0 (-1) (-4) fit100 (by decide)) (last (join6 3 2 0 0 0 0 (-5) fit101 (by decide)) (by decide))))) (by decide)))

theorem branch36 : C4 3 2 1 (-1) :=
  join4 3 2 1 (-1) (-1) (-1) (by decide) (last (join5 3 2 1 (-1) (-1) (-2) (-1) (by decide) (prepend (join6 3 2 1 (-1) (-1) (-2) (-2) fit102 (by decide)) (last (join6 3 2 1 (-1) (-1) (-1) (-3) fit103 (by decide)) (by decide)))) (by decide))

theorem branch37 : C4 3 2 1 0 :=
  join4 3 2 1 0 (-2) 0 (by decide) (prepend (join5 3 2 1 0 (-2) (-2) (-2) (by decide) (last (join6 3 2 1 0 (-2) (-2) (-2) fit104 (by decide)) (by decide))) (prepend (join5 3 2 1 0 (-1) (-2) (-1) (by decide) (prepend (join6 3 2 1 0 (-1) (-2) (-3) fit105 (by decide)) (last (join6 3 2 1 0 (-1) (-1) (-4) fit106 (by decide)) (by decide)))) (last (join5 3 2 1 0 0 (-3) (-1) (by decide) (prepend (join6 3 2 1 0 0 (-3) (-3) fit107 (by decide)) (prepend (join6 3 2 1 0 0 (-2) (-4) fit108 (by decide)) (last (join6 3 2 1 0 0 (-1) (-5) fit109 (by decide)) (by decide))))) (by decide))))

theorem branch38 : C4 3 2 1 1 :=
  join4 3 2 1 1 (-2) 1 (by decide) (prepend (join5 3 2 1 1 (-2) (-2) (-2) (by decide) (last (join6 3 2 1 1 (-2) (-2) (-3) fit110 (by decide)) (by decide))) (prepend (join5 3 2 1 1 (-1) (-3) (-1) (by decide) (prepend (join6 3 2 1 1 (-1) (-3) (-3) fit111 (by decide)) (prepend (join6 3 2 1 1 (-1) (-2) (-4) fit112 (by decide)) (last (join6 3 2 1 1 (-1) (-1) (-5) fit113 (by decide)) (by decide))))) (prepend (join5 3 2 1 1 0 (-3) (-2) (by decide) (prepend (join6 3 2 1 1 0 (-3) (-4) fit114 (by decide)) (last (join6 3 2 1 1 0 (-2) (-5) fit115 (by decide)) (by decide)))) (last (join5 3 2 1 1 1 (-4) (-3) (by decide) (prepend (join6 3 2 1 1 1 (-4) (-4) fit116 (by decide)) (last (join6 3 2 1 1 1 (-3) (-5) fit117 (by decide)) (by decide)))) (by decide)))))

theorem branch39 : C4 3 2 2 (-1) :=
  join4 3 2 2 (-1) (-2) (-1) (by decide) (prepend (join5 3 2 2 (-1) (-2) (-2) (-2) (by decide) (last (join6 3 2 2 (-1) (-2) (-2) (-2) fit118 (by decide)) (by decide))) (last (join5 3 2 2 (-1) (-1) (-2) (-1) (by decide) (prepend (join6 3 2 2 (-1) (-1) (-2) (-3) fit119 (by decide)) (last (join6 3 2 2 (-1) (-1) (-1) (-4) fit120 (by decide)) (by decide)))) (by decide)))

theorem branch40 : C4 3 2 2 0 :=
  join4 3 2 2 0 (-2) 0 (by decide) (prepend (join5 3 2 2 0 (-2) (-2) (-2) (by decide) (last (join6 3 2 2 0 (-2) (-2) (-3) fit121 (by decide)) (by decide))) (prepend (join5 3 2 2 0 (-1) (-3) (-1) (by decide) (prepend (join6 3 2 2 0 (-1) (-3) (-3) fit122 (by decide)) (prepend (join6 3 2 2 0 (-1) (-2) (-4) fit123 (by decide)) (last (join6 3 2 2 0 (-1) (-1) (-5) fit124 (by decide)) (by decide))))) (last (join5 3 2 2 0 0 (-3) (-2) (by decide) (prepend (join6 3 2 2 0 0 (-3) (-4) fit125 (by decide)) (last (join6 3 2 2 0 0 (-2) (-5) fit126 (by decide)) (by decide)))) (by decide))))

theorem branch41 : C4 3 2 2 1 :=
  join4 3 2 2 1 (-2) 1 (by decide) (prepend (join5 3 2 2 1 (-2) (-3) (-2) (by decide) (prepend (join6 3 2 2 1 (-2) (-3) (-3) fit127 (by decide)) (last (join6 3 2 2 1 (-2) (-2) (-4) fit128 (by decide)) (by decide)))) (prepend (join5 3 2 2 1 (-1) (-3) (-2) (by decide) (prepend (join6 3 2 2 1 (-1) (-3) (-4) fit129 (by decide)) (last (join6 3 2 2 1 (-1) (-2) (-5) fit130 (by decide)) (by decide)))) (prepend (join5 3 2 2 1 0 (-4) (-3) (by decide) (prepend (join6 3 2 2 1 0 (-4) (-4) fit131 (by decide)) (last (join6 3 2 2 1 0 (-3) (-5) fit132 (by decide)) (by decide)))) (last (join5 3 2 2 1 1 (-4) (-4) (by decide) (last (join6 3 2 2 1 1 (-4) (-5) fit133 (by decide)) (by decide))) (by decide)))))

theorem branch42 : C4 3 2 2 2 :=
  join4 3 2 2 2 (-3) 0 (by decide) (prepend (join5 3 2 2 2 (-3) (-3) (-3) (by decide) (last (join6 3 2 2 2 (-3) (-3) (-3) fail1 (by decide)) (by decide))) (prepend (join5 3 2 2 2 (-2) (-3) (-2) (by decide) (prepend (join6 3 2 2 2 (-2) (-3) (-4) fit134 (by decide)) (last (join6 3 2 2 2 (-2) (-2) (-5) fit135 (by decide)) (by decide)))) (prepend (join5 3 2 2 2 (-1) (-4) (-3) (by decide) (prepend (join6 3 2 2 2 (-1) (-4) (-4) fit136 (by decide)) (last (join6 3 2 2 2 (-1) (-3) (-5) fit137 (by decide)) (by decide)))) (last (join5 3 2 2 2 0 (-4) (-4) (by decide) (last (join6 3 2 2 2 0 (-4) (-5) fit138 (by decide)) (by decide))) (by decide)))))

theorem branch43 : C2 3 2 :=
  join2 3 2 (-1) 2 (by decide) (prepend (join3 3 2 (-1) (-1) (-1) (by decide) (last branch33 (by decide))) (prepend (join3 3 2 0 (-1) 0 (by decide) (prepend branch34 (last branch35 (by decide)))) (prepend (join3 3 2 1 (-1) 1 (by decide) (prepend branch36 (prepend branch37 (last branch38 (by decide))))) (last (join3 3 2 2 (-1) 2 (by decide) (prepend branch39 (prepend branch40 (prepend branch41 (last branch42 (by decide)))))) (by decide)))))

theorem branch44 : C4 3 3 (-1) (-1) :=
  join4 3 3 (-1) (-1) (-1) (-1) (by decide) (last (join5 3 3 (-1) (-1) (-1) (-1) (-1) (by decide) (last (join6 3 3 (-1) (-1) (-1) (-1) (-2) fit139 (by decide)) (by decide))) (by decide))

theorem branch45 : C4 3 3 0 (-1) :=
  join4 3 3 0 (-1) (-1) (-1) (by decide) (last (join5 3 3 0 (-1) (-1) (-2) (-1) (by decide) (prepend (join6 3 3 0 (-1) (-1) (-2) (-2) fit140 (by decide)) (last (join6 3 3 0 (-1) (-1) (-1) (-3) fit141 (by decide)) (by decide)))) (by decide))

theorem branch46 : C4 3 3 0 0 :=
  join4 3 3 0 0 (-2) 0 (by decide) (prepend (join5 3 3 0 0 (-2) (-2) (-2) (by decide) (last (join6 3 3 0 0 (-2) (-2) (-2) fit142 (by decide)) (by decide))) (prepend (join5 3 3 0 0 (-1) (-2) (-1) (by decide) (prepend (join6 3 3 0 0 (-1) (-2) (-3) fit143 (by decide)) (last (join6 3 3 0 0 (-1) (-1) (-4) fit144 (by decide)) (by decide)))) (last (join5 3 3 0 0 0 (-3) (-1) (by decide) (prepend (join6 3 3 0 0 0 (-3) (-3) fit145 (by decide)) (prepend (join6 3 3 0 0 0 (-2) (-4) fit146 (by decide)) (last (join6 3 3 0 0 0 (-1) (-5) fit147 (by decide)) (by decide))))) (by decide))))

theorem branch47 : C4 3 3 1 (-1) :=
  join4 3 3 1 (-1) (-2) (-1) (by decide) (prepend (join5 3 3 1 (-1) (-2) (-2) (-2) (by decide) (last (join6 3 3 1 (-1) (-2) (-2) (-2) fit148 (by decide)) (by decide))) (last (join5 3 3 1 (-1) (-1) (-2) (-1) (by decide) (prepend (join6 3 3 1 (-1) (-1) (-2) (-3) fit149 (by decide)) (last (join6 3 3 1 (-1) (-1) (-1) (-4) fit150 (by decide)) (by decide)))) (by decide)))

theorem branch48 : C4 3 3 1 0 :=
  join4 3 3 1 0 (-2) 0 (by decide) (prepend (join5 3 3 1 0 (-2) (-2) (-2) (by decide) (last (join6 3 3 1 0 (-2) (-2) (-3) fit151 (by decide)) (by decide))) (prepend (join5 3 3 1 0 (-1) (-3) (-1) (by decide) (prepend (join6 3 3 1 0 (-1) (-3) (-3) fit152 (by decide)) (prepend (join6 3 3 1 0 (-1) (-2) (-4) fit153 (by decide)) (last (join6 3 3 1 0 (-1) (-1) (-5) fit154 (by decide)) (by decide))))) (last (join5 3 3 1 0 0 (-3) (-2) (by decide) (prepend (join6 3 3 1 0 0 (-3) (-4) fit155 (by decide)) (last (join6 3 3 1 0 0 (-2) (-5) fit156 (by decide)) (by decide)))) (by decide))))

theorem branch49 : C4 3 3 1 1 :=
  join4 3 3 1 1 (-2) 1 (by decide) (prepend (join5 3 3 1 1 (-2) (-3) (-2) (by decide) (prepend (join6 3 3 1 1 (-2) (-3) (-3) fit157 (by decide)) (last (join6 3 3 1 1 (-2) (-2) (-4) fit158 (by decide)) (by decide)))) (prepend (join5 3 3 1 1 (-1) (-3) (-2) (by decide) (prepend (join6 3 3 1 1 (-1) (-3) (-4) fit159 (by decide)) (last (join6 3 3 1 1 (-1) (-2) (-5) fit160 (by decide)) (by decide)))) (prepend (join5 3 3 1 1 0 (-4) (-3) (by decide) (prepend (join6 3 3 1 1 0 (-4) (-4) fit161 (by decide)) (last (join6 3 3 1 1 0 (-3) (-5) fit162 (by decide)) (by decide)))) (last (join5 3 3 1 1 1 (-4) (-4) (by decide) (last (join6 3 3 1 1 1 (-4) (-5) fit163 (by decide)) (by decide))) (by decide)))))

theorem branch50 : C4 3 3 2 (-2) :=
  join4 3 3 2 (-2) (-2) (-2) (by decide) (last (join5 3 3 2 (-2) (-2) (-2) (-2) (by decide) (last (join6 3 3 2 (-2) (-2) (-2) (-2) fail2 (by decide)) (by decide))) (by decide))

theorem branch51 : C4 3 3 2 (-1) :=
  join4 3 3 2 (-1) (-2) (-1) (by decide) (prepend (join5 3 3 2 (-1) (-2) (-2) (-2) (by decide) (last (join6 3 3 2 (-1) (-2) (-2) (-3) fit164 (by decide)) (by decide))) (last (join5 3 3 2 (-1) (-1) (-3) (-1) (by decide) (prepend (join6 3 3 2 (-1) (-1) (-3) (-3) fit165 (by decide)) (prepend (join6 3 3 2 (-1) (-1) (-2) (-4) fit166 (by decide)) (last (join6 3 3 2 (-1) (-1) (-1) (-5) fit167 (by decide)) (by decide))))) (by decide)))

theorem branch52 : C4 3 3 2 0 :=
  join4 3 3 2 0 (-2) 0 (by decide) (prepend (join5 3 3 2 0 (-2) (-3) (-2) (by decide) (prepend (join6 3 3 2 0 (-2) (-3) (-3) fit168 (by decide)) (last (join6 3 3 2 0 (-2) (-2) (-4) fit169 (by decide)) (by decide)))) (prepend (join5 3 3 2 0 (-1) (-3) (-2) (by decide) (prepend (join6 3 3 2 0 (-1) (-3) (-4) fit170 (by decide)) (last (join6 3 3 2 0 (-1) (-2) (-5) fit171 (by decide)) (by decide)))) (last (join5 3 3 2 0 0 (-4) (-3) (by decide) (prepend (join6 3 3 2 0 0 (-4) (-4) fit172 (by decide)) (last (join6 3 3 2 0 0 (-3) (-5) fit173 (by decide)) (by decide)))) (by decide))))

theorem branch53 : C4 3 3 2 1 :=
  join4 3 3 2 1 (-3) 0 (by decide) (prepend (join5 3 3 2 1 (-3) (-3) (-3) (by decide) (last (join6 3 3 2 1 (-3) (-3) (-3) fit174 (by decide)) (by decide))) (prepend (join5 3 3 2 1 (-2) (-3) (-2) (by decide) (prepend (join6 3 3 2 1 (-2) (-3) (-4) fit175 (by decide)) (last (join6 3 3 2 1 (-2) (-2) (-5) fit176 (by decide)) (by decide)))) (prepend (join5 3 3 2 1 (-1) (-4) (-3) (by decide) (prepend (join6 3 3 2 1 (-1) (-4) (-4) fit177 (by decide)) (last (join6 3 3 2 1 (-1) (-3) (-5) fit178 (by decide)) (by decide)))) (last (join5 3 3 2 1 0 (-4) (-4) (by decide) (last (join6 3 3 2 1 0 (-4) (-5) fit179 (by decide)) (by decide))) (by decide)))))

theorem branch54 : C4 3 3 2 2 :=
  join4 3 3 2 2 (-3) (-1) (by decide) (prepend (join5 3 3 2 2 (-3) (-3) (-3) (by decide) (last (join6 3 3 2 2 (-3) (-3) (-4) fit180 (by decide)) (by decide))) (prepend (join5 3 3 2 2 (-2) (-4) (-3) (by decide) (prepend (join6 3 3 2 2 (-2) (-4) (-4) fit181 (by decide)) (last (join6 3 3 2 2 (-2) (-3) (-5) fit182 (by decide)) (by decide)))) (last (join5 3 3 2 2 (-1) (-4) (-4) (by decide) (last (join6 3 3 2 2 (-1) (-4) (-5) fit183 (by decide)) (by decide))) (by decide))))

theorem branch55 : C4 3 3 3 (-2) :=
  join4 3 3 3 (-2) (-2) (-2) (by decide) (last (join5 3 3 3 (-2) (-2) (-2) (-2) (by decide) (last (join6 3 3 3 (-2) (-2) (-2) (-3) fail3 (by decide)) (by decide))) (by decide))

theorem branch56 : C4 3 3 3 (-1) :=
  join4 3 3 3 (-1) (-2) (-1) (by decide) (prepend (join5 3 3 3 (-1) (-2) (-3) (-2) (by decide) (prepend (join6 3 3 3 (-1) (-2) (-3) (-3) fit184 (by decide)) (last (join6 3 3 3 (-1) (-2) (-2) (-4) fit185 (by decide)) (by decide)))) (last (join5 3 3 3 (-1) (-1) (-3) (-2) (by decide) (prepend (join6 3 3 3 (-1) (-1) (-3) (-4) fit186 (by decide)) (last (join6 3 3 3 (-1) (-1) (-2) (-5) fit187 (by decide)) (by decide)))) (by decide)))

theorem branch57 : C4 3 3 3 0 :=
  join4 3 3 3 0 (-3) 0 (by decide) (prepend (join5 3 3 3 0 (-3) (-3) (-3) (by decide) (last (join6 3 3 3 0 (-3) (-3) (-3) fit188 (by decide)) (by decide))) (prepend (join5 3 3 3 0 (-2) (-3) (-2) (by decide) (prepend (join6 3 3 3 0 (-2) (-3) (-4) fit189 (by decide)) (last (join6 3 3 3 0 (-2) (-2) (-5) fit190 (by decide)) (by decide)))) (prepend (join5 3 3 3 0 (-1) (-4) (-3) (by decide) (prepend (join6 3 3 3 0 (-1) (-4) (-4) fit191 (by decide)) (last (join6 3 3 3 0 (-1) (-3) (-5) fit192 (by decide)) (by decide)))) (last (join5 3 3 3 0 0 (-4) (-4) (by decide) (last (join6 3 3 3 0 0 (-4) (-5) fit193 (by decide)) (by decide))) (by decide)))))

theorem branch58 : C4 3 3 3 1 :=
  join4 3 3 3 1 (-3) (-1) (by decide) (prepend (join5 3 3 3 1 (-3) (-3) (-3) (by decide) (last (join6 3 3 3 1 (-3) (-3) (-4) fit194 (by decide)) (by decide))) (prepend (join5 3 3 3 1 (-2) (-4) (-3) (by decide) (prepend (join6 3 3 3 1 (-2) (-4) (-4) fit195 (by decide)) (last (join6 3 3 3 1 (-2) (-3) (-5) fit196 (by decide)) (by decide)))) (last (join5 3 3 3 1 (-1) (-4) (-4) (by decide) (last (join6 3 3 3 1 (-1) (-4) (-5) fit197 (by decide)) (by decide))) (by decide))))

theorem branch59 : C4 3 3 3 2 :=
  join4 3 3 3 2 (-3) (-2) (by decide) (prepend (join5 3 3 3 2 (-3) (-4) (-3) (by decide) (prepend (join6 3 3 3 2 (-3) (-4) (-4) fit198 (by decide)) (last (join6 3 3 3 2 (-3) (-3) (-5) fit199 (by decide)) (by decide)))) (last (join5 3 3 3 2 (-2) (-4) (-4) (by decide) (last (join6 3 3 3 2 (-2) (-4) (-5) fit200 (by decide)) (by decide))) (by decide)))

theorem branch60 : C2 3 3 :=
  join2 3 3 (-1) 3 (by decide) (prepend (join3 3 3 (-1) (-1) (-1) (by decide) (last branch44 (by decide))) (prepend (join3 3 3 0 (-1) 0 (by decide) (prepend branch45 (last branch46 (by decide)))) (prepend (join3 3 3 1 (-1) 1 (by decide) (prepend branch47 (prepend branch48 (last branch49 (by decide))))) (prepend (join3 3 3 2 (-2) 2 (by decide) (prepend branch50 (prepend branch51 (prepend branch52 (prepend branch53 (last branch54 (by decide))))))) (last (join3 3 3 3 (-2) 2 (by decide) (prepend branch55 (prepend branch56 (prepend branch57 (prepend branch58 (last branch59 (by decide))))))) (by decide))))))

theorem branch61 : C4 4 0 0 (-1) :=
  join4 4 0 0 (-1) (-1) (-1) (by decide) (last (join5 4 0 0 (-1) (-1) (-1) (-1) (by decide) (last (join6 4 0 0 (-1) (-1) (-1) (-1) fit201 (by decide)) (by decide))) (by decide))

theorem branch62 : C4 4 0 0 0 :=
  join4 4 0 0 0 (-1) 0 (by decide) (prepend (join5 4 0 0 0 (-1) (-1) (-1) (by decide) (last (join6 4 0 0 0 (-1) (-1) (-2) fit202 (by decide)) (by decide))) (last (join5 4 0 0 0 0 (-2) 0 (by decide) (prepend (join6 4 0 0 0 0 (-2) (-2) fit203 (by decide)) (prepend (join6 4 0 0 0 0 (-1) (-3) fit204 (by decide)) (last (join6 4 0 0 0 0 0 (-4) fit205 (by decide)) (by decide))))) (by decide)))

theorem branch63 : C2 4 0 :=
  join2 4 0 0 0 (by decide) (last (join3 4 0 0 (-1) 0 (by decide) (prepend branch61 (last branch62 (by decide)))) (by decide))

theorem branch64 : C4 4 1 (-1) (-1) :=
  join4 4 1 (-1) (-1) (-1) (-1) (by decide) (last (join5 4 1 (-1) (-1) (-1) (-1) (-1) (by decide) (last (join6 4 1 (-1) (-1) (-1) (-1) (-1) fit206 (by decide)) (by decide))) (by decide))

theorem branch65 : C4 4 1 0 (-1) :=
  join4 4 1 0 (-1) (-1) (-1) (by decide) (last (join5 4 1 0 (-1) (-1) (-1) (-1) (by decide) (last (join6 4 1 0 (-1) (-1) (-1) (-2) fit207 (by decide)) (by decide))) (by decide))

theorem branch66 : C4 4 1 0 0 :=
  join4 4 1 0 0 (-1) 0 (by decide) (prepend (join5 4 1 0 0 (-1) (-2) (-1) (by decide) (prepend (join6 4 1 0 0 (-1) (-2) (-2) fit208 (by decide)) (last (join6 4 1 0 0 (-1) (-1) (-3) fit209 (by decide)) (by decide)))) (last (join5 4 1 0 0 0 (-2) 0 (by decide) (prepend (join6 4 1 0 0 0 (-2) (-3) fit210 (by decide)) (prepend (join6 4 1 0 0 0 (-1) (-4) fit211 (by decide)) (last (join6 4 1 0 0 0 0 (-5) fit212 (by decide)) (by decide))))) (by decide)))

theorem branch67 : C4 4 1 1 (-1) :=
  join4 4 1 1 (-1) (-1) (-1) (by decide) (last (join5 4 1 1 (-1) (-1) (-2) (-1) (by decide) (prepend (join6 4 1 1 (-1) (-1) (-2) (-2) fit213 (by decide)) (last (join6 4 1 1 (-1) (-1) (-1) (-3) fit214 (by decide)) (by decide)))) (by decide))

theorem branch68 : C4 4 1 1 0 :=
  join4 4 1 1 0 (-2) 0 (by decide) (prepend (join5 4 1 1 0 (-2) (-2) (-2) (by decide) (last (join6 4 1 1 0 (-2) (-2) (-2) fit215 (by decide)) (by decide))) (prepend (join5 4 1 1 0 (-1) (-2) (-1) (by decide) (prepend (join6 4 1 1 0 (-1) (-2) (-3) fit216 (by decide)) (last (join6 4 1 1 0 (-1) (-1) (-4) fit217 (by decide)) (by decide)))) (last (join5 4 1 1 0 0 (-3) (-1) (by decide) (prepend (join6 4 1 1 0 0 (-3) (-3) fit218 (by decide)) (prepend (join6 4 1 1 0 0 (-2) (-4) fit219 (by decide)) (last (join6 4 1 1 0 0 (-1) (-5) fit220 (by decide)) (by decide))))) (by decide))))

theorem branch69 : C4 4 1 1 1 :=
  join4 4 1 1 1 (-2) 1 (by decide) (prepend (join5 4 1 1 1 (-2) (-2) (-2) (by decide) (last (join6 4 1 1 1 (-2) (-2) (-3) fit221 (by decide)) (by decide))) (prepend (join5 4 1 1 1 (-1) (-3) (-1) (by decide) (prepend (join6 4 1 1 1 (-1) (-3) (-3) fit222 (by decide)) (prepend (join6 4 1 1 1 (-1) (-2) (-4) fit223 (by decide)) (last (join6 4 1 1 1 (-1) (-1) (-5) fit224 (by decide)) (by decide))))) (prepend (join5 4 1 1 1 0 (-3) (-2) (by decide) (prepend (join6 4 1 1 1 0 (-3) (-4) fit225 (by decide)) (last (join6 4 1 1 1 0 (-2) (-5) fit226 (by decide)) (by decide)))) (last (join5 4 1 1 1 1 (-4) (-3) (by decide) (prepend (join6 4 1 1 1 1 (-4) (-4) fit227 (by decide)) (last (join6 4 1 1 1 1 (-3) (-5) fit228 (by decide)) (by decide)))) (by decide)))))

theorem branch70 : C2 4 1 :=
  join2 4 1 (-1) 1 (by decide) (prepend (join3 4 1 (-1) (-1) (-1) (by decide) (last branch64 (by decide))) (prepend (join3 4 1 0 (-1) 0 (by decide) (prepend branch65 (last branch66 (by decide)))) (last (join3 4 1 1 (-1) 1 (by decide) (prepend branch67 (prepend branch68 (last branch69 (by decide))))) (by decide))))

theorem branch71 : C4 4 2 (-1) (-1) :=
  join4 4 2 (-1) (-1) (-1) (-1) (by decide) (last (join5 4 2 (-1) (-1) (-1) (-1) (-1) (by decide) (last (join6 4 2 (-1) (-1) (-1) (-1) (-2) fit229 (by decide)) (by decide))) (by decide))

theorem branch72 : C4 4 2 0 (-1) :=
  join4 4 2 0 (-1) (-1) (-1) (by decide) (last (join5 4 2 0 (-1) (-1) (-2) (-1) (by decide) (prepend (join6 4 2 0 (-1) (-1) (-2) (-2) fit230 (by decide)) (last (join6 4 2 0 (-1) (-1) (-1) (-3) fit231 (by decide)) (by decide)))) (by decide))

theorem branch73 : C4 4 2 0 0 :=
  join4 4 2 0 0 (-2) 0 (by decide) (prepend (join5 4 2 0 0 (-2) (-2) (-2) (by decide) (last (join6 4 2 0 0 (-2) (-2) (-2) fit232 (by decide)) (by decide))) (prepend (join5 4 2 0 0 (-1) (-2) (-1) (by decide) (prepend (join6 4 2 0 0 (-1) (-2) (-3) fit233 (by decide)) (last (join6 4 2 0 0 (-1) (-1) (-4) fit234 (by decide)) (by decide)))) (last (join5 4 2 0 0 0 (-3) (-1) (by decide) (prepend (join6 4 2 0 0 0 (-3) (-3) fit235 (by decide)) (prepend (join6 4 2 0 0 0 (-2) (-4) fit236 (by decide)) (last (join6 4 2 0 0 0 (-1) (-5) fit237 (by decide)) (by decide))))) (by decide))))

theorem branch74 : C4 4 2 1 (-1) :=
  join4 4 2 1 (-1) (-2) (-1) (by decide) (prepend (join5 4 2 1 (-1) (-2) (-2) (-2) (by decide) (last (join6 4 2 1 (-1) (-2) (-2) (-2) fit238 (by decide)) (by decide))) (last (join5 4 2 1 (-1) (-1) (-2) (-1) (by decide) (prepend (join6 4 2 1 (-1) (-1) (-2) (-3) fit239 (by decide)) (last (join6 4 2 1 (-1) (-1) (-1) (-4) fit240 (by decide)) (by decide)))) (by decide)))

theorem branch75 : C4 4 2 1 0 :=
  join4 4 2 1 0 (-2) 0 (by decide) (prepend (join5 4 2 1 0 (-2) (-2) (-2) (by decide) (last (join6 4 2 1 0 (-2) (-2) (-3) fit241 (by decide)) (by decide))) (prepend (join5 4 2 1 0 (-1) (-3) (-1) (by decide) (prepend (join6 4 2 1 0 (-1) (-3) (-3) fit242 (by decide)) (prepend (join6 4 2 1 0 (-1) (-2) (-4) fit243 (by decide)) (last (join6 4 2 1 0 (-1) (-1) (-5) fit244 (by decide)) (by decide))))) (last (join5 4 2 1 0 0 (-3) (-2) (by decide) (prepend (join6 4 2 1 0 0 (-3) (-4) fit245 (by decide)) (last (join6 4 2 1 0 0 (-2) (-5) fit246 (by decide)) (by decide)))) (by decide))))

theorem branch76 : C4 4 2 1 1 :=
  join4 4 2 1 1 (-2) 1 (by decide) (prepend (join5 4 2 1 1 (-2) (-3) (-2) (by decide) (prepend (join6 4 2 1 1 (-2) (-3) (-3) fit247 (by decide)) (last (join6 4 2 1 1 (-2) (-2) (-4) fit248 (by decide)) (by decide)))) (prepend (join5 4 2 1 1 (-1) (-3) (-2) (by decide) (prepend (join6 4 2 1 1 (-1) (-3) (-4) fit249 (by decide)) (last (join6 4 2 1 1 (-1) (-2) (-5) fit250 (by decide)) (by decide)))) (prepend (join5 4 2 1 1 0 (-4) (-3) (by decide) (prepend (join6 4 2 1 1 0 (-4) (-4) fit251 (by decide)) (last (join6 4 2 1 1 0 (-3) (-5) fit252 (by decide)) (by decide)))) (last (join5 4 2 1 1 1 (-4) (-4) (by decide) (last (join6 4 2 1 1 1 (-4) (-5) fit253 (by decide)) (by decide))) (by decide)))))

theorem branch77 : C4 4 2 2 (-2) :=
  join4 4 2 2 (-2) (-2) (-2) (by decide) (last (join5 4 2 2 (-2) (-2) (-2) (-2) (by decide) (last (join6 4 2 2 (-2) (-2) (-2) (-2) fit254 (by decide)) (by decide))) (by decide))

theorem branch78 : C4 4 2 2 (-1) :=
  join4 4 2 2 (-1) (-2) (-1) (by decide) (prepend (join5 4 2 2 (-1) (-2) (-2) (-2) (by decide) (last (join6 4 2 2 (-1) (-2) (-2) (-3) fit255 (by decide)) (by decide))) (last (join5 4 2 2 (-1) (-1) (-3) (-1) (by decide) (prepend (join6 4 2 2 (-1) (-1) (-3) (-3) fit256 (by decide)) (prepend (join6 4 2 2 (-1) (-1) (-2) (-4) fit257 (by decide)) (last (join6 4 2 2 (-1) (-1) (-1) (-5) fit258 (by decide)) (by decide))))) (by decide)))

theorem branch79 : C4 4 2 2 0 :=
  join4 4 2 2 0 (-2) 0 (by decide) (prepend (join5 4 2 2 0 (-2) (-3) (-2) (by decide) (prepend (join6 4 2 2 0 (-2) (-3) (-3) fit259 (by decide)) (last (join6 4 2 2 0 (-2) (-2) (-4) fit260 (by decide)) (by decide)))) (prepend (join5 4 2 2 0 (-1) (-3) (-2) (by decide) (prepend (join6 4 2 2 0 (-1) (-3) (-4) fit261 (by decide)) (last (join6 4 2 2 0 (-1) (-2) (-5) fit262 (by decide)) (by decide)))) (last (join5 4 2 2 0 0 (-4) (-3) (by decide) (prepend (join6 4 2 2 0 0 (-4) (-4) fit263 (by decide)) (last (join6 4 2 2 0 0 (-3) (-5) fit264 (by decide)) (by decide)))) (by decide))))

theorem branch80 : C4 4 2 2 1 :=
  join4 4 2 2 1 (-3) 0 (by decide) (prepend (join5 4 2 2 1 (-3) (-3) (-3) (by decide) (last (join6 4 2 2 1 (-3) (-3) (-3) fit265 (by decide)) (by decide))) (prepend (join5 4 2 2 1 (-2) (-3) (-2) (by decide) (prepend (join6 4 2 2 1 (-2) (-3) (-4) fit266 (by decide)) (last (join6 4 2 2 1 (-2) (-2) (-5) fit267 (by decide)) (by decide)))) (prepend (join5 4 2 2 1 (-1) (-4) (-3) (by decide) (prepend (join6 4 2 2 1 (-1) (-4) (-4) fit268 (by decide)) (last (join6 4 2 2 1 (-1) (-3) (-5) fit269 (by decide)) (by decide)))) (last (join5 4 2 2 1 0 (-4) (-4) (by decide) (last (join6 4 2 2 1 0 (-4) (-5) fit270 (by decide)) (by decide))) (by decide)))))

theorem branch81 : C4 4 2 2 2 :=
  join4 4 2 2 2 (-3) (-1) (by decide) (prepend (join5 4 2 2 2 (-3) (-3) (-3) (by decide) (last (join6 4 2 2 2 (-3) (-3) (-4) fit271 (by decide)) (by decide))) (prepend (join5 4 2 2 2 (-2) (-4) (-3) (by decide) (prepend (join6 4 2 2 2 (-2) (-4) (-4) fit272 (by decide)) (last (join6 4 2 2 2 (-2) (-3) (-5) fit273 (by decide)) (by decide)))) (last (join5 4 2 2 2 (-1) (-4) (-4) (by decide) (last (join6 4 2 2 2 (-1) (-4) (-5) fit274 (by decide)) (by decide))) (by decide))))

theorem branch82 : C2 4 2 :=
  join2 4 2 (-1) 2 (by decide) (prepend (join3 4 2 (-1) (-1) (-1) (by decide) (last branch71 (by decide))) (prepend (join3 4 2 0 (-1) 0 (by decide) (prepend branch72 (last branch73 (by decide)))) (prepend (join3 4 2 1 (-1) 1 (by decide) (prepend branch74 (prepend branch75 (last branch76 (by decide))))) (last (join3 4 2 2 (-2) 2 (by decide) (prepend branch77 (prepend branch78 (prepend branch79 (prepend branch80 (last branch81 (by decide))))))) (by decide)))))

theorem branch83 : C4 4 3 (-1) (-1) :=
  join4 4 3 (-1) (-1) (-1) (-1) (by decide) (last (join5 4 3 (-1) (-1) (-1) (-2) (-1) (by decide) (prepend (join6 4 3 (-1) (-1) (-1) (-2) (-2) fit275 (by decide)) (last (join6 4 3 (-1) (-1) (-1) (-1) (-3) fit276 (by decide)) (by decide)))) (by decide))

theorem branch84 : C4 4 3 0 (-1) :=
  join4 4 3 0 (-1) (-2) (-1) (by decide) (prepend (join5 4 3 0 (-1) (-2) (-2) (-2) (by decide) (last (join6 4 3 0 (-1) (-2) (-2) (-2) fit277 (by decide)) (by decide))) (last (join5 4 3 0 (-1) (-1) (-2) (-1) (by decide) (prepend (join6 4 3 0 (-1) (-1) (-2) (-3) fit278 (by decide)) (last (join6 4 3 0 (-1) (-1) (-1) (-4) fit279 (by decide)) (by decide)))) (by decide)))

theorem branch85 : C4 4 3 0 0 :=
  join4 4 3 0 0 (-2) 0 (by decide) (prepend (join5 4 3 0 0 (-2) (-2) (-2) (by decide) (last (join6 4 3 0 0 (-2) (-2) (-3) fit280 (by decide)) (by decide))) (prepend (join5 4 3 0 0 (-1) (-3) (-1) (by decide) (prepend (join6 4 3 0 0 (-1) (-3) (-3) fit281 (by decide)) (prepend (join6 4 3 0 0 (-1) (-2) (-4) fit282 (by decide)) (last (join6 4 3 0 0 (-1) (-1) (-5) fit283 (by decide)) (by decide))))) (last (join5 4 3 0 0 0 (-3) (-2) (by decide) (prepend (join6 4 3 0 0 0 (-3) (-4) fit284 (by decide)) (last (join6 4 3 0 0 0 (-2) (-5) fit285 (by decide)) (by decide)))) (by decide))))

theorem branch86 : C4 4 3 1 (-2) :=
  join4 4 3 1 (-2) (-2) (-2) (by decide) (last (join5 4 3 1 (-2) (-2) (-2) (-2) (by decide) (last (join6 4 3 1 (-2) (-2) (-2) (-2) fit286 (by decide)) (by decide))) (by decide))

theorem branch87 : C4 4 3 1 (-1) :=
  join4 4 3 1 (-1) (-2) (-1) (by decide) (prepend (join5 4 3 1 (-1) (-2) (-2) (-2) (by decide) (last (join6 4 3 1 (-1) (-2) (-2) (-3) fit287 (by decide)) (by decide))) (last (join5 4 3 1 (-1) (-1) (-3) (-1) (by decide) (prepend (join6 4 3 1 (-1) (-1) (-3) (-3) fit288 (by decide)) (prepend (join6 4 3 1 (-1) (-1) (-2) (-4) fit289 (by decide)) (last (join6 4 3 1 (-1) (-1) (-1) (-5) fit290 (by decide)) (by decide))))) (by decide)))

theorem branch88 : C4 4 3 1 0 :=
  join4 4 3 1 0 (-2) 0 (by decide) (prepend (join5 4 3 1 0 (-2) (-3) (-2) (by decide) (prepend (join6 4 3 1 0 (-2) (-3) (-3) fit291 (by decide)) (last (join6 4 3 1 0 (-2) (-2) (-4) fit292 (by decide)) (by decide)))) (prepend (join5 4 3 1 0 (-1) (-3) (-2) (by decide) (prepend (join6 4 3 1 0 (-1) (-3) (-4) fit293 (by decide)) (last (join6 4 3 1 0 (-1) (-2) (-5) fit294 (by decide)) (by decide)))) (last (join5 4 3 1 0 0 (-4) (-3) (by decide) (prepend (join6 4 3 1 0 0 (-4) (-4) fit295 (by decide)) (last (join6 4 3 1 0 0 (-3) (-5) fit296 (by decide)) (by decide)))) (by decide))))

theorem branch89 : C4 4 3 1 1 :=
  join4 4 3 1 1 (-3) 0 (by decide) (prepend (join5 4 3 1 1 (-3) (-3) (-3) (by decide) (last (join6 4 3 1 1 (-3) (-3) (-3) fit297 (by decide)) (by decide))) (prepend (join5 4 3 1 1 (-2) (-3) (-2) (by decide) (prepend (join6 4 3 1 1 (-2) (-3) (-4) fit298 (by decide)) (last (join6 4 3 1 1 (-2) (-2) (-5) fit299 (by decide)) (by decide)))) (prepend (join5 4 3 1 1 (-1) (-4) (-3) (by decide) (prepend (join6 4 3 1 1 (-1) (-4) (-4) fit300 (by decide)) (last (join6 4 3 1 1 (-1) (-3) (-5) fit301 (by decide)) (by decide)))) (last (join5 4 3 1 1 0 (-4) (-4) (by decide) (last (join6 4 3 1 1 0 (-4) (-5) fit302 (by decide)) (by decide))) (by decide)))))

theorem branch90 : C4 4 3 2 (-2) :=
  join4 4 3 2 (-2) (-2) (-2) (by decide) (last (join5 4 3 2 (-2) (-2) (-2) (-2) (by decide) (last (join6 4 3 2 (-2) (-2) (-2) (-3) fit303 (by decide)) (by decide))) (by decide))

theorem branch91 : C4 4 3 2 (-1) :=
  join4 4 3 2 (-1) (-2) (-1) (by decide) (prepend (join5 4 3 2 (-1) (-2) (-3) (-2) (by decide) (prepend (join6 4 3 2 (-1) (-2) (-3) (-3) fit304 (by decide)) (last (join6 4 3 2 (-1) (-2) (-2) (-4) fit305 (by decide)) (by decide)))) (last (join5 4 3 2 (-1) (-1) (-3) (-2) (by decide) (prepend (join6 4 3 2 (-1) (-1) (-3) (-4) fit306 (by decide)) (last (join6 4 3 2 (-1) (-1) (-2) (-5) fit307 (by decide)) (by decide)))) (by decide)))

theorem branch92 : C4 4 3 2 0 :=
  join4 4 3 2 0 (-3) 0 (by decide) (prepend (join5 4 3 2 0 (-3) (-3) (-3) (by decide) (last (join6 4 3 2 0 (-3) (-3) (-3) fit308 (by decide)) (by decide))) (prepend (join5 4 3 2 0 (-2) (-3) (-2) (by decide) (prepend (join6 4 3 2 0 (-2) (-3) (-4) fit309 (by decide)) (last (join6 4 3 2 0 (-2) (-2) (-5) fit310 (by decide)) (by decide)))) (prepend (join5 4 3 2 0 (-1) (-4) (-3) (by decide) (prepend (join6 4 3 2 0 (-1) (-4) (-4) fit311 (by decide)) (last (join6 4 3 2 0 (-1) (-3) (-5) fit312 (by decide)) (by decide)))) (last (join5 4 3 2 0 0 (-4) (-4) (by decide) (last (join6 4 3 2 0 0 (-4) (-5) fit313 (by decide)) (by decide))) (by decide)))))

theorem branch93 : C4 4 3 2 1 :=
  join4 4 3 2 1 (-3) (-1) (by decide) (prepend (join5 4 3 2 1 (-3) (-3) (-3) (by decide) (last (join6 4 3 2 1 (-3) (-3) (-4) fit314 (by decide)) (by decide))) (prepend (join5 4 3 2 1 (-2) (-4) (-3) (by decide) (prepend (join6 4 3 2 1 (-2) (-4) (-4) fit315 (by decide)) (last (join6 4 3 2 1 (-2) (-3) (-5) fit316 (by decide)) (by decide)))) (last (join5 4 3 2 1 (-1) (-4) (-4) (by decide) (last (join6 4 3 2 1 (-1) (-4) (-5) fit317 (by decide)) (by decide))) (by decide))))

theorem branch94 : C4 4 3 2 2 :=
  join4 4 3 2 2 (-3) (-2) (by decide) (prepend (join5 4 3 2 2 (-3) (-4) (-3) (by decide) (prepend (join6 4 3 2 2 (-3) (-4) (-4) fit318 (by decide)) (last (join6 4 3 2 2 (-3) (-3) (-5) fit319 (by decide)) (by decide)))) (last (join5 4 3 2 2 (-2) (-4) (-4) (by decide) (last (join6 4 3 2 2 (-2) (-4) (-5) fit320 (by decide)) (by decide))) (by decide)))

theorem branch95 : C4 4 3 3 (-2) :=
  join4 4 3 3 (-2) (-2) (-2) (by decide) (last (join5 4 3 3 (-2) (-2) (-3) (-2) (by decide) (prepend (join6 4 3 3 (-2) (-2) (-3) (-3) fit321 (by decide)) (last (join6 4 3 3 (-2) (-2) (-2) (-4) fit322 (by decide)) (by decide)))) (by decide))

theorem branch96 : C4 4 3 3 (-1) :=
  join4 4 3 3 (-1) (-3) (-1) (by decide) (prepend (join5 4 3 3 (-1) (-3) (-3) (-3) (by decide) (last (join6 4 3 3 (-1) (-3) (-3) (-3) fit323 (by decide)) (by decide))) (prepend (join5 4 3 3 (-1) (-2) (-3) (-2) (by decide) (prepend (join6 4 3 3 (-1) (-2) (-3) (-4) fit324 (by decide)) (last (join6 4 3 3 (-1) (-2) (-2) (-5) fit325 (by decide)) (by decide)))) (last (join5 4 3 3 (-1) (-1) (-4) (-3) (by decide) (prepend (join6 4 3 3 (-1) (-1) (-4) (-4) fit326 (by decide)) (last (join6 4 3 3 (-1) (-1) (-3) (-5) fit327 (by decide)) (by decide)))) (by decide))))

theorem branch97 : C4 4 3 3 0 :=
  join4 4 3 3 0 (-3) (-1) (by decide) (prepend (join5 4 3 3 0 (-3) (-3) (-3) (by decide) (last (join6 4 3 3 0 (-3) (-3) (-4) fit328 (by decide)) (by decide))) (prepend (join5 4 3 3 0 (-2) (-4) (-3) (by decide) (prepend (join6 4 3 3 0 (-2) (-4) (-4) fit329 (by decide)) (last (join6 4 3 3 0 (-2) (-3) (-5) fit330 (by decide)) (by decide)))) (last (join5 4 3 3 0 (-1) (-4) (-4) (by decide) (last (join6 4 3 3 0 (-1) (-4) (-5) fit331 (by decide)) (by decide))) (by decide))))

theorem branch98 : C4 4 3 3 1 :=
  join4 4 3 3 1 (-3) (-2) (by decide) (prepend (join5 4 3 3 1 (-3) (-4) (-3) (by decide) (prepend (join6 4 3 3 1 (-3) (-4) (-4) fit332 (by decide)) (last (join6 4 3 3 1 (-3) (-3) (-5) fit333 (by decide)) (by decide)))) (last (join5 4 3 3 1 (-2) (-4) (-4) (by decide) (last (join6 4 3 3 1 (-2) (-4) (-5) fit334 (by decide)) (by decide))) (by decide)))

theorem branch99 : C2 4 3 :=
  join2 4 3 (-1) 3 (by decide) (prepend (join3 4 3 (-1) (-1) (-1) (by decide) (last branch83 (by decide))) (prepend (join3 4 3 0 (-1) 0 (by decide) (prepend branch84 (last branch85 (by decide)))) (prepend (join3 4 3 1 (-2) 1 (by decide) (prepend branch86 (prepend branch87 (prepend branch88 (last branch89 (by decide)))))) (prepend (join3 4 3 2 (-2) 2 (by decide) (prepend branch90 (prepend branch91 (prepend branch92 (prepend branch93 (last branch94 (by decide))))))) (last (join3 4 3 3 (-2) 1 (by decide) (prepend branch95 (prepend branch96 (prepend branch97 (last branch98 (by decide)))))) (by decide))))))

theorem branch100 : C4 4 4 (-1) (-1) :=
  join4 4 4 (-1) (-1) (-2) (-1) (by decide) (prepend (join5 4 4 (-1) (-1) (-2) (-2) (-2) (by decide) (last (join6 4 4 (-1) (-1) (-2) (-2) (-2) fit335 (by decide)) (by decide))) (last (join5 4 4 (-1) (-1) (-1) (-2) (-1) (by decide) (prepend (join6 4 4 (-1) (-1) (-1) (-2) (-3) fit336 (by decide)) (last (join6 4 4 (-1) (-1) (-1) (-1) (-4) fit337 (by decide)) (by decide)))) (by decide)))

theorem branch101 : C4 4 4 0 (-2) :=
  join4 4 4 0 (-2) (-2) (-2) (by decide) (last (join5 4 4 0 (-2) (-2) (-2) (-2) (by decide) (last (join6 4 4 0 (-2) (-2) (-2) (-2) fit338 (by decide)) (by decide))) (by decide))

theorem branch102 : C4 4 4 0 (-1) :=
  join4 4 4 0 (-1) (-2) (-1) (by decide) (prepend (join5 4 4 0 (-1) (-2) (-2) (-2) (by decide) (last (join6 4 4 0 (-1) (-2) (-2) (-3) fit339 (by decide)) (by decide))) (last (join5 4 4 0 (-1) (-1) (-3) (-1) (by decide) (prepend (join6 4 4 0 (-1) (-1) (-3) (-3) fit340 (by decide)) (prepend (join6 4 4 0 (-1) (-1) (-2) (-4) fit341 (by decide)) (last (join6 4 4 0 (-1) (-1) (-1) (-5) fit342 (by decide)) (by decide))))) (by decide)))

theorem branch103 : C4 4 4 0 0 :=
  join4 4 4 0 0 (-2) 0 (by decide) (prepend (join5 4 4 0 0 (-2) (-3) (-2) (by decide) (prepend (join6 4 4 0 0 (-2) (-3) (-3) fit343 (by decide)) (last (join6 4 4 0 0 (-2) (-2) (-4) fit344 (by decide)) (by decide)))) (prepend (join5 4 4 0 0 (-1) (-3) (-2) (by decide) (prepend (join6 4 4 0 0 (-1) (-3) (-4) fit345 (by decide)) (last (join6 4 4 0 0 (-1) (-2) (-5) fit346 (by decide)) (by decide)))) (last (join5 4 4 0 0 0 (-4) (-3) (by decide) (prepend (join6 4 4 0 0 0 (-4) (-4) fit347 (by decide)) (last (join6 4 4 0 0 0 (-3) (-5) fit348 (by decide)) (by decide)))) (by decide))))

theorem branch104 : C4 4 4 1 (-2) :=
  join4 4 4 1 (-2) (-2) (-2) (by decide) (last (join5 4 4 1 (-2) (-2) (-2) (-2) (by decide) (last (join6 4 4 1 (-2) (-2) (-2) (-3) fit349 (by decide)) (by decide))) (by decide))

theorem branch105 : C4 4 4 1 (-1) :=
  join4 4 4 1 (-1) (-2) (-1) (by decide) (prepend (join5 4 4 1 (-1) (-2) (-3) (-2) (by decide) (prepend (join6 4 4 1 (-1) (-2) (-3) (-3) fit350 (by decide)) (last (join6 4 4 1 (-1) (-2) (-2) (-4) fit351 (by decide)) (by decide)))) (last (join5 4 4 1 (-1) (-1) (-3) (-2) (by decide) (prepend (join6 4 4 1 (-1) (-1) (-3) (-4) fit352 (by decide)) (last (join6 4 4 1 (-1) (-1) (-2) (-5) fit353 (by decide)) (by decide)))) (by decide)))

theorem branch106 : C4 4 4 1 0 :=
  join4 4 4 1 0 (-3) 0 (by decide) (prepend (join5 4 4 1 0 (-3) (-3) (-3) (by decide) (last (join6 4 4 1 0 (-3) (-3) (-3) fit354 (by decide)) (by decide))) (prepend (join5 4 4 1 0 (-2) (-3) (-2) (by decide) (prepend (join6 4 4 1 0 (-2) (-3) (-4) fit355 (by decide)) (last (join6 4 4 1 0 (-2) (-2) (-5) fit356 (by decide)) (by decide)))) (prepend (join5 4 4 1 0 (-1) (-4) (-3) (by decide) (prepend (join6 4 4 1 0 (-1) (-4) (-4) fit357 (by decide)) (last (join6 4 4 1 0 (-1) (-3) (-5) fit358 (by decide)) (by decide)))) (last (join5 4 4 1 0 0 (-4) (-4) (by decide) (last (join6 4 4 1 0 0 (-4) (-5) fit359 (by decide)) (by decide))) (by decide)))))

theorem branch107 : C4 4 4 1 1 :=
  join4 4 4 1 1 (-3) (-1) (by decide) (prepend (join5 4 4 1 1 (-3) (-3) (-3) (by decide) (last (join6 4 4 1 1 (-3) (-3) (-4) fit360 (by decide)) (by decide))) (prepend (join5 4 4 1 1 (-2) (-4) (-3) (by decide) (prepend (join6 4 4 1 1 (-2) (-4) (-4) fit361 (by decide)) (last (join6 4 4 1 1 (-2) (-3) (-5) fit362 (by decide)) (by decide)))) (last (join5 4 4 1 1 (-1) (-4) (-4) (by decide) (last (join6 4 4 1 1 (-1) (-4) (-5) fit363 (by decide)) (by decide))) (by decide))))

theorem branch108 : C4 4 4 2 (-2) :=
  join4 4 4 2 (-2) (-2) (-2) (by decide) (last (join5 4 4 2 (-2) (-2) (-3) (-2) (by decide) (prepend (join6 4 4 2 (-2) (-2) (-3) (-3) fit364 (by decide)) (last (join6 4 4 2 (-2) (-2) (-2) (-4) fit365 (by decide)) (by decide)))) (by decide))

theorem branch109 : C4 4 4 2 (-1) :=
  join4 4 4 2 (-1) (-3) (-1) (by decide) (prepend (join5 4 4 2 (-1) (-3) (-3) (-3) (by decide) (last (join6 4 4 2 (-1) (-3) (-3) (-3) fit366 (by decide)) (by decide))) (prepend (join5 4 4 2 (-1) (-2) (-3) (-2) (by decide) (prepend (join6 4 4 2 (-1) (-2) (-3) (-4) fit367 (by decide)) (last (join6 4 4 2 (-1) (-2) (-2) (-5) fit368 (by decide)) (by decide)))) (last (join5 4 4 2 (-1) (-1) (-4) (-3) (by decide) (prepend (join6 4 4 2 (-1) (-1) (-4) (-4) fit369 (by decide)) (last (join6 4 4 2 (-1) (-1) (-3) (-5) fit370 (by decide)) (by decide)))) (by decide))))

theorem branch110 : C4 4 4 2 0 :=
  join4 4 4 2 0 (-3) (-1) (by decide) (prepend (join5 4 4 2 0 (-3) (-3) (-3) (by decide) (last (join6 4 4 2 0 (-3) (-3) (-4) fit371 (by decide)) (by decide))) (prepend (join5 4 4 2 0 (-2) (-4) (-3) (by decide) (prepend (join6 4 4 2 0 (-2) (-4) (-4) fit372 (by decide)) (last (join6 4 4 2 0 (-2) (-3) (-5) fit373 (by decide)) (by decide)))) (last (join5 4 4 2 0 (-1) (-4) (-4) (by decide) (last (join6 4 4 2 0 (-1) (-4) (-5) fit374 (by decide)) (by decide))) (by decide))))

theorem branch111 : C4 4 4 2 1 :=
  join4 4 4 2 1 (-3) (-2) (by decide) (prepend (join5 4 4 2 1 (-3) (-4) (-3) (by decide) (prepend (join6 4 4 2 1 (-3) (-4) (-4) fit375 (by decide)) (last (join6 4 4 2 1 (-3) (-3) (-5) fit376 (by decide)) (by decide)))) (last (join5 4 4 2 1 (-2) (-4) (-4) (by decide) (last (join6 4 4 2 1 (-2) (-4) (-5) fit377 (by decide)) (by decide))) (by decide)))

theorem branch112 : C4 4 4 3 (-2) :=
  join4 4 4 3 (-2) (-3) (-2) (by decide) (prepend (join5 4 4 3 (-2) (-3) (-3) (-3) (by decide) (last (join6 4 4 3 (-2) (-3) (-3) (-3) fit378 (by decide)) (by decide))) (last (join5 4 4 3 (-2) (-2) (-3) (-2) (by decide) (prepend (join6 4 4 3 (-2) (-2) (-3) (-4) fit379 (by decide)) (last (join6 4 4 3 (-2) (-2) (-2) (-5) fit380 (by decide)) (by decide)))) (by decide)))

theorem branch113 : C4 4 4 3 (-1) :=
  join4 4 4 3 (-1) (-3) (-1) (by decide) (prepend (join5 4 4 3 (-1) (-3) (-3) (-3) (by decide) (last (join6 4 4 3 (-1) (-3) (-3) (-4) fit381 (by decide)) (by decide))) (prepend (join5 4 4 3 (-1) (-2) (-4) (-3) (by decide) (prepend (join6 4 4 3 (-1) (-2) (-4) (-4) fit382 (by decide)) (last (join6 4 4 3 (-1) (-2) (-3) (-5) fit383 (by decide)) (by decide)))) (last (join5 4 4 3 (-1) (-1) (-4) (-4) (by decide) (last (join6 4 4 3 (-1) (-1) (-4) (-5) fit384 (by decide)) (by decide))) (by decide))))

theorem branch114 : C4 4 4 3 0 :=
  join4 4 4 3 0 (-3) (-2) (by decide) (prepend (join5 4 4 3 0 (-3) (-4) (-3) (by decide) (prepend (join6 4 4 3 0 (-3) (-4) (-4) fit385 (by decide)) (last (join6 4 4 3 0 (-3) (-3) (-5) fit386 (by decide)) (by decide)))) (last (join5 4 4 3 0 (-2) (-4) (-4) (by decide) (last (join6 4 4 3 0 (-2) (-4) (-5) fit387 (by decide)) (by decide))) (by decide)))

theorem branch115 : C2 4 4 :=
  join2 4 4 (-1) 3 (by decide) (prepend (join3 4 4 (-1) (-1) (-1) (by decide) (last branch100 (by decide))) (prepend (join3 4 4 0 (-2) 0 (by decide) (prepend branch101 (prepend branch102 (last branch103 (by decide))))) (prepend (join3 4 4 1 (-2) 1 (by decide) (prepend branch104 (prepend branch105 (prepend branch106 (last branch107 (by decide)))))) (prepend (join3 4 4 2 (-2) 1 (by decide) (prepend branch108 (prepend branch109 (prepend branch110 (last branch111 (by decide)))))) (last (join3 4 4 3 (-2) 0 (by decide) (prepend branch112 (prepend branch113 (last branch114 (by decide))))) (by decide))))))

theorem branch116 : C4 5 0 (-1) (-1) :=
  join4 5 0 (-1) (-1) (-1) (-1) (by decide) (last (join5 5 0 (-1) (-1) (-1) (-1) (-1) (by decide) (last (join6 5 0 (-1) (-1) (-1) (-1) (-1) fit388 (by decide)) (by decide))) (by decide))

theorem branch117 : C4 5 0 0 (-1) :=
  join4 5 0 0 (-1) (-1) (-1) (by decide) (last (join5 5 0 0 (-1) (-1) (-1) (-1) (by decide) (last (join6 5 0 0 (-1) (-1) (-1) (-2) fit389 (by decide)) (by decide))) (by decide))

theorem branch118 : C4 5 0 0 0 :=
  join4 5 0 0 0 (-1) 0 (by decide) (prepend (join5 5 0 0 0 (-1) (-2) (-1) (by decide) (prepend (join6 5 0 0 0 (-1) (-2) (-2) fit390 (by decide)) (last (join6 5 0 0 0 (-1) (-1) (-3) fit391 (by decide)) (by decide)))) (last (join5 5 0 0 0 0 (-2) 0 (by decide) (prepend (join6 5 0 0 0 0 (-2) (-3) fit392 (by decide)) (prepend (join6 5 0 0 0 0 (-1) (-4) fit393 (by decide)) (last (join6 5 0 0 0 0 0 (-5) fit394 (by decide)) (by decide))))) (by decide)))

theorem branch119 : C2 5 0 :=
  join2 5 0 (-1) 0 (by decide) (prepend (join3 5 0 (-1) (-1) (-1) (by decide) (last branch116 (by decide))) (last (join3 5 0 0 (-1) 0 (by decide) (prepend branch117 (last branch118 (by decide)))) (by decide)))

theorem branch120 : C4 5 1 (-1) (-1) :=
  join4 5 1 (-1) (-1) (-1) (-1) (by decide) (last (join5 5 1 (-1) (-1) (-1) (-1) (-1) (by decide) (last (join6 5 1 (-1) (-1) (-1) (-1) (-2) fit395 (by decide)) (by decide))) (by decide))

theorem branch121 : C4 5 1 0 (-1) :=
  join4 5 1 0 (-1) (-1) (-1) (by decide) (last (join5 5 1 0 (-1) (-1) (-2) (-1) (by decide) (prepend (join6 5 1 0 (-1) (-1) (-2) (-2) fit396 (by decide)) (last (join6 5 1 0 (-1) (-1) (-1) (-3) fit397 (by decide)) (by decide)))) (by decide))

theorem branch122 : C4 5 1 0 0 :=
  join4 5 1 0 0 (-2) 0 (by decide) (prepend (join5 5 1 0 0 (-2) (-2) (-2) (by decide) (last (join6 5 1 0 0 (-2) (-2) (-2) fit398 (by decide)) (by decide))) (prepend (join5 5 1 0 0 (-1) (-2) (-1) (by decide) (prepend (join6 5 1 0 0 (-1) (-2) (-3) fit399 (by decide)) (last (join6 5 1 0 0 (-1) (-1) (-4) fit400 (by decide)) (by decide)))) (last (join5 5 1 0 0 0 (-3) (-1) (by decide) (prepend (join6 5 1 0 0 0 (-3) (-3) fit401 (by decide)) (prepend (join6 5 1 0 0 0 (-2) (-4) fit402 (by decide)) (last (join6 5 1 0 0 0 (-1) (-5) fit403 (by decide)) (by decide))))) (by decide))))

theorem branch123 : C4 5 1 1 (-1) :=
  join4 5 1 1 (-1) (-2) (-1) (by decide) (prepend (join5 5 1 1 (-1) (-2) (-2) (-2) (by decide) (last (join6 5 1 1 (-1) (-2) (-2) (-2) fit404 (by decide)) (by decide))) (last (join5 5 1 1 (-1) (-1) (-2) (-1) (by decide) (prepend (join6 5 1 1 (-1) (-1) (-2) (-3) fit405 (by decide)) (last (join6 5 1 1 (-1) (-1) (-1) (-4) fit406 (by decide)) (by decide)))) (by decide)))

theorem branch124 : C4 5 1 1 0 :=
  join4 5 1 1 0 (-2) 0 (by decide) (prepend (join5 5 1 1 0 (-2) (-2) (-2) (by decide) (last (join6 5 1 1 0 (-2) (-2) (-3) fit407 (by decide)) (by decide))) (prepend (join5 5 1 1 0 (-1) (-3) (-1) (by decide) (prepend (join6 5 1 1 0 (-1) (-3) (-3) fit408 (by decide)) (prepend (join6 5 1 1 0 (-1) (-2) (-4) fit409 (by decide)) (last (join6 5 1 1 0 (-1) (-1) (-5) fit410 (by decide)) (by decide))))) (last (join5 5 1 1 0 0 (-3) (-2) (by decide) (prepend (join6 5 1 1 0 0 (-3) (-4) fit411 (by decide)) (last (join6 5 1 1 0 0 (-2) (-5) fit412 (by decide)) (by decide)))) (by decide))))

theorem branch125 : C4 5 1 1 1 :=
  join4 5 1 1 1 (-2) 1 (by decide) (prepend (join5 5 1 1 1 (-2) (-3) (-2) (by decide) (prepend (join6 5 1 1 1 (-2) (-3) (-3) fit413 (by decide)) (last (join6 5 1 1 1 (-2) (-2) (-4) fit414 (by decide)) (by decide)))) (prepend (join5 5 1 1 1 (-1) (-3) (-2) (by decide) (prepend (join6 5 1 1 1 (-1) (-3) (-4) fit415 (by decide)) (last (join6 5 1 1 1 (-1) (-2) (-5) fit416 (by decide)) (by decide)))) (prepend (join5 5 1 1 1 0 (-4) (-3) (by decide) (prepend (join6 5 1 1 1 0 (-4) (-4) fit417 (by decide)) (last (join6 5 1 1 1 0 (-3) (-5) fit418 (by decide)) (by decide)))) (last (join5 5 1 1 1 1 (-4) (-4) (by decide) (last (join6 5 1 1 1 1 (-4) (-5) fit419 (by decide)) (by decide))) (by decide)))))

theorem branch126 : C2 5 1 :=
  join2 5 1 (-1) 1 (by decide) (prepend (join3 5 1 (-1) (-1) (-1) (by decide) (last branch120 (by decide))) (prepend (join3 5 1 0 (-1) 0 (by decide) (prepend branch121 (last branch122 (by decide)))) (last (join3 5 1 1 (-1) 1 (by decide) (prepend branch123 (prepend branch124 (last branch125 (by decide))))) (by decide))))

theorem branch127 : C4 5 2 (-1) (-1) :=
  join4 5 2 (-1) (-1) (-1) (-1) (by decide) (last (join5 5 2 (-1) (-1) (-1) (-2) (-1) (by decide) (prepend (join6 5 2 (-1) (-1) (-1) (-2) (-2) fit420 (by decide)) (last (join6 5 2 (-1) (-1) (-1) (-1) (-3) fit421 (by decide)) (by decide)))) (by decide))

theorem branch128 : C4 5 2 0 (-1) :=
  join4 5 2 0 (-1) (-2) (-1) (by decide) (prepend (join5 5 2 0 (-1) (-2) (-2) (-2) (by decide) (last (join6 5 2 0 (-1) (-2) (-2) (-2) fit422 (by decide)) (by decide))) (last (join5 5 2 0 (-1) (-1) (-2) (-1) (by decide) (prepend (join6 5 2 0 (-1) (-1) (-2) (-3) fit423 (by decide)) (last (join6 5 2 0 (-1) (-1) (-1) (-4) fit424 (by decide)) (by decide)))) (by decide)))

theorem branch129 : C4 5 2 0 0 :=
  join4 5 2 0 0 (-2) 0 (by decide) (prepend (join5 5 2 0 0 (-2) (-2) (-2) (by decide) (last (join6 5 2 0 0 (-2) (-2) (-3) fit425 (by decide)) (by decide))) (prepend (join5 5 2 0 0 (-1) (-3) (-1) (by decide) (prepend (join6 5 2 0 0 (-1) (-3) (-3) fit426 (by decide)) (prepend (join6 5 2 0 0 (-1) (-2) (-4) fit427 (by decide)) (last (join6 5 2 0 0 (-1) (-1) (-5) fit428 (by decide)) (by decide))))) (last (join5 5 2 0 0 0 (-3) (-2) (by decide) (prepend (join6 5 2 0 0 0 (-3) (-4) fit429 (by decide)) (last (join6 5 2 0 0 0 (-2) (-5) fit430 (by decide)) (by decide)))) (by decide))))

theorem branch130 : C4 5 2 1 (-2) :=
  join4 5 2 1 (-2) (-2) (-2) (by decide) (last (join5 5 2 1 (-2) (-2) (-2) (-2) (by decide) (last (join6 5 2 1 (-2) (-2) (-2) (-2) fit431 (by decide)) (by decide))) (by decide))

theorem branch131 : C4 5 2 1 (-1) :=
  join4 5 2 1 (-1) (-2) (-1) (by decide) (prepend (join5 5 2 1 (-1) (-2) (-2) (-2) (by decide) (last (join6 5 2 1 (-1) (-2) (-2) (-3) fit432 (by decide)) (by decide))) (last (join5 5 2 1 (-1) (-1) (-3) (-1) (by decide) (prepend (join6 5 2 1 (-1) (-1) (-3) (-3) fit433 (by decide)) (prepend (join6 5 2 1 (-1) (-1) (-2) (-4) fit434 (by decide)) (last (join6 5 2 1 (-1) (-1) (-1) (-5) fit435 (by decide)) (by decide))))) (by decide)))

theorem branch132 : C4 5 2 1 0 :=
  join4 5 2 1 0 (-2) 0 (by decide) (prepend (join5 5 2 1 0 (-2) (-3) (-2) (by decide) (prepend (join6 5 2 1 0 (-2) (-3) (-3) fit436 (by decide)) (last (join6 5 2 1 0 (-2) (-2) (-4) fit437 (by decide)) (by decide)))) (prepend (join5 5 2 1 0 (-1) (-3) (-2) (by decide) (prepend (join6 5 2 1 0 (-1) (-3) (-4) fit438 (by decide)) (last (join6 5 2 1 0 (-1) (-2) (-5) fit439 (by decide)) (by decide)))) (last (join5 5 2 1 0 0 (-4) (-3) (by decide) (prepend (join6 5 2 1 0 0 (-4) (-4) fit440 (by decide)) (last (join6 5 2 1 0 0 (-3) (-5) fit441 (by decide)) (by decide)))) (by decide))))

theorem branch133 : C4 5 2 1 1 :=
  join4 5 2 1 1 (-3) 0 (by decide) (prepend (join5 5 2 1 1 (-3) (-3) (-3) (by decide) (last (join6 5 2 1 1 (-3) (-3) (-3) fit442 (by decide)) (by decide))) (prepend (join5 5 2 1 1 (-2) (-3) (-2) (by decide) (prepend (join6 5 2 1 1 (-2) (-3) (-4) fit443 (by decide)) (last (join6 5 2 1 1 (-2) (-2) (-5) fit444 (by decide)) (by decide)))) (prepend (join5 5 2 1 1 (-1) (-4) (-3) (by decide) (prepend (join6 5 2 1 1 (-1) (-4) (-4) fit445 (by decide)) (last (join6 5 2 1 1 (-1) (-3) (-5) fit446 (by decide)) (by decide)))) (last (join5 5 2 1 1 0 (-4) (-4) (by decide) (last (join6 5 2 1 1 0 (-4) (-5) fit447 (by decide)) (by decide))) (by decide)))))

theorem branch134 : C4 5 2 2 (-2) :=
  join4 5 2 2 (-2) (-2) (-2) (by decide) (last (join5 5 2 2 (-2) (-2) (-2) (-2) (by decide) (last (join6 5 2 2 (-2) (-2) (-2) (-3) fit448 (by decide)) (by decide))) (by decide))

theorem branch135 : C4 5 2 2 (-1) :=
  join4 5 2 2 (-1) (-2) (-1) (by decide) (prepend (join5 5 2 2 (-1) (-2) (-3) (-2) (by decide) (prepend (join6 5 2 2 (-1) (-2) (-3) (-3) fit449 (by decide)) (last (join6 5 2 2 (-1) (-2) (-2) (-4) fit450 (by decide)) (by decide)))) (last (join5 5 2 2 (-1) (-1) (-3) (-2) (by decide) (prepend (join6 5 2 2 (-1) (-1) (-3) (-4) fit451 (by decide)) (last (join6 5 2 2 (-1) (-1) (-2) (-5) fit452 (by decide)) (by decide)))) (by decide)))

theorem branch136 : C4 5 2 2 0 :=
  join4 5 2 2 0 (-3) 0 (by decide) (prepend (join5 5 2 2 0 (-3) (-3) (-3) (by decide) (last (join6 5 2 2 0 (-3) (-3) (-3) fit453 (by decide)) (by decide))) (prepend (join5 5 2 2 0 (-2) (-3) (-2) (by decide) (prepend (join6 5 2 2 0 (-2) (-3) (-4) fit454 (by decide)) (last (join6 5 2 2 0 (-2) (-2) (-5) fit455 (by decide)) (by decide)))) (prepend (join5 5 2 2 0 (-1) (-4) (-3) (by decide) (prepend (join6 5 2 2 0 (-1) (-4) (-4) fit456 (by decide)) (last (join6 5 2 2 0 (-1) (-3) (-5) fit457 (by decide)) (by decide)))) (last (join5 5 2 2 0 0 (-4) (-4) (by decide) (last (join6 5 2 2 0 0 (-4) (-5) fit458 (by decide)) (by decide))) (by decide)))))

theorem branch137 : C4 5 2 2 1 :=
  join4 5 2 2 1 (-3) (-1) (by decide) (prepend (join5 5 2 2 1 (-3) (-3) (-3) (by decide) (last (join6 5 2 2 1 (-3) (-3) (-4) fit459 (by decide)) (by decide))) (prepend (join5 5 2 2 1 (-2) (-4) (-3) (by decide) (prepend (join6 5 2 2 1 (-2) (-4) (-4) fit460 (by decide)) (last (join6 5 2 2 1 (-2) (-3) (-5) fit461 (by decide)) (by decide)))) (last (join5 5 2 2 1 (-1) (-4) (-4) (by decide) (last (join6 5 2 2 1 (-1) (-4) (-5) fit462 (by decide)) (by decide))) (by decide))))

theorem branch138 : C4 5 2 2 2 :=
  join4 5 2 2 2 (-3) (-2) (by decide) (prepend (join5 5 2 2 2 (-3) (-4) (-3) (by decide) (prepend (join6 5 2 2 2 (-3) (-4) (-4) fit463 (by decide)) (last (join6 5 2 2 2 (-3) (-3) (-5) fit464 (by decide)) (by decide)))) (last (join5 5 2 2 2 (-2) (-4) (-4) (by decide) (last (join6 5 2 2 2 (-2) (-4) (-5) fit465 (by decide)) (by decide))) (by decide)))

theorem branch139 : C2 5 2 :=
  join2 5 2 (-1) 2 (by decide) (prepend (join3 5 2 (-1) (-1) (-1) (by decide) (last branch127 (by decide))) (prepend (join3 5 2 0 (-1) 0 (by decide) (prepend branch128 (last branch129 (by decide)))) (prepend (join3 5 2 1 (-2) 1 (by decide) (prepend branch130 (prepend branch131 (prepend branch132 (last branch133 (by decide)))))) (last (join3 5 2 2 (-2) 2 (by decide) (prepend branch134 (prepend branch135 (prepend branch136 (prepend branch137 (last branch138 (by decide))))))) (by decide)))))

theorem branch140 : C4 5 3 (-1) (-1) :=
  join4 5 3 (-1) (-1) (-2) (-1) (by decide) (prepend (join5 5 3 (-1) (-1) (-2) (-2) (-2) (by decide) (last (join6 5 3 (-1) (-1) (-2) (-2) (-2) fit466 (by decide)) (by decide))) (last (join5 5 3 (-1) (-1) (-1) (-2) (-1) (by decide) (prepend (join6 5 3 (-1) (-1) (-1) (-2) (-3) fit467 (by decide)) (last (join6 5 3 (-1) (-1) (-1) (-1) (-4) fit468 (by decide)) (by decide)))) (by decide)))

theorem branch141 : C4 5 3 0 (-2) :=
  join4 5 3 0 (-2) (-2) (-2) (by decide) (last (join5 5 3 0 (-2) (-2) (-2) (-2) (by decide) (last (join6 5 3 0 (-2) (-2) (-2) (-2) fit469 (by decide)) (by decide))) (by decide))

theorem branch142 : C4 5 3 0 (-1) :=
  join4 5 3 0 (-1) (-2) (-1) (by decide) (prepend (join5 5 3 0 (-1) (-2) (-2) (-2) (by decide) (last (join6 5 3 0 (-1) (-2) (-2) (-3) fit470 (by decide)) (by decide))) (last (join5 5 3 0 (-1) (-1) (-3) (-1) (by decide) (prepend (join6 5 3 0 (-1) (-1) (-3) (-3) fit471 (by decide)) (prepend (join6 5 3 0 (-1) (-1) (-2) (-4) fit472 (by decide)) (last (join6 5 3 0 (-1) (-1) (-1) (-5) fit473 (by decide)) (by decide))))) (by decide)))

theorem branch143 : C4 5 3 0 0 :=
  join4 5 3 0 0 (-2) 0 (by decide) (prepend (join5 5 3 0 0 (-2) (-3) (-2) (by decide) (prepend (join6 5 3 0 0 (-2) (-3) (-3) fit474 (by decide)) (last (join6 5 3 0 0 (-2) (-2) (-4) fit475 (by decide)) (by decide)))) (prepend (join5 5 3 0 0 (-1) (-3) (-2) (by decide) (prepend (join6 5 3 0 0 (-1) (-3) (-4) fit476 (by decide)) (last (join6 5 3 0 0 (-1) (-2) (-5) fit477 (by decide)) (by decide)))) (last (join5 5 3 0 0 0 (-4) (-3) (by decide) (prepend (join6 5 3 0 0 0 (-4) (-4) fit478 (by decide)) (last (join6 5 3 0 0 0 (-3) (-5) fit479 (by decide)) (by decide)))) (by decide))))

theorem branch144 : C4 5 3 1 (-2) :=
  join4 5 3 1 (-2) (-2) (-2) (by decide) (last (join5 5 3 1 (-2) (-2) (-2) (-2) (by decide) (last (join6 5 3 1 (-2) (-2) (-2) (-3) fit480 (by decide)) (by decide))) (by decide))

theorem branch145 : C4 5 3 1 (-1) :=
  join4 5 3 1 (-1) (-2) (-1) (by decide) (prepend (join5 5 3 1 (-1) (-2) (-3) (-2) (by decide) (prepend (join6 5 3 1 (-1) (-2) (-3) (-3) fit481 (by decide)) (last (join6 5 3 1 (-1) (-2) (-2) (-4) fit482 (by decide)) (by decide)))) (last (join5 5 3 1 (-1) (-1) (-3) (-2) (by decide) (prepend (join6 5 3 1 (-1) (-1) (-3) (-4) fit483 (by decide)) (last (join6 5 3 1 (-1) (-1) (-2) (-5) fit484 (by decide)) (by decide)))) (by decide)))

theorem branch146 : C4 5 3 1 0 :=
  join4 5 3 1 0 (-3) 0 (by decide) (prepend (join5 5 3 1 0 (-3) (-3) (-3) (by decide) (last (join6 5 3 1 0 (-3) (-3) (-3) fit485 (by decide)) (by decide))) (prepend (join5 5 3 1 0 (-2) (-3) (-2) (by decide) (prepend (join6 5 3 1 0 (-2) (-3) (-4) fit486 (by decide)) (last (join6 5 3 1 0 (-2) (-2) (-5) fit487 (by decide)) (by decide)))) (prepend (join5 5 3 1 0 (-1) (-4) (-3) (by decide) (prepend (join6 5 3 1 0 (-1) (-4) (-4) fit488 (by decide)) (last (join6 5 3 1 0 (-1) (-3) (-5) fit489 (by decide)) (by decide)))) (last (join5 5 3 1 0 0 (-4) (-4) (by decide) (last (join6 5 3 1 0 0 (-4) (-5) fit490 (by decide)) (by decide))) (by decide)))))

theorem branch147 : C4 5 3 1 1 :=
  join4 5 3 1 1 (-3) (-1) (by decide) (prepend (join5 5 3 1 1 (-3) (-3) (-3) (by decide) (last (join6 5 3 1 1 (-3) (-3) (-4) fit491 (by decide)) (by decide))) (prepend (join5 5 3 1 1 (-2) (-4) (-3) (by decide) (prepend (join6 5 3 1 1 (-2) (-4) (-4) fit492 (by decide)) (last (join6 5 3 1 1 (-2) (-3) (-5) fit493 (by decide)) (by decide)))) (last (join5 5 3 1 1 (-1) (-4) (-4) (by decide) (last (join6 5 3 1 1 (-1) (-4) (-5) fit494 (by decide)) (by decide))) (by decide))))

theorem branch148 : C4 5 3 2 (-2) :=
  join4 5 3 2 (-2) (-2) (-2) (by decide) (last (join5 5 3 2 (-2) (-2) (-3) (-2) (by decide) (prepend (join6 5 3 2 (-2) (-2) (-3) (-3) fit495 (by decide)) (last (join6 5 3 2 (-2) (-2) (-2) (-4) fit496 (by decide)) (by decide)))) (by decide))

theorem branch149 : C4 5 3 2 (-1) :=
  join4 5 3 2 (-1) (-3) (-1) (by decide) (prepend (join5 5 3 2 (-1) (-3) (-3) (-3) (by decide) (last (join6 5 3 2 (-1) (-3) (-3) (-3) fit497 (by decide)) (by decide))) (prepend (join5 5 3 2 (-1) (-2) (-3) (-2) (by decide) (prepend (join6 5 3 2 (-1) (-2) (-3) (-4) fit498 (by decide)) (last (join6 5 3 2 (-1) (-2) (-2) (-5) fit499 (by decide)) (by decide)))) (last (join5 5 3 2 (-1) (-1) (-4) (-3) (by decide) (prepend (join6 5 3 2 (-1) (-1) (-4) (-4) fit500 (by decide)) (last (join6 5 3 2 (-1) (-1) (-3) (-5) fit501 (by decide)) (by decide)))) (by decide))))

theorem branch150 : C4 5 3 2 0 :=
  join4 5 3 2 0 (-3) (-1) (by decide) (prepend (join5 5 3 2 0 (-3) (-3) (-3) (by decide) (last (join6 5 3 2 0 (-3) (-3) (-4) fit502 (by decide)) (by decide))) (prepend (join5 5 3 2 0 (-2) (-4) (-3) (by decide) (prepend (join6 5 3 2 0 (-2) (-4) (-4) fit503 (by decide)) (last (join6 5 3 2 0 (-2) (-3) (-5) fit504 (by decide)) (by decide)))) (last (join5 5 3 2 0 (-1) (-4) (-4) (by decide) (last (join6 5 3 2 0 (-1) (-4) (-5) fit505 (by decide)) (by decide))) (by decide))))

theorem branch151 : C4 5 3 2 1 :=
  join4 5 3 2 1 (-3) (-2) (by decide) (prepend (join5 5 3 2 1 (-3) (-4) (-3) (by decide) (prepend (join6 5 3 2 1 (-3) (-4) (-4) fit506 (by decide)) (last (join6 5 3 2 1 (-3) (-3) (-5) fit507 (by decide)) (by decide)))) (last (join5 5 3 2 1 (-2) (-4) (-4) (by decide) (last (join6 5 3 2 1 (-2) (-4) (-5) fit508 (by decide)) (by decide))) (by decide)))

theorem branch152 : C4 5 3 3 (-2) :=
  join4 5 3 3 (-2) (-3) (-2) (by decide) (prepend (join5 5 3 3 (-2) (-3) (-3) (-3) (by decide) (last (join6 5 3 3 (-2) (-3) (-3) (-3) fit509 (by decide)) (by decide))) (last (join5 5 3 3 (-2) (-2) (-3) (-2) (by decide) (prepend (join6 5 3 3 (-2) (-2) (-3) (-4) fit510 (by decide)) (last (join6 5 3 3 (-2) (-2) (-2) (-5) fit511 (by decide)) (by decide)))) (by decide)))

theorem branch153 : C4 5 3 3 (-1) :=
  join4 5 3 3 (-1) (-3) (-1) (by decide) (prepend (join5 5 3 3 (-1) (-3) (-3) (-3) (by decide) (last (join6 5 3 3 (-1) (-3) (-3) (-4) fit512 (by decide)) (by decide))) (prepend (join5 5 3 3 (-1) (-2) (-4) (-3) (by decide) (prepend (join6 5 3 3 (-1) (-2) (-4) (-4) fit513 (by decide)) (last (join6 5 3 3 (-1) (-2) (-3) (-5) fit514 (by decide)) (by decide)))) (last (join5 5 3 3 (-1) (-1) (-4) (-4) (by decide) (last (join6 5 3 3 (-1) (-1) (-4) (-5) fit515 (by decide)) (by decide))) (by decide))))

theorem branch154 : C4 5 3 3 0 :=
  join4 5 3 3 0 (-3) (-2) (by decide) (prepend (join5 5 3 3 0 (-3) (-4) (-3) (by decide) (prepend (join6 5 3 3 0 (-3) (-4) (-4) fit516 (by decide)) (last (join6 5 3 3 0 (-3) (-3) (-5) fit517 (by decide)) (by decide)))) (last (join5 5 3 3 0 (-2) (-4) (-4) (by decide) (last (join6 5 3 3 0 (-2) (-4) (-5) fit518 (by decide)) (by decide))) (by decide)))

theorem branch155 : C2 5 3 :=
  join2 5 3 (-1) 3 (by decide) (prepend (join3 5 3 (-1) (-1) (-1) (by decide) (last branch140 (by decide))) (prepend (join3 5 3 0 (-2) 0 (by decide) (prepend branch141 (prepend branch142 (last branch143 (by decide))))) (prepend (join3 5 3 1 (-2) 1 (by decide) (prepend branch144 (prepend branch145 (prepend branch146 (last branch147 (by decide)))))) (prepend (join3 5 3 2 (-2) 1 (by decide) (prepend branch148 (prepend branch149 (prepend branch150 (last branch151 (by decide)))))) (last (join3 5 3 3 (-2) 0 (by decide) (prepend branch152 (prepend branch153 (last branch154 (by decide))))) (by decide))))))

theorem branch156 : C4 5 4 (-1) (-2) :=
  join4 5 4 (-1) (-2) (-2) (-2) (by decide) (last (join5 5 4 (-1) (-2) (-2) (-2) (-2) (by decide) (last (join6 5 4 (-1) (-2) (-2) (-2) (-2) fit519 (by decide)) (by decide))) (by decide))

theorem branch157 : C4 5 4 (-1) (-1) :=
  join4 5 4 (-1) (-1) (-2) (-1) (by decide) (prepend (join5 5 4 (-1) (-1) (-2) (-2) (-2) (by decide) (last (join6 5 4 (-1) (-1) (-2) (-2) (-3) fit520 (by decide)) (by decide))) (last (join5 5 4 (-1) (-1) (-1) (-3) (-1) (by decide) (prepend (join6 5 4 (-1) (-1) (-1) (-3) (-3) fit521 (by decide)) (prepend (join6 5 4 (-1) (-1) (-1) (-2) (-4) fit522 (by decide)) (last (join6 5 4 (-1) (-1) (-1) (-1) (-5) fit523 (by decide)) (by decide))))) (by decide)))

theorem branch158 : C4 5 4 0 (-2) :=
  join4 5 4 0 (-2) (-2) (-2) (by decide) (last (join5 5 4 0 (-2) (-2) (-2) (-2) (by decide) (last (join6 5 4 0 (-2) (-2) (-2) (-3) fit524 (by decide)) (by decide))) (by decide))

theorem branch159 : C4 5 4 0 (-1) :=
  join4 5 4 0 (-1) (-2) (-1) (by decide) (prepend (join5 5 4 0 (-1) (-2) (-3) (-2) (by decide) (prepend (join6 5 4 0 (-1) (-2) (-3) (-3) fit525 (by decide)) (last (join6 5 4 0 (-1) (-2) (-2) (-4) fit526 (by decide)) (by decide)))) (last (join5 5 4 0 (-1) (-1) (-3) (-2) (by decide) (prepend (join6 5 4 0 (-1) (-1) (-3) (-4) fit527 (by decide)) (last (join6 5 4 0 (-1) (-1) (-2) (-5) fit528 (by decide)) (by decide)))) (by decide)))

theorem branch160 : C4 5 4 0 0 :=
  join4 5 4 0 0 (-3) 0 (by decide) (prepend (join5 5 4 0 0 (-3) (-3) (-3) (by decide) (last (join6 5 4 0 0 (-3) (-3) (-3) fit529 (by decide)) (by decide))) (prepend (join5 5 4 0 0 (-2) (-3) (-2) (by decide) (prepend (join6 5 4 0 0 (-2) (-3) (-4) fit530 (by decide)) (last (join6 5 4 0 0 (-2) (-2) (-5) fit531 (by decide)) (by decide)))) (prepend (join5 5 4 0 0 (-1) (-4) (-3) (by decide) (prepend (join6 5 4 0 0 (-1) (-4) (-4) fit532 (by decide)) (last (join6 5 4 0 0 (-1) (-3) (-5) fit533 (by decide)) (by decide)))) (last (join5 5 4 0 0 0 (-4) (-4) (by decide) (last (join6 5 4 0 0 0 (-4) (-5) fit534 (by decide)) (by decide))) (by decide)))))

theorem branch161 : C4 5 4 1 (-2) :=
  join4 5 4 1 (-2) (-2) (-2) (by decide) (last (join5 5 4 1 (-2) (-2) (-3) (-2) (by decide) (prepend (join6 5 4 1 (-2) (-2) (-3) (-3) fit535 (by decide)) (last (join6 5 4 1 (-2) (-2) (-2) (-4) fit536 (by decide)) (by decide)))) (by decide))

theorem branch162 : C4 5 4 1 (-1) :=
  join4 5 4 1 (-1) (-3) (-1) (by decide) (prepend (join5 5 4 1 (-1) (-3) (-3) (-3) (by decide) (last (join6 5 4 1 (-1) (-3) (-3) (-3) fit537 (by decide)) (by decide))) (prepend (join5 5 4 1 (-1) (-2) (-3) (-2) (by decide) (prepend (join6 5 4 1 (-1) (-2) (-3) (-4) fit538 (by decide)) (last (join6 5 4 1 (-1) (-2) (-2) (-5) fit539 (by decide)) (by decide)))) (last (join5 5 4 1 (-1) (-1) (-4) (-3) (by decide) (prepend (join6 5 4 1 (-1) (-1) (-4) (-4) fit540 (by decide)) (last (join6 5 4 1 (-1) (-1) (-3) (-5) fit541 (by decide)) (by decide)))) (by decide))))

theorem branch163 : C4 5 4 1 0 :=
  join4 5 4 1 0 (-3) (-1) (by decide) (prepend (join5 5 4 1 0 (-3) (-3) (-3) (by decide) (last (join6 5 4 1 0 (-3) (-3) (-4) fit542 (by decide)) (by decide))) (prepend (join5 5 4 1 0 (-2) (-4) (-3) (by decide) (prepend (join6 5 4 1 0 (-2) (-4) (-4) fit543 (by decide)) (last (join6 5 4 1 0 (-2) (-3) (-5) fit544 (by decide)) (by decide)))) (last (join5 5 4 1 0 (-1) (-4) (-4) (by decide) (last (join6 5 4 1 0 (-1) (-4) (-5) fit545 (by decide)) (by decide))) (by decide))))

theorem branch164 : C4 5 4 1 1 :=
  join4 5 4 1 1 (-3) (-2) (by decide) (prepend (join5 5 4 1 1 (-3) (-4) (-3) (by decide) (prepend (join6 5 4 1 1 (-3) (-4) (-4) fit546 (by decide)) (last (join6 5 4 1 1 (-3) (-3) (-5) fit547 (by decide)) (by decide)))) (last (join5 5 4 1 1 (-2) (-4) (-4) (by decide) (last (join6 5 4 1 1 (-2) (-4) (-5) fit548 (by decide)) (by decide))) (by decide)))

theorem branch165 : C4 5 4 2 (-2) :=
  join4 5 4 2 (-2) (-3) (-2) (by decide) (prepend (join5 5 4 2 (-2) (-3) (-3) (-3) (by decide) (last (join6 5 4 2 (-2) (-3) (-3) (-3) fit549 (by decide)) (by decide))) (last (join5 5 4 2 (-2) (-2) (-3) (-2) (by decide) (prepend (join6 5 4 2 (-2) (-2) (-3) (-4) fit550 (by decide)) (last (join6 5 4 2 (-2) (-2) (-2) (-5) fit551 (by decide)) (by decide)))) (by decide)))

theorem branch166 : C4 5 4 2 (-1) :=
  join4 5 4 2 (-1) (-3) (-1) (by decide) (prepend (join5 5 4 2 (-1) (-3) (-3) (-3) (by decide) (last (join6 5 4 2 (-1) (-3) (-3) (-4) fit552 (by decide)) (by decide))) (prepend (join5 5 4 2 (-1) (-2) (-4) (-3) (by decide) (prepend (join6 5 4 2 (-1) (-2) (-4) (-4) fit553 (by decide)) (last (join6 5 4 2 (-1) (-2) (-3) (-5) fit554 (by decide)) (by decide)))) (last (join5 5 4 2 (-1) (-1) (-4) (-4) (by decide) (last (join6 5 4 2 (-1) (-1) (-4) (-5) fit555 (by decide)) (by decide))) (by decide))))

theorem branch167 : C4 5 4 2 0 :=
  join4 5 4 2 0 (-3) (-2) (by decide) (prepend (join5 5 4 2 0 (-3) (-4) (-3) (by decide) (prepend (join6 5 4 2 0 (-3) (-4) (-4) fit556 (by decide)) (last (join6 5 4 2 0 (-3) (-3) (-5) fit557 (by decide)) (by decide)))) (last (join5 5 4 2 0 (-2) (-4) (-4) (by decide) (last (join6 5 4 2 0 (-2) (-4) (-5) fit558 (by decide)) (by decide))) (by decide)))

theorem branch168 : C2 5 4 :=
  join2 5 4 (-1) 2 (by decide) (prepend (join3 5 4 (-1) (-2) (-1) (by decide) (prepend branch156 (last branch157 (by decide)))) (prepend (join3 5 4 0 (-2) 0 (by decide) (prepend branch158 (prepend branch159 (last branch160 (by decide))))) (prepend (join3 5 4 1 (-2) 1 (by decide) (prepend branch161 (prepend branch162 (prepend branch163 (last branch164 (by decide)))))) (last (join3 5 4 2 (-2) 0 (by decide) (prepend branch165 (prepend branch166 (last branch167 (by decide))))) (by decide)))))

theorem zero : C0  :=
  join0  0 5 (by decide) (prepend (join1 0 0 0 (by decide) (last branch1 (by decide))) (prepend (join1 1 0 1 (by decide) (prepend branch3 (last branch7 (by decide)))) (prepend (join1 2 0 2 (by decide) (prepend branch9 (prepend branch14 (last branch24 (by decide))))) (prepend (join1 3 0 3 (by decide) (prepend branch26 (prepend branch32 (prepend branch43 (last branch60 (by decide)))))) (prepend (join1 4 0 4 (by decide) (prepend branch63 (prepend branch70 (prepend branch82 (prepend branch99 (last branch115 (by decide))))))) (last (join1 5 0 4 (by decide) (prepend branch119 (prepend branch126 (prepend branch139 (prepend branch155 (last branch168 (by decide))))))) (by decide)))))))

#print axioms zero
end Seven
