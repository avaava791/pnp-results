import DualTest

/- Kernel reduction in bounded chunks. Each of 63 lanes checks one
   possible pair of cofactors of the decoder. No external checker. -/
namespace DualBatch
open List DualTest MaskSets
set_option maxHeartbeats 6000000
set_option maxRecDepth 12000
set_option Elab.async false

private theorem right {xs ys : List Nat} {ts : List (List Nat)}
    (a : test xs ys = true) (b : test xs ts.flatten = true) :
    test xs (ys :: ts).flatten = true := by
  simp only [test,all_eq_true] at *
  intro x hx y hy
  rcases mem_append.mp (show y ∈ ys ++ ts.flatten from hy) with v|v
  · exact a x hx y v
  · exact b x hx y v

private theorem left {xs ys : List Nat} {ts : List (List Nat)}
    (a : test xs ys = true) (b : test ts.flatten ys = true) :
    test (xs :: ts).flatten ys = true := by
  simp only [test,all_eq_true] at *
  intro x hx
  rcases mem_append.mp (show x ∈ xs ++ ts.flatten from hx) with v|v
  · exact a x v
  · exact b x v

private theorem nil_right (xs : List Nat) : test xs ([] : List (List Nat)).flatten = true := by
  simp [test]

private theorem nil_left (ys : List Nat) : test ([] : List (List Nat)).flatten ys = true := by
  simp [test]

def small0 : List Nat := [0,43690,52428,61680,65280]
def small1 : List Nat := [11141290,13369548,15728880,16711680,16776960]
def small2 : List Nat := [168430090,202116108,251662080,252641280,252702960]
def small3 : List Nat := [267390960,572662306,808464432,855651072,858980352]
def small4 : List Nat := [859032780,869020620,1010580540,1145324612,1347440720]
def small5 : List Nat := [1426085120,1431633920,1431677610,1437226410,1515870810]
def small6 : List Nat := [1717986918,2290649224,2694881440,2852170240,2863267840]
def small7 : List Nat := [2863311530,3233857728,3422604288,3435921408,3435973836]
def small8 : List Nat := [4008636142,4026593280,4042260480,4042322160,4210752250]
def small9 : List Nat := [4244438268,4278190080,4278255360,4289396650,4291624908]
def small10 : List Nat := [4293984240,4294901760,4294945450,4294954188,4294963440]
def small11 : List Nat := [4294967040]

private theorem c0 : test s0 g3_0 = true := by decide +kernel
private theorem c1 : test s0 g3_1 = true := by decide +kernel
private theorem c2 : test s0 g3_2 = true := by decide +kernel
private theorem c3 : test s0 g3_3 = true := by decide +kernel
private theorem c4 : test s0 g3_4 = true := by decide +kernel
private theorem c5 : test s0 g3_5 = true := by decide +kernel
private theorem c6 : test s0 g3_6 = true := by decide +kernel
private theorem c7 : test s0 g3_7 = true := by decide +kernel
private theorem c8 : test s0 g3_8 = true := by decide +kernel
private theorem c9 : test s0 g3_9 = true := by decide +kernel
private theorem c10 : test s0 g3_10 = true := by decide +kernel
private theorem c11 : test s0 g3_11 = true := by decide +kernel
private theorem c12 : test s0 g3_12 = true := by decide +kernel
private theorem c13 : test s0 g3_13 = true := by decide +kernel
private theorem c14 : test s0 g3_14 = true := by decide +kernel
private theorem c15 : test s0 g3_15 = true := by decide +kernel
private theorem c16 : test s0 g3_16 = true := by decide +kernel
private theorem c17 : test s0 g3_17 = true := by decide +kernel
private theorem c18 : test s0 g3_18 = true := by decide +kernel
private theorem c19 : test s0 g3_19 = true := by decide +kernel
private theorem c20 : test s0 g3_20 = true := by decide +kernel
private theorem c21 : test s0 g3_21 = true := by decide +kernel
private theorem c22 : test s0 g3_22 = true := by decide +kernel
private theorem c23 : test s0 g3_23 = true := by decide +kernel
private theorem c24 : test s0 g3_24 = true := by decide +kernel
private theorem c25 : test s0 g3_25 = true := by decide +kernel
private theorem c26 : test s0 g3_26 = true := by decide +kernel
private theorem c27 : test s0 g3_27 = true := by decide +kernel
private theorem c28 : test s0 g3_28 = true := by decide +kernel
private theorem c29 : test s0 g3_29 = true := by decide +kernel
private theorem c30 : test s0 g3_30 = true := by decide +kernel
private theorem c31 : test s0 g3_31 = true := by decide +kernel
private theorem c32 : test s0 g3_32 = true := by decide +kernel
private theorem c33 : test s0 g3_33 = true := by decide +kernel
private theorem c34 : test s0 g3_34 = true := by decide +kernel
private theorem c35 : test s0 g3_35 = true := by decide +kernel
private theorem c36 : test s0 g3_36 = true := by decide +kernel
private theorem c37 : test s0 g3_37 = true := by decide +kernel
private theorem c38 : test s0 g3_38 = true := by decide +kernel
private theorem c39 : test s0 g3_39 = true := by decide +kernel
private theorem c40 : test s0 g3_40 = true := by decide +kernel
private theorem c41 : test s0 g3_41 = true := by decide +kernel
private theorem c42 : test s0 g3_42 = true := by decide +kernel
private theorem c43 : test s0 g3_43 = true := by decide +kernel
private theorem c44 : test s0 g3_44 = true := by decide +kernel
private theorem c45 : test s0 g3_45 = true := by decide +kernel
private theorem c46 : test s0 g3_46 = true := by decide +kernel
private theorem c47 : test s0 g3_47 = true := by decide +kernel
private theorem c48 : test s0 g3_48 = true := by decide +kernel
private theorem c49 : test s0 g3_49 = true := by decide +kernel
private theorem c50 : test s0 g3_50 = true := by decide +kernel
private theorem c51 : test s0 g3_51 = true := by decide +kernel
private theorem b0_0 : test small0 g2_0 = true := by decide +kernel
private theorem b0_1 : test small0 g2_1 = true := by decide +kernel
private theorem b0_2 : test small0 g2_2 = true := by decide +kernel
private theorem b0_3 : test small0 g2_3 = true := by decide +kernel
private theorem b0_4 : test small0 g2_4 = true := by decide +kernel
private theorem b0_5 : test small0 g2_5 = true := by decide +kernel
private theorem b1_0 : test small1 g2_0 = true := by decide +kernel
private theorem b1_1 : test small1 g2_1 = true := by decide +kernel
private theorem b1_2 : test small1 g2_2 = true := by decide +kernel
private theorem b1_3 : test small1 g2_3 = true := by decide +kernel
private theorem b1_4 : test small1 g2_4 = true := by decide +kernel
private theorem b1_5 : test small1 g2_5 = true := by decide +kernel
private theorem b2_0 : test small2 g2_0 = true := by decide +kernel
private theorem b2_1 : test small2 g2_1 = true := by decide +kernel
private theorem b2_2 : test small2 g2_2 = true := by decide +kernel
private theorem b2_3 : test small2 g2_3 = true := by decide +kernel
private theorem b2_4 : test small2 g2_4 = true := by decide +kernel
private theorem b2_5 : test small2 g2_5 = true := by decide +kernel
private theorem b3_0 : test small3 g2_0 = true := by decide +kernel
private theorem b3_1 : test small3 g2_1 = true := by decide +kernel
private theorem b3_2 : test small3 g2_2 = true := by decide +kernel
private theorem b3_3 : test small3 g2_3 = true := by decide +kernel
private theorem b3_4 : test small3 g2_4 = true := by decide +kernel
private theorem b3_5 : test small3 g2_5 = true := by decide +kernel
private theorem b4_0 : test small4 g2_0 = true := by decide +kernel
private theorem b4_1 : test small4 g2_1 = true := by decide +kernel
private theorem b4_2 : test small4 g2_2 = true := by decide +kernel
private theorem b4_3 : test small4 g2_3 = true := by decide +kernel
private theorem b4_4 : test small4 g2_4 = true := by decide +kernel
private theorem b4_5 : test small4 g2_5 = true := by decide +kernel
private theorem b5_0 : test small5 g2_0 = true := by decide +kernel
private theorem b5_1 : test small5 g2_1 = true := by decide +kernel
private theorem b5_2 : test small5 g2_2 = true := by decide +kernel
private theorem b5_3 : test small5 g2_3 = true := by decide +kernel
private theorem b5_4 : test small5 g2_4 = true := by decide +kernel
private theorem b5_5 : test small5 g2_5 = true := by decide +kernel
private theorem b6_0 : test small6 g2_0 = true := by decide +kernel
private theorem b6_1 : test small6 g2_1 = true := by decide +kernel
private theorem b6_2 : test small6 g2_2 = true := by decide +kernel
private theorem b6_3 : test small6 g2_3 = true := by decide +kernel
private theorem b6_4 : test small6 g2_4 = true := by decide +kernel
private theorem b6_5 : test small6 g2_5 = true := by decide +kernel
private theorem b7_0 : test small7 g2_0 = true := by decide +kernel
private theorem b7_1 : test small7 g2_1 = true := by decide +kernel
private theorem b7_2 : test small7 g2_2 = true := by decide +kernel
private theorem b7_3 : test small7 g2_3 = true := by decide +kernel
private theorem b7_4 : test small7 g2_4 = true := by decide +kernel
private theorem b7_5 : test small7 g2_5 = true := by decide +kernel
private theorem b8_0 : test small8 g2_0 = true := by decide +kernel
private theorem b8_1 : test small8 g2_1 = true := by decide +kernel
private theorem b8_2 : test small8 g2_2 = true := by decide +kernel
private theorem b8_3 : test small8 g2_3 = true := by decide +kernel
private theorem b8_4 : test small8 g2_4 = true := by decide +kernel
private theorem b8_5 : test small8 g2_5 = true := by decide +kernel
private theorem b9_0 : test small9 g2_0 = true := by decide +kernel
private theorem b9_1 : test small9 g2_1 = true := by decide +kernel
private theorem b9_2 : test small9 g2_2 = true := by decide +kernel
private theorem b9_3 : test small9 g2_3 = true := by decide +kernel
private theorem b9_4 : test small9 g2_4 = true := by decide +kernel
private theorem b9_5 : test small9 g2_5 = true := by decide +kernel
private theorem b10_0 : test small10 g2_0 = true := by decide +kernel
private theorem b10_1 : test small10 g2_1 = true := by decide +kernel
private theorem b10_2 : test small10 g2_2 = true := by decide +kernel
private theorem b10_3 : test small10 g2_3 = true := by decide +kernel
private theorem b10_4 : test small10 g2_4 = true := by decide +kernel
private theorem b10_5 : test small10 g2_5 = true := by decide +kernel
private theorem b11_0 : test small11 g2_0 = true := by decide +kernel
private theorem b11_1 : test small11 g2_1 = true := by decide +kernel
private theorem b11_2 : test small11 g2_2 = true := by decide +kernel
private theorem b11_3 : test small11 g2_3 = true := by decide +kernel
private theorem b11_4 : test small11 g2_4 = true := by decide +kernel
private theorem b11_5 : test small11 g2_5 = true := by decide +kernel

theorem first : test s0 s3 = true :=
  (right c0 (right c1 (right c2 (right c3 (right c4 (right c5 (right c6 (right c7 (right c8 (right c9 (right c10 (right c11 (right c12 (right c13 (right c14 (right c15 (right c16 (right c17 (right c18 (right c19 (right c20 (right c21 (right c22 (right c23 (right c24 (right c25 (right c26 (right c27 (right c28 (right c29 (right c30 (right c31 (right c32 (right c33 (right c34 (right c35 (right c36 (right c37 (right c38 (right c39 (right c40 (right c41 (right c42 (right c43 (right c44 (right c45 (right c46 (right c47 (right c48 (right c49 (right c50 (right c51 (nil_right s0)))))))))))))))))))))))))))))))))))))))))))))))))))))
private theorem sm0 : test small0 s2 = true :=
  (right b0_0 (right b0_1 (right b0_2 (right b0_3 (right b0_4 (right b0_5 (nil_right small0)))))))
private theorem sm1 : test small1 s2 = true :=
  (right b1_0 (right b1_1 (right b1_2 (right b1_3 (right b1_4 (right b1_5 (nil_right small1)))))))
private theorem sm2 : test small2 s2 = true :=
  (right b2_0 (right b2_1 (right b2_2 (right b2_3 (right b2_4 (right b2_5 (nil_right small2)))))))
private theorem sm3 : test small3 s2 = true :=
  (right b3_0 (right b3_1 (right b3_2 (right b3_3 (right b3_4 (right b3_5 (nil_right small3)))))))
private theorem sm4 : test small4 s2 = true :=
  (right b4_0 (right b4_1 (right b4_2 (right b4_3 (right b4_4 (right b4_5 (nil_right small4)))))))
private theorem sm5 : test small5 s2 = true :=
  (right b5_0 (right b5_1 (right b5_2 (right b5_3 (right b5_4 (right b5_5 (nil_right small5)))))))
private theorem sm6 : test small6 s2 = true :=
  (right b6_0 (right b6_1 (right b6_2 (right b6_3 (right b6_4 (right b6_5 (nil_right small6)))))))
private theorem sm7 : test small7 s2 = true :=
  (right b7_0 (right b7_1 (right b7_2 (right b7_3 (right b7_4 (right b7_5 (nil_right small7)))))))
private theorem sm8 : test small8 s2 = true :=
  (right b8_0 (right b8_1 (right b8_2 (right b8_3 (right b8_4 (right b8_5 (nil_right small8)))))))
private theorem sm9 : test small9 s2 = true :=
  (right b9_0 (right b9_1 (right b9_2 (right b9_3 (right b9_4 (right b9_5 (nil_right small9)))))))
private theorem sm10 : test small10 s2 = true :=
  (right b10_0 (right b10_1 (right b10_2 (right b10_3 (right b10_4 (right b10_5 (nil_right small10)))))))
private theorem sm11 : test small11 s2 = true :=
  (right b11_0 (right b11_1 (right b11_2 (right b11_3 (right b11_4 (right b11_5 (nil_right small11)))))))

def parts := [small0,small1,small2,small3,small4,small5,small6,small7,small8,small9,small10,small11]

theorem second : test s1 s2 = true := by
  have e : s1 = parts.flatten := by decide +kernel
  rw [e]
  exact (left sm0 (left sm1 (left sm2 (left sm3 (left sm4 (left sm5 (left sm6 (left sm7 (left sm8 (left sm9 (left sm10 (left sm11 (nil_left s2)))))))))))))

theorem no42 : ¬ Ports.One 5 FiveBridge.q 2 4 := by
  intro w
  obtain ⟨u,h,d⟩ := FiveBridge.bridge w
  apply DualTest.impossible _ d
  rcases MaskShapes.four h with l|l
  · exact tested first (monotone_comb id cover3 l)
  · exact tested second (monotone_comb cover1 cover2 l)

end DualBatch
