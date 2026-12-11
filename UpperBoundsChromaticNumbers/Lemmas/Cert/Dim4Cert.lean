module

public import UpperBoundsChromaticNumbers.Defs
public import UpperBoundsChromaticNumbers.Lemmas.LatticeBasic
public import UpperBoundsChromaticNumbers.Lemmas.PolytopeClosure
public import Mathlib

public section

/-!
# Dimension 4 Certificate (`χ(ℝ⁴, [1, 1.00411]) ≤ 43`, Theorem 3.1)

GENERATED FILE — do not edit by hand. Regenerate with:
`python3 tools/gen_certificates.py --write`
and check reproducibility with:
`python3 tools/gen_certificates.py --check`.
-/

namespace UpperBoundsChromaticNumbers

def d4_G_list : List (List Int) := [
  [200000, -100000, 74762, -87637],
  [-100000, 200000, 12875, 74762],
  [74762, 12875, 314088, -157044],
  [-87637, 74762, -157044, 314088]
]

def d4_B_list : List (List Int) := [
  [-2, -2, 3, 1],
  [-3, -3, 1, 1],
  [3, 0, -1, 0],
  [0, -1, -2, -2]
]

def d4_G : Matrix (Fin 4) (Fin 4) ℤ := !![
  200000, -100000, 74762, -87637;
  -100000, 200000, 12875, 74762;
  74762, 12875, 314088, -157044;
  -87637, 74762, -157044, 314088
]

def d4_B : Matrix (Fin 4) (Fin 4) ℤ := !![
  -2, -2, 3, 1;
  -3, -3, 1, 1;
  3, 0, -1, 0;
  0, -1, -2, -2
]

def d4_T : Matrix (Fin 4) (Fin 4) ℤ := !![
  1, 0, 0, 41;
  0, 1, 0, 14;
  0, 0, 1, 37;
  0, 0, 0, 43
]

def d4_P : Matrix (Fin 4) (Fin 4) ℤ := !![
  -2, -2, 3, 0;
  -3, -3, 1, 3;
  3, 0, -1, -2;
  0, -1, -2, 2
]

def d4_Pinv : Matrix (Fin 4) (Fin 4) ℤ := !![
  -17, 18, 7, -20;
  -6, 6, 2, -7;
  -15, 16, 6, -18;
  -18, 19, 7, -21
]

def d4_Q_chol_G : ℤ := 200000

def d4_d_G : Fin 4 → ℤ
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 3
  | ⟨2, _⟩ => 13465172327
  | ⟨3, _⟩ => 40395516981

def d4_U_G : Matrix (Fin 4) (Fin 4) ℤ := !![
  200000, -100000, 74762, -87637;
  0, 100000, 33504, 20629;
  0, 0, 2, -1;
  0, 0, 0, 1
]

def d4_Q_chol_sub : ℤ := 21377668886893785879448

def d4_d_sub : List Int := [10697006956761859, 277586, 144640013054928349, 22295291922138647554856661374]

def d4_U_sub : List (List Int) := [
  [1998472, 928544, -799999, -870691],
  [0, 308286641452, -115176159290, 109242856019],
  [0, 0, 416379, 184243],
  [0, 0, 0, 1]
]

set_option maxRecDepth 20000 in
def d4_facets : CertTree FacetEntry :=
  (CertTree.node 7
  (CertTree.node 3
    (CertTree.node 1 (CertTree.leaf ⟨[0, 0, 0, 1], [-87637, 74762, -157044, 314088], 314088⟩) (CertTree.node 1 (CertTree.leaf ⟨[0, 0, 1, 0], [74762, 12875, 314088, -157044], 314088⟩) (CertTree.leaf ⟨[0, 0, 1, 1], [-12875, 87637, 157044, 157044], 314088⟩)))
    (CertTree.node 2 (CertTree.node 1 (CertTree.leaf ⟨[0, 1, 0, 0], [-100000, 200000, 12875, 74762], 200000⟩) (CertTree.leaf ⟨[0, 1, 0, -1], [-12363, 125238, 169919, -239326], 364564⟩)) (CertTree.node 1 (CertTree.leaf ⟨[0, 1, -1, 0], [-174762, 187125, -301213, 231806], 488338⟩) (CertTree.leaf ⟨[0, 1, -1, -1], [-87125, 112363, -144169, -82282], 338814⟩))))
  (CertTree.node 4
    (CertTree.node 2 (CertTree.node 1 (CertTree.leaf ⟨[1, 0, 0, 0], [200000, -100000, 74762, -87637], 200000⟩) (CertTree.leaf ⟨[1, 0, 0, 1], [112363, -25238, -82282, 226451], 338814⟩)) (CertTree.node 1 (CertTree.leaf ⟨[1, 0, -1, 0], [125238, -112875, -239326, 69407], 364564⟩) (CertTree.leaf ⟨[1, 0, 1, 1], [187125, -12363, 231806, 69407], 488338⟩)))
    (CertTree.node 2 (CertTree.node 1 (CertTree.leaf ⟨[1, 1, 0, 0], [100000, 100000, 87637, -12875], 200000⟩) (CertTree.leaf ⟨[1, 1, 0, 1], [12363, 174762, -69407, 301213], 488338⟩)) (CertTree.node 1 (CertTree.leaf ⟨[1, 1, -1, 0], [25238, 87125, -226451, 144169], 338814⟩) (CertTree.leaf ⟨[1, 1, -1, -1], [112875, 12363, -69407, -169919], 364564⟩)))))

set_option maxRecDepth 20000 in
def d4_verts : CertTree VertEntry :=
  (CertTree.node 30
  (CertTree.node 15
    (CertTree.node 7
      (CertTree.node 3
        (CertTree.node 1 (CertTree.leaf ⟨[-37491421259, -16598015125, 14416900000, -8228200000], 40395516981, [15, 17, 23, 27], [8, 2, 4, 10]⟩) (CertTree.node 1 (CertTree.leaf ⟨[-36432040509, -22749582009, 22645100000, 8228200000], 40395516981, [15, 23, 27, 29], [20, 6, 18, 0]⟩) (CertTree.leaf ⟨[-12144013503, -4560819500, 5287857875, -2634420250], 13465172327, [15, 17, 19, 27], [46, 6, 0, 26]⟩)))
        (CertTree.node 2 (CertTree.node 1 (CertTree.leaf ⟨[-35372659759, -19834025384, 24091773625, 8553139250], 40395516981, [15, 19, 27, 29], [36, 2, 14, 4]⟩) (CertTree.leaf ⟨[-8904352827, -7583194003, 2634420250, -5542894202], 13465172327, [17, 23, 25, 27], [22, 16, 0, 34]⟩)) (CertTree.node 1 (CertTree.leaf ⟨[-26713058481, -3963476472, -14416900000, -22645100000], 40395516981, [15, 17, 21, 23], [12, 44, 0, 24]⟩) (CertTree.leaf ⟨[-24856882606, -5022857222, -15538634375, -24091773625], 40395516981, [5, 17, 21, 23], [10, 54, 34, 30]⟩))))
      (CertTree.node 4
        (CertTree.node 2 (CertTree.node 1 (CertTree.leaf ⟨[-24856882606, -5022857222, 24856882606, 16303743356], 40395516981, [4, 15, 19, 29], [6, 36, 58, 32]⟩) (CertTree.leaf ⟨[-23797501856, -20893406134, 8228200000, -17750416981], 40395516981, [1, 17, 25, 27], [8, 38, 56, 48]⟩)) (CertTree.node 1 (CertTree.leaf ⟨[-23797501856, -20893406134, 8228200000, 22645100000], 40395516981, [0, 15, 23, 29], [2, 40, 58, 50]⟩) (CertTree.leaf ⟨[-7583194003, -12144013503, 7922278125, 5287857875], 13465172327, [13, 23, 27, 29], [2, 62, 66, 28]⟩)))
        (CertTree.node 2 (CertTree.node 1 (CertTree.leaf ⟨[-22749582009, -26713058481, 8228200000, -14416900000], 40395516981, [7, 23, 25, 27], [8, 38, 28, 60]⟩) (CertTree.leaf ⟨[-7583194003, 1321158824, -5542894202, -8177314452], 13465172327, [12, 15, 17, 21], [10, 30, 68, 64]⟩)) (CertTree.node 1 (CertTree.leaf ⟨[-22749582009, 13682458500, 8228200000, -14416900000], 40395516981, [6, 15, 17, 19], [4, 42, 32, 64]⟩) (CertTree.leaf ⟨[-20893406134, -37491421259, 22645100000, 14416900000], 40395516981, [7, 13, 23, 27], [20, 22, 96, 72]⟩)))))
    (CertTree.node 7
      (CertTree.node 3
        (CertTree.node 1 (CertTree.leaf ⟨[-20893406134, 2904095722, -17750416981, -25978616981], 40395516981, [5, 12, 17, 21], [24, 12, 80, 104]⟩) (CertTree.node 1 (CertTree.leaf ⟨[-20893406134, 2904095722, 22645100000, 14416900000], 40395516981, [4, 6, 15, 19], [26, 14, 108, 84]⟩) (CertTree.leaf ⟨[-20561491597, -15538634375, -8553139250, -24856882606], 40395516981, [5, 17, 23, 25], [8, 60, 48, 12]⟩)))
        (CertTree.node 2 (CertTree.node 1 (CertTree.leaf ⟨[-20561491597, -15538634375, 31842377731, 15538634375], 40395516981, [4, 19, 27, 29], [6, 62, 14, 52]⟩) (CertTree.leaf ⟨[-19834025384, -24856882606, 8553139250, -15538634375], 40395516981, [1, 7, 25, 27], [22, 16, 88, 74]⟩)) (CertTree.node 1 (CertTree.leaf ⟨[-19834025384, -24856882606, 8553139250, 24856882606], 40395516981, [0, 9, 23, 29], [66, 18, 90, 76]⟩) (CertTree.leaf ⟨[-19834025384, 15538634375, 8553139250, -15538634375], 40395516981, [6, 8, 17, 19], [70, 26, 94, 86]⟩))))
      (CertTree.node 4
        (CertTree.node 2 (CertTree.node 1 (CertTree.leaf ⟨[-19502110847, -2904095722, -22645100000, -14416900000], 40395516981, [3, 15, 21, 23], [10, 54, 50, 68]⟩) (CertTree.leaf ⟨[-19502110847, -2904095722, 17750416981, -14416900000], 40395516981, [2, 17, 19, 27], [4, 52, 56, 70]⟩)) (CertTree.node 1 (CertTree.leaf ⟨[-17645934972, -13682458500, -8228200000, -25978616981], 40395516981, [1, 5, 17, 25], [34, 16, 74, 104]⟩) (CertTree.leaf ⟨[-17645934972, -13682458500, -8228200000, 14416900000], 40395516981, [0, 3, 15, 23], [44, 18, 76, 106]⟩)))
        (CertTree.node 2 (CertTree.node 1 (CertTree.leaf ⟨[-17645934972, -13682458500, 32167316981, 14416900000], 40395516981, [2, 4, 19, 27], [36, 46, 78, 108]⟩) (CertTree.leaf ⟨[-5881978324, -1321158824, -7922278125, -5287857875], 13465172327, [3, 5, 21, 23], [12, 44, 98, 80]⟩)) (CertTree.node 1 (CertTree.leaf ⟨[-5881978324, -1321158824, 5542894202, -5287857875], 13465172327, [1, 2, 17, 27], [46, 16, 100, 82]⟩) (CertTree.leaf ⟨[-5881978324, -1321158824, 5542894202, 8177314452], 13465172327, [0, 4, 15, 29], [14, 18, 102, 84]⟩))))))
  (CertTree.node 15
    (CertTree.node 7
      (CertTree.node 3
        (CertTree.node 1 (CertTree.leaf ⟨[-16598015125, -19502110847, -8228200000, -22645100000], 40395516981, [5, 7, 23, 25], [22, 34, 74, 98]⟩) (CertTree.node 1 (CertTree.leaf ⟨[-16598015125, -19502110847, 32167316981, 17750416981], 40395516981, [4, 13, 27, 29], [20, 36, 102, 78]⟩) (CertTree.leaf ⟨[-16598015125, 20893406134, -8228200000, -22645100000], 40395516981, [6, 12, 15, 17], [24, 26, 86, 110]⟩)))
        (CertTree.node 2 (CertTree.node 1 (CertTree.leaf ⟨[-15538634375, -35372659759, 15538634375, 24091773625], 40395516981, [9, 13, 23, 29], [20, 40, 90, 72]⟩) (CertTree.leaf ⟨[-15538634375, 5022857222, -24856882606, -16303743356], 40395516981, [3, 12, 15, 21], [24, 44, 80, 92]⟩)) (CertTree.node 1 (CertTree.leaf ⟨[-15538634375, 5022857222, 15538634375, -16303743356], 40395516981, [2, 8, 17, 19], [42, 46, 94, 82]⟩) (CertTree.leaf ⟨[-13682458500, -36432040509, 14416900000, 22645100000], 40395516981, [7, 9, 13, 23], [66, 28, 112, 87]⟩))))
      (CertTree.node 4
        (CertTree.node 2 (CertTree.node 1 (CertTree.leaf ⟨[-4560819500, -5881978324, -2634420250, -7922278125], 13465172327, [1, 5, 7, 25], [60, 38, 48, 85]⟩) (CertTree.leaf ⟨[-4560819500, -5881978324, -2634420250, 5542894202], 13465172327, [0, 3, 9, 23], [112, 40, 50, 83]⟩)) (CertTree.node 1 (CertTree.leaf ⟨[-4560819500, -5881978324, 10830752077, 5542894202], 13465172327, [2, 4, 13, 27], [62, 114, 52, 81]⟩) (CertTree.leaf ⟨[-13682458500, 3963476472, -25978616981, -17750416981], 40395516981, [3, 5, 12, 21], [30, 68, 54, 79]⟩)))
        (CertTree.node 2 (CertTree.node 1 (CertTree.leaf ⟨[-13682458500, 3963476472, 14416900000, -17750416981], 40395516981, [1, 2, 8, 17], [70, 116, 56, 77]⟩) (CertTree.leaf ⟨[-13682458500, 3963476472, 14416900000, 22645100000], 40395516981, [0, 4, 6, 15], [32, 118, 58, 75]⟩)) (CertTree.node 1 (CertTree.leaf ⟨[-4560819500, 7583194003, -2634420250, -7922278125], 13465172327, [6, 8, 12, 17], [116, 64, 42, 73]⟩) (CertTree.leaf ⟨[-5022857222, -20561491597, 16303743356, -8553139250], 40395516981, [1, 7, 11, 27], [96, 100, 38, 119]⟩)))))
    (CertTree.node 7
      (CertTree.node 3
        (CertTree.node 1 (CertTree.leaf ⟨[-5022857222, -20561491597, 16303743356, 31842377731], 40395516981, [0, 9, 13, 29], [66, 102, 40, 117]⟩) (CertTree.node 1 (CertTree.leaf ⟨[-5022857222, 19834025384, -24091773625, -8553139250], 40395516981, [3, 10, 12, 15], [110, 68, 106, 115]⟩) (CertTree.leaf ⟨[-5022857222, 19834025384, 16303743356, -8553139250], 40395516981, [2, 6, 8, 19], [42, 70, 108, 113]⟩)))
        (CertTree.node 2 (CertTree.node 1 (CertTree.leaf ⟨[-1321158824, -8904352827, 8177314452, 2634420250], 13465172327, [7, 11, 13, 27], [114, 28, 88, 111]⟩) (CertTree.leaf ⟨[-3963476472, -17645934972, -22645100000, -8228200000], 40395516981, [3, 5, 7, 23], [60, 112, 54, 109]⟩)) (CertTree.node 1 (CertTree.leaf ⟨[-3963476472, -17645934972, 17750416981, -8228200000], 40395516981, [1, 2, 11, 27], [114, 88, 56, 107]⟩) (CertTree.leaf ⟨[-3963476472, -17645934972, 17750416981, 32167316981], 40395516981, [0, 4, 13, 29], [62, 90, 58, 105]⟩))))
      (CertTree.node 4
        (CertTree.node 2 (CertTree.node 1 (CertTree.leaf ⟨[-1321158824, 4560819500, -5287857875, -10830752077], 13465172327, [1, 5, 12, 17], [30, 116, 48, 103]⟩) (CertTree.leaf ⟨[-1321158824, 4560819500, -5287857875, 2634420250], 13465172327, [0, 3, 10, 15], [92, 118, 50, 101]⟩)) (CertTree.node 1 (CertTree.leaf ⟨[-1321158824, 4560819500, 8177314452, 2634420250], 13465172327, [2, 4, 6, 19], [32, 94, 52, 99]⟩) (CertTree.leaf ⟨[-3963476472, 22749582009, -22645100000, -8228200000], 40395516981, [6, 10, 12, 15], [92, 64, 118, 97]⟩)))
        (CertTree.node 2 (CertTree.node 1 (CertTree.leaf ⟨[-2904095722, -23797501856, -14416900000, 8228200000], 40395516981, [3, 7, 9, 23], [72, 76, 98, 95]⟩) (CertTree.leaf ⟨[-2904095722, -23797501856, 25978616981, 8228200000], 40395516981, [2, 11, 13, 27], [96, 78, 100, 93]⟩)) (CertTree.node 1 (CertTree.leaf ⟨[-2904095722, 16598015125, -14416900000, -32167316981], 40395516981, [1, 8, 12, 17], [86, 104, 82, 91]⟩) (CertTree.leaf ⟨[-2904095722, 16598015125, -14416900000, 8228200000], 40395516981, [0, 6, 10, 15], [110, 106, 84, 89]⟩)))))))

set_option maxRecDepth 20000 in
def d4_kkts : CertTree KKTEntry :=
  (CertTree.node 6
  (CertTree.node 3
    (CertTree.node 1 (CertTree.leaf ⟨[[0, 0, -1, -1], [0, -1, 0, 0]], [64984512462, 19845486287]⟩) (CertTree.node 1 (CertTree.leaf ⟨[[1, 1, 0, 0], [1, 0, 0, 1], [1, 0, 1, 1]], [5491805039151521, 4052817073457125, 1949532793566142]⟩) (CertTree.leaf ⟨[[1, 0, 0, 0], [1, 0, -1, 0]], [21800238236, 2340760839]⟩)))
    (CertTree.node 1 (CertTree.leaf ⟨[[-1, -1, 0, 0], [-1, -1, 1, 1]], [21800238236, 2340760839]⟩) (CertTree.node 1 (CertTree.leaf ⟨[[0, -1, 1, 1], [0, 0, 0, 1]], [14840068175, 2638495753]⟩) (CertTree.leaf ⟨[[0, -1, 0, 0], [0, -1, 0, 1]], [21800238236, 2340760839]⟩))))
  (CertTree.node 3
    (CertTree.node 1 (CertTree.leaf ⟨[[-1, 0, 0, -1], [0, 0, 1, 0]], [14840068175, 2638495753]⟩) (CertTree.node 1 (CertTree.leaf ⟨[[0, 0, 1, 0], [1, 1, 0, 0]], [64984512462, 19845486287]⟩) (CertTree.leaf ⟨[[0, 0, 0, -1], [1, 0, 0, 0]], [64984512462, 19845486287]⟩)))
    (CertTree.node 1 (CertTree.leaf ⟨[[-1, -1, 1, 0], [0, 0, 1, 1]], [14840068175, 2638495753]⟩) (CertTree.node 1 (CertTree.leaf ⟨[[0, -1, 0, 0], [-1, -1, 1, 0], [-1, -1, 0, -1]], [5491805039151521, 4052817073457125, 1949532793566142]⟩) (CertTree.leaf ⟨[[1, 0, 0, 0], [0, -1, 1, 1], [0, -1, 1, 0]], [5491805039151521, 4052817073457125, 1949532793566142]⟩)))))

set_option maxRecDepth 20000 in
def d4_fpTree : FPTree :=
  (FPTree.branch (-1) 1 [
    ((-1), (FPTree.branch 0 1 [
      (0, (FPTree.branch 0 1 [
        (0, (FPTree.branch (-1) 0 [
          ((-1), (FPTree.leaf 10 true)),
          (0, (FPTree.leaf 0 true))
        ])),
        (1, (FPTree.branch (-1) (-1) [
          ((-1), (FPTree.leaf 8 true))
        ]))
      ])),
      (1, (FPTree.branch 0 1 [
        (0, (FPTree.branch 0 0 [
          (0, (FPTree.leaf 1 false))
        ])),
        (1, (FPTree.branch (-1) 0 [
          ((-1), (FPTree.leaf 6 true)),
          (0, (FPTree.leaf 4 false))
        ]))
      ]))
    ])),
    (0, (FPTree.branch (-1) 1 [
      ((-1), (FPTree.branch (-1) 0 [
        ((-1), (FPTree.branch 0 0 [
          (0, (FPTree.leaf 5 true))
        ])),
        (0, (FPTree.branch (-1) 0 [
          ((-1), (FPTree.leaf 11 true)),
          (0, (FPTree.leaf 2 true))
        ]))
      ])),
      (0, (FPTree.branch (-1) 1 [
        ((-1), (FPTree.branch 0 1 [
          (0, (FPTree.leaf 3 true)),
          (1, (FPTree.leaf 7 false))
        ])),
        (0, (FPTree.branch (-1) 1 [
          ((-1), (FPTree.leaf 9 true)),
          (0, FPTree.zero),
          (1, (FPTree.leaf 9 false))
        ])),
        (1, (FPTree.branch (-1) 0 [
          ((-1), (FPTree.leaf 7 true)),
          (0, (FPTree.leaf 3 false))
        ]))
      ])),
      (1, (FPTree.branch 0 1 [
        (0, (FPTree.branch 0 1 [
          (0, (FPTree.leaf 2 false)),
          (1, (FPTree.leaf 11 false))
        ])),
        (1, (FPTree.branch 0 0 [
          (0, (FPTree.leaf 5 false))
        ]))
      ]))
    ])),
    (1, (FPTree.branch (-1) 0 [
      ((-1), (FPTree.branch (-1) 0 [
        ((-1), (FPTree.branch 0 1 [
          (0, (FPTree.leaf 4 true)),
          (1, (FPTree.leaf 6 false))
        ])),
        (0, (FPTree.branch 0 0 [
          (0, (FPTree.leaf 1 true))
        ]))
      ])),
      (0, (FPTree.branch (-1) 0 [
        ((-1), (FPTree.branch 1 1 [
          (1, (FPTree.leaf 8 false))
        ])),
        (0, (FPTree.branch 0 1 [
          (0, (FPTree.leaf 0 false)),
          (1, (FPTree.leaf 10 false))
        ]))
      ]))
    ]))
  ])

private theorem d4_hG_list :
    d4_G_list.length = 4 ∧
    (∀ i : Fin 4, (d4_G_list.getD i.1 []).length = 4) ∧
    (∀ p : Fin 4 × Fin 4, listGetInt (d4_G_list.getD p.1.1 []) p.2.1 = d4_G p.1 p.2) := by
  decide +kernel

private theorem d4_hB_list :
    d4_B_list.length = 4 ∧
    (∀ i : Fin 4, (d4_B_list.getD i.1 []).length = 4) ∧
    (∀ p : Fin 4 × Fin 4, listGetInt (d4_B_list.getD p.1.1 []) p.2.1 = d4_B p.1 p.2) := by
  decide +kernel

private theorem d4_hG_symm : ∀ p : Fin 4 × Fin 4, d4_G p.1 p.2 = d4_G p.2 p.1 := by
  decide +kernel

private theorem d4_hdG : ∀ k : Fin 4, 0 < d4_d_G k := by
  decide +kernel

private theorem d4_hUG_tri : ∀ p : Fin 4 × Fin 4, p.2 < p.1 → d4_U_G p.1 p.2 = 0 := by
  decide +kernel

private theorem d4_hUG_diag : ∀ k : Fin 4, 0 < d4_U_G k k := by
  decide +kernel

private theorem d4_hCholG : ∀ p : Fin 4 × Fin 4,
    d4_Q_chol_G * d4_G p.1 p.2 = ∑ k : Fin 4, d4_d_G k * d4_U_G k p.1 * d4_U_G k p.2 := by
  decide +kernel

private theorem d4_hCholSub : ∀ p : Fin 4 × Fin 4,
    d4_Q_chol_sub * (∑ a : Fin 4, ∑ b : Fin 4, d4_B p.1 a * d4_G a b * d4_B p.2 b) =
      ∑ k : Fin 4, listGetInt d4_d_sub k.1 *
        listGetInt (d4_U_sub.getD k.1 []) p.1.1 * listGetInt (d4_U_sub.getD k.1 []) p.2.1 := by
  decide +kernel

private theorem d4_hUsub_tri : ∀ p : Fin 4 × Fin 4,
    p.2 < p.1 → listGetInt (d4_U_sub.getD p.1.1 []) p.2.1 = 0 := by
  decide +kernel

private theorem d4_hUsub_len : ∀ k : Fin 4, (d4_U_sub.getD k.1 []).length = 4 := by
  decide +kernel

private theorem d4_hFacets :
    checkFacets 4 15 d4_G_list d4_facets = true := by
  decide +kernel

private theorem d4_hVerts :
    checkVerts 4 15 60 d4_G_list 1330431 10 d4_facets d4_verts = true := by
  decide +kernel

private theorem d4_hFP :
    checkFPTree 4 d4_G_list d4_B_list d4_d_sub d4_U_sub 45693698362291122628026127600 5365563 10 d4_kkts d4_fpTree = true := by
  decide +kernel

private theorem d4_hPT : d4_P * d4_T = d4_B := by
  ext i j
  revert i j
  have h : ∀ p : Fin 4 × Fin 4, (d4_P * d4_T) p.1 p.2 = d4_B p.1 p.2 := by decide +kernel
  exact fun i j => h (i, j)

private theorem d4_hPinvP : d4_Pinv * d4_P = 1 := by
  ext i j
  revert i j
  have h : ∀ p : Fin 4 × Fin 4, (d4_Pinv * d4_P) p.1 p.2 = (1 : Matrix (Fin 4) (Fin 4) ℤ) p.1 p.2 := by
    decide +kernel
  exact fun i j => h (i, j)

private theorem d4_hT_det : d4_T.det = 43 := by
  have htri : d4_T.BlockTriangular id := by
    intro i j hij
    revert i j hij
    have h : ∀ p : Fin 4 × Fin 4, p.2 < p.1 → d4_T p.1 p.2 = 0 := by decide +kernel
    exact fun i j hij => h (i, j) hij
  rw [Matrix.det_of_isUpperTriangular htri]
  decide +kernel

private theorem d4_hB_det_abs : d4_B.det.natAbs = 43 := by
  have hmul : d4_P.det * d4_T.det = d4_B.det := by
    rw [← Matrix.det_mul, d4_hPT]
  have hunit : d4_Pinv.det * d4_P.det = 1 := by
    rw [← Matrix.det_mul, d4_hPinvP, Matrix.det_one]
  have hp_abs : d4_P.det.natAbs = 1 := by
    have h1 := congr_arg Int.natAbs hunit
    rw [Int.natAbs_mul] at h1
    exact Nat.eq_one_of_mul_eq_one_left h1
  rw [← hmul, Int.natAbs_mul, hp_abs, one_mul, d4_hT_det]
  rfl

private theorem d4_hB_det : d4_B.det ≠ 0 := by
  have h := d4_hB_det_abs
  intro h0
  rw [h0] at h
  norm_num at h

/-! ### Tamper Tests (`docs/COMPUTATIONAL-PROOFS.md`) -/

set_option maxRecDepth 20000 in
def d4_facets_tampered : CertTree FacetEntry :=
  (CertTree.node 7
  (CertTree.node 3
    (CertTree.node 1 (CertTree.leaf ⟨[0, 0, 0, 1], [-87637, 74762, -157044, 314088], 314089⟩) (CertTree.node 1 (CertTree.leaf ⟨[0, 0, 1, 0], [74762, 12875, 314088, -157044], 314088⟩) (CertTree.leaf ⟨[0, 0, 1, 1], [-12875, 87637, 157044, 157044], 314088⟩)))
    (CertTree.node 2 (CertTree.node 1 (CertTree.leaf ⟨[0, 1, 0, 0], [-100000, 200000, 12875, 74762], 200000⟩) (CertTree.leaf ⟨[0, 1, 0, -1], [-12363, 125238, 169919, -239326], 364564⟩)) (CertTree.node 1 (CertTree.leaf ⟨[0, 1, -1, 0], [-174762, 187125, -301213, 231806], 488338⟩) (CertTree.leaf ⟨[0, 1, -1, -1], [-87125, 112363, -144169, -82282], 338814⟩))))
  (CertTree.node 4
    (CertTree.node 2 (CertTree.node 1 (CertTree.leaf ⟨[1, 0, 0, 0], [200000, -100000, 74762, -87637], 200000⟩) (CertTree.leaf ⟨[1, 0, 0, 1], [112363, -25238, -82282, 226451], 338814⟩)) (CertTree.node 1 (CertTree.leaf ⟨[1, 0, -1, 0], [125238, -112875, -239326, 69407], 364564⟩) (CertTree.leaf ⟨[1, 0, 1, 1], [187125, -12363, 231806, 69407], 488338⟩)))
    (CertTree.node 2 (CertTree.node 1 (CertTree.leaf ⟨[1, 1, 0, 0], [100000, 100000, 87637, -12875], 200000⟩) (CertTree.leaf ⟨[1, 1, 0, 1], [12363, 174762, -69407, 301213], 488338⟩)) (CertTree.node 1 (CertTree.leaf ⟨[1, 1, -1, 0], [25238, 87125, -226451, 144169], 338814⟩) (CertTree.leaf ⟨[1, 1, -1, -1], [112875, 12363, -69407, -169919], 364564⟩)))))

set_option maxRecDepth 20000 in
def d4_verts_tampered : CertTree VertEntry :=
  (CertTree.node 30
  (CertTree.node 15
    (CertTree.node 7
      (CertTree.node 3
        (CertTree.node 1 (CertTree.leaf ⟨[-37490421259, -16598015125, 14416900000, -8228200000], 40395516981, [15, 17, 23, 27], [8, 2, 4, 10]⟩) (CertTree.node 1 (CertTree.leaf ⟨[-36432040509, -22749582009, 22645100000, 8228200000], 40395516981, [15, 23, 27, 29], [20, 6, 18, 0]⟩) (CertTree.leaf ⟨[-12144013503, -4560819500, 5287857875, -2634420250], 13465172327, [15, 17, 19, 27], [46, 6, 0, 26]⟩)))
        (CertTree.node 2 (CertTree.node 1 (CertTree.leaf ⟨[-35372659759, -19834025384, 24091773625, 8553139250], 40395516981, [15, 19, 27, 29], [36, 2, 14, 4]⟩) (CertTree.leaf ⟨[-8904352827, -7583194003, 2634420250, -5542894202], 13465172327, [17, 23, 25, 27], [22, 16, 0, 34]⟩)) (CertTree.node 1 (CertTree.leaf ⟨[-26713058481, -3963476472, -14416900000, -22645100000], 40395516981, [15, 17, 21, 23], [12, 44, 0, 24]⟩) (CertTree.leaf ⟨[-24856882606, -5022857222, -15538634375, -24091773625], 40395516981, [5, 17, 21, 23], [10, 54, 34, 30]⟩))))
      (CertTree.node 4
        (CertTree.node 2 (CertTree.node 1 (CertTree.leaf ⟨[-24856882606, -5022857222, 24856882606, 16303743356], 40395516981, [4, 15, 19, 29], [6, 36, 58, 32]⟩) (CertTree.leaf ⟨[-23797501856, -20893406134, 8228200000, -17750416981], 40395516981, [1, 17, 25, 27], [8, 38, 56, 48]⟩)) (CertTree.node 1 (CertTree.leaf ⟨[-23797501856, -20893406134, 8228200000, 22645100000], 40395516981, [0, 15, 23, 29], [2, 40, 58, 50]⟩) (CertTree.leaf ⟨[-7583194003, -12144013503, 7922278125, 5287857875], 13465172327, [13, 23, 27, 29], [2, 62, 66, 28]⟩)))
        (CertTree.node 2 (CertTree.node 1 (CertTree.leaf ⟨[-22749582009, -26713058481, 8228200000, -14416900000], 40395516981, [7, 23, 25, 27], [8, 38, 28, 60]⟩) (CertTree.leaf ⟨[-7583194003, 1321158824, -5542894202, -8177314452], 13465172327, [12, 15, 17, 21], [10, 30, 68, 64]⟩)) (CertTree.node 1 (CertTree.leaf ⟨[-22749582009, 13682458500, 8228200000, -14416900000], 40395516981, [6, 15, 17, 19], [4, 42, 32, 64]⟩) (CertTree.leaf ⟨[-20893406134, -37491421259, 22645100000, 14416900000], 40395516981, [7, 13, 23, 27], [20, 22, 96, 72]⟩)))))
    (CertTree.node 7
      (CertTree.node 3
        (CertTree.node 1 (CertTree.leaf ⟨[-20893406134, 2904095722, -17750416981, -25978616981], 40395516981, [5, 12, 17, 21], [24, 12, 80, 104]⟩) (CertTree.node 1 (CertTree.leaf ⟨[-20893406134, 2904095722, 22645100000, 14416900000], 40395516981, [4, 6, 15, 19], [26, 14, 108, 84]⟩) (CertTree.leaf ⟨[-20561491597, -15538634375, -8553139250, -24856882606], 40395516981, [5, 17, 23, 25], [8, 60, 48, 12]⟩)))
        (CertTree.node 2 (CertTree.node 1 (CertTree.leaf ⟨[-20561491597, -15538634375, 31842377731, 15538634375], 40395516981, [4, 19, 27, 29], [6, 62, 14, 52]⟩) (CertTree.leaf ⟨[-19834025384, -24856882606, 8553139250, -15538634375], 40395516981, [1, 7, 25, 27], [22, 16, 88, 74]⟩)) (CertTree.node 1 (CertTree.leaf ⟨[-19834025384, -24856882606, 8553139250, 24856882606], 40395516981, [0, 9, 23, 29], [66, 18, 90, 76]⟩) (CertTree.leaf ⟨[-19834025384, 15538634375, 8553139250, -15538634375], 40395516981, [6, 8, 17, 19], [70, 26, 94, 86]⟩))))
      (CertTree.node 4
        (CertTree.node 2 (CertTree.node 1 (CertTree.leaf ⟨[-19502110847, -2904095722, -22645100000, -14416900000], 40395516981, [3, 15, 21, 23], [10, 54, 50, 68]⟩) (CertTree.leaf ⟨[-19502110847, -2904095722, 17750416981, -14416900000], 40395516981, [2, 17, 19, 27], [4, 52, 56, 70]⟩)) (CertTree.node 1 (CertTree.leaf ⟨[-17645934972, -13682458500, -8228200000, -25978616981], 40395516981, [1, 5, 17, 25], [34, 16, 74, 104]⟩) (CertTree.leaf ⟨[-17645934972, -13682458500, -8228200000, 14416900000], 40395516981, [0, 3, 15, 23], [44, 18, 76, 106]⟩)))
        (CertTree.node 2 (CertTree.node 1 (CertTree.leaf ⟨[-17645934972, -13682458500, 32167316981, 14416900000], 40395516981, [2, 4, 19, 27], [36, 46, 78, 108]⟩) (CertTree.leaf ⟨[-5881978324, -1321158824, -7922278125, -5287857875], 13465172327, [3, 5, 21, 23], [12, 44, 98, 80]⟩)) (CertTree.node 1 (CertTree.leaf ⟨[-5881978324, -1321158824, 5542894202, -5287857875], 13465172327, [1, 2, 17, 27], [46, 16, 100, 82]⟩) (CertTree.leaf ⟨[-5881978324, -1321158824, 5542894202, 8177314452], 13465172327, [0, 4, 15, 29], [14, 18, 102, 84]⟩))))))
  (CertTree.node 15
    (CertTree.node 7
      (CertTree.node 3
        (CertTree.node 1 (CertTree.leaf ⟨[-16598015125, -19502110847, -8228200000, -22645100000], 40395516981, [5, 7, 23, 25], [22, 34, 74, 98]⟩) (CertTree.node 1 (CertTree.leaf ⟨[-16598015125, -19502110847, 32167316981, 17750416981], 40395516981, [4, 13, 27, 29], [20, 36, 102, 78]⟩) (CertTree.leaf ⟨[-16598015125, 20893406134, -8228200000, -22645100000], 40395516981, [6, 12, 15, 17], [24, 26, 86, 110]⟩)))
        (CertTree.node 2 (CertTree.node 1 (CertTree.leaf ⟨[-15538634375, -35372659759, 15538634375, 24091773625], 40395516981, [9, 13, 23, 29], [20, 40, 90, 72]⟩) (CertTree.leaf ⟨[-15538634375, 5022857222, -24856882606, -16303743356], 40395516981, [3, 12, 15, 21], [24, 44, 80, 92]⟩)) (CertTree.node 1 (CertTree.leaf ⟨[-15538634375, 5022857222, 15538634375, -16303743356], 40395516981, [2, 8, 17, 19], [42, 46, 94, 82]⟩) (CertTree.leaf ⟨[-13682458500, -36432040509, 14416900000, 22645100000], 40395516981, [7, 9, 13, 23], [66, 28, 112, 87]⟩))))
      (CertTree.node 4
        (CertTree.node 2 (CertTree.node 1 (CertTree.leaf ⟨[-4560819500, -5881978324, -2634420250, -7922278125], 13465172327, [1, 5, 7, 25], [60, 38, 48, 85]⟩) (CertTree.leaf ⟨[-4560819500, -5881978324, -2634420250, 5542894202], 13465172327, [0, 3, 9, 23], [112, 40, 50, 83]⟩)) (CertTree.node 1 (CertTree.leaf ⟨[-4560819500, -5881978324, 10830752077, 5542894202], 13465172327, [2, 4, 13, 27], [62, 114, 52, 81]⟩) (CertTree.leaf ⟨[-13682458500, 3963476472, -25978616981, -17750416981], 40395516981, [3, 5, 12, 21], [30, 68, 54, 79]⟩)))
        (CertTree.node 2 (CertTree.node 1 (CertTree.leaf ⟨[-13682458500, 3963476472, 14416900000, -17750416981], 40395516981, [1, 2, 8, 17], [70, 116, 56, 77]⟩) (CertTree.leaf ⟨[-13682458500, 3963476472, 14416900000, 22645100000], 40395516981, [0, 4, 6, 15], [32, 118, 58, 75]⟩)) (CertTree.node 1 (CertTree.leaf ⟨[-4560819500, 7583194003, -2634420250, -7922278125], 13465172327, [6, 8, 12, 17], [116, 64, 42, 73]⟩) (CertTree.leaf ⟨[-5022857222, -20561491597, 16303743356, -8553139250], 40395516981, [1, 7, 11, 27], [96, 100, 38, 119]⟩)))))
    (CertTree.node 7
      (CertTree.node 3
        (CertTree.node 1 (CertTree.leaf ⟨[-5022857222, -20561491597, 16303743356, 31842377731], 40395516981, [0, 9, 13, 29], [66, 102, 40, 117]⟩) (CertTree.node 1 (CertTree.leaf ⟨[-5022857222, 19834025384, -24091773625, -8553139250], 40395516981, [3, 10, 12, 15], [110, 68, 106, 115]⟩) (CertTree.leaf ⟨[-5022857222, 19834025384, 16303743356, -8553139250], 40395516981, [2, 6, 8, 19], [42, 70, 108, 113]⟩)))
        (CertTree.node 2 (CertTree.node 1 (CertTree.leaf ⟨[-1321158824, -8904352827, 8177314452, 2634420250], 13465172327, [7, 11, 13, 27], [114, 28, 88, 111]⟩) (CertTree.leaf ⟨[-3963476472, -17645934972, -22645100000, -8228200000], 40395516981, [3, 5, 7, 23], [60, 112, 54, 109]⟩)) (CertTree.node 1 (CertTree.leaf ⟨[-3963476472, -17645934972, 17750416981, -8228200000], 40395516981, [1, 2, 11, 27], [114, 88, 56, 107]⟩) (CertTree.leaf ⟨[-3963476472, -17645934972, 17750416981, 32167316981], 40395516981, [0, 4, 13, 29], [62, 90, 58, 105]⟩))))
      (CertTree.node 4
        (CertTree.node 2 (CertTree.node 1 (CertTree.leaf ⟨[-1321158824, 4560819500, -5287857875, -10830752077], 13465172327, [1, 5, 12, 17], [30, 116, 48, 103]⟩) (CertTree.leaf ⟨[-1321158824, 4560819500, -5287857875, 2634420250], 13465172327, [0, 3, 10, 15], [92, 118, 50, 101]⟩)) (CertTree.node 1 (CertTree.leaf ⟨[-1321158824, 4560819500, 8177314452, 2634420250], 13465172327, [2, 4, 6, 19], [32, 94, 52, 99]⟩) (CertTree.leaf ⟨[-3963476472, 22749582009, -22645100000, -8228200000], 40395516981, [6, 10, 12, 15], [92, 64, 118, 97]⟩)))
        (CertTree.node 2 (CertTree.node 1 (CertTree.leaf ⟨[-2904095722, -23797501856, -14416900000, 8228200000], 40395516981, [3, 7, 9, 23], [72, 76, 98, 95]⟩) (CertTree.leaf ⟨[-2904095722, -23797501856, 25978616981, 8228200000], 40395516981, [2, 11, 13, 27], [96, 78, 100, 93]⟩)) (CertTree.node 1 (CertTree.leaf ⟨[-2904095722, 16598015125, -14416900000, -32167316981], 40395516981, [1, 8, 12, 17], [86, 104, 82, 91]⟩) (CertTree.leaf ⟨[-2904095722, 16598015125, -14416900000, 8228200000], 40395516981, [0, 6, 10, 15], [110, 106, 84, 89]⟩)))))))

set_option maxRecDepth 20000 in
def d4_kkts_tampered : CertTree KKTEntry :=
  (CertTree.node 6
  (CertTree.node 3
    (CertTree.node 1 (CertTree.leaf ⟨[[0, 0, -1, -1], [0, -1, 0, 0]], [-1, 19845486287]⟩) (CertTree.node 1 (CertTree.leaf ⟨[[1, 1, 0, 0], [1, 0, 0, 1], [1, 0, 1, 1]], [5491805039151521, 4052817073457125, 1949532793566142]⟩) (CertTree.leaf ⟨[[1, 0, 0, 0], [1, 0, -1, 0]], [21800238236, 2340760839]⟩)))
    (CertTree.node 1 (CertTree.leaf ⟨[[-1, -1, 0, 0], [-1, -1, 1, 1]], [21800238236, 2340760839]⟩) (CertTree.node 1 (CertTree.leaf ⟨[[0, -1, 1, 1], [0, 0, 0, 1]], [14840068175, 2638495753]⟩) (CertTree.leaf ⟨[[0, -1, 0, 0], [0, -1, 0, 1]], [21800238236, 2340760839]⟩))))
  (CertTree.node 3
    (CertTree.node 1 (CertTree.leaf ⟨[[-1, 0, 0, -1], [0, 0, 1, 0]], [14840068175, 2638495753]⟩) (CertTree.node 1 (CertTree.leaf ⟨[[0, 0, 1, 0], [1, 1, 0, 0]], [64984512462, 19845486287]⟩) (CertTree.leaf ⟨[[0, 0, 0, -1], [1, 0, 0, 0]], [64984512462, 19845486287]⟩)))
    (CertTree.node 1 (CertTree.leaf ⟨[[-1, -1, 1, 0], [0, 0, 1, 1]], [14840068175, 2638495753]⟩) (CertTree.node 1 (CertTree.leaf ⟨[[0, -1, 0, 0], [-1, -1, 1, 0], [-1, -1, 0, -1]], [5491805039151521, 4052817073457125, 1949532793566142]⟩) (CertTree.leaf ⟨[[1, 0, 0, 0], [0, -1, 1, 1], [0, -1, 1, 0]], [5491805039151521, 4052817073457125, 1949532793566142]⟩)))))

theorem d4_tamper_facets :
    checkFacets 4 15 d4_G_list d4_facets_tampered = false := by
  decide +kernel

theorem d4_tamper_verts :
    checkVerts 4 15 60 d4_G_list 1330431 10 d4_facets d4_verts_tampered = false := by
  decide +kernel

theorem d4_tamper_fp :
    checkFPTree 4 d4_G_list d4_B_list d4_d_sub d4_U_sub 45693698362291122628026127600 5365563 10 d4_kkts_tampered d4_fpTree = false := by
  decide +kernel

/-! ### Main Certificate Theorem -/

theorem thm_dim4_43_proof :
    (∃ Λ Γ : AddSubgroup (EuclideanSpace ℝ (Fin 4)), IsFullLattice 4 Λ ∧ IsFullLattice 4 Γ ∧
      Γ ≤ Λ ∧ Γ.relIndex Λ = 43 ∧ 100411 / 100000 < coloringWidth Λ Γ) ∧
    (∀ ℓ : ℝ, 1 ≤ ℓ → ℓ ≤ 100411 / 100000 → ChromaticIntervalLe 4 43 ℓ) ∧
      ChromaticLe 4 43 := by
  have hmain := cert_lattice_pair_width_bound (n := 4) (by decide)
    d4_G d4_B d4_G_list d4_B_list
    d4_hG_list d4_hB_list d4_hG_symm
    d4_Q_chol_G (by decide) d4_d_G d4_hdG d4_U_G d4_hUG_tri d4_hUG_diag d4_hCholG
    d4_Q_chol_sub (by decide) d4_d_sub d4_U_sub d4_hCholSub d4_hUsub_tri d4_hUsub_len
    (200000 : ℝ) (by norm_num)
    15 60 43
    1330431 10
    5365563 10
    2137450 100411 100000
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    d4_hB_det d4_hB_det_abs
    d4_facets d4_verts d4_kkts d4_fpTree
    d4_hFacets d4_hVerts d4_hFP
    (by decide) (by decide) (by decide)
  simpa using hmain

end UpperBoundsChromaticNumbers
