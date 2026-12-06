import Proposal.SegreTangentCoefficients
import Proposal.SegreBasepointCoefficients

/-! # The basepoint identity for the weighted coordinate s2 -/

set_option Elab.async false

/- Component: continuation_3/SegreModularBasepointData.lean -/
section
/-! Literal finite-field projective basepoint witnesses. No rank or lift is assumed. -/
set_option maxRecDepth 20000
set_option Elab.async false
namespace CycleQ2SegreModularBasepointData
open CycleQ2SparseModularPolynomial
def target2 : Blocks :=
  [
    [[((0,0,24,0,0),1)]]
  ]

def hWitness2 : Blocks :=
  [
    [homogeneousCoefficients 21 0
      [0, 0, 0, 0, 27, 38, 18, 1, 0, 0, 0, 67, 10, 92, 37, 0, 0, 74, 19, 10, 2, 0,
       0, 55, 101, 11, 49, 32, 0, 84, 69, 86, 25, 57, 70, 106, 93, 54, 98, 0, 87,
       61, 79, 76, 18, 0, 96, 5, 56, 91, 61, 35, 78, 42, 0, 73, 88, 13, 28, 37, 57,
       25, 71, 55, 77, 43, 45, 50, 83, 0, 96, 41, 0, 43, 29, 61, 101, 0, 67, 0, 0,
       64, 0, 0, 0],
    homogeneousCoefficients 19 2
      [0, 0, 0, 8, 34, 38, 0, 0, 0, 0, 2, 24, 0, 0, 0, 87, 66, 61, 62, 0, 71, 27,
       48, 81, 0, 44, 14, 90, 5, 38, 0, 18, 25, 79, 81, 65, 103, 15, 97, 0, 21, 60,
       39, 71, 0, 105, 44, 34, 39, 85, 108, 72, 3, 45, 42, 58, 53, 65, 2, 66, 11, 4,
       46, 27, 97, 1, 86, 0, 0, 0],
    homogeneousCoefficients 17 1
      [0, 0, 0, 58, 4, 0, 0, 0, 72, 8, 1, 0, 0, 80, 89, 28, 0, 0, 92, 31, 29, 94,
       19, 2, 54, 17, 0, 80, 45, 74, 5, 0, 56, 82, 64, 42, 85, 36, 19, 6, 22, 11,
       25, 49, 95, 75, 22, 45, 67, 34, 26, 70, 60, 48, 0, 0, 0]],
    [homogeneousCoefficients 20 0
      [0, 0, 0, 0, 30, 73, 6, 0, 0, 0, 36, 63, 43, 37, 0, 0, 1, 42, 98, 1, 0, 0, 29,
       34, 8, 68, 0, 37, 70, 55, 45, 87, 72, 53, 16, 62, 102, 0, 53, 108, 73, 90, 0,
       50, 34, 43, 13, 38, 16, 18, 73, 57, 70, 56, 86, 74, 50, 59, 57, 34, 91, 97,
       49, 85, 48, 63, 49, 0, 88, 0, 53, 0, 38, 0, 0, 0, 0],
    homogeneousCoefficients 18 2
      [0, 0, 0, 0, 80, 0, 0, 0, 0, 12, 9, 99, 0, 22, 27, 29, 70, 5, 44, 88, 94, 48,
       18, 0, 90, 8, 98, 25, 0, 37, 95, 5, 64, 37, 77, 77, 18, 0, 54, 73, 19, 6, 45,
       106, 97, 51, 4, 41, 18, 38, 37, 56, 74, 89, 99, 89, 87, 53, 11, 0, 0, 0, 0],
    homogeneousCoefficients 16 1
      [0, 0, 0, 43, 70, 0, 0, 80, 25, 16, 67, 0, 29, 77, 51, 81, 0, 0, 26, 38, 25,
       1, 25, 107, 4, 0, 59, 97, 29, 58, 70, 87, 14, 95, 31, 101, 3, 16, 103, 102,
       83, 64, 102, 80, 80, 10, 78, 61, 0, 83, 0]],
    [homogeneousCoefficients 19 0
      [0, 0, 0, 0, 82, 13, 5, 0, 0, 0, 24, 25, 65, 0, 0, 55, 97, 40, 4, 0, 0, 104,
       99, 105, 81, 0, 76, 17, 100, 49, 37, 47, 26, 96, 4, 37, 45, 1, 91, 16, 48,
       94, 51, 82, 80, 92, 36, 2, 2, 15, 39, 86, 11, 22, 12, 68, 7, 81, 29, 106, 23,
       78, 0, 71, 0, 99, 0, 0, 0, 0],
    homogeneousCoefficients 17 2
      [0, 0, 10, 73, 47, 76, 0, 0, 66, 28, 87, 106, 0, 82, 91, 45, 82, 87, 2, 95, 0,
       35, 28, 53, 77, 31, 45, 13, 107, 82, 40, 11, 8, 32, 90, 68, 16, 12, 21, 69,
       8, 0, 56, 20, 72, 104, 89, 45, 61, 75, 38, 0, 46, 77, 0, 0, 0],
    homogeneousCoefficients 15 1
      [0, 0, 0, 82, 82, 0, 76, 97, 40, 66, 0, 44, 51, 18, 37, 83, 30, 99, 85, 108,
       57, 86, 71, 26, 72, 32, 36, 49, 81, 52, 74, 61, 83, 28, 45, 20, 2, 57, 6, 56,
       19, 47, 15, 17, 65]],
    [homogeneousCoefficients 18 0
      [0, 0, 0, 77, 73, 8, 48, 0, 0, 32, 18, 87, 49, 0, 0, 12, 12, 25, 0, 64, 89,
       99, 94, 22, 45, 45, 96, 85, 2, 67, 61, 41, 10, 69, 51, 69, 22, 77, 12, 55,
       70, 54, 33, 40, 6, 95, 51, 12, 14, 32, 91, 51, 45, 81, 0, 55, 0, 5, 55, 27,
       2, 0, 0, 0],
    homogeneousCoefficients 16 2
      [0, 0, 10, 74, 65, 0, 0, 101, 60, 78, 16, 0, 18, 51, 35, 37, 28, 39, 73, 67,
       7, 34, 47, 106, 15, 56, 80, 24, 58, 33, 25, 29, 20, 93, 69, 101, 8, 67, 87,
       94, 38, 39, 48, 107, 74, 106, 105, 30, 0, 0, 0],
    homogeneousCoefficients 14 1
      [0, 0, 8, 1, 99, 96, 99, 79, 47, 83, 74, 50, 64, 22, 36, 0, 37, 33, 76, 65,
       73, 87, 53, 14, 104, 33, 101, 41, 81, 33, 68, 81, 83, 45, 47, 83, 98, 101,
       66, 0]],
    [homogeneousCoefficients 17 0
      [0, 0, 0, 62, 20, 49, 0, 0, 33, 99, 101, 78, 0, 0, 73, 104, 1, 0, 94, 30, 21,
       96, 43, 75, 66, 5, 106, 59, 86, 59, 11, 39, 51, 28, 81, 46, 105, 71, 6, 37,
       33, 49, 20, 107, 21, 99, 1, 39, 90, 10, 98, 24, 83, 26, 103, 0, 0],
    homogeneousCoefficients 15 2
      [0, 0, 104, 45, 8, 0, 0, 29, 24, 67, 0, 74, 77, 70, 59, 38, 56, 83, 64, 40, 6,
       13, 13, 72, 6, 96, 84, 48, 62, 34, 12, 5, 19, 24, 90, 36, 56, 39, 73, 103,
       49, 45, 24, 0, 0],
    homogeneousCoefficients 13 1
      [0, 32, 62, 100, 5, 24, 93, 0, 7, 17, 19, 47, 37, 91, 92, 21, 61, 97, 76, 22,
       61, 19, 44, 39, 24, 10, 46, 29, 93, 40, 8, 102, 86, 24, 0]],
    [homogeneousCoefficients 16 0
      [0, 0, 0, 65, 104, 44, 0, 0, 15, 95, 27, 0, 0, 68, 19, 50, 0, 88, 35, 101, 50,
       79, 11, 93, 23, 95, 101, 64, 54, 46, 88, 31, 54, 52, 83, 55, 86, 59, 97, 82,
       38, 49, 10, 67, 23, 70, 13, 50, 0, 0, 0],
    homogeneousCoefficients 14 2
      [0, 0, 89, 81, 50, 0, 0, 39, 47, 102, 0, 48, 15, 18, 66, 6, 49, 48, 49, 68,
       27, 17, 9, 15, 14, 76, 61, 49, 18, 102, 83, 3, 48, 0, 20, 83, 66, 0, 87, 0],
    homogeneousCoefficients 12 1
      [0, 39, 32, 101, 20, 17, 84, 104, 14, 108, 48, 22, 101, 47, 2, 3, 39, 100, 49,
       10, 4, 37, 71, 51, 16, 60, 91, 85, 44, 100]],
    [homogeneousCoefficients 15 0
      [0, 0, 27, 15, 89, 55, 0, 67, 34, 50, 33, 74, 56, 101, 83, 0, 57, 17, 104, 59,
       61, 44, 101, 95, 85, 83, 17, 23, 62, 85, 50, 106, 87, 38, 84, 96, 76, 16, 74,
       96, 100, 104, 46, 4, 21, 77],
    homogeneousCoefficients 13 2
      [0, 8, 62, 11, 0, 0, 45, 34, 4, 0, 72, 94, 104, 45, 69, 19, 89, 28, 61, 6, 8,
       99, 97, 29, 19, 66, 98, 9, 92, 44, 102, 12, 61, 41, 66],
    homogeneousCoefficients 11 1
      [0, 93, 69, 50, 82, 47, 56, 94, 46, 4, 96, 16, 98, 70, 6, 72, 50, 13, 36, 26,
       17, 37, 4, 83, 51, 85]],
    [homogeneousCoefficients 14 0
      [0, 0, 30, 41, 76, 0, 36, 42, 104, 85, 73, 6, 61, 46, 0, 92, 43, 32, 56, 12,
       55, 23, 64, 107, 102, 33, 35, 68, 22, 20, 56, 79, 70, 42, 42, 67, 24, 58, 28,
       90],
    homogeneousCoefficients 12 2
      [0, 0, 90, 8, 0, 101, 85, 107, 0, 51, 18, 68, 50, 48, 3, 103, 27, 88, 65, 74,
       23, 65, 3, 18, 50, 26, 91, 12, 11, 49],
    homogeneousCoefficients 10 1
      [0, 81, 5, 36, 30, 105, 33, 43, 82, 108, 94, 51, 30, 98, 6, 91, 10, 79, 40,
       88, 40, 40]],
    [homogeneousCoefficients 13 0
      [0, 0, 82, 13, 13, 0, 106, 5, 25, 36, 95, 80, 64, 36, 32, 41, 104, 75, 56, 15,
       93, 29, 38, 0, 47, 23, 74, 108, 82, 53, 78, 88, 70, 19, 5],
    homogeneousCoefficients 11 2
      [10, 81, 73, 17, 95, 78, 50, 33, 48, 87, 95, 53, 2, 26, 107, 92, 38, 95, 40,
       36, 65, 39, 73, 24, 40, 86],
    homogeneousCoefficients 9 1
      [0, 99, 90, 8, 85, 73, 30, 82, 71, 86, 11, 72, 106, 60, 98, 7, 16, 29]],
    [homogeneousCoefficients 12 0
      [0, 77, 81, 37, 103, 32, 40, 58, 36, 87, 71, 68, 53, 45, 13, 7, 97, 100, 17,
       5, 80, 28, 72, 67, 85, 54, 53, 68, 73, 52, 108],
    homogeneousCoefficients 10 2
      [10, 97, 52, 65, 32, 2, 15, 47, 101, 95, 101, 25, 26, 85, 26, 72, 32, 9, 42,
       87, 72, 94],
    homogeneousCoefficients 8 1
      [0, 0, 77, 0, 95, 32, 59, 16, 70, 39, 26, 54, 0, 61, 0]],
    [homogeneousCoefficients 11 0
      [0, 62, 74, 64, 33, 82, 16, 23, 27, 59, 104, 32, 60, 28, 24, 99, 22, 29, 65,
       74, 68, 101, 34, 39, 57, 13],
    homogeneousCoefficients 9 2
      [96, 25, 8, 57, 69, 41, 94, 41, 42, 59, 98, 11, 19, 42, 90, 103, 5, 30],
    [((0,2,3,2,0),30),
    ((0,3,1,3,0),67),
    ((0,1,2,4,0),96),
    ((0,2,0,5,0),16)]],
    [homogeneousCoefficients 10 0
      [0, 65, 19, 52, 15, 45, 21, 104, 9, 15, 20, 52, 6, 81, 28, 44, 21, 46, 58, 20,
       21, 48],
    homogeneousCoefficients 8 2
      [75, 99, 0, 107, 27, 99, 59, 1, 17, 71, 64, 15, 58, 2, 13]],
    [homogeneousCoefficients 9 0
      [0, 86, 105, 0, 24, 54, 23, 89, 19, 101, 94, 93, 63, 49, 84, 68, 22, 37, 98],
    homogeneousCoefficients 7 2
      [29, 93, 101, 80, 53, 102, 105, 63, 75, 105, 103, 73]],
    [homogeneousCoefficients 8 0
      [0, 77, 0, 81, 92, 48, 91, 89, 89, 41, 29, 107, 99, 45, 87],
    homogeneousCoefficients 6 2
      [0, 0, 18, 47, 16, 16, 1, 44, 82]],
    [homogeneousCoefficients 7 0
      [0, 0, 0, 5, 0, 99, 95, 106, 105, 58, 103, 90],
    [((0,1,3,1,0),85),
    ((0,2,1,2,0),99),
    ((0,0,2,3,0),54),
    ((0,1,0,4,0),9)]]
  ]

end CycleQ2SegreModularBasepointData
end

/- Component: continuation_3/SegreModularBasepointData.lean -/
section
/-! Literal finite-field projective basepoint witnesses. No rank or lift is assumed. -/
set_option maxRecDepth 20000
set_option Elab.async false
namespace CycleQ2SegreModularBasepointData
open CycleQ2SparseModularPolynomial
def gWitness2 : Blocks :=
  [
    [homogeneousCoefficients 18 0
      [0, 0, 19, 28, 11, 15, 0, 0, 31, 18, 45, 21, 71, 44, 72, 8, 67, 70, 0, 71, 97,
       51, 15, 0, 0, 4, 3, 96, 5, 108, 15, 42, 80, 0, 43, 71, 104, 25, 3, 44, 66,
       80, 13, 47, 18, 89, 95, 95, 3, 56, 66, 88, 2, 31, 29, 89, 24, 84, 92, 75, 48,
       0, 0, 0],
    homogeneousCoefficients 16 2
      [0, 46, 24, 21, 71, 0, 0, 58, 102, 47, 0, 0, 87, 74, 67, 47, 98, 100, 95, 101,
       0, 70, 49, 104, 71, 0, 25, 34, 51, 2, 25, 40, 52, 29, 13, 59, 15, 99, 65, 8,
       63, 76, 97, 66, 108, 59, 62, 94, 0, 0, 0],
    homogeneousCoefficients 14 1
      [0, 73, 18, 76, 0, 0, 48, 9, 94, 0, 100, 16, 67, 0, 0, 11, 83, 52, 84, 94, 99,
       0, 47, 12, 0, 0, 3, 16, 72, 91, 0, 3, 0, 0, 60, 55, 0, 0, 0, 0],
    homogeneousCoefficients 12 0
      [0, 0, 0, 0, 0, 0, 37, 93, 38, 40, 42, 91, 0, 46, 57, 0, 0, 17, 1, 18, 60, 0,
       101, 0, 0, 30, 69, 0, 0, 0, 0]],
    [homogeneousCoefficients 17 0
      [0, 0, 91, 52, 107, 102, 0, 31, 14, 63, 27, 71, 46, 42, 83, 17, 34, 0, 49, 44,
       71, 89, 0, 52, 52, 64, 84, 57, 38, 57, 4, 0, 71, 39, 26, 62, 16, 105, 28, 24,
       80, 35, 68, 20, 11, 12, 71, 4, 91, 40, 45, 50, 41, 80, 52, 1, 0],
    homogeneousCoefficients 15 2
      [0, 101, 99, 100, 0, 0, 63, 28, 7, 81, 0, 10, 35, 26, 104, 33, 85, 105, 24, 0,
       11, 47, 91, 77, 60, 93, 58, 11, 12, 40, 42, 24, 58, 4, 49, 32, 92, 107, 33,
       43, 3, 23, 82, 25, 0],
    homogeneousCoefficients 13 1
      [0, 0, 28, 0, 0, 36, 81, 79, 42, 0, 19, 70, 0, 0, 101, 71, 84, 70, 72, 24, 0,
       75, 81, 0, 37, 106, 54, 62, 0, 67, 0, 85, 65, 0, 0],
    homogeneousCoefficients 11 0
      [0, 0, 0, 0, 0, 46, 24, 38, 44, 35, 26, 0, 34, 4, 0, 62, 50, 94, 7, 0, 65, 0,
       43, 106, 0, 0]],
    [homogeneousCoefficients 16 0
      [0, 0, 60, 56, 37, 104, 0, 96, 52, 77, 105, 71, 77, 45, 94, 68, 98, 37, 75,
       101, 27, 107, 66, 86, 5, 99, 61, 86, 37, 68, 3, 93, 82, 81, 106, 65, 32, 67,
       4, 88, 2, 26, 38, 14, 51, 35, 11, 1, 24, 85, 51],
    homogeneousCoefficients 14 2
      [3, 1, 90, 63, 33, 83, 59, 30, 43, 36, 72, 56, 108, 1, 70, 92, 102, 33, 65,
       42, 76, 29, 41, 12, 94, 0, 44, 105, 81, 81, 83, 108, 5, 62, 69, 40, 83, 96,
       1, 69],
    homogeneousCoefficients 12 1
      [0, 85, 108, 2, 31, 41, 59, 80, 61, 94, 33, 44, 28, 91, 34, 65, 26, 78, 8, 49,
       35, 20, 89, 56, 86, 84, 54, 32, 11, 86],
    homogeneousCoefficients 10 0
      [0, 93, 36, 0, 40, 90, 51, 88, 28, 91, 99, 29, 107, 106, 58, 77, 68, 7, 102,
       23, 84, 22],
    homogeneousCoefficients 8 2
      [0, 0, 0, 16, 9, 107, 62, 21, 97, 0, 29, 60, 84, 0, 93]],
    [homogeneousCoefficients 15 0
      [0, 34, 43, 31, 27, 60, 75, 101, 107, 67, 79, 46, 23, 8, 100, 78, 5, 75, 52,
       61, 85, 50, 88, 0, 54, 48, 55, 3, 102, 95, 60, 105, 62, 98, 5, 9, 54, 102,
       22, 2, 74, 46, 43, 40, 4, 0],
    homogeneousCoefficients 13 2
      [102, 62, 28, 39, 88, 73, 100, 78, 17, 35, 65, 47, 65, 28, 2, 59, 33, 6, 14,
       38, 18, 73, 17, 98, 71, 92, 30, 58, 92, 33, 55, 60, 101, 49, 108],
    homogeneousCoefficients 11 1
      [0, 44, 27, 0, 2, 107, 43, 60, 59, 76, 15, 92, 31, 17, 47, 94, 80, 42, 83, 92,
       71, 38, 60, 69, 83, 24],
    homogeneousCoefficients 9 0
      [0, 90, 0, 0, 29, 85, 12, 42, 48, 98, 108, 90, 47, 82, 68, 49, 31, 32, 98],
    homogeneousCoefficients 7 2
      [0, 0, 101, 43, 53, 12, 106, 29, 84, 9, 94, 73]],
    [homogeneousCoefficients 14 0
      [0, 7, 59, 99, 6, 76, 21, 7, 99, 55, 12, 88, 21, 94, 22, 78, 4, 94, 31, 71, 4,
       101, 26, 98, 66, 66, 90, 89, 19, 13, 69, 89, 24, 16, 35, 82, 18, 59, 53, 0],
    homogeneousCoefficients 12 2
      [106, 31, 6, 101, 72, 21, 54, 85, 99, 92, 5, 101, 38, 47, 106, 60, 28, 42, 46,
       53, 33, 24, 95, 42, 66, 63, 54, 36, 55, 54],
    homogeneousCoefficients 10 1
      [0, 7, 32, 73, 79, 86, 36, 34, 107, 0, 53, 78, 26, 73, 9, 56, 24, 81, 91, 54,
       36, 69],
    homogeneousCoefficients 8 0
      [0, 77, 0, 81, 19, 48, 91, 89, 89, 5, 29, 107, 99, 45, 87],
    homogeneousCoefficients 6 2
      [0, 0, 18, 47, 16, 16, 1, 44, 82]],
    [homogeneousCoefficients 13 0
      [0, 12, 104, 87, 60, 26, 67, 21, 83, 51, 107, 96, 86, 47, 63, 0, 20, 49, 2,
       73, 104, 94, 10, 19, 23, 30, 7, 105, 18, 65, 16, 21, 16, 95, 5],
    homogeneousCoefficients 11 2
      [80, 36, 99, 92, 0, 30, 11, 84, 6, 75, 76, 80, 47, 103, 77, 66, 31, 13, 98,
       45, 36, 17, 36, 40, 103, 3],
    homogeneousCoefficients 9 1
      [0, 10, 19, 101, 60, 36, 79, 106, 38, 65, 32, 92, 3, 33, 24, 86, 93, 80],
    homogeneousCoefficients 7 0
      [0, 0, 0, 5, 0, 99, 95, 106, 105, 58, 103, 90],
    [((0,1,3,1,0),85),
    ((0,2,1,2,0),99),
    ((0,0,2,3,0),54),
    ((0,1,0,4,0),9)]],
    [homogeneousCoefficients 12 0
      [0, 80, 9, 24, 6, 91, 105, 66, 107, 91, 32, 72, 99, 13, 75, 103, 41, 65, 26,
       86, 19, 61, 29, 32, 75, 89, 50, 62, 76, 5, 85],
    homogeneousCoefficients 10 2
      [0, 10, 73, 0, 87, 68, 41, 0, 102, 84, 3, 95, 58, 102, 77, 72, 53, 100, 67,
       37, 86, 62],
    homogeneousCoefficients 8 1
      [0, 0, 32, 0, 14, 77, 50, 93, 39, 70, 83, 55, 0, 48, 0]],
    [homogeneousCoefficients 11 0
      [0, 104, 71, 45, 0, 40, 40, 38, 57, 6, 63, 79, 15, 57, 2, 59, 6, 88, 21, 49,
       13, 60, 11, 62, 86, 57],
    homogeneousCoefficients 9 2
      [93, 100, 101, 0, 47, 93, 104, 21, 107, 11, 107, 89, 73, 11, 17, 71, 22, 14],
    [((0,2,3,2,0),79),
    ((0,3,1,3,0),42),
    ((0,1,2,4,0),13),
    ((0,2,0,5,0),93)]],
    [homogeneousCoefficients 10 0
      [0, 76, 90, 57, 69, 108, 40, 43, 12, 60, 10, 24, 32, 25, 97, 15, 84, 58, 67,
       88, 27, 107],
    homogeneousCoefficients 8 2
      [34, 10, 0, 93, 6, 34, 13, 79, 14, 77, 80, 25, 32, 9, 57]],
    [homogeneousCoefficients 9 0
      [0, 23, 4, 0, 80, 55, 86, 25, 104, 11, 29, 30, 100, 64, 82, 60, 93, 91, 11],
    homogeneousCoefficients 7 2
      [80, 16, 8, 53, 56, 17, 28, 2, 25, 59, 106, 36]],
    [homogeneousCoefficients 8 0
      [0, 32, 0, 28, 17, 61, 18, 20, 20, 68, 80, 2, 10, 64, 22],
    homogeneousCoefficients 6 2
      [0, 0, 91, 62, 93, 93, 108, 65, 27]],
    [homogeneousCoefficients 7 0
      [0, 0, 0, 104, 0, 10, 14, 3, 4, 51, 6, 19],
    [((0,1,3,1,0),24),
    ((0,2,1,2,0),10),
    ((0,0,2,3,0),55),
    ((0,1,0,4,0),100)]]
  ]

def witness2_00 : Blocks :=
  [
    [homogeneousCoefficients 10 2
      [75, 85, 12, 97, 61, 81, 9, 41, 84, 48, 108, 94, 100, 39, 87, 43, 20, 34, 72,
       36, 59, 99],
    homogeneousCoefficients 8 1
      [57, 68, 10, 0, 73, 73, 83, 81, 57, 40, 59, 2, 86, 24, 19],
    homogeneousCoefficients 6 0
      [8, 59, 108, 31, 65, 103, 69, 30, 42, 101]],
    [homogeneousCoefficients 9 2
      [26, 78, 101, 80, 34, 66, 10, 27, 69, 44, 50, 9, 86, 84, 46, 10, 82, 2],
    homogeneousCoefficients 7 1
      [47, 13, 94, 8, 45, 85, 36, 49, 80, 35, 52, 50],
    homogeneousCoefficients 5 0
      [92, 104, 47, 93, 54, 46, 94]],
    [homogeneousCoefficients 8 2
      [82, 67, 60, 25, 72, 78, 59, 104, 95, 80, 2, 95, 85, 4, 61],
    homogeneousCoefficients 6 1
      [41, 79, 54, 9, 59, 8, 14, 13, 16],
    homogeneousCoefficients 4 0
      [69, 101, 61, 34, 100]]
  ]

def witness2_01 : Blocks :=
  [
    [homogeneousCoefficients 10 2
      [46, 77, 68, 82, 60, 76, 86, 11, 80, 24, 16, 35, 104, 35, 80, 2, 95, 72, 20,
       103, 61, 22],
    homogeneousCoefficients 8 1
      [67, 92, 5, 27, 19, 80, 19, 86, 17, 87, 24, 66, 86, 96, 38],
    homogeneousCoefficients 6 0
      [64, 66, 72, 4, 57, 56, 102, 78, 48, 87]],
    [homogeneousCoefficients 9 2
      [30, 85, 78, 39, 47, 59, 28, 55, 82, 17, 71, 96, 98, 43, 32, 103, 87, 99],
    homogeneousCoefficients 7 1
      [81, 84, 8, 85, 7, 100, 35, 23, 35, 99, 63, 45],
    homogeneousCoefficients 5 0
      [23, 56, 79, 102, 62, 9, 30]],
    [homogeneousCoefficients 8 2
      [84, 7, 93, 107, 82, 59, 107, 57, 42, 53, 50, 70, 38, 46, 105],
    homogeneousCoefficients 6 1
      [107, 48, 71, 79, 0, 11, 35, 101, 74],
    [((0,2,1,1,0),73)]]
  ]

def witness2_02 : Blocks :=
  [
    [homogeneousCoefficients 10 2
      [96, 79, 63, 63, 15, 102, 93, 3, 53, 93, 66, 19, 103, 59, 101, 92, 25, 76, 14,
       90, 72, 23],
    homogeneousCoefficients 8 1
      [47, 2, 66, 11, 107, 19, 25, 82, 59, 44, 22, 81, 100, 5, 15],
    homogeneousCoefficients 6 0
      [23, 57, 73, 23, 66, 31, 62, 10, 43, 81]],
    [homogeneousCoefficients 9 2
      [92, 8, 44, 67, 9, 40, 84, 1, 69, 87, 106, 90, 7, 22, 16, 66, 56, 62],
    homogeneousCoefficients 7 1
      [18, 15, 92, 52, 82, 2, 22, 21, 44, 61, 55, 87],
    homogeneousCoefficients 5 0
      [76, 57, 94, 74, 40, 6, 103]],
    [[((0,0,2,6,0),82)]]
  ]

def witness2_10 : Blocks :=
  [
    [homogeneousCoefficients 10 2
      [56, 43, 6, 96, 48, 16, 39, 87, 9, 77, 29, 80, 99, 58, 29, 50, 42, 10, 8, 76,
       14, 95],
    homogeneousCoefficients 8 1
      [0, 105, 1, 104, 43, 1, 73, 92, 64, 45, 15, 85, 90, 64, 85],
    homogeneousCoefficients 6 0
      [0, 101, 18, 72, 36, 97, 23, 86, 74, 96]],
    [homogeneousCoefficients 9 2
      [74, 84, 63, 67, 7, 108, 44, 53, 50, 81, 72, 28, 99, 36, 58, 106, 35, 33],
    homogeneousCoefficients 7 1
      [91, 10, 1, 48, 71, 104, 41, 95, 74, 70, 24, 35],
    homogeneousCoefficients 5 0
      [0, 45, 71, 68, 17, 96, 53]],
    [homogeneousCoefficients 8 2
      [22, 70, 69, 100, 38, 83, 82, 83, 1, 6, 68, 56, 7, 17, 62],
    homogeneousCoefficients 6 1
      [0, 0, 68, 89, 78, 2, 48, 11, 79],
    [((0,1,3,0,0),93),
    ((0,2,1,1,0),102),
    ((0,0,2,2,0),8),
    ((0,1,0,3,0),84)]]
  ]

def witness2_11 : Blocks :=
  [
    [homogeneousCoefficients 10 2
      [34, 53, 34, 44, 82, 55, 107, 69, 108, 15, 15, 9, 32, 59, 30, 26, 76, 58, 47,
       97, 71, 69],
    homogeneousCoefficients 8 1
      [63, 52, 103, 93, 92, 31, 77, 49, 53, 12, 65, 74, 58, 28, 108],
    homogeneousCoefficients 6 0
      [36, 99, 15, 43, 103, 53, 72, 35, 104, 29]],
    [homogeneousCoefficients 9 2
      [53, 101, 36, 82, 11, 106, 0, 36, 50, 33, 14, 43, 48, 71, 3, 24, 72, 30],
    homogeneousCoefficients 7 1
      [26, 6, 59, 80, 2, 51, 50, 71, 40, 77, 24, 48],
    homogeneousCoefficients 5 0
      [0, 36, 62, 108, 41, 54, 14]],
    [homogeneousCoefficients 8 2
      [95, 40, 9, 6, 46, 33, 58, 63, 25, 52, 84, 10, 84, 78, 85],
    homogeneousCoefficients 6 1
      [80, 0, 94, 34, 0, 57, 66, 93, 90],
    [((0,1,3,0,0),10),
    ((0,2,1,1,0),104)]]
  ]

def witness2_12 : Blocks :=
  [
    [homogeneousCoefficients 10 2
      [102, 72, 65, 95, 78, 59, 3, 91, 93, 48, 107, 35, 43, 54, 8, 39, 75, 104, 100,
       8, 93, 66],
    homogeneousCoefficients 8 1
      [31, 95, 10, 90, 80, 100, 91, 64, 73, 76, 43, 48, 104, 98, 70],
    homogeneousCoefficients 6 0
      [63, 75, 8, 31, 57, 71, 85, 18, 21, 47]],
    [homogeneousCoefficients 9 2
      [16, 63, 98, 44, 45, 89, 78, 24, 48, 37, 104, 80, 94, 36, 82, 35, 98, 101]]
  ]

def witness2_20 : Blocks :=
  [
    [homogeneousCoefficients 10 2
      [0, 21, 4, 47, 82, 47, 4, 88, 4, 76, 80, 33, 100, 104, 16, 78, 63, 56, 50, 10,
       89, 54],
    homogeneousCoefficients 8 1
      [28, 92, 88, 103, 87, 90, 108, 32, 28, 49, 31, 94, 11, 39, 67],
    homogeneousCoefficients 6 0
      [13, 81, 81, 68, 69, 15, 105, 59, 62, 91]],
    [homogeneousCoefficients 9 2
      [74, 69, 70, 4, 25, 12, 52, 27, 5, 99, 104, 108, 52, 108, 102, 5, 6, 32],
    homogeneousCoefficients 7 1
      [82, 35, 29, 108, 0, 56, 10, 62, 100, 40, 39, 15],
    homogeneousCoefficients 5 0
      [49, 86, 56, 8, 21, 31, 41]],
    [homogeneousCoefficients 8 2
      [16, 28, 91, 97, 59, 63, 93, 47, 57, 7, 3, 6, 21, 89, 26],
    homogeneousCoefficients 6 1
      [57, 0, 13, 102, 53, 10, 34, 79, 95],
    [((0,1,3,0,0),97),
    ((0,2,1,1,0),104),
    ((0,0,2,2,0),27),
    ((0,1,0,3,0),59)]]
  ]

def witness2_21 : Blocks :=
  [
    [homogeneousCoefficients 10 2
      [104, 21, 77, 52, 102, 102, 1, 22, 70, 52, 60, 4, 62, 37, 21, 103, 54, 1, 82,
       97, 62, 99],
    homogeneousCoefficients 8 1
      [63, 7, 95, 29, 84, 99, 5, 21, 68, 83, 5, 95, 42, 84, 84],
    homogeneousCoefficients 6 0
      [44, 62, 99, 108, 78, 78, 70, 0, 71, 84]],
    [homogeneousCoefficients 9 2
      [0, 47, 10, 0, 0, 31, 0, 80, 55, 70, 15, 31, 13, 83, 76, 48, 87, 59]]
  ]

def witness2_22 : Blocks :=
  [
  ]

end CycleQ2SegreModularBasepointData
end

/- Component: continuation_3/SegreModularBasepointChecks2.lean -/
section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
namespace CycleQ2SegreModularBasepointData
open CycleQ2SparseModularPolynomial CycleQ2SegreModularTangentData
def residualExpression2 : Blocks :=
  addBlocks target2 (negBlocks (addBlocks (mulBlocks m00 witness2_00) (addBlocks (mulBlocks m01 witness2_01) (addBlocks (mulBlocks m02 witness2_02) (addBlocks (mulBlocks m10 witness2_10) (addBlocks (mulBlocks m11 witness2_11) (addBlocks (mulBlocks m12 witness2_12) (addBlocks (mulBlocks m20 witness2_20) (addBlocks (mulBlocks m21 witness2_21) (addBlocks (mulBlocks m22 witness2_22) (addBlocks (mulBlocks h hWitness2) (addBlocks (mulBlocks g gWitness2) []))))))))))))

theorem identity2 {R : Type*} [CommRing R] [CharP R 109]
    (x : Fin 5 → R) (z w : R) :
    evalBlocks x z w residualExpression2 = 0 := by
  apply evalBlocks_eq_zero_of_checks x z w 18 8 residualExpression2
  · decide +kernel
  · intro n
    fin_cases n <;> decide +kernel
  · intro n m
    fin_cases n <;> fin_cases m <;> decide +kernel
end CycleQ2SegreModularBasepointData
#print axioms CycleQ2SegreModularBasepointData.identity2
end
