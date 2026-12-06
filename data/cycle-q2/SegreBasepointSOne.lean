import Proposal.SegreTangentCoefficients
import Proposal.SegreBasepointCoefficients

/-! # The basepoint identity for the weighted coordinate s1 -/

set_option Elab.async false

/- Component: continuation_3/SegreModularBasepointData.lean -/
section
/-! Literal finite-field projective basepoint witnesses. No rank or lift is assumed. -/
set_option maxRecDepth 20000
set_option Elab.async false
namespace CycleQ2SegreModularBasepointData
open CycleQ2SparseModularPolynomial
def target1 : Blocks :=
  [
    [[((0,24,0,0,0),1)]]
  ]

def hWitness1 : Blocks :=
  [
    [homogeneousCoefficients 21 0
      [33, 1, 76, 108, 14, 82, 85, 0, 1, 43, 106, 25, 107, 107, 84, 76, 106, 7, 43,
       16, 14, 77, 40, 48, 35, 73, 20, 0, 41, 3, 23, 103, 75, 63, 42, 50, 89, 85,
       17, 107, 25, 24, 52, 78, 92, 89, 83, 5, 60, 70, 87, 39, 20, 24, 68, 84, 61,
       95, 12, 2, 54, 9, 35, 33, 6, 32, 30, 56, 107, 0, 13, 67, 0, 42, 53, 6, 30, 0,
       108, 0, 0, 23, 0, 0, 0],
    homogeneousCoefficients 19 2
      [0, 0, 0, 72, 91, 84, 0, 0, 0, 0, 98, 94, 0, 0, 0, 4, 45, 11, 26, 0, 22, 59,
       68, 83, 0, 48, 3, 7, 28, 80, 0, 12, 87, 40, 28, 106, 92, 51, 99, 0, 100, 105,
       6, 92, 0, 5, 73, 0, 53, 28, 103, 66, 66, 95, 107, 63, 52, 62, 22, 46, 7, 64,
       42, 95, 8, 73, 43, 0, 0, 0],
    homogeneousCoefficients 17 1
      [0, 0, 0, 72, 94, 0, 0, 0, 33, 101, 67, 0, 0, 64, 67, 80, 0, 0, 46, 1, 4, 88,
       31, 55, 65, 95, 0, 104, 94, 9, 39, 0, 0, 64, 68, 39, 50, 54, 98, 71, 30, 30,
       62, 10, 5, 66, 44, 50, 91, 106, 31, 26, 2, 77, 0, 0, 0]],
    [homogeneousCoefficients 20 0
      [1, 43, 106, 23, 51, 86, 93, 44, 37, 66, 1, 82, 32, 80, 40, 63, 83, 13, 31,
       81, 41, 103, 1, 101, 81, 34, 15, 30, 87, 14, 0, 43, 53, 57, 86, 26, 96, 89,
       60, 49, 51, 55, 4, 1, 85, 52, 45, 100, 93, 108, 76, 44, 72, 86, 73, 1, 32, 5,
       12, 1, 40, 8, 9, 81, 9, 68, 90, 0, 17, 0, 15, 0, 2, 0, 0, 0, 0],
    homogeneousCoefficients 18 2
      [0, 0, 0, 44, 107, 0, 0, 0, 0, 107, 59, 35, 0, 105, 49, 60, 43, 39, 48, 89,
       93, 105, 81, 0, 14, 93, 103, 13, 0, 39, 18, 76, 105, 53, 76, 42, 68, 0, 8,
       38, 76, 90, 55, 13, 21, 68, 87, 103, 62, 14, 39, 0, 23, 105, 108, 69, 2, 65,
       49, 0, 0, 0, 0],
    homogeneousCoefficients 16 1
      [0, 0, 0, 43, 16, 0, 0, 0, 20, 31, 15, 0, 25, 91, 19, 31, 0, 102, 63, 14, 17,
       12, 92, 21, 35, 0, 69, 67, 37, 36, 8, 81, 42, 33, 45, 44, 99, 68, 87, 59, 75,
       36, 38, 37, 23, 78, 89, 85, 0, 7, 0]],
    [homogeneousCoefficients 19 0
      [76, 106, 89, 10, 55, 30, 65, 40, 63, 99, 108, 71, 49, 50, 56, 87, 4, 50, 61,
       96, 48, 101, 7, 22, 40, 55, 36, 31, 35, 33, 51, 13, 61, 64, 48, 15, 38, 5,
       68, 92, 93, 9, 13, 71, 72, 86, 103, 30, 69, 30, 67, 98, 57, 76, 34, 107, 88,
       55, 14, 36, 72, 61, 0, 7, 0, 60, 0, 0, 0, 0],
    homogeneousCoefficients 17 2
      [0, 0, 38, 38, 76, 92, 0, 0, 98, 5, 79, 78, 0, 0, 20, 83, 27, 35, 75, 79, 104,
       56, 22, 27, 4, 74, 35, 29, 90, 39, 107, 21, 52, 105, 41, 30, 4, 96, 89, 77,
       38, 46, 36, 4, 83, 73, 81, 98, 32, 94, 49, 0, 43, 43, 0, 0, 0],
    homogeneousCoefficients 15 1
      [0, 0, 0, 43, 67, 0, 51, 97, 108, 69, 0, 6, 77, 93, 108, 41, 50, 27, 3, 26,
       37, 70, 57, 86, 63, 37, 77, 89, 103, 76, 105, 81, 84, 106, 8, 94, 48, 41, 99,
       62, 99, 85, 10, 25, 58]],
    [homogeneousCoefficients 18 0
      [0, 66, 7, 17, 77, 46, 82, 63, 83, 71, 88, 44, 3, 73, 71, 55, 37, 69, 68, 103,
       63, 84, 99, 43, 89, 47, 54, 97, 41, 35, 43, 25, 67, 56, 38, 30, 54, 95, 96,
       105, 34, 43, 43, 79, 58, 88, 36, 56, 40, 49, 77, 62, 47, 31, 35, 27, 0, 42,
       90, 68, 45, 0, 0, 0],
    homogeneousCoefficients 16 2
      [0, 0, 28, 37, 60, 0, 0, 107, 49, 61, 2, 0, 58, 73, 101, 4, 96, 29, 76, 10,
       21, 5, 102, 35, 95, 95, 6, 15, 10, 72, 87, 42, 102, 57, 107, 49, 107, 14, 48,
       53, 42, 57, 88, 74, 76, 2, 91, 91, 0, 0, 0],
    homogeneousCoefficients 14 1
      [0, 0, 28, 84, 12, 42, 17, 58, 72, 41, 49, 33, 34, 82, 71, 79, 82, 66, 2, 104,
       60, 108, 102, 14, 13, 40, 62, 100, 86, 66, 6, 105, 72, 5, 106, 71, 20, 93,
       83, 0]],
    [homogeneousCoefficients 17 0
      [76, 108, 10, 35, 12, 87, 65, 34, 42, 25, 5, 73, 4, 87, 100, 80, 67, 32, 3, 6,
       96, 86, 39, 72, 79, 10, 8, 6, 42, 77, 33, 24, 44, 40, 22, 37, 17, 82, 86, 65,
       96, 34, 55, 34, 3, 41, 24, 70, 102, 9, 91, 69, 73, 45, 4, 0, 0],
    homogeneousCoefficients 15 2
      [0, 0, 108, 40, 90, 0, 0, 67, 104, 92, 0, 53, 51, 78, 106, 14, 0, 86, 79, 70,
       76, 66, 3, 63, 49, 13, 38, 99, 61, 72, 66, 105, 103, 30, 13, 91, 45, 55, 20,
       38, 72, 51, 62, 0, 0],
    homogeneousCoefficients 13 1
      [0, 0, 58, 55, 97, 7, 39, 6, 82, 19, 7, 74, 23, 70, 105, 82, 9, 18, 24, 8, 91,
       64, 78, 100, 69, 95, 72, 1, 34, 42, 49, 56, 40, 93, 0]],
    [homogeneousCoefficients 16 0
      [107, 89, 9, 26, 43, 79, 88, 38, 103, 28, 46, 36, 1, 33, 36, 40, 95, 82, 4,
       63, 50, 94, 46, 40, 38, 103, 3, 98, 98, 97, 8, 18, 55, 83, 12, 57, 94, 31,
       50, 103, 67, 17, 105, 102, 90, 55, 55, 10, 0, 0, 0],
    homogeneousCoefficients 14 2
      [0, 0, 44, 53, 32, 0, 0, 58, 62, 81, 0, 83, 12, 37, 18, 76, 98, 22, 47, 56,
       95, 8, 86, 91, 25, 44, 25, 39, 20, 18, 49, 34, 56, 29, 83, 10, 104, 0, 73, 0],
    homogeneousCoefficients 12 1
      [0, 96, 48, 48, 11, 21, 37, 13, 86, 107, 61, 27, 68, 3, 13, 80, 68, 82, 82,
       40, 47, 98, 3, 92, 49, 25, 87, 96, 19, 100]],
    [homogeneousCoefficients 15 0
      [66, 10, 104, 89, 82, 0, 99, 48, 82, 36, 80, 69, 22, 61, 24, 7, 43, 82, 42,
       21, 7, 63, 34, 61, 23, 3, 11, 35, 101, 86, 35, 93, 73, 27, 23, 107, 50, 16,
       73, 12, 61, 80, 12, 94, 55, 43],
    homogeneousCoefficients 13 2
      [0, 72, 22, 87, 0, 0, 79, 90, 44, 0, 62, 12, 53, 0, 99, 2, 15, 19, 61, 28, 56,
       64, 40, 9, 18, 41, 80, 50, 15, 12, 89, 69, 10, 7, 33],
    homogeneousCoefficients 11 1
      [0, 45, 68, 2, 50, 31, 103, 43, 36, 60, 83, 45, 49, 77, 60, 105, 95, 18, 62,
       94, 25, 78, 7, 35, 11, 16]],
    [homogeneousCoefficients 14 0
      [1, 106, 7, 87, 61, 7, 17, 76, 29, 10, 108, 25, 105, 76, 96, 8, 36, 66, 77,
       20, 104, 3, 68, 51, 100, 106, 86, 51, 53, 52, 29, 5, 62, 70, 24, 102, 62, 87,
       47, 108],
    homogeneousCoefficients 12 2
      [0, 44, 65, 90, 0, 37, 39, 40, 0, 39, 87, 90, 66, 74, 83, 29, 48, 11, 73, 10,
       80, 70, 25, 16, 65, 92, 25, 71, 108, 30],
    homogeneousCoefficients 10 1
      [0, 106, 68, 64, 28, 73, 36, 25, 20, 106, 47, 59, 96, 89, 84, 27, 83, 44, 8,
       49, 67, 26]],
    [homogeneousCoefficients 13 0
      [33, 106, 100, 26, 63, 103, 80, 14, 96, 49, 104, 50, 18, 66, 43, 15, 107, 61,
       56, 76, 24, 101, 88, 74, 28, 101, 18, 63, 100, 36, 106, 96, 24, 51, 79],
    homogeneousCoefficients 11 2
      [38, 66, 15, 15, 98, 8, 6, 70, 40, 100, 53, 79, 67, 18, 20, 107, 18, 4, 21,
       47, 74, 97, 88, 93, 52, 33],
    homogeneousCoefficients 9 1
      [0, 42, 12, 89, 1, 97, 56, 76, 54, 63, 14, 51, 75, 4, 98, 28, 50, 74]],
    [homogeneousCoefficients 12 0
      [3, 106, 16, 53, 82, 93, 3, 41, 61, 30, 85, 24, 33, 53, 16, 14, 93, 60, 57,
       13, 45, 13, 24, 66, 46, 70, 88, 71, 74, 88, 32],
    homogeneousCoefficients 10 2
      [28, 4, 24, 70, 37, 11, 102, 81, 22, 29, 29, 83, 18, 51, 64, 26, 54, 61, 21,
       46, 71, 9],
    homogeneousCoefficients 8 1
      [0, 105, 37, 0, 80, 1, 40, 101, 106, 74, 81, 107, 0, 3, 0]],
    [homogeneousCoefficients 11 0
      [86, 26, 40, 72, 9, 61, 94, 73, 75, 24, 47, 57, 108, 57, 104, 78, 78, 81, 87,
       6, 10, 45, 60, 37, 11, 18],
    homogeneousCoefficients 9 2
      [80, 21, 50, 56, 96, 37, 67, 54, 51, 33, 72, 1, 10, 16, 37, 108, 52, 73],
    [((0,2,3,2,0),88),
    ((0,3,1,3,0),10),
    ((0,1,2,4,0),39),
    ((0,2,0,5,0),63)]],
    [homogeneousCoefficients 10 0
      [106, 58, 90, 77, 93, 69, 43, 95, 90, 42, 49, 13, 77, 16, 5, 10, 42, 88, 40,
       7, 40, 27],
    homogeneousCoefficients 8 2
      [39, 22, 0, 28, 68, 11, 53, 45, 21, 22, 78, 23, 44, 62, 104]],
    [homogeneousCoefficients 9 0
      [0, 74, 101, 0, 107, 76, 107, 15, 9, 106, 51, 48, 81, 36, 63, 18, 97, 18, 47],
    homogeneousCoefficients 7 2
      [78, 25, 92, 24, 67, 13, 31, 83, 73, 102, 4, 100]],
    [homogeneousCoefficients 8 0
      [105, 37, 92, 10, 13, 39, 9, 76, 35, 12, 78, 18, 69, 65, 41],
    homogeneousCoefficients 6 2
      [0, 0, 21, 108, 93, 8, 66, 67, 63]],
    [homogeneousCoefficients 7 0
      [0, 0, 0, 38, 92, 71, 64, 87, 77, 61, 10, 107],
    [((0,1,3,1,0),104),
    ((0,2,1,2,0),101),
    ((0,0,2,3,0),56),
    ((0,1,0,4,0),15)]]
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
def gWitness1 : Blocks :=
  [
    [homogeneousCoefficients 18 0
      [0, 0, 27, 76, 107, 24, 0, 0, 66, 4, 72, 73, 25, 19, 63, 71, 101, 11, 0, 3,
       81, 49, 31, 0, 0, 2, 46, 37, 9, 8, 6, 107, 53, 0, 14, 52, 22, 17, 39, 68, 11,
       1, 103, 6, 46, 97, 27, 23, 98, 42, 46, 13, 52, 10, 23, 96, 57, 3, 30, 44,
       108, 0, 0, 0],
    homogeneousCoefficients 16 2
      [0, 87, 97, 65, 25, 0, 0, 1, 79, 40, 0, 0, 60, 27, 11, 83, 37, 106, 65, 60, 0,
       20, 50, 41, 29, 0, 39, 64, 108, 89, 78, 82, 92, 62, 85, 35, 61, 22, 84, 67,
       81, 61, 106, 46, 25, 2, 72, 49, 0, 0, 0],
    homogeneousCoefficients 14 1
      [0, 3, 86, 92, 0, 37, 0, 90, 85, 0, 1, 53, 16, 0, 0, 58, 72, 41, 63, 75, 57,
       0, 0, 76, 0, 0, 36, 36, 47, 0, 0, 65, 0, 0, 1, 71, 0, 0, 0, 0],
    homogeneousCoefficients 12 0
      [0, 0, 0, 0, 0, 0, 47, 0, 84, 68, 40, 101, 0, 85, 100, 0, 0, 79, 16, 7, 34, 0,
       72, 0, 0, 72, 66, 0, 0, 0, 0]],
    [homogeneousCoefficients 17 0
      [0, 0, 11, 89, 64, 16, 0, 29, 26, 45, 57, 29, 6, 78, 67, 107, 82, 0, 107, 31,
       104, 13, 0, 8, 15, 0, 10, 68, 8, 95, 101, 0, 87, 56, 31, 34, 105, 14, 40,
       106, 45, 47, 66, 104, 72, 67, 50, 108, 86, 88, 41, 61, 57, 57, 38, 74, 0],
    homogeneousCoefficients 15 2
      [0, 72, 17, 27, 0, 0, 22, 10, 66, 99, 0, 68, 70, 107, 70, 55, 25, 14, 72, 0,
       50, 30, 13, 11, 3, 62, 82, 43, 38, 24, 56, 79, 65, 24, 55, 88, 20, 83, 71,
       53, 100, 17, 18, 30, 0],
    homogeneousCoefficients 13 1
      [0, 19, 8, 0, 0, 55, 21, 78, 94, 0, 19, 23, 17, 0, 105, 68, 92, 80, 18, 77, 0,
       39, 102, 0, 74, 11, 74, 101, 0, 58, 0, 52, 26, 0, 0],
    homogeneousCoefficients 11 0
      [0, 0, 0, 0, 0, 46, 26, 80, 104, 61, 54, 0, 102, 63, 0, 33, 74, 108, 45, 0,
       19, 0, 63, 34, 0, 0]],
    [homogeneousCoefficients 16 0
      [0, 0, 10, 86, 60, 44, 0, 31, 104, 6, 40, 25, 63, 96, 62, 77, 5, 74, 108, 35,
       57, 13, 103, 54, 63, 59, 58, 14, 8, 35, 39, 23, 19, 62, 1, 73, 99, 36, 44,
       96, 66, 55, 84, 48, 91, 21, 36, 19, 28, 16, 21],
    homogeneousCoefficients 14 2
      [55, 82, 74, 17, 17, 73, 62, 10, 24, 48, 23, 27, 29, 0, 4, 22, 52, 53, 25, 85,
       36, 1, 11, 79, 0, 41, 56, 16, 99, 28, 84, 9, 72, 69, 55, 6, 101, 3, 57, 81],
    homogeneousCoefficients 12 1
      [0, 102, 44, 17, 86, 26, 108, 60, 102, 65, 80, 100, 8, 78, 98, 88, 98, 5, 25,
       62, 105, 46, 32, 92, 3, 106, 45, 70, 97, 65],
    homogeneousCoefficients 10 0
      [102, 24, 64, 0, 44, 14, 19, 61, 31, 46, 47, 106, 45, 0, 83, 49, 3, 106, 6,
       26, 105, 72],
    homogeneousCoefficients 8 2
      [0, 0, 0, 49, 46, 92, 34, 6, 92, 0, 90, 45, 7, 0, 70]],
    [homogeneousCoefficients 15 0
      [0, 0, 57, 21, 3, 27, 106, 88, 0, 75, 93, 22, 26, 37, 86, 22, 10, 42, 24, 13,
       29, 44, 100, 93, 17, 58, 22, 9, 34, 54, 51, 24, 80, 13, 76, 31, 64, 82, 15,
       62, 50, 97, 91, 26, 34, 0],
    homogeneousCoefficients 13 2
      [14, 102, 32, 91, 32, 61, 52, 66, 15, 67, 74, 97, 55, 52, 93, 100, 108, 72, 3,
       55, 24, 49, 21, 29, 102, 83, 71, 69, 36, 91, 14, 13, 89, 106, 37],
    homogeneousCoefficients 11 1
      [0, 75, 102, 0, 57, 20, 103, 43, 66, 88, 7, 85, 3, 54, 106, 57, 85, 3, 76, 11,
       101, 98, 73, 73, 64, 93],
    homogeneousCoefficients 9 0
      [0, 104, 0, 0, 36, 38, 68, 78, 87, 84, 56, 42, 27, 80, 71, 16, 34, 12, 47],
    homogeneousCoefficients 7 2
      [0, 0, 92, 75, 67, 83, 99, 51, 88, 1, 43, 100]],
    [homogeneousCoefficients 14 0
      [0, 15, 15, 2, 65, 108, 79, 92, 22, 92, 55, 57, 68, 39, 43, 95, 103, 94, 61,
       108, 82, 62, 88, 38, 18, 89, 47, 10, 70, 37, 33, 80, 24, 66, 69, 45, 35, 22,
       55, 0],
    homogeneousCoefficients 12 2
      [105, 5, 48, 19, 34, 35, 103, 7, 42, 27, 73, 42, 88, 47, 102, 101, 31, 91, 79,
       94, 91, 108, 72, 51, 23, 52, 28, 32, 21, 8],
    homogeneousCoefficients 10 1
      [0, 87, 60, 45, 81, 30, 77, 83, 39, 6, 67, 83, 89, 20, 101, 92, 27, 103, 62,
       12, 96, 83],
    homogeneousCoefficients 8 0
      [105, 37, 0, 10, 91, 39, 9, 59, 35, 43, 78, 18, 69, 65, 41],
    homogeneousCoefficients 6 2
      [0, 0, 21, 108, 93, 8, 66, 67, 63]],
    [homogeneousCoefficients 13 0
      [0, 41, 18, 49, 74, 40, 45, 102, 45, 75, 94, 65, 44, 90, 14, 75, 0, 105, 66,
       21, 60, 98, 48, 76, 101, 4, 28, 71, 14, 43, 106, 21, 35, 12, 22],
    homogeneousCoefficients 11 2
      [79, 49, 12, 94, 7, 31, 86, 92, 32, 30, 33, 74, 4, 64, 70, 80, 38, 13, 73,
       102, 61, 81, 62, 105, 6, 25],
    homogeneousCoefficients 9 1
      [0, 67, 5, 20, 77, 12, 53, 54, 38, 36, 38, 9, 34, 42, 81, 18, 59, 35],
    homogeneousCoefficients 7 0
      [0, 0, 0, 38, 92, 71, 64, 87, 77, 61, 10, 107],
    [((0,1,3,1,0),104),
    ((0,2,1,2,0),101),
    ((0,0,2,3,0),56),
    ((0,1,0,4,0),15)]],
    [homogeneousCoefficients 12 0
      [0, 98, 101, 96, 27, 78, 17, 19, 82, 61, 71, 102, 37, 63, 104, 5, 56, 31, 45,
       41, 97, 70, 100, 23, 84, 55, 10, 67, 0, 87, 55],
    homogeneousCoefficients 10 2
      [0, 67, 60, 104, 42, 47, 49, 66, 88, 80, 105, 100, 25, 68, 103, 0, 46, 87, 61,
       4, 71, 30],
    homogeneousCoefficients 8 1
      [0, 4, 72, 0, 29, 108, 69, 8, 3, 35, 28, 2, 0, 106, 0]],
    [homogeneousCoefficients 11 0
      [0, 35, 24, 54, 0, 62, 8, 106, 90, 88, 58, 101, 54, 17, 61, 101, 14, 82, 42,
       80, 80, 106, 51, 41, 60, 48],
    homogeneousCoefficients 9 2
      [60, 63, 59, 0, 75, 90, 42, 63, 92, 103, 41, 84, 76, 99, 54, 84, 30, 99],
    [((0,2,3,2,0),21),
    ((0,3,1,3,0),99),
    ((0,1,2,4,0),70),
    ((0,2,0,5,0),46)]],
    [homogeneousCoefficients 10 0
      [7, 14, 36, 32, 65, 45, 61, 11, 26, 73, 62, 60, 33, 70, 46, 95, 16, 58, 58,
       97, 21, 18],
    homogeneousCoefficients 8 2
      [70, 87, 0, 60, 95, 103, 5, 70, 41, 23, 23, 7, 100, 32, 49]],
    [homogeneousCoefficients 9 0
      [0, 35, 8, 0, 73, 50, 2, 94, 53, 25, 19, 106, 98, 105, 84, 93, 2, 93, 62],
    homogeneousCoefficients 7 2
      [31, 84, 17, 90, 42, 104, 83, 87, 21, 60, 90, 9]],
    [homogeneousCoefficients 8 0
      [4, 72, 17, 99, 96, 70, 100, 33, 74, 97, 31, 91, 40, 44, 68],
    homogeneousCoefficients 6 2
      [0, 0, 88, 1, 16, 101, 43, 42, 46]],
    [homogeneousCoefficients 7 0
      [0, 0, 0, 71, 17, 38, 45, 22, 32, 48, 99, 2],
    [((0,1,3,1,0),5),
    ((0,2,1,2,0),8),
    ((0,0,2,3,0),53),
    ((0,1,0,4,0),94)]]
  ]

def witness1_00 : Blocks :=
  [
    [homogeneousCoefficients 10 2
      [82, 72, 87, 79, 102, 84, 97, 48, 35, 91, 18, 10, 98, 74, 99, 34, 25, 99, 26,
       29, 79, 16],
    homogeneousCoefficients 8 1
      [37, 77, 28, 40, 60, 83, 76, 16, 40, 21, 44, 73, 62, 64, 1],
    homogeneousCoefficients 6 0
      [79, 23, 46, 17, 3, 46, 45, 77, 58, 35]],
    [homogeneousCoefficients 9 2
      [36, 2, 95, 17, 79, 8, 22, 100, 75, 107, 102, 99, 46, 79, 49, 54, 86, 53],
    homogeneousCoefficients 7 1
      [44, 16, 70, 53, 51, 89, 82, 71, 52, 0, 8, 19],
    homogeneousCoefficients 5 0
      [74, 11, 93, 66, 82, 81, 40]],
    [homogeneousCoefficients 8 2
      [32, 67, 18, 88, 10, 76, 86, 36, 9, 51, 30, 107, 42, 42, 80],
    homogeneousCoefficients 6 1
      [28, 29, 107, 35, 78, 18, 95, 99, 95],
    homogeneousCoefficients 4 0
      [39, 67, 81, 85, 12]]
  ]

def witness1_01 : Blocks :=
  [
    [homogeneousCoefficients 10 2
      [52, 36, 99, 42, 82, 60, 55, 29, 42, 64, 12, 44, 101, 48, 31, 2, 91, 77, 60,
       10, 67, 58],
    homogeneousCoefficients 8 1
      [29, 92, 105, 104, 64, 80, 92, 6, 101, 11, 63, 47, 43, 28, 72],
    homogeneousCoefficients 6 0
      [92, 86, 88, 58, 17, 87, 106, 16, 75, 2]],
    [homogeneousCoefficients 9 2
      [53, 51, 30, 29, 61, 20, 103, 56, 28, 85, 72, 86, 96, 26, 82, 1, 106, 24],
    homogeneousCoefficients 7 1
      [95, 60, 55, 29, 53, 47, 41, 37, 95, 56, 80, 67],
    homogeneousCoefficients 5 0
      [23, 43, 25, 78, 9, 30, 104]],
    [homogeneousCoefficients 8 2
      [29, 15, 4, 61, 67, 13, 45, 102, 69, 101, 44, 26, 13, 34, 31],
    homogeneousCoefficients 6 1
      [6, 10, 14, 99, 0, 99, 91, 75, 15],
    [((0,1,3,0,0),92),
    ((0,2,1,1,0),31)]]
  ]

def witness1_02 : Blocks :=
  [
    [homogeneousCoefficients 10 2
      [59, 8, 101, 30, 64, 66, 28, 42, 48, 48, 90, 34, 79, 1, 80, 9, 37, 107, 32,
       91, 23, 74],
    homogeneousCoefficients 8 1
      [96, 60, 39, 100, 76, 15, 64, 86, 7, 40, 91, 9, 69, 9, 50],
    homogeneousCoefficients 6 0
      [53, 48, 74, 6, 18, 106, 42, 102, 75, 2]],
    [homogeneousCoefficients 9 2
      [81, 2, 50, 0, 56, 77, 3, 68, 89, 71, 3, 1, 8, 36, 26, 72, 73, 65],
    homogeneousCoefficients 7 1
      [6, 46, 82, 90, 77, 105, 14, 36, 84, 77, 40, 28],
    homogeneousCoefficients 5 0
      [64, 45, 47, 89, 59, 25, 86]],
    [[((0,0,2,6,0),5)]]
  ]

def witness1_10 : Blocks :=
  [
    [homogeneousCoefficients 10 2
      [82, 50, 96, 91, 89, 57, 38, 40, 50, 5, 57, 58, 36, 11, 87, 9, 82, 18, 72, 97,
       32, 13],
    homogeneousCoefficients 8 1
      [0, 20, 6, 30, 4, 2, 89, 63, 74, 99, 5, 89, 24, 30, 14],
    homogeneousCoefficients 6 0
      [51, 12, 32, 94, 17, 92, 25, 52, 52, 44]],
    [homogeneousCoefficients 9 2
      [105, 5, 11, 62, 83, 85, 89, 49, 4, 87, 63, 71, 43, 73, 45, 54, 72, 93],
    homogeneousCoefficients 7 1
      [27, 106, 15, 26, 102, 86, 87, 40, 32, 56, 5, 44],
    homogeneousCoefficients 5 0
      [0, 52, 0, 46, 12, 44, 63]],
    [homogeneousCoefficients 8 2
      [20, 104, 97, 48, 101, 36, 41, 70, 48, 13, 3, 53, 42, 42, 83],
    homogeneousCoefficients 6 1
      [64, 0, 7, 6, 40, 43, 20, 20, 23],
    homogeneousCoefficients 4 0
      [107, 73, 86, 105, 42]]
  ]

def witness1_11 : Blocks :=
  [
    [homogeneousCoefficients 10 2
      [0, 49, 75, 35, 81, 63, 91, 80, 104, 29, 25, 47, 20, 61, 92, 101, 37, 48, 87,
       102, 68, 52],
    homogeneousCoefficients 8 1
      [22, 54, 38, 85, 17, 74, 9, 28, 38, 76, 56, 85, 53, 100, 59],
    homogeneousCoefficients 6 0
      [55, 11, 94, 9, 102, 72, 8, 94, 34, 96]],
    [homogeneousCoefficients 9 2
      [102, 45, 1, 53, 57, 71, 51, 28, 12, 95, 103, 97, 28, 81, 48, 97, 107, 21],
    homogeneousCoefficients 7 1
      [10, 83, 12, 65, 80, 39, 29, 43, 32, 65, 37, 64],
    homogeneousCoefficients 5 0
      [90, 49, 58, 48, 73, 0, 61]],
    [homogeneousCoefficients 8 2
      [31, 25, 45, 2, 32, 24, 103, 80, 84, 33, 32, 1, 19, 11, 97],
    homogeneousCoefficients 6 1
      [98, 0, 95, 93, 0, 27, 27, 23, 79],
    [((0,1,3,0,0),67),
    ((0,2,1,1,0),13)]]
  ]

def witness1_12 : Blocks :=
  [
    [homogeneousCoefficients 10 2
      [31, 65, 57, 64, 101, 37, 92, 56, 54, 77, 31, 72, 52, 101, 83, 65, 90, 87, 16,
       90, 14, 68],
    homogeneousCoefficients 8 1
      [71, 21, 102, 83, 46, 90, 39, 72, 16, 25, 22, 48, 48, 6, 12],
    homogeneousCoefficients 6 0
      [17, 40, 11, 36, 27, 6, 66, 6, 51, 38]],
    [homogeneousCoefficients 9 2
      [7, 53, 91, 80, 76, 5, 98, 84, 30, 108, 16, 45, 79, 38, 61, 96, 11, 108]]
  ]

def witness1_20 : Blocks :=
  [
    [homogeneousCoefficients 10 2
      [88, 96, 75, 27, 89, 43, 74, 27, 46, 108, 24, 57, 93, 24, 43, 23, 71, 50, 41,
       106, 0, 73],
    homogeneousCoefficients 8 1
      [37, 23, 55, 54, 24, 81, 23, 56, 3, 55, 90, 65, 71, 19, 28],
    homogeneousCoefficients 6 0
      [81, 81, 88, 3, 38, 107, 72, 55, 36, 50]],
    [homogeneousCoefficients 9 2
      [104, 41, 103, 24, 107, 46, 37, 29, 2, 17, 99, 40, 60, 14, 102, 84, 38, 61],
    homogeneousCoefficients 7 1
      [46, 21, 49, 34, 82, 105, 25, 74, 15, 90, 13, 100],
    homogeneousCoefficients 5 0
      [26, 96, 20, 4, 57, 76, 86]],
    [homogeneousCoefficients 8 2
      [25, 30, 27, 84, 45, 60, 41, 25, 84, 58, 64, 103, 56, 0, 23],
    homogeneousCoefficients 6 1
      [19, 0, 20, 32, 98, 41, 89, 86, 46],
    [((0,1,3,0,0),52),
    ((0,2,1,1,0),105),
    ((0,0,2,2,0),28),
    ((0,1,0,3,0),62)]]
  ]

def witness1_21 : Blocks :=
  [
    [homogeneousCoefficients 10 2
      [35, 37, 84, 82, 80, 41, 74, 55, 6, 17, 20, 39, 26, 90, 100, 8, 77, 51, 82,
       59, 105, 104],
    homogeneousCoefficients 8 1
      [16, 41, 53, 45, 42, 68, 12, 91, 4, 16, 15, 12, 81, 64, 88],
    homogeneousCoefficients 6 0
      [103, 57, 50, 37, 74, 58, 53, 89, 66, 105]],
    [homogeneousCoefficients 9 2
      [0, 96, 21, 0, 0, 29, 0, 29, 7, 94, 20, 39, 67, 22, 65, 39, 36, 27]]
  ]

def witness1_22 : Blocks :=
  [
  ]

end CycleQ2SegreModularBasepointData
end

/- Component: continuation_3/SegreModularBasepointChecks1.lean -/
section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
namespace CycleQ2SegreModularBasepointData
open CycleQ2SparseModularPolynomial CycleQ2SegreModularTangentData
def residualExpression1 : Blocks :=
  addBlocks target1 (negBlocks (addBlocks (mulBlocks m00 witness1_00) (addBlocks (mulBlocks m01 witness1_01) (addBlocks (mulBlocks m02 witness1_02) (addBlocks (mulBlocks m10 witness1_10) (addBlocks (mulBlocks m11 witness1_11) (addBlocks (mulBlocks m12 witness1_12) (addBlocks (mulBlocks m20 witness1_20) (addBlocks (mulBlocks m21 witness1_21) (addBlocks (mulBlocks m22 witness1_22) (addBlocks (mulBlocks h hWitness1) (addBlocks (mulBlocks g gWitness1) []))))))))))))

theorem identity1 {R : Type*} [CommRing R] [CharP R 109]
    (x : Fin 5 → R) (z w : R) :
    evalBlocks x z w residualExpression1 = 0 := by
  apply evalBlocks_eq_zero_of_checks x z w 18 8 residualExpression1
  · decide +kernel
  · intro n
    fin_cases n <;> decide +kernel
  · intro n m
    fin_cases n <;> fin_cases m <;> decide +kernel
end CycleQ2SegreModularBasepointData
#print axioms CycleQ2SegreModularBasepointData.identity1
end
