import Proposal.QcrSeedTraceTableNGmp

/-!
# Checked scalar packets for the numerator

The compact quotient circuits follow Astra's generator. Lookup trees are only
hints: every returned wire is checked against its actual gate before use.
-/

set_option autoImplicit false

noncomputable section

namespace QcrSeedTraceTableNPacket

open QcrSeedTraceTableNGmp QcrSeedTraceST QcrSeedTraceKernelCert
open QcrSeedTraceKernelCert.Model
open scoped BigOperators Matrix

inductive IndexTree where
  | nil
  | node (key wire : Nat) (left right : IndexTree)

def IndexTree.find : IndexTree → Nat → Nat
  | .nil, _ => 751
  | .node k v l r, q => if q = k then v else if q < k then l.find q else r.find q

structure ScalarPacket where
  p : Nat
  vals : Nat
  quot : Nat
  ops : Nat
  terms : Nat
  mulIndex : IndexTree
  linIndex : IndexTree
  /-- 80 basis wires, 46 source wires, determinant, adjugate, chart and tangent wires. -/
  basis : Nat
  relations : Nat
  numerator : Nat
  frozen : Nat

def val (pkt : ScalarPacket) (i : Nat) : Nat := Packed.lane 640 i pkt.vals
def qval (pkt : ScalarPacket) (i : Nat) : Nat := Packed.lane 640 i pkt.quot
def op (pkt : ScalarPacket) (i : Nat) : Nat := Packed.lane 40 i pkt.ops
def left (o : Nat) : Nat := Packed.lane 10 0 (o >>> 2)
def right (o : Nat) : Nat := Packed.lane 10 0 (o >>> 12)
def linearTerms (pkt : ScalarPacket) (o : Nat) : List (Nat × Nat) :=
  (List.range (o >>> 20)).map fun j ↦
    let t := Packed.lane 24 (((o >>> 2) &&& 4095) + j) pkt.terms
    (t &&& 127, t >>> 7)

def gateCheck (pkt : ScalarPacket) (i : Nat) : Bool :=
  let o := op pkt i
  if i < 5 then o == 0 else
  if o % 4 == 1 then
    decide (left o < i ∧ right o < i ∧ o >>> 22 < 558) &&
      mulCheck pkt.p (val pkt (left o)) (val pkt (right o))
        (qval pkt (o >>> 22)) (val pkt i)
  else if o % 4 == 2 then
    decide ((linearTerms pkt o).length ≤ 128 ∧
      ∀ t ∈ linearTerms pkt o, t.1 ≤ 127 ∧ t.2 < i) &&
      linearCheck ((linearTerms pkt o).map fun t ↦ (t.1, val pkt t.2)) (val pkt i)
  else false

def arithmeticCheck (pkt : ScalarPacket) : Bool :=
  byteCheck 81 pkt.p &&
  (List.range 751).all (fun i ↦ byteCheck 80 (val pkt i)) &&
  (List.range 558).all (fun i ↦ byteCheck 80 (qval pkt i)) &&
  (List.range 751).all (gateCheck pkt)

noncomputable def value (pkt : ScalarPacket) (i : Nat) : AdjoinRoot (decode 81 pkt.p) :=
  AdjoinRoot.mk _ (decode 80 (val pkt i))

structure Arithmetic (pkt : ScalarPacket) : Prop where
  modulus : ByteBound 81 pkt.p
  values : ∀ i < 751, ByteBound 80 (val pkt i)
  quotients : ∀ i < 558, ByteBound 80 (qval pkt i)
  gates : ∀ i < 751, gateCheck pkt i = true

theorem arithmeticCheck_sound (pkt : ScalarPacket) (h : arithmeticCheck pkt = true) :
    Arithmetic pkt := by
  simp only [arithmeticCheck, Bool.and_eq_true, List.all_eq_true,
    List.mem_range] at h
  exact ⟨byteCheck_sound _ _ h.1.1.1,
    fun i hi ↦ byteCheck_sound _ _ (h.1.1.2 i hi),
    fun i hi ↦ byteCheck_sound _ _ (h.1.2 i hi), h.2⟩

def mulMatches (pkt : ScalarPacket) (a b i : Nat) : Bool :=
  decide (5 ≤ i ∧ i < 751 ∧ op pkt i % 4 = 1 ∧
    left (op pkt i) = a ∧ right (op pkt i) = b)

theorem mulMatches_sound (pkt : ScalarPacket) (h : Arithmetic pkt) (a b i : Nat)
    (hc : mulMatches pkt a b i = true) :
    value pkt a * value pkt b = value pkt i := by
  simp only [mulMatches, decide_eq_true_eq] at hc
  have hg := h.gates i hc.2.1
  simp only [gateCheck, show ¬ i < 5 by omega, ↓reduceIte,
    show (op pkt i % 4 == 1) = true from beq_iff_eq.mpr hc.2.2.1,
    Bool.and_eq_true, decide_eq_true_eq] at hg
  rw [hc.2.2.2.1, hc.2.2.2.2] at hg
  exact mulCheck_root_sound _ _ _ _ _ h.modulus
    (h.values a (by omega)) (h.values b (by omega))
    (h.quotients _ hg.1.2.2) (h.values i hc.2.1) hg.2

def linMatches (pkt : ScalarPacket) (ts : List (Nat × Nat)) (i : Nat) : Bool :=
  decide (5 ≤ i ∧ i < 751 ∧ op pkt i % 4 = 2 ∧ linearTerms pkt (op pkt i) = ts)

theorem linMatches_sound (pkt : ScalarPacket) (h : Arithmetic pkt)
    (ts : List (Nat × Nat)) (i : Nat) (hc : linMatches pkt ts i = true) :
    (ts.map fun t ↦ (t.1 : AdjoinRoot (decode 81 pkt.p)) * value pkt t.2).sum =
      value pkt i := by
  simp only [linMatches, decide_eq_true_eq] at hc
  have hg := h.gates i hc.2.1
  simp only [gateCheck, show ¬ i < 5 by omega, ↓reduceIte,
    show (op pkt i % 4 == 1) = false from beq_eq_false_iff_ne.mpr (by omega),
    show (op pkt i % 4 == 2) = true from beq_iff_eq.mpr hc.2.2.1,
    Bool.false_eq_true, Bool.and_eq_true, decide_eq_true_eq, hc.2.2.2] at hg
  have he := linearCheck_sound _ _ (by simpa using hg.1.1)
    (by
      intro t ht
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
      exact ⟨(hg.1.2 s hs).1, h.values s.2 (by have := (hg.1.2 s hs).2; omega)⟩)
    (h.values i hc.2.1) hg.2
  have hm := congrArg (AdjoinRoot.mk (decode 81 pkt.p)) he
  simpa [value, map_list_sum, List.map_map, Function.comp_def] using hm

abbrev SourcePolynomial := List (Nat × List (Fin 6))

def productExpr : List (Fin 6) → Expr
  | [] => 1
  | i :: is => Expr.var i * productExpr is

def sourceExpr : SourcePolynomial → Expr
  | [] => 0
  | (a, m) :: ps => Expr.num a * productExpr m + sourceExpr ps

-- Share the monomials repeated across the 46 source tables.
private def monomial5555 : List (Fin 6) := [5, 5, 5, 5]
private def monomial4455 : List (Fin 6) := [4, 4, 5, 5]
private def monomial4444 : List (Fin 6) := [4, 4, 4, 4]
private def monomial3355 : List (Fin 6) := [3, 3, 5, 5]
private def monomial3344 : List (Fin 6) := [3, 3, 4, 4]
private def monomial3333 : List (Fin 6) := [3, 3, 3, 3]
private def monomial2555 : List (Fin 6) := [2, 5, 5, 5]
private def monomial2445 : List (Fin 6) := [2, 4, 4, 5]
private def monomial2335 : List (Fin 6) := [2, 3, 3, 5]
private def monomial2255 : List (Fin 6) := [2, 2, 5, 5]
private def monomial2244 : List (Fin 6) := [2, 2, 4, 4]
private def monomial2233 : List (Fin 6) := [2, 2, 3, 3]
private def monomial2225 : List (Fin 6) := [2, 2, 2, 5]
private def monomial2222 : List (Fin 6) := [2, 2, 2, 2]
private def monomial1455 : List (Fin 6) := [1, 4, 5, 5]
private def monomial1444 : List (Fin 6) := [1, 4, 4, 4]
private def monomial1334 : List (Fin 6) := [1, 3, 3, 4]
private def monomial1224 : List (Fin 6) := [1, 2, 2, 4]
private def monomial1155 : List (Fin 6) := [1, 1, 5, 5]
private def monomial1144 : List (Fin 6) := [1, 1, 4, 4]
private def monomial1133 : List (Fin 6) := [1, 1, 3, 3]
private def monomial1125 : List (Fin 6) := [1, 1, 2, 5]
private def monomial1122 : List (Fin 6) := [1, 1, 2, 2]
private def monomial1114 : List (Fin 6) := [1, 1, 1, 4]
private def monomial1111 : List (Fin 6) := [1, 1, 1, 1]
private def monomial0355 : List (Fin 6) := [0, 3, 5, 5]
private def monomial0344 : List (Fin 6) := [0, 3, 4, 4]
private def monomial0333 : List (Fin 6) := [0, 3, 3, 3]
private def monomial0235 : List (Fin 6) := [0, 2, 3, 5]
private def monomial0223 : List (Fin 6) := [0, 2, 2, 3]
private def monomial0134 : List (Fin 6) := [0, 1, 3, 4]
private def monomial0113 : List (Fin 6) := [0, 1, 1, 3]
private def monomial0055 : List (Fin 6) := [0, 0, 5, 5]
private def monomial0044 : List (Fin 6) := [0, 0, 4, 4]
private def monomial0033 : List (Fin 6) := [0, 0, 3, 3]
private def monomial0025 : List (Fin 6) := [0, 0, 2, 5]
private def monomial0022 : List (Fin 6) := [0, 0, 2, 2]
private def monomial0014 : List (Fin 6) := [0, 0, 1, 4]
private def monomial0011 : List (Fin 6) := [0, 0, 1, 1]
private def monomial0003 : List (Fin 6) := [0, 0, 0, 3]
private def monomial0000 : List (Fin 6) := [0, 0, 0, 0]
private def monomial1245 : List (Fin 6) := [1, 2, 4, 5]
private def monomial44 : List (Fin 6) := [4, 4]
private def monomial33 : List (Fin 6) := [3, 3]
private def monomial11 : List (Fin 6) := [1, 1]
private def monomial00 : List (Fin 6) := [0, 0]
private def monomial555 : List (Fin 6) := [5, 5, 5]
private def monomial445 : List (Fin 6) := [4, 4, 5]
private def monomial355 : List (Fin 6) := [3, 5, 5]
private def monomial344 : List (Fin 6) := [3, 4, 4]
private def monomial335 : List (Fin 6) := [3, 3, 5]
private def monomial333 : List (Fin 6) := [3, 3, 3]
private def monomial255 : List (Fin 6) := [2, 5, 5]
private def monomial244 : List (Fin 6) := [2, 4, 4]
private def monomial235 : List (Fin 6) := [2, 3, 5]
private def monomial233 : List (Fin 6) := [2, 3, 3]
private def monomial223 : List (Fin 6) := [2, 2, 3]
private def monomial222 : List (Fin 6) := [2, 2, 2]
private def monomial145 : List (Fin 6) := [1, 4, 5]
private def monomial124 : List (Fin 6) := [1, 2, 4]
private def monomial115 : List (Fin 6) := [1, 1, 5]
private def monomial113 : List (Fin 6) := [1, 1, 3]
private def monomial112 : List (Fin 6) := [1, 1, 2]
private def monomial055 : List (Fin 6) := [0, 5, 5]
private def monomial044 : List (Fin 6) := [0, 4, 4]
private def monomial035 : List (Fin 6) := [0, 3, 5]
private def monomial033 : List (Fin 6) := [0, 3, 3]
private def monomial025 : List (Fin 6) := [0, 2, 5]
private def monomial023 : List (Fin 6) := [0, 2, 3]
private def monomial022 : List (Fin 6) := [0, 2, 2]
private def monomial014 : List (Fin 6) := [0, 1, 4]
private def monomial011 : List (Fin 6) := [0, 1, 1]
private def monomial005 : List (Fin 6) := [0, 0, 5]
private def monomial003 : List (Fin 6) := [0, 0, 3]
private def monomial002 : List (Fin 6) := [0, 0, 2]
private def monomial000 : List (Fin 6) := [0, 0, 0]
private def monomial455 : List (Fin 6) := [4, 5, 5]
private def monomial444 : List (Fin 6) := [4, 4, 4]
private def monomial334 : List (Fin 6) := [3, 3, 4]
private def monomial245 : List (Fin 6) := [2, 4, 5]
private def monomial224 : List (Fin 6) := [2, 2, 4]
private def monomial155 : List (Fin 6) := [1, 5, 5]
private def monomial144 : List (Fin 6) := [1, 4, 4]
private def monomial134 : List (Fin 6) := [1, 3, 4]
private def monomial133 : List (Fin 6) := [1, 3, 3]
private def monomial125 : List (Fin 6) := [1, 2, 5]
private def monomial122 : List (Fin 6) := [1, 2, 2]
private def monomial114 : List (Fin 6) := [1, 1, 4]
private def monomial111 : List (Fin 6) := [1, 1, 1]
private def monomial013 : List (Fin 6) := [0, 1, 3]
private def monomial004 : List (Fin 6) := [0, 0, 4]
private def monomial001 : List (Fin 6) := [0, 0, 1]
private def monomial034 : List (Fin 6) := [0, 3, 4]
private def monomial225 : List (Fin 6) := [2, 2, 5]
private def monomial0 : List (Fin 6) := [0]
private def monomial3 : List (Fin 6) := [3]
private def monomial1 : List (Fin 6) := [1]
private def monomial4 : List (Fin 6) := [4]
private def monomial4555 : List (Fin 6) := [4, 5, 5, 5]
private def monomial4445 : List (Fin 6) := [4, 4, 4, 5]
private def monomial3555 : List (Fin 6) := [3, 5, 5, 5]
private def monomial3455 : List (Fin 6) := [3, 4, 5, 5]
private def monomial3445 : List (Fin 6) := [3, 4, 4, 5]
private def monomial3444 : List (Fin 6) := [3, 4, 4, 4]
private def monomial3345 : List (Fin 6) := [3, 3, 4, 5]
private def monomial3335 : List (Fin 6) := [3, 3, 3, 5]
private def monomial3334 : List (Fin 6) := [3, 3, 3, 4]
private def monomial2455 : List (Fin 6) := [2, 4, 5, 5]
private def monomial2444 : List (Fin 6) := [2, 4, 4, 4]
private def monomial2355 : List (Fin 6) := [2, 3, 5, 5]
private def monomial2345 : List (Fin 6) := [2, 3, 4, 5]
private def monomial2344 : List (Fin 6) := [2, 3, 4, 4]
private def monomial2334 : List (Fin 6) := [2, 3, 3, 4]
private def monomial2333 : List (Fin 6) := [2, 3, 3, 3]
private def monomial2245 : List (Fin 6) := [2, 2, 4, 5]
private def monomial2235 : List (Fin 6) := [2, 2, 3, 5]
private def monomial2234 : List (Fin 6) := [2, 2, 3, 4]
private def monomial2224 : List (Fin 6) := [2, 2, 2, 4]
private def monomial2223 : List (Fin 6) := [2, 2, 2, 3]
private def monomial1555 : List (Fin 6) := [1, 5, 5, 5]
private def monomial1445 : List (Fin 6) := [1, 4, 4, 5]
private def monomial1355 : List (Fin 6) := [1, 3, 5, 5]
private def monomial1344 : List (Fin 6) := [1, 3, 4, 4]
private def monomial1335 : List (Fin 6) := [1, 3, 3, 5]
private def monomial1333 : List (Fin 6) := [1, 3, 3, 3]
private def monomial1255 : List (Fin 6) := [1, 2, 5, 5]
private def monomial1244 : List (Fin 6) := [1, 2, 4, 4]
private def monomial1235 : List (Fin 6) := [1, 2, 3, 5]
private def monomial1234 : List (Fin 6) := [1, 2, 3, 4]
private def monomial1233 : List (Fin 6) := [1, 2, 3, 3]
private def monomial1225 : List (Fin 6) := [1, 2, 2, 5]
private def monomial1223 : List (Fin 6) := [1, 2, 2, 3]
private def monomial1222 : List (Fin 6) := [1, 2, 2, 2]
private def monomial1145 : List (Fin 6) := [1, 1, 4, 5]
private def monomial1135 : List (Fin 6) := [1, 1, 3, 5]
private def monomial1134 : List (Fin 6) := [1, 1, 3, 4]
private def monomial1124 : List (Fin 6) := [1, 1, 2, 4]
private def monomial1123 : List (Fin 6) := [1, 1, 2, 3]
private def monomial1115 : List (Fin 6) := [1, 1, 1, 5]
private def monomial1113 : List (Fin 6) := [1, 1, 1, 3]
private def monomial1112 : List (Fin 6) := [1, 1, 1, 2]
private def monomial0555 : List (Fin 6) := [0, 5, 5, 5]
private def monomial0455 : List (Fin 6) := [0, 4, 5, 5]
private def monomial0445 : List (Fin 6) := [0, 4, 4, 5]
private def monomial0444 : List (Fin 6) := [0, 4, 4, 4]
private def monomial0345 : List (Fin 6) := [0, 3, 4, 5]
private def monomial0335 : List (Fin 6) := [0, 3, 3, 5]
private def monomial0334 : List (Fin 6) := [0, 3, 3, 4]
private def monomial0255 : List (Fin 6) := [0, 2, 5, 5]
private def monomial0245 : List (Fin 6) := [0, 2, 4, 5]
private def monomial0244 : List (Fin 6) := [0, 2, 4, 4]
private def monomial0234 : List (Fin 6) := [0, 2, 3, 4]
private def monomial0233 : List (Fin 6) := [0, 2, 3, 3]
private def monomial0225 : List (Fin 6) := [0, 2, 2, 5]
private def monomial0224 : List (Fin 6) := [0, 2, 2, 4]
private def monomial0222 : List (Fin 6) := [0, 2, 2, 2]
private def monomial0155 : List (Fin 6) := [0, 1, 5, 5]
private def monomial0145 : List (Fin 6) := [0, 1, 4, 5]
private def monomial0144 : List (Fin 6) := [0, 1, 4, 4]
private def monomial0135 : List (Fin 6) := [0, 1, 3, 5]
private def monomial0133 : List (Fin 6) := [0, 1, 3, 3]
private def monomial0125 : List (Fin 6) := [0, 1, 2, 5]
private def monomial0124 : List (Fin 6) := [0, 1, 2, 4]
private def monomial0123 : List (Fin 6) := [0, 1, 2, 3]
private def monomial0122 : List (Fin 6) := [0, 1, 2, 2]
private def monomial0115 : List (Fin 6) := [0, 1, 1, 5]
private def monomial0114 : List (Fin 6) := [0, 1, 1, 4]
private def monomial0112 : List (Fin 6) := [0, 1, 1, 2]
private def monomial0111 : List (Fin 6) := [0, 1, 1, 1]
private def monomial0045 : List (Fin 6) := [0, 0, 4, 5]
private def monomial0035 : List (Fin 6) := [0, 0, 3, 5]
private def monomial0034 : List (Fin 6) := [0, 0, 3, 4]
private def monomial0024 : List (Fin 6) := [0, 0, 2, 4]
private def monomial0023 : List (Fin 6) := [0, 0, 2, 3]
private def monomial0015 : List (Fin 6) := [0, 0, 1, 5]
private def monomial0013 : List (Fin 6) := [0, 0, 1, 3]
private def monomial0012 : List (Fin 6) := [0, 0, 1, 2]
private def monomial0005 : List (Fin 6) := [0, 0, 0, 5]
private def monomial0004 : List (Fin 6) := [0, 0, 0, 4]
private def monomial0002 : List (Fin 6) := [0, 0, 0, 2]
private def monomial0001 : List (Fin 6) := [0, 0, 0, 1]
private def monomial1345 : List (Fin 6) := [1, 3, 4, 5]

noncomputable def source0 : SourcePolynomial := [(99, monomial5555), (23, monomial4455), (103, monomial4444), (13, monomial3355), (95, monomial3344), (2, monomial3333), (108, monomial2555), (104, monomial2445), (106, monomial2335), (81, monomial2255), (19, monomial2244), (10, monomial2233), (2, monomial2225), (96, monomial2222), (6, monomial1455), (3, monomial1444), (1, monomial1334), (6, monomial1224), (23, monomial1155), (97, monomial1144), (95, monomial1133), (104, monomial1125), (19, monomial1122), (3, monomial1114), (103, monomial1111), (108, monomial0355), (6, monomial0344), (8, monomial0333), (108, monomial0235), (106, monomial0223), (5, monomial0134), (6, monomial0113), (13, monomial0055), (95, monomial0044), (8, monomial0033), (106, monomial0025), (10, monomial0022), (1, monomial0014), (95, monomial0011), (8, monomial0003), (2, monomial0000)]
noncomputable def source1 : SourcePolynomial := [(20, monomial5555), (106, monomial4455), (95, monomial4444), (1, monomial3355), (108, monomial3344), (9, monomial3333), (108, monomial2555), (1, monomial2445), (6, monomial2335), (107, monomial2255), (32, monomial2244), (108, monomial2225), (91, monomial2222), (103, monomial1455), (106, monomial1444), (1, monomial1334), (108, monomial1245), (6, monomial1224), (106, monomial1155), (86, monomial1144), (108, monomial1133), (1, monomial1125), (32, monomial1122), (106, monomial1114), (95, monomial1111), (5, monomial0355), (6, monomial0344), (5, monomial0333), (103, monomial0223), (4, monomial0134), (6, monomial0113), (1, monomial0055), (108, monomial0044), (18, monomial0033), (6, monomial0025), (1, monomial0014), (108, monomial0011), (5, monomial0003), (9, monomial0000)]
noncomputable def source2 : SourcePolynomial := [(93, monomial5555), (86, monomial4455), (99, monomial4444), (9, monomial3355), (77, monomial3344), (71, monomial3333), (1, monomial2555), (1, monomial2445), (106, monomial2335), (17, monomial2255), (15, monomial2244), (47, monomial2233), (107, monomial2222), (2, monomial1455), (1, monomial1444), (108, monomial1334), (5, monomial1245), (103, monomial1224), (86, monomial1155), (89, monomial1144), (77, monomial1133), (1, monomial1125), (15, monomial1122), (1, monomial1114), (99, monomial1111), (106, monomial0355), (103, monomial0344), (103, monomial0333), (4, monomial0235), (5, monomial0223), (103, monomial0113), (9, monomial0055), (77, monomial0044), (33, monomial0033), (106, monomial0025), (47, monomial0022), (108, monomial0014), (77, monomial0011), (103, monomial0003), (71, monomial0000)]
noncomputable def source3 : SourcePolynomial := [(4, monomial5555), (10, monomial4455), (4, monomial4444), (103, monomial3355), (104, monomial3344), (106, monomial3333), (104, monomial2555), (5, monomial2445), (107, monomial2335), (107, monomial2255), (96, monomial2244), (92, monomial2233), (104, monomial2225), (6, monomial2222), (106, monomial1455), (105, monomial1444), (103, monomial1334), (2, monomial1224), (10, monomial1155), (8, monomial1144), (104, monomial1133), (5, monomial1125), (96, monomial1122), (105, monomial1114), (4, monomial1111), (2, monomial0355), (1, monomial0344), (98, monomial0333), (106, monomial0235), (107, monomial0223), (107, monomial0134), (1, monomial0113), (103, monomial0055), (104, monomial0044), (102, monomial0033), (107, monomial0025), (92, monomial0022), (103, monomial0014), (104, monomial0011), (98, monomial0003), (106, monomial0000)]
noncomputable def source4 : SourcePolynomial := [(2, monomial5555), (8, monomial4455), (12, monomial4444), (2, monomial3355), (29, monomial3344), (21, monomial3333), (5, monomial2555), (105, monomial2445), (1, monomial2335), (105, monomial2255), (92, monomial2244), (91, monomial2233), (4, monomial2225), (5, monomial2222), (5, monomial1455), (2, monomial1444), (2, monomial1334), (106, monomial1245), (1, monomial1224), (8, monomial1155), (22, monomial1144), (29, monomial1133), (105, monomial1125), (92, monomial1122), (2, monomial1114), (12, monomial1111), (2, monomial0355), (2, monomial0344), (10, monomial0333), (107, monomial0223), (108, monomial0134), (2, monomial0113), (2, monomial0055), (29, monomial0044), (42, monomial0033), (1, monomial0025), (91, monomial0022), (2, monomial0014), (29, monomial0011), (10, monomial0003), (21, monomial0000)]
noncomputable def source5 : SourcePolynomial := [(107, monomial44), (108, monomial33), (2, monomial11), (1, monomial00)]
noncomputable def source6 : SourcePolynomial := [(1, monomial555), (1, monomial445), (3, monomial355), (6, monomial344), (106, monomial335), (6, monomial333), (34, monomial255), (30, monomial244), (105, monomial235), (94, monomial233), (104, monomial223), (101, monomial222), (5, monomial145), (97, monomial124), (1, monomial115), (6, monomial113), (30, monomial112), (91, monomial055), (64, monomial044), (4, monomial035), (43, monomial033), (6, monomial025), (10, monomial023), (15, monomial022), (2, monomial014), (64, monomial011), (106, monomial005), (18, monomial003), (94, monomial002), (43, monomial000)]
noncomputable def source7 : SourcePolynomial := [(107, monomial455), (108, monomial444), (18, monomial355), (45, monomial344), (1, monomial334), (66, monomial333), (104, monomial245), (103, monomial235), (6, monomial224), (94, monomial223), (46, monomial155), (40, monomial144), (107, monomial134), (64, monomial133), (107, monomial125), (79, monomial122), (106, monomial114), (45, monomial113), (40, monomial111), (106, monomial055), (103, monomial044), (91, monomial033), (4, monomial025), (5, monomial022), (12, monomial013), (103, monomial011), (1, monomial004), (66, monomial003), (64, monomial001), (103, monomial000)]
noncomputable def source8 : SourcePolynomial := [(63, monomial455), (69, monomial444), (3, monomial355), (6, monomial344), (45, monomial334), (6, monomial333), (2, monomial245), (105, monomial235), (30, monomial224), (104, monomial223), (2, monomial155), (3, monomial144), (108, monomial133), (5, monomial125), (103, monomial122), (69, monomial114), (6, monomial113), (1, monomial111), (91, monomial055), (64, monomial044), (97, monomial034), (43, monomial033), (6, monomial025), (15, monomial022), (2, monomial014), (64, monomial011), (45, monomial004), (18, monomial003), (108, monomial001), (43, monomial000)]
noncomputable def source9 : SourcePolynomial := [(45, monomial555), (107, monomial455), (63, monomial445), (108, monomial444), (18, monomial335), (1, monomial334), (3, monomial255), (104, monomial245), (1, monomial244), (106, monomial233), (34, monomial225), (6, monomial224), (46, monomial155), (4, monomial145), (40, monomial144), (64, monomial133), (107, monomial125), (5, monomial124), (79, monomial122), (63, monomial115), (106, monomial114), (1, monomial112), (40, monomial111), (103, monomial035), (4, monomial023), (12, monomial013), (18, monomial005), (1, monomial004), (106, monomial002), (64, monomial001)]
noncomputable def source10 : SourcePolynomial := [(104, monomial555), (5, monomial445), (107, monomial355), (108, monomial344), (107, monomial335), (11, monomial333), (105, monomial255), (83, monomial244), (3, monomial235), (75, monomial233), (94, monomial225), (2, monomial223), (24, monomial222), (2, monomial134), (4, monomial124), (5, monomial115), (108, monomial113), (83, monomial112), (12, monomial055), (10, monomial044), (106, monomial035), (14, monomial033), (4, monomial025), (105, monomial023), (34, monomial022), (12, monomial014), (10, monomial011), (107, monomial005), (33, monomial003), (75, monomial002), (12, monomial000)]
noncomputable def source11 : SourcePolynomial := [(3, monomial455), (4, monomial444), (97, monomial355), (99, monomial344), (6, monomial334), (97, monomial333), (105, monomial235), (107, monomial224), (75, monomial223), (89, monomial155), (93, monomial144), (97, monomial134), (10, monomial133), (99, monomial125), (26, monomial122), (12, monomial114), (99, monomial113), (93, monomial111), (2, monomial055), (1, monomial044), (2, monomial034), (76, monomial033), (106, monomial025), (107, monomial022), (107, monomial014), (107, monomial013), (1, monomial011), (6, monomial004), (95, monomial003), (10, monomial001), (98, monomial000)]
noncomputable def source12 : SourcePolynomial := [(20, monomial455), (16, monomial444), (107, monomial355), (108, monomial344), (99, monomial334), (11, monomial333), (10, monomial245), (3, monomial235), (83, monomial224), (2, monomial223), (106, monomial155), (97, monomial144), (2, monomial134), (103, monomial133), (2, monomial122), (16, monomial114), (108, monomial113), (105, monomial111), (12, monomial055), (10, monomial044), (2, monomial034), (14, monomial033), (4, monomial025), (34, monomial022), (12, monomial014), (107, monomial013), (10, monomial011), (99, monomial004), (33, monomial003), (103, monomial001), (12, monomial000)]
noncomputable def source13 : SourcePolynomial := [(16, monomial555), (3, monomial455), (20, monomial445), (4, monomial444), (97, monomial335), (6, monomial334), (94, monomial255), (5, monomial244), (107, monomial233), (105, monomial225), (107, monomial224), (104, monomial222), (89, monomial155), (103, monomial145), (93, monomial144), (10, monomial133), (99, monomial125), (26, monomial122), (20, monomial115), (12, monomial114), (5, monomial112), (93, monomial111), (4, monomial035), (2, monomial034), (106, monomial023), (107, monomial013), (97, monomial005), (6, monomial004), (107, monomial002), (10, monomial001)]
noncomputable def source14 : SourcePolynomial := [(5, monomial555), (105, monomial445), (107, monomial355), (107, monomial344), (1, monomial335), (99, monomial333), (101, monomial255), (75, monomial244), (73, monomial233), (12, monomial225), (2, monomial223), (20, monomial222), (106, monomial145), (1, monomial134), (2, monomial124), (105, monomial115), (107, monomial113), (75, monomial112), (105, monomial055), (51, monomial044), (25, monomial033), (107, monomial025), (105, monomial023), (36, monomial022), (105, monomial014), (51, monomial011), (1, monomial005), (79, monomial003), (73, monomial002), (25, monomial000)]
noncomputable def source15 : SourcePolynomial := [(104, monomial455), (107, monomial444), (4, monomial355), (58, monomial344), (107, monomial334), (84, monomial333), (3, monomial245), (2, monomial235), (108, monomial224), (73, monomial223), (93, monomial155), (65, monomial144), (4, monomial134), (51, monomial133), (8, monomial125), (34, monomial122), (103, monomial114), (58, monomial113), (61, monomial111), (2, monomial055), (2, monomial044), (1, monomial034), (30, monomial033), (107, monomial022), (108, monomial014), (105, monomial013), (2, monomial011), (107, monomial004), (84, monomial003), (51, monomial001), (10, monomial000)]
noncomputable def source16 : SourcePolynomial := [(16, monomial455), (48, monomial444), (107, monomial355), (107, monomial344), (58, monomial334), (99, monomial333), (101, monomial245), (75, monomial224), (2, monomial223), (5, monomial155), (6, monomial144), (1, monomial134), (2, monomial133), (106, monomial125), (1, monomial122), (44, monomial114), (107, monomial113), (2, monomial111), (105, monomial055), (51, monomial044), (4, monomial034), (25, monomial033), (107, monomial025), (36, monomial022), (105, monomial014), (108, monomial013), (51, monomial011), (58, monomial004), (79, monomial003), (2, monomial001), (25, monomial000)]
noncomputable def source17 : SourcePolynomial := [(8, monomial555), (104, monomial455), (16, monomial445), (107, monomial444), (4, monomial335), (107, monomial334), (15, monomial255), (3, monomial245), (105, monomial244), (1, monomial233), (101, monomial225), (108, monomial224), (4, monomial222), (93, monomial155), (10, monomial145), (65, monomial144), (51, monomial133), (8, monomial125), (106, monomial124), (34, monomial122), (16, monomial115), (103, monomial114), (105, monomial112), (61, monomial111), (4, monomial035), (1, monomial034), (105, monomial013), (4, monomial005), (107, monomial004), (1, monomial002), (51, monomial001)]
noncomputable def source18 : SourcePolynomial := [(107, monomial0)]
noncomputable def source19 : SourcePolynomial := [(107, monomial3), (105, monomial1)]
noncomputable def source20 : SourcePolynomial := [(105, monomial4), (107, monomial0)]
noncomputable def source21 : SourcePolynomial := [(105, monomial1)]
noncomputable def source22 : SourcePolynomial := [(91, monomial5555), (44, monomial4455), (28, monomial4444), (87, monomial3355), (74, monomial3344), (58, monomial3333), (31, monomial2555), (49, monomial2445), (106, monomial2335), (89, monomial2255), (43, monomial2244), (80, monomial2233), (92, monomial2225), (77, monomial2222), (105, monomial1455), (45, monomial1444), (29, monomial1334), (19, monomial1245), (51, monomial1224), (44, monomial1155), (56, monomial1144), (74, monomial1133), (49, monomial1125), (43, monomial1122), (45, monomial1114), (28, monomial1111), (70, monomial0355), (85, monomial0344), (59, monomial0333), (37, monomial0235), (45, monomial0223), (85, monomial0113), (87, monomial0055), (74, monomial0044), (7, monomial0033), (106, monomial0025), (80, monomial0022), (29, monomial0014), (74, monomial0011), (59, monomial0003), (58, monomial0000)]
noncomputable def source23 : SourcePolynomial := [(74, monomial5555), (57, monomial4455), (40, monomial4444), (81, monomial3355), (25, monomial3344), (25, monomial3333), (83, monomial2555), (79, monomial2445), (24, monomial2335), (106, monomial2255), (86, monomial2244), (61, monomial2233), (104, monomial2225), (32, monomial2222), (10, monomial1455), (80, monomial1444), (97, monomial1334), (64, monomial1224), (57, monomial1155), (80, monomial1144), (25, monomial1133), (79, monomial1125), (86, monomial1122), (80, monomial1114), (40, monomial1111), (72, monomial0355), (22, monomial0344), (36, monomial0333), (54, monomial0235), (69, monomial0223), (36, monomial0134), (22, monomial0113), (81, monomial0055), (25, monomial0044), (68, monomial0033), (24, monomial0025), (61, monomial0022), (97, monomial0014), (25, monomial0011), (36, monomial0003), (25, monomial0000)]
noncomputable def source24 : SourcePolynomial := [(7, monomial5555), (47, monomial4455), (98, monomial4444), (71, monomial3355), (106, monomial3344), (84, monomial3333), (60, monomial2555), (53, monomial2445), (91, monomial2335), (47, monomial2255), (85, monomial2244), (80, monomial2233), (66, monomial2225), (4, monomial2222), (68, monomial1455), (48, monomial1444), (104, monomial1334), (54, monomial1245), (5, monomial1224), (47, monomial1155), (14, monomial1144), (106, monomial1133), (53, monomial1125), (85, monomial1122), (48, monomial1114), (98, monomial1111), (55, monomial0355), (29, monomial0344), (30, monomial0333), (59, monomial0223), (18, monomial0134), (29, monomial0113), (71, monomial0055), (106, monomial0044), (59, monomial0033), (91, monomial0025), (80, monomial0022), (104, monomial0014), (106, monomial0011), (30, monomial0003), (84, monomial0000)]
noncomputable def source25 : SourcePolynomial := []
noncomputable def source26 : SourcePolynomial := [(89, monomial5555), (63, monomial4455), (17, monomial4444), (56, monomial3355), (103, monomial3344), (38, monomial3333), (92, monomial2555), (105, monomial2445), (41, monomial2335), (30, monomial2255), (33, monomial2244), (26, monomial2233), (85, monomial2225), (42, monomial2222), (96, monomial1455), (18, monomial1444), (44, monomial1334), (81, monomial1245), (57, monomial1224), (63, monomial1155), (34, monomial1144), (103, monomial1133), (105, monomial1125), (33, monomial1122), (18, monomial1114), (17, monomial1111), (98, monomial0355), (73, monomial0344), (23, monomial0333), (43, monomial0235), (68, monomial0223), (73, monomial0113), (56, monomial0055), (103, monomial0044), (76, monomial0033), (41, monomial0025), (26, monomial0022), (44, monomial0014), (103, monomial0011), (23, monomial0003), (38, monomial0000)]
noncomputable def source27 : SourcePolynomial := [(91, monomial5555), (30, monomial4455), (11, monomial4444), (90, monomial3355), (77, monomial3344), (11, monomial3333), (27, monomial2555), (38, monomial2445), (90, monomial2335), (61, monomial2255), (47, monomial2244), (54, monomial2233), (77, monomial2225), (66, monomial2222), (62, monomial1455), (6, monomial1444), (87, monomial1334), (50, monomial1224), (30, monomial1155), (22, monomial1144), (77, monomial1133), (38, monomial1125), (47, monomial1122), (6, monomial1114), (11, monomial1111), (6, monomial0355), (7, monomial0344), (82, monomial0333), (104, monomial0235), (43, monomial0223), (33, monomial0134), (7, monomial0113), (90, monomial0055), (77, monomial0044), (93, monomial0033), (90, monomial0025), (54, monomial0022), (87, monomial0014), (77, monomial0011), (82, monomial0003), (11, monomial0000)]
noncomputable def source28 : SourcePolynomial := [(24, monomial5555), (54, monomial4455), (55, monomial4444), (78, monomial3355), (96, monomial3344), (93, monomial3333), (49, monomial2555), (48, monomial2445), (89, monomial2335), (67, monomial2255), (5, monomial2244), (88, monomial2233), (3, monomial2225), (31, monomial2222), (51, monomial1455), (89, monomial1444), (28, monomial1334), (104, monomial1245), (65, monomial1224), (54, monomial1155), (34, monomial1144), (96, monomial1133), (48, monomial1125), (5, monomial1122), (89, monomial1114), (55, monomial1111), (46, monomial0355), (54, monomial0344), (99, monomial0333), (6, monomial0223), (71, monomial0134), (54, monomial0113), (78, monomial0055), (96, monomial0044), (77, monomial0033), (89, monomial0025), (88, monomial0022), (28, monomial0014), (96, monomial0011), (99, monomial0003), (93, monomial0000)]
noncomputable def source29 : SourcePolynomial := [(1, monomial44), (108, monomial11)]
noncomputable def source30 : SourcePolynomial := [(3, monomial355), (6, monomial344), (6, monomial333), (105, monomial235), (104, monomial223), (6, monomial113), (91, monomial055), (64, monomial044), (43, monomial033), (6, monomial025), (15, monomial022), (2, monomial014), (64, monomial011), (18, monomial003), (43, monomial000)]
noncomputable def source31 : SourcePolynomial := [(107, monomial355), (108, monomial344), (11, monomial333), (3, monomial235), (2, monomial223), (2, monomial134), (108, monomial113), (12, monomial055), (10, monomial044), (14, monomial033), (4, monomial025), (34, monomial022), (12, monomial014), (10, monomial011), (33, monomial003), (12, monomial000)]
noncomputable def source32 : SourcePolynomial := [(107, monomial355), (107, monomial344), (99, monomial333), (2, monomial223), (1, monomial134), (107, monomial113), (105, monomial055), (51, monomial044), (25, monomial033), (107, monomial025), (36, monomial022), (105, monomial014), (51, monomial011), (79, monomial003), (25, monomial000)]
noncomputable def source33 : SourcePolynomial := [(107, monomial0)]
noncomputable def source34 : SourcePolynomial := [(60, monomial5555), (96, monomial4555), (8, monomial4455), (85, monomial4445), (88, monomial4444), (40, monomial3555), (1, monomial3455), (42, monomial3445), (58, monomial3444), (10, monomial3355), (8, monomial3345), (108, monomial3344), (29, monomial3335), (1, monomial3334), (22, monomial3333), (59, monomial2555), (14, monomial2455), (76, monomial2445), (91, monomial2444), (106, monomial2355), (25, monomial2345), (54, monomial2344), (69, monomial2335), (37, monomial2334), (30, monomial2333), (27, monomial2255), (53, monomial2245), (16, monomial2244), (71, monomial2235), (58, monomial2234), (44, monomial2233), (102, monomial2225), (48, monomial2224), (100, monomial2223), (42, monomial2222), (10, monomial1555), (40, monomial1455), (1, monomial1445), (22, monomial1444), (10, monomial1355), (38, monomial1344), (24, monomial1335), (83, monomial1334), (89, monomial1333), (40, monomial1255), (56, monomial1245), (47, monomial1244), (74, monomial1235), (75, monomial1234), (70, monomial1233), (97, monomial1225), (40, monomial1224), (3, monomial1223), (80, monomial1222), (80, monomial1155), (16, monomial1145), (91, monomial1144), (67, monomial1135), (24, monomial1134), (108, monomial1133), (50, monomial1125), (74, monomial1124), (35, monomial1123), (62, monomial1122), (36, monomial1115), (33, monomial1114), (10, monomial1113), (83, monomial1112), (4, monomial1111), (61, monomial0555), (35, monomial0455), (36, monomial0445), (55, monomial0444), (31, monomial0355), (9, monomial0345), (46, monomial0344), (31, monomial0335), (45, monomial0334), (11, monomial0333), (62, monomial0255), (27, monomial0245), (41, monomial0244), (29, monomial0235), (61, monomial0234), (35, monomial0233), (52, monomial0225), (54, monomial0224), (26, monomial0223), (42, monomial0222), (107, monomial0155), (104, monomial0145), (11, monomial0144), (94, monomial0135), (6, monomial0134), (59, monomial0133), (55, monomial0125), (29, monomial0124), (61, monomial0123), (90, monomial0122), (108, monomial0115), (95, monomial0114), (85, monomial0113), (75, monomial0112), (108, monomial0111), (49, monomial0045), (91, monomial0044), (26, monomial0035), (95, monomial0034), (26, monomial0033), (50, monomial0025), (62, monomial0024), (90, monomial0023), (31, monomial0022), (89, monomial0015), (36, monomial0014), (67, monomial0013), (72, monomial0012), (27, monomial0011), (24, monomial0005), (96, monomial0004), (89, monomial0003), (64, monomial0002), (91, monomial0001), (3, monomial0000)]
noncomputable def source35 : SourcePolynomial := [(38, monomial5555), (64, monomial4555), (79, monomial4455), (44, monomial4445), (5, monomial4444), (21, monomial3555), (43, monomial3455), (12, monomial3445), (101, monomial3444), (23, monomial3355), (88, monomial3345), (68, monomial3344), (76, monomial3335), (84, monomial3334), (37, monomial3333), (38, monomial2555), (56, monomial2455), (47, monomial2445), (11, monomial2444), (10, monomial2355), (15, monomial2345), (30, monomial2344), (64, monomial2335), (101, monomial2334), (43, monomial2333), (43, monomial2255), (107, monomial2245), (68, monomial2244), (108, monomial2235), (104, monomial2234), (44, monomial2233), (20, monomial2225), (9, monomial2224), (84, monomial2223), (107, monomial2222), (4, monomial1555), (78, monomial1455), (61, monomial1445), (52, monomial1444), (32, monomial1355), (44, monomial1345), (76, monomial1344), (79, monomial1335), (31, monomial1334), (105, monomial1333), (79, monomial1255), (97, monomial1245), (76, monomial1244), (70, monomial1235), (56, monomial1234), (10, monomial1233), (82, monomial1225), (45, monomial1224), (75, monomial1223), (46, monomial1222), (18, monomial1155), (17, monomial1145), (1, monomial1144), (44, monomial1135), (25, monomial1134), (79, monomial1133), (63, monomial1125), (67, monomial1124), (79, monomial1123), (95, monomial1122), (92, monomial1115), (59, monomial1114), (105, monomial1113), (46, monomial1112), (107, monomial1111), (107, monomial0555), (42, monomial0455), (94, monomial0445), (46, monomial0444), (61, monomial0355), (38, monomial0345), (83, monomial0344), (71, monomial0335), (77, monomial0334), (81, monomial0333), (107, monomial0255), (30, monomial0245), (6, monomial0244), (61, monomial0235), (34, monomial0234), (54, monomial0233), (37, monomial0225), (94, monomial0224), (59, monomial0223), (14, monomial0222), (46, monomial0155), (8, monomial0145), (3, monomial0144), (34, monomial0135), (60, monomial0134), (96, monomial0133), (87, monomial0125), (48, monomial0124), (11, monomial0123), (104, monomial0122), (101, monomial0115), (55, monomial0114), (54, monomial0113), (27, monomial0112), (41, monomial0111), (40, monomial0055), (59, monomial0045), (76, monomial0044), (44, monomial0035), (20, monomial0034), (21, monomial0033), (56, monomial0025), (1, monomial0024), (104, monomial0023), (71, monomial0022), (52, monomial0015), (66, monomial0014), (44, monomial0013), (53, monomial0012), (78, monomial0011), (35, monomial0005), (75, monomial0004), (95, monomial0003), (9, monomial0002), (8, monomial0001)]
noncomputable def source36 : SourcePolynomial := [(34, monomial5555), (15, monomial4555), (65, monomial4455), (87, monomial4445), (1, monomial4444), (100, monomial3455), (5, monomial3445), (46, monomial3444), (81, monomial3355), (68, monomial3345), (61, monomial3344), (83, monomial3335), (56, monomial3334), (74, monomial3333), (31, monomial2555), (60, monomial2455), (95, monomial2445), (10, monomial2444), (29, monomial2355), (61, monomial2345), (8, monomial2344), (40, monomial2335), (67, monomial2334), (21, monomial2333), (38, monomial2255), (86, monomial2245), (67, monomial2244), (68, monomial2235), (78, monomial2234), (68, monomial2233), (108, monomial2225), (17, monomial2224), (41, monomial2223), (89, monomial2222), (12, monomial1555), (51, monomial1455), (36, monomial1445), (93, monomial1444), (85, monomial1355), (15, monomial1345), (103, monomial1344), (90, monomial1335), (76, monomial1334), (61, monomial1333), (61, monomial1255), (2, monomial1245), (42, monomial1244), (89, monomial1235), (93, monomial1234), (35, monomial1233), (56, monomial1225), (23, monomial1224), (64, monomial1223), (106, monomial1222), (61, monomial1155), (103, monomial1145), (73, monomial1144), (31, monomial1135), (37, monomial1134), (96, monomial1133), (5, monomial1125), (66, monomial1124), (21, monomial1123), (1, monomial1122), (5, monomial1115), (43, monomial1114), (64, monomial1112), (105, monomial0555), (62, monomial0455), (18, monomial0445), (31, monomial0444), (102, monomial0355), (52, monomial0345), (104, monomial0344), (2, monomial0335), (5, monomial0334), (96, monomial0333), (8, monomial0255), (67, monomial0245), (53, monomial0244), (77, monomial0235), (85, monomial0234), (53, monomial0233), (97, monomial0225), (95, monomial0224), (104, monomial0223), (74, monomial0222), (59, monomial0155), (96, monomial0145), (7, monomial0144), (61, monomial0135), (18, monomial0134), (42, monomial0133), (63, monomial0125), (57, monomial0124), (23, monomial0123), (67, monomial0122), (63, monomial0115), (65, monomial0114), (50, monomial0113), (57, monomial0112), (81, monomial0055), (10, monomial0045), (6, monomial0044), (102, monomial0035), (38, monomial0034), (91, monomial0033), (54, monomial0025), (73, monomial0024), (102, monomial0023), (91, monomial0022), (88, monomial0015), (89, monomial0014), (74, monomial0013), (107, monomial0012), (86, monomial0011), (94, monomial0005), (20, monomial0004), (98, monomial0003), (61, monomial0002), (6, monomial0001), (5, monomial0000)]
noncomputable def source37 : SourcePolynomial := [(8, monomial5555), (85, monomial4555), (62, monomial4455), (51, monomial4445), (6, monomial4444), (40, monomial3555), (75, monomial3455), (67, monomial3445), (86, monomial3444), (75, monomial3355), (94, monomial3345), (32, monomial3344), (68, monomial3335), (56, monomial3334), (54, monomial3333), (8, monomial2555), (52, monomial2455), (20, monomial2445), (71, monomial2444), (47, monomial2355), (81, monomial2345), (60, monomial2344), (83, monomial2335), (21, monomial2334), (3, monomial2333), (50, monomial2255), (36, monomial2245), (86, monomial2244), (32, monomial2235), (108, monomial2234), (94, monomial2233), (9, monomial2225), (74, monomial2224), (63, monomial2223), (69, monomial2222), (45, monomial1555), (101, monomial1455), (93, monomial1445), (28, monomial1444), (53, monomial1355), (59, monomial1345), (82, monomial1344), (32, monomial1335), (12, monomial1334), (49, monomial1255), (27, monomial1245), (105, monomial1244), (22, monomial1235), (80, monomial1234), (19, monomial1233), (60, monomial1225), (58, monomial1224), (38, monomial1223), (95, monomial1222), (92, monomial1155), (63, monomial1145), (76, monomial1144), (59, monomial1135), (34, monomial1134), (37, monomial1133), (74, monomial1125), (93, monomial1124), (81, monomial1123), (32, monomial1122), (18, monomial1115), (80, monomial1114), (86, monomial1113), (41, monomial1112), (91, monomial1111), (72, monomial0555), (17, monomial0455), (81, monomial0445), (22, monomial0444), (54, monomial0355), (44, monomial0345), (90, monomial0344), (103, monomial0335), (23, monomial0334), (104, monomial0333), (42, monomial0255), (30, monomial0245), (101, monomial0244), (28, monomial0235), (26, monomial0234), (17, monomial0233), (70, monomial0225), (32, monomial0224), (14, monomial0223), (86, monomial0222), (64, monomial0155), (63, monomial0145), (31, monomial0144), (90, monomial0135), (81, monomial0134), (34, monomial0133), (79, monomial0125), (66, monomial0124), (53, monomial0123), (19, monomial0122), (17, monomial0115), (34, monomial0114), (17, monomial0113), (43, monomial0112), (95, monomial0111), (35, monomial0055), (73, monomial0045), (63, monomial0044), (13, monomial0035), (56, monomial0034), (50, monomial0033), (79, monomial0025), (55, monomial0024), (59, monomial0023), (17, monomial0022), (107, monomial0015), (13, monomial0014), (62, monomial0013), (22, monomial0012), (93, monomial0011), (38, monomial0005), (63, monomial0004), (21, monomial0003), (41, monomial0002), (60, monomial0001), (42, monomial0000)]
noncomputable def source38 : SourcePolynomial := [(12, monomial5555), (88, monomial4555), (50, monomial4455), (32, monomial4445), (88, monomial4444), (32, monomial3555), (1, monomial3455), (35, monomial3445), (35, monomial3444), (67, monomial3355), (55, monomial3345), (63, monomial3344), (94, monomial3335), (105, monomial3334), (48, monomial3333), (96, monomial2555), (96, monomial2455), (18, monomial2445), (50, monomial2444), (82, monomial2355), (84, monomial2345), (70, monomial2344), (33, monomial2335), (29, monomial2334), (40, monomial2333), (33, monomial2255), (47, monomial2245), (82, monomial2244), (83, monomial2235), (11, monomial2234), (48, monomial2233), (15, monomial2225), (96, monomial2224), (80, monomial2223), (59, monomial1555), (26, monomial1455), (108, monomial1445), (85, monomial1444), (59, monomial1355), (66, monomial1345), (51, monomial1344), (11, monomial1335), (37, monomial1334), (25, monomial1333), (46, monomial1255), (100, monomial1245), (91, monomial1244), (2, monomial1235), (32, monomial1234), (92, monomial1233), (101, monomial1225), (54, monomial1224), (88, monomial1223), (60, monomial1222), (73, monomial1155), (106, monomial1145), (93, monomial1144), (76, monomial1135), (24, monomial1134), (76, monomial1133), (60, monomial1125), (97, monomial1124), (12, monomial1123), (9, monomial1122), (13, monomial1115), (65, monomial1114), (7, monomial1113), (61, monomial1112), (40, monomial1111), (73, monomial0555), (68, monomial0455), (91, monomial0445), (35, monomial0444), (68, monomial0355), (36, monomial0345), (95, monomial0344), (101, monomial0335), (51, monomial0334), (37, monomial0333), (32, monomial0255), (34, monomial0245), (100, monomial0244), (47, monomial0234), (49, monomial0233), (67, monomial0225), (5, monomial0224), (21, monomial0223), (47, monomial0222), (93, monomial0155), (97, monomial0145), (18, monomial0144), (74, monomial0135), (106, monomial0134), (73, monomial0133), (23, monomial0125), (4, monomial0124), (72, monomial0123), (33, monomial0122), (49, monomial0115), (81, monomial0114), (100, monomial0113), (91, monomial0112), (46, monomial0111), (96, monomial0055), (96, monomial0045), (15, monomial0044), (72, monomial0035), (75, monomial0034), (40, monomial0033), (92, monomial0025), (96, monomial0024), (90, monomial0023), (15, monomial0022), (89, monomial0015), (72, monomial0014), (99, monomial0013), (81, monomial0012), (67, monomial0011), (28, monomial0005), (92, monomial0004), (52, monomial0003), (63, monomial0002), (98, monomial0001)]
noncomputable def source39 : SourcePolynomial := [(34, monomial5555), (22, monomial4555), (92, monomial4455), (40, monomial4445), (20, monomial4444), (62, monomial3555), (95, monomial3455), (57, monomial3445), (43, monomial3444), (15, monomial3355), (63, monomial3345), (14, monomial3344), (10, monomial3335), (51, monomial3334), (49, monomial3333), (72, monomial2555), (101, monomial2455), (11, monomial2445), (60, monomial2444), (53, monomial2355), (108, monomial2345), (98, monomial2344), (48, monomial2335), (39, monomial2334), (36, monomial2333), (99, monomial2255), (68, monomial2245), (54, monomial2244), (102, monomial2235), (79, monomial2234), (43, monomial2233), (3, monomial2225), (107, monomial2224), (89, monomial2223), (69, monomial2222), (37, monomial1555), (51, monomial1455), (20, monomial1445), (40, monomial1444), (62, monomial1355), (17, monomial1345), (91, monomial1344), (31, monomial1335), (29, monomial1334), (95, monomial1333), (20, monomial1255), (28, monomial1245), (64, monomial1244), (21, monomial1235), (47, monomial1234), (66, monomial1233), (7, monomial1225), (30, monomial1224), (90, monomial1223), (72, monomial1222), (62, monomial1155), (104, monomial1145), (43, monomial1144), (19, monomial1135), (90, monomial1134), (89, monomial1133), (105, monomial1125), (15, monomial1124), (5, monomial1123), (101, monomial1122), (59, monomial1115), (41, monomial1114), (44, monomial1112), (93, monomial0555), (16, monomial0455), (40, monomial0445), (51, monomial0444), (107, monomial0355), (77, monomial0345), (32, monomial0344), (60, monomial0335), (87, monomial0334), (65, monomial0333), (52, monomial0255), (91, monomial0245), (90, monomial0244), (80, monomial0235), (92, monomial0234), (101, monomial0233), (101, monomial0225), (24, monomial0224), (71, monomial0223), (61, monomial0222), (18, monomial0155), (72, monomial0145), (67, monomial0144), (15, monomial0135), (6, monomial0134), (31, monomial0133), (34, monomial0125), (33, monomial0124), (21, monomial0123), (30, monomial0122), (101, monomial0115), (4, monomial0114), (101, monomial0113), (103, monomial0112), (20, monomial0055), (35, monomial0045), (69, monomial0044), (10, monomial0035), (39, monomial0034), (65, monomial0033), (6, monomial0025), (44, monomial0024), (73, monomial0023), (9, monomial0022), (21, monomial0015), (75, monomial0014), (15, monomial0013), (74, monomial0012), (58, monomial0011), (33, monomial0005), (105, monomial0004), (88, monomial0003), (52, monomial0002), (45, monomial0001), (62, monomial0000)]
noncomputable def source40 : SourcePolynomial := [(1, monomial5555), (107, monomial4555), (53, monomial4455), (79, monomial4445), (70, monomial4444), (49, monomial3555), (63, monomial3455), (71, monomial3445), (59, monomial3444), (22, monomial3355), (106, monomial3345), (82, monomial3344), (7, monomial3335), (72, monomial3334), (9, monomial3333), (104, monomial2555), (107, monomial2455), (100, monomial2445), (103, monomial2444), (14, monomial2355), (86, monomial2345), (50, monomial2344), (51, monomial2335), (78, monomial2334), (2, monomial2333), (50, monomial2255), (93, monomial2245), (66, monomial2244), (38, monomial2235), (27, monomial2234), (33, monomial2233), (52, monomial2225), (31, monomial2224), (3, monomial2223), (67, monomial2222), (32, monomial1555), (26, monomial1455), (38, monomial1445), (97, monomial1444), (77, monomial1355), (65, monomial1345), (83, monomial1344), (2, monomial1335), (100, monomial1334), (98, monomial1333), (34, monomial1255), (72, monomial1245), (51, monomial1244), (72, monomial1235), (53, monomial1234), (108, monomial1233), (36, monomial1224), (12, monomial1223), (8, monomial1222), (106, monomial1155), (47, monomial1145), (42, monomial1144), (39, monomial1135), (72, monomial1134), (105, monomial1133), (48, monomial1125), (46, monomial1124), (69, monomial1123), (82, monomial1122), (78, monomial1115), (74, monomial1114), (71, monomial1113), (85, monomial1112), (7, monomial1111), (54, monomial0555), (89, monomial0455), (46, monomial0445), (87, monomial0444), (18, monomial0355), (96, monomial0345), (13, monomial0344), (73, monomial0335), (108, monomial0334), (51, monomial0333), (17, monomial0255), (42, monomial0245), (62, monomial0244), (28, monomial0235), (50, monomial0234), (105, monomial0233), (94, monomial0225), (82, monomial0224), (107, monomial0223), (31, monomial0222), (4, monomial0155), (61, monomial0145), (1, monomial0144), (21, monomial0135), (50, monomial0134), (25, monomial0133), (93, monomial0125), (66, monomial0124), (4, monomial0123), (35, monomial0122), (54, monomial0115), (56, monomial0114), (29, monomial0113), (105, monomial0112), (101, monomial0111), (87, monomial0055), (71, monomial0045), (78, monomial0044), (38, monomial0035), (28, monomial0034), (15, monomial0033), (99, monomial0025), (66, monomial0024), (22, monomial0023), (22, monomial0022), (77, monomial0015), (3, monomial0014), (103, monomial0013), (92, monomial0012), (40, monomial0011), (86, monomial0005), (98, monomial0004), (49, monomial0003), (70, monomial0002), (23, monomial0001), (63, monomial0000)]
noncomputable def source41 : SourcePolynomial := [(44, monomial5555), (78, monomial4555), (6, monomial4455), (63, monomial4445), (44, monomial4444), (74, monomial3555), (20, monomial3455), (106, monomial3445), (32, monomial3444), (65, monomial3355), (46, monomial3345), (18, monomial3344), (36, monomial3335), (10, monomial3334), (107, monomial3333), (22, monomial2555), (102, monomial2455), (108, monomial2445), (31, monomial2444), (24, monomial2355), (38, monomial2345), (16, monomial2344), (52, monomial2335), (53, monomial2334), (29, monomial2333), (104, monomial2255), (9, monomial2245), (88, monomial2244), (40, monomial2235), (89, monomial2234), (108, monomial2233), (8, monomial2225), (57, monomial2224), (34, monomial2223), (94, monomial2222), (55, monomial1555), (32, monomial1455), (48, monomial1445), (21, monomial1444), (46, monomial1355), (65, monomial1345), (14, monomial1344), (18, monomial1335), (86, monomial1334), (56, monomial1333), (69, monomial1255), (14, monomial1245), (41, monomial1244), (60, monomial1235), (16, monomial1233), (62, monomial1225), (76, monomial1224), (15, monomial1223), (40, monomial1222), (46, monomial1155), (8, monomial1145), (71, monomial1144), (15, monomial1135), (54, monomial1134), (43, monomial1133), (4, monomial1125), (71, monomial1124), (14, monomial1123), (103, monomial1122), (5, monomial1115), (74, monomial1114), (96, monomial1113), (46, monomial1112), (30, monomial1111), (94, monomial0555), (28, monomial0455), (57, monomial0445), (31, monomial0444), (40, monomial0355), (58, monomial0345), (8, monomial0344), (45, monomial0335), (66, monomial0334), (93, monomial0333), (55, monomial0255), (2, monomial0245), (51, monomial0244), (82, monomial0235), (24, monomial0234), (21, monomial0233), (44, monomial0225), (107, monomial0224), (94, monomial0223), (37, monomial0222), (12, monomial0155), (103, monomial0145), (101, monomial0144), (83, monomial0135), (63, monomial0134), (87, monomial0133), (70, monomial0125), (106, monomial0124), (3, monomial0123), (73, monomial0122), (17, monomial0115), (29, monomial0114), (58, monomial0113), (2, monomial0112), (30, monomial0111), (95, monomial0055), (103, monomial0045), (67, monomial0044), (11, monomial0035), (77, monomial0034), (105, monomial0033), (22, monomial0025), (70, monomial0024), (58, monomial0023), (28, monomial0022), (86, monomial0015), (86, monomial0014), (94, monomial0013), (57, monomial0012), (38, monomial0011), (58, monomial0005), (32, monomial0004), (108, monomial0003), (26, monomial0002), (90, monomial0001)]
noncomputable def source42 : SourcePolynomial := [(70, monomial5555), (22, monomial4555), (104, monomial4455), (55, monomial4445), (99, monomial4444), (54, monomial3555), (90, monomial3445), (15, monomial3444), (34, monomial3355), (17, monomial3345), (34, monomial3344), (6, monomial3335), (19, monomial3334), (74, monomial3333), (41, monomial2555), (19, monomial2455), (76, monomial2445), (86, monomial2444), (66, monomial2355), (104, monomial2345), (12, monomial2344), (55, monomial2335), (4, monomial2334), (90, monomial2333), (100, monomial2255), (84, monomial2245), (74, monomial2244), (28, monomial2235), (29, monomial2234), (79, monomial2233), (63, monomial2225), (96, monomial2224), (93, monomial2223), (93, monomial2222), (16, monomial1555), (68, monomial1455), (94, monomial1445), (14, monomial1444), (73, monomial1355), (86, monomial1345), (63, monomial1344), (36, monomial1335), (89, monomial1334), (36, monomial1333), (16, monomial1255), (45, monomial1245), (23, monomial1244), (25, monomial1235), (67, monomial1234), (103, monomial1233), (30, monomial1225), (19, monomial1224), (65, monomial1223), (40, monomial1222), (13, monomial1155), (101, monomial1145), (66, monomial1144), (51, monomial1135), (101, monomial1134), (61, monomial1133), (45, monomial1125), (52, monomial1124), (37, monomial1123), (23, monomial1122), (2, monomial1115), (67, monomial1114), (99, monomial1112), (95, monomial0555), (9, monomial0455), (72, monomial0445), (40, monomial0444), (49, monomial0355), (91, monomial0345), (102, monomial0344), (48, monomial0335), (97, monomial0334), (39, monomial0333), (78, monomial0255), (32, monomial0245), (78, monomial0244), (21, monomial0235), (41, monomial0234), (65, monomial0233), (76, monomial0225), (42, monomial0224), (5, monomial0223), (76, monomial0222), (94, monomial0155), (83, monomial0145), (90, monomial0144), (82, monomial0135), (40, monomial0134), (40, monomial0133), (8, monomial0125), (20, monomial0124), (19, monomial0123), (36, monomial0122), (71, monomial0115), (23, monomial0114), (64, monomial0113), (15, monomial0112), (77, monomial0055), (103, monomial0045), (63, monomial0044), (72, monomial0035), (19, monomial0034), (79, monomial0033), (37, monomial0025), (17, monomial0024), (78, monomial0023), (17, monomial0022), (84, monomial0015), (25, monomial0014), (56, monomial0013), (73, monomial0012), (86, monomial0011), (3, monomial0005), (33, monomial0004), (57, monomial0003), (87, monomial0002), (4, monomial0001), (59, monomial0000)]
noncomputable def source43 : SourcePolynomial := [(2, monomial5555), (97, monomial4555), (41, monomial4455), (47, monomial4445), (59, monomial4444), (99, monomial3555), (92, monomial3455), (95, monomial3445), (20, monomial3444), (39, monomial3355), (81, monomial3345), (88, monomial3344), (36, monomial3335), (85, monomial3334), (8, monomial3333), (77, monomial2555), (95, monomial2455), (52, monomial2445), (11, monomial2444), (56, monomial2355), (28, monomial2345), (54, monomial2344), (5, monomial2335), (46, monomial2334), (15, monomial2333), (16, monomial2255), (90, monomial2245), (36, monomial2244), (48, monomial2235), (22, monomial2234), (63, monomial2233), (8, monomial2225), (16, monomial2224), (3, monomial2223), (10, monomial2222), (88, monomial1555), (18, monomial1455), (41, monomial1445), (107, monomial1444), (14, monomial1355), (60, monomial1345), (42, monomial1344), (108, monomial1335), (95, monomial1334), (99, monomial1255), (104, monomial1245), (92, monomial1244), (96, monomial1235), (24, monomial1234), (107, monomial1233), (91, monomial1225), (25, monomial1224), (86, monomial1223), (44, monomial1222), (98, monomial1155), (87, monomial1145), (44, monomial1144), (8, monomial1135), (90, monomial1134), (67, monomial1133), (61, monomial1125), (27, monomial1124), (107, monomial1123), (106, monomial1122), (108, monomial1115), (59, monomial1114), (20, monomial1113), (100, monomial1112), (23, monomial1111), (59, monomial0555), (59, monomial0455), (80, monomial0445), (20, monomial0444), (41, monomial0355), (11, monomial0345), (10, monomial0344), (48, monomial0335), (100, monomial0334), (8, monomial0333), (18, monomial0255), (98, monomial0245), (87, monomial0244), (83, monomial0235), (39, monomial0234), (19, monomial0233), (31, monomial0225), (67, monomial0224), (68, monomial0223), (48, monomial0222), (47, monomial0155), (84, monomial0145), (53, monomial0144), (105, monomial0135), (50, monomial0134), (2, monomial0133), (103, monomial0125), (95, monomial0124), (8, monomial0123), (48, monomial0122), (75, monomial0115), (72, monomial0114), (89, monomial0113), (41, monomial0112), (18, monomial0111), (108, monomial0055), (87, monomial0045), (25, monomial0044), (75, monomial0035), (62, monomial0034), (22, monomial0033), (108, monomial0025), (78, monomial0024), (64, monomial0023), (49, monomial0022), (52, monomial0015), (97, monomial0014), (79, monomial0013), (53, monomial0012), (1, monomial0011), (43, monomial0005), (46, monomial0004), (107, monomial0003), (17, monomial0002), (86, monomial0001), (18, monomial0000)]
noncomputable def source44 : SourcePolynomial := [(48, monomial5555), (55, monomial4555), (70, monomial4455), (55, monomial4445), (88, monomial4444), (1, monomial3555), (8, monomial3455), (95, monomial3445), (68, monomial3444), (107, monomial3355), (56, monomial3345), (42, monomial3344), (69, monomial3335), (70, monomial3334), (54, monomial3333), (21, monomial2555), (85, monomial2455), (34, monomial2445), (49, monomial2444), (73, monomial2355), (80, monomial2345), (15, monomial2344), (103, monomial2335), (16, monomial2334), (66, monomial2333), (15, monomial2255), (41, monomial2245), (3, monomial2244), (19, monomial2235), (70, monomial2234), (84, monomial2233), (1, monomial2225), (20, monomial2224), (37, monomial2223), (49, monomial2222), (11, monomial1555), (22, monomial1455), (92, monomial1445), (91, monomial1444), (83, monomial1355), (100, monomial1345), (10, monomial1344), (74, monomial1335), (74, monomial1334), (44, monomial1255), (95, monomial1245), (76, monomial1244), (92, monomial1235), (76, monomial1234), (10, monomial1233), (59, monomial1225), (24, monomial1224), (74, monomial1223), (98, monomial1222), (34, monomial1155), (101, monomial1145), (66, monomial1144), (78, monomial1135), (2, monomial1134), (46, monomial1133), (94, monomial1125), (24, monomial1124), (61, monomial1123), (105, monomial1122), (9, monomial1115), (43, monomial1114), (105, monomial1113), (61, monomial1112), (54, monomial1111), (16, monomial0555), (40, monomial0455), (42, monomial0445), (101, monomial0444), (44, monomial0355), (49, monomial0345), (20, monomial0344), (92, monomial0335), (73, monomial0334), (101, monomial0333), (56, monomial0255), (16, monomial0245), (93, monomial0244), (58, monomial0235), (60, monomial0234), (7, monomial0233), (51, monomial0225), (60, monomial0224), (33, monomial0223), (64, monomial0222), (100, monomial0155), (2, monomial0145), (57, monomial0144), (86, monomial0135), (26, monomial0134), (18, monomial0133), (99, monomial0125), (15, monomial0124), (13, monomial0123), (101, monomial0122), (105, monomial0115), (66, monomial0114), (3, monomial0113), (106, monomial0112), (98, monomial0111), (67, monomial0055), (56, monomial0045), (43, monomial0044), (16, monomial0035), (58, monomial0034), (70, monomial0033), (56, monomial0025), (42, monomial0024), (66, monomial0023), (94, monomial0022), (78, monomial0015), (61, monomial0014), (45, monomial0013), (106, monomial0012), (92, monomial0011), (30, monomial0005), (48, monomial0004), (66, monomial0003), (107, monomial0002), (4, monomial0001)]
noncomputable def source45 : SourcePolynomial := [(33, monomial5555), (2, monomial4555), (57, monomial4455), (42, monomial4445), (10, monomial4444), (26, monomial3555), (92, monomial3455), (41, monomial3445), (46, monomial3444), (48, monomial3355), (27, monomial3345), (87, monomial3344), (90, monomial3335), (96, monomial3334), (59, monomial3333), (2, monomial2555), (75, monomial2455), (84, monomial2445), (81, monomial2444), (97, monomial2355), (79, monomial2345), (87, monomial2344), (64, monomial2335), (43, monomial2334), (53, monomial2333), (89, monomial2255), (47, monomial2245), (19, monomial2244), (90, monomial2235), (66, monomial2234), (9, monomial2233), (88, monomial2225), (42, monomial2224), (37, monomial2223), (21, monomial2222), (36, monomial1555), (79, monomial1455), (25, monomial1445), (48, monomial1444), (62, monomial1355), (97, monomial1345), (90, monomial1344), (65, monomial1335), (7, monomial1334), (32, monomial1333), (70, monomial1255), (98, monomial1245), (54, monomial1244), (90, monomial1235), (95, monomial1234), (87, monomial1233), (16, monomial1225), (64, monomial1224), (11, monomial1223), (23, monomial1222), (6, monomial1155), (35, monomial1145), (18, monomial1144), (54, monomial1135), (45, monomial1134), (9, monomial1133), (59, monomial1124), (91, monomial1123), (70, monomial1122), (52, monomial1115), (5, monomial1114), (26, monomial1112), (33, monomial0555), (29, monomial0455), (15, monomial0445), (48, monomial0444), (32, monomial0355), (39, monomial0345), (67, monomial0344), (85, monomial0335), (67, monomial0334), (88, monomial0333), (77, monomial0255), (53, monomial0244), (104, monomial0235), (30, monomial0234), (101, monomial0233), (106, monomial0225), (56, monomial0224), (91, monomial0223), (48, monomial0222), (99, monomial0155), (18, monomial0145), (28, monomial0144), (103, monomial0135), (98, monomial0134), (7, monomial0133), (47, monomial0125), (55, monomial0124), (6, monomial0123), (23, monomial0122), (65, monomial0114), (87, monomial0113), (28, monomial0112), (75, monomial0055), (83, monomial0045), (50, monomial0044), (72, monomial0034), (19, monomial0033), (67, monomial0025), (80, monomial0024), (83, monomial0023), (38, monomial0022), (12, monomial0015), (37, monomial0014), (5, monomial0013), (63, monomial0012), (44, monomial0011), (44, monomial0005), (49, monomial0004), (101, monomial0003), (99, monomial0002), (79, monomial0001), (34, monomial0000)]

def sources (k : Fin 46) : SourcePolynomial :=
  ![source0, source1, source2, source3, source4, source5, source6, source7, source8, source9, source10, source11, source12, source13, source14, source15, source16, source17, source18, source19, source20, source21, source22, source23, source24, source25, source26, source27, source28, source29, source30, source31, source32, source33, source34, source35, source36, source37, source38, source39, source40, source41, source42, source43, source44, source45] k

def sourceAt (k : Fin 46) : Expr :=
  if h : k.val < 6 then QcrSeedTraceCert28.signedCurveExpr ⟨k.val, h⟩
  else if h : k.val < 22 then jacobianSource
    ⟨(k.val - 6) / 4, by omega⟩ ⟨(k.val - 6) % 4, Nat.mod_lt _ (by decide)⟩
  else if h : k.val < 34 then rhsSource
    ⟨(k.val - 22) / 4, by omega⟩ ⟨(k.val - 22) % 4, Nat.mod_lt _ (by decide)⟩
  else liftSource ⟨(k.val - 34) / 6, by omega⟩
    ⟨(k.val - 34) % 6, Nat.mod_lt _ (by decide)⟩

private theorem exp6_add (a b : Monomial6) : exp6 (addExp6 a b) = exp6 a + exp6 b := by
  ext i
  change (((a + 1) * (b + 1) - 1 + 1).factorization (coordinatePrime i)) = _
  have hpos : 0 < (a + 1) * (b + 1) := Nat.mul_pos (Nat.succ_pos a) (Nat.succ_pos b)
  rw [Nat.sub_add_cancel hpos,
    Nat.factorization_mul (by omega) (by omega)]
  rfl

private theorem exp6_zero : exp6 zeroMonomial6 = 0 := by
  ext i
  simp [exp6, zeroMonomial6]

private theorem sparsePoly6_cons (a : Monomial6) (c : ℕ) (p : Sparse6) :
    sparsePoly6 ((a, c) :: p) = MvPolynomial.monomial (exp6 a) (c : K) + sparsePoly6 p := rfl

private theorem sparsePoly6_append (p q : Sparse6) :
    sparsePoly6 (p ++ q) = sparsePoly6 p + sparsePoly6 q := by
  simp [sparsePoly6]

private theorem sparsePoly6_compressAux6 (a : Monomial6) (c : ℕ) (p : Sparse6) :
    sparsePoly6 (compressAux6 a c p) = MvPolynomial.monomial (exp6 a) (c : K) + sparsePoly6 p := by
  induction p generalizing a c with
  | nil => simp [compressAux6, sparsePoly6]
  | cons t p ih =>
    rcases t with ⟨b, d⟩
    by_cases hab : a = b
    · subst b
      simp [compressAux6, sparsePoly6_cons, ih, map_add, Nat.cast_add, add_assoc]
    · simp [compressAux6, hab, sparsePoly6_cons, ih]

private theorem sparsePoly6_compress6 (p : Sparse6) : sparsePoly6 (compress6 p) = sparsePoly6 p := by
  cases p with
  | nil => rfl
  | cons t p => exact sparsePoly6_compressAux6 t.1 t.2 p

private theorem sparsePoly6_mergeTerms6 (n : ℕ) (p q : Sparse6) :
    sparsePoly6 (mergeTerms6 n p q) = sparsePoly6 p + sparsePoly6 q := by
  induction n generalizing p q with
  | zero => exact sparsePoly6_append p q
  | succ n ih =>
    cases p with
    | nil => simp [mergeTerms6, sparsePoly6]
    | cons a p =>
      cases q with
      | nil => simp [mergeTerms6, sparsePoly6]
      | cons b q =>
        rcases a with ⟨a, c⟩
        rcases b with ⟨b, d⟩
        simp only [mergeTerms6]
        split <;> simp [sparsePoly6_cons, ih, add_assoc, add_left_comm]

private theorem sparsePoly6_sortTerms6 (n : ℕ) (p : Sparse6) :
    sparsePoly6 (sortTerms6 n p) = sparsePoly6 p := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    simp only [sortTerms6]
    split
    · rfl
    · rw [sparsePoly6_mergeTerms6, ih, ih, ← sparsePoly6_append, List.take_append_drop]

private theorem sparsePoly6_normalize6 (p : Sparse6) :
    sparsePoly6 (normalize6 p) = sparsePoly6 p := by
  rw [normalize6, sparsePoly6_compress6, sparsePoly6_sortTerms6]

private theorem nat_neg_cast (n : ℕ) : ((109 - n % 109 : ℕ) : K) = -(n : K) := by
  rw [Nat.cast_sub (Nat.le_of_lt (Nat.mod_lt n (by decide))), ZMod.natCast_mod]
  have hz : ((109 : ℕ) : K) = 0 := ZMod.natCast_self 109
  rw [hz, zero_sub]

private theorem sparsePoly6_neg (p : Sparse6) : sparsePoly6 (sparseNeg6 p) = -sparsePoly6 p := by
  simp [sparseNeg6, sparsePoly6, List.map_map, Function.comp_def, List.sum_neg, nat_neg_cast]

private theorem sparsePoly6_mul (p q : Sparse6) :
    sparsePoly6 (sparseMul6 p q) = sparsePoly6 p * sparsePoly6 q := by
  induction p with
  | nil => simp [sparseMul6, sparsePoly6]
  | cons t p ih =>
    rcases t with ⟨a, c⟩
    simp only [sparseMul6, List.flatMap_cons, sparsePoly6_append, sparsePoly6_cons]
    change sparsePoly6 (q.map (fun b ↦ (addExp6 a b.1, c * b.2))) +
      sparsePoly6 (sparseMul6 p q) = _
    rw [ih]
    suffices sparsePoly6 (q.map (fun b ↦ (addExp6 a b.1, c * b.2))) =
        MvPolynomial.monomial (exp6 a) (c : K) * sparsePoly6 q by rw [this, add_mul]
    clear ih
    induction q with
    | nil => simp [sparsePoly6]
    | cons t q ihq =>
      rcases t with ⟨b, d⟩
      simp only [List.map_cons, sparsePoly6_cons, ihq, mul_add,
        MvPolynomial.monomial_mul_monomial, Nat.cast_mul, exp6_add]

private theorem sparsePoly6_mergeAddAux6 (n : ℕ) (p q : Sparse6) :
    sparsePoly6 (mergeAddAux6 n p q) = sparsePoly6 p + sparsePoly6 q := by
  induction n generalizing p q with
  | zero => exact sparsePoly6_append p q
  | succ n ih =>
    cases p with
    | nil => simp [mergeAddAux6, sparsePoly6]
    | cons a p =>
      cases q with
      | nil => simp [mergeAddAux6, sparsePoly6]
      | cons b q =>
        rcases a with ⟨a, c⟩
        rcases b with ⟨b, d⟩
        simp only [mergeAddAux6]
        split
        · rename_i he
          subst b
          simp [sparsePoly6_cons, ih, Nat.cast_add, map_add, add_assoc, add_left_comm]
        · split <;> simp [sparsePoly6_cons, ih, add_assoc, add_left_comm]

private theorem sparsePoly6_mod (p : Sparse6) :
    sparsePoly6 (p.map (fun t ↦ (t.1, t.2 % 109))) = sparsePoly6 p := by
  induction p with
  | nil => rfl
  | cons t p ih =>
    rcases t with ⟨a, c⟩
    simp only [List.map_cons, sparsePoly6_cons, ZMod.natCast_mod, ih]

private theorem sparsePoly6_filter (p : Sparse6) :
    sparsePoly6 (p.filter (fun t ↦ t.2 != 0)) = sparsePoly6 p := by
  induction p with
  | nil => rfl
  | cons t p ih =>
    rcases t with ⟨a, c⟩
    by_cases hc : c = 0
    · subst c
      simp [sparsePoly6_cons, ih]
    · simp [hc, sparsePoly6_cons, ih]

private theorem sparsePoly6_num (n : ℕ) :
    sparsePoly6 [(zeroMonomial6, n)] = MvPolynomial.C (n : K) := by
  simp [sparsePoly6, exp6_zero]

private theorem sparsePoly6_variable (i : Fin 6) :
    sparsePoly6 [(variableMonomial6 i, 1)] = MvPolynomial.X i := by
  have he : exp6 (variableMonomial6 i) = Finsupp.single i 1 := by
    ext j
    fin_cases i <;> fin_cases j <;>
      norm_num [exp6, variableMonomial6, coordinatePrime, Nat.factorization]
  simp [sparsePoly6, he, MvPolynomial.X]

-- Structural recursion avoids the accessibility reductions in mergeAdd6.
-- Fuel affects only normalization: even an exhausted merge preserves the polynomial.
private def mergeQuick (p q : Sparse6) : Sparse6 := mergeAddAux6 512 p q

private def reduceQuick (p : Sparse6) : Sparse6 :=
  (p.map fun t ↦ (t.1, t.2 % 109)).filter fun t ↦ t.2 != 0

private def mulQuick : Sparse6 → Sparse6 → Sparse6
  | [], _ => []
  | t :: p, q => mergeQuick (sparseMul6 [t] q) (mulQuick p q)

private theorem mergeQuick_sound (p q : Sparse6) :
    sparsePoly6 (mergeQuick p q) = sparsePoly6 p + sparsePoly6 q :=
  sparsePoly6_mergeAddAux6 512 p q

private theorem reduceQuick_sound (p : Sparse6) :
    sparsePoly6 (reduceQuick p) = sparsePoly6 p := by
  rw [reduceQuick, sparsePoly6_filter, sparsePoly6_mod]

private theorem mulQuick_sound (p q : Sparse6) :
    sparsePoly6 (mulQuick p q) = sparsePoly6 p * sparsePoly6 q := by
  induction p with
  | nil => exact (zero_mul _).symm
  | cons t p ih =>
    rw [mulQuick, mergeQuick_sound, sparsePoly6_mul, ih, ← add_mul,
      ← sparsePoly6_append]
    rfl

private def powQuick (p : Sparse6) : Nat → Sparse6
  | 0 => [(zeroMonomial6, 1)]
  | n + 1 => reduceQuick (mulQuick p (powQuick p n))

private theorem powQuick_sound (p : Sparse6) (n : Nat) :
    sparsePoly6 (powQuick p n) = sparsePoly6 p ^ n := by
  induction n with
  | zero => exact (sparsePoly6_num 1).trans (by simp)
  | succ n ih =>
    rw [powQuick, reduceQuick_sound, mulQuick_sound, ih, pow_succ']

private def isZeroExpr : Expr → Bool
  | .num n => n == 0
  | _ => false

private theorem isZeroExpr_sound (e : Expr) (h : isZeroExpr e = true) : e = .num 0 := by
  cases e <;> simp_all [isZeroExpr]

def sparseFast : Expr → Sparse6
  | .num 0 => []
  | .num (n + 1) => [(zeroMonomial6, n + 1)]
  | .var i => [(variableMonomial6 i, 1)]
  | .add a b => reduceQuick (mergeQuick (sparseFast a) (sparseFast b))
  | .mul a b =>
    if isZeroExpr b then [] else
    if isZeroExpr a then [] else
    reduceQuick (mulQuick (sparseFast a) (sparseFast b))
  | .neg a => sparseNeg6 (sparseFast a)
  | .pow a n => powQuick (sparseFast a) n

theorem sparseFast_sound (e : Expr) : sparsePoly6 (sparseFast e) = Expr.denote e := by
  induction e with
  | num n =>
    cases n with
    | zero => exact (map_zero MvPolynomial.C).symm
    | succ n => exact sparsePoly6_num (n + 1)
  | var i => exact sparsePoly6_variable i
  | add a b ha hb =>
    rw [sparseFast, reduceQuick_sound, mergeQuick_sound, ha, hb]; rfl
  | mul a b ha hb =>
    rw [sparseFast]
    split_ifs with hb0 ha0
    · have hb0 := isZeroExpr_sound b hb0
      subst b
      change sparsePoly6 [] = Expr.denote (a * 0)
      rw [Expr.denote_mul, Expr.denote_zero, mul_zero]
      rfl
    · have ha0 := isZeroExpr_sound a ha0
      subst a
      change sparsePoly6 [] = Expr.denote (0 * b)
      rw [Expr.denote_mul, Expr.denote_zero, zero_mul]
      rfl
    · rw [reduceQuick_sound, mulQuick_sound, ha, hb]; rfl
  | neg a ha => rw [sparseFast, sparsePoly6_neg, ha]; rfl
  | pow a n ha => rw [sparseFast, powQuick_sound, ha]; rfl

private def monomialCode : List (Fin 6) → Nat
  | [] => zeroMonomial6
  | i :: m => addExp6 (variableMonomial6 i) (monomialCode m)

private theorem monomialCode_sound (m : List (Fin 6)) :
    sparsePoly6 [(monomialCode m, 1)] = Expr.denote (productExpr m) := by
  induction m with
  | nil => exact (sparsePoly6_num 1).trans (by simp [productExpr])
  | cons i m ih =>
    have h := sparsePoly6_mul [(variableMonomial6 i, 1)] [(monomialCode m, 1)]
    simpa only [sparseMul6, List.flatMap_cons, List.flatMap_nil, List.map_cons,
      List.map_nil, List.append_nil, mul_one, monomialCode, sparsePoly6_variable,
      ih, productExpr, Expr.denote_mul, Expr.denote_var] using h

private def sourceSparse (p : SourcePolynomial) : Sparse6 :=
  normalize6 (p.map fun t ↦ (monomialCode t.2, t.1))

private theorem sourceSparse_sound (p : SourcePolynomial) :
    sparsePoly6 (sourceSparse p) = Expr.denote (sourceExpr p) := by
  rw [sourceSparse, sparsePoly6_normalize6]
  induction p with
  | nil => exact Expr.denote_zero.symm
  | cons t p ih =>
    rw [List.map_cons, sparsePoly6_cons, ih]
    have hm := monomialCode_sound t.2
    simp only [sparsePoly6, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero, Nat.cast_one] at hm
    simp only [sourceExpr, Expr.denote_add, Expr.denote_mul, Expr.denote_num]
    rw [← hm, MvPolynomial.C_mul_monomial, mul_one]

open QcrSeedTraceTableNDet.Syntax

-- Check the two free columns once, then reuse their checked velocities.
private def freeColumn0 : Fin 40 → K :=
  Pi.single 3 1 + Pi.single 12 105 + Pi.single 23 105 + Pi.single 27 16

private theorem freeColumn0_binding :
    ∀ j : Fin 40, QcrSeedTrace.freeColumn 1 0 j = freeColumn0 j := by decide +kernel

private def velocity0 : Fin 42 → K := ![18, 105, 62, 81, 4, 68, 71, 82, 8, 67, 41, 92, 49, 41, 38, 27, 101, 16, 79, 3, 93, 82, 15, 92, 49, 42, 68, 17, 60, 27, 94, 17, 60, 94, 33, 25, 34, 108, 70, 102, 1, 0]

private theorem velocity0_binding : QcrSeedTrace.v1 = velocity0 := by
  unfold QcrSeedTrace.v1 QcrSeedTrace.kernelTangent
  rw [show QcrSeedTrace.freeColumn 1 0 = freeColumn0 from funext freeColumn0_binding]
  simp only [freeColumn0, Matrix.mulVec_add, Matrix.mulVec_single]
  apply funext
  intro j
  revert j
  decide +kernel

private def freeColumn1 : Fin 40 → K :=
  Pi.single 4 105 + Pi.single 10 101 + Pi.single 11 4 + Pi.single 12 101 + Pi.single 24 16 + Pi.single 25 32 + Pi.single 26 93 + Pi.single 27 32

private theorem freeColumn1_binding :
    ∀ j : Fin 40, QcrSeedTrace.freeColumn 0 1 j = freeColumn1 j := by decide +kernel

private def velocity1 : Fin 42 → K := ![71, 49, 9, 1, 0, 44, 65, 94, 103, 44, 104, 42, 81, 65, 44, 15, 6, 6, 41, 12, 77, 42, 32, 108, 108, 65, 5, 67, 28, 67, 77, 1, 1, 35, 47, 4, 103, 94, 84, 82, 0, 1]

private theorem velocity1_binding : QcrSeedTrace.v2 = velocity1 := by
  unfold QcrSeedTrace.v2 QcrSeedTrace.kernelTangent
  rw [show QcrSeedTrace.freeColumn 0 1 = freeColumn1 from funext freeColumn1_binding]
  simp only [freeColumn1, Matrix.mulVec_add, Matrix.mulVec_single]
  apply funext
  intro j
  revert j
  decide +kernel

private def quickDirection (i : Fin 3) (j : Fin 42) : Nat :=
  if i = 0 then (velocity0 j).val else if i = 1 then (velocity1 j).val else 0

private theorem quickDirection_binding (i : Fin 3) (j : Fin 42) :
    Expr.num (quickDirection i j) = directionExpr i j := by
  rw [quickDirection, directionExpr, velocity0_binding, velocity1_binding]

-- Forward differentiation traverses the mixed expression once per direction.
private def directionalExpr (d : Fin 42 → Nat) : Mixed → Expr
  | Mixed.num _ => 0
  | Mixed.var (.inl _) => 0
  | Mixed.var (.inr j) => .num (d j)
  | Mixed.add a b => directionalExpr d a + directionalExpr d b
  | Mixed.mul a b => directionalExpr d a * (Mixed.specialize b) + (Mixed.specialize a) * directionalExpr d b
  | Mixed.neg a => -(directionalExpr d a)
  | Mixed.pow a n => .num n * (Mixed.specialize a) ^ (n - 1) * directionalExpr d a

private theorem directionalExpr_sound (d : Fin 42 → Nat) (e : Mixed) :
    Expr.denote (directionalExpr d e) =
      ∑ j : Fin 42, Expr.denote (Mixed.specialize (Mixed.deriv (.inr j) e)) * Expr.denote (.num (d j)) := by
  induction e with
  | num n => simp [directionalExpr, Mixed.deriv, Mixed.specialize, Expr.denote]
  | var v =>
    cases v with
    | inl i => simp [directionalExpr, Mixed.deriv, Mixed.specialize, Expr.denote]
    | inr k => simp [directionalExpr, Mixed.deriv, apply_ite, Mixed.specialize, Expr.denote]
  | add a b ha hb =>
    simp only [directionalExpr, Mixed.deriv, Mixed.specialize, Expr.denote_add,
      ha, hb, add_mul, Finset.sum_add_distrib]
  | mul a b ha hb =>
    simp only [directionalExpr, Mixed.deriv, Mixed.specialize, Expr.denote_add,
      Expr.denote_mul, ha, hb, add_mul, Finset.sum_add_distrib,
      Finset.sum_mul, Finset.mul_sum]
    apply congrArg₂ (· + ·) <;> apply Finset.sum_congr rfl <;> intro j _ <;> ring
  | neg a ha =>
    simp only [directionalExpr, Mixed.deriv, Mixed.specialize, Expr.denote_neg,
      ha, neg_mul, Finset.sum_neg_distrib]
  | pow a n ha =>
    simp only [directionalExpr, Mixed.deriv, Mixed.specialize, Expr.denote_mul,
      Expr.denote_pow, ha, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    have hp : Expr.denote (Mixed.specialize (a ^ (n - 1))) =
        Expr.denote (Mixed.specialize a) ^ (n - 1) := by
      rw [Mixed.specialize_denote, Mixed.denote_pow, map_pow, ← Mixed.specialize_denote]
    rw [hp]
    ring

private def rhsQuickExpr (i : Fin 3) (k : Fin 4) : Expr :=
  -(directionalExpr (quickDirection i) (mixedCurve (Fin.natAdd 2 k))) -
    spatialGradientExpr k * (if i = 2 then 1 else 0)

private theorem rhsQuickExpr_denote (i : Fin 3) (k : Fin 4) :
    Expr.denote (rhsQuickExpr i k) = Expr.denote (rawRhsExpr i k) := by
  simp only [rhsQuickExpr, rawRhsExpr, Expr.denote_sub, Expr.denote_neg,
    Expr.denote_mul, sumExpr_denote, List.map_ofFn, List.sum_ofFn,
    Function.comp_def, directionalExpr_sound, quickDirection_binding, parameterGradientExpr]

private def liftSparse (b : Fin 2) (i : Fin 6) : Sparse6 :=
  ![![l0_6, l0_7, l0_8, l0_9, l0_10, l0_11] i,
    ![l1_6, l1_7, l1_8, l1_9, l1_10, l1_11] i] b

private theorem liftSparse_sound (b : Fin 2) (i : Fin 6) :
    sparsePoly6 (liftSparse b i) = Expr.denote (liftSource b i) := by
  fin_cases b <;> exact (sparseExpr_denote _).symm

private def sourceSparseAt (k : Fin 46) : Sparse6 :=
  if h : k.val < 6 then sparseFast (QcrSeedTraceCert28.signedCurveExpr ⟨k.val, h⟩)
  else if h : k.val < 22 then sparseFast (QcrSeedTraceCert28.seedJacobianExpr
    ⟨(k.val - 6) / 4, by omega⟩ ⟨(k.val - 6) % 4, Nat.mod_lt _ (by decide)⟩)
  else if h : k.val < 34 then sparseFast (rhsQuickExpr
    ⟨(k.val - 22) / 4, by omega⟩ ⟨(k.val - 22) % 4, Nat.mod_lt _ (by decide)⟩)
  else liftSparse ⟨(k.val - 34) / 6, by omega⟩
    ⟨(k.val - 34) % 6, Nat.mod_lt _ (by decide)⟩

private theorem sourceSparseAt_sound (k : Fin 46) :
    sparsePoly6 (sourceSparseAt k) = Expr.denote (sourceAt k) := by
  unfold sourceSparseAt sourceAt
  split_ifs
  · exact sparseFast_sound _
  · rw [sparseFast_sound, jacobianSource_binding, QcrSeedTraceCert28.seedJacobianExpr_sound]
  · simp only [sparseFast_sound, rhsQuickExpr_denote, rhsSource, rhsExpr, rhsExprTable,
      List.Vector.get_ofFn, normalizeExpr_denote]
  · exact liftSparse_sound _ _

private theorem sourceChecks :
    ∀ k : Fin 46, checkZero6 (mergeAdd6 (sourceSparse (sources k))
      (sparseNeg6 (sourceSparseAt k))) = true := by decide +kernel

theorem sourceCheck0 : checkZero6 (mergeAdd6 (sourceSparse source0)
    (sparseNeg6 (sourceSparseAt 0))) = true := sourceChecks 0
theorem sourceCheck1 : checkZero6 (mergeAdd6 (sourceSparse source1)
    (sparseNeg6 (sourceSparseAt 1))) = true := sourceChecks 1
theorem sourceCheck2 : checkZero6 (mergeAdd6 (sourceSparse source2)
    (sparseNeg6 (sourceSparseAt 2))) = true := sourceChecks 2
theorem sourceCheck3 : checkZero6 (mergeAdd6 (sourceSparse source3)
    (sparseNeg6 (sourceSparseAt 3))) = true := sourceChecks 3
theorem sourceCheck4 : checkZero6 (mergeAdd6 (sourceSparse source4)
    (sparseNeg6 (sourceSparseAt 4))) = true := sourceChecks 4
theorem sourceCheck5 : checkZero6 (mergeAdd6 (sourceSparse source5)
    (sparseNeg6 (sourceSparseAt 5))) = true := sourceChecks 5
theorem sourceCheck6 : checkZero6 (mergeAdd6 (sourceSparse source6)
    (sparseNeg6 (sourceSparseAt 6))) = true := sourceChecks 6
theorem sourceCheck7 : checkZero6 (mergeAdd6 (sourceSparse source7)
    (sparseNeg6 (sourceSparseAt 7))) = true := sourceChecks 7
theorem sourceCheck8 : checkZero6 (mergeAdd6 (sourceSparse source8)
    (sparseNeg6 (sourceSparseAt 8))) = true := sourceChecks 8
theorem sourceCheck9 : checkZero6 (mergeAdd6 (sourceSparse source9)
    (sparseNeg6 (sourceSparseAt 9))) = true := sourceChecks 9
theorem sourceCheck10 : checkZero6 (mergeAdd6 (sourceSparse source10)
    (sparseNeg6 (sourceSparseAt 10))) = true := sourceChecks 10
theorem sourceCheck11 : checkZero6 (mergeAdd6 (sourceSparse source11)
    (sparseNeg6 (sourceSparseAt 11))) = true := sourceChecks 11
theorem sourceCheck12 : checkZero6 (mergeAdd6 (sourceSparse source12)
    (sparseNeg6 (sourceSparseAt 12))) = true := sourceChecks 12
theorem sourceCheck13 : checkZero6 (mergeAdd6 (sourceSparse source13)
    (sparseNeg6 (sourceSparseAt 13))) = true := sourceChecks 13
theorem sourceCheck14 : checkZero6 (mergeAdd6 (sourceSparse source14)
    (sparseNeg6 (sourceSparseAt 14))) = true := sourceChecks 14
theorem sourceCheck15 : checkZero6 (mergeAdd6 (sourceSparse source15)
    (sparseNeg6 (sourceSparseAt 15))) = true := sourceChecks 15
theorem sourceCheck16 : checkZero6 (mergeAdd6 (sourceSparse source16)
    (sparseNeg6 (sourceSparseAt 16))) = true := sourceChecks 16
theorem sourceCheck17 : checkZero6 (mergeAdd6 (sourceSparse source17)
    (sparseNeg6 (sourceSparseAt 17))) = true := sourceChecks 17
theorem sourceCheck18 : checkZero6 (mergeAdd6 (sourceSparse source18)
    (sparseNeg6 (sourceSparseAt 18))) = true := sourceChecks 18
theorem sourceCheck19 : checkZero6 (mergeAdd6 (sourceSparse source19)
    (sparseNeg6 (sourceSparseAt 19))) = true := sourceChecks 19
theorem sourceCheck20 : checkZero6 (mergeAdd6 (sourceSparse source20)
    (sparseNeg6 (sourceSparseAt 20))) = true := sourceChecks 20
theorem sourceCheck21 : checkZero6 (mergeAdd6 (sourceSparse source21)
    (sparseNeg6 (sourceSparseAt 21))) = true := sourceChecks 21
theorem sourceCheck22 : checkZero6 (mergeAdd6 (sourceSparse source22)
    (sparseNeg6 (sourceSparseAt 22))) = true := sourceChecks 22
theorem sourceCheck23 : checkZero6 (mergeAdd6 (sourceSparse source23)
    (sparseNeg6 (sourceSparseAt 23))) = true := sourceChecks 23
theorem sourceCheck24 : checkZero6 (mergeAdd6 (sourceSparse source24)
    (sparseNeg6 (sourceSparseAt 24))) = true := sourceChecks 24
theorem sourceCheck25 : checkZero6 (mergeAdd6 (sourceSparse source25)
    (sparseNeg6 (sourceSparseAt 25))) = true := sourceChecks 25
theorem sourceCheck26 : checkZero6 (mergeAdd6 (sourceSparse source26)
    (sparseNeg6 (sourceSparseAt 26))) = true := sourceChecks 26
theorem sourceCheck27 : checkZero6 (mergeAdd6 (sourceSparse source27)
    (sparseNeg6 (sourceSparseAt 27))) = true := sourceChecks 27
theorem sourceCheck28 : checkZero6 (mergeAdd6 (sourceSparse source28)
    (sparseNeg6 (sourceSparseAt 28))) = true := sourceChecks 28
theorem sourceCheck29 : checkZero6 (mergeAdd6 (sourceSparse source29)
    (sparseNeg6 (sourceSparseAt 29))) = true := sourceChecks 29
theorem sourceCheck30 : checkZero6 (mergeAdd6 (sourceSparse source30)
    (sparseNeg6 (sourceSparseAt 30))) = true := sourceChecks 30
theorem sourceCheck31 : checkZero6 (mergeAdd6 (sourceSparse source31)
    (sparseNeg6 (sourceSparseAt 31))) = true := sourceChecks 31
theorem sourceCheck32 : checkZero6 (mergeAdd6 (sourceSparse source32)
    (sparseNeg6 (sourceSparseAt 32))) = true := sourceChecks 32
theorem sourceCheck33 : checkZero6 (mergeAdd6 (sourceSparse source33)
    (sparseNeg6 (sourceSparseAt 33))) = true := sourceChecks 33
theorem sourceCheck34 : checkZero6 (mergeAdd6 (sourceSparse source34)
    (sparseNeg6 (sourceSparseAt 34))) = true := sourceChecks 34
theorem sourceCheck35 : checkZero6 (mergeAdd6 (sourceSparse source35)
    (sparseNeg6 (sourceSparseAt 35))) = true := sourceChecks 35
theorem sourceCheck36 : checkZero6 (mergeAdd6 (sourceSparse source36)
    (sparseNeg6 (sourceSparseAt 36))) = true := sourceChecks 36
theorem sourceCheck37 : checkZero6 (mergeAdd6 (sourceSparse source37)
    (sparseNeg6 (sourceSparseAt 37))) = true := sourceChecks 37
theorem sourceCheck38 : checkZero6 (mergeAdd6 (sourceSparse source38)
    (sparseNeg6 (sourceSparseAt 38))) = true := sourceChecks 38
theorem sourceCheck39 : checkZero6 (mergeAdd6 (sourceSparse source39)
    (sparseNeg6 (sourceSparseAt 39))) = true := sourceChecks 39
theorem sourceCheck40 : checkZero6 (mergeAdd6 (sourceSparse source40)
    (sparseNeg6 (sourceSparseAt 40))) = true := sourceChecks 40
theorem sourceCheck41 : checkZero6 (mergeAdd6 (sourceSparse source41)
    (sparseNeg6 (sourceSparseAt 41))) = true := sourceChecks 41
theorem sourceCheck42 : checkZero6 (mergeAdd6 (sourceSparse source42)
    (sparseNeg6 (sourceSparseAt 42))) = true := sourceChecks 42
theorem sourceCheck43 : checkZero6 (mergeAdd6 (sourceSparse source43)
    (sparseNeg6 (sourceSparseAt 43))) = true := sourceChecks 43
theorem sourceCheck44 : checkZero6 (mergeAdd6 (sourceSparse source44)
    (sparseNeg6 (sourceSparseAt 44))) = true := sourceChecks 44
theorem sourceCheck45 : checkZero6 (mergeAdd6 (sourceSparse source45)
    (sparseNeg6 (sourceSparseAt 45))) = true := sourceChecks 45

theorem sources_binding (k : Fin 46) :
    Expr.denote (sourceExpr (sources k)) = Expr.denote (sourceAt k) := by
  have he := sparseEq6_sound _ _ (sourceChecks k)
  simpa only [sourceSparse_sound, sourceSparseAt_sound] using he

end QcrSeedTraceTableNPacket

namespace QcrSeedTraceTableNPacket
open QcrSeedTraceTableNGmp QcrSeedTraceST QcrSeedTraceKernelCert
open scoped BigOperators Matrix

structure Ref where
  wire : Nat
  ok : Bool

def oneRef : Ref := ⟨0, true⟩
def inputRef (j : Fin 4) : Ref := ⟨j.val + 1, true⟩

def mulRef (pkt : ScalarPacket) (a b : Ref) : Ref :=
  if a.wire = 0 then ⟨b.wire, a.ok && b.ok⟩
  else if b.wire = 0 then ⟨a.wire, a.ok && b.ok⟩
  else
    let l := min a.wire b.wire
    let r := max a.wire b.wire
    let i := pkt.mulIndex.find (l + 1024 * r)
    ⟨i, a.ok && b.ok && mulMatches pkt l r i⟩

def termKey : List (Nat × Nat) → Nat
  | [] => 1
  | t :: ts => t.1 + 128 * t.2 + 131072 * termKey ts

def nonzeroTerms (ts : List (Nat × Ref)) : List (Nat × Nat) :=
  ((ts.filter fun t ↦ t.1 != 0).map fun t ↦ (t.1, t.2.wire))

def linRef (pkt : ScalarPacket) (ts : List (Nat × Ref)) : Ref :=
  let ns := nonzeroTerms ts
  let i := pkt.linIndex.find (termKey ns)
  ⟨i, ts.all (fun t ↦ t.2.ok) && linMatches pkt ns i⟩

noncomputable def Valid (pkt : ScalarPacket) (a : Ref)
    (x : AdjoinRoot (decode 81 pkt.p)) : Prop := a.ok = true → value pkt a.wire = x

variable (pkt : ScalarPacket) (h : Arithmetic pkt)
variable (h1 : value pkt 0 = 1)

include h1 in
theorem oneRef_sound : Valid pkt oneRef 1 := fun _ ↦ h1

include h h1 in
theorem mulRef_sound (a b : Ref) (x y : AdjoinRoot (decode 81 pkt.p))
    (ha : Valid pkt a x) (hb : Valid pkt b y) :
    Valid pkt (mulRef pkt a b) (x * y) := by
  intro hc
  unfold mulRef at hc ⊢
  split_ifs at hc ⊢ with hza hzb
  · have hs := Bool.and_eq_true_iff.mp hc
    have hx : x = 1 := (ha hs.1).symm.trans (by rw [hza]; exact h1)
    simpa only [hx, one_mul] using hb hs.2
  · have hs := Bool.and_eq_true_iff.mp hc
    have hy : y = 1 := (hb hs.2).symm.trans (by rw [hzb]; exact h1)
    simpa only [hy, mul_one] using ha hs.1
  · have hs := Bool.and_eq_true_iff.mp hc
    have he := mulMatches_sound pkt h _ _ _ hs.2
    have hxy : value pkt (min a.wire b.wire) * value pkt (max a.wire b.wire) =
        value pkt a.wire * value pkt b.wire := by
      by_cases hab : a.wire ≤ b.wire
      · rw [min_eq_left hab, max_eq_right hab]
      · rw [min_eq_right (by omega), max_eq_left (by omega), mul_comm]
    exact he.symm.trans (hxy.trans (congrArg₂ (· * ·)
      (ha (Bool.and_eq_true_iff.mp hs.1).1) (hb (Bool.and_eq_true_iff.mp hs.1).2)))

theorem nonzeroTerms_sound (ts : List (Nat × Ref)) :
    ((nonzeroTerms ts).map fun t ↦
      (t.1 : AdjoinRoot (decode 81 pkt.p)) * value pkt t.2).sum =
    (ts.map fun t ↦ (t.1 : AdjoinRoot (decode 81 pkt.p)) * value pkt t.2.wire).sum := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    by_cases hz : t.1 = 0
    · simpa only [nonzeroTerms, List.filter_cons, hz, bne_self_eq_false,
        Bool.false_eq_true, ↓reduceIte, List.map_cons, List.sum_cons, Nat.cast_zero, zero_mul,
        zero_add] using ih
    · simpa [nonzeroTerms, hz] using congrArg
        ((t.1 : AdjoinRoot (decode 81 pkt.p)) * value pkt t.2.wire + ·) ih

include h in
theorem linRef_map_sound {ι : Type*} (ts : List (Nat × ι))
    (refs : ι → Ref) (xs : ι → AdjoinRoot (decode 81 pkt.p))
    (ht : ∀ t ∈ ts, Valid pkt (refs t.2) (xs t.2)) :
    Valid pkt (linRef pkt (ts.map fun t ↦ (t.1, refs t.2)))
      ((ts.map fun t ↦ (t.1 : AdjoinRoot (decode 81 pkt.p)) * xs t.2).sum) := by
  intro hc
  have hs := Bool.and_eq_true_iff.mp hc
  have he := linMatches_sound pkt h _ _ hs.2
  exact he.symm.trans ((nonzeroTerms_sound pkt _).trans (by
    simp only [List.map_map, Function.comp_def]
    apply congrArg List.sum
    apply List.map_congr_left
    intro t htmem
    have hok : (refs t.2).ok = true := List.all_eq_true.mp hs.1
      (t.1, refs t.2) (List.mem_map.mpr ⟨t, htmem, rfl⟩)
    exact congrArg ((t.1 : AdjoinRoot (decode 81 pkt.p)) * ·) (ht t htmem hok)))

end QcrSeedTraceTableNPacket

namespace QcrSeedTraceTableNPacket
open QcrSeedTraceTableNGmp QcrSeedTraceST
open scoped BigOperators Matrix

def sign (n : Nat) : Nat := if n % 2 = 0 then 1 else 108

theorem cast108 (pkt : ScalarPacket) : (108 : AdjoinRoot (decode 81 pkt.p)) = -1 := by
  have h : (108 : K) = -1 := by decide +kernel
  have he := congrArg (algebraMap K (AdjoinRoot (decode 81 pkt.p))) h
  simpa only [map_ofNat, map_neg, map_one] using he

theorem sign_cast (pkt : ScalarPacket) (n : Nat) :
    (sign n : AdjoinRoot (decode 81 pkt.p)) = (-1) ^ n := by
  rw [neg_one_pow_eq_pow_mod_two]
  unfold sign
  split_ifs with hn
  · simp [hn]
  · have hmod : n % 2 = 1 := by omega
    simp [hmod, cast108]

def determinantRef (pkt : ScalarPacket) :
    (n : Nat) → (Fin n → Fin n → Ref) → Ref
  | 0, _ => oneRef
  | n + 1, M => linRef pkt (List.ofFn fun j : Fin (n + 1) ↦
      (sign j.val, mulRef pkt (M 0 j)
        (determinantRef pkt n (fun r c ↦ M r.succ (j.succAbove c)))))

theorem determinantRef_sound (pkt : ScalarPacket) (h : Arithmetic pkt)
    (h1 : value pkt 0 = 1) (n : Nat)
    (M : Fin n → Fin n → Ref)
    (A : Matrix (Fin n) (Fin n) (AdjoinRoot (decode 81 pkt.p)))
    (hM : ∀ i j, Valid pkt (M i j) (A i j)) :
    Valid pkt (determinantRef pkt n M) A.det := by
  induction n with
  | zero => simpa only [determinantRef, Matrix.det_isEmpty] using oneRef_sound pkt h1
  | succ n ih =>
    have hs := linRef_map_sound pkt h
      (List.ofFn fun j : Fin (n + 1) ↦ (sign j.val, j))
      (fun j ↦ mulRef pkt (M 0 j)
        (determinantRef pkt n (fun r c ↦ M r.succ (j.succAbove c))))
      (fun j ↦ A 0 j * Matrix.det (fun r c : Fin n ↦ A r.succ (j.succAbove c)))
      (by
        intro t ht
        obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ht
        exact mulRef_sound pkt h h1 _ _ _ _ (hM 0 j)
          (ih _ _ (fun r c ↦ hM r.succ (j.succAbove c))))
    simp only [List.map_ofFn, Function.comp_def, List.sum_ofFn, sign_cast] at hs
    rw [Matrix.det_succ_row_zero]
    convert hs using 1
    · rfl
    · apply Finset.sum_congr rfl
      intro j _
      rw [mul_assoc]
      congr 1

end QcrSeedTraceTableNPacket

namespace QcrSeedTraceTableNPacket
open QcrSeedTraceTableNGmp QcrSeedTraceST
open scoped BigOperators Matrix

def productRef (pkt : ScalarPacket) (xs : Fin 6 → Ref) : List (Fin 6) → Ref
  | [] => oneRef
  | i :: is => mulRef pkt (xs i) (productRef pkt xs is)

def sourceRef (pkt : ScalarPacket) (xs : Fin 6 → Ref) (p : SourcePolynomial) : Ref :=
  linRef pkt (p.map fun t ↦ (t.1, productRef pkt xs t.2))

theorem sourceExpr_sum (p : SourcePolynomial) :
    Expr.denote (sourceExpr p) =
      (p.map fun t ↦ (t.1 : QcrSeedTraceST.P) * Expr.denote (productExpr t.2)).sum := by
  induction p with
  | nil => exact Expr.denote_zero
  | cons t p ih =>
    simpa only [sourceExpr, List.map_cons, List.sum_cons,
      Expr.denote_add, Expr.denote_mul, Expr.denote_num, ih] using
      congrArg (· * Expr.denote (productExpr t.2) +
        (p.map fun t ↦ (t.1 : QcrSeedTraceST.P) * Expr.denote (productExpr t.2)).sum)
        (show MvPolynomial.C (t.1 : K) = (t.1 : QcrSeedTraceST.P) by simp)

theorem productRef_sound (pkt : ScalarPacket) (h : Arithmetic pkt)
    (h1 : value pkt 0 = 1) (xs : Fin 6 → Ref)
    (f : QcrSeedTraceST.P →ₐ[K] AdjoinRoot (decode 81 pkt.p))
    (hx : ∀ i, Valid pkt (xs i) (f (MvPolynomial.X i)))
    (m : List (Fin 6)) :
    Valid pkt (productRef pkt xs m) (f (Expr.denote (productExpr m))) := by
  induction m with
  | nil => simpa only [productRef, productExpr, Expr.denote_one, map_one] using oneRef_sound pkt h1
  | cons i is ih =>
    simpa only [productRef, productExpr, Expr.denote_mul, Expr.denote_var, map_mul]
      using mulRef_sound pkt h h1 _ _ _ _ (hx i) ih

theorem sourceRef_sound (pkt : ScalarPacket) (h : Arithmetic pkt)
    (h1 : value pkt 0 = 1) (xs : Fin 6 → Ref)
    (f : QcrSeedTraceST.P →ₐ[K] AdjoinRoot (decode 81 pkt.p))
    (hx : ∀ i, Valid pkt (xs i) (f (MvPolynomial.X i)))
    (p : SourcePolynomial) :
    Valid pkt (sourceRef pkt xs p) (f (Expr.denote (sourceExpr p))) := by
  have hs := linRef_map_sound pkt h p (productRef pkt xs)
    (fun m ↦ f (Expr.denote (productExpr m)))
    (fun t _ ↦ productRef_sound pkt h h1 xs f hx t.2)
  simpa only [sourceRef, sourceExpr_sum, map_list_sum, List.map_map,
    Function.comp_def, map_mul, map_natCast] using hs

end QcrSeedTraceTableNPacket

namespace QcrSeedTraceTableNPacket
open QcrSeedTraceTableNGmp QcrSeedTraceST
open scoped BigOperators Matrix

theorem linRef_ofFn_sound (pkt : ScalarPacket) (h : Arithmetic pkt) (n : Nat)
    (coeff : Fin n → Nat) (refs : Fin n → Ref)
    (xs : Fin n → AdjoinRoot (decode 81 pkt.p))
    (ht : ∀ j, Valid pkt (refs j) (xs j)) :
    Valid pkt (linRef pkt (List.ofFn fun j ↦ (coeff j, refs j)))
      (∑ j, (coeff j : AdjoinRoot (decode 81 pkt.p)) * xs j) := by
  have hs := linRef_map_sound pkt h (List.ofFn fun j : Fin n ↦ (coeff j, j))
    refs xs (by
      intro t htmem
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp htmem
      exact ht j)
  simpa only [List.map_ofFn, Function.comp_def, List.sum_ofFn] using hs

def spatialRefs (pkt : ScalarPacket) (c : Fin 48) : Fin 6 → Ref :=
  ![linRef pkt [(c.val, oneRef), (108, inputRef 0), (108, inputRef 2)],
    linRef pkt [(1, oneRef), (108, inputRef 1), (108, inputRef 3)],
    inputRef 0, inputRef 1, inputRef 2, inputRef 3]

noncomputable def packetMap (pkt : ScalarPacket) (c : Fin 48) :
    QcrSeedTraceST.P →ₐ[K] AdjoinRoot (decode 81 pkt.p) :=
  MvPolynomial.aeval ![algebraMap K _ (c.val : K), 1,
    value pkt 1, value pkt 2, value pkt 3, value pkt 4]

noncomputable def originalMap (pkt : ScalarPacket) (c : Fin 48) :
    QcrSeedTraceST.P →ₐ[K] AdjoinRoot (decode 81 pkt.p) :=
  (packetMap pkt c).comp QcrSeedTraceCert.shiftAlg

variable (pkt : ScalarPacket) (c : Fin 48) (h : Arithmetic pkt)
    (h1 : value pkt 0 = 1)

include h h1 in
theorem spatialRefs_sound (i : Fin 6) :
    Valid pkt (spatialRefs pkt c i) (originalMap pkt c (MvPolynomial.X i)) := by
  have ho := oneRef_sound pkt h1
  have hi (j : Fin 4) : Valid pkt (inputRef j) (value pkt (j.val + 1)) := fun _ ↦ rfl
  have h0 := linRef_ofFn_sound pkt h 3 ![c.val, 108, 108]
    ![oneRef, inputRef 0, inputRef 2] ![1, value pkt 1, value pkt 3]
    (by intro j; fin_cases j; exact ho; exact hi 0; exact hi 2)
  have h1' := linRef_ofFn_sound pkt h 3 ![1, 108, 108]
    ![oneRef, inputRef 1, inputRef 3] ![1, value pkt 2, value pkt 4]
    (by intro j; fin_cases j; exact ho; exact hi 1; exact hi 3)
  fin_cases i
  · simpa [spatialRefs, originalMap, packetMap, QcrSeedTraceCert.shiftAlg,
      Fin.sum_univ_succ, cast108, sub_eq_add_neg, add_assoc] using h0
  · simpa [spatialRefs, originalMap, packetMap, QcrSeedTraceCert.shiftAlg,
      Fin.sum_univ_succ, cast108, sub_eq_add_neg, add_assoc] using h1'
  · simpa [spatialRefs, originalMap, packetMap, QcrSeedTraceCert.shiftAlg] using hi 0
  · simpa [spatialRefs, originalMap, packetMap, QcrSeedTraceCert.shiftAlg] using hi 1
  · simpa [spatialRefs, originalMap, packetMap, QcrSeedTraceCert.shiftAlg] using hi 2
  · simpa [spatialRefs, originalMap, packetMap, QcrSeedTraceCert.shiftAlg] using hi 3

end QcrSeedTraceTableNPacket

namespace QcrSeedTraceTableNPacket
open QcrSeedTraceTableNGmp QcrSeedTraceST QcrSeedTraceKernelCert
open QcrSeedTraceKernelCert.Model
open scoped BigOperators Matrix

/-- The first 80 slots are basis wires; subsequent slots cache source and matrix wires. -/
def node (pkt : ScalarPacket) (k : Nat) : Nat := Packed.lane 10 k pkt.basis
def cached (i : Nat) : Ref := ⟨i, true⟩
def verifies (_pkt : ScalarPacket) (a : Ref) (i : Nat) : Bool :=
  a.ok && decide (a.wire = i ∧ i < 751)

theorem verifies_sound (pkt : ScalarPacket) (a : Ref) (i : Nat)
    (x : AdjoinRoot (decode 81 pkt.p)) (ha : Valid pkt a x)
    (hc : verifies pkt a i = true) : value pkt i = x := by
  simp only [verifies, Bool.and_eq_true, decide_eq_true_eq] at hc
  rw [← hc.2.1]
  exact ha hc.1

def sourceNode (pkt : ScalarPacket) (k : Fin 46) : Nat := node pkt (80 + k.val)
def jacDetNode (pkt : ScalarPacket) : Nat := node pkt 126
def adjNode (pkt : ScalarPacket) (i j : Fin 4) : Nat := node pkt (127 + 4 * i.val + j.val)
def chartNode (pkt : ScalarPacket) (i : Fin 3) (j : Fin 4) : Nat :=
  node pkt (143 + 4 * i.val + j.val)
def tangentNode (pkt : ScalarPacket) (i : Fin 3) (j : Fin 6) : Nat :=
  node pkt (155 + 6 * i.val + j.val)

def jacRefs (pkt : ScalarPacket) (i j : Fin 4) : Ref :=
  cached (sourceNode pkt ⟨6 + 4 * i.val + j.val, by omega⟩)
def rhsRefs (pkt : ScalarPacket) (i : Fin 3) (j : Fin 4) : Ref :=
  cached (sourceNode pkt ⟨22 + 4 * i.val + j.val, by omega⟩)
def liftRefs (pkt : ScalarPacket) (b : Fin 2) (i : Fin 6) : Ref :=
  cached (sourceNode pkt ⟨34 + 6 * b.val + i.val, by omega⟩)

def sourcesCheck (pkt : ScalarPacket) (c : Fin 48) : Bool :=
  (List.finRange 46).all fun k ↦ verifies pkt
    (sourceRef pkt (spatialRefs pkt c) (sources k)) (sourceNode pkt k)

theorem sourcesCheck_sound (pkt : ScalarPacket) (c : Fin 48)
    (h : Arithmetic pkt) (h1 : value pkt 0 = 1) (hc : sourcesCheck pkt c = true)
    (k : Fin 46) :
    value pkt (sourceNode pkt k) = originalMap pkt c (Expr.denote (sourceAt k)) := by
  have hs := sourceRef_sound pkt h h1 (spatialRefs pkt c) (originalMap pkt c)
    (spatialRefs_sound pkt c h h1) (sources k)
  rw [sources_binding] at hs
  exact verifies_sound pkt _ _ _ hs
    (List.all_eq_true.mp hc k (List.mem_finRange k))

theorem sourceAt_jac (i j : Fin 4) :
    sourceAt ⟨6 + 4 * i.val + j.val, by omega⟩ = jacobianSource i j := by
  have h6 : ¬ 6 + 4 * i.val + j.val < 6 := by omega
  have h22 : 6 + 4 * i.val + j.val < 22 := by omega
  simp only [sourceAt, dite_eq_right h6, dite_eq_left h22]
  apply congrArg₂ jacobianSource <;> apply Fin.ext <;> dsimp <;> omega

theorem sourceAt_rhs (i : Fin 3) (j : Fin 4) :
    sourceAt ⟨22 + 4 * i.val + j.val, by omega⟩ = rhsSource i j := by
  have h6 : ¬ 22 + 4 * i.val + j.val < 6 := by omega
  have h22 : ¬ 22 + 4 * i.val + j.val < 22 := by omega
  have h34 : 22 + 4 * i.val + j.val < 34 := by omega
  simp only [sourceAt, dite_eq_right h6, dite_eq_right h22, dite_eq_left h34]
  apply congrArg₂ rhsSource <;> apply Fin.ext <;> dsimp <;> omega

theorem sourceAt_lift (b : Fin 2) (i : Fin 6) :
    sourceAt ⟨34 + 6 * b.val + i.val, by omega⟩ = liftSource b i := by
  have h6 : ¬ 34 + 6 * b.val + i.val < 6 := by omega
  have h22 : ¬ 34 + 6 * b.val + i.val < 22 := by omega
  have h34 : ¬ 34 + 6 * b.val + i.val < 34 := by omega
  simp only [sourceAt, dite_eq_right h6, dite_eq_right h22, dite_eq_right h34]
  apply congrArg₂ liftSource <;> apply Fin.ext <;> dsimp <;> omega

variable (pkt : ScalarPacket) (c : Fin 48) (h : Arithmetic pkt)
    (h1 : value pkt 0 = 1) (hs : sourcesCheck pkt c = true)

include h h1 hs in
theorem jacRefs_sound (i j : Fin 4) : Valid pkt (jacRefs pkt i j)
    (originalMap pkt c (QcrSeedTraceCert28.seedJacobianPolynomialMatrix i j)) := by
  intro _
  exact (sourcesCheck_sound pkt c h h1 hs _).trans
    (congrArg (originalMap pkt c) (by rw [sourceAt_jac, jacobianSource_binding]))

include h h1 hs in
theorem rhsRefs_sound (i : Fin 3) (j : Fin 4) : Valid pkt (rhsRefs pkt i j)
    (originalMap pkt c (QcrSeedTraceTableN.rhsPolynomial i j)) := by
  intro _
  exact (sourcesCheck_sound pkt c h h1 hs _).trans
    (congrArg (originalMap pkt c) (by rw [sourceAt_rhs, rhsSource_binding]))

include h h1 hs in
theorem liftRefs_sound (b : Fin 2) (i : Fin 6) : Valid pkt (liftRefs pkt b i)
    (originalMap pkt c (![hyperplaneLift0 i, hyperplaneLift1 i] b)) := by
  intro _
  exact (sourcesCheck_sound pkt c h h1 hs _).trans
    (congrArg (originalMap pkt c) (by rw [sourceAt_lift, liftSource_binding]))

end QcrSeedTraceTableNPacket

namespace QcrSeedTraceTableNPacket
open QcrSeedTraceTableNGmp QcrSeedTraceST QcrSeedTraceKernelCert
open scoped BigOperators Matrix

def adjRef (pkt : ScalarPacket) (i j : Fin 4) : Ref :=
  linRef pkt [(sign (i.val + j.val), determinantRef pkt 3
    (fun r s ↦ jacRefs pkt (j.succAbove r) (i.succAbove s)))]

def jacobianCheck (pkt : ScalarPacket) : Bool :=
  verifies pkt (determinantRef pkt 4 (jacRefs pkt)) (jacDetNode pkt) &&
    (List.finRange 4).all (fun i ↦ (List.finRange 4).all fun j ↦
      verifies pkt (adjRef pkt i j) (adjNode pkt i j))

variable (pkt : ScalarPacket) (c : Fin 48) (h : Arithmetic pkt)
    (h1 : value pkt 0 = 1) (hs : sourcesCheck pkt c = true)
    (hj : jacobianCheck pkt = true)

include h h1 hs hj in
theorem jacDet_sound : value pkt (jacDetNode pkt) =
    originalMap pkt c QcrSeedTraceCert28.seedJacobianPolynomialMatrix.det := by
  have hd := determinantRef_sound pkt h h1 4 (jacRefs pkt)
    (fun i j ↦ originalMap pkt c (QcrSeedTraceCert28.seedJacobianPolynomialMatrix i j))
    (jacRefs_sound pkt c h h1 hs)
  have he := verifies_sound pkt _ _ _ hd (Bool.and_eq_true_iff.mp hj).1
  exact he.trans ((originalMap pkt c).map_det _).symm

include h h1 hs hj in
theorem adj_sound (i j : Fin 4) : value pkt (adjNode pkt i j) =
    originalMap pkt c (QcrSeedTraceCert28.seedJacobianPolynomialMatrix.adjugate i j) := by
  let M := QcrSeedTraceCert28.seedJacobianPolynomialMatrix
  let f := originalMap pkt c
  have hd := determinantRef_sound pkt h h1 3
    (fun r s ↦ jacRefs pkt (j.succAbove r) (i.succAbove s))
    (fun r s ↦ f (M (j.succAbove r) (i.succAbove s)))
    (fun r s ↦ jacRefs_sound pkt c h h1 hs (j.succAbove r) (i.succAbove s))
  have ha := linRef_ofFn_sound pkt h 1 (fun _ ↦ sign (i.val + j.val))
    (fun _ ↦ determinantRef pkt 3 (fun r s ↦ jacRefs pkt (j.succAbove r) (i.succAbove s)))
    (fun _ ↦ Matrix.det (fun r s : Fin 3 ↦ f (M (j.succAbove r) (i.succAbove s))))
    (fun _ ↦ hd)
  have hv : Valid pkt (adjRef pkt i j)
      ((-1 : AdjoinRoot (decode 81 pkt.p)) ^ (i.val + j.val) *
        Matrix.det (fun r s : Fin 3 ↦ f (M (j.succAbove r) (i.succAbove s)))) := by
    simpa [adjRef, Fin.sum_univ_succ, sign_cast] using ha
  have hc := List.all_eq_true.mp
    (List.all_eq_true.mp (Bool.and_eq_true_iff.mp hj).2 i (List.mem_finRange i))
    j (List.mem_finRange j)
  have he := verifies_sound pkt _ _ _ hv hc
  refine he.trans ?_
  rw [Matrix.adjugate_fin_succ_eq_det_submatrix, map_mul, map_pow, map_neg, map_one,
    AlgHom.map_det]
  simp only [Nat.add_comm]
  rfl

def chartRef (pkt : ScalarPacket) (i : Fin 3) (j : Fin 4) : Ref :=
  linRef pkt (List.ofFn fun k : Fin 4 ↦
    (1, mulRef pkt (cached (adjNode pkt j k)) (rhsRefs pkt i k)))

def chartCheck (pkt : ScalarPacket) : Bool :=
  (List.finRange 3).all fun i ↦ (List.finRange 4).all fun j ↦
    verifies pkt (chartRef pkt i j) (chartNode pkt i j)

include h h1 hs hj in
theorem chart_sound (hc : chartCheck pkt = true) (i : Fin 3) (j : Fin 4) :
    value pkt (chartNode pkt i j) =
      originalMap pkt c (QcrSeedTraceTableN.chartTangentPolynomial i j) := by
  have hv := linRef_ofFn_sound pkt h 4 (fun _ ↦ 1)
    (fun k ↦ mulRef pkt (cached (adjNode pkt j k)) (rhsRefs pkt i k))
    (fun k ↦ originalMap pkt c (QcrSeedTraceCert28.seedJacobianPolynomialMatrix.adjugate j k) *
      originalMap pkt c (QcrSeedTraceTableN.rhsPolynomial i k))
    (fun k ↦ mulRef_sound pkt h h1 _ _ _ _
      (fun _ ↦ adj_sound pkt c h h1 hs hj j k) (rhsRefs_sound pkt c h h1 hs i k))
  have he := verifies_sound pkt _ _ _ hv
    (List.all_eq_true.mp (List.all_eq_true.mp hc i (List.mem_finRange i))
      j (List.mem_finRange j))
  simpa [chartRef, QcrSeedTraceTableN.chartTangentPolynomial,
    Matrix.mulVec, dotProduct, map_sum, map_mul] using he

end QcrSeedTraceTableNPacket

namespace QcrSeedTraceTableNPacket
open QcrSeedTraceTableNGmp QcrSeedTraceST QcrSeedTraceKernelCert
open scoped BigOperators Matrix

def tangentRef (pkt : ScalarPacket) (i : Fin 3) : Fin 6 → Ref :=
  ![linRef pkt [(if i = 2 then 1 else 0, cached (jacDetNode pkt)),
      (108, cached (chartNode pkt i 0)), (108, cached (chartNode pkt i 2))],
    linRef pkt [(108, cached (chartNode pkt i 1)), (108, cached (chartNode pkt i 3))],
    cached (chartNode pkt i 0), cached (chartNode pkt i 1),
    cached (chartNode pkt i 2), cached (chartNode pkt i 3)]

def tangentCheck (pkt : ScalarPacket) : Bool :=
  (List.finRange 3).all fun i ↦ (List.finRange 6).all fun j ↦
    verifies pkt (tangentRef pkt i j) (tangentNode pkt i j)

variable (pkt : ScalarPacket) (c : Fin 48) (h : Arithmetic pkt)
    (h1 : value pkt 0 = 1) (hs : sourcesCheck pkt c = true)
    (hj : jacobianCheck pkt = true) (hc : chartCheck pkt = true)

include h h1 hs hj hc in
theorem tangentRef_sound (i : Fin 3) (j : Fin 6) :
    Valid pkt (tangentRef pkt i j)
      (originalMap pkt c (QcrSeedTraceTableN.tangentPolynomial i j)) := by
  let f := originalMap pkt c
  have hd : Valid pkt (cached (jacDetNode pkt))
      (f QcrSeedTraceCert28.seedJacobianPolynomialMatrix.det) :=
    fun _ ↦ jacDet_sound pkt c h h1 hs hj
  have hv (k : Fin 4) : Valid pkt (cached (chartNode pkt i k))
      (f (QcrSeedTraceTableN.chartTangentPolynomial i k)) :=
    fun _ ↦ chart_sound pkt c h h1 hs hj hc i k
  have h0 := linRef_ofFn_sound pkt h 3 ![if i = 2 then 1 else 0, 108, 108]
    ![cached (jacDetNode pkt), cached (chartNode pkt i 0), cached (chartNode pkt i 2)]
    ![f QcrSeedTraceCert28.seedJacobianPolynomialMatrix.det,
      f (QcrSeedTraceTableN.chartTangentPolynomial i 0),
      f (QcrSeedTraceTableN.chartTangentPolynomial i 2)]
    (by intro k; fin_cases k; exact hd; exact hv 0; exact hv 2)
  have h1' := linRef_ofFn_sound pkt h 2 ![108, 108]
    ![cached (chartNode pkt i 1), cached (chartNode pkt i 3)]
    ![f (QcrSeedTraceTableN.chartTangentPolynomial i 1),
      f (QcrSeedTraceTableN.chartTangentPolynomial i 3)]
    (by intro k; fin_cases k; exact hv 1; exact hv 3)
  fin_cases j
  · by_cases hi : i = 2 <;>
      simpa [tangentRef, QcrSeedTraceTableN.tangentPolynomial,
        Fin.sum_univ_succ, hi, cast108, sub_eq_add_neg, add_assoc, f] using h0
  · simpa [tangentRef, QcrSeedTraceTableN.tangentPolynomial,
      Fin.sum_univ_succ, cast108, sub_eq_add_neg, f] using h1'
  · simpa [tangentRef, QcrSeedTraceTableN.tangentPolynomial, f] using hv 0
  · simpa [tangentRef, QcrSeedTraceTableN.tangentPolynomial, f] using hv 1
  · simpa [tangentRef, QcrSeedTraceTableN.tangentPolynomial, f] using hv 2
  · simpa [tangentRef, QcrSeedTraceTableN.tangentPolynomial, f] using hv 3

include h h1 hs hj hc in
theorem tangent_sound (ht : tangentCheck pkt = true) (i : Fin 3) (j : Fin 6) :
    value pkt (tangentNode pkt i j) =
      originalMap pkt c (QcrSeedTraceTableN.tangentPolynomial i j) :=
  verifies_sound pkt _ _ _ (tangentRef_sound pkt c h h1 hs hj hc i j)
    (List.all_eq_true.mp (List.all_eq_true.mp ht i (List.mem_finRange i))
      j (List.mem_finRange j))

def numeratorMatrixRefs (pkt : ScalarPacket) (c : Fin 48) : Fin 6 → Fin 6 → Ref :=
  ![spatialRefs pkt c, liftRefs pkt 0, liftRefs pkt 1,
    (fun j ↦ cached (tangentNode pkt 0 j)),
    (fun j ↦ cached (tangentNode pkt 1 j)),
    (fun j ↦ cached (tangentNode pkt 2 j))]

def numeratorRef (pkt : ScalarPacket) (c : Fin 48) : Ref :=
  mulRef pkt (productRef pkt (spatialRefs pkt c) [0, 0, 0, 3, 3, 3])
    (determinantRef pkt 6 (numeratorMatrixRefs pkt c))

open QcrSeedTraceTableNDet.Syntax

-- Keep circuit and polynomial bodies shared during elaboration of the final determinant.
attribute [local irreducible] determinantRef productRef mulRef linRef
  packetMap originalMap value QcrSeedTraceTableN.numeratorPolynomial

include h h1 hs hj hc in
theorem numeratorRef_sound (ht : tangentCheck pkt = true) :
    Valid pkt (numeratorRef pkt c)
      (originalMap pkt c QcrSeedTraceTableN.numeratorPolynomial) := by
  let f := originalMap pkt c
  have hm (i j : Fin 6) : Valid pkt (numeratorMatrixRefs pkt c i j)
      (f (QcrSeedTraceTableNFinish.numeratorMatrix i j)) := by
    fin_cases i
    · exact spatialRefs_sound pkt c h h1 j
    · exact liftRefs_sound pkt c h h1 hs 0 j
    · exact liftRefs_sound pkt c h h1 hs 1 j
    · exact fun _ ↦ tangent_sound pkt c h h1 hs hj hc ht 0 j
    · exact fun _ ↦ tangent_sound pkt c h h1 hs hj hc ht 1 j
    · exact fun _ ↦ tangent_sound pkt c h h1 hs hj hc ht 2 j
  have hd := determinantRef_sound pkt h h1 6 (numeratorMatrixRefs pkt c)
    (fun i j ↦ f (QcrSeedTraceTableNFinish.numeratorMatrix i j)) hm
  have hp := productRef_sound pkt h h1 (spatialRefs pkt c) f
    (spatialRefs_sound pkt c h h1) [0, 0, 0, 3, 3, 3]
  have ho : Expr.denote (productExpr [0, 0, 0, 3, 3, 3]) =
      Expr.denote orbitExpr := by
    simp only [productExpr, Expr.denote_mul, Expr.denote_var, Expr.denote_one,
      orbitExpr, Expr.denote_pow]
    ring
  rw [ho, orbitExpr_denote] at hp
  have he := mulRef_sound pkt h h1 _ _ _ _ hp hd
  rw [QcrSeedTraceTableNFinish.numeratorPolynomial_eq_determinant, map_mul, AlgHom.map_det]
  exact he

end QcrSeedTraceTableNPacket

namespace QcrSeedTraceTableNPacket
open QcrSeedTraceTableNGmp QcrSeedTraceST QcrSeedTraceKernelCert
open QcrSeedTraceKernelCert.Model
open scoped BigOperators Matrix

def basisCheck (pkt : ScalarPacket) : Bool :=
  (List.finRange 80).all fun r ↦ if r = 79 then node pkt r.val == 0 else
    verifies pkt (mulRef pkt (inputRef (coordinate r)) (cached (node pkt (parent r).val)))
      (node pkt r.val)

theorem basisCheck_sound (pkt : ScalarPacket) (c : Fin 48) (h : Arithmetic pkt)
    (h1 : value pkt 0 = 1) (hb : basisCheck pkt = true) (r : Fin 80) :
    value pkt (node pkt r.val) = packetMap pkt c (basisPolynomial r) := by
  suffices ∀ n, ∀ r : Fin 80, degree r = n →
      value pkt (node pkt r.val) = packetMap pkt c (basisPolynomial r) from this _ r rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro r hdegree
    have hr := List.all_eq_true.mp hb r (List.mem_finRange r)
    by_cases hu : r = 79
    · subst r
      simp only [↓reduceIte, beq_iff_eq] at hr
      rw [hr, h1, basis_unit, map_one]
    · obtain ⟨hd, hp, _⟩ := basis_step r hu
      have hparent := ih (degree (parent r)) (hdegree ▸ hd) (parent r) rfl
      have hi : Valid pkt (inputRef (coordinate r))
          (packetMap pkt c (MvPolynomial.X (Fin.ofNat 6 ((coordinate r).val + 2)))) := by
        intro _
        generalize coordinate r = k
        fin_cases k <;> simp [inputRef, packetMap]
      have hv := mulRef_sound pkt h h1 (inputRef (coordinate r))
        (cached (node pkt (parent r).val)) _ _ hi (fun _ ↦ hparent)
      have hc : verifies pkt
          (mulRef pkt (inputRef (coordinate r)) (cached (node pkt (parent r).val)))
          (node pkt r.val) = true := by simpa only [hu, ↓reduceIte] using hr
      rw [hp, map_mul]
      exact verifies_sound pkt _ _ _ hv hc

def frozenRef (pkt : ScalarPacket) (c : Fin 48) : Ref :=
  linRef pkt (List.ofFn fun r : Fin 80 ↦ (scalarCoefficient c r, cached (node pkt r.val)))

theorem frozenRef_sound (pkt : ScalarPacket) (c : Fin 48) (h : Arithmetic pkt)
    (h1 : value pkt 0 = 1) (hb : basisCheck pkt = true) :
    Valid pkt (frozenRef pkt c)
      (∑ r : Fin 80, (QcrSeedTraceTableNEval.evaluateVector (c.val : K)
        (vector QcrSeedTraceKernelData.numerator) r) • packetMap pkt c (basisPolynomial r)) := by
  have he := linRef_ofFn_sound pkt h 80 (scalarCoefficient c)
    (fun r ↦ cached (node pkt r.val))
    (fun r ↦ packetMap pkt c (basisPolynomial r))
    (fun r _ ↦ basisCheck_sound pkt c h h1 hb r)
  convert he using 1
  · rfl
  · apply Finset.sum_congr rfl
    intro r _
    rw [Algebra.smul_def]
    change algebraMap K _ ((vector QcrSeedTraceKernelData.numerator r).eval (c.val : K)) * _ = _
    rw [← frozen_scalar_binding]
    simp

end QcrSeedTraceTableNPacket

namespace QcrSeedTraceTableNPacket
open QcrSeedTraceTableNGmp QcrSeedTraceST QcrSeedTraceKernelCert
open QcrSeedTraceKernelCert.Model QcrSeedRegularPair
open scoped BigOperators Matrix

theorem decode_one : decode 80 1 = 1 := by
  have he : BinaryPacked.decode 8 80 1 = (1 : Polynomial Nat) := by
    apply AddMonoidAlgebra.ext
    apply Finsupp.ext
    intro j
    rw [BinaryPacked.coeff_decode, Polynomial.coeff_one]
    by_cases hz : j = 0
    · subst j; rfl
    · have hpow : 2 ^ 1 ≤ 2 ^ (8 * j) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      have hx : 1 < 2 ^ (8 * j) := lt_of_lt_of_le (by decide) hpow
      simp [Nat.div_eq_of_lt hx, hz]
  change Polynomial.map (Nat.castRingHom K) _ = _
  rw [he, Polynomial.map_one]

theorem decode_X : decode 80 256 = Polynomial.X := by
  have he : BinaryPacked.decode 8 80 256 = (Polynomial.X : Polynomial Nat) := by
    apply AddMonoidAlgebra.ext
    apply Finsupp.ext
    intro j
    rw [BinaryPacked.coeff_decode, Polynomial.coeff_X]
    by_cases hz : j = 0
    · subst j; rfl
    by_cases ho : j = 1
    · subst j; rfl
    · have hpow : 2 ^ 9 ≤ 2 ^ (8 * j) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      have hx : 256 < 2 ^ (8 * j) := lt_of_lt_of_le (by decide) hpow
      simp [Nat.div_eq_of_lt hx, Ne.symm ho]
  change Polynomial.map (Nat.castRingHom K) _ = _
  rw [he, Polynomial.map_X]

def inputCheck (pkt : ScalarPacket) : Bool :=
  decide (val pkt 0 = 1 ∧ val pkt 4 = 256 ∧ pkt.p / 2 ^ 640 = 1)

theorem input_one (pkt : ScalarPacket) (hi : inputCheck pkt = true) :
    value pkt 0 = 1 := by
  simp only [inputCheck, decide_eq_true_eq] at hi
  simp only [value, hi.1, decode_one, map_one]

theorem modulus_properties (pkt : ScalarPacket) (hi : inputCheck pkt = true) :
    (decode 81 pkt.p).Monic ∧ (decode 81 pkt.p).natDegree = 80 := by
  simp only [inputCheck, decide_eq_true_eq] at hi
  have hd : (decode 81 pkt.p).natDegree ≤ 80 :=
    Polynomial.natDegree_map_le.trans (Nat.le_pred_of_lt
      (BinaryPacked.degree_decode 8 81 pkt.p (by decide)))
  have hc : (decode 81 pkt.p).coeff 80 = 1 := by
    simp only [decode, Polynomial.coeff_map, BinaryPacked.coeff_decode,
      show (80 : Nat) < 81 by decide, ↓reduceIte, show 8 * 80 = 640 by rfl]
    change (((pkt.p / 2 ^ 640) % 256 : Nat) : K) = 1
    rw [hi.2.2]
    rfl
  exact ⟨Polynomial.monic_of_natDegree_le_of_coeff_eq_one 80 hd hc,
    Polynomial.natDegree_eq_of_le_of_coeff_ne_zero hd (by rw [hc]; exact one_ne_zero)⟩

def relationsCheck (pkt : ScalarPacket) : Bool :=
  (List.finRange 6).all fun j ↦
    (sourceNode pkt ⟨j.val, by omega⟩ == Packed.lane 10 j.val pkt.relations) &&
      (val pkt (Packed.lane 10 j.val pkt.relations) == 0)

theorem sourceAt_curve (j : Fin 6) :
    sourceAt ⟨j.val, by omega⟩ = QcrSeedTraceCert28.signedCurveExpr j := by
  fin_cases j <;> rfl

theorem relationsCheck_sound (pkt : ScalarPacket) (c : Fin 48)
    (h : Arithmetic pkt) (hi : inputCheck pkt = true)
    (hs : sourcesCheck pkt c = true) (hr : relationsCheck pkt = true) (j : Fin 6) :
    packetMap pkt c (shiftedGenerators j) = 0 := by
  have hv := sourcesCheck_sound pkt c h (input_one pkt hi) hs ⟨j.val, by omega⟩
  rw [sourceAt_curve] at hv
  have hz := List.all_eq_true.mp hr j (List.mem_finRange j)
  simp only [Bool.and_eq_true, beq_iff_eq] at hz
  rw [hz.1] at hv
  have hzero : value pkt (Packed.lane 10 j.val pkt.relations) = 0 := by
    unfold value
    rw [hz.2]
    have hd : decode 80 0 = 0 := by
      simp only [decode, BinaryPacked.decode_zero, Polynomial.map_zero]
    rw [hd]
    exact map_zero (AdjoinRoot.mk _)
  have he := hv.symm.trans hzero
  change originalMap pkt c (QcrSeedTraceST.curveGenerators j) = 0
  fin_cases j <;>
    simpa [QcrSeedTraceCert28.signedCurveExpr, Expr.denote_neg, curveExpr_eq] using he

noncomputable def quotientModel (pkt : ScalarPacket) (c : Fin 48)
    (h : Arithmetic pkt) (hi : inputCheck pkt = true)
    (hs : sourcesCheck pkt c = true) (hr : relationsCheck pkt = true) :
    QuotientModel (c.val : K) where
  modulus := decode 81 pkt.p
  generator j := decode 80 (val pkt (j.val + 1))
  monic := (modulus_properties pkt hi).1
  degree := (modulus_properties pkt hi).2
  last_generator := by
    have hx := (of_decide_eq_true hi : val pkt 0 = 1 ∧ val pkt 4 = 256 ∧ pkt.p / 2 ^ 640 = 1).2.1
    simpa only [show (3 : Fin 4).val + 1 = 4 by rfl, hx] using decode_X
  relations := relationsCheck_sound pkt c h hi hs hr

end QcrSeedTraceTableNPacket

namespace QcrSeedTraceTableNPacket
open QcrSeedTraceTableNGmp QcrSeedTraceST QcrSeedTraceKernelCert
open scoped BigOperators Matrix

def resultCheck (pkt : ScalarPacket) (c : Fin 48) : Bool :=
  verifies pkt (numeratorRef pkt c) pkt.numerator &&
    verifies pkt (frozenRef pkt c) pkt.frozen &&
    (val pkt pkt.numerator == val pkt pkt.frozen)

def packetCheck (c : Fin 48) (pkt : ScalarPacket) : Bool :=
  [arithmeticCheck pkt, inputCheck pkt, sourcesCheck pkt c, relationsCheck pkt,
    jacobianCheck pkt, chartCheck pkt, tangentCheck pkt, basisCheck pkt,
    resultCheck pkt c].all id

theorem scalar_comparison_of_packet (c : Fin 48) (pkt : ScalarPacket)
    (h : packetCheck c pkt = true) :
    QcrSeedTraceTableNEval.evaluateVector (c.val : K)
      (vector QcrSeedTraceKernelData.numerator) =
        QcrSeedTraceTableNEval.numeratorAt (c.val : K) := by
  simp only [packetCheck, List.all_cons, List.all_nil, id_eq,
    Bool.and_eq_true, and_true] at h
  rcases h with ⟨ha, hi, hs, hr, hj, hc, ht, hb, hres⟩
  have hA := arithmeticCheck_sound pkt ha
  have h1 := input_one pkt hi
  let m := quotientModel pkt c hA hi hs hr
  apply m.scalar_comparison_of_quotient
  have hn := verifies_sound pkt _ _ _
    (numeratorRef_sound pkt c hA h1 hs hj hc ht)
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hres).1).1
  have hf := verifies_sound pkt _ _ _
    (frozenRef_sound pkt c hA h1 hb)
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hres).1).2
  have he : value pkt pkt.frozen = value pkt pkt.numerator := by
    unfold value
    rw [Nat.eq_of_beq_eq_true (Bool.and_eq_true_iff.mp hres).2]
  exact hf.symm.trans (he.trans hn)

/-!
The reference interpreter returns a wire and a validity flag. Forcing each minor
before reusing it prevents the kernel from recomputing the same determinant
subexpressions. The lemmas below identify every shared computation with the
original packet interpreter; the scalar theorem types are unchanged.
-/

-- Force each reference before its wire and validity flag are used repeatedly.
noncomputable def withRef {α : Sort _} (r : Ref) (f : Ref → α) : α :=
  Packed.force r.wire fun w =>
    match r.ok with
    | false => f ⟨w, false⟩
    | true => f ⟨w, true⟩

theorem withRef_eq {α : Sort _} (r : Ref) (f : Ref → α) :
    withRef r f = f r := by
  cases r with
  | mk w h => cases h <;> simp only [withRef, Packed.force_eq]

noncomputable def cachedDeterminant3 (pkt : ScalarPacket) (M : Fin 3 → Fin 3 → Ref) : Ref :=
  withRef (linRef pkt [(1, mulRef pkt (M 2 0) oneRef)]) fun minor0 =>
  withRef (linRef pkt [(1, mulRef pkt (M 2 1) oneRef)]) fun minor1 =>
  withRef (linRef pkt [(1, mulRef pkt (M 2 2) oneRef)]) fun minor2 =>
  withRef (linRef pkt [(1, mulRef pkt (M 1 0) minor1), (108, mulRef pkt (M 1 1) minor0)]) fun minor01 =>
  withRef (linRef pkt [(1, mulRef pkt (M 1 0) minor2), (108, mulRef pkt (M 1 2) minor0)]) fun minor02 =>
  withRef (linRef pkt [(1, mulRef pkt (M 1 1) minor2), (108, mulRef pkt (M 1 2) minor1)]) fun minor12 =>
  linRef pkt [(1, mulRef pkt (M 0 0) minor12), (108, mulRef pkt (M 0 1) minor02), (1, mulRef pkt (M 0 2) minor01)]

theorem cachedDeterminant3_eq (pkt : ScalarPacket) (M : Fin 3 → Fin 3 → Ref) :
    cachedDeterminant3 pkt M = determinantRef pkt 3 M := by
  simp only [cachedDeterminant3, withRef_eq]
  rfl

noncomputable def cachedDeterminant4 (pkt : ScalarPacket) (M : Fin 4 → Fin 4 → Ref) : Ref :=
  withRef (linRef pkt [(1, mulRef pkt (M 3 0) oneRef)]) fun minor0 =>
  withRef (linRef pkt [(1, mulRef pkt (M 3 1) oneRef)]) fun minor1 =>
  withRef (linRef pkt [(1, mulRef pkt (M 3 2) oneRef)]) fun minor2 =>
  withRef (linRef pkt [(1, mulRef pkt (M 3 3) oneRef)]) fun minor3 =>
  withRef (linRef pkt [(1, mulRef pkt (M 2 0) minor1), (108, mulRef pkt (M 2 1) minor0)]) fun minor01 =>
  withRef (linRef pkt [(1, mulRef pkt (M 2 0) minor2), (108, mulRef pkt (M 2 2) minor0)]) fun minor02 =>
  withRef (linRef pkt [(1, mulRef pkt (M 2 0) minor3), (108, mulRef pkt (M 2 3) minor0)]) fun minor03 =>
  withRef (linRef pkt [(1, mulRef pkt (M 2 1) minor2), (108, mulRef pkt (M 2 2) minor1)]) fun minor12 =>
  withRef (linRef pkt [(1, mulRef pkt (M 2 1) minor3), (108, mulRef pkt (M 2 3) minor1)]) fun minor13 =>
  withRef (linRef pkt [(1, mulRef pkt (M 2 2) minor3), (108, mulRef pkt (M 2 3) minor2)]) fun minor23 =>
  withRef (linRef pkt [(1, mulRef pkt (M 1 0) minor12), (108, mulRef pkt (M 1 1) minor02), (1, mulRef pkt (M 1 2) minor01)]) fun minor012 =>
  withRef (linRef pkt [(1, mulRef pkt (M 1 0) minor13), (108, mulRef pkt (M 1 1) minor03), (1, mulRef pkt (M 1 3) minor01)]) fun minor013 =>
  withRef (linRef pkt [(1, mulRef pkt (M 1 0) minor23), (108, mulRef pkt (M 1 2) minor03), (1, mulRef pkt (M 1 3) minor02)]) fun minor023 =>
  withRef (linRef pkt [(1, mulRef pkt (M 1 1) minor23), (108, mulRef pkt (M 1 2) minor13), (1, mulRef pkt (M 1 3) minor12)]) fun minor123 =>
  linRef pkt [(1, mulRef pkt (M 0 0) minor123), (108, mulRef pkt (M 0 1) minor023), (1, mulRef pkt (M 0 2) minor013), (108, mulRef pkt (M 0 3) minor012)]

theorem cachedDeterminant4_eq (pkt : ScalarPacket) (M : Fin 4 → Fin 4 → Ref) :
    cachedDeterminant4 pkt M = determinantRef pkt 4 M := by
  simp only [cachedDeterminant4, withRef_eq]
  rfl

noncomputable def cachedDeterminant6 (pkt : ScalarPacket) (M : Fin 6 → Fin 6 → Ref) : Ref :=
  withRef (linRef pkt [(1, mulRef pkt (M 5 0) oneRef)]) fun minor0 =>
  withRef (linRef pkt [(1, mulRef pkt (M 5 1) oneRef)]) fun minor1 =>
  withRef (linRef pkt [(1, mulRef pkt (M 5 2) oneRef)]) fun minor2 =>
  withRef (linRef pkt [(1, mulRef pkt (M 5 3) oneRef)]) fun minor3 =>
  withRef (linRef pkt [(1, mulRef pkt (M 5 4) oneRef)]) fun minor4 =>
  withRef (linRef pkt [(1, mulRef pkt (M 5 5) oneRef)]) fun minor5 =>
  withRef (linRef pkt [(1, mulRef pkt (M 4 0) minor1), (108, mulRef pkt (M 4 1) minor0)]) fun minor01 =>
  withRef (linRef pkt [(1, mulRef pkt (M 4 0) minor2), (108, mulRef pkt (M 4 2) minor0)]) fun minor02 =>
  withRef (linRef pkt [(1, mulRef pkt (M 4 0) minor3), (108, mulRef pkt (M 4 3) minor0)]) fun minor03 =>
  withRef (linRef pkt [(1, mulRef pkt (M 4 0) minor4), (108, mulRef pkt (M 4 4) minor0)]) fun minor04 =>
  withRef (linRef pkt [(1, mulRef pkt (M 4 0) minor5), (108, mulRef pkt (M 4 5) minor0)]) fun minor05 =>
  withRef (linRef pkt [(1, mulRef pkt (M 4 1) minor2), (108, mulRef pkt (M 4 2) minor1)]) fun minor12 =>
  withRef (linRef pkt [(1, mulRef pkt (M 4 1) minor3), (108, mulRef pkt (M 4 3) minor1)]) fun minor13 =>
  withRef (linRef pkt [(1, mulRef pkt (M 4 1) minor4), (108, mulRef pkt (M 4 4) minor1)]) fun minor14 =>
  withRef (linRef pkt [(1, mulRef pkt (M 4 1) minor5), (108, mulRef pkt (M 4 5) minor1)]) fun minor15 =>
  withRef (linRef pkt [(1, mulRef pkt (M 4 2) minor3), (108, mulRef pkt (M 4 3) minor2)]) fun minor23 =>
  withRef (linRef pkt [(1, mulRef pkt (M 4 2) minor4), (108, mulRef pkt (M 4 4) minor2)]) fun minor24 =>
  withRef (linRef pkt [(1, mulRef pkt (M 4 2) minor5), (108, mulRef pkt (M 4 5) minor2)]) fun minor25 =>
  withRef (linRef pkt [(1, mulRef pkt (M 4 3) minor4), (108, mulRef pkt (M 4 4) minor3)]) fun minor34 =>
  withRef (linRef pkt [(1, mulRef pkt (M 4 3) minor5), (108, mulRef pkt (M 4 5) minor3)]) fun minor35 =>
  withRef (linRef pkt [(1, mulRef pkt (M 4 4) minor5), (108, mulRef pkt (M 4 5) minor4)]) fun minor45 =>
  withRef (linRef pkt [(1, mulRef pkt (M 3 0) minor12), (108, mulRef pkt (M 3 1) minor02), (1, mulRef pkt (M 3 2) minor01)]) fun minor012 =>
  withRef (linRef pkt [(1, mulRef pkt (M 3 0) minor13), (108, mulRef pkt (M 3 1) minor03), (1, mulRef pkt (M 3 3) minor01)]) fun minor013 =>
  withRef (linRef pkt [(1, mulRef pkt (M 3 0) minor14), (108, mulRef pkt (M 3 1) minor04), (1, mulRef pkt (M 3 4) minor01)]) fun minor014 =>
  withRef (linRef pkt [(1, mulRef pkt (M 3 0) minor15), (108, mulRef pkt (M 3 1) minor05), (1, mulRef pkt (M 3 5) minor01)]) fun minor015 =>
  withRef (linRef pkt [(1, mulRef pkt (M 3 0) minor23), (108, mulRef pkt (M 3 2) minor03), (1, mulRef pkt (M 3 3) minor02)]) fun minor023 =>
  withRef (linRef pkt [(1, mulRef pkt (M 3 0) minor24), (108, mulRef pkt (M 3 2) minor04), (1, mulRef pkt (M 3 4) minor02)]) fun minor024 =>
  withRef (linRef pkt [(1, mulRef pkt (M 3 0) minor25), (108, mulRef pkt (M 3 2) minor05), (1, mulRef pkt (M 3 5) minor02)]) fun minor025 =>
  withRef (linRef pkt [(1, mulRef pkt (M 3 0) minor34), (108, mulRef pkt (M 3 3) minor04), (1, mulRef pkt (M 3 4) minor03)]) fun minor034 =>
  withRef (linRef pkt [(1, mulRef pkt (M 3 0) minor35), (108, mulRef pkt (M 3 3) minor05), (1, mulRef pkt (M 3 5) minor03)]) fun minor035 =>
  withRef (linRef pkt [(1, mulRef pkt (M 3 0) minor45), (108, mulRef pkt (M 3 4) minor05), (1, mulRef pkt (M 3 5) minor04)]) fun minor045 =>
  withRef (linRef pkt [(1, mulRef pkt (M 3 1) minor23), (108, mulRef pkt (M 3 2) minor13), (1, mulRef pkt (M 3 3) minor12)]) fun minor123 =>
  withRef (linRef pkt [(1, mulRef pkt (M 3 1) minor24), (108, mulRef pkt (M 3 2) minor14), (1, mulRef pkt (M 3 4) minor12)]) fun minor124 =>
  withRef (linRef pkt [(1, mulRef pkt (M 3 1) minor25), (108, mulRef pkt (M 3 2) minor15), (1, mulRef pkt (M 3 5) minor12)]) fun minor125 =>
  withRef (linRef pkt [(1, mulRef pkt (M 3 1) minor34), (108, mulRef pkt (M 3 3) minor14), (1, mulRef pkt (M 3 4) minor13)]) fun minor134 =>
  withRef (linRef pkt [(1, mulRef pkt (M 3 1) minor35), (108, mulRef pkt (M 3 3) minor15), (1, mulRef pkt (M 3 5) minor13)]) fun minor135 =>
  withRef (linRef pkt [(1, mulRef pkt (M 3 1) minor45), (108, mulRef pkt (M 3 4) minor15), (1, mulRef pkt (M 3 5) minor14)]) fun minor145 =>
  withRef (linRef pkt [(1, mulRef pkt (M 3 2) minor34), (108, mulRef pkt (M 3 3) minor24), (1, mulRef pkt (M 3 4) minor23)]) fun minor234 =>
  withRef (linRef pkt [(1, mulRef pkt (M 3 2) minor35), (108, mulRef pkt (M 3 3) minor25), (1, mulRef pkt (M 3 5) minor23)]) fun minor235 =>
  withRef (linRef pkt [(1, mulRef pkt (M 3 2) minor45), (108, mulRef pkt (M 3 4) minor25), (1, mulRef pkt (M 3 5) minor24)]) fun minor245 =>
  withRef (linRef pkt [(1, mulRef pkt (M 3 3) minor45), (108, mulRef pkt (M 3 4) minor35), (1, mulRef pkt (M 3 5) minor34)]) fun minor345 =>
  withRef (linRef pkt [(1, mulRef pkt (M 2 0) minor123), (108, mulRef pkt (M 2 1) minor023), (1, mulRef pkt (M 2 2) minor013), (108, mulRef pkt (M 2 3) minor012)]) fun minor0123 =>
  withRef (linRef pkt [(1, mulRef pkt (M 2 0) minor124), (108, mulRef pkt (M 2 1) minor024), (1, mulRef pkt (M 2 2) minor014), (108, mulRef pkt (M 2 4) minor012)]) fun minor0124 =>
  withRef (linRef pkt [(1, mulRef pkt (M 2 0) minor125), (108, mulRef pkt (M 2 1) minor025), (1, mulRef pkt (M 2 2) minor015), (108, mulRef pkt (M 2 5) minor012)]) fun minor0125 =>
  withRef (linRef pkt [(1, mulRef pkt (M 2 0) minor134), (108, mulRef pkt (M 2 1) minor034), (1, mulRef pkt (M 2 3) minor014), (108, mulRef pkt (M 2 4) minor013)]) fun minor0134 =>
  withRef (linRef pkt [(1, mulRef pkt (M 2 0) minor135), (108, mulRef pkt (M 2 1) minor035), (1, mulRef pkt (M 2 3) minor015), (108, mulRef pkt (M 2 5) minor013)]) fun minor0135 =>
  withRef (linRef pkt [(1, mulRef pkt (M 2 0) minor145), (108, mulRef pkt (M 2 1) minor045), (1, mulRef pkt (M 2 4) minor015), (108, mulRef pkt (M 2 5) minor014)]) fun minor0145 =>
  withRef (linRef pkt [(1, mulRef pkt (M 2 0) minor234), (108, mulRef pkt (M 2 2) minor034), (1, mulRef pkt (M 2 3) minor024), (108, mulRef pkt (M 2 4) minor023)]) fun minor0234 =>
  withRef (linRef pkt [(1, mulRef pkt (M 2 0) minor235), (108, mulRef pkt (M 2 2) minor035), (1, mulRef pkt (M 2 3) minor025), (108, mulRef pkt (M 2 5) minor023)]) fun minor0235 =>
  withRef (linRef pkt [(1, mulRef pkt (M 2 0) minor245), (108, mulRef pkt (M 2 2) minor045), (1, mulRef pkt (M 2 4) minor025), (108, mulRef pkt (M 2 5) minor024)]) fun minor0245 =>
  withRef (linRef pkt [(1, mulRef pkt (M 2 0) minor345), (108, mulRef pkt (M 2 3) minor045), (1, mulRef pkt (M 2 4) minor035), (108, mulRef pkt (M 2 5) minor034)]) fun minor0345 =>
  withRef (linRef pkt [(1, mulRef pkt (M 2 1) minor234), (108, mulRef pkt (M 2 2) minor134), (1, mulRef pkt (M 2 3) minor124), (108, mulRef pkt (M 2 4) minor123)]) fun minor1234 =>
  withRef (linRef pkt [(1, mulRef pkt (M 2 1) minor235), (108, mulRef pkt (M 2 2) minor135), (1, mulRef pkt (M 2 3) minor125), (108, mulRef pkt (M 2 5) minor123)]) fun minor1235 =>
  withRef (linRef pkt [(1, mulRef pkt (M 2 1) minor245), (108, mulRef pkt (M 2 2) minor145), (1, mulRef pkt (M 2 4) minor125), (108, mulRef pkt (M 2 5) minor124)]) fun minor1245 =>
  withRef (linRef pkt [(1, mulRef pkt (M 2 1) minor345), (108, mulRef pkt (M 2 3) minor145), (1, mulRef pkt (M 2 4) minor135), (108, mulRef pkt (M 2 5) minor134)]) fun minor1345 =>
  withRef (linRef pkt [(1, mulRef pkt (M 2 2) minor345), (108, mulRef pkt (M 2 3) minor245), (1, mulRef pkt (M 2 4) minor235), (108, mulRef pkt (M 2 5) minor234)]) fun minor2345 =>
  withRef (linRef pkt [(1, mulRef pkt (M 1 0) minor1234), (108, mulRef pkt (M 1 1) minor0234), (1, mulRef pkt (M 1 2) minor0134), (108, mulRef pkt (M 1 3) minor0124), (1, mulRef pkt (M 1 4) minor0123)]) fun minor01234 =>
  withRef (linRef pkt [(1, mulRef pkt (M 1 0) minor1235), (108, mulRef pkt (M 1 1) minor0235), (1, mulRef pkt (M 1 2) minor0135), (108, mulRef pkt (M 1 3) minor0125), (1, mulRef pkt (M 1 5) minor0123)]) fun minor01235 =>
  withRef (linRef pkt [(1, mulRef pkt (M 1 0) minor1245), (108, mulRef pkt (M 1 1) minor0245), (1, mulRef pkt (M 1 2) minor0145), (108, mulRef pkt (M 1 4) minor0125), (1, mulRef pkt (M 1 5) minor0124)]) fun minor01245 =>
  withRef (linRef pkt [(1, mulRef pkt (M 1 0) minor1345), (108, mulRef pkt (M 1 1) minor0345), (1, mulRef pkt (M 1 3) minor0145), (108, mulRef pkt (M 1 4) minor0135), (1, mulRef pkt (M 1 5) minor0134)]) fun minor01345 =>
  withRef (linRef pkt [(1, mulRef pkt (M 1 0) minor2345), (108, mulRef pkt (M 1 2) minor0345), (1, mulRef pkt (M 1 3) minor0245), (108, mulRef pkt (M 1 4) minor0235), (1, mulRef pkt (M 1 5) minor0234)]) fun minor02345 =>
  withRef (linRef pkt [(1, mulRef pkt (M 1 1) minor2345), (108, mulRef pkt (M 1 2) minor1345), (1, mulRef pkt (M 1 3) minor1245), (108, mulRef pkt (M 1 4) minor1235), (1, mulRef pkt (M 1 5) minor1234)]) fun minor12345 =>
  linRef pkt [(1, mulRef pkt (M 0 0) minor12345), (108, mulRef pkt (M 0 1) minor02345), (1, mulRef pkt (M 0 2) minor01345), (108, mulRef pkt (M 0 3) minor01245), (1, mulRef pkt (M 0 4) minor01235), (108, mulRef pkt (M 0 5) minor01234)]

theorem cachedDeterminant6_eq (pkt : ScalarPacket) (M : Fin 6 → Fin 6 → Ref) :
    cachedDeterminant6 pkt M = determinantRef pkt 6 M := by
  simp only [cachedDeterminant6, withRef_eq]
  rfl

noncomputable def sharedNumeratorRef (pkt : ScalarPacket) (c : Fin 48) : Ref :=
  withRef (spatialRefs pkt c 0) fun a =>
  withRef (spatialRefs pkt c 1) fun b =>
    let xs := ![a, b, inputRef 0, inputRef 1, inputRef 2, inputRef 3]
    mulRef pkt (productRef pkt xs [0, 0, 0, 3, 3, 3])
      (cachedDeterminant6 pkt
        ![xs, liftRefs pkt 0, liftRefs pkt 1,
          (fun j => cached (tangentNode pkt 0 j)),
          (fun j => cached (tangentNode pkt 1 j)),
          (fun j => cached (tangentNode pkt 2 j))])

theorem sharedNumeratorRef_eq (pkt : ScalarPacket) (c : Fin 48) :
    sharedNumeratorRef pkt c = numeratorRef pkt c := by
  simp only [sharedNumeratorRef, withRef_eq, cachedDeterminant6_eq]
  rfl

noncomputable def sharedJacobianCheck (pkt : ScalarPacket) : Bool :=
  verifies pkt (cachedDeterminant4 pkt (jacRefs pkt)) (jacDetNode pkt) &&
    (List.finRange 4).all (fun i => (List.finRange 4).all fun j =>
      verifies pkt (linRef pkt [(sign (i.val + j.val), cachedDeterminant3 pkt
        (fun r s => jacRefs pkt (j.succAbove r) (i.succAbove s)))]) (adjNode pkt i j))

theorem sharedJacobianCheck_eq (pkt : ScalarPacket) :
    sharedJacobianCheck pkt = jacobianCheck pkt := by
  simp only [sharedJacobianCheck, cachedDeterminant4_eq, cachedDeterminant3_eq,
    jacobianCheck, adjRef]

noncomputable def sharedResultCheck (pkt : ScalarPacket) (c : Fin 48) : Bool :=
  verifies pkt (sharedNumeratorRef pkt c) pkt.numerator &&
    verifies pkt (frozenRef pkt c) pkt.frozen &&
    (val pkt pkt.numerator == val pkt pkt.frozen)

theorem sharedResultCheck_eq (pkt : ScalarPacket) (c : Fin 48) :
    sharedResultCheck pkt c = resultCheck pkt c := by
  simp only [sharedResultCheck, sharedNumeratorRef_eq, resultCheck]

-- The packed basis geometry is the representation used in Table J.
noncomputable def geometryData : ℕ := nat_lit 0x4f0000024f000020cf0000224d000040cd0000424b000060cb0002014f00020248000220c800022246000240c60004014800040243000420c3000440c1000601430006023f000620bf0008013f002001cf0020023b002020bb00202239002040b900204237002060b70022013b00220234002220b400222232002240b2002401340024022f002420af0026012f004001bb0040022b004020ab00402229004040a900404227004060a70042012b00420224004220a400422222004240a2004401240044021f0044209f0046011f006001ab0060021b0060209b00602219006040990062011b0062021600622096006401160080019b00800212008020920080221000804090008201120082020d0082208d0084010d00a0019200a0020900a0208900a2010900c0018900c0020500c0208500c2010500e0018501000181
noncomputable def geometryCode (i : Fin 80) : ℕ :=
  Nat.land (Nat.shiftRight geometryData (Nat.mul 32 i.val)) (2 ^ 32 - 1)
noncomputable def fastParent (i : Fin 80) : Fin 80 := Fin.ofNat 80 (Nat.land (geometryCode i) 127)
noncomputable def fastCoordinate (i : Fin 80) : Fin 4 := Fin.ofNat 4 (Nat.land (Nat.shiftRight (geometryCode i) 7) 3)

theorem geometry_check : ∀ i : Fin 80,
    fastParent i = QcrSeedTraceKernelCert.Model.parent i ∧
      fastCoordinate i = QcrSeedTraceKernelCert.Model.coordinate i := by decide +kernel

noncomputable def sharedBasisCheck (pkt : ScalarPacket) : Bool :=
  (List.finRange 80).all fun r => if r = 79 then node pkt r.val == 0 else
    verifies pkt (mulRef pkt (inputRef (fastCoordinate r)) (cached (node pkt (fastParent r).val)))
      (node pkt r.val)

theorem sharedBasisCheck_eq (pkt : ScalarPacket) :
    sharedBasisCheck pkt = basisCheck pkt := by
  simp only [sharedBasisCheck, basisCheck, fun i => (geometry_check i).1,
    fun i => (geometry_check i).2]

noncomputable def sharedPacketCheck (c : Fin 48) (pkt : ScalarPacket) : Bool :=
  [arithmeticCheck pkt, inputCheck pkt, sourcesCheck pkt c, relationsCheck pkt,
    sharedJacobianCheck pkt, chartCheck pkt, tangentCheck pkt, sharedBasisCheck pkt,
    sharedResultCheck pkt c].all id

theorem sharedPacketCheck_sound (c : Fin 48) (pkt : ScalarPacket)
    (h : sharedPacketCheck c pkt = true) : packetCheck c pkt = true := by
  simpa only [sharedPacketCheck, sharedJacobianCheck_eq, sharedBasisCheck_eq,
    sharedResultCheck_eq, packetCheck] using h

end QcrSeedTraceTableNPacket
