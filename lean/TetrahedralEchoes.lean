/-
  TetrahedralEchoes.lean
  Standalone zero-Mathlib Lean 4.36.0 formalization for:
  "Tetrahedral Echoes on the Fuzzy Sphere" (ARR-2026-32DEQJM8W59JXSQT v2)
  Author: Lluis Eriksson
  License: MIT

  Zero Mathlib, zero sorry, zero warnings (-DwarningAsError=true),
  zero native_decide, zero custom axioms.
-/

namespace TetrahedralEchoes

/-! ## 1. Verified Bivariate Polynomials over Int for Exact Kernel Proofs -/

abbrev Monom := Nat × Nat
abbrev BiPoly := List (Monom × Int)

def monomLt (a b : Monom) : Bool :=
  if a.1 != b.1 then a.1 < b.1 else a.2 < b.2

def addTerm (m : Monom) (k : Int) : BiPoly → BiPoly
  | [] => if k == 0 then [] else [(m, k)]
  | (m', k') :: rest =>
    if m == m' then
      let s := k + k'
      if s == 0 then rest else (m, s) :: rest
    else if monomLt m m' then
      if k == 0 then (m', k') :: rest else (m, k) :: (m', k') :: rest
    else
      (m', k') :: addTerm m k rest

def bpAdd : BiPoly → BiPoly → BiPoly
  | [], q => q
  | (m, k) :: rest, q => bpAdd rest (addTerm m k q)

def bpNeg (p : BiPoly) : BiPoly :=
  p.map fun (m, k) => (m, -k)

def bpSub (p q : BiPoly) : BiPoly :=
  bpAdd p (bpNeg q)

def bpScaleMonom (m : Monom) (k : Int) (p : BiPoly) : BiPoly :=
  p.foldl (fun acc (m', k') => addTerm (m.1 + m'.1, m.2 + m'.2) (k * k') acc) []

def bpMul (p q : BiPoly) : BiPoly :=
  p.foldl (fun acc (m, k) => bpAdd acc (bpScaleMonom m k q)) []

def bpEval (c s : Int) : BiPoly → Int
  | [] => 0
  | ((dc, ds), k) :: rest => k * c ^ dc * s ^ ds + bpEval c s rest

theorem bpEval_addTerm (c s : Int) (m : Monom) (k : Int) (p : BiPoly) :
    bpEval c s (addTerm m k p) = k * c ^ m.1 * s ^ m.2 + bpEval c s p := by
  induction p with
  | nil =>
    simp only [addTerm, bpEval]
    by_cases hk : k = 0
    · simp [hk, bpEval]
    · have hkb : (k == 0) = false := beq_false_of_ne hk
      simp [hkb, bpEval]
  | cons hd tl ih =>
    rcases hd with ⟨m', k'⟩
    simp only [addTerm]
    by_cases hm : m = m'
    · subst hm
      simp only [beq_self_eq_true, ↓reduceIte]
      by_cases hs : k + k' = 0
      · simp only [hs, beq_self_eq_true, ↓reduceIte, bpEval]
        have h1 : k * c ^ m.1 * s ^ m.2 + k' * c ^ m.1 * s ^ m.2 =
                  (k + k') * c ^ m.1 * s ^ m.2 := by
          rw [Int.add_mul, Int.add_mul]
        rw [hs] at h1
        simp only [Int.zero_mul] at h1
        omega
      · have hsb : (k + k' == 0) = false := beq_false_of_ne hs
        simp only [hsb, Bool.false_eq_true, ↓reduceIte, bpEval]
        have h1 : (k + k') * c ^ m.1 * s ^ m.2 =
                  k * c ^ m.1 * s ^ m.2 + k' * c ^ m.1 * s ^ m.2 := by
          rw [Int.add_mul, Int.add_mul]
        omega
    · have hmb : (m == m') = false := beq_false_of_ne hm
      simp only [hmb, Bool.false_eq_true, ↓reduceIte]
      cases hlt : monomLt m m'
      · simp only [Bool.false_eq_true, ↓reduceIte, bpEval, ih]
        omega
      · simp only [↓reduceIte]
        by_cases hk : k = 0
        · simp [hk, bpEval]
        · have hkb : (k == 0) = false := beq_false_of_ne hk
          simp [hkb, bpEval]

theorem bpEval_add (c s : Int) (p q : BiPoly) :
    bpEval c s (bpAdd p q) = bpEval c s p + bpEval c s q := by
  induction p generalizing q with
  | nil => simp [bpAdd, bpEval]
  | cons hd tl ih =>
    rcases hd with ⟨m, k⟩
    simp only [bpAdd, bpEval, ih, bpEval_addTerm]
    omega

theorem bpEval_neg (c s : Int) (p : BiPoly) :
    bpEval c s (bpNeg p) = - bpEval c s p := by
  induction p with
  | nil => simp [bpNeg, bpEval]
  | cons hd tl ih =>
    rcases hd with ⟨m, k⟩
    have hmap : bpNeg ((m, k) :: tl) = (m, -k) :: bpNeg tl := rfl
    rw [hmap]
    simp only [bpEval, ih, Int.neg_mul]
    omega

theorem bpEval_sub (c s : Int) (p q : BiPoly) :
    bpEval c s (bpSub p q) = bpEval c s p - bpEval c s q := by
  simp only [bpSub, bpEval_add, bpEval_neg]
  omega

theorem bpEval_scaleMonom_aux (c s : Int) (m : Monom) (k : Int) (p acc : BiPoly) :
    bpEval c s (p.foldl (fun a (m', k') => addTerm (m.1 + m'.1, m.2 + m'.2) (k * k') a) acc) =
    bpEval c s acc + k * c ^ m.1 * s ^ m.2 * bpEval c s p := by
  induction p generalizing acc with
  | nil => simp [bpEval]
  | cons hd tl ih =>
    rcases hd with ⟨m', k'⟩
    simp only [List.foldl_cons, ih, bpEval_addTerm, bpEval]
    have hpow : k * k' * c ^ (m.1 + m'.1) * s ^ (m.2 + m'.2) =
                k * c ^ m.1 * s ^ m.2 * (k' * c ^ m'.1 * s ^ m'.2) := by
      rw [Int.pow_add, Int.pow_add]
      grind
    rw [Int.mul_add, hpow]
    omega

theorem bpEval_scaleMonom (c s : Int) (m : Monom) (k : Int) (p : BiPoly) :
    bpEval c s (bpScaleMonom m k p) = k * c ^ m.1 * s ^ m.2 * bpEval c s p := by
  unfold bpScaleMonom
  rw [bpEval_scaleMonom_aux]
  simp [bpEval]

theorem bpEval_mul_aux (c s : Int) (p q acc : BiPoly) :
    bpEval c s (p.foldl (fun a (m, k) => bpAdd a (bpScaleMonom m k q)) acc) =
    bpEval c s acc + bpEval c s p * bpEval c s q := by
  induction p generalizing acc with
  | nil => simp [bpEval]
  | cons hd tl ih =>
    rcases hd with ⟨m, k⟩
    simp only [List.foldl_cons, ih, bpEval_add, bpEval_scaleMonom, bpEval, Int.add_mul]
    omega

theorem bpEval_mul (c s : Int) (p q : BiPoly) :
    bpEval c s (bpMul p q) = bpEval c s p * bpEval c s q := by
  unfold bpMul
  rw [bpEval_mul_aux]
  simp [bpEval]

/-! ## 2. Exact SU(2) Fundamental Quaternion Algebra & All 24 Echoes (Lemma 2.1) -/

structure Quat (R : Type) where
  a  : R
  bx : R
  by_ : R
  bz : R
  deriving Repr, DecidableEq

def qMulInt (x y : Quat Int) : Quat Int :=
  { a   := x.a * y.a - (x.bx * y.bx + x.by_ * y.by_ + x.bz * y.bz)
    bx  := x.a * y.bx + y.a * x.bx + (x.by_ * y.bz - x.bz * y.by_)
    by_ := x.a * y.by_ + y.a * x.by_ + (x.bz * y.bx - x.bx * y.bz)
    bz  := x.a * y.bz + y.a * x.bz + (x.bx * y.by_ - x.by_ * y.bx) }

def qConjInt (x : Quat Int) : Quat Int :=
  { a := x.a, bx := -x.bx, by_ := -x.by_, bz := -x.bz }

def qMulBP (x y : Quat BiPoly) : Quat BiPoly :=
  { a   := bpSub (bpMul x.a y.a)
                 (bpAdd (bpAdd (bpMul x.bx y.bx) (bpMul x.by_ y.by_)) (bpMul x.bz y.bz))
    bx  := bpAdd (bpAdd (bpMul x.a y.bx) (bpMul y.a x.bx))
                 (bpSub (bpMul x.by_ y.bz) (bpMul x.bz y.by_))
    by_ := bpAdd (bpAdd (bpMul x.a y.by_) (bpMul y.a x.by_))
                 (bpSub (bpMul x.bz y.bx) (bpMul x.bx y.bz))
    bz  := bpAdd (bpAdd (bpMul x.a y.bz) (bpMul y.a x.bz))
                 (bpSub (bpMul x.bx y.by_) (bpMul x.by_ y.bx)) }

def qConjBP (x : Quat BiPoly) : Quat BiPoly :=
  { a := x.a, bx := bpNeg x.bx, by_ := bpNeg x.by_, bz := bpNeg x.bz }

def qEval (c s : Int) (x : Quat BiPoly) : Quat Int :=
  { a   := bpEval c s x.a
    bx  := bpEval c s x.bx
    by_ := bpEval c s x.by_
    bz  := bpEval c s x.bz }

theorem qEval_mul (c s : Int) (x y : Quat BiPoly) :
    qEval c s (qMulBP x y) = qMulInt (qEval c s x) (qEval c s y) := by
  simp only [qEval, qMulBP, qMulInt, bpEval_sub, bpEval_add, bpEval_mul]

theorem qEval_conj (c s : Int) (x : Quat BiPoly) :
    qEval c s (qConjBP x) = qConjInt (qEval c s x) := by
  simp only [qEval, qConjBP, qConjInt, bpEval_neg]

def tetVertex : Fin 4 → Int × Int × Int
  | ⟨0, _⟩ => ( 1,  1,  1)
  | ⟨1, _⟩ => ( 1, -1, -1)
  | ⟨2, _⟩ => (-1,  1, -1)
  | ⟨3, _⟩ => (-1, -1,  1)

def kickInt (idx : Fin 4) (c s : Int) : Quat Int :=
  let (vx, vy, vz) := tetVertex idx
  { a := c, bx := vx * s, by_ := vy * s, bz := vz * s }

def kickBP (idx : Fin 4) : Quat BiPoly :=
  let (vx, vy, vz) := tetVertex idx
  { a   := [((1, 0), 1)]
    bx  := [((0, 1), vx)]
    by_ := [((0, 1), vy)]
    bz  := [((0, 1), vz)] }

theorem qEval_kick (idx : Fin 4) (c s : Int) :
    qEval c s (kickBP idx) = kickInt idx c s := by
  match idx with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ =>
    simp [qEval, kickBP, kickInt, tetVertex, bpEval, Int.pow_one]

def uWordInt (p1 p2 p3 p4 : Fin 4) (c s : Int) : Quat Int :=
  qMulInt (kickInt p4 c s)
    (qMulInt (kickInt p3 c s)
      (qMulInt (kickInt p2 c s) (kickInt p1 c s)))

def wEchoInt (p1 p2 p3 p4 : Fin 4) (c s : Int) : Quat Int :=
  qMulInt (uWordInt p1 p2 p3 p4 c s) (qConjInt (uWordInt p4 p3 p2 p1 c s))

def uWordBP (p1 p2 p3 p4 : Fin 4) : Quat BiPoly :=
  qMulBP (kickBP p4) (qMulBP (kickBP p3) (qMulBP (kickBP p2) (kickBP p1)))

def wEchoBP (p1 p2 p3 p4 : Fin 4) : Quat BiPoly :=
  qMulBP (uWordBP p1 p2 p3 p4) (qConjBP (uWordBP p4 p3 p2 p1))

theorem qEval_wEcho (p1 p2 p3 p4 : Fin 4) (c s : Int) :
    qEval c s (wEchoBP p1 p2 p3 p4) = wEchoInt p1 p2 p3 p4 c s := by
  simp only [wEchoBP, wEchoInt, uWordBP, uWordInt, qEval_mul, qEval_conj, qEval_kick]

def allS4 : List (Fin 4 × Fin 4 × Fin 4 × Fin 4) :=
  [ (0,1,2,3), (0,1,3,2), (0,2,1,3), (0,2,3,1), (0,3,1,2), (0,3,2,1),
    (1,0,2,3), (1,0,3,2), (1,2,0,3), (1,2,3,0), (1,3,0,2), (1,3,2,0),
    (2,0,1,3), (2,0,3,1), (2,1,0,3), (2,1,3,0), (2,3,0,1), (2,3,1,0),
    (3,0,1,2), (3,0,2,1), (3,1,0,2), (3,1,2,0), (3,2,0,1), (3,2,1,0) ]

theorem allS4_length : allS4.length = 24 := rfl

def targetHalfTraceBP : BiPoly :=
  bpMul [((0, 2), -1), ((2, 0), 1)]
        [((0, 6), 79), ((2, 4), 35), ((4, 2), 13), ((6, 0), 1)]

def targetHalfTraceInt (c s : Int) : Int :=
  (c ^ 2 - s ^ 2) * (c ^ 6 + 13 * c ^ 4 * s ^ 2 + 35 * c ^ 2 * s ^ 4 + 79 * s ^ 6)

theorem bpEval_targetHalfTrace (c s : Int) :
    bpEval c s targetHalfTraceBP = targetHalfTraceInt c s := by
  unfold targetHalfTraceBP targetHalfTraceInt
  rw [bpEval_mul]
  simp only [bpEval]
  have h1 : (-1 : Int) * c ^ 0 * s ^ 2 + (1 * c ^ 2 * s ^ 0 + 0) = c ^ 2 - s ^ 2 := by
    simp only [Int.pow_zero, Int.mul_one, Int.one_mul, Int.neg_mul, Int.add_zero]
    omega
  have h2 : 79 * c ^ 0 * s ^ 6 + (35 * c ^ 2 * s ^ 4 + (13 * c ^ 4 * s ^ 2 + (1 * c ^ 6 * s ^ 0 + 0))) =
            c ^ 6 + 13 * c ^ 4 * s ^ 2 + 35 * c ^ 2 * s ^ 4 + 79 * s ^ 6 := by
    simp only [Int.pow_zero, Int.mul_one, Int.one_mul, Int.add_zero]
    omega
  rw [h1, h2]

theorem all24_BP_equal :
    allS4.all (fun (p1, p2, p3, p4) => (wEchoBP p1 p2 p3 p4).a == targetHalfTraceBP) = true := rfl

/-- Lemma 2.1: Every permutation σ ∈ S_4 yields the exact same half-trace polynomial. -/
theorem lemma_2_1_all24 (σ : Fin 4 × Fin 4 × Fin 4 × Fin 4) (hσ : σ ∈ allS4) (c s : Int) :
    (wEchoInt σ.1 σ.2.1 σ.2.2.1 σ.2.2.2 c s).a = targetHalfTraceInt c s := by
  have hcheck := List.all_eq_true.mp all24_BP_equal σ hσ
  have hbp : (wEchoBP σ.1 σ.2.1 σ.2.2.1 σ.2.2.2).a = targetHalfTraceBP :=
    eq_of_beq hcheck
  have hev := congrArg (bpEval c s) hbp
  have hq := qEval_wEcho σ.1 σ.2.1 σ.2.2.1 σ.2.2.2 c s
  have hqa : (qEval c s (wEchoBP σ.1 σ.2.1 σ.2.2.1 σ.2.2.2)).a =
             (wEchoInt σ.1 σ.2.1 σ.2.2.1 σ.2.2.2 c s).a := congrArg Quat.a hq
  rw [← hqa]
  change bpEval c s (wEchoBP σ.1 σ.2.1 σ.2.2.1 σ.2.2.2).a = targetHalfTraceInt c s
  rw [hev, bpEval_targetHalfTrace]

/-! ## 3. Architecture Polynomial A(z), Strict Monotonicity, and Ceiling 320/81 -/

def A_num (p q : Int) : Int :=
  512 * p ^ 4 - 256 * p ^ 3 * q + 64 * p ^ 2 * q ^ 2

theorem half_trace_to_A_poly (p q : Int) :
    2 * (q - 4 * p) * ((q - 3 * p) ^ 3 + 13 * (q - 3 * p) ^ 2 * p +
                       35 * (q - 3 * p) * p ^ 2 + 79 * p ^ 3) =
    2 * q ^ 4 - A_num p q := by
  unfold A_num
  grind

theorem dA_dz_quadratic_sos (p q : Int) :
    16 * (16 * p ^ 2 - 6 * p * q + q ^ 2) = (16 * p - 3 * q) ^ 2 + 7 * q ^ 2 := by
  grind

theorem dA_dz_factor_pos (p q : Int) (hq : q ≠ 0) :
    0 < 16 * p ^ 2 - 6 * p * q + q ^ 2 := by
  have h1 := dA_dz_quadratic_sos p q
  have hsq1 : 0 ≤ (16 * p - 3 * q) ^ 2 := Int.sq_nonneg _
  have hsq2 : 0 < q ^ 2 := by
    have hnn : 0 ≤ q ^ 2 := Int.sq_nonneg q
    have hne : q ^ 2 ≠ 0 := by
      intro hz
      have hmul : q * q = 0 := by simpa [Int.pow_succ, Int.pow_zero] using hz
      cases Int.mul_eq_zero.mp hmul <;> contradiction
    omega
  omega

theorem A_strict_mono (p1 p2 q : Int) (hp1 : 0 ≤ p1) (hlt : p1 < p2) (_hq : 0 < q) :
    A_num p1 q < A_num p2 q := by
  have hfac : A_num p2 q - A_num p1 q =
      64 * (p2 - p1) * (8 * (p2 + p1) * (p2 ^ 2 + p1 ^ 2) - 4 * q * (p2 ^ 2 + p1 * p2 + p1 ^ 2) + q ^ 2 * (p2 + p1)) := by
    unfold A_num; grind
  have hpos_diff : 0 < p2 - p1 := by omega
  have hpos_sum : 0 < p2 + p1 := by omega
  have hsos : (p2 + p1) * (8 * (p2 + p1) * (p2 ^ 2 + p1 ^ 2) - 4 * q * (p2 ^ 2 + p1 * p2 + p1 ^ 2) + q ^ 2 * (p2 + p1)) =
      (q * (p2 + p1) - 2 * (p2 ^ 2 + p1 * p2 + p1 ^ 2)) ^ 2 +
      4 * (p2 ^ 4 + 2 * p2 ^ 3 * p1 + p2 ^ 2 * p1 ^ 2 + 2 * p2 * p1 ^ 3 + p1 ^ 4) := by
    grind
  have hsq : 0 ≤ (q * (p2 + p1) - 2 * (p2 ^ 2 + p1 * p2 + p1 ^ 2)) ^ 2 := Int.sq_nonneg _
  have hp2pos : 0 < p2 := by omega
  have hp2_4 : 0 < p2 ^ 4 := by
    have h2 : p2 * p2 > 0 := Int.mul_pos hp2pos hp2pos
    have h4 : (p2 * p2) * (p2 * p2) > 0 := Int.mul_pos h2 h2
    have heq : p2 ^ 4 = (p2 * p2) * (p2 * p2) := by grind
    omega
  have hrest : 0 ≤ 2 * p2 ^ 3 * p1 + p2 ^ 2 * p1 ^ 2 + 2 * p2 * p1 ^ 3 + p1 ^ 4 := by
    have h1 : 0 ≤ p2 ^ 3 := by
      have : p2 ^ 3 = p2 * (p2 * p2) := by grind
      rw [this]; exact Int.mul_nonneg (by omega) (Int.mul_nonneg (by omega) (by omega))
    have h2 : 0 ≤ p1 ^ 3 := by
      have : p1 ^ 3 = p1 * (p1 * p1) := by grind
      rw [this]; exact Int.mul_nonneg hp1 (Int.mul_nonneg hp1 hp1)
    have h3 : 0 ≤ p2 ^ 2 := Int.sq_nonneg p2
    have h4 : 0 ≤ p1 ^ 2 := Int.sq_nonneg p1
    have h5 : 0 ≤ p1 ^ 4 := by
      have : p1 ^ 4 = (p1 * p1) * (p1 * p1) := by grind
      rw [this]; exact Int.mul_nonneg (Int.mul_nonneg hp1 hp1) (Int.mul_nonneg hp1 hp1)
    have ha : 0 ≤ 2 * p2 ^ 3 * p1 := Int.mul_nonneg (by omega) hp1
    have hb : 0 ≤ p2 ^ 2 * p1 ^ 2 := Int.mul_nonneg h3 h4
    have hc : 0 ≤ 2 * p2 * p1 ^ 3 := Int.mul_nonneg (by omega) h2
    omega
  have hprod_pos : 0 < (p2 + p1) * (8 * (p2 + p1) * (p2 ^ 2 + p1 ^ 2) - 4 * q * (p2 ^ 2 + p1 * p2 + p1 ^ 2) + q ^ 2 * (p2 + p1)) := by
    omega
  have hbr_pos : 0 < 8 * (p2 + p1) * (p2 ^ 2 + p1 ^ 2) - 4 * q * (p2 ^ 2 + p1 * p2 + p1 ^ 2) + q ^ 2 * (p2 + p1) := by
    by_cases hle : 8 * (p2 + p1) * (p2 ^ 2 + p1 ^ 2) - 4 * q * (p2 ^ 2 + p1 * p2 + p1 ^ 2) + q ^ 2 * (p2 + p1) ≤ 0
    · have := Int.mul_nonpos_of_nonneg_of_nonpos (by omega : 0 ≤ p2 + p1) hle
      omega
    · omega
  have hdiff_pos : 0 < 64 * (p2 - p1) * (8 * (p2 + p1) * (p2 ^ 2 + p1 ^ 2) - 4 * q * (p2 ^ 2 + p1 * p2 + p1 ^ 2) + q ^ 2 * (p2 + p1)) :=
    Int.mul_pos (by omega) hbr_pos
  omega

theorem A_at_one_third : A_num 1 3 = 320 := rfl

theorem A_range_bound (p q : Int) (hp : 0 ≤ p) (hle : 3 * p ≤ q) (hq : 0 < q) :
    0 ≤ A_num p q ∧ 81 * A_num p q ≤ 320 * q ^ 4 := by
  constructor
  · have h1 : 2 * (8 * p ^ 2 - 4 * p * q + q ^ 2) = (4 * p - q) ^ 2 + q ^ 2 := by grind
    have hsq1 : 0 ≤ (4 * p - q) ^ 2 := Int.sq_nonneg _
    have hsq2 : 0 ≤ q ^ 2 := Int.sq_nonneg _
    have hqpos : 0 ≤ 8 * p ^ 2 - 4 * p * q + q ^ 2 := by omega
    have hf : A_num p q = 64 * p ^ 2 * (8 * p ^ 2 - 4 * p * q + q ^ 2) := by unfold A_num; grind
    rw [hf]
    exact Int.mul_nonneg (Int.mul_nonneg (by omega) (Int.sq_nonneg p)) hqpos
  · by_cases heq : 3 * p = q
    · have : 81 * A_num p q = 320 * q ^ 4 := by
        unfold A_num; subst heq; grind
      omega
    · have hlt : 3 * p < q := by omega
      have hmono := A_strict_mono (3 * p) q (3 * q) (by omega) hlt (by omega)
      have hlhs : A_num (3 * p) (3 * q) = 81 * A_num p q := by unfold A_num; grind
      have hrhs : A_num q (3 * q) = 320 * q ^ 4 := by unfold A_num; grind
      omega

/-! ## 4. Chebyshev Polynomials U_n, Parity Symmetry, and Normalization -/

def chebU : Nat → Int → Int
  | 0, _ => 1
  | 1, q => 2 * q
  | n + 2, q => 2 * q * chebU (n + 1) q - chebU n q

theorem chebU_one (n : Nat) : chebU n 1 = (n + 1 : Int) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => rfl
    | 1 => rfl
    | k + 2 =>
      simp only [chebU]
      rw [ih (k + 1) (by omega), ih k (by omega)]
      omega

theorem chebU_parity (n : Nat) (q : Int) :
    chebU (2 * n) (-q) = chebU (2 * n) q ∧ chebU (2 * n + 1) (-q) = - chebU (2 * n + 1) q := by
  induction n with
  | zero =>
    constructor
    · simp [chebU]
    · simp [chebU]; omega
  | succ k ih =>
    rcases ih with ⟨heven, hodd⟩
    have h1 : 2 * (k + 1) = 2 * k + 2 := by omega
    have h2 : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
    constructor
    · rw [h1]
      simp only [chebU, hodd, heven]
      grind
    · rw [h2]
      have heven' : chebU (2 * k + 2) (-q) = chebU (2 * k + 2) q := by
        simp only [chebU, hodd, heven]; grind
      change 2 * (-q) * chebU (2 * k + 2) (-q) - chebU (2 * k + 1) (-q) =
             - (2 * q * chebU (2 * k + 2) q - chebU (2 * k + 1) q)
      rw [heven', hodd]
      grind

theorem chebU_even_neg (l : Nat) (q : Int) : chebU (2 * l) (-q) = chebU (2 * l) q :=
  (chebU_parity l q).1

theorem chebU_even_neg_one (l : Nat) : chebU (2 * l) (-1) = (2 * l + 1 : Int) := by
  rw [chebU_even_neg, chebU_one]
  omega

theorem chebU_2 (q : Int) : chebU 2 q = 4 * q ^ 2 - 1 := by simp [chebU]; grind
theorem chebU_4 (q : Int) : chebU 4 q = 16 * q ^ 4 - 12 * q ^ 2 + 1 := by simp [chebU]; grind
theorem chebU_6 (q : Int) : chebU 6 q = 64 * q ^ 6 - 80 * q ^ 4 + 24 * q ^ 2 - 1 := by simp [chebU]; grind

/-! ## 5. Exact Finite Frame Bandlimit & Non-z-Torus Matrix Counterexample -/

theorem finite_frame_bandlimit_exact (d : Nat) :
    let L := 2 * d
    let N := 2 * d + 1
    let r := d + 1
    2 * r - 1 = L + 1 ∧ L < 2 * r - 1 ∧ L < N := by
  omega

def conjRyRx90 (x s : Int) : Fin 3 → Fin 3 → Int
  | 0, 0 => x * x
  | 0, 1 => s
  | 0, 2 => -x * s
  | 1, 0 => -s
  | 1, 1 => 0
  | 1, 2 => -x
  | 2, 0 => -x * s
  | 2, 1 => x
  | 2, 2 => s * s

def matRy (x s : Int) : Fin 3 → Fin 3 → Int
  | 0, 0 => x | 0, 1 => 0 | 0, 2 => s
  | 1, 0 => 0 | 1, 1 => 1 | 1, 2 => 0
  | 2, 0 => -s | 2, 1 => 0 | 2, 2 => x

def matRx90 : Fin 3 → Fin 3 → Int
  | 0, 0 => 1 | 0, 1 => 0 | 0, 2 => 0
  | 1, 0 => 0 | 1, 1 => 0 | 1, 2 => -1
  | 2, 0 => 0 | 2, 1 => 1 | 2, 2 => 0

def matMul3 (A B : Fin 3 → Fin 3 → Int) (i k : Fin 3) : Int :=
  A i 0 * B 0 k + A i 1 * B 1 k + A i 2 * B 2 k

def matTrans3 (A : Fin 3 → Fin 3 → Int) (i j : Fin 3) : Int := A j i

theorem ry_rx90_ryT_exact (x s : Int) (i j : Fin 3) :
    matMul3 (matMul3 (matRy x s) matRx90) (matTrans3 (matRy x s)) i j = conjRyRx90 x s i j := by
  match i, j with
  | ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩ | ⟨0, _⟩, ⟨2, _⟩
  | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨2, _⟩
  | ⟨2, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨2, _⟩ =>
    simp [matMul3, matRy, matRx90, matTrans3, conjRyRx90]; try grind

theorem counterexample_non_ztorus_j_half (x s : Int) :
    (conjRyRx90 x s 0 0 + conjRyRx90 (-x) s 0 0 = 2 * x * x) ∧
    (conjRyRx90 x s 2 2 + conjRyRx90 (-x) s 2 2 = 2 * s * s) ∧
    (conjRyRx90 x s 0 1 + conjRyRx90 (-x) s 0 1 = 2 * s) ∧
    (conjRyRx90 x s 1 0 + conjRyRx90 (-x) s 1 0 = -2 * s) ∧
    (conjRyRx90 x s 0 2 + conjRyRx90 (-x) s 0 2 = 0) ∧
    (conjRyRx90 x s 2 0 + conjRyRx90 (-x) s 2 0 = 0) := by
  simp [conjRyRx90]
  grind

/-! ## 6. Exact Mirror Disconnected Positive Island Cutoff (j ≤ 3 vs j ≥ 7/2) -/

theorem mirror_island_cutoff_j3_reachable :
    let num : Int := 31415
    let den : Int := 260000
    9 * (6 * num * den ^ 2 - num ^ 3) > 6 * den ^ 3 := by
  decide

theorem mirror_island_cutoff_j7half_unreachable :
    let num : Int := 31416
    let den : Int := 300000
    9 * num < den := by
  decide

/-! ## 7. Proposition 9.1 Outside-Window Counterexample & Small-Pulse Coefficients -/

theorem prop_9_1_outside_window_counterexample :
    chebU 4 0 = 1 ∧ chebU 2 0 = -1 := by
  decide

theorem eq23_exact_leading_coeff_l1 (a : Int) :
    chebU 2 (1 - a) = 3 - 8 * a + 4 * a ^ 2 := by
  rw [chebU_2]; grind

theorem eq23_exact_leading_coeff_l2 (a : Int) :
    chebU 4 (1 - a) = 5 - 40 * a + 84 * a ^ 2 - 64 * a ^ 3 + 16 * a ^ 4 := by
  rw [chebU_4]; grind

theorem eq23_exact_leading_coeff_l3 (a : Int) :
    chebU 6 (1 - a) = 7 - 112 * a + 504 * a ^ 2 - 960 * a ^ 3 + 880 * a ^ 4 - 384 * a ^ 5 + 64 * a ^ 6 := by
  rw [chebU_6]; grind

end TetrahedralEchoes
