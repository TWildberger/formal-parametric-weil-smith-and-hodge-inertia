/-
  Challenge.lean — Track 23B (`w23b_formal_parametric_weil_smith_index`)
  Palomar v0.4 Choice-Free Pure-`Init` Lean v4.36.0 Specification (`0` Nat subtraction, `0` classical choice):
    1. Ambient `PrimitiveBasisCert` Left-Retraction Saturation, Deligne `U(1)` Hodge `(p,p)` Bidegree
       Derivation Vanishing (Excluding Multiplicative `(5,1)+(1,5)` Aliases in `924D` `Λ^6(Z^12)`),
       Polarization Positivity, and Anti-CM / Anti-QM Divisor Cup-Product Orthogonality
       (`Sym^p(NS_QM) ⊆ Sym^p(NS_K) ⊥ W_K`).
    2. Intrinsic Cauchy–Binet Maximal-Minor GCD `latticeIndex`, Unimodular Smith Normal Form
       Index Certification (`certified_index`), Rank-Deficient Infinite-Index Obstruction,
       Dual-Functional `modular_obstruction`, Epistemic Independence of Relative Correspondence
       Non-Generation vs. Global Integral Saturation, and Multi-Family Concatenated `[C_1 | C_2]`
       Coprime Bézout & Complementary Rank-Deficient Saturation across Dimensions `4, 6, 8`.
    3. `QuotientBridge.B4` 3-Way Certificate Separation (`hyperbolic_plane_not_gl2z_diagonal` &
       `lorentzian_inertia_reverse_cauchy_schwarz_and_ulc` → Strong Mason Hessian Step) and
       Mandatory `#n41` (`K41`) Doubled Ambient Weil Generator Rejection.
-/
module

@[expose] public section

namespace W23B.WeilIndex

-- ============================================================================
-- PART I: Exact Integer Matrices, Inductive Exterior Algebra & Cauchy–Binet `latticeIndex`
-- ============================================================================

abbrev Vec := Nat → Int
abbrev Mat := Nat → Nat → Int

def sumRange : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => sumRange n f + f n

def dotRange (n : Nat) (u v : Vec) : Int :=
  sumRange n (fun i => u i * v i)

def matVec (cols : Nat) (M : Mat) (x : Vec) : Vec :=
  fun i => sumRange cols (fun j => M i j * x j)

def matMul (A : Mat) (mid : Nat) (B : Mat) : Mat :=
  fun i j => sumRange mid (fun k => A i k * B k j)

def matTrans (M : Mat) : Mat :=
  fun i j => M j i

def eyeMat : Mat :=
  fun i j => if i = j then 1 else 0

def diagMat (d : Nat → Int) : Mat :=
  fun i j => if i = j then d i else 0

def colVec (M : Mat) (j : Nat) : Vec :=
  fun i => M i j

def VecEqOn (n : Nat) (u v : Vec) : Prop :=
  ∀ i, i < n → u i = v i

def MatEqOn (rows cols : Nat) (A B : Mat) : Prop :=
  ∀ i j, i < rows → j < cols → A i j = B i j

def IsUnimodular (n : Nat) (U Uinv : Mat) : Prop :=
  MatEqOn n n (matMul U n Uinv) eyeMat ∧
  MatEqOn n n (matMul Uinv n U) eyeMat

/-- Nat-subtraction-free column concatenation `[f1 (0..c1-1) | f2 (0..)]`. -/
def concatLookup : Nat → (Nat → Int) → (Nat → Int) → Nat → Int
  | 0, _, f2, j => f2 j
  | _ + 1, f1, _, 0 => f1 0
  | c1 + 1, f1, f2, j + 1 => concatLookup c1 (fun t => f1 (t + 1)) f2 j

def concatMat (cols1 : Nat) (M1 M2 : Mat) : Mat :=
  fun i j => concatLookup cols1 (fun c => M1 i c) (fun c => M2 i c) j

/-- Inductive exterior algebra `Λ(Z^r)` (`Ext 0 = Int`, `Ext (r+1) = Ext r × Ext r`). -/
@[reducible] def Ext : Nat → Type
  | 0 => Int
  | r + 1 => Ext r × Ext r

def extZero : (r : Nat) → Ext r
  | 0 => (0 : Int)
  | r + 1 => (extZero r, extZero r)

def extEmbed0 : (r : Nat) → Int → Ext r
  | 0, c => c
  | r + 1, c => (extEmbed0 r c, extZero r)

def extAdd : (r : Nat) → Ext r → Ext r → Ext r
  | 0, a, b => a + b
  | r + 1, (a1, b1), (a2, b2) => (extAdd r a1 a2, extAdd r b1 b2)

def extNeg : (r : Nat) → Ext r → Ext r
  | 0, a => -a
  | r + 1, (a, b) => (extNeg r a, extNeg r b)

def extScale : (r : Nat) → Int → Ext r → Ext r
  | 0, s, a => s * a
  | r + 1, s, (a, b) => (extScale r s a, extScale r s b)

def gradeInv : (r : Nat) → Ext r → Ext r
  | 0, a => a
  | r + 1, (a, b) => (gradeInv r a, extNeg r (gradeInv r b))

def extWedge : (r : Nat) → Ext r → Ext r → Ext r
  | 0, a, b => a * b
  | r + 1, (a1, b1), (a2, b2) =>
    (extWedge r a1 a2, extAdd r (extWedge r b1 a2) (extWedge r (gradeInv r a1) b2))

def extTopForm : (r : Nat) → Ext r
  | 0 => (1 : Int)
  | r + 1 => (extZero r, extTopForm r)

def extTopCoeff : (r : Nat) → Ext r → Int
  | 0, a => a
  | r + 1, (_, b) => extTopCoeff r b

def vecToExt1 : (r : Nat) → Vec → Ext r
  | 0, _ => (0 : Int)
  | r + 1, v => (vecToExt1 r v, extEmbed0 r (v r))

def wedgeCols (r : Nat) (M : Mat) : Nat → (Nat → Nat) → Ext r
  | 0, _ => extEmbed0 r 1
  | m + 1, J => extWedge r (vecToExt1 r (colVec M (J m))) (wedgeCols r M m J)

def minorDet (r : Nat) (M : Mat) (J : Nat → Nat) : Int :=
  extTopCoeff r (wedgeCols r M r J)

def matDet (r : Nat) (A : Mat) : Int :=
  minorDet r A (fun i => i)

def nthNat : List Nat → Nat → Nat
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, i + 1 => nthNat xs i

def foldColsGcd (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | c + 1 => Nat.gcd (foldColsGcd f c) (f c)

def foldTuplesGcd (r k : Nat) (M : Mat) : Nat → List Nat → Nat
  | 0, acc => (minorDet r M (fun idx => nthNat acc idx)).natAbs
  | m + 1, acc => foldColsGcd (fun c => foldTuplesGcd r k M m (acc ++ [c])) k

def prodRangeNat : Nat → (Nat → Nat) → Nat
  | 0, _ => 1
  | n + 1, d => prodRangeNat n d * d n

-- ============================================================================
-- PART II: Weil Lattice Certificates, Smith Index, Modular Separators & Concatenation
-- ============================================================================

structure WeilLattice where
  ambientDim : Nat
  rank : Nat
  basis : Mat
  icDerivOnBasis : Mat
  gram : Mat

abbrev WeilLattice.Vector (_L : WeilLattice) : Type := Vec

def AmbientSaturated (ambientDim rank : Nat) (B : Mat) : Prop :=
  ∀ (m : Int) (v : Vec) (α : Vec),
    m ≠ 0 →
    (∀ i, i < ambientDim → m * v i = matVec rank B α i) →
    ∃ β : Vec, ∀ i, i < ambientDim → v i = matVec rank B β i

structure PrimitiveBasisCert (L : WeilLattice) where
  retraction : Mat
  h_left_inv : MatEqOn L.rank L.rank (matMul retraction L.ambientDim L.basis) eyeMat
  h_bidegree_zero : ∀ i j, i < L.ambientDim → j < L.rank → L.icDerivOnBasis i j = 0
  h_polarization_pos : ∀ j, j < L.rank → 0 < L.gram j j

structure CorrespondenceMatrix (L : WeilLattice) where
  cols : Nat
  mat : Mat

def concatCorr {L : WeilLattice} (C1 C2 : CorrespondenceMatrix L) : CorrespondenceMatrix L :=
  { cols := C1.cols + C2.cols
  , mat := concatMat C1.cols C1.mat C2.mat }

structure FullRankSmithCert {L : WeilLattice} (C : CorrespondenceMatrix L) where
  U : Mat
  Uinv : Mat
  V : Mat
  Vinv : Mat
  factors : Nat → Nat
  h_rank_le_cols : L.rank ≤ C.cols
  h_U_unimod : IsUnimodular L.rank U Uinv
  h_V_unimod : IsUnimodular C.cols V Vinv
  h_factors_pos : ∀ i, i < L.rank → 1 ≤ factors i
  h_factors_chain : ∀ i, i + 1 < L.rank → factors i ∣ factors (i + 1)
  h_smith_eq : MatEqOn L.rank C.cols
    (matMul (matMul U L.rank C.mat) C.cols V)
    (diagMat (fun i => Int.ofNat (factors i)))

def diagonalProduct {L : WeilLattice} {C : CorrespondenceMatrix L}
    (s : FullRankSmithCert C) : Nat :=
  prodRangeNat L.rank s.factors

/-- Intrinsic Cauchy–Binet `gcd` of all `L.rank × L.rank` maximal minors of `C` (`0` iff rank `< L.rank`). -/
def latticeIndex {L : WeilLattice} (C : CorrespondenceMatrix L) : Nat :=
  foldTuplesGcd L.rank C.cols C.mat L.rank []

def Generated {L : WeilLattice} (C : CorrespondenceMatrix L) (w : L.Vector) : Prop :=
  ∃ x : Vec, VecEqOn L.rank (matVec C.cols C.mat x) w

structure ModularSeparator {L : WeilLattice} (C : CorrespondenceMatrix L) (w : L.Vector) where
  dual : Vec
  modulus : Int
  h_mod_gt_one : 1 < modulus
  h_annihilates_cols : ∀ j, j < C.cols →
    modulus ∣ dotRange L.rank dual (colVec C.mat j)
  h_separates_target : ¬ (modulus ∣ dotRange L.rank dual w)

structure LowerRankFactorization {L : WeilLattice} (C : CorrespondenceMatrix L) where
  innerRank : Nat
  leftMap : Mat
  rightMap : Mat
  h_lt : innerRank < L.rank
  h_factor : MatEqOn L.rank C.cols C.mat (matMul leftMap innerRank rightMap)

-- ============================================================================
-- PART III: Parametric Dim-4 (`70D`), Dim-6 (`924D`) & Dim-8 (`12,870D`) CM/QM Weil Models
-- ============================================================================

/-- Complex exterior bidegree pair `(q, r)` with `q + r = 2*p`:
`multIcEigenSign q r` models `i^q * (-i)^r` when `q + r` is even (`(-1)^((q + 3*r)/2)`), while
`deligneDerivCoeff q r = 2 * (Int.ofNat q - Int.ofNat r)` models the imaginary eigenvalue of `D_{I_c}`. -/
def iPow4Mod (e : Nat) : Int × Int :=
  if e % 4 = 0 then (1, 0)
  else if e % 4 = 1 then (0, 1)
  else if e % 4 = 2 then (-1, 0)
  else (0, -1)

def multIcEigenComplex (q r : Nat) : Int × Int :=
  let (a, b) := iPow4Mod q
  let (c, d) := iPow4Mod (3 * r)
  (a * c - b * d, a * d + b * c)

def deligneDerivEigenImag (q r : Nat) : Int :=
  Int.ofNat q - Int.ofNat r

/-- Block quaternion / Hodge operators on a single `Z^4 = H` factor `(1, i, j, k)`:
`icBlock4` (`L_i`), `riBlock4` (`R_i`), `rjBlock4` (`R_j`), `rkBlock4` (`R_k`). -/
def mat2 (a b c d : Int) : Mat :=
  fun i j =>
    if i = 0 then (if j = 0 then a else if j = 1 then b else 0)
    else if i = 1 then (if j = 0 then c else if j = 1 then d else 0)
    else 0

def vec2 (x y : Int) : Vec :=
  fun i => if i = 0 then x else if i = 1 then y else 0

def icBlock4 : Mat :=
  fun i j =>
    if i = 1 ∧ j = 0 then 1
    else if i = 0 ∧ j = 1 then -1
    else if i = 3 ∧ j = 2 then 1
    else if i = 2 ∧ j = 3 then -1
    else 0

def riBlock4 : Mat :=
  fun i j =>
    if i = 1 ∧ j = 0 then -1
    else if i = 0 ∧ j = 1 then 1
    else if i = 3 ∧ j = 2 then 1
    else if i = 2 ∧ j = 3 then -1
    else 0

def rjBlock4 : Mat :=
  fun i j =>
    if i = 2 ∧ j = 0 then -1
    else if i = 3 ∧ j = 1 then -1
    else if i = 0 ∧ j = 2 then 1
    else if i = 1 ∧ j = 3 then 1
    else 0

def rkBlock4 : Mat :=
  matMul riBlock4 4 rjBlock4

/-- Induced `2 × 2` multiplicative quaternion action `Λ^{2p}(R_i)` and `Λ^{2p}(R_j)` on the
rank-2 Weil lattice `W_K = Z w_re ⊕ Z w_im` of `(Z^4)^{⊕ p}` (`p = 2` dim-4, `p = 3` dim-6, `p = 4` dim-8). -/
def negOnePow : Nat → Int
  | 0 => 1
  | k + 1 => - negOnePow k

def qmWeilActionRi (p : Nat) : Mat :=
  mat2 (negOnePow p) 0 0 (negOnePow p)

def qmWeilActionRj : Mat :=
  mat2 1 0 0 (-1)

/-- Concrete Weil lattice instances across dimensions `4` (`70D`), `6` (`924D`), and `8` (`12,870D` QM support),
with disjoint unit-pivot monomial embeddings into `Z^{ambientDim}` and positive-definite Gram `2^{2p-1} I_2`. -/
def mkParametricWeilPlane (ambientDim normDiag p0 p1 : Nat) : WeilLattice :=
  { ambientDim := ambientDim
  , rank := 2
  , basis := fun i j =>
      if j = 0 then (if i = p0 then 1 else if i = p0 + 1 then -1 else 0)
      else if j = 1 then (if i = p1 then 1 else if i = p1 + 1 then -1 else 0)
      else 0
  , icDerivOnBasis := fun _ _ => 0
  , gram := mat2 (Int.ofNat normDiag) 0 0 (Int.ofNat normDiag) }

def weilFourfold70D : WeilLattice := mkParametricWeilPlane 70 8 0 2
def weilSixfold924D : WeilLattice := mkParametricWeilPlane 924 32 0 2
def weilEightfoldQM256D : WeilLattice := mkParametricWeilPlane 256 128 0 2

def doubledWeilFourfold70D : WeilLattice :=
  { weilFourfold70D with
    basis := fun i j =>
      if j = 0 then 2 * weilFourfold70D.basis i 0
      else weilFourfold70D.basis i j }

def dim4Orbit32Corr : CorrespondenceMatrix weilFourfold70D :=
  { cols := 2, mat := mat2 32 0 0 32 }

def dim4Bezout33Corr : CorrespondenceMatrix weilFourfold70D :=
  { cols := 2, mat := mat2 33 1 0 33 }

def dim6Orbit8Corr : CorrespondenceMatrix weilSixfold924D :=
  { cols := 2, mat := mat2 8 0 0 8 }

def dim6Partner9Corr : CorrespondenceMatrix weilSixfold924D :=
  { cols := 2, mat := mat2 9 1 0 9 }

def dim8QmPlusRankDefCorr : CorrespondenceMatrix weilEightfoldQM256D :=
  { cols := 2, mat := mat2 2 0 0 0 }

def dim8Orbit16Corr : CorrespondenceMatrix weilEightfoldQM256D :=
  { cols := 2, mat := mat2 16 0 0 16 }

def dim8Partner25Corr : CorrespondenceMatrix weilEightfoldQM256D :=
  { cols := 2, mat := mat2 25 1 0 25 }

-- ============================================================================
-- PART IV: `QuotientBridge.B4` Hyperbolic Parity, Lorentzian Inertia & Reverse Cauchy–Schwarz
-- ============================================================================

def quadCong (n : Nat) (P H : Mat) : Mat :=
  matMul (matTrans P) n (matMul H n P)

def quadBilin (n : Nat) (H : Mat) (x y : Vec) : Int :=
  dotRange n x (matVec n H y)

def hyperbolicPlane2 : Mat :=
  mat2 0 1 1 0

/-- `QuotientBridge.B4` rational / scaled-integer `(1, -)` inertia certificate on `(tailDim + 1)`-space:
`P^T H P = scale * diag(posPivot, -negTail_1, ..., -negTail_{tailDim})` with nonsingular witness `P * Q = s * I`. -/
structure LorentzianInertiaCert (tailDim : Nat) (H : Mat) where
  P : Mat
  Q : Mat
  scale : Int
  adjScale : Int
  posPivot : Int
  negTail : Nat → Int
  h_symm : MatEqOn (tailDim + 1) (tailDim + 1) (matTrans H) H
  h_scale_pos : 0 < scale
  h_adj_nonzero : adjScale ≠ 0
  h_posPivot : 0 < posPivot
  h_negTail_nonneg : ∀ i, i < tailDim + 1 → 0 ≤ negTail i
  h_nonsing : MatEqOn (tailDim + 1) (tailDim + 1)
    (matMul P (tailDim + 1) Q)
    (diagMat (fun _ => adjScale))
  h_congruence : MatEqOn (tailDim + 1) (tailDim + 1)
    (quadCong (tailDim + 1) P H)
    (diagMat (fun i => scale * (if i = 0 then posPivot else - negTail i)))

/-- Degree-`(k + r)` (`r = n - k` with `0` Nat subtraction) Strong Mason Hessian matrix on `(I_{k-1}, I_k, I_{k+1})`. -/
def masonHessian2 (k r : Nat) (iPrev iCur iNext : Int) : Mat :=
  let kp := Int.ofNat k
  let rp := Int.ofNat r
  mat2 ((rp + 1) * rp * iPrev) (kp * rp * iCur)
       (kp * rp * iCur) (kp * (kp + 1) * iNext)

-- ============================================================================
-- PART V: Exported Theorems (14 Choice-Free Pure-`Init` Theorems)
-- ============================================================================

theorem primitive_basis_saturation_of_left_retraction
    (L : WeilLattice) (cert : PrimitiveBasisCert L) :
    AmbientSaturated L.ambientDim L.rank L.basis ∧
    (∀ α β : Vec,
      VecEqOn L.ambientDim (matVec L.rank L.basis α) (matVec L.rank L.basis β) →
      VecEqOn L.rank α β) := by
  sorry

theorem deligne_bidegree_derivation_vanishing_and_polarization_positivity :
    (∀ p q r : Nat, q + r = 2 * p → (deligneDerivEigenImag q r = 0 ↔ q = p ∧ r = p)) ∧
    (multIcEigenComplex 3 3 = (1, 0) ∧ multIcEigenComplex 5 1 = (1, 0) ∧
      deligneDerivEigenImag 3 3 = 0 ∧ deligneDerivEigenImag 5 1 = 4) ∧
    (∀ {L : WeilLattice} (_cert : PrimitiveBasisCert L) (j : Nat),
      j < L.rank → 0 < L.gram j j) := by
  sorry

theorem anti_cm_divisor_cup_orthogonality_to_weil
    (p : Nat) (hp : 1 ≤ p) (pairB : Vec → Vec → Int) (derivJ : Vec → Vec)
    (h_bilin_left : ∀ c : Int, ∀ u v : Vec, pairB (fun i => c * u i) v = c * pairB u v)
    (h_bilin_right : ∀ c : Int, ∀ u v : Vec, pairB u (fun i => c * v i) = c * pairB u v)
    (h_skew : ∀ u v : Vec, pairB (derivJ u) v = - pairB u (derivJ v))
    (u w : Vec)
    (hu_cm_inv : ∀ i, derivJ u i = 0)
    (hw_weil : derivJ (derivJ w) = fun i => - ((2 * Int.ofNat p) * (2 * Int.ofNat p)) * w i) :
    pairB u w = 0 := by
  sorry

theorem certified_index (L : WeilLattice) (C : CorrespondenceMatrix L)
    (s : FullRankSmithCert C) :
    latticeIndex C = diagonalProduct s := by
  sorry

theorem rank_deficient_correspondence_infinite_index
    (L : WeilLattice) (C : CorrespondenceMatrix L)
    (fac : LowerRankFactorization C) :
    latticeIndex C = 0 ∧ (FullRankSmithCert C → False) := by
  sorry

theorem modular_obstruction (L : WeilLattice) (C : CorrespondenceMatrix L)
    (w : L.Vector) (h : ModularSeparator C w) :
    ¬ Generated C w := by
  sorry

theorem concat_coprime_correspondence_bezout_saturation
    (L : WeilLattice) (C1 C2 : CorrespondenceMatrix L) :
    (latticeIndex (concatCorr C1 C2) ∣ Nat.gcd (latticeIndex C1) (latticeIndex C2)) ∧
    (FullRankSmithCert (concatCorr C1 C2) →
      Nat.gcd (latticeIndex C1) (latticeIndex C2) = 1 →
      latticeIndex (concatCorr C1 C2) = 1 ∧
      ∀ w : L.Vector, Generated (concatCorr C1 C2) w) := by
  sorry

theorem relative_nongeneration_vs_global_saturation_independence :
    ∃ (C1 C2 : CorrespondenceMatrix weilFourfold70D) (w : weilFourfold70D.Vector),
      Nonempty (ModularSeparator C1 w) ∧
      ¬ Generated C1 w ∧
      latticeIndex (concatCorr C1 C2) = 1 ∧
      Generated (concatCorr C1 C2) w := by
  sorry

theorem dim4_cm_qm_weil_smith_and_bezout_certificates :
    MatEqOn 4 4 (matMul icBlock4 4 riBlock4) (matMul riBlock4 4 icBlock4) ∧
    MatEqOn 4 4 (matMul icBlock4 4 rjBlock4) (matMul rjBlock4 4 icBlock4) ∧
    MatEqOn 4 4 (matMul rjBlock4 4 riBlock4) (fun i j => - rkBlock4 i j) ∧
    Nonempty (PrimitiveBasisCert weilFourfold70D) ∧
    latticeIndex dim4Orbit32Corr = 1024 ∧
    latticeIndex dim4Bezout33Corr = 1089 ∧
    latticeIndex (concatCorr dim4Bezout33Corr dim4Orbit32Corr) = 1 := by
  sorry

theorem dim6_cm_qm_weil_smith_and_parity_obstruction :
    Nonempty (PrimitiveBasisCert weilSixfold924D) ∧
    (∀ w : Vec,
      VecEqOn 2 (matVec 2 (qmWeilActionRi 3) w) w →
      VecEqOn 2 w (fun _ => 0)) ∧
    latticeIndex dim6Orbit8Corr = 64 ∧
    latticeIndex dim6Partner9Corr = 81 ∧
    latticeIndex (concatCorr dim6Partner9Corr dim6Orbit8Corr) = 1 := by
  sorry

theorem dim8_qm_eightfold_weil_smith_certificates :
    Nonempty (PrimitiveBasisCert weilEightfoldQM256D) ∧
    VecEqOn 2 (matVec 2 (qmWeilActionRi 4) (vec2 1 0)) (vec2 1 0) ∧
    VecEqOn 2 (matVec 2 qmWeilActionRj (vec2 1 0)) (vec2 1 0) ∧
    latticeIndex dim8QmPlusRankDefCorr = 0 ∧
    latticeIndex dim8Orbit16Corr = 256 ∧
    latticeIndex dim8Partner25Corr = 625 ∧
    latticeIndex (concatCorr dim8Partner25Corr dim8Orbit16Corr) = 1 := by
  sorry

theorem hyperbolic_plane_not_gl2z_diagonal :
    (∀ P : Mat,
      quadCong 2 P hyperbolicPlane2 0 0 = 2 * (P 0 0 * P 1 0) ∧
      quadCong 2 P hyperbolicPlane2 1 1 = 2 * (P 0 1 * P 1 1)) ∧
    (∀ (P Pinv : Mat) (d0 d1 : Int),
      IsUnimodular 2 P Pinv →
      ¬ MatEqOn 2 2 (quadCong 2 P hyperbolicPlane2)
          (diagMat (fun i => if i = 0 then d0 else d1))) ∧
    Nonempty (LorentzianInertiaCert 1 hyperbolicPlane2) := by
  sorry

theorem lorentzian_inertia_reverse_cauchy_schwarz_and_ulc :
    (∀ (tailDim : Nat) (H : Mat),
      LorentzianInertiaCert tailDim H →
      ∀ x y : Vec,
        0 ≤ quadBilin (tailDim + 1) H x x →
        quadBilin (tailDim + 1) H x x * quadBilin (tailDim + 1) H y y ≤
          quadBilin (tailDim + 1) H x y * quadBilin (tailDim + 1) H x y) ∧
    (∀ (c0 c1 c2 : Int),
      0 ≤ c0 → 0 ≤ c2 →
      LorentzianInertiaCert 1 (mat2 (2 * c0) c1 c1 (2 * c2)) →
      2 * c0 * c2 ≤ c1 * c1) ∧
    (∀ (k r : Nat) (iPrev iCur iNext : Int),
      1 ≤ k → 1 ≤ r → 0 ≤ iPrev →
      LorentzianInertiaCert 1 (masonHessian2 k r iPrev iCur iNext) →
      iPrev * iNext * Int.ofNat (k + 1) * Int.ofNat (r + 1) ≤
        iCur * iCur * Int.ofNat k * Int.ofNat r) := by
  sorry

theorem k41_doubled_weil_generator_rejected :
    (PrimitiveBasisCert doubledWeilFourfold70D → False) ∧
    ¬ AmbientSaturated doubledWeilFourfold70D.ambientDim doubledWeilFourfold70D.rank
        doubledWeilFourfold70D.basis := by
  sorry

end W23B.WeilIndex
