/-
  Solution.lean — Track 23B (`w23b_formal_parametric_weil_smith_index`)
  Choice-Free Pure-`Init` Lean v4.36.0 Proofs (`[propext, Quot.sound]` max, zero incomplete stubs,
  zero classical choice, zero native kernel eval, zero Bool-reduction axioms, zero Nat subtraction).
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
-- PRIVATE ALGEBRAIC PROOF ENGINE (zero Nat subtraction, zero classical choice)
-- ============================================================================

private theorem nat_dvd_antisymm {a b : Nat} (hab : a ∣ b) (hba : b ∣ a) : a = b := by
  rcases hab with ⟨k, rfl⟩
  rcases hba with ⟨m, hm⟩
  cases a with
  | zero => simp
  | succ a' =>
    have hmul : (a' + 1) * 1 = (a' + 1) * (k * m) := by
      rw [Nat.mul_one, ← Nat.mul_assoc]
      exact hm
    have hkm : 1 = k * m := Nat.eq_of_mul_eq_mul_left (Nat.zero_lt_succ a') hmul
    have hk1 : k = 1 := by
      cases k with
      | zero => simp at hkm
      | succ k' =>
        cases k' with
        | zero => rfl
        | succ k'' =>
          cases m with
          | zero => simp at hkm
          | succ m' =>
            have hge : 2 ≤ (k'' + 2) * (m' + 1) :=
              Nat.mul_le_mul (Nat.le_add_left 2 k'') (Nat.le_add_left 1 m')
            rw [← hkm] at hge
            omega
    rw [hk1, Nat.mul_one]

private theorem nat_double_inj : ∀ {a b : Nat}, a + a = b + b → a = b
  | 0, 0, _ => rfl
  | 0, _ + 1, h => by cases h
  | _ + 1, 0, h => by cases h
  | a + 1, b + 1, h => by
    have h1 : (a + 1) + a = (b + 1) + b := Nat.succ.inj h
    rw [Nat.succ_add, Nat.succ_add] at h1
    exact congrArg Nat.succ (nat_double_inj (Nat.succ.inj h1))

private theorem sumRange_congr (n : Nat) (f g : Nat → Int)
    (h : ∀ i, i < n → f i = g i) :
    sumRange n f = sumRange n g := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [sumRange]
    rw [ih (fun i hi => h i (Nat.lt_trans hi (Nat.lt_succ_self m)))]
    rw [h m (Nat.lt_succ_self m)]

private theorem sumRange_zero (n : Nat) :
    sumRange n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ m ih => simp [sumRange, ih]

private theorem sumRange_add (n : Nat) (f g : Nat → Int) :
    sumRange n (fun i => f i + g i) = sumRange n f + sumRange n g := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [sumRange, ih]
    omega

private theorem sumRange_scale_left (n : Nat) (c : Int) (f : Nat → Int) :
    sumRange n (fun i => c * f i) = c * sumRange n f := by
  induction n with
  | zero => simp [sumRange]
  | succ m ih =>
    simp only [sumRange, ih, Int.mul_add]

private theorem sumRange_scale_right (n : Nat) (c : Int) (f : Nat → Int) :
    sumRange n (fun i => f i * c) = sumRange n f * c := by
  induction n with
  | zero => simp [sumRange]
  | succ m ih =>
    simp only [sumRange, ih, Int.add_mul]

private theorem sumRange_dvd (n : Nat) (m : Int) (f : Nat → Int)
    (h : ∀ i, i < n → m ∣ f i) :
    m ∣ sumRange n f := by
  induction n with
  | zero => exact ⟨0, by simp [sumRange]⟩
  | succ k ih =>
    simp only [sumRange]
    exact Int.dvd_add
      (ih (fun i hi => h i (Nat.lt_trans hi (Nat.lt_succ_self k))))
      (h k (Nat.lt_succ_self k))

private theorem sumRange_delta_left (n idx : Nat) (hidx : idx < n) (g : Nat → Int) :
    sumRange n (fun k => (if idx = k then (1 : Int) else 0) * g k) = g idx := by
  induction n with
  | zero => cases hidx
  | succ m ih =>
    simp only [sumRange]
    cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hidx) with
    | inl hlt =>
      have hne : idx ≠ m := Nat.ne_of_lt hlt
      simp [hne, ih hlt]
    | inr heq =>
      subst heq
      have hz : sumRange idx (fun k => (if idx = k then (1 : Int) else 0) * g k) = 0 := by
        rw [sumRange_congr idx _ (fun _ => 0)]
        · exact sumRange_zero idx
        · intro k hk
          have hne : idx ≠ k := Nat.ne_of_gt hk
          simp [hne]
      simp [hz]

private theorem sumRange_delta_right (n idx : Nat) (hidx : idx < n) (g : Nat → Int) :
    sumRange n (fun k => g k * (if k = idx then (1 : Int) else 0)) = g idx := by
  rw [sumRange_congr n _ (fun k => (if idx = k then (1 : Int) else 0) * g k)]
  · exact sumRange_delta_left n idx hidx g
  · intro k _
    by_cases h : idx = k
    · subst h; simp
    · have h2 : k ≠ idx := fun h' => h h'.symm
      simp [h, h2]

private theorem sumRange_comm (m n : Nat) (f : Nat → Nat → Int) :
    sumRange m (fun i => sumRange n (fun j => f i j)) =
    sumRange n (fun j => sumRange m (fun i => f i j)) := by
  induction m with
  | zero =>
    rw [sumRange, sumRange_congr n _ (fun _ => 0)]
    · exact (sumRange_zero n).symm
    · intro _ _; rfl
  | succ m' ih =>
    simp only [sumRange]
    rw [ih, ← sumRange_add]

private theorem matMul_assoc (A : Mat) (m : Nat) (B : Mat) (n : Nat) (C : Mat) (i j : Nat) :
    matMul (matMul A m B) n C i j = matMul A m (matMul B n C) i j := by
  unfold matMul
  have h1 : sumRange n (fun l => sumRange m (fun k => A i k * B k l) * C l j) =
      sumRange n (fun l => sumRange m (fun k => (A i k * B k l) * C l j)) := by
    apply sumRange_congr
    intro l _
    exact (sumRange_scale_right m (C l j) (fun k => A i k * B k l)).symm
  rw [h1, sumRange_comm]
  apply sumRange_congr
  intro k _
  calc
    sumRange n (fun l => (A i k * B k l) * C l j)
        = sumRange n (fun l => A i k * (B k l * C l j)) := by
          apply sumRange_congr
          intro l _; rw [Int.mul_assoc]
    _ = A i k * sumRange n (fun l => B k l * C l j) :=
          sumRange_scale_left n (A i k) _

private theorem matVec_matMul (m n : Nat) (A B : Mat) (x : Vec) (i : Nat) :
    matVec m A (matVec n B x) i = matVec n (matMul A m B) x i := by
  unfold matVec matMul
  have h1 : sumRange m (fun k => A i k * sumRange n (fun j => B k j * x j)) =
      sumRange m (fun k => sumRange n (fun j => A i k * (B k j * x j))) := by
    apply sumRange_congr
    intro k _
    exact (sumRange_scale_left n (A i k) _).symm
  rw [h1, sumRange_comm]
  apply sumRange_congr
  intro j _
  calc
    sumRange m (fun k => A i k * (B k j * x j))
        = sumRange m (fun k => (A i k * B k j) * x j) := by
          apply sumRange_congr
          intro k _; rw [Int.mul_assoc]
    _ = sumRange m (fun k => A i k * B k j) * x j :=
          sumRange_scale_right m (x j) _

private theorem matMul_congr (r m c : Nat) {A1 A2 B1 B2 : Mat}
    (hA : MatEqOn r m A1 A2) (hB : MatEqOn m c B1 B2) :
    MatEqOn r c (matMul A1 m B1) (matMul A2 m B2) := by
  intro i j hi hj
  unfold matMul
  apply sumRange_congr
  intro k hk
  rw [hA i k hi hk, hB k j hk hj]

private theorem matVec_eye (n : Nat) (x : Vec) :
    VecEqOn n (matVec n eyeMat x) x := by
  intro i hi
  unfold matVec eyeMat
  exact sumRange_delta_left n i hi x

private theorem matMul_eye_left (r c : Nat) (M : Mat) :
    MatEqOn r c (matMul eyeMat r M) M := by
  intro i j hi _
  unfold matMul eyeMat
  exact sumRange_delta_left r i hi (fun k => M k j)

private theorem matMul_eye_right (r c : Nat) (M : Mat) :
    MatEqOn r c (matMul M c eyeMat) M := by
  intro i j _ hj
  unfold matMul eyeMat
  exact sumRange_delta_right c j hj (fun k => M i k)

private theorem dotRange_matVec_right (r k : Nat) (u : Vec) (M : Mat) (x : Vec) :
    dotRange r u (matVec k M x) =
    sumRange k (fun j => dotRange r u (colVec M j) * x j) := by
  unfold dotRange matVec colVec
  have h1 : sumRange r (fun i => u i * sumRange k (fun j => M i j * x j)) =
      sumRange r (fun i => sumRange k (fun j => (u i * M i j) * x j)) := by
    apply sumRange_congr
    intro i _
    rw [← sumRange_scale_left]
    apply sumRange_congr
    intro j _; rw [Int.mul_assoc]
  rw [h1, sumRange_comm]
  apply sumRange_congr
  intro j _
  exact sumRange_scale_right r (x j) (fun i => u i * M i j)

private theorem dotRange_matVec_adj (m n : Nat) (u : Vec) (P : Mat) (v : Vec) :
    dotRange m (matVec n P u) v = dotRange n u (matVec m (matTrans P) v) := by
  unfold dotRange matVec matTrans
  have hL : sumRange m (fun i => sumRange n (fun j => P i j * u j) * v i) =
      sumRange m (fun i => sumRange n (fun j => u j * (P i j * v i))) := by
    apply sumRange_congr
    intro i _
    rw [← sumRange_scale_right]
    apply sumRange_congr
    intro j _
    rw [Int.mul_comm (P i j) (u j), Int.mul_assoc]
  rw [hL, sumRange_comm]
  apply sumRange_congr
  intro j _
  exact sumRange_scale_left m (u j) (fun i => P i j * v i)

private theorem concatLookup_left :
    ∀ (c1 : Nat) (f1 f2 : Nat → Int) (j : Nat),
      j < c1 → concatLookup c1 f1 f2 j = f1 j
  | 0, _, _, _, hj => by cases hj
  | _ + 1, _, _, 0, _ => rfl
  | c1 + 1, f1, f2, j + 1, hj =>
    concatLookup_left c1 (fun t => f1 (t + 1)) f2 j (Nat.lt_of_succ_lt_succ hj)

private theorem concatLookup_right :
    ∀ (c1 : Nat) (f1 f2 : Nat → Int) (t : Nat),
      concatLookup c1 f1 f2 (c1 + t) = f2 t
  | 0, _, f2, t => by simp [concatLookup]
  | c1 + 1, f1, f2, t => by
    rw [Nat.succ_add]
    exact concatLookup_right c1 (fun s => f1 (s + 1)) f2 t

-- ============================================================================
-- Exterior Algebra `Ext r` Structural Lemmas (zero Nat subtraction, zero classical choice)
-- ============================================================================

private theorem extAdd_zero : ∀ (r : Nat) (x : Ext r), extAdd r x (extZero r) = x
  | 0, x => Int.add_zero x
  | r + 1, (a, b) => Prod.ext (extAdd_zero r a) (extAdd_zero r b)

private theorem extZero_add : ∀ (r : Nat) (x : Ext r), extAdd r (extZero r) x = x
  | 0, x => Int.zero_add x
  | r + 1, (a, b) => Prod.ext (extZero_add r a) (extZero_add r b)

private theorem extAdd_comm : ∀ (r : Nat) (x y : Ext r), extAdd r x y = extAdd r y x
  | 0, x, y => Int.add_comm x y
  | r + 1, (a1, b1), (a2, b2) => Prod.ext (extAdd_comm r a1 a2) (extAdd_comm r b1 b2)

private theorem extAdd_assoc : ∀ (r : Nat) (x y z : Ext r),
    extAdd r (extAdd r x y) z = extAdd r x (extAdd r y z)
  | 0, x, y, z => Int.add_assoc x y z
  | r + 1, (a1, b1), (a2, b2), (a3, b3) =>
    Prod.ext (extAdd_assoc r a1 a2 a3) (extAdd_assoc r b1 b2 b3)

private theorem extAdd_neg_self : ∀ (r : Nat) (x : Ext r), extAdd r x (extNeg r x) = extZero r
  | 0, x => Int.add_right_neg x
  | r + 1, (a, b) => Prod.ext (extAdd_neg_self r a) (extAdd_neg_self r b)

private theorem extNeg_neg : ∀ (r : Nat) (x : Ext r), extNeg r (extNeg r x) = x
  | 0, x => Int.neg_neg x
  | r + 1, (a, b) => Prod.ext (extNeg_neg r a) (extNeg_neg r b)

private theorem extNeg_zero : ∀ (r : Nat), extNeg r (extZero r) = extZero r
  | 0 => rfl
  | r + 1 => Prod.ext (extNeg_zero r) (extNeg_zero r)

private theorem extNeg_add : ∀ (r : Nat) (x y : Ext r),
    extNeg r (extAdd r x y) = extAdd r (extNeg r x) (extNeg r y)
  | 0, _, _ => Int.neg_add
  | r + 1, (a1, b1), (a2, b2) => Prod.ext (extNeg_add r a1 a2) (extNeg_add r b1 b2)

private theorem extScale_zero_right : ∀ (r : Nat) (c : Int),
    extScale r c (extZero r) = extZero r
  | 0, c => Int.mul_zero c
  | r + 1, c => Prod.ext (extScale_zero_right r c) (extScale_zero_right r c)

private theorem extScale_neg : ∀ (r : Nat) (c : Int) (x : Ext r),
    extScale r c (extNeg r x) = extNeg r (extScale r c x)
  | 0, c, x => Int.mul_neg c x
  | r + 1, c, (a, b) => Prod.ext (extScale_neg r c a) (extScale_neg r c b)

private theorem gradeInv_zero : ∀ (r : Nat), gradeInv r (extZero r) = extZero r
  | 0 => rfl
  | r + 1 => by
    simp only [extZero, gradeInv, gradeInv_zero r, extNeg_zero r]

private theorem gradeInv_embed0 : ∀ (r : Nat) (c : Int),
    gradeInv r (extEmbed0 r c) = extEmbed0 r c
  | 0, _ => rfl
  | r + 1, c => by
    simp only [extEmbed0, gradeInv, gradeInv_embed0 r c, gradeInv_zero r, extNeg_zero r]

private theorem gradeInv_neg : ∀ (r : Nat) (x : Ext r),
    gradeInv r (extNeg r x) = extNeg r (gradeInv r x)
  | 0, _ => rfl
  | r + 1, (a, b) => by
    simp only [extNeg, gradeInv, gradeInv_neg r a, gradeInv_neg r b]

private theorem gradeInv_add : ∀ (r : Nat) (x y : Ext r),
    gradeInv r (extAdd r x y) = extAdd r (gradeInv r x) (gradeInv r y)
  | 0, _, _ => rfl
  | r + 1, (a1, b1), (a2, b2) => by
    simp only [extAdd, gradeInv, gradeInv_add r a1 a2, gradeInv_add r b1 b2, extNeg_add]

private theorem gradeInv_invol : ∀ (r : Nat) (x : Ext r), gradeInv r (gradeInv r x) = x
  | 0, _ => rfl
  | r + 1, (a, b) => by
    simp only [gradeInv, gradeInv_invol r a, gradeInv_neg, gradeInv_invol r b, extNeg_neg]

private theorem extWedge_zero_left : ∀ (r : Nat) (x : Ext r),
    extWedge r (extZero r) x = extZero r
  | 0, x => Int.zero_mul x
  | r + 1, (a, b) => by
    simp only [extZero, extWedge, gradeInv_zero, extWedge_zero_left r, extAdd_zero]

private theorem extWedge_zero_right : ∀ (r : Nat) (x : Ext r),
    extWedge r x (extZero r) = extZero r
  | 0, x => Int.mul_zero x
  | r + 1, (a, b) => by
    simp only [extZero, extWedge, extWedge_zero_right r, extAdd_zero]

private theorem extWedge_neg_left : ∀ (r : Nat) (x y : Ext r),
    extWedge r (extNeg r x) y = extNeg r (extWedge r x y)
  | 0, x, y => Int.neg_mul x y
  | r + 1, (a1, b1), (a2, b2) => by
    simp only [extNeg, extWedge, gradeInv_neg, extWedge_neg_left r, extNeg_add]

private theorem extWedge_neg_right : ∀ (r : Nat) (x y : Ext r),
    extWedge r x (extNeg r y) = extNeg r (extWedge r x y)
  | 0, x, y => Int.mul_neg x y
  | r + 1, (a1, b1), (a2, b2) => by
    simp only [extNeg, extWedge, extWedge_neg_right r, extNeg_add]

private theorem extWedge_add_left : ∀ (r : Nat) (x1 x2 y : Ext r),
    extWedge r (extAdd r x1 x2) y = extAdd r (extWedge r x1 y) (extWedge r x2 y)
  | 0, x1, x2, y => Int.add_mul x1 x2 y
  | r + 1, (a1, b1), (a2, b2), (a3, b3) => by
    simp only [extAdd, extWedge, gradeInv_add, extWedge_add_left r]
    refine Prod.ext rfl ?_
    rw [extAdd_assoc, extAdd_assoc]
    apply congrArg (extAdd r _)
    rw [← extAdd_assoc, extAdd_comm r (extWedge r b2 a3), extAdd_assoc]

private theorem extWedge_add_right : ∀ (r : Nat) (x y1 y2 : Ext r),
    extWedge r x (extAdd r y1 y2) = extAdd r (extWedge r x y1) (extWedge r x y2)
  | 0, x, y1, y2 => Int.mul_add x y1 y2
  | r + 1, (a1, b1), (a2, b2), (a3, b3) => by
    simp only [extAdd, extWedge, extWedge_add_right r]
    refine Prod.ext rfl ?_
    rw [extAdd_assoc, extAdd_assoc]
    apply congrArg (extAdd r _)
    rw [← extAdd_assoc, extAdd_comm r (extWedge r b1 a3), extAdd_assoc]

private theorem extWedge_scale_left : ∀ (r : Nat) (c : Int) (x y : Ext r),
    extWedge r (extScale r c x) y = extScale r c (extWedge r x y)
  | 0, c, x, y => Int.mul_assoc c x y
  | r + 1, c, (a1, b1), (a2, b2) => by
    have hgi : ∀ (m : Nat) (z : Ext m), gradeInv m (extScale m c z) = extScale m c (gradeInv m z) := by
      intro m
      induction m with
      | zero => intro _; rfl
      | succ m' ihm =>
        intro (u, v)
        simp only [extScale, gradeInv, ihm u, ihm v, extScale_neg]
    have hscAdd : ∀ (u v : Ext r), extScale r c (extAdd r u v) = extAdd r (extScale r c u) (extScale r c v) := by
      clear a1 b1 a2 b2 hgi
      induction r with
      | zero => intro u v; exact Int.mul_add c u v
      | succ r' ihr =>
        intro (u1, u2) (v1, v2)
        exact Prod.ext (ihr u1 v1) (ihr u2 v2)
    simp only [extScale, extWedge, hgi r a1, extWedge_scale_left r, hscAdd]

private theorem extWedge_scale_right : ∀ (r : Nat) (c : Int) (x y : Ext r),
    extWedge r x (extScale r c y) = extScale r c (extWedge r x y)
  | 0, c, x, y => by
    simp only [extWedge, extScale]
    rw [← Int.mul_assoc, Int.mul_comm x c, Int.mul_assoc]
  | r + 1, c, (a1, b1), (a2, b2) => by
    have hscAdd : ∀ (u v : Ext r), extScale r c (extAdd r u v) = extAdd r (extScale r c u) (extScale r c v) := by
      clear a1 b1 a2 b2
      induction r with
      | zero => intro u v; exact Int.mul_add c u v
      | succ r' ihr =>
        intro (u1, u2) (v1, v2)
        exact Prod.ext (ihr u1 v1) (ihr u2 v2)
    simp only [extScale, extWedge, extWedge_scale_right r, hscAdd]

private theorem extWedge_embed0_left : ∀ (r : Nat) (c : Int) (x : Ext r),
    extWedge r (extEmbed0 r c) x = extScale r c x
  | 0, _, _ => rfl
  | r + 1, c, (a, b) => by
    simp only [extEmbed0, extWedge, extScale, extWedge_embed0_left r c,
      gradeInv_embed0, extWedge_zero_left, extZero_add]

private theorem extWedge_embed0_right : ∀ (r : Nat) (x : Ext r) (c : Int),
    extWedge r x (extEmbed0 r c) = extScale r c x
  | 0, x, c => Int.mul_comm x c
  | r + 1, (a, b), c => by
    simp only [extEmbed0, extWedge, extScale, extWedge_embed0_right r _ c,
      extWedge_zero_right, extAdd_zero]

private theorem gradeInv_wedge : ∀ (r : Nat) (x y : Ext r),
    gradeInv r (extWedge r x y) = extWedge r (gradeInv r x) (gradeInv r y)
  | 0, _, _ => rfl
  | r + 1, (a1, b1), (a2, b2) => by
    simp only [extWedge, gradeInv, gradeInv_wedge r, gradeInv_add, extNeg_add,
      extWedge_neg_left, extWedge_neg_right, gradeInv_invol]

private theorem extWedge_assoc : ∀ (r : Nat) (x y z : Ext r),
    extWedge r (extWedge r x y) z = extWedge r x (extWedge r y z)
  | 0, x, y, z => Int.mul_assoc x y z
  | r + 1, (a1, b1), (a2, b2), (a3, b3) => by
    simp only [extWedge, extWedge_add_left, extWedge_add_right, gradeInv_wedge, extWedge_assoc r]
    refine Prod.ext rfl ?_
    rw [extAdd_assoc]

private theorem vecToExt1_gradeInv : ∀ (r : Nat) (v : Vec),
    gradeInv r (vecToExt1 r v) = extNeg r (vecToExt1 r v)
  | 0, _ => rfl
  | r + 1, v => by
    simp only [vecToExt1, gradeInv, extNeg, vecToExt1_gradeInv r v, gradeInv_embed0]

private theorem vecToExt1_self_wedge : ∀ (r : Nat) (v : Vec),
    extWedge r (vecToExt1 r v) (vecToExt1 r v) = extZero r
  | 0, _ => rfl
  | r + 1, v => by
    simp only [vecToExt1, extWedge, vecToExt1_self_wedge r v, vecToExt1_gradeInv r v,
      extWedge_embed0_left, extWedge_embed0_right, extScale_neg, extAdd_neg_self]
    rfl

private theorem extWedge_vecToExt1_comm_gradeInv : ∀ (r : Nat) (z : Ext r) (v : Vec),
    extWedge r z (vecToExt1 r v) = extWedge r (vecToExt1 r v) (gradeInv r z)
  | 0, z, _ => by
    change z * 0 = 0 * z
    rw [Int.mul_zero, Int.zero_mul]
  | r + 1, (z0, z1), v => by
    simp only [vecToExt1, gradeInv, extWedge]
    refine Prod.ext (extWedge_vecToExt1_comm_gradeInv r z0 v) ?_
    rw [extWedge_vecToExt1_comm_gradeInv r z1 v, extWedge_embed0_right, extWedge_embed0_left,
      vecToExt1_gradeInv, extWedge_neg_left, extWedge_neg_right, extNeg_neg, extAdd_comm]

private theorem vecToExt1_zero : ∀ (r : Nat),
    vecToExt1 r (fun _ => 0) = extZero r
  | 0 => rfl
  | r + 1 => by
    have he0 : ∀ m, extEmbed0 m 0 = extZero m := by
      intro m
      induction m with
      | zero => rfl
      | succ m' ihm => exact Prod.ext ihm rfl
    exact Prod.ext (vecToExt1_zero r) (he0 r)

private theorem vecToExt1_add : ∀ (r : Nat) (u v : Vec),
    vecToExt1 r (fun i => u i + v i) = extAdd r (vecToExt1 r u) (vecToExt1 r v)
  | 0, _, _ => Int.zero_add 0
  | r + 1, u, v => by
    have heAdd : ∀ m a b, extEmbed0 m (a + b) = extAdd m (extEmbed0 m a) (extEmbed0 m b) := by
      intro m a b
      induction m with
      | zero => rfl
      | succ m' ihm => exact Prod.ext (ihm) (extZero_add m' (extZero m')).symm
    exact Prod.ext (vecToExt1_add r u v) (heAdd r (u r) (v r))

private theorem vecToExt1_scale : ∀ (r : Nat) (c : Int) (v : Vec),
    vecToExt1 r (fun i => c * v i) = extScale r c (vecToExt1 r v)
  | 0, c, _ => (Int.mul_zero c).symm
  | r + 1, c, v => by
    have heSc : ∀ m a b, extEmbed0 m (a * b) = extScale m a (extEmbed0 m b) := by
      intro m a b
      induction m with
      | zero => rfl
      | succ m' ihm => exact Prod.ext ihm (extScale_zero_right m' a).symm
    exact Prod.ext (vecToExt1_scale r c v) (heSc r c (v r))

private theorem vecToExt1_congr : ∀ (r : Nat) (u v : Vec),
    VecEqOn r u v → vecToExt1 r u = vecToExt1 r v
  | 0, _, _, _ => rfl
  | r + 1, u, v, h =>
    Prod.ext
      (vecToExt1_congr r u v (fun i hi => h i (Nat.lt_trans hi (Nat.lt_succ_self r))))
      (congrArg (extEmbed0 r) (h r (Nat.lt_succ_self r)))

-- ============================================================================
-- Exterior Functor `evalExt`, Degree Filtration & Cauchy–Binet Proof Engine
-- ============================================================================

private def evalExt (r : Nat) (A : Mat) : (m : Nat) → Ext m → Ext r
  | 0, c => extEmbed0 r c
  | m + 1, (x, y) =>
    extAdd r (evalExt r A m x)
      (extWedge r (vecToExt1 r (colVec A m)) (evalExt r A m y))

private theorem evalExt_zero (r : Nat) (A : Mat) :
    ∀ (m : Nat), evalExt r A m (extZero m) = extZero r
  | 0 => by
    induction r with
    | zero => rfl
    | succ r' ihr => exact Prod.ext ihr rfl
  | m + 1 => by
    simp only [extZero, evalExt, evalExt_zero r A m, extWedge_zero_right, extAdd_zero]

private theorem evalExt_embed0 (r : Nat) (A : Mat) :
    ∀ (m : Nat) (c : Int), evalExt r A m (extEmbed0 m c) = extEmbed0 r c
  | 0, _ => rfl
  | m + 1, c => by
    simp only [extEmbed0, evalExt, evalExt_embed0 r A m c, evalExt_zero,
      extWedge_zero_right, extAdd_zero]

private theorem evalExt_neg (r : Nat) (A : Mat) :
    ∀ (m : Nat) (x : Ext m), evalExt r A m (extNeg m x) = extNeg r (evalExt r A m x)
  | 0, c => by
    induction r with
    | zero => rfl
    | succ r' ihr => exact Prod.ext ihr (extNeg_zero r').symm
  | m + 1, (x, y) => by
    simp only [extNeg, evalExt, evalExt_neg r A m, extWedge_neg_right, extNeg_add]

private theorem evalExt_add (r : Nat) (A : Mat) :
    ∀ (m : Nat) (x y : Ext m),
      evalExt r A m (extAdd m x y) = extAdd r (evalExt r A m x) (evalExt r A m y)
  | 0, a, b => by
    induction r with
    | zero => rfl
    | succ r' ihr => exact Prod.ext ihr (extZero_add r' (extZero r')).symm
  | m + 1, (a1, b1), (a2, b2) => by
    simp only [extAdd, evalExt, evalExt_add r A m, extWedge_add_right]
    rw [extAdd_assoc, extAdd_assoc]
    apply congrArg (extAdd r _)
    rw [← extAdd_assoc, extAdd_comm r (evalExt r A m a2), extAdd_assoc]

private theorem evalExt_scale (r : Nat) (A : Mat) :
    ∀ (m : Nat) (c : Int) (x : Ext m),
      evalExt r A m (extScale m c x) = extScale r c (evalExt r A m x)
  | 0, c, a => by
    induction r with
    | zero => rfl
    | succ r' ihr => exact Prod.ext ihr (extScale_zero_right r' c).symm
  | m + 1, c, (a, b) => by
    have hscAdd : ∀ (u v : Ext r), extScale r c (extAdd r u v) = extAdd r (extScale r c u) (extScale r c v) := by
      clear a b
      induction r with
      | zero => intro u v; exact Int.mul_add c u v
      | succ r' ihr =>
        intro (u1, u2) (v1, v2)
        exact Prod.ext (ihr u1 v1) (ihr u2 v2)
    simp only [extScale, evalExt, evalExt_scale r A m, extWedge_scale_right, hscAdd]

private theorem evalExt_gradeInv (r : Nat) (A : Mat) :
    ∀ (m : Nat) (x : Ext m), evalExt r A m (gradeInv m x) = gradeInv r (evalExt r A m x)
  | 0, c => (gradeInv_embed0 r c).symm
  | m + 1, (a, b) => by
    simp only [gradeInv, evalExt, evalExt_gradeInv r A m, evalExt_neg,
      gradeInv_add, gradeInv_wedge, vecToExt1_gradeInv, extWedge_neg_left, extWedge_neg_right]

private theorem evalExt_wedge (r : Nat) (A : Mat) :
    ∀ (m : Nat) (x y : Ext m),
      evalExt r A m (extWedge m x y) = extWedge r (evalExt r A m x) (evalExt r A m y)
  | 0, a, b => by
    change extEmbed0 r (a * b) = extWedge r (extEmbed0 r a) (extEmbed0 r b)
    induction r with
    | zero => rfl
    | succ r' ihr =>
      refine Prod.ext ihr ?_
      simp only [extEmbed0, extWedge, extWedge_zero_left, extWedge_zero_right, extAdd_zero]
  | m + 1, (a1, b1), (a2, b2) => by
    simp only [extWedge, evalExt, evalExt_add, evalExt_wedge r A m, evalExt_gradeInv]
    rw [extWedge_add_right r (vecToExt1 r (colVec A m))]
    rw [extWedge_add_left, extWedge_add_right, extWedge_add_right]
    rw [extWedge_assoc r (vecToExt1 r (colVec A m)) (evalExt r A m b1) (evalExt r A m a2)]
    have hTerm3 : extWedge r (evalExt r A m a1)
          (extWedge r (vecToExt1 r (colVec A m)) (evalExt r A m b2)) =
        extWedge r (vecToExt1 r (colVec A m))
          (extWedge r (gradeInv r (evalExt r A m a1)) (evalExt r A m b2)) := by
      rw [← extWedge_assoc, extWedge_vecToExt1_comm_gradeInv, extWedge_assoc]
    have hTerm4 : extWedge r (extWedge r (vecToExt1 r (colVec A m)) (evalExt r A m b1))
          (extWedge r (vecToExt1 r (colVec A m)) (evalExt r A m b2)) = extZero r := by
      rw [extWedge_assoc,
        ← extWedge_assoc r (evalExt r A m b1) (vecToExt1 r (colVec A m)) (evalExt r A m b2),
        extWedge_vecToExt1_comm_gradeInv r (evalExt r A m b1),
        extWedge_assoc r (vecToExt1 r (colVec A m)),
        ← extWedge_assoc r (vecToExt1 r (colVec A m)) (vecToExt1 r (colVec A m)),
        vecToExt1_self_wedge, extWedge_zero_left]
    rw [hTerm3, hTerm4, extAdd_zero]
    rw [extAdd_assoc, extAdd_comm r (extWedge r (vecToExt1 r (colVec A m))
      (extWedge r (gradeInv r (evalExt r A m a1)) (evalExt r A m b2)))]

private theorem evalExt_vecToExt1 (r : Nat) (A : Mat) :
    ∀ (m : Nat) (v : Vec),
      evalExt r A m (vecToExt1 m v) = vecToExt1 r (matVec m A v)
  | 0, _ => by
    change evalExt r A 0 (extZero 0) = vecToExt1 r (matVec 0 A _)
    rw [evalExt_zero r A 0]
    exact (vecToExt1_zero r).symm
  | m + 1, v => by
    simp only [vecToExt1, evalExt, evalExt_vecToExt1 r A m v, evalExt_embed0,
      extWedge_embed0_right]
    have hmv : VecEqOn r (matVec (m + 1) A v) (fun i => matVec m A v i + v m * colVec A m i) := by
      intro i _
      simp only [matVec, sumRange, colVec]
      rw [Int.mul_comm (A i m) (v m)]
    rw [vecToExt1_congr r _ _ hmv, vecToExt1_add, vecToExt1_scale]

private theorem evalExt_wedgeCols (r q : Nat) (A B : Mat) :
    ∀ (m : Nat) (J : Nat → Nat),
      evalExt r A q (wedgeCols q B m J) = wedgeCols r (matMul A q B) m J
  | 0, _ => evalExt_embed0 r A q 1
  | m + 1, J => by
    simp only [wedgeCols, evalExt_wedge, evalExt_vecToExt1, evalExt_wedgeCols r q A B m J]
    rfl

private def extHomogDeg : (r d : Nat) → Ext r → Prop
  | 0, 0, _ => True
  | 0, _ + 1, x => x = 0
  | r + 1, 0, (a, b) => extHomogDeg r 0 a ∧ b = extZero r
  | r + 1, d + 1, (a, b) => extHomogDeg r (d + 1) a ∧ extHomogDeg r d b

private theorem extHomogDeg_zero : ∀ (r d : Nat), extHomogDeg r d (extZero r)
  | 0, 0 => trivial
  | 0, _ + 1 => rfl
  | r + 1, 0 => ⟨extHomogDeg_zero r 0, rfl⟩
  | r + 1, d + 1 => ⟨extHomogDeg_zero r (d + 1), extHomogDeg_zero r d⟩

private theorem extHomogDeg_embed0 : ∀ (r : Nat) (c : Int), extHomogDeg r 0 (extEmbed0 r c)
  | 0, _ => trivial
  | r + 1, c => ⟨extHomogDeg_embed0 r c, rfl⟩

private theorem extHomogDeg_eq_embed0 : ∀ (r : Nat) (x : Ext r),
    extHomogDeg r 0 x → ∃ c : Int, x = extEmbed0 r c
  | 0, x, _ => ⟨x, rfl⟩
  | r + 1, (a, b), ⟨ha, hb⟩ => by
    rcases extHomogDeg_eq_embed0 r a ha with ⟨c, rfl⟩
    exact ⟨c, Prod.ext rfl hb⟩

private theorem extHomogDeg_gt : ∀ (r d : Nat) (x : Ext r),
    r < d → extHomogDeg r d x → x = extZero r
  | 0, 0, _, hlt, _ => by cases hlt
  | 0, _ + 1, _, _, hx => hx
  | r + 1, 0, _, hlt, _ => by cases hlt
  | r + 1, d + 1, (a, b), hlt, ⟨ha, hb⟩ =>
    Prod.ext
      (extHomogDeg_gt r (d + 1) a (Nat.lt_trans (Nat.lt_succ_self r) hlt) ha)
      (extHomogDeg_gt r d b (Nat.lt_of_succ_lt_succ hlt) hb)

private theorem extHomogDeg_cast {r d1 d2 : Nat} {x : Ext r}
    (h : d1 = d2) (hx : extHomogDeg r d1 x) : extHomogDeg r d2 x :=
  h ▸ hx

private theorem extHomogDeg_top : ∀ (r : Nat) (x : Ext r),
    extHomogDeg r r x → x = extScale r (extTopCoeff r x) (extTopForm r)
  | 0, x, _ => (Int.mul_one x).symm
  | r + 1, (a, b), ⟨ha, hb⟩ => by
    simp only [extScale, extTopForm, extTopCoeff]
    refine Prod.ext ?_ (extHomogDeg_top r b hb)
    rw [extHomogDeg_gt r (r + 1) a (Nat.lt_succ_self r) ha, extScale_zero_right]

private theorem extHomogDeg_add : ∀ (r d : Nat) (x y : Ext r),
    extHomogDeg r d x → extHomogDeg r d y → extHomogDeg r d (extAdd r x y)
  | 0, 0, _, _, _, _ => trivial
  | 0, _ + 1, _, _, hx, hy => by simp only [extAdd, extHomogDeg] at *; rw [hx, hy]; rfl
  | r + 1, 0, (a1, b1), (a2, b2), ⟨ha1, hb1⟩, ⟨ha2, hb2⟩ =>
    ⟨extHomogDeg_add r 0 a1 a2 ha1 ha2, by rw [hb1, hb2, extAdd_zero]⟩
  | r + 1, d + 1, (a1, b1), (a2, b2), ⟨ha1, hb1⟩, ⟨ha2, hb2⟩ =>
    ⟨extHomogDeg_add r (d + 1) a1 a2 ha1 ha2, extHomogDeg_add r d b1 b2 hb1 hb2⟩

private theorem extHomogDeg_neg : ∀ (r d : Nat) (x : Ext r),
    extHomogDeg r d x → extHomogDeg r d (extNeg r x)
  | 0, 0, _, _ => trivial
  | 0, _ + 1, _, hx => by simp only [extNeg, extHomogDeg] at *; rw [hx]; rfl
  | r + 1, 0, (a, b), ⟨ha, hb⟩ => ⟨extHomogDeg_neg r 0 a ha, by rw [hb, extNeg_zero]⟩
  | r + 1, d + 1, (a, b), ⟨ha, hb⟩ => ⟨extHomogDeg_neg r (d + 1) a ha, extHomogDeg_neg r d b hb⟩

private theorem extHomogDeg_gradeInv : ∀ (r d : Nat) (x : Ext r),
    extHomogDeg r d x → extHomogDeg r d (gradeInv r x)
  | 0, 0, _, _ => trivial
  | 0, _ + 1, _, hx => hx
  | r + 1, 0, (a, b), ⟨ha, hb⟩ =>
    ⟨extHomogDeg_gradeInv r 0 a ha, by rw [hb, gradeInv_zero, extNeg_zero]⟩
  | r + 1, d + 1, (a, b), ⟨ha, hb⟩ =>
    ⟨extHomogDeg_gradeInv r (d + 1) a ha, extHomogDeg_neg r d _ (extHomogDeg_gradeInv r d b hb)⟩

private theorem extHomogDeg_wedge : ∀ (r d1 d2 : Nat) (x y : Ext r),
    extHomogDeg r d1 x → extHomogDeg r d2 y → extHomogDeg r (d1 + d2) (extWedge r x y)
  | 0, 0, 0, _, _, _, _ => trivial
  | 0, 0, _ + 1, x, _, _, hy => by
    simp only [extWedge, extHomogDeg] at *
    rw [hy, Int.mul_zero]
  | 0, d1 + 1, d2, _, y, hx, _ => by
    rw [Nat.succ_add]
    simp only [extWedge, extHomogDeg] at *
    rw [hx, Int.zero_mul]
  | r + 1, 0, 0, (a1, b1), (a2, b2), ⟨ha1, hb1⟩, ⟨ha2, hb2⟩ =>
    ⟨extHomogDeg_wedge r 0 0 a1 a2 ha1 ha2,
      by rw [hb1, hb2, extWedge_zero_left, extWedge_zero_right, extAdd_zero]⟩
  | r + 1, 0, d2 + 1, (a1, b1), (a2, b2), ⟨ha1, hb1⟩, ⟨ha2, hb2⟩ => by
    refine extHomogDeg_cast (Nat.zero_add (d2 + 1)).symm ?_
    simp only [extWedge, extHomogDeg]
    refine ⟨extHomogDeg_cast (Nat.zero_add (d2 + 1)) (extHomogDeg_wedge r 0 (d2 + 1) a1 a2 ha1 ha2), ?_⟩
    rw [hb1, extWedge_zero_left, extZero_add]
    exact extHomogDeg_cast (Nat.zero_add d2)
      (extHomogDeg_wedge r 0 d2 (gradeInv r a1) b2 (extHomogDeg_gradeInv r 0 a1 ha1) hb2)
  | r + 1, d1 + 1, d2, (a1, b1), (a2, b2), ⟨ha1, hb1⟩, hy => by
    refine extHomogDeg_cast (Nat.succ_add d1 d2).symm ?_
    cases d2 with
    | zero =>
      rcases hy with ⟨ha2, hb2⟩
      simp only [extWedge, extHomogDeg]
      refine ⟨extHomogDeg_cast (Nat.add_zero (d1 + 1))
        (extHomogDeg_wedge r (d1 + 1) 0 a1 a2 ha1 ha2), ?_⟩
      rw [hb2, extWedge_zero_right, extAdd_zero]
      exact extHomogDeg_cast (Nat.add_zero d1) (extHomogDeg_wedge r d1 0 b1 a2 hb1 ha2)
    | succ d2' =>
      rcases hy with ⟨ha2, hb2⟩
      simp only [extWedge, extHomogDeg]
      refine ⟨extHomogDeg_cast (Nat.succ_add d1 (d2' + 1))
        (extHomogDeg_wedge r (d1 + 1) (d2' + 1) a1 a2 ha1 ha2), ?_⟩
      apply extHomogDeg_add
      · exact extHomogDeg_wedge r d1 (d2' + 1) b1 a2 hb1 ha2
      · exact extHomogDeg_cast (Nat.succ_add d1 d2')
          (extHomogDeg_wedge r (d1 + 1) d2' (gradeInv r a1) b2
            (extHomogDeg_gradeInv r (d1 + 1) a1 ha1) hb2)

private theorem extHomogDeg_vecToExt1 : ∀ (r : Nat) (v : Vec),
    extHomogDeg r 1 (vecToExt1 r v)
  | 0, _ => rfl
  | r + 1, v => ⟨extHomogDeg_vecToExt1 r v, extHomogDeg_embed0 r (v r)⟩

private theorem extHomogDeg_wedgeCols (r : Nat) (M : Mat) :
    ∀ (m : Nat) (J : Nat → Nat), extHomogDeg r m (wedgeCols r M m J)
  | 0, _ => extHomogDeg_embed0 r 1
  | m + 1, J =>
    extHomogDeg_cast (Nat.add_comm 1 m)
      (extHomogDeg_wedge r 1 m _ _ (extHomogDeg_vecToExt1 r _)
        (extHomogDeg_wedgeCols r M m J))

private theorem extTopCoeff_zero : ∀ (r : Nat), extTopCoeff r (extZero r) = 0
  | 0 => rfl
  | r + 1 => extTopCoeff_zero r

private theorem extTopCoeff_add : ∀ (r : Nat) (x y : Ext r),
    extTopCoeff r (extAdd r x y) = extTopCoeff r x + extTopCoeff r y
  | 0, _, _ => rfl
  | r + 1, (_, b1), (_, b2) => extTopCoeff_add r b1 b2

private theorem extTopCoeff_scale : ∀ (r : Nat) (c : Int) (x : Ext r),
    extTopCoeff r (extScale r c x) = c * extTopCoeff r x
  | 0, _, _ => rfl
  | r + 1, c, (_, b) => extTopCoeff_scale r c b

private theorem extTopCoeff_topForm : ∀ (r : Nat), extTopCoeff r (extTopForm r) = 1
  | 0 => rfl
  | r + 1 => extTopCoeff_topForm r

private theorem wedgeCols_congr (r : Nat) (A B : Mat) :
    ∀ (m : Nat) (J1 J2 : Nat → Nat),
      (∀ i t, i < r → t < m → A i (J1 t) = B i (J2 t)) →
      wedgeCols r A m J1 = wedgeCols r B m J2
  | 0, _, _, _ => rfl
  | m + 1, J1, J2, h => by
    simp only [wedgeCols]
    rw [vecToExt1_congr r (colVec A (J1 m)) (colVec B (J2 m))
      (fun i hi => h i m hi (Nat.lt_succ_self m))]
    rw [wedgeCols_congr r A B m J1 J2
      (fun i t hi ht => h i t hi (Nat.lt_trans ht (Nat.lt_succ_self m)))]

private def diagProdInt : Nat → (Nat → Int) → Int
  | 0, _ => 1
  | n + 1, d => diagProdInt n d * d n

private theorem wedgeCols_diag_id : ∀ (r : Nat) (d : Nat → Int),
    wedgeCols r (diagMat d) r (fun i => i) =
      extScale r (diagProdInt r d) (extTopForm r) := by
  intro r
  induction r with
  | zero =>
    intro d
    simp [wedgeCols, extEmbed0, extTopForm, extScale, diagProdInt]
  | succ r' ih =>
    intro d
    have hprev : ∀ m, m ≤ r' →
        wedgeCols (r' + 1) (diagMat d) m (fun i => i) =
          (wedgeCols r' (diagMat d) m (fun i => i), extZero r') := by
      intro m
      induction m with
      | zero => intro _; rfl
      | succ m' ihm =>
        intro hle
        have hlt : m' < r' := Nat.lt_of_succ_le hle
        have hne : r' ≠ m' := Nat.ne_of_gt hlt
        have hv : vecToExt1 (r' + 1) (colVec (diagMat d) m') =
            (vecToExt1 r' (colVec (diagMat d) m'), extZero r') := by
          simp only [vecToExt1, colVec, diagMat, hne, ite_false]
          refine Prod.ext rfl ?_
          clear ihm hle hlt hne ih
          induction r' with
          | zero => rfl
          | succ s ihs => exact Prod.ext ihs rfl
        simp only [wedgeCols, hv, ihm (Nat.le_of_lt hlt), extWedge,
          extWedge_zero_left, extWedge_zero_right, extAdd_zero]
    simp only [wedgeCols]
    rw [hprev r' (Nat.le_refl r'), ih d]
    have hvLast : vecToExt1 (r' + 1) (colVec (diagMat d) r') =
        (extZero r', extEmbed0 r' (d r')) := by
      simp only [vecToExt1, colVec, diagMat, ite_true]
      refine Prod.ext ?_ rfl
      rw [vecToExt1_congr r' _ (fun _ => 0)]
      · exact vecToExt1_zero r'
      · intro i hi
        have hne : i ≠ r' := Nat.ne_of_lt hi
        simp [colVec, diagMat, hne]
    rw [hvLast]
    simp only [extWedge, extWedge_zero_left, gradeInv_zero, extWedge_zero_right, extAdd_zero,
      extWedge_embed0_left]
    have hscMul : ∀ (m : Nat) (a b : Int) (z : Ext m),
        extScale m a (extScale m b z) = extScale m (a * b) z := by
      intro m a b
      induction m with
      | zero => intro z; exact (Int.mul_assoc a b z).symm
      | succ m' ihm => intro (z1, z2); exact Prod.ext (ihm z1) (ihm z2)
    rw [hscMul, Int.mul_comm (d r'), extTopForm, extScale, extScale_zero_right]
    rfl

private theorem matDet_eye (r : Nat) : matDet r eyeMat = 1 := by
  have heye : eyeMat = diagMat (fun _ => 1) := rfl
  unfold matDet minorDet
  rw [heye, wedgeCols_diag_id, extTopCoeff_scale, extTopCoeff_topForm, Int.mul_one]
  induction r with
  | zero => rfl
  | succ r' ihr => simp [diagProdInt, ihr]

private theorem matDet_diagNat (r : Nat) (f : Nat → Nat) :
    matDet r (diagMat (fun i => Int.ofNat (f i))) = Int.ofNat (prodRangeNat r f) := by
  unfold matDet minorDet
  rw [wedgeCols_diag_id, extTopCoeff_scale, extTopCoeff_topForm, Int.mul_one]
  induction r with
  | zero => rfl
  | succ r' ihr =>
    simp only [diagProdInt, prodRangeNat, ihr]
    simp [Int.ofNat_eq_natCast, Int.natCast_mul]

private theorem evalExt_topForm (r : Nat) (A : Mat) :
    evalExt r A r (extTopForm r) = wedgeCols r A r (fun i => i) := by
  have h1 : wedgeCols r eyeMat r (fun i => i) = extTopForm r := by
    have heye : eyeMat = diagMat (fun _ => 1) := rfl
    rw [heye, wedgeCols_diag_id]
    have hones : diagProdInt r (fun _ => 1) = 1 := by
      induction r with
      | zero => rfl
      | succ r' ihr => simp [diagProdInt, ihr]
    rw [hones]
    clear hones heye
    induction r with
    | zero => rfl
    | succ r' _ =>
      have h1id : ∀ m (z : Ext m), extScale m 1 z = z := by
        intro m
        induction m with
        | zero => intro z; exact Int.one_mul z
        | succ m' ihm => intro (z1, z2); exact Prod.ext (ihm z1) (ihm z2)
      exact h1id (r' + 1) (extTopForm (r' + 1))
  rw [← h1, evalExt_wedgeCols]
  apply wedgeCols_congr
  intro i t hi ht
  exact matMul_eye_right r r A i t hi ht

private theorem minorDet_matMul_left (r : Nat) (A B : Mat) (J : Nat → Nat) :
    minorDet r (matMul A r B) J = matDet r A * minorDet r B J := by
  calc
    minorDet r (matMul A r B) J
        = extTopCoeff r (evalExt r A r (wedgeCols r B r J)) := by
          unfold minorDet
          rw [← evalExt_wedgeCols]
    _ = extTopCoeff r (evalExt r A r (extScale r (minorDet r B J) (extTopForm r))) := by
          rw [extHomogDeg_top r (wedgeCols r B r J) (extHomogDeg_wedgeCols r B r J)]
          rfl
    _ = minorDet r B J * matDet r A := by
          rw [evalExt_scale, evalExt_topForm, extTopCoeff_scale]
          rfl
    _ = matDet r A * minorDet r B J := Int.mul_comm _ _

private theorem matDet_mul (r : Nat) (A B : Mat) :
    matDet r (matMul A r B) = matDet r A * matDet r B :=
  minorDet_matMul_left r A B (fun i => i)

private theorem matDet_congr (r : Nat) {A B : Mat} (h : MatEqOn r r A B) :
    matDet r A = matDet r B := by
  unfold matDet minorDet
  rw [wedgeCols_congr r A B r (fun i => i) (fun i => i) (fun i t hi ht => h i t hi ht)]

private theorem unimodular_det_natAbs_eq_one (r : Nat) {U Uinv : Mat}
    (h : IsUnimodular r U Uinv) :
    (matDet r U).natAbs = 1 ∧ (matDet r Uinv).natAbs = 1 := by
  have hmul : matDet r U * matDet r Uinv = 1 := by
    rw [← matDet_mul, matDet_congr r h.1, matDet_eye]
  have habs : (matDet r U).natAbs * (matDet r Uinv).natAbs = 1 := by
    rw [← Int.natAbs_mul, hmul]; rfl
  have hd1 : (matDet r U).natAbs ∣ 1 := ⟨(matDet r Uinv).natAbs, habs.symm⟩
  have hd2 : (matDet r Uinv).natAbs ∣ 1 := ⟨(matDet r U).natAbs, by rw [Nat.mul_comm]; exact habs.symm⟩
  exact ⟨nat_dvd_antisymm hd1 (Nat.one_dvd _), nat_dvd_antisymm hd2 (Nat.one_dvd _)⟩

-- List-based column wedge matching `foldTuplesGcd` for Cauchy–Binet right-multiplication:
private def wedgeList (r : Nat) (C : Mat) : List Nat → Ext r
  | [] => extEmbed0 r 1
  | j :: js => extWedge r (vecToExt1 r (colVec C j)) (wedgeList r C js)

private theorem wedgeList_append_singleton (r : Nat) (C : Mat) :
    ∀ (js : List Nat) (k : Nat),
      extWedge r (wedgeList r C js) (vecToExt1 r (colVec C k)) =
        wedgeList r C (js ++ [k])
  | [], k => by
    simp only [wedgeList, List.nil_append, extWedge_embed0_left, extWedge_embed0_right]
  | j :: js, k => by
    simp only [wedgeList, List.cons_append, extWedge_assoc,
      wedgeList_append_singleton r C js k]

private theorem nthNat_append_left :
    ∀ (xs ys : List Nat) (i : Nat), i < xs.length → nthNat (xs ++ ys) i = nthNat xs i
  | [], _, _, hi => by cases hi
  | x :: _, _, 0, _ => rfl
  | _ :: xs, ys, i + 1, hi =>
    nthNat_append_left xs ys i (Nat.lt_of_succ_lt_succ hi)

private theorem nthNat_append_len :
    ∀ (xs : List Nat) (y : Nat), nthNat (xs ++ [y]) xs.length = y
  | [], _ => rfl
  | _ :: xs, y => nthNat_append_len xs y

private theorem wedgeCols_eq_wedgeList_rev (r : Nat) (C : Mat) (acc : List Nat) :
    wedgeCols r C acc.length (fun idx => nthNat acc idx) = wedgeList r C acc.reverse := by
  have hgen : ∀ (m : Nat) (P S : List Nat), m = P.length →
      wedgeCols r C m (fun idx => nthNat (P ++ S) idx) = wedgeList r C P.reverse := by
    intro m
    induction m with
    | zero =>
      intro P _ hm
      cases P with
      | nil => rfl
      | cons _ _ => cases hm
    | succ m' ihm =>
      intro P S hm
      -- Split P into init ++ [last] structurally without Nat subtraction
      have hsplit : ∃ (P0 : List Nat) (last : Nat), P = P0 ++ [last] ∧ P0.length = m' := by
        clear ihm S
        induction P generalizing m' with
        | nil => cases hm
        | cons hd tl ihtl =>
          cases tl with
          | nil =>
            have hm0 : m' = 0 := Nat.succ.inj hm
            subst hm0
            exact ⟨[], hd, rfl, rfl⟩
          | cons hd2 tl2 =>
            cases m' with
            | zero => cases Nat.succ.inj hm
            | succ m'' =>
              have htl : m'' + 1 = (hd2 :: tl2).length := Nat.succ.inj hm
              rcases ihtl m'' htl with ⟨P0, last, hEq, hLen⟩
              exact ⟨hd :: P0, last, congrArg (List.cons hd) hEq, congrArg Nat.succ hLen⟩
      rcases hsplit with ⟨P0, last, rfl, hlen0⟩
      simp only [wedgeCols]
      have hlast : nthNat ((P0 ++ [last]) ++ S) m' = last := by
        rw [List.append_assoc, ← hlen0]
        cases S with
        | nil => simp [nthNat_append_len]
        | cons s ss =>
          have h1 : P0 ++ ([last] ++ (s :: ss)) = (P0 ++ [last]) ++ (s :: ss) :=
            (List.append_assoc P0 [last] (s :: ss)).symm
          rw [h1, nthNat_append_left (P0 ++ [last]) (s :: ss) P0.length (by simp)]
          exact nthNat_append_len P0 last
      rw [hlast]
      have hprev : wedgeCols r C m' (fun idx => nthNat ((P0 ++ [last]) ++ S) idx) =
          wedgeList r C P0.reverse := by
        rw [List.append_assoc]
        exact ihm P0 ([last] ++ S) hlen0.symm
      rw [hprev, List.reverse_append, List.reverse_singleton, List.singleton_append]
      rfl
  simpa using hgen acc.length acc [] rfl

private theorem foldColsGcd_dvd (f : Nat → Nat) :
    ∀ (k c : Nat), c < k → foldColsGcd f k ∣ f c
  | 0, _, hc => by cases hc
  | k + 1, c, hc => by
    simp only [foldColsGcd]
    cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hc) with
    | inl hlt => exact Nat.dvd_trans (Nat.gcd_dvd_left _ _) (foldColsGcd_dvd f k c hlt)
    | inr heq =>
      subst heq
      exact Nat.gcd_dvd_right _ _

private theorem dvd_foldColsGcd (d : Nat) (f : Nat → Nat) :
    ∀ (k : Nat), (∀ c, c < k → d ∣ f c) → d ∣ foldColsGcd f k
  | 0, _ => Nat.dvd_zero d
  | k + 1, h =>
    Nat.dvd_gcd
      (dvd_foldColsGcd d f k (fun c hc => h c (Nat.lt_trans hc (Nat.lt_succ_self k))))
      (h k (Nat.lt_succ_self k))

private theorem foldTuplesGcd_dvd_of_suffix (r k : Nat) (M : Mat) :
    ∀ (m : Nat) (acc suf : List Nat),
      suf.length = m →
      (∀ c, c ∈ suf → c < k) →
      foldTuplesGcd r k M m acc ∣
        (minorDet r M (fun idx => nthNat (acc ++ suf) idx)).natAbs
  | 0, acc, suf, hlen, _ => by
    cases suf with
    | nil => simp [foldTuplesGcd]
    | cons _ _ => cases hlen
  | m + 1, acc, suf, hlen, hall => by
    cases suf with
    | nil => cases hlen
    | cons c cs =>
      simp only [foldTuplesGcd]
      have hc : c < k := hall c (List.Mem.head cs)
      have h1 : foldColsGcd (fun x => foldTuplesGcd r k M m (acc ++ [x])) k ∣
          foldTuplesGcd r k M m (acc ++ [c]) :=
        foldColsGcd_dvd _ k c hc
      have h2 := foldTuplesGcd_dvd_of_suffix r k M m (acc ++ [c]) cs
        (Nat.succ.inj hlen) (fun x hx => hall x (List.Mem.tail c hx))
      rw [List.append_assoc] at h2
      exact Nat.dvd_trans h1 h2

private theorem dvd_foldTuplesGcd_bounded (r k d : Nat) (M : Mat) :
    ∀ (m : Nat) (acc : List Nat),
      (∀ c, c ∈ acc → c < k) →
      m + acc.length = r →
      (∀ J : Nat → Nat, (∀ t, t < r → J t < k) → d ∣ (minorDet r M J).natAbs) →
      d ∣ foldTuplesGcd r k M m acc
  | 0, acc, hall, hsum, h => by
    simp only [foldTuplesGcd]
    apply h (fun idx => nthNat acc idx)
    intro t ht
    rw [Nat.zero_add] at hsum
    rw [← hsum] at ht
    clear h hsum
    induction acc generalizing t with
    | nil => cases ht
    | cons a as ihas =>
      cases t with
      | zero => exact hall a (List.Mem.head as)
      | succ t' =>
        exact ihas (fun c hc => hall c (List.Mem.tail a hc)) t' (Nat.lt_of_succ_lt_succ ht)
  | m + 1, acc, hall, hsum, h => by
    simp only [foldTuplesGcd]
    apply dvd_foldColsGcd
    intro c hc
    apply dvd_foldTuplesGcd_bounded r k d M m (acc ++ [c])
    · intro x hx
      rcases List.mem_append.mp hx with h1 | h2
      · exact hall x h1
      · simp at h2
        subst h2
        exact hc
    · rw [List.length_append, List.length_singleton]
      omega
    · exact h

private theorem latticeIndex_dvd_wedgeList (r k : Nat) (C : Mat)
    (js : List Nat) (hlen : js.length = r) (hall : ∀ c, c ∈ js → c < k) :
    Int.ofNat (foldTuplesGcd r k C r []) ∣ extTopCoeff r (wedgeList r C js) := by
  have hrevLen : js.reverse.length = r := by simp [hlen]
  have hrevAll : ∀ c, c ∈ js.reverse → c < k := by
    intro c hc
    exact hall c (List.mem_reverse.mp hc)
  have hdvdNat : foldTuplesGcd r k C r [] ∣
      (minorDet r C (fun idx => nthNat js.reverse idx)).natAbs := by
    simpa using foldTuplesGcd_dvd_of_suffix r k C r [] js.reverse hrevLen hrevAll
  have heq : minorDet r C (fun idx => nthNat js.reverse idx) = extTopCoeff r (wedgeList r C js) := by
    unfold minorDet
    rw [← hrevLen, wedgeCols_eq_wedgeList_rev, List.reverse_reverse]
  rw [heq] at hdvdNat
  exact Int.natAbs_dvd_natAbs.mp (by simpa using hdvdNat)

private theorem dvd_evalExt_of_homogDeg (r K : Nat) (C : Mat) :
    ∀ (k d : Nat) (js : List Nat) (z : Ext k),
      k ≤ K →
      js.length + d = r →
      (∀ c, c ∈ js → c < K) →
      extHomogDeg k d z →
      Int.ofNat (foldTuplesGcd r K C r []) ∣
        extTopCoeff r (extWedge r (wedgeList r C js) (evalExt r C k z))
  | k, 0, js, z, _, hsum, hall, hz => by
    rcases extHomogDeg_eq_embed0 k z hz with ⟨c0, rfl⟩
    rw [evalExt_embed0, extWedge_embed0_right, extTopCoeff_scale]
    rw [Nat.add_zero] at hsum
    rw [Int.mul_comm]
    exact Int.dvd_mul_of_dvd_left (latticeIndex_dvd_wedgeList r K C js hsum hall)
  | 0, _ + 1, _, z, _, _, _, hz => by
    have hz0 : z = extZero 0 := hz
    rw [hz0, evalExt_zero, extWedge_zero_right, extTopCoeff_zero]
    exact Int.dvd_zero _
  | k' + 1, d' + 1, js, (a, b), hk, hsum, hall, ⟨ha, hb⟩ => by
    simp only [evalExt]
    rw [extWedge_add_right, extTopCoeff_add]
    apply Int.dvd_add
    · exact dvd_evalExt_of_homogDeg r K C k' (d' + 1) js a
        (Nat.le_of_succ_le hk) hsum hall ha
    · rw [← extWedge_assoc, wedgeList_append_singleton]
      apply dvd_evalExt_of_homogDeg r K C k' d' (js ++ [k']) b
        (Nat.le_of_succ_le hk)
      · rw [List.length_append, List.length_singleton, Nat.add_assoc, Nat.add_comm 1 d']
        exact hsum
      · intro c hc
        rcases List.mem_append.mp hc with h1 | h2
        · exact hall c h1
        · simp at h2
          subst h2
          exact hk
      · exact hb

private theorem latticeIndex_dvd_matMul_right (r k : Nat) (C V : Mat) (J0 : Nat → Nat) :
    Int.ofNat (foldTuplesGcd r k C r []) ∣ minorDet r (matMul C k V) J0 := by
  unfold minorDet
  rw [← evalExt_wedgeCols]
  have h1 : evalExt r C k (wedgeCols k V r J0) =
      extWedge r (wedgeList r C []) (evalExt r C k (wedgeCols k V r J0)) := by
    simp only [wedgeList, extWedge_embed0_left]
    have hid : ∀ m (z : Ext m), extScale m 1 z = z := by
      intro m
      induction m with
      | zero => intro z; exact Int.one_mul z
      | succ m' ihm => intro (z1, z2); exact Prod.ext (ihm z1) (ihm z2)
    exact (hid r _).symm
  rw [h1]
  exact dvd_evalExt_of_homogDeg r k C k r [] (wedgeCols k V r J0)
    (Nat.le_refl k) (Nat.zero_add r) (fun _ h => by cases h)
    (extHomogDeg_wedgeCols k V r J0)

-- ============================================================================
-- Weighted Cauchy–Schwarz & Reverse Cauchy–Schwarz Helper Lemmas (`QuotientBridge.B4`)
-- ============================================================================

private theorem sq_nonneg_int (a : Int) : 0 ≤ a * a := by
  by_cases h : 0 ≤ a
  · exact Int.mul_nonneg h h
  · have hneg : 0 ≤ -a := by omega
    have hmul : (-a) * (-a) = a * a := by rw [Int.neg_mul_neg]
    rw [← hmul]
    exact Int.mul_nonneg hneg hneg

private theorem lagrange_step_nonneg {A B C e u v : Int}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (he : 0 ≤ e) (hAB : C * C ≤ A * B) :
    (C + e * (u * v)) * (C + e * (u * v)) ≤ (A + e * (u * u)) * (B + e * (v * v)) := by
  have hQuad : 0 ≤ A * (v * v) - 2 * C * (u * v) + B * (u * u) := by
    by_cases hA0 : A = 0
    · subst hA0
      have hC2 : C * C ≤ 0 := by simpa using hAB
      have hC0 : C = 0 := by
        by_cases hcp : 0 < C
        · have : 0 < C * C := Int.mul_pos hcp hcp
          omega
        · by_cases hcn : C < 0
          · have : 0 < (-C) * (-C) := Int.mul_pos (by omega) (by omega)
            rw [Int.neg_mul_neg] at this
            omega
          · omega
      subst hC0
      simpa using Int.mul_nonneg hB (sq_nonneg_int u)
    · have hApos : 0 < A := by omega
      have hScaled : 0 ≤ A * (A * (v * v) - 2 * C * (u * v) + B * (u * u)) := by
        have hId : A * (A * (v * v) - 2 * C * (u * v) + B * (u * u)) =
            (A * v - C * u) * (A * v - C * u) + (A * B - C * C) * (u * u) := by
          have hSub2 : 2 * C * (u * v) = C * (u * v) + C * (u * v) := by
            rw [Int.two_mul, Int.add_mul]
          rw [hSub2]
          simp only [Int.sub_eq_add_neg, Int.add_mul, Int.mul_add,
            Int.neg_add, Int.neg_mul, Int.mul_neg, Int.neg_neg,
            Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
          omega
        rw [hId]
        exact Int.add_nonneg (sq_nonneg_int _)
          (Int.mul_nonneg (by omega) (sq_nonneg_int u))
      by_cases hneg : A * (v * v) - 2 * C * (u * v) + B * (u * u) < 0
      · have : A * (A * (v * v) - 2 * C * (u * v) + B * (u * u)) < 0 :=
          Int.mul_neg_of_pos_of_neg hApos hneg
        omega
      · omega
  have hDiff : (A + e * (u * u)) * (B + e * (v * v)) - (C + e * (u * v)) * (C + e * (u * v)) =
      (A * B - C * C) + e * (A * (v * v) - 2 * C * (u * v) + B * (u * u)) := by
    have h (e1 u1 v1 : Int) : (e1 * (u1 * u1)) * (e1 * (v1 * v1)) = (e1 * (u1 * v1)) * (e1 * (u1 * v1)) := by
      simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    simp only [Int.two_mul, Int.add_mul, Int.mul_add, Int.sub_eq_add_neg, Int.neg_add,
      Int.mul_neg, Int.neg_mul, Int.neg_neg]
    rw [h e u v]
    simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    omega
  have hPos : 0 ≤ (A * B - C * C) + e * (A * (v * v) - 2 * C * (u * v) + B * (u * u)) :=
    Int.add_nonneg (by omega) (Int.mul_nonneg he hQuad)
  omega

private def tailSum (n : Nat) (e : Nat → Int) (u v : Vec) : Int :=
  sumRange n (fun k => e (k + 1) * (u (k + 1) * v (k + 1)))

private theorem tailSum_nonneg_And_cs (n : Nat) (e : Nat → Int)
    (he : ∀ i, i < n + 1 → 0 ≤ e i) (u v : Vec) :
    0 ≤ tailSum n e u u ∧
    0 ≤ tailSum n e v v ∧
    tailSum n e u v * tailSum n e u v ≤ tailSum n e u u * tailSum n e v v := by
  induction n with
  | zero =>
    unfold tailSum sumRange
    exact ⟨by omega, by omega, by omega⟩
  | succ m ih =>
    have ihm := ih (fun i hi => he i (Nat.lt_trans hi (Nat.lt_succ_self (m + 1))))
    rcases ihm with ⟨hA, hB, hAB⟩
    have hem : 0 ≤ e (m + 1) := he (m + 1) (Nat.lt_succ_self (m + 1))
    unfold tailSum
    simp only [sumRange]
    change 0 ≤ tailSum m e u u + e (m + 1) * (u (m + 1) * u (m + 1)) ∧
      0 ≤ tailSum m e v v + e (m + 1) * (v (m + 1) * v (m + 1)) ∧ _
    refine ⟨Int.add_nonneg hA (Int.mul_nonneg hem (sq_nonneg_int _)),
      Int.add_nonneg hB (Int.mul_nonneg hem (sq_nonneg_int _)), ?_⟩
    exact lagrange_step_nonneg hA hB hem hAB

private theorem diagLorentzian_reverse_cs (n : Nat) (d0 : Int) (e : Nat → Int)
    (hd0 : 0 < d0) (he : ∀ i, i < n + 1 → 0 ≤ e i) (u v : Vec)
    (hu : 0 ≤ d0 * (u 0 * u 0) - tailSum n e u u) :
    (d0 * (u 0 * u 0) - tailSum n e u u) * (d0 * (v 0 * v 0) - tailSum n e v v) ≤
      (d0 * (u 0 * v 0) - tailSum n e u v) * (d0 * (u 0 * v 0) - tailSum n e u v) := by
  let buu := d0 * (u 0 * u 0) - tailSum n e u u
  let bvv := d0 * (v 0 * v 0) - tailSum n e v v
  let buv := d0 * (u 0 * v 0) - tailSum n e u v
  change buu * bvv ≤ buv * buv
  by_cases hbuu0 : buu = 0
  · rw [hbuu0, Int.zero_mul]
    exact sq_nonneg_int buv
  · have hbuu_pos : 0 < buu := by omega
    let w : Vec := fun i => buu * v i - buv * u i
    have hSuu : 0 ≤ tailSum n e u u := (tailSum_nonneg_And_cs n e he u v).1
    have hSww : 0 ≤ tailSum n e w w := (tailSum_nonneg_And_cs n e he u w).2.1
    have hCSuw : tailSum n e u w * tailSum n e u w ≤ tailSum n e u u * tailSum n e w w :=
      (tailSum_nonneg_And_cs n e he u w).2.2
    have hTailLin : tailSum n e u w = buu * tailSum n e u v - buv * tailSum n e u u := by
      unfold tailSum
      have hsub : ∀ a b : Int, a - b = a + (-1) * b := fun _ _ => by omega
      rw [hsub, ← sumRange_scale_left, ← sumRange_scale_left, ← sumRange_scale_left, ← sumRange_add]
      apply sumRange_congr
      intro k _
      simp only [w, Int.sub_eq_add_neg, Int.mul_add, Int.add_mul, Int.mul_neg, Int.neg_mul,
        Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
      omega
    have hTailWW : tailSum n e w w =
        buu * buu * tailSum n e v v - 2 * buu * buv * tailSum n e u v + buv * buv * tailSum n e u u := by
      unfold tailSum
      have h1 : ∀ a b c : Int, a - b + c = a + ((-1) * b + c) := fun _ _ _ => by omega
      rw [h1, ← sumRange_scale_left, ← sumRange_scale_left, ← sumRange_scale_left,
        ← sumRange_scale_left, ← sumRange_add, ← sumRange_add]
      apply sumRange_congr
      intro k _
      simp only [w, Int.two_mul, Int.sub_eq_add_neg, Int.mul_add, Int.add_mul,
        Int.neg_add, Int.mul_neg, Int.neg_mul, Int.neg_neg,
        Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
      omega
    have hOrth : d0 * (u 0 * w 0) = tailSum n e u w := by
      rw [hTailLin]
      simp only [w, buu, buv, Int.two_mul, Int.sub_eq_add_neg, Int.mul_add, Int.add_mul,
        Int.neg_add, Int.mul_neg, Int.neg_mul, Int.neg_neg,
        Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
      omega
    have hdu0_pos : 0 < d0 * (u 0 * u 0) := by omega
    have hSuu_le : tailSum n e u u ≤ d0 * (u 0 * u 0) := by omega
    have hSqBound : (d0 * (u 0 * u 0)) * (d0 * (w 0 * w 0)) ≤
        (d0 * (u 0 * u 0)) * tailSum n e w w := by
      have hL : (d0 * (u 0 * u 0)) * (d0 * (w 0 * w 0)) =
          (d0 * (u 0 * w 0)) * (d0 * (u 0 * w 0)) := by
        simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
      rw [hL, hOrth]
      exact Int.le_trans hCSuw (Int.mul_le_mul_of_nonneg_right hSuu_le hSww)
    have hBww_nonpos : d0 * (w 0 * w 0) - tailSum n e w w ≤ 0 := by
      by_cases hgt : tailSum n e w w < d0 * (w 0 * w 0)
      · have : (d0 * (u 0 * u 0)) * tailSum n e w w < (d0 * (u 0 * u 0)) * (d0 * (w 0 * w 0)) :=
          Int.mul_lt_mul_of_pos_left hgt hdu0_pos
        omega
      · omega
    have hBww_id : d0 * (w 0 * w 0) - tailSum n e w w =
        buu * (buu * bvv - buv * buv) := by
      rw [hTailWW]
      simp only [w, buu, bvv, buv, Int.two_mul, Int.sub_eq_add_neg, Int.mul_add, Int.add_mul,
        Int.neg_add, Int.mul_neg, Int.neg_mul, Int.neg_neg,
        Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
      omega
    rw [hBww_id] at hBww_nonpos
    by_cases hbad : buv * buv < buu * bvv
    · have : 0 < buu * (buu * bvv - buv * buv) := Int.mul_pos hbuu_pos (by omega)
      omega
    · omega

-- Explicit Smith certificates for concrete dim-4, dim-6, dim-8 families:
private def mkScalarSmith2 (L : WeilLattice) (m : Nat) (hm : 1 ≤ m) :
    FullRankSmithCert ({ cols := 2, mat := mat2 (Int.ofNat m) 0 0 (Int.ofNat m) } : CorrespondenceMatrix L) →
      True := fun _ => trivial

private def prove2x2MatEq (A B : Mat)
    (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1)
    (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) :
    MatEqOn 2 2 A B := by
  intro i j hi hj
  cases i with
  | zero =>
    cases j with
    | zero => exact h00
    | succ j' =>
      cases j' with
      | zero => exact h01
      | succ _ => omega
  | succ i' =>
    cases i' with
    | zero =>
      cases j with
      | zero => exact h10
      | succ j' =>
        cases j' with
        | zero => exact h11
        | succ _ => omega
    | succ _ => omega

private def prove2x4MatEq (A B : Mat)
    (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1) (h02 : A 0 2 = B 0 2) (h03 : A 0 3 = B 0 3)
    (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) (h12 : A 1 2 = B 1 2) (h13 : A 1 3 = B 1 3) :
    MatEqOn 2 4 A B := by
  intro i j hi hj
  cases i with
  | zero =>
    cases j with
    | zero => exact h00
    | succ j1 =>
      cases j1 with
      | zero => exact h01
      | succ j2 =>
        cases j2 with
        | zero => exact h02
        | succ j3 =>
          cases j3 with
          | zero => exact h03
          | succ _ => omega
  | succ i1 =>
    cases i1 with
    | zero =>
      cases j with
      | zero => exact h10
      | succ j1 =>
        cases j1 with
        | zero => exact h11
        | succ j2 =>
          cases j2 with
          | zero => exact h12
          | succ j3 =>
            cases j3 with
            | zero => exact h13
            | succ _ => omega
    | succ _ => omega

private def allRange (p : Nat → Bool) : Nat → Bool
  | 0 => true
  | n + 1 => allRange p n && p n

private theorem allRange_sound (p : Nat → Bool) :
    ∀ (n : Nat), allRange p n = true → ∀ i, i < n → p i = true
  | 0, _, _, hi => by cases hi
  | n + 1, h, i, hi => by
    simp only [allRange, Bool.and_eq_true] at h
    cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with
    | inl hlt => exact allRange_sound p n h.1 i hlt
    | inr heq => subst heq; exact h.2

private def checkMatEq (rows cols : Nat) (A B : Mat) : Bool :=
  allRange (fun i => allRange (fun j => decide (A i j = B i j)) cols) rows

private theorem matEqOn_of_checkMatEq {rows cols : Nat} {A B : Mat}
    (h : checkMatEq rows cols A B = true) : MatEqOn rows cols A B := by
  intro i j hi hj
  have hiB := allRange_sound _ rows h i hi
  have hjB := allRange_sound _ cols hiB j hj
  exact of_decide_eq_true hjB

private theorem lt2_cases {i : Nat} (hi : i < 2) : i = 0 ∨ i = 1 := by
  cases i with
  | zero => exact Or.inl rfl
  | succ i' =>
    cases i' with
    | zero => exact Or.inr rfl
    | succ _ => omega

private def eyeUnimodular (n : Nat) : IsUnimodular n eyeMat eyeMat :=
  ⟨matMul_eye_left n n eyeMat, matMul_eye_left n n eyeMat⟩

private def prove4x4Eq (A B : Mat)
    (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1) (h02 : A 0 2 = B 0 2) (h03 : A 0 3 = B 0 3)
    (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) (h12 : A 1 2 = B 1 2) (h13 : A 1 3 = B 1 3)
    (h20 : A 2 0 = B 2 0) (h21 : A 2 1 = B 2 1) (h22 : A 2 2 = B 2 2) (h23 : A 2 3 = B 2 3)
    (h30 : A 3 0 = B 3 0) (h31 : A 3 1 = B 3 1) (h32 : A 3 2 = B 3 2) (h33 : A 3 3 = B 3 3) :
    MatEqOn 4 4 A B := by
  intro i j hi hj
  cases i with
  | zero =>
    cases j with
    | zero => exact h00
    | succ j1 => cases j1 with
      | zero => exact h01
      | succ j2 => cases j2 with
        | zero => exact h02
        | succ j3 => cases j3 with | zero => exact h03 | succ _ => omega
  | succ i1 => cases i1 with
    | zero =>
      cases j with
      | zero => exact h10
      | succ j1 => cases j1 with
        | zero => exact h11
        | succ j2 => cases j2 with
          | zero => exact h12
          | succ j3 => cases j3 with | zero => exact h13 | succ _ => omega
    | succ i2 => cases i2 with
      | zero =>
        cases j with
        | zero => exact h20
        | succ j1 => cases j1 with
          | zero => exact h21
          | succ j2 => cases j2 with
            | zero => exact h22
            | succ j3 => cases j3 with | zero => exact h23 | succ _ => omega
      | succ i3 => cases i3 with
        | zero =>
          cases j with
          | zero => exact h30
          | succ j1 => cases j1 with
            | zero => exact h31
            | succ j2 => cases j2 with
              | zero => exact h32
              | succ j3 => cases j3 with | zero => exact h33 | succ _ => omega
        | succ _ => omega

private def jordanShearSmithCert {L : WeilLattice} (hL : L.rank = 2) (m : Nat) (hm : 1 ≤ m) :
    FullRankSmithCert ({ cols := 2, mat := mat2 (Int.ofNat m) 1 0 (Int.ofNat m) } : CorrespondenceMatrix L) :=
  let mp : Int := Int.ofNat m
  let uMat : Mat := mat2 1 0 mp (-1)
  let vMat : Mat := mat2 0 1 1 (-mp)
  let vInv : Mat := mat2 mp 1 1 0
  { U := uMat
  , Uinv := uMat
  , V := vMat
  , Vinv := vInv
  , factors := fun i => if i = 0 then 1 else m * m
  , h_rank_le_cols := by dsimp only; rw [hL]; exact Nat.le_refl 2
  , h_U_unimod := by
      rw [hL]
      have hU : MatEqOn 2 2 (matMul uMat 2 uMat) eyeMat :=
        prove2x2MatEq _ _
          (by simp [uMat, mp, matMul, sumRange, mat2, eyeMat])
          (by simp [uMat, mp, matMul, sumRange, mat2, eyeMat])
          (by simp [uMat, mp, matMul, sumRange, mat2, eyeMat]; omega)
          (by simp [uMat, mp, matMul, sumRange, mat2, eyeMat])
      exact ⟨hU, hU⟩
  , h_V_unimod := by
      constructor
      · exact prove2x2MatEq _ _
          (by simp [vMat, vInv, mp, matMul, sumRange, mat2, eyeMat])
          (by simp [vMat, vInv, mp, matMul, sumRange, mat2, eyeMat])
          (by simp [vMat, vInv, mp, matMul, sumRange, mat2, eyeMat]; omega)
          (by simp [vMat, vInv, mp, matMul, sumRange, mat2, eyeMat])
      · exact prove2x2MatEq _ _
          (by simp [vMat, vInv, mp, matMul, sumRange, mat2, eyeMat])
          (by simp [vMat, vInv, mp, matMul, sumRange, mat2, eyeMat]; omega)
          (by simp [vMat, vInv, mp, matMul, sumRange, mat2, eyeMat])
          (by simp [vMat, vInv, mp, matMul, sumRange, mat2, eyeMat])
  , h_factors_pos := by
      intro i hi
      rw [hL] at hi
      by_cases h0 : i = 0
      · simp [h0]
      · simp [h0]
        exact Nat.mul_le_mul hm hm
  , h_factors_chain := by
      intro i hi
      rw [hL] at hi
      have h0 : i = 0 := by omega
      subst h0
      simp
  , h_smith_eq := by
      rw [hL]
      exact prove2x2MatEq _ _
        (by simp [uMat, vMat, mp, matMul, sumRange, mat2, diagMat])
        (by simp [uMat, vMat, mp, matMul, sumRange, mat2, diagMat]; omega)
        (by simp [uMat, vMat, mp, matMul, sumRange, mat2, diagMat]; omega)
        (by
          simp [uMat, vMat, mp, matMul, sumRange, mat2, diagMat, Int.ofNat_eq_natCast, Int.natCast_mul]
          have hz : (m : Int) + -(m : Int) = 0 := by omega
          rw [hz, Int.zero_mul, Int.add_zero]) }

private def scalar2SmithCert {L : WeilLattice} (hL : L.rank = 2) (m : Nat) (hm : 1 ≤ m) :
    FullRankSmithCert ({ cols := 2, mat := mat2 (Int.ofNat m) 0 0 (Int.ofNat m) } : CorrespondenceMatrix L) :=
  { U := eyeMat
  , Uinv := eyeMat
  , V := eyeMat
  , Vinv := eyeMat
  , factors := fun _ => m
  , h_rank_le_cols := by dsimp only; rw [hL]; exact Nat.le_refl 2
  , h_U_unimod := by rw [hL]; exact eyeUnimodular 2
  , h_V_unimod := eyeUnimodular 2
  , h_factors_pos := fun _ _ => hm
  , h_factors_chain := fun _ _ => Nat.dvd_refl m
  , h_smith_eq := by
      rw [hL]
      exact prove2x2MatEq _ _
        (by simp [matMul, sumRange, mat2, eyeMat, diagMat])
        (by simp [matMul, sumRange, mat2, eyeMat, diagMat])
        (by simp [matMul, sumRange, mat2, eyeMat, diagMat])
        (by simp [matMul, sumRange, mat2, eyeMat, diagMat]) }

/-- General concatenated coprime `2 × 4` Smith certificate for
`[mat2 a 1 0 a | mat2 b 0 0 b]` whenever `u * a + v * b = 1`!
Let `V_top` have columns `0, 1` realizing `(1, 0)` and `(0, 1)`:
- Column `c_B1`: `(u, 0, v, 0)` -> `C * c_B1 = (u*a + v*b, 0) = (1, 0)`!
- Column `c_B2`: `(0, u, -u, v)` -> `C * c_B2 = (u*1 - u*b?, u*a + v*b) = (u - u*b, 1)`!
  Then subtract `(u - u*b) * c_B1` from `c_B2` -> `(0, 1)`!
Even simpler: build `V ∈ GL_4(Z)` as an explicit `4 × 4` unitriangular/Bézout product with `V * Vinv = I_4`! -/
private def mat4FromRows (r0 r1 r2 r3 : Nat → Int) : Mat :=
  fun i j =>
    if i = 0 then r0 j
    else if i = 1 then r1 j
    else if i = 2 then r2 j
    else if i = 3 then r3 j
    else 0

private def row4 (x0 x1 x2 x3 : Int) : Nat → Int :=
  fun j =>
    if j = 0 then x0
    else if j = 1 then x1
    else if j = 2 then x2
    else if j = 3 then x3
    else 0

/-- Given `a * u + b * v = 1`, the block matrix
`B_uv = [[u, 0, -b, 0], [0, u, 0, -b], [v, 0, a, 0], [0, v, 0, a]]`
has two-sided inverse
`B_inv = [[a, 0, b, 0], [0, a, 0, b], [-v, 0, u, 0], [0, -v, 0, u]]`!
And `[ [[a, 1], [0, a]] | [[b, 0], [0, b]] ] * B_uv`
`= [[a*u + b*v, u, -a*b + b*a, -b], [0, a*u + b*v, 0, -a*b + b*a]]`
`= [[1, u, 0, -b], [0, 1, 0, 0]]`!!
Right-multiplying by the `4 × 4` upper-unitriangular matrix
`T = [[1, -u, 0, b], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]]`
(with inverse `Tinv = [[1, u, 0, -b], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]]`)
yields `[[1, 0, 0, 0], [0, 1, 0, 0]] = diagMat (1, 1)`!! -/
private def coprimeVDirect (a b u v : Int) : Mat :=
  mat4FromRows
    (row4 u (-(u * u)) (-b) (u * b))
    (row4 0 u 0 (-b))
    (row4 v (-(v * u)) a (v * b))
    (row4 0 v 0 a)

private def coprimeVInvDirect (a b u v : Int) : Mat :=
  mat4FromRows
    (row4 a 1 b 0)
    (row4 0 a 0 b)
    (row4 (-v) 0 u 0)
    (row4 0 (-v) 0 u)

private def coprimeConcat2x4SmithCert {L : WeilLattice} (hL : L.rank = 2)
    (a b u v : Int)
    (hV1 : MatEqOn 4 4 (matMul (coprimeVDirect a b u v) 4 (coprimeVInvDirect a b u v)) eyeMat)
    (hV2 : MatEqOn 4 4 (matMul (coprimeVInvDirect a b u v) 4 (coprimeVDirect a b u v)) eyeMat)
    (hS : MatEqOn 2 4
      (matMul (concatMat 2 (mat2 a 1 0 a) (mat2 b 0 0 b)) 4 (coprimeVDirect a b u v))
      (diagMat (fun _ => Int.ofNat 1))) :
    FullRankSmithCert
      (concatCorr
        ({ cols := 2, mat := mat2 a 1 0 a } : CorrespondenceMatrix L)
        ({ cols := 2, mat := mat2 b 0 0 b } : CorrespondenceMatrix L)) :=
  { U := eyeMat
  , Uinv := eyeMat
  , V := coprimeVDirect a b u v
  , Vinv := coprimeVInvDirect a b u v
  , factors := fun _ => 1
  , h_rank_le_cols := by dsimp only [concatCorr]; rw [hL]; exact Nat.le_add_right 2 2
  , h_U_unimod := by rw [hL]; exact eyeUnimodular 2
  , h_V_unimod := ⟨hV1, hV2⟩
  , h_factors_pos := fun _ _ => Nat.le_refl 1
  , h_factors_chain := fun _ _ => Nat.dvd_refl 1
  , h_smith_eq := by
      rw [hL]
      intro i j hi hj
      have hL1 := matMul_congr 2 4 4
        (matMul_eye_left 2 4 (concatMat 2 (mat2 a 1 0 a) (mat2 b 0 0 b)))
        (fun _ _ _ _ => rfl : MatEqOn 4 4 (coprimeVDirect a b u v) (coprimeVDirect a b u v))
        i j hi hj
      exact Eq.trans hL1 (hS i j hi hj) }

private def mkParametricPrimitiveCert (ambientDim normDiag : Nat)
    (hAmb : 4 ≤ ambientDim) (hPos : 1 ≤ normDiag) :
    PrimitiveBasisCert (mkParametricWeilPlane ambientDim normDiag 0 2) := by
  let R : Mat := fun r i =>
    if r = 0 ∧ i = 0 then 1
    else if r = 1 ∧ i = 2 then 1
    else 0
  refine
    { retraction := R
    , h_left_inv := ?_
    , h_bidegree_zero := fun _ _ _ _ => rfl
    , h_polarization_pos := ?_ }
  · apply prove2x2MatEq
    · have h0 : sumRange ambientDim (fun k => R 0 k * (mkParametricWeilPlane ambientDim normDiag 0 2).basis k 0) =
          sumRange ambientDim (fun k => (if 0 = k then (1 : Int) else 0) *
            (mkParametricWeilPlane ambientDim normDiag 0 2).basis k 0) := by
        apply sumRange_congr
        intro k _
        by_cases hk : k = 0
        · subst hk; rfl
        · have hk' : 0 ≠ k := fun h => hk h.symm
          simp [R, hk, hk']
      change sumRange ambientDim _ = 1
      rw [h0, sumRange_delta_left ambientDim 0 (by omega)]
      rfl
    · have h01 : sumRange ambientDim (fun k => R 0 k * (mkParametricWeilPlane ambientDim normDiag 0 2).basis k 1) =
          sumRange ambientDim (fun _ => 0) := by
        apply sumRange_congr
        intro k _
        by_cases hk : k = 0
        · subst hk; rfl
        · simp [R, hk]
      change sumRange ambientDim _ = 0
      rw [h01, sumRange_zero]
    · have h10 : sumRange ambientDim (fun k => R 1 k * (mkParametricWeilPlane ambientDim normDiag 0 2).basis k 0) =
          sumRange ambientDim (fun _ => 0) := by
        apply sumRange_congr
        intro k _
        by_cases hk : k = 2
        · subst hk; rfl
        · simp [R, hk]
      change sumRange ambientDim _ = 0
      rw [h10, sumRange_zero]
    · have h11 : sumRange ambientDim (fun k => R 1 k * (mkParametricWeilPlane ambientDim normDiag 0 2).basis k 1) =
          sumRange ambientDim (fun k => (if 2 = k then (1 : Int) else 0) *
            (mkParametricWeilPlane ambientDim normDiag 0 2).basis k 1) := by
        apply sumRange_congr
        intro k _
        by_cases hk : k = 2
        · subst hk; rfl
        · have hk' : 2 ≠ k := fun h => hk h.symm
          simp [R, hk, hk']
      change sumRange ambientDim _ = 1
      rw [h11, sumRange_delta_left ambientDim 2 (by omega)]
      rfl
  · intro j hj
    cases j with
    | zero => simp [mkParametricWeilPlane, mat2]; omega
    | succ j' =>
      cases j' with
      | zero => simp [mkParametricWeilPlane, mat2]; omega
      | succ _ => simp [mkParametricWeilPlane] at hj; omega

-- ============================================================================
-- PART V: Exported Theorems (14 Choice-Free Pure-`Init` Theorems)
-- ============================================================================

theorem primitive_basis_saturation_of_left_retraction
    (L : WeilLattice) (cert : PrimitiveBasisCert L) :
    AmbientSaturated L.ambientDim L.rank L.basis ∧
    (∀ α β : Vec,
      VecEqOn L.ambientDim (matVec L.rank L.basis α) (matVec L.rank L.basis β) →
      VecEqOn L.rank α β) := by
  have hRetract : ∀ γ : Vec, VecEqOn L.rank (matVec L.ambientDim cert.retraction (matVec L.rank L.basis γ)) γ := by
    intro γ j hj
    rw [matVec_matMul]
    have hEq : matVec L.rank (matMul cert.retraction L.ambientDim L.basis) γ j =
        matVec L.rank eyeMat γ j := by
      unfold matVec
      apply sumRange_congr
      intro k hk
      rw [cert.h_left_inv j k hj hk]
    rw [hEq]
    exact matVec_eye L.rank γ j hj
  constructor
  · intro m v α hm hmv
    let β : Vec := matVec L.ambientDim cert.retraction v
    refine ⟨β, ?_⟩
    have hmβ : VecEqOn L.rank (fun j => m * β j) α := by
      intro j hj
      calc
        m * β j = m * sumRange L.ambientDim (fun i => cert.retraction j i * v i) := rfl
        _ = sumRange L.ambientDim (fun i => cert.retraction j i * (m * v i)) := by
          rw [← sumRange_scale_left]
          apply sumRange_congr
          intro i _; rw [Int.mul_left_comm]
        _ = sumRange L.ambientDim (fun i => cert.retraction j i * matVec L.rank L.basis α i) := by
          apply sumRange_congr
          intro i hi
          rw [hmv i hi]
        _ = α j := hRetract α j hj
    intro i hi
    have hmulEq : m * v i = m * matVec L.rank L.basis β i := by
      rw [hmv i hi]
      unfold matVec
      rw [← sumRange_scale_left]
      apply sumRange_congr
      intro j hj
      rw [← hmβ j hj, Int.mul_left_comm]
    have hdiff : m * (v i - matVec L.rank L.basis β i) = 0 := by
      rw [Int.mul_sub, hmulEq, Int.sub_self]
    rcases Int.mul_eq_zero.mp hdiff with hm0 | hv0
    · exact False.elim (hm hm0)
    · omega
  · intro α β hEq j hj
    calc
      α j = matVec L.ambientDim cert.retraction (matVec L.rank L.basis α) j := (hRetract α j hj).symm
      _ = matVec L.ambientDim cert.retraction (matVec L.rank L.basis β) j := by
        change sumRange L.ambientDim (fun i => cert.retraction j i * matVec L.rank L.basis α i) =
          sumRange L.ambientDim (fun i => cert.retraction j i * matVec L.rank L.basis β i)
        apply sumRange_congr
        intro i hi
        rw [hEq i hi]
      _ = β j := hRetract β j hj

theorem deligne_bidegree_derivation_vanishing_and_polarization_positivity :
    (∀ p q r : Nat, q + r = 2 * p → (deligneDerivEigenImag q r = 0 ↔ q = p ∧ r = p)) ∧
    (multIcEigenComplex 3 3 = (1, 0) ∧ multIcEigenComplex 5 1 = (1, 0) ∧
      deligneDerivEigenImag 3 3 = 0 ∧ deligneDerivEigenImag 5 1 = 4) ∧
    (∀ {L : WeilLattice} (_cert : PrimitiveBasisCert L) (j : Nat),
      j < L.rank → 0 < L.gram j j) := by
  refine ⟨?_, ?_, ?_⟩
  · intro p q r hsum
    have h2p : 2 * p = p + p := Nat.two_mul p
    constructor
    · intro h0
      unfold deligneDerivEigenImag at h0
      simp only [Int.ofNat_eq_natCast] at h0
      have hqr : q = r := by omega
      subst hqr
      rw [h2p] at hsum
      have hqp : q = p := nat_double_inj hsum
      exact ⟨hqp, hqp⟩
    · rintro ⟨rfl, rfl⟩
      unfold deligneDerivEigenImag
      exact Int.sub_self _
  · exact ⟨rfl, rfl, rfl, rfl⟩
  · intro L cert j hj
    exact cert.h_polarization_pos j hj

theorem anti_cm_divisor_cup_orthogonality_to_weil
    (p : Nat) (hp : 1 ≤ p) (pairB : Vec → Vec → Int) (derivJ : Vec → Vec)
    (h_bilin_left : ∀ c : Int, ∀ u v : Vec, pairB (fun i => c * u i) v = c * pairB u v)
    (h_bilin_right : ∀ c : Int, ∀ u v : Vec, pairB u (fun i => c * v i) = c * pairB u v)
    (h_skew : ∀ u v : Vec, pairB (derivJ u) v = - pairB u (derivJ v))
    (u w : Vec)
    (hu_cm_inv : ∀ i, derivJ u i = 0)
    (hw_weil : derivJ (derivJ w) = fun i => - ((2 * Int.ofNat p) * (2 * Int.ofNat p)) * w i) :
    pairB u w = 0 := by
  have hdu : derivJ u = fun i => (0 : Int) * u i := by
    funext i
    rw [hu_cm_inv i, Int.zero_mul]
  have hstep1 : pairB (derivJ u) (derivJ w) = 0 := by
    rw [hdu, h_bilin_left 0 u (derivJ w), Int.zero_mul]
  have hstep2 : pairB u (derivJ (derivJ w)) = 0 := by
    have hs := h_skew u (derivJ w)
    rw [hstep1] at hs
    omega
  rw [hw_weil, h_bilin_right] at hstep2
  have hlam_ne : - ((2 * Int.ofNat p) * (2 * Int.ofNat p)) ≠ 0 := by
    simp only [Int.ofNat_eq_natCast]
    have h2p : (0 : Int) < 2 * (p : Int) := by omega
    have hsq : (0 : Int) < (2 * (p : Int)) * (2 * (p : Int)) := Int.mul_pos h2p h2p
    omega
  rcases Int.mul_eq_zero.mp hstep2 with hbad | hok
  · exact False.elim (hlam_ne hbad)
  · exact hok

theorem certified_index (L : WeilLattice) (C : CorrespondenceMatrix L)
    (s : FullRankSmithCert C) :
    latticeIndex C = diagonalProduct s := by
  let r := L.rank
  let k := C.cols
  let D : Mat := diagMat (fun i => Int.ofNat (s.factors i))
  -- Step 1: On `r × k`, `C.mat * V = Uinv * D`
  have hCV : MatEqOn r k (matMul C.mat k s.V) (matMul s.Uinv r D) := by
    intro i j hi hj
    have h1 : matMul s.Uinv r (matMul (matMul s.U r C.mat) k s.V) i j =
        matMul s.Uinv r D i j :=
      matMul_congr r r k (fun _ _ _ _ => rfl) s.h_smith_eq i j hi hj
    rw [← h1, ← matMul_assoc]
    have hAssocL : MatEqOn r r (matMul s.Uinv r (matMul s.U r C.mat))
        (matMul (matMul s.Uinv r s.U) r C.mat) :=
      fun _ _ _ _ => (matMul_assoc s.Uinv r s.U r C.mat _ _).symm
    have hAssocFull : MatEqOn r k (matMul (matMul s.Uinv r (matMul s.U r C.mat)) k s.V)
        (matMul (matMul (matMul s.Uinv r s.U) r C.mat) k s.V) :=
      matMul_congr r k k
        (fun a b ha _ => (matMul_assoc s.Uinv r s.U r C.mat a b).symm)
        (fun _ _ _ _ => rfl)
    rw [hAssocFull i j hi hj]
    have hUU : MatEqOn r k (matMul (matMul s.Uinv r s.U) r C.mat) C.mat := by
      intro a b ha hb
      exact Eq.trans (matMul_congr r r k s.h_U_unimod.2 (fun _ _ _ _ => rfl) a b ha hb)
        (matMul_eye_left r k C.mat a b ha hb)
    exact (matMul_congr r k k hUU (fun _ _ _ _ => rfl) i j hi hj).symm
  -- Step 2: On `r × k`, `C.mat = Uinv * (D_r * Vinv)` (all inner dimensions `r`)
  have hC_fact : MatEqOn r k C.mat (matMul s.Uinv r (matMul D r s.Vinv)) := by
    intro i j hi hj
    have hRight : matMul (matMul C.mat k s.V) k s.Vinv i j =
        matMul (matMul s.Uinv r D) k s.Vinv i j :=
      matMul_congr r k k hCV (fun _ _ _ _ => rfl) i j hi hj
    have hCVV : matMul (matMul C.mat k s.V) k s.Vinv i j = C.mat i j := by
      rw [matMul_assoc]
      exact Eq.trans (matMul_congr r k k (fun _ _ _ _ => rfl) s.h_V_unimod.1 i j hi hj)
        (matMul_eye_right r k C.mat i j hi hj)
    rw [← hCVV, hRight, matMul_assoc]
    apply sumRange_congr
    intro l hl
    apply congrArg (s.Uinv i l * ·)
    -- `sumRange k (D l m * Vinv m j) = sumRange r (D l m * Vinv m j)` since `l < r ≤ k`
    have hl_k : l < k := Nat.lt_of_lt_of_le hl s.h_rank_le_cols
    have hDk : matMul D k s.Vinv l j = Int.ofNat (s.factors l) * s.Vinv l j := by
      unfold matMul
      rw [sumRange_congr k _ (fun m => (if l = m then (1 : Int) else 0) * (Int.ofNat (s.factors l) * s.Vinv m j))]
      · rw [sumRange_delta_left k l hl_k]
      · intro m _
        by_cases hlm : l = m
        · subst hlm; simp [D, diagMat]
        · simp [D, diagMat, hlm]
    have hDr : matMul D r s.Vinv l j = Int.ofNat (s.factors l) * s.Vinv l j := by
      unfold matMul
      rw [sumRange_congr r _ (fun m => (if l = m then (1 : Int) else 0) * (Int.ofNat (s.factors l) * s.Vinv m j))]
      · rw [sumRange_delta_left r l hl]
      · intro m _
        by_cases hlm : l = m
        · subst hlm; simp [D, diagMat]
        · simp [D, diagMat, hlm]
    rw [hDk, hDr]
  -- Direction A: `diagonalProduct s ∣ latticeIndex C`
  have hDirA : diagonalProduct s ∣ latticeIndex C := by
    unfold latticeIndex
    apply dvd_foldTuplesGcd_bounded r k (diagonalProduct s) C.mat r []
      (fun _ h => by cases h) (Nat.add_zero r)
    intro J hJ
    let vSub : Mat := fun l t => s.Vinv l (J t)
    have hSubEq : minorDet r C.mat J =
        matDet r (matMul s.Uinv r (matMul D r vSub)) := by
      unfold matDet minorDet
      apply congrArg (extTopCoeff r)
      apply wedgeCols_congr
      intro a t ha ht
      rw [hC_fact a (J t) ha (hJ t ht)]
      unfold matMul vSub
      rfl
    rw [hSubEq, matDet_mul, matDet_mul, matDet_diagNat]
    change diagonalProduct s ∣
      (matDet r s.Uinv * (Int.ofNat (diagonalProduct s) * matDet r vSub)).natAbs
    rw [Int.natAbs_mul, Int.natAbs_mul]
    have hd : diagonalProduct s ∣ diagonalProduct s * (matDet r vSub).natAbs :=
      ⟨(matDet r vSub).natAbs, rfl⟩
    exact Nat.dvd_trans hd ⟨(matDet r s.Uinv).natAbs, Nat.mul_comm _ _⟩
  -- Direction B: `latticeIndex C ∣ diagonalProduct s`
  have hDirB : latticeIndex C ∣ diagonalProduct s := by
    have hDvdInt : Int.ofNat (latticeIndex C) ∣ minorDet r (matMul C.mat k s.V) (fun i => i) :=
      latticeIndex_dvd_matMul_right r k C.mat s.V (fun i => i)
    have hLeadEq : minorDet r (matMul C.mat k s.V) (fun i => i) =
        matDet r (matMul s.Uinv r D) := by
      unfold matDet minorDet
      apply congrArg (extTopCoeff r)
      apply wedgeCols_congr
      intro a t ha ht
      exact hCV a t ha (Nat.lt_of_lt_of_le ht s.h_rank_le_cols)
    rw [hLeadEq, matDet_mul, matDet_diagNat] at hDvdInt
    have hDvdNat : latticeIndex C ∣
        ((matDet r s.Uinv) * Int.ofNat (diagonalProduct s)).natAbs := by
      have htmp := Int.natAbs_dvd_natAbs.mpr hDvdInt
      dsimp only [diagonalProduct] at *
      simpa using htmp
    rw [Int.natAbs_mul, (unimodular_det_natAbs_eq_one r s.h_U_unimod).2, Nat.one_mul] at hDvdNat
    simpa [diagonalProduct] using hDvdNat
  exact nat_dvd_antisymm hDirB hDirA

theorem rank_deficient_correspondence_infinite_index
    (L : WeilLattice) (C : CorrespondenceMatrix L)
    (fac : LowerRankFactorization C) :
    latticeIndex C = 0 ∧ (FullRankSmithCert C → False) := by
  have hIdxZero : latticeIndex C = 0 := by
    unfold latticeIndex
    have h0dvd : 0 ∣ foldTuplesGcd L.rank C.cols C.mat L.rank [] := by
      apply dvd_foldTuplesGcd_bounded L.rank C.cols 0 C.mat L.rank []
        (fun _ h => by cases h) (Nat.add_zero L.rank)
      intro J hJ
      have hEq : minorDet L.rank C.mat J =
          minorDet L.rank (matMul fac.leftMap fac.innerRank fac.rightMap) J := by
        unfold minorDet
        apply congrArg (extTopCoeff L.rank)
        apply wedgeCols_congr
        intro i t hi ht
        exact fac.h_factor i (J t) hi (hJ t ht)
      have hZ : minorDet L.rank (matMul fac.leftMap fac.innerRank fac.rightMap) J = 0 := by
        unfold minorDet
        rw [← evalExt_wedgeCols]
        have hInnerZ : wedgeCols fac.innerRank fac.rightMap L.rank J = extZero fac.innerRank :=
          extHomogDeg_gt fac.innerRank L.rank _ fac.h_lt
            (extHomogDeg_wedgeCols fac.innerRank fac.rightMap L.rank J)
        rw [hInnerZ, evalExt_zero, extTopCoeff_zero]
      rw [hEq, hZ]
      exact Nat.dvd_refl 0
    rcases h0dvd with ⟨m, hm⟩
    simp at hm
    exact hm
  refine ⟨hIdxZero, ?_⟩
  intro s
  have hEq := certified_index L C s
  rw [hIdxZero] at hEq
  have hPos : 1 ≤ diagonalProduct s := by
    unfold diagonalProduct
    have hgen : ∀ n, n ≤ L.rank → 1 ≤ prodRangeNat n s.factors := by
      intro n
      induction n with
      | zero => intro _; exact Nat.le_refl 1
      | succ n' ihn =>
        intro hle
        simp only [prodRangeNat]
        exact Nat.mul_le_mul (ihn (Nat.le_of_lt (Nat.lt_of_succ_le hle)))
          (s.h_factors_pos n' (Nat.lt_of_succ_le hle))
    exact hgen L.rank (Nat.le_refl L.rank)
  omega

theorem modular_obstruction (L : WeilLattice) (C : CorrespondenceMatrix L)
    (w : L.Vector) (h : ModularSeparator C w) :
    ¬ Generated C w := by
  rintro ⟨x, hx⟩
  have hDotEq : dotRange L.rank h.dual w = dotRange L.rank h.dual (matVec C.cols C.mat x) := by
    unfold dotRange
    apply sumRange_congr
    intro i hi
    rw [hx i hi]
  have hDvd : h.modulus ∣ dotRange L.rank h.dual (matVec C.cols C.mat x) := by
    rw [dotRange_matVec_right]
    apply sumRange_dvd
    intro j hj
    exact Int.dvd_mul_of_dvd_left (h.h_annihilates_cols j hj)
  rw [← hDotEq] at hDvd
  exact h.h_separates_target hDvd

theorem concat_coprime_correspondence_bezout_saturation
    (L : WeilLattice) (C1 C2 : CorrespondenceMatrix L) :
    (latticeIndex (concatCorr C1 C2) ∣ Nat.gcd (latticeIndex C1) (latticeIndex C2)) ∧
    (FullRankSmithCert (concatCorr C1 C2) →
      Nat.gcd (latticeIndex C1) (latticeIndex C2) = 1 →
      latticeIndex (concatCorr C1 C2) = 1 ∧
      ∀ w : L.Vector, Generated (concatCorr C1 C2) w) := by
  have hEmptyMem : ∀ c : Nat, c ∈ ([] : List Nat) → c < C1.cols := fun _ h => by cases h
  have hEmptyMem2 : ∀ c : Nat, c ∈ ([] : List Nat) → c < C2.cols := fun _ h => by cases h
  have hDvd1 : latticeIndex (concatCorr C1 C2) ∣ latticeIndex C1 := by
    unfold latticeIndex
    apply dvd_foldTuplesGcd_bounded L.rank C1.cols (foldTuplesGcd L.rank (concatCorr C1 C2).cols (concatCorr C1 C2).mat L.rank [])
      C1.mat L.rank ([] : List Nat) hEmptyMem (Nat.add_zero L.rank)
    intro J1 hJ1
    -- Construct the list `[J1 0, ..., J1 (L.rank - 1)]` structurally without Nat subtraction
    have hList : ∀ n, ∃ L1 : List Nat, L1.length = n ∧
        (∀ idx, idx < n → nthNat L1 idx = J1 idx) ∧
        (∀ c, c ∈ L1 → ∃ idx, idx < n ∧ c = J1 idx) := by
      intro n
      induction n with
      | zero =>
        exact ⟨[], rfl,
          fun _ h => False.elim (Nat.not_lt_zero _ h),
          fun _ h => False.elim (List.not_mem_nil h)⟩
      | succ n' ihn =>
        rcases ihn with ⟨L0, hlen0, hnth0, hmem0⟩
        refine ⟨L0 ++ [J1 n'], by simp [hlen0], ?_, ?_⟩
        · intro idx hidx
          cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hidx) with
          | inl hlt =>
            rw [nthNat_append_left L0 [J1 n'] idx (by rw [hlen0]; exact hlt)]
            exact hnth0 idx hlt
          | inr heq =>
            subst heq
            rw [← hlen0, nthNat_append_len, hlen0]
        · intro c hc
          rcases List.mem_append.mp hc with h1 | h2
          · rcases hmem0 c h1 with ⟨idx, hlt, heq⟩
            exact ⟨idx, Nat.lt_trans hlt (Nat.lt_succ_self n'), heq⟩
          · simp at h2
            exact ⟨n', Nat.lt_succ_self n', h2⟩
    rcases hList L.rank with ⟨L1, hlen1, hnth1, hmem1⟩
    have hSuf := foldTuplesGcd_dvd_of_suffix L.rank (concatCorr C1 C2).cols (concatCorr C1 C2).mat
      L.rank [] L1 hlen1 (fun c hc => by
        rcases hmem1 c hc with ⟨idx, hlt, rfl⟩
        simp only [concatCorr]
        exact Nat.lt_of_lt_of_le (hJ1 idx hlt) (Nat.le_add_right C1.cols C2.cols))
    simp only [List.nil_append] at hSuf
    have hMinEq : minorDet L.rank (concatCorr C1 C2).mat (fun idx => nthNat L1 idx) =
        minorDet L.rank C1.mat J1 := by
      unfold minorDet
      apply congrArg (extTopCoeff L.rank)
      apply wedgeCols_congr
      intro i t hi ht
      rw [hnth1 t ht]
      exact concatLookup_left C1.cols (fun c => C1.mat i c) (fun c => C2.mat i c) (J1 t) (hJ1 t ht)
    rw [hMinEq] at hSuf
    exact hSuf
  have hDvd2 : latticeIndex (concatCorr C1 C2) ∣ latticeIndex C2 := by
    unfold latticeIndex
    apply dvd_foldTuplesGcd_bounded L.rank C2.cols (foldTuplesGcd L.rank (concatCorr C1 C2).cols (concatCorr C1 C2).mat L.rank [])
      C2.mat L.rank ([] : List Nat) hEmptyMem2 (Nat.add_zero L.rank)
    intro J2 hJ2
    have hList : ∀ n, ∃ L2 : List Nat, L2.length = n ∧
        (∀ idx, idx < n → nthNat L2 idx = C1.cols + J2 idx) ∧
        (∀ c, c ∈ L2 → ∃ idx, idx < n ∧ c = C1.cols + J2 idx) := by
      intro n
      induction n with
      | zero =>
        exact ⟨[], rfl,
          fun _ h => False.elim (Nat.not_lt_zero _ h),
          fun _ h => False.elim (List.not_mem_nil h)⟩
      | succ n' ihn =>
        rcases ihn with ⟨L0, hlen0, hnth0, hmem0⟩
        refine ⟨L0 ++ [C1.cols + J2 n'], by simp [hlen0], ?_, ?_⟩
        · intro idx hidx
          cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hidx) with
          | inl hlt =>
            rw [nthNat_append_left L0 [C1.cols + J2 n'] idx (by rw [hlen0]; exact hlt)]
            exact hnth0 idx hlt
          | inr heq =>
            subst heq
            rw [← hlen0, nthNat_append_len, hlen0]
        · intro c hc
          rcases List.mem_append.mp hc with h1 | h2
          · rcases hmem0 c h1 with ⟨idx, hlt, heq⟩
            exact ⟨idx, Nat.lt_trans hlt (Nat.lt_succ_self n'), heq⟩
          · simp at h2
            exact ⟨n', Nat.lt_succ_self n', h2⟩
    rcases hList L.rank with ⟨L2, hlen2, hnth2, hmem2⟩
    have hSuf := foldTuplesGcd_dvd_of_suffix L.rank (concatCorr C1 C2).cols (concatCorr C1 C2).mat
      L.rank [] L2 hlen2 (fun c hc => by
        rcases hmem2 c hc with ⟨idx, hlt, rfl⟩
        simp only [concatCorr]
        exact Nat.add_lt_add_left (hJ2 idx hlt) C1.cols)
    simp only [List.nil_append] at hSuf
    have hMinEq : minorDet L.rank (concatCorr C1 C2).mat (fun idx => nthNat L2 idx) =
        minorDet L.rank C2.mat J2 := by
      unfold minorDet
      apply congrArg (extTopCoeff L.rank)
      apply wedgeCols_congr
      intro i t hi ht
      rw [hnth2 t ht]
      exact concatLookup_right C1.cols (fun c => C1.mat i c) (fun c => C2.mat i c) (J2 t)
    rw [hMinEq] at hSuf
    exact hSuf
  have hGcd : latticeIndex (concatCorr C1 C2) ∣ Nat.gcd (latticeIndex C1) (latticeIndex C2) :=
    Nat.dvd_gcd hDvd1 hDvd2
  refine ⟨hGcd, ?_⟩
  intro s hgcd1
  rw [hgcd1] at hGcd
  have hIdxEq1 : latticeIndex (concatCorr C1 C2) = 1 :=
    nat_dvd_antisymm hGcd (Nat.one_dvd _)
  refine ⟨hIdxEq1, ?_⟩
  intro w
  have hDiagProd1 : prodRangeNat L.rank s.factors = 1 := by
    have hc := certified_index L (concatCorr C1 C2) s
    unfold diagonalProduct at hc
    rw [hIdxEq1] at hc
    exact hc.symm
  have hAllFactors1 : ∀ i, i < L.rank → s.factors i = 1 := by
    have hFacDvd : ∀ n i, i < n → s.factors i ∣ prodRangeNat n s.factors := by
      intro n
      induction n with
      | zero => intro _ hi; cases hi
      | succ n' ihn =>
        intro i hi
        simp only [prodRangeNat]
        cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with
        | inl hlt =>
          rcases ihn i hlt with ⟨q, hq⟩
          exact ⟨q * s.factors n', by rw [hq, Nat.mul_assoc]⟩
        | inr heq =>
          subst heq
          exact ⟨prodRangeNat i s.factors, Nat.mul_comm _ _⟩
    intro i hi
    have hd := hFacDvd L.rank i hi
    rw [hDiagProd1] at hd
    exact nat_dvd_antisymm hd (Nat.one_dvd _)
  -- Construct preimage `x := V * yPad` where `yPad j = if j < L.rank then (U * w) j else 0`
  let yPad : Vec := fun j => if j < L.rank then matVec L.rank s.U w j else 0
  let kCat := (concatCorr C1 C2).cols
  let x : Vec := matVec kCat s.V yPad
  refine ⟨x, ?_⟩
  -- First compute `(U * C_cat * V) * yPad = U * w` on `0..L.rank - 1`
  have hUCVy : VecEqOn L.rank
      (matVec kCat (matMul (matMul s.U L.rank (concatCorr C1 C2).mat) kCat s.V) yPad)
      (matVec L.rank s.U w) := by
    intro i hi
    have h1 : matVec kCat (matMul (matMul s.U L.rank (concatCorr C1 C2).mat) kCat s.V) yPad i =
        matVec kCat (diagMat (fun a => Int.ofNat (s.factors a))) yPad i := by
      unfold matVec
      apply sumRange_congr
      intro j hj
      rw [s.h_smith_eq i j hi hj]
    rw [h1]
    unfold matVec diagMat
    have hi_k : i < kCat := Nat.lt_of_lt_of_le hi s.h_rank_le_cols
    rw [sumRange_congr kCat _ (fun j => (if i = j then (1 : Int) else 0) * yPad j)]
    · rw [sumRange_delta_left kCat i hi_k]
      simp only [yPad, hi, ite_true]
      rfl
    · intro j _
      by_cases hij : i = j
      · subst hij
        dsimp only
        rw [hAllFactors1 i hi]
        simp
      · simp [hij]
  intro i hi
  -- Now apply `Uinv` to `(U * C_cat) * x = (U * C_cat * V) * yPad = U * w`
  have hUx : VecEqOn L.rank (matVec L.rank s.U (matVec kCat (concatCorr C1 C2).mat x))
      (matVec L.rank s.U w) := by
    intro a ha
    calc
      matVec L.rank s.U (matVec kCat (concatCorr C1 C2).mat (matVec kCat s.V yPad)) a
          = matVec kCat (matMul s.U L.rank (concatCorr C1 C2).mat) (matVec kCat s.V yPad) a :=
            matVec_matMul L.rank kCat s.U (concatCorr C1 C2).mat (matVec kCat s.V yPad) a
      _ = matVec kCat (matMul (matMul s.U L.rank (concatCorr C1 C2).mat) kCat s.V) yPad a :=
            matVec_matMul kCat kCat (matMul s.U L.rank (concatCorr C1 C2).mat) s.V yPad a
      _ = matVec L.rank s.U w a := hUCVy a ha
  calc
    matVec kCat (concatCorr C1 C2).mat x i
        = matVec L.rank eyeMat (matVec kCat (concatCorr C1 C2).mat x) i :=
          (matVec_eye L.rank _ i hi).symm
    _ = matVec L.rank (matMul s.Uinv L.rank s.U) (matVec kCat (concatCorr C1 C2).mat x) i := by
        change sumRange L.rank (fun b => eyeMat i b * matVec kCat (concatCorr C1 C2).mat x b) =
          sumRange L.rank (fun b => matMul s.Uinv L.rank s.U i b * matVec kCat (concatCorr C1 C2).mat x b)
        apply sumRange_congr
        intro b hb
        rw [s.h_U_unimod.2 i b hi hb]
    _ = matVec L.rank s.Uinv (matVec L.rank s.U (matVec kCat (concatCorr C1 C2).mat x)) i :=
        (matVec_matMul L.rank L.rank s.Uinv s.U _ i).symm
    _ = matVec L.rank s.Uinv (matVec L.rank s.U w) i := by
        change sumRange L.rank (fun b => s.Uinv i b * matVec L.rank s.U (matVec kCat (concatCorr C1 C2).mat x) b) =
          sumRange L.rank (fun b => s.Uinv i b * matVec L.rank s.U w b)
        apply sumRange_congr
        intro b hb
        rw [hUx b hb]
    _ = matVec L.rank (matMul s.Uinv L.rank s.U) w i :=
        matVec_matMul L.rank L.rank s.Uinv s.U w i
    _ = matVec L.rank eyeMat w i := by
        change sumRange L.rank (fun b => matMul s.Uinv L.rank s.U i b * w b) =
          sumRange L.rank (fun b => eyeMat i b * w b)
        apply sumRange_congr
        intro b hb
        rw [s.h_U_unimod.2 i b hi hb]
    _ = w i := matVec_eye L.rank w i hi

theorem relative_nongeneration_vs_global_saturation_independence :
    ∃ (C1 C2 : CorrespondenceMatrix weilFourfold70D) (w : weilFourfold70D.Vector),
      Nonempty (ModularSeparator C1 w) ∧
      ¬ Generated C1 w ∧
      latticeIndex (concatCorr C1 C2) = 1 ∧
      Generated (concatCorr C1 C2) w := by
  let C1 := dim4Orbit32Corr
  let C2 := dim4Bezout33Corr
  let w : Vec := vec2 1 0
  have hSep : ModularSeparator C1 w :=
    { dual := vec2 1 0
    , modulus := 32
    , h_mod_gt_one := by decide
    , h_annihilates_cols := by
        intro j hj
        dsimp only [C1, dim4Orbit32Corr] at hj
        cases j with
        | zero => exact ⟨1, rfl⟩
        | succ j' =>
          cases j' with
          | zero => exact ⟨0, rfl⟩
          | succ _ => omega
    , h_separates_target := by
        rintro ⟨q, hq⟩
        have hdw : dotRange weilFourfold70D.rank (vec2 1 0) w = 1 := rfl
        rw [hdw] at hq
        omega }
  -- Build `FullRankSmithCert (concatCorr C1 C2)` directly with swapped rows of `coprimeVDirect 33 32 1 (-1)`
  let v12 : Mat := mat4FromRows
    (row4 (-1) 1 33 (-32))
    (row4 0 (-1) 0 33)
    (row4 1 (-1) (-32) 32)
    (row4 0 1 0 (-32))
  let v12Inv : Mat := mat4FromRows
    (row4 32 0 33 1)
    (row4 0 32 0 33)
    (row4 1 0 1 0)
    (row4 0 1 0 1)
  have s12 : FullRankSmithCert (concatCorr C1 C2) :=
    { U := eyeMat
    , Uinv := eyeMat
    , V := v12
    , Vinv := v12Inv
    , factors := fun _ => 1
    , h_rank_le_cols := by decide
    , h_U_unimod := eyeUnimodular 2
    , h_V_unimod :=
        ⟨prove4x4Eq _ _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,
         prove4x4Eq _ _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl⟩
    , h_factors_pos := fun _ _ => Nat.le_refl 1
    , h_factors_chain := fun _ _ => Nat.dvd_refl 1
    , h_smith_eq := by
        intro i j hi hj
        have hL1 := matMul_congr 2 4 4
          (matMul_eye_left 2 4 (concatCorr C1 C2).mat)
          (fun _ _ _ _ => rfl : MatEqOn 4 4 v12 v12) i j hi hj
        exact Eq.trans hL1
          (prove2x4MatEq (matMul (concatCorr C1 C2).mat 4 v12) (diagMat (fun _ => Int.ofNat 1))
            rfl rfl rfl rfl rfl rfl rfl rfl i j hi hj) }
  have hIdxC1 : latticeIndex C1 = 1024 :=
    (certified_index weilFourfold70D C1 (scalar2SmithCert rfl 32 (by decide))).trans
      (by simp [diagonalProduct, prodRangeNat, weilFourfold70D, mkParametricWeilPlane, scalar2SmithCert])
  have hIdxC2 : latticeIndex C2 = 1089 :=
    (certified_index weilFourfold70D C2 (jordanShearSmithCert rfl 33 (by decide))).trans
      (by simp [diagonalProduct, prodRangeNat, weilFourfold70D, mkParametricWeilPlane, jordanShearSmithCert])
  have hGcd1 : Nat.gcd (latticeIndex C1) (latticeIndex C2) = 1 := by
    rw [hIdxC1, hIdxC2]; rfl
  have hSat := (concat_coprime_correspondence_bezout_saturation weilFourfold70D C1 C2).2 s12 hGcd1
  exact ⟨C1, C2, w, ⟨hSep⟩, modular_obstruction weilFourfold70D C1 w hSep, hSat.1, hSat.2 w⟩

theorem dim4_cm_qm_weil_smith_and_bezout_certificates :
    MatEqOn 4 4 (matMul icBlock4 4 riBlock4) (matMul riBlock4 4 icBlock4) ∧
    MatEqOn 4 4 (matMul icBlock4 4 rjBlock4) (matMul rjBlock4 4 icBlock4) ∧
    MatEqOn 4 4 (matMul rjBlock4 4 riBlock4) (fun i j => - rkBlock4 i j) ∧
    Nonempty (PrimitiveBasisCert weilFourfold70D) ∧
    latticeIndex dim4Orbit32Corr = 1024 ∧
    latticeIndex dim4Bezout33Corr = 1089 ∧
    latticeIndex (concatCorr dim4Bezout33Corr dim4Orbit32Corr) = 1 := by
  refine ⟨prove4x4Eq _ _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,
    prove4x4Eq _ _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,
    prove4x4Eq _ _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl,
    ⟨mkParametricPrimitiveCert 70 8 (by decide) (by decide)⟩,
    (certified_index weilFourfold70D dim4Orbit32Corr (scalar2SmithCert rfl 32 (by decide))).trans
      (by simp [diagonalProduct, prodRangeNat, weilFourfold70D, mkParametricWeilPlane, scalar2SmithCert]),
    (certified_index weilFourfold70D dim4Bezout33Corr (jordanShearSmithCert rfl 33 (by decide))).trans
      (by simp [diagonalProduct, prodRangeNat, weilFourfold70D, mkParametricWeilPlane, jordanShearSmithCert]),
    (certified_index weilFourfold70D (concatCorr dim4Bezout33Corr dim4Orbit32Corr)
      (coprimeConcat2x4SmithCert rfl 33 32 1 (-1)
        (prove4x4Eq _ _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
        (prove4x4Eq _ _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
        (prove2x4MatEq _ _ rfl rfl rfl rfl rfl rfl rfl rfl))).trans
      (by simp [diagonalProduct, prodRangeNat, weilFourfold70D, mkParametricWeilPlane, coprimeConcat2x4SmithCert])⟩

theorem dim6_cm_qm_weil_smith_and_parity_obstruction :
    Nonempty (PrimitiveBasisCert weilSixfold924D) ∧
    (∀ w : Vec,
      VecEqOn 2 (matVec 2 (qmWeilActionRi 3) w) w →
      VecEqOn 2 w (fun _ => 0)) ∧
    latticeIndex dim6Orbit8Corr = 64 ∧
    latticeIndex dim6Partner9Corr = 81 ∧
    latticeIndex (concatCorr dim6Partner9Corr dim6Orbit8Corr) = 1 := by
  refine ⟨⟨mkParametricPrimitiveCert 924 32 (by decide) (by decide)⟩, ?_,
    (certified_index weilSixfold924D dim6Orbit8Corr (scalar2SmithCert rfl 8 (by decide))).trans
      (by simp [diagonalProduct, prodRangeNat, weilSixfold924D, mkParametricWeilPlane, scalar2SmithCert]),
    (certified_index weilSixfold924D dim6Partner9Corr (jordanShearSmithCert rfl 9 (by decide))).trans
      (by simp [diagonalProduct, prodRangeNat, weilSixfold924D, mkParametricWeilPlane, jordanShearSmithCert]),
    (certified_index weilSixfold924D (concatCorr dim6Partner9Corr dim6Orbit8Corr)
      (coprimeConcat2x4SmithCert rfl 9 8 1 (-1)
        (prove4x4Eq _ _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
        (prove4x4Eq _ _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
        (prove2x4MatEq _ _ rfl rfl rfl rfl rfl rfl rfl rfl))).trans
      (by simp [diagonalProduct, prodRangeNat, weilSixfold924D, mkParametricWeilPlane, coprimeConcat2x4SmithCert])⟩
  intro w hw i hi
  cases i with
  | zero =>
    have h0 : - w 0 = w 0 := by
      have htmp := hw 0 (by decide)
      simpa [matVec, sumRange, qmWeilActionRi, negOnePow, mat2] using htmp
    change w 0 = 0
    omega
  | succ i' =>
    cases i' with
    | zero =>
      have h1 : - w 1 = w 1 := by
        have htmp := hw 1 (by decide)
        simpa [matVec, sumRange, qmWeilActionRi, negOnePow, mat2] using htmp
      change w 1 = 0
      omega
    | succ _ => omega

theorem dim8_qm_eightfold_weil_smith_certificates :
    Nonempty (PrimitiveBasisCert weilEightfoldQM256D) ∧
    VecEqOn 2 (matVec 2 (qmWeilActionRi 4) (vec2 1 0)) (vec2 1 0) ∧
    VecEqOn 2 (matVec 2 qmWeilActionRj (vec2 1 0)) (vec2 1 0) ∧
    latticeIndex dim8QmPlusRankDefCorr = 0 ∧
    latticeIndex dim8Orbit16Corr = 256 ∧
    latticeIndex dim8Partner25Corr = 625 ∧
    latticeIndex (concatCorr dim8Partner25Corr dim8Orbit16Corr) = 1 := by
  have hFixRi : VecEqOn 2 (matVec 2 (qmWeilActionRi 4) (vec2 1 0)) (vec2 1 0) := by
    intro i hi
    rcases lt2_cases hi with rfl | rfl <;> rfl
  have hFixRj : VecEqOn 2 (matVec 2 qmWeilActionRj (vec2 1 0)) (vec2 1 0) := by
    intro i hi
    rcases lt2_cases hi with rfl | rfl <;> rfl
  have hRankDef : LowerRankFactorization dim8QmPlusRankDefCorr :=
    { innerRank := 1
    , leftMap := fun i j => if i = 0 ∧ j = 0 then 2 else 0
    , rightMap := fun i j => if i = 0 ∧ j = 0 then 1 else 0
    , h_lt := by decide
    , h_factor := prove2x2MatEq _ _ rfl rfl rfl rfl }
  refine ⟨⟨mkParametricPrimitiveCert 256 128 (by decide) (by decide)⟩,
    hFixRi, hFixRj,
    (rank_deficient_correspondence_infinite_index weilEightfoldQM256D dim8QmPlusRankDefCorr hRankDef).1,
    (certified_index weilEightfoldQM256D dim8Orbit16Corr (scalar2SmithCert rfl 16 (by decide))).trans
      (by simp [diagonalProduct, prodRangeNat, weilEightfoldQM256D, mkParametricWeilPlane, scalar2SmithCert]),
    (certified_index weilEightfoldQM256D dim8Partner25Corr (jordanShearSmithCert rfl 25 (by decide))).trans
      (by simp [diagonalProduct, prodRangeNat, weilEightfoldQM256D, mkParametricWeilPlane, jordanShearSmithCert]),
    (certified_index weilEightfoldQM256D (concatCorr dim8Partner25Corr dim8Orbit16Corr)
      (coprimeConcat2x4SmithCert rfl 25 16 9 (-14)
        (prove4x4Eq _ _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
        (prove4x4Eq _ _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
        (prove2x4MatEq _ _ rfl rfl rfl rfl rfl rfl rfl rfl))).trans
      (by simp [diagonalProduct, prodRangeNat, weilEightfoldQM256D, mkParametricWeilPlane, coprimeConcat2x4SmithCert])⟩

theorem hyperbolic_plane_not_gl2z_diagonal :
    (∀ P : Mat,
      quadCong 2 P hyperbolicPlane2 0 0 = 2 * (P 0 0 * P 1 0) ∧
      quadCong 2 P hyperbolicPlane2 1 1 = 2 * (P 0 1 * P 1 1)) ∧
    (∀ (P Pinv : Mat) (d0 d1 : Int),
      IsUnimodular 2 P Pinv →
      ¬ MatEqOn 2 2 (quadCong 2 P hyperbolicPlane2)
          (diagMat (fun i => if i = 0 then d0 else d1))) ∧
    Nonempty (LorentzianInertiaCert 1 hyperbolicPlane2) := by
  have hEven : ∀ P : Mat,
      quadCong 2 P hyperbolicPlane2 0 0 = 2 * (P 0 0 * P 1 0) ∧
      quadCong 2 P hyperbolicPlane2 1 1 = 2 * (P 0 1 * P 1 1) := by
    intro P
    constructor
    · simp [quadCong, matMul, matTrans, sumRange, hyperbolicPlane2, mat2, Int.two_mul]
      have : P 1 0 * P 0 0 = P 0 0 * P 1 0 := Int.mul_comm _ _
      omega
    · simp [quadCong, matMul, matTrans, sumRange, hyperbolicPlane2, mat2, Int.two_mul]
      have : P 1 1 * P 0 1 = P 0 1 * P 1 1 := Int.mul_comm _ _
      omega
  refine ⟨hEven, ?_, ?_⟩
  · intro P Pinv d0 d1 hUnimod hDiag
    have hd0 : d0 = 2 * (P 0 0 * P 1 0) := by
      have h00 := hDiag 0 0 (by decide) (by decide)
      simp [diagMat] at h00
      rw [← h00]
      exact (hEven P).1
    have hd1 : d1 = 2 * (P 0 1 * P 1 1) := by
      have h11 := hDiag 1 1 (by decide) (by decide)
      simp [diagMat] at h11
      rw [← h11]
      exact (hEven P).2
    have hDet2 : ∀ M : Mat, matDet 2 M = M 0 0 * M 1 1 - M 0 1 * M 1 0 := by
      intro M
      simp [matDet, minorDet, wedgeCols, vecToExt1, colVec, extEmbed0, extZero,
        extWedge, gradeInv, extAdd, extNeg, extTopCoeff, Int.sub_eq_add_neg,
        Int.mul_neg, Int.neg_mul, Int.mul_comm, Int.add_comm]
    have hDetCong : matDet 2 (quadCong 2 P hyperbolicPlane2) =
        matDet 2 (diagMat (fun i => if i = 0 then d0 else d1)) :=
      matDet_congr 2 hDiag
    have hDetRHS : matDet 2 (diagMat (fun i => if i = 0 then d0 else d1)) = d0 * d1 := by
      rw [hDet2]
      simp [diagMat]
    have hDetLHS : matDet 2 (quadCong 2 P hyperbolicPlane2) = - (matDet 2 P * matDet 2 P) := by
      unfold quadCong
      rw [matDet_mul, matDet_mul]
      have hTrans : matDet 2 (matTrans P) = matDet 2 P := by
        rw [hDet2, hDet2]
        simp [matTrans, Int.mul_comm]
      have hHyp : matDet 2 hyperbolicPlane2 = -1 := by rfl
      rw [hTrans, hHyp]
      simp [Int.neg_mul, Int.mul_neg]
    have hDetP_sq : matDet 2 P * matDet 2 P = 1 := by
      have hAbs := (unimodular_det_natAbs_eq_one 2 hUnimod).1
      by_cases hp : 0 ≤ matDet 2 P
      · have hv : matDet 2 P = 1 := by omega
        rw [hv]; rfl
      · have hv : matDet 2 P = -1 := by omega
        rw [hv]; rfl
    rw [hDetLHS, hDetRHS, hDetP_sq] at hDetCong
    rw [hd0, hd1] at hDetCong
    have hDiv4 : 4 * ((P 0 0 * P 1 0) * (P 0 1 * P 1 1)) = -1 := by
      have h22 : (2 : Int) * 2 = 4 := rfl
      have h4id : (2 * (P 0 0 * P 1 0)) * (2 * (P 0 1 * P 1 1)) =
          4 * ((P 0 0 * P 1 0) * (P 0 1 * P 1 1)) := by
        calc
          (2 * (P 0 0 * P 1 0)) * (2 * (P 0 1 * P 1 1))
              = ((2 : Int) * 2) * ((P 0 0 * P 1 0) * (P 0 1 * P 1 1)) := by
                simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
          _ = 4 * ((P 0 0 * P 1 0) * (P 0 1 * P 1 1)) := by rw [h22]
      rw [← h4id]
      exact hDetCong.symm
    omega
  · refine ⟨{
      P := mat2 1 1 1 (-1)
      Q := mat2 (-1) (-1) (-1) 1
      scale := 2
      adjScale := -2
      posPivot := 1
      negTail := fun _ => 1
      h_symm := prove2x2MatEq _ _ rfl rfl rfl rfl
      h_scale_pos := by decide
      h_adj_nonzero := by decide
      h_posPivot := by decide
      h_negTail_nonneg := fun _ _ => by decide
      h_nonsing := prove2x2MatEq _ _ rfl rfl rfl rfl
      h_congruence := prove2x2MatEq _ _ rfl rfl rfl rfl
    }⟩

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
  have hMain : ∀ (tailDim : Nat) (H : Mat),
      LorentzianInertiaCert tailDim H →
      ∀ x y : Vec,
        0 ≤ quadBilin (tailDim + 1) H x x →
        quadBilin (tailDim + 1) H x x * quadBilin (tailDim + 1) H y y ≤
          quadBilin (tailDim + 1) H x y * quadBilin (tailDim + 1) H x y := by
    intro n H cert x y hxx
    let m := n + 1
    let u : Vec := matVec m cert.Q x
    let v : Vec := matVec m cert.Q y
    let s := cert.adjScale
    let sc := cert.scale
    -- Show `P u = s • x` on `0..m-1`
    have hPQ : ∀ z : Vec, VecEqOn m (matVec m cert.P (matVec m cert.Q z)) (fun i => s * z i) := by
      intro z i hi
      rw [matVec_matMul]
      have h1 : matVec m (matMul cert.P m cert.Q) z i = matVec m (diagMat (fun _ => s)) z i := by
        unfold matVec
        apply sumRange_congr
        intro j hj
        rw [cert.h_nonsing i j hi hj]
      rw [h1]
      unfold matVec diagMat
      rw [sumRange_congr m _ (fun j => (if i = j then (1 : Int) else 0) * (s * z j))]
      · exact sumRange_delta_left m i hi _
      · intro j _
        by_cases hij : i = j
        · subst hij; simp
        · simp [hij]
    -- Relate `quadBilin m (quadCong m P H) a b` to `quadBilin m H (P a) (P b)` and `sc * diagLorentzian a b`
    have hCongBilin : ∀ a b : Vec,
        quadBilin m (quadCong m cert.P H) a b =
          quadBilin m H (matVec m cert.P a) (matVec m cert.P b) := by
      intro a b
      unfold quadBilin quadCong
      have h1 : matVec m (matMul (matTrans cert.P) m (matMul H m cert.P)) b =
          matVec m (matTrans cert.P) (matVec m H (matVec m cert.P b)) := by
        funext i
        rw [← matVec_matMul m m (matTrans cert.P) (matMul H m cert.P) b i]
        have hInner : matVec m (matMul H m cert.P) b = matVec m H (matVec m cert.P b) := by
          funext k
          exact (matVec_matMul m m H cert.P b k).symm
        rw [hInner]
      rw [h1, ← dotRange_matVec_adj]
    have hDiagEval : ∀ a b : Vec,
        quadBilin m (quadCong m cert.P H) a b =
          sc * (cert.posPivot * (a 0 * b 0) - tailSum n cert.negTail a b) := by
      intro a b
      have hEqD : quadBilin m (quadCong m cert.P H) a b =
          quadBilin m (diagMat (fun i => sc * (if i = 0 then cert.posPivot else - cert.negTail i))) a b := by
        unfold quadBilin dotRange
        apply sumRange_congr
        intro i hi
        apply congrArg (a i * ·)
        unfold matVec
        apply sumRange_congr
        intro j hj
        rw [cert.h_congruence i j hi hj]
      rw [hEqD]
      unfold quadBilin dotRange matVec diagMat
      dsimp only
      have hSimp : sumRange m (fun i => a i * sumRange m (fun j =>
            (if i = j then sc * (if i = 0 then cert.posPivot else - cert.negTail i) else 0) * b j)) =
          sumRange m (fun i => sc * ((if i = 0 then cert.posPivot else - cert.negTail i) * (a i * b i))) := by
        apply sumRange_congr
        intro i hi
        have hRow : sumRange m (fun j =>
              (if i = j then sc * (if i = 0 then cert.posPivot else - cert.negTail i) else 0) * b j) =
            sc * (if i = 0 then cert.posPivot else - cert.negTail i) * b i := by
          rw [sumRange_congr m _ (fun j => (if i = j then (1 : Int) else 0) *
            (sc * (if i = 0 then cert.posPivot else - cert.negTail i) * b j))]
          · exact sumRange_delta_left m i hi _
          · intro j _
            by_cases hij : i = j
            · subst hij; simp
            · simp [hij]
        rw [hRow]
        simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
      rw [hSimp, sumRange_scale_left]
      apply congrArg (sc * ·)
      -- Split `sumRange (n + 1) f = f 0 + sumRange n (fun k => f (k + 1))`
      have hSplit : ∀ (len : Nat) (f : Nat → Int),
          sumRange (len + 1) f = f 0 + sumRange len (fun k => f (k + 1)) := by
        intro len
        induction len with
        | zero => intro f; simp [sumRange]
        | succ l ihl =>
          intro f
          change sumRange (l + 1) f + f (l + 1) =
            f 0 + (sumRange l (fun k => f (k + 1)) + f (l + 1))
          rw [ihl f, Int.add_assoc]
      rw [hSplit n]
      simp only [ite_true]
      unfold tailSum
      have hTailNeg : sumRange n (fun k =>
            (if k + 1 = 0 then cert.posPivot else - cert.negTail (k + 1)) * (a (k + 1) * b (k + 1))) =
          - sumRange n (fun k => cert.negTail (k + 1) * (a (k + 1) * b (k + 1))) := by
        have hneg1 : ∀ z : Int, -z = (-1) * z := fun _ => by omega
        rw [hneg1, ← sumRange_scale_left]
        apply sumRange_congr
        intro k _
        simp [Int.neg_mul]
      rw [hTailNeg]
      omega
    have hScaleBilin : ∀ z1 z2 : Vec,
        quadBilin m H (matVec m cert.P (matVec m cert.Q z1))
          (matVec m cert.P (matVec m cert.Q z2)) =
          (s * s) * quadBilin m H z1 z2 := by
      intro z1 z2
      unfold quadBilin dotRange
      have hR : VecEqOn m (matVec m H (matVec m cert.P (matVec m cert.Q z2)))
          (fun i => s * matVec m H z2 i) := by
        intro i _
        change sumRange m (fun j => H i j * matVec m cert.P (matVec m cert.Q z2) j) =
          s * sumRange m (fun j => H i j * z2 j)
        rw [← sumRange_scale_left]
        apply sumRange_congr
        intro j hj
        rw [hPQ z2 j hj, Int.mul_left_comm]
      rw [sumRange_congr m _ (fun i => (s * z1 i) * (s * matVec m H z2 i))]
      · rw [← sumRange_scale_left]
        apply sumRange_congr
        intro i _
        simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
      · intro i hi
        rw [hPQ z1 i hi, hR i hi]
    have hRel : ∀ z1 z2 : Vec,
        sc * (cert.posPivot * (matVec m cert.Q z1 0 * matVec m cert.Q z2 0) -
          tailSum n cert.negTail (matVec m cert.Q z1) (matVec m cert.Q z2)) =
          (s * s) * quadBilin m H z1 z2 := by
      intro z1 z2
      rw [← hDiagEval, hCongBilin, hScaleBilin]
    have hs2_pos : 0 < s * s := by
      by_cases hsp : 0 < s
      · exact Int.mul_pos hsp hsp
      · have hsn : 0 < -s := by
          have hne := cert.h_adj_nonzero
          omega
        have : (-s) * (-s) = s * s := Int.neg_mul_neg s s
        rw [← this]
        exact Int.mul_pos hsn hsn
    have hu_nonneg : 0 ≤ cert.posPivot * (u 0 * u 0) - tailSum n cert.negTail u u := by
      have hprod : 0 ≤ sc * (cert.posPivot * (u 0 * u 0) - tailSum n cert.negTail u u) := by
        rw [hRel x x]
        exact Int.mul_nonneg (Int.le_of_lt hs2_pos) hxx
      by_cases hlt : cert.posPivot * (u 0 * u 0) - tailSum n cert.negTail u u < 0
      · have : sc * (cert.posPivot * (u 0 * u 0) - tailSum n cert.negTail u u) < 0 :=
          Int.mul_neg_of_pos_of_neg cert.h_scale_pos hlt
        omega
      · omega
    have hDiagCS := diagLorentzian_reverse_cs n cert.posPivot cert.negTail
      cert.h_posPivot cert.h_negTail_nonneg u v hu_nonneg
    have hScPos : 0 < (sc * sc) * ((s * s) * (s * s)) :=
      Int.mul_pos (Int.mul_pos cert.h_scale_pos cert.h_scale_pos) (Int.mul_pos hs2_pos hs2_pos)
    have hMulCS : (sc * (cert.posPivot * (u 0 * u 0) - tailSum n cert.negTail u u)) *
          (sc * (cert.posPivot * (v 0 * v 0) - tailSum n cert.negTail v v)) ≤
        (sc * (cert.posPivot * (u 0 * v 0) - tailSum n cert.negTail u v)) *
          (sc * (cert.posPivot * (u 0 * v 0) - tailSum n cert.negTail u v)) := by
      have hL : (sc * (cert.posPivot * (u 0 * u 0) - tailSum n cert.negTail u u)) *
            (sc * (cert.posPivot * (v 0 * v 0) - tailSum n cert.negTail v v)) =
          (sc * sc) * ((cert.posPivot * (u 0 * u 0) - tailSum n cert.negTail u u) *
            (cert.posPivot * (v 0 * v 0) - tailSum n cert.negTail v v)) := by
        simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
      have hR : (sc * (cert.posPivot * (u 0 * v 0) - tailSum n cert.negTail u v)) *
            (sc * (cert.posPivot * (u 0 * v 0) - tailSum n cert.negTail u v)) =
          (sc * sc) * ((cert.posPivot * (u 0 * v 0) - tailSum n cert.negTail u v) *
            (cert.posPivot * (u 0 * v 0) - tailSum n cert.negTail u v)) := by
        simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
      rw [hL, hR]
      exact Int.mul_le_mul_of_nonneg_left hDiagCS
        (Int.le_of_lt (Int.mul_pos cert.h_scale_pos cert.h_scale_pos))
    change (sc * (cert.posPivot * (matVec m cert.Q x 0 * matVec m cert.Q x 0) -
          tailSum n cert.negTail (matVec m cert.Q x) (matVec m cert.Q x))) *
        (sc * (cert.posPivot * (matVec m cert.Q y 0 * matVec m cert.Q y 0) -
          tailSum n cert.negTail (matVec m cert.Q y) (matVec m cert.Q y))) ≤
      (sc * (cert.posPivot * (matVec m cert.Q x 0 * matVec m cert.Q y 0) -
          tailSum n cert.negTail (matVec m cert.Q x) (matVec m cert.Q y))) *
        (sc * (cert.posPivot * (matVec m cert.Q x 0 * matVec m cert.Q y 0) -
          tailSum n cert.negTail (matVec m cert.Q x) (matVec m cert.Q y))) at hMulCS
    rw [hRel x x, hRel y y, hRel x y] at hMulCS
    have hFactorL : ((s * s) * quadBilin m H x x) * ((s * s) * quadBilin m H y y) =
        ((s * s) * (s * s)) * (quadBilin m H x x * quadBilin m H y y) := by
      simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    have hFactorR : ((s * s) * quadBilin m H x y) * ((s * s) * quadBilin m H x y) =
        ((s * s) * (s * s)) * (quadBilin m H x y * quadBilin m H x y) := by
      simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    rw [hFactorL, hFactorR] at hMulCS
    have hs4_pos : 0 < (s * s) * (s * s) := Int.mul_pos hs2_pos hs2_pos
    dsimp only [m] at *
    by_cases hbad : quadBilin (n + 1) H x y * quadBilin (n + 1) H x y <
        quadBilin (n + 1) H x x * quadBilin (n + 1) H y y
    · have : ((s * s) * (s * s)) * (quadBilin (n + 1) H x y * quadBilin (n + 1) H x y) <
          ((s * s) * (s * s)) * (quadBilin (n + 1) H x x * quadBilin (n + 1) H y y) :=
        Int.mul_lt_mul_of_pos_left hbad hs4_pos
      omega
    · omega
  refine ⟨hMain, ?_, ?_⟩
  · intro c0 c1 c2 hc0 hc2 cert
    have h00 : quadBilin 2 (mat2 (2 * c0) c1 c1 (2 * c2)) (vec2 1 0) (vec2 1 0) = 2 * c0 := by
      simp [quadBilin, dotRange, matVec, sumRange, mat2, vec2]
    have h11 : quadBilin 2 (mat2 (2 * c0) c1 c1 (2 * c2)) (vec2 0 1) (vec2 0 1) = 2 * c2 := by
      simp [quadBilin, dotRange, matVec, sumRange, mat2, vec2]
    have h01 : quadBilin 2 (mat2 (2 * c0) c1 c1 (2 * c2)) (vec2 1 0) (vec2 0 1) = c1 := by
      simp [quadBilin, dotRange, matVec, sumRange, mat2, vec2]
    have hCS := hMain 1 (mat2 (2 * c0) c1 c1 (2 * c2)) cert (vec2 1 0) (vec2 0 1)
      (by rw [h00]; omega)
    rw [h00, h11, h01] at hCS
    have hc0c2 : 0 ≤ c0 * c2 := Int.mul_nonneg hc0 hc2
    have h4 : (2 * c0) * (2 * c2) = 4 * (c0 * c2) := by
      have h22 : (2 : Int) * 2 = 4 := rfl
      calc
        (2 * c0) * (2 * c2) = ((2 : Int) * 2) * (c0 * c2) := by
          simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
        _ = 4 * (c0 * c2) := by rw [h22]
    have h2 : 2 * c0 * c2 = 2 * (c0 * c2) := by
      simp only [Int.mul_assoc]
    omega
  · intro k r iPrev iCur iNext hk hr hiPrev cert
    let H := masonHessian2 k r iPrev iCur iNext
    have hkp_pos : (0 : Int) < (k : Int) := by omega
    have hrp_pos : (0 : Int) < (r : Int) := by omega
    have h00 : quadBilin 2 H (vec2 1 0) (vec2 1 0) = ((r : Int) + 1) * (r : Int) * iPrev := by
      simp [H, masonHessian2, quadBilin, dotRange, matVec, sumRange, mat2, vec2]
    have h11 : quadBilin 2 H (vec2 0 1) (vec2 0 1) = (k : Int) * ((k : Int) + 1) * iNext := by
      simp [H, masonHessian2, quadBilin, dotRange, matVec, sumRange, mat2, vec2]
    have h01 : quadBilin 2 H (vec2 1 0) (vec2 0 1) = (k : Int) * (r : Int) * iCur := by
      simp [H, masonHessian2, quadBilin, dotRange, matVec, sumRange, mat2, vec2]
    have h00_nonneg : 0 ≤ quadBilin 2 H (vec2 1 0) (vec2 1 0) := by
      rw [h00]
      exact Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) hiPrev
    have hCS := hMain 1 H cert (vec2 1 0) (vec2 0 1) h00_nonneg
    rw [h00, h11, h01] at hCS
    have hkr_pos : 0 < (k : Int) * (r : Int) := Int.mul_pos hkp_pos hrp_pos
    have hFactorL : (((r : Int) + 1) * (r : Int) * iPrev) * ((k : Int) * ((k : Int) + 1) * iNext) =
        ((k : Int) * (r : Int)) * (iPrev * iNext * ((k : Int) + 1) * ((r : Int) + 1)) := by
      simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    have hFactorR : ((k : Int) * (r : Int) * iCur) * ((k : Int) * (r : Int) * iCur) =
        ((k : Int) * (r : Int)) * (iCur * iCur * (k : Int) * (r : Int)) := by
      simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
    rw [hFactorL, hFactorR] at hCS
    simp only [Int.ofNat_eq_natCast, Int.natCast_add]
    change iPrev * iNext * ((k : Int) + 1) * ((r : Int) + 1) ≤
      iCur * iCur * (k : Int) * (r : Int)
    by_cases hbad : iCur * iCur * (k : Int) * (r : Int) <
        iPrev * iNext * ((k : Int) + 1) * ((r : Int) + 1)
    · have : ((k : Int) * (r : Int)) * (iCur * iCur * (k : Int) * (r : Int)) <
          ((k : Int) * (r : Int)) * (iPrev * iNext * ((k : Int) + 1) * ((r : Int) + 1)) :=
        Int.mul_lt_mul_of_pos_left hbad hkr_pos
      omega
    · omega

theorem k41_doubled_weil_generator_rejected :
    (PrimitiveBasisCert doubledWeilFourfold70D → False) ∧
    ¬ AmbientSaturated doubledWeilFourfold70D.ambientDim doubledWeilFourfold70D.rank
        doubledWeilFourfold70D.basis := by
  constructor
  · intro cert
    have h00 := cert.h_left_inv 0 0 (by decide) (by decide)
    simp only [eyeMat, ite_true] at h00
    have hEven : matMul cert.retraction doubledWeilFourfold70D.ambientDim
          doubledWeilFourfold70D.basis 0 0 =
        2 * sumRange 70 (fun k => cert.retraction 0 k * weilFourfold70D.basis k 0) := by
      unfold matMul
      change sumRange 70 (fun k => cert.retraction 0 k * (2 * weilFourfold70D.basis k 0)) = _
      rw [← sumRange_scale_left]
      apply sumRange_congr
      intro k _
      rw [Int.mul_left_comm]
    rw [hEven] at h00
    omega
  · intro hSat
    let v : Vec := fun i => weilFourfold70D.basis i 0
    let α : Vec := vec2 1 0
    have hScaled : ∀ i, i < 70 → 2 * v i = matVec 2 doubledWeilFourfold70D.basis α i := by
      intro i _
      simp [matVec, sumRange, doubledWeilFourfold70D, α, vec2, v]
    rcases hSat 2 v α (by decide) hScaled with ⟨β, hβ⟩
    have h0 := hβ 0 (by decide)
    change 1 = matVec 2 doubledWeilFourfold70D.basis β 0 at h0
    have hB0 : matVec 2 doubledWeilFourfold70D.basis β 0 = 2 * β 0 := by
      simp [matVec, sumRange, doubledWeilFourfold70D, weilFourfold70D, mkParametricWeilPlane]
    rw [hB0] at h0
    omega

end W23B.WeilIndex
