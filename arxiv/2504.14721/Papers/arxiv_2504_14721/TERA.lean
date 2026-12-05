module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shenghan Mei, Ziqin He, Yidan Mei, Xin Mao,
   Anqi Dong, Ren Wang, Can Chen, "Data-driven model order reduction for T-Product-Based
   dynamical systems", arXiv:2504.14721 (v1), https://arxiv.org/abs/2504.14721. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_14721.TBTAlgorithmAndNorms

/-!
# T-Eigensystem Realization Algorithm (T-ERA) and Exact Recovery

This module formalizes generalized Hankel tensors, Markov parameters, the T-eigensystem realization
algorithm (T-ERA, Algorithm 3 and Eq. (15)), unfolded-LTI generalized Hankel permutation
compatibility, and exact Ho–Kalman Markov-parameter, transfer-function, Schur-stability,
controllability, observability, and $\mathcal{H}_\infty$-norm recovery from Section III-C of
`arXiv:2504.14721v1` under standard Lean axioms.

## Main declarations

1. **Markov parameters, generalized Hankel tensors, and block factorizations**: `tpdsMarkovParam`,
   `tpdsOut_impulse_eq_tpdsMarkovParam`, `genHankelTensor`, `hankelH`, `hankelHhat`, `hankelCol`,
   `hankelRow`, `observabilityBlockTensor`, `controllabilityBlockTensor`,
   `genHankelTensor_zero_eq_obs_tProd_ctrl`, `genHankelTensor_one_eq_obs_tProd_A_tProd_ctrl`,
   `hankelCol_eq_obs_tProd_B`, `hankelRow_eq_C_tProd_ctrl`.
2. **Unfolded-LTI generalized Hankel permutation compatibility**: `unfoldLinearSystem`,
   `ltiMarkovParam`, `ltiGenHankelMatrix`, `hankelUnfoldEquiv`,
   `ltiMarkovParam_unfoldLinearSystem`, `bcirc_genHankelTensor_reindex_eq_ltiGenHankelMatrix`.
3. **Algorithm 3 (T-ERA) and exact realization recovery**: `teraReduce`, `teraLeftFactor`,
   `teraRightFactor`, `teraReduce_eq_similarity`, `isTInverse_teraFactor_when_eq_dim`,
   `teraReduce_markov_eq`, `teraReduce_transferFun_eq`, `teraReduce_isTPDSSchurStable_iff`,
   `teraReduce_isTPDSControllable_iff`, `teraReduce_isTPDSObservable_iff`,
   `teraReduce_hInftyNorm_eq`.

## Source correspondence

- Section III-C, generalized Hankel tensor & Markov parameters (lines 613–622): `tpdsMarkovParam`,
  `tpdsOut_impulse_eq_tpdsMarkovParam`, `genHankelTensor`, `hankelH`, `hankelHhat`, `hankelCol`,
  `hankelRow`, `observabilityBlockTensor`, `controllabilityBlockTensor`,
  `genHankelTensor_zero_eq_obs_tProd_ctrl`, `genHankelTensor_one_eq_obs_tProd_A_tProd_ctrl`,
  `hankelCol_eq_obs_tProd_B`, `hankelRow_eq_C_tProd_ctrl`, `unfoldLinearSystem`,
  `ltiMarkovParam`, `ltiGenHankelMatrix`, `hankelUnfoldEquiv`,
  `bcirc_genHankelTensor_reindex_eq_ltiGenHankelMatrix`.
- Section III-C, Algorithm 3 (`alg:tera`) & Eq. (15) (lines 659–692): `teraReduce`,
  `teraLeftFactor`, `teraRightFactor`, `teraReduce_eq_similarity`,
  `isTInverse_teraFactor_when_eq_dim`, `teraReduce_markov_eq`, `teraReduce_transferFun_eq`,
  `teraReduce_isTPDSSchurStable_iff`, `teraReduce_isTPDSControllable_iff`,
  `teraReduce_isTPDSObservable_iff`, `teraReduce_hInftyNorm_eq`.

## Formalization notes

None.
-/

public section

open scoped BigOperators Kronecker Matrix ComplexOrder

namespace Papers.arxiv_2504_14721

/-! ### 1. Markov parameters, generalized Hankel tensors, and block factorizations -/

/-- The `j`-th Markov parameter `\mathscr{Z}_j = \mathscr{C} \circledast \mathscr{A}^j
\circledast \mathscr{B} \in R^{l \times m \times s}` of a discrete-time input-output TPDS. -/
def tpdsMarkovParam {n m l s : ℕ} {R : Type*} [Semiring R]
    (sys : TPDS n m l s R) (j : ℕ) : Tensor3 l m s R :=
  tProd (tProd sys.C (tPow sys.A j)) sys.B
theorem tpdsMarkovParam_def {n m l s : ℕ} {R : Type*} [Semiring R]
    (sys : TPDS n m l s R) (j : ℕ) :
    tpdsMarkovParam sys j = tProd (tProd sys.C (tPow sys.A j)) sys.B := by rfl
@[simp, grind =] theorem tpdsMarkovParam_apply {n m l s : ℕ} {R : Type*} [Semiring R]
    (sys : TPDS n m l s R) (j : ℕ) (d : Fin s) (i : Fin l) (r : Fin m) :
    tpdsMarkovParam sys j d i r = tProd (tProd sys.C (tPow sys.A j)) sys.B d i r := by rfl
@[simp] theorem tpdsMarkovParam_zero {n m l s : ℕ} [NeZero s] {R : Type*} [Semiring R]
    (sys : TPDS n m l s R) : tpdsMarkovParam sys 0 = tProd sys.C sys.B := by
  rw [tpdsMarkovParam_def, tPow_zero, tProd_tId]
theorem bcirc_tpdsMarkovParam {n m l s : ℕ} [NeZero s] {R : Type*} [Semiring R]
    (sys : TPDS n m l s R) (j : ℕ) :
    bcirc (tpdsMarkovParam sys j) = bcirc sys.C * (bcirc sys.A) ^ j * bcirc sys.B := by
  rw [tpdsMarkovParam_def, bcirc_tProd, bcirc_tProd, bcirc_tPow]
private lemma realFourierBlock_tPow {n s : ℕ} [NeZero s]
    (A : Tensor3 n n s ℝ) (j : ℕ) (k : Fin s) :
    realFourierBlock (tPow A j) k = (realFourierBlock A k) ^ j := by
  induction j with
  | zero => rw [tPow_zero, realFourierBlock_tId, pow_zero]
  | succ j ih => rw [tPow_succ, realFourierBlock_tProd, ih, pow_succ]
theorem realFourierBlock_tpdsMarkovParam {n m l s : ℕ} [NeZero s]
    (sys : TPDS n m l s ℝ) (j : ℕ) (k : Fin s) :
    realFourierBlock (tpdsMarkovParam sys j) k =
      realFourierBlock sys.C k * (realFourierBlock sys.A k) ^ j *
        realFourierBlock sys.B k := by
  rw [tpdsMarkovParam_def, realFourierBlock_tProd, realFourierBlock_tProd, realFourierBlock_tPow]

/-- Impulse-response interpretation of Markov parameters: starting from zero state
`\mathscr{X}(0) = 0` with unit T-identity impulse `\mathscr{U}(0) = \mathscr{I}_m` and
`\mathscr{U}(t) = 0` for `t \ge 1`, the output at time `j + 1` equals `tpdsMarkovParam sys j`. -/
theorem tpdsOut_impulse_eq_tpdsMarkovParam {n m l s : ℕ} [NeZero s] {R : Type*} [Semiring R]
    (sys : TPDS n m l s R) (j : ℕ) :
    sys.tpdsOut (sys.tpdsState 0 (fun t ↦ if t = 0 then tId m s else 0) (j + 1)) =
      tpdsMarkovParam sys j := by
  have hstate : ∀ k : ℕ,
      sys.tpdsState 0 (fun t ↦ if t = 0 then tId m s else 0) (k + 1) =
        tProd (tPow sys.A k) sys.B := by
    intro k
    induction k with
    | zero =>
      rw [tpdsState_succ, tpdsState_zero, tpdsStep_def, tProd_zero, zero_add,
        ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), tProd_tId, tPow_zero, tId_tProd]
    | succ k ih =>
      rw [tpdsState_succ, tpdsStep_def, ih,
        ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero k)), tProd_zero, add_zero,
        ← tProd_assoc, ← tPow_succ']
  rw [tpdsOut_def, hstate j, tpdsMarkovParam_def, tProd_assoc]

/-- Block generalized Hankel tensor `\mathscr{H}` (`shift = 0`) and shifted Hankel tensor
`\hat{\mathscr{H}}` (`shift = 1`) assembled from snapshot tensors `Z : ℕ → Tensor3 l m s R`. -/
def genHankelTensor {l m s : ℕ} {R : Type*} (Z : ℕ → Tensor3 l m s R)
    (L T : ℕ) (shift : ℕ := 0) : Tensor3 (l * (L + 1)) (m * (T + 1)) s R :=
  fun d ↦ Matrix.of fun i j ↦
    let p := finProdFinEquiv.symm (Fin.cast (Nat.mul_comm l (L + 1)) i)
    let q := finProdFinEquiv.symm (Fin.cast (Nat.mul_comm m (T + 1)) j)
    Z (p.1.val + q.1.val + shift) d p.2 q.2
theorem genHankelTensor_def {l m s : ℕ} {R : Type*} (Z : ℕ → Tensor3 l m s R) (L T shift : ℕ) :
    genHankelTensor Z L T shift = fun d ↦ Matrix.of fun i j ↦
      let p := finProdFinEquiv.symm (Fin.cast (Nat.mul_comm l (L + 1)) i)
      let q := finProdFinEquiv.symm (Fin.cast (Nat.mul_comm m (T + 1)) j)
      Z (p.1.val + q.1.val + shift) d p.2 q.2 := by rfl
@[simp, grind =] theorem genHankelTensor_apply {l m s : ℕ} {R : Type*}
    (Z : ℕ → Tensor3 l m s R) (L T shift : ℕ) (d : Fin s)
    (i : Fin (l * (L + 1))) (j : Fin (m * (T + 1))) :
    genHankelTensor Z L T shift d i j =
      let p := finProdFinEquiv.symm (Fin.cast (Nat.mul_comm l (L + 1)) i)
      let q := finProdFinEquiv.symm (Fin.cast (Nat.mul_comm m (T + 1)) j)
      Z (p.1.val + q.1.val + shift) d p.2 q.2 := by rfl
theorem genHankelTensor_block_apply {l m s : ℕ} {R : Type*} (Z : ℕ → Tensor3 l m s R)
    (L T shift : ℕ) (d : Fin s) (i_L : Fin (L + 1)) (i_l : Fin l)
    (j_T : Fin (T + 1)) (j_m : Fin m) :
    genHankelTensor Z L T shift d
        (Fin.cast (Nat.mul_comm (L + 1) l) (finProdFinEquiv (i_L, i_l)))
        (Fin.cast (Nat.mul_comm (T + 1) m) (finProdFinEquiv (j_T, j_m))) =
      Z (i_L.val + j_T.val + shift) d i_l j_m := by
  rw [genHankelTensor_apply]
  simp only [Fin.cast_cast, Fin.cast_refl, id_eq, Equiv.symm_apply_apply]

/-- Unshifted generalized Hankel tensor `\mathscr{H}` (`shift = 0`). -/
def hankelH {l m s : ℕ} {R : Type*} (Z : ℕ → Tensor3 l m s R) (L T : ℕ) :
    Tensor3 (l * (L + 1)) (m * (T + 1)) s R := genHankelTensor Z L T 0
theorem hankelH_def {l m s : ℕ} {R : Type*} (Z : ℕ → Tensor3 l m s R) (L T : ℕ) :
    hankelH Z L T = genHankelTensor Z L T 0 := by rfl
@[simp, grind =] theorem hankelH_apply {l m s : ℕ} {R : Type*} (Z : ℕ → Tensor3 l m s R)
    (L T : ℕ) (d : Fin s) (i : Fin (l * (L + 1))) (j : Fin (m * (T + 1))) :
    hankelH Z L T d i j = genHankelTensor Z L T 0 d i j := by rfl

/-- Time-shifted generalized Hankel tensor `\hat{\mathscr{H}}` (`shift = 1`). -/
def hankelHhat {l m s : ℕ} {R : Type*} (Z : ℕ → Tensor3 l m s R) (L T : ℕ) :
    Tensor3 (l * (L + 1)) (m * (T + 1)) s R := genHankelTensor Z L T 1
theorem hankelHhat_def {l m s : ℕ} {R : Type*} (Z : ℕ → Tensor3 l m s R) (L T : ℕ) :
    hankelHhat Z L T = genHankelTensor Z L T 1 := by rfl
@[simp, grind =] theorem hankelHhat_apply {l m s : ℕ} {R : Type*} (Z : ℕ → Tensor3 l m s R)
    (L T : ℕ) (d : Fin s) (i : Fin (l * (L + 1))) (j : Fin (m * (T + 1))) :
    hankelHhat Z L T d i j = genHankelTensor Z L T 1 d i j := by rfl

/-- First block column `\mathscr{H}_{\text{col}} \in R^{(l(L+1)) \times m \times s}` stacking
snapshots `Z 0, Z 1, ..., Z L` vertically. -/
def hankelCol {l m s : ℕ} {R : Type*} (Z : ℕ → Tensor3 l m s R) (L : ℕ) :
    Tensor3 (l * (L + 1)) m s R :=
  fun d ↦ Matrix.of fun i j ↦
    let p := finProdFinEquiv.symm (Fin.cast (Nat.mul_comm l (L + 1)) i)
    Z p.1.val d p.2 j
theorem hankelCol_def {l m s : ℕ} {R : Type*} (Z : ℕ → Tensor3 l m s R) (L : ℕ) :
    hankelCol Z L = fun d ↦ Matrix.of fun i j ↦
      let p := finProdFinEquiv.symm (Fin.cast (Nat.mul_comm l (L + 1)) i)
      Z p.1.val d p.2 j := by rfl
@[simp, grind =] theorem hankelCol_apply {l m s : ℕ} {R : Type*} (Z : ℕ → Tensor3 l m s R)
    (L : ℕ) (d : Fin s) (i : Fin (l * (L + 1))) (j : Fin m) :
    hankelCol Z L d i j =
      let p := finProdFinEquiv.symm (Fin.cast (Nat.mul_comm l (L + 1)) i)
      Z p.1.val d p.2 j := by rfl
theorem hankelCol_eq_firstBlockCol {l m s : ℕ} {R : Type*} (Z : ℕ → Tensor3 l m s R)
    (L T : ℕ) (d : Fin s) (i : Fin (l * (L + 1))) (j : Fin m) :
    hankelCol Z L d i j =
      genHankelTensor Z L T 0 d i
        (Fin.cast (Nat.mul_comm (T + 1) m) (finProdFinEquiv (0, j))) := by
  rw [hankelCol_apply, genHankelTensor_apply]
  simp only [Fin.cast_cast, Fin.cast_refl, id_eq, Equiv.symm_apply_apply,
    Fin.coe_ofNat_eq_mod, Nat.zero_mod, add_zero]

/-- First block row `\mathscr{H}_{\text{row}} \in R^{l \times (m(T+1)) \times s}` concatenating
snapshots `Z 0, Z 1, ..., Z T` horizontally. -/
def hankelRow {l m s : ℕ} {R : Type*} (Z : ℕ → Tensor3 l m s R) (T : ℕ) :
    Tensor3 l (m * (T + 1)) s R :=
  fun d ↦ Matrix.of fun i j ↦
    let q := finProdFinEquiv.symm (Fin.cast (Nat.mul_comm m (T + 1)) j)
    Z q.1.val d i q.2
theorem hankelRow_def {l m s : ℕ} {R : Type*} (Z : ℕ → Tensor3 l m s R) (T : ℕ) :
    hankelRow Z T = fun d ↦ Matrix.of fun i j ↦
      let q := finProdFinEquiv.symm (Fin.cast (Nat.mul_comm m (T + 1)) j)
      Z q.1.val d i q.2 := by rfl
@[simp, grind =] theorem hankelRow_apply {l m s : ℕ} {R : Type*} (Z : ℕ → Tensor3 l m s R)
    (T : ℕ) (d : Fin s) (i : Fin l) (j : Fin (m * (T + 1))) :
    hankelRow Z T d i j =
      let q := finProdFinEquiv.symm (Fin.cast (Nat.mul_comm m (T + 1)) j)
      Z q.1.val d i q.2 := by rfl
theorem hankelRow_eq_firstBlockRow {l m s : ℕ} {R : Type*} (Z : ℕ → Tensor3 l m s R)
    (L T : ℕ) (d : Fin s) (i : Fin l) (j : Fin (m * (T + 1))) :
    hankelRow Z T d i j =
      genHankelTensor Z L T 0 d
        (Fin.cast (Nat.mul_comm (L + 1) l) (finProdFinEquiv (0, i))) j := by
  rw [hankelRow_apply, genHankelTensor_apply]
  simp only [Fin.cast_cast, Fin.cast_refl, id_eq, Equiv.symm_apply_apply,
    Fin.coe_ofNat_eq_mod, Nat.zero_mod, zero_add, add_zero]

/-- Extended TPDS observability block tensor
`[\mathscr{C}; \mathscr{C} \circledast \mathscr{A}; \dots;
\mathscr{C} \circledast \mathscr{A}^L] \in R^{(l(L+1)) \times n \times s}`. -/
def observabilityBlockTensor {n m l s : ℕ} {R : Type*} [Semiring R]
    (sys : TPDS n m l s R) (L : ℕ) : Tensor3 (l * (L + 1)) n s R :=
  fun d ↦ Matrix.of fun i j ↦
    let p := finProdFinEquiv.symm (Fin.cast (Nat.mul_comm l (L + 1)) i)
    tProd sys.C (tPow sys.A p.1.val) d p.2 j
theorem observabilityBlockTensor_def {n m l s : ℕ} {R : Type*} [Semiring R]
    (sys : TPDS n m l s R) (L : ℕ) :
    observabilityBlockTensor sys L = fun d ↦ Matrix.of fun i j ↦
      let p := finProdFinEquiv.symm (Fin.cast (Nat.mul_comm l (L + 1)) i)
      tProd sys.C (tPow sys.A p.1.val) d p.2 j := by rfl
@[simp, grind =] theorem observabilityBlockTensor_apply {n m l s : ℕ} {R : Type*} [Semiring R]
    (sys : TPDS n m l s R) (L : ℕ) (d : Fin s) (i : Fin (l * (L + 1))) (j : Fin n) :
    observabilityBlockTensor sys L d i j =
      let p := finProdFinEquiv.symm (Fin.cast (Nat.mul_comm l (L + 1)) i)
      tProd sys.C (tPow sys.A p.1.val) d p.2 j := by rfl

/-- Extended TPDS controllability block tensor
`[\mathscr{B}, \mathscr{A} \circledast \mathscr{B}, \dots,
\mathscr{A}^T \circledast \mathscr{B}] \in R^{n \times (m(T+1)) \times s}`. -/
def controllabilityBlockTensor {n m l s : ℕ} {R : Type*} [Semiring R]
    (sys : TPDS n m l s R) (T : ℕ) : Tensor3 n (m * (T + 1)) s R :=
  fun d ↦ Matrix.of fun i j ↦
    let q := finProdFinEquiv.symm (Fin.cast (Nat.mul_comm m (T + 1)) j)
    tProd (tPow sys.A q.1.val) sys.B d i q.2
theorem controllabilityBlockTensor_def {n m l s : ℕ} {R : Type*} [Semiring R]
    (sys : TPDS n m l s R) (T : ℕ) :
    controllabilityBlockTensor sys T = fun d ↦ Matrix.of fun i j ↦
      let q := finProdFinEquiv.symm (Fin.cast (Nat.mul_comm m (T + 1)) j)
      tProd (tPow sys.A q.1.val) sys.B d i q.2 := by rfl
@[simp, grind =] theorem controllabilityBlockTensor_apply {n m l s : ℕ} {R : Type*} [Semiring R]
    (sys : TPDS n m l s R) (T : ℕ) (d : Fin s) (i : Fin n) (j : Fin (m * (T + 1))) :
    controllabilityBlockTensor sys T d i j =
      let q := finProdFinEquiv.symm (Fin.cast (Nat.mul_comm m (T + 1)) j)
      tProd (tPow sys.A q.1.val) sys.B d i q.2 := by rfl

private lemma genHankelTensor_shift_eq {n m l s : ℕ} {R : Type*} [Semiring R]
    (sys : TPDS n m l s R) (L T shift : ℕ) :
    genHankelTensor (tpdsMarkovParam sys) L T shift =
      tProd (tProd (observabilityBlockTensor sys L) (tPow sys.A shift))
        (controllabilityBlockTensor sys T) := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · ext d; exact d.elim0
  · have : NeZero s := ⟨hs.ne'⟩
    have hO (c : Fin s) (a : Fin (l * (L + 1))) (b : Fin n) :
        tProd (observabilityBlockTensor sys L) (tPow sys.A shift) c a b =
          let pa := finProdFinEquiv.symm (Fin.cast (Nat.mul_comm l (L + 1)) a)
          tProd sys.C (tPow sys.A (pa.1.val + shift)) c pa.2 b := by
      let pa := finProdFinEquiv.symm (Fin.cast (Nat.mul_comm l (L + 1)) a)
      have hterm :
          tProd (observabilityBlockTensor sys L) (tPow sys.A shift) c a b =
            tProd (tProd sys.C (tPow sys.A pa.1.val)) (tPow sys.A shift) c pa.2 b := by
        simp only [tProd_frontalSlice, Matrix.sum_apply, Matrix.mul_apply,
          observabilityBlockTensor_apply, pa]
      rw [hterm, tProd_assoc, ← tPow_add]
    ext d i j
    let p := finProdFinEquiv.symm (Fin.cast (Nat.mul_comm l (L + 1)) i)
    let q := finProdFinEquiv.symm (Fin.cast (Nat.mul_comm m (T + 1)) j)
    have hsum :
        tProd (tProd (observabilityBlockTensor sys L) (tPow sys.A shift))
            (controllabilityBlockTensor sys T) d i j =
          tProd (tProd sys.C (tPow sys.A (p.1.val + shift)))
            (tProd (tPow sys.A q.1.val) sys.B) d p.2 q.2 := by
      rw [tProd_frontalSlice, tProd_frontalSlice]
      simp only [Matrix.sum_apply, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hO (d - x) i k, controllabilityBlockTensor_apply]
    have ht :
        tProd (tProd sys.C (tPow sys.A (p.1.val + q.1.val + shift))) sys.B =
          tProd (tProd sys.C (tPow sys.A (p.1.val + shift)))
            (tProd (tPow sys.A q.1.val) sys.B) := by
      rw [show p.1.val + q.1.val + shift = (p.1.val + shift) + q.1.val by omega,
        tPow_add, ← tProd_assoc sys.C, tProd_assoc]
    rw [genHankelTensor_apply, tpdsMarkovParam_apply, hsum]
    exact congrFun (congrFun (congrFun ht d) p.2) q.2

/-- Exact Hankel factorization `\mathscr{H} = \mathscr{O}_L \circledast \mathscr{C}_T`
for the unshifted generalized Hankel tensor (`shift = 0`). -/
theorem genHankelTensor_zero_eq_obs_tProd_ctrl {n m l s : ℕ} {R : Type*} [Semiring R]
    (sys : TPDS n m l s R) (L T : ℕ) :
    genHankelTensor (tpdsMarkovParam sys) L T 0 =
      tProd (observabilityBlockTensor sys L) (controllabilityBlockTensor sys T) := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · ext d; exact d.elim0
  · have : NeZero s := ⟨hs.ne'⟩
    rw [genHankelTensor_shift_eq sys L T 0, tPow_zero, tProd_tId]

/-- Exact shifted Hankel factorization `\hat{\mathscr{H}} = \mathscr{O}_L \circledast \mathscr{A}
\circledast \mathscr{C}_T` (`shift = 1`). -/
theorem genHankelTensor_one_eq_obs_tProd_A_tProd_ctrl {n m l s : ℕ} {R : Type*} [Semiring R]
    (sys : TPDS n m l s R) (L T : ℕ) :
    genHankelTensor (tpdsMarkovParam sys) L T 1 =
      tProd (tProd (observabilityBlockTensor sys L) sys.A) (controllabilityBlockTensor sys T) := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · ext d; exact d.elim0
  · have : NeZero s := ⟨hs.ne'⟩
    rw [genHankelTensor_shift_eq sys L T 1, tPow_one]

/-- Factorization of the first Hankel block column `\mathscr{H}_{\text{col}} = \mathscr{O}_L
\circledast \mathscr{B}`. -/
theorem hankelCol_eq_obs_tProd_B {n m l s : ℕ} {R : Type*} [Semiring R]
    (sys : TPDS n m l s R) (L : ℕ) :
    hankelCol (tpdsMarkovParam sys) L = tProd (observabilityBlockTensor sys L) sys.B := by
  ext d i j
  rw [hankelCol_apply, tpdsMarkovParam_apply]
  simp only [tProd_frontalSlice, Matrix.sum_apply, Matrix.mul_apply,
    observabilityBlockTensor_apply]

/-- Factorization of the first Hankel block row `\mathscr{H}_{\text{row}} = \mathscr{C}
\circledast \mathscr{C}_T`. -/
theorem hankelRow_eq_C_tProd_ctrl {n m l s : ℕ} {R : Type*} [Semiring R]
    (sys : TPDS n m l s R) (T : ℕ) :
    hankelRow (tpdsMarkovParam sys) T = tProd sys.C (controllabilityBlockTensor sys T) := by
  ext d i j
  rw [hankelRow_apply, tpdsMarkovParam_apply, tProd_assoc]
  simp only [tProd_frontalSlice, Matrix.sum_apply, Matrix.mul_apply,
    controllabilityBlockTensor_apply]

/-! ### 2. Unfolded-LTI generalized Hankel permutation compatibility -/

/-- Unfolded discrete-time LTI representation `(\xi(\mathscr{A}), \xi(\mathscr{B}),
\xi(\mathscr{C}))` of a TPDS on flattened coordinates `Fin (s * n)`, `Fin (s * m)`,
`Fin (s * l)`. -/
def unfoldLinearSystem {n m l s : ℕ} (R : Type*) (sys : TPDS n m l s R) :
    LinearSystem (s * n) (s * m) (s * l) R where
  A := (bcirc sys.A).reindex finProdFinEquiv finProdFinEquiv
  B := (bcirc sys.B).reindex finProdFinEquiv finProdFinEquiv
  C := (bcirc sys.C).reindex finProdFinEquiv finProdFinEquiv
theorem unfoldLinearSystem_def {n m l s : ℕ} {R : Type*} (sys : TPDS n m l s R) :
    unfoldLinearSystem R sys =
      { A := (bcirc sys.A).reindex finProdFinEquiv finProdFinEquiv
        B := (bcirc sys.B).reindex finProdFinEquiv finProdFinEquiv
        C := (bcirc sys.C).reindex finProdFinEquiv finProdFinEquiv } := by rfl
@[simp, grind =] theorem unfoldLinearSystem_A {n m l s : ℕ} {R : Type*} (sys : TPDS n m l s R) :
    (unfoldLinearSystem R sys).A = (bcirc sys.A).reindex finProdFinEquiv finProdFinEquiv := by
  rfl
@[simp, grind =] theorem unfoldLinearSystem_B {n m l s : ℕ} {R : Type*} (sys : TPDS n m l s R) :
    (unfoldLinearSystem R sys).B = (bcirc sys.B).reindex finProdFinEquiv finProdFinEquiv := by
  rfl
@[simp, grind =] theorem unfoldLinearSystem_C {n m l s : ℕ} {R : Type*} (sys : TPDS n m l s R) :
    (unfoldLinearSystem R sys).C = (bcirc sys.C).reindex finProdFinEquiv finProdFinEquiv := by
  rfl

/-- The `j`-th Markov parameter `\textbf{Z}_j = \textbf{C} \textbf{A}^j \textbf{B}` of a
discrete-time LTI system. -/
def ltiMarkovParam {n m l : ℕ} {R : Type*} [Semiring R]
    (sys : LinearSystem n m l R) (j : ℕ) : Matrix (Fin l) (Fin m) R :=
  sys.C * sys.A ^ j * sys.B
theorem ltiMarkovParam_def {n m l : ℕ} {R : Type*} [Semiring R]
    (sys : LinearSystem n m l R) (j : ℕ) :
    ltiMarkovParam sys j = sys.C * sys.A ^ j * sys.B := by rfl
@[simp, grind =] theorem ltiMarkovParam_apply {n m l : ℕ} {R : Type*} [Semiring R]
    (sys : LinearSystem n m l R) (j : ℕ) (i : Fin l) (r : Fin m) :
    ltiMarkovParam sys j i r = (sys.C * sys.A ^ j * sys.B) i r := by rfl

/-- Standard LTI generalized Hankel matrix assembled from Markov parameters `Z : ℕ → Matrix (Fin l)
(Fin m) R`. -/
def ltiGenHankelMatrix {l m : ℕ} {R : Type*} (Z : ℕ → Matrix (Fin l) (Fin m) R)
    (L T : ℕ) (shift : ℕ := 0) : Matrix (Fin (l * (L + 1))) (Fin (m * (T + 1))) R :=
  Matrix.of fun i j ↦
    let p := finProdFinEquiv.symm (Fin.cast (Nat.mul_comm l (L + 1)) i)
    let q := finProdFinEquiv.symm (Fin.cast (Nat.mul_comm m (T + 1)) j)
    Z (p.1.val + q.1.val + shift) p.2 q.2
theorem ltiGenHankelMatrix_def {l m : ℕ} {R : Type*} (Z : ℕ → Matrix (Fin l) (Fin m) R)
    (L T shift : ℕ) :
    ltiGenHankelMatrix Z L T shift = Matrix.of fun i j ↦
      let p := finProdFinEquiv.symm (Fin.cast (Nat.mul_comm l (L + 1)) i)
      let q := finProdFinEquiv.symm (Fin.cast (Nat.mul_comm m (T + 1)) j)
      Z (p.1.val + q.1.val + shift) p.2 q.2 := by rfl
@[simp, grind =] theorem ltiGenHankelMatrix_apply {l m : ℕ} {R : Type*}
    (Z : ℕ → Matrix (Fin l) (Fin m) R) (L T shift : ℕ)
    (i : Fin (l * (L + 1))) (j : Fin (m * (T + 1))) :
    ltiGenHankelMatrix Z L T shift i j =
      let p := finProdFinEquiv.symm (Fin.cast (Nat.mul_comm l (L + 1)) i)
      let q := finProdFinEquiv.symm (Fin.cast (Nat.mul_comm m (T + 1)) j)
      Z (p.1.val + q.1.val + shift) p.2 q.2 := by rfl

/-- Permutation equivalence rearranging block-circulant coordinates `(a, (i_B, i_d))` on
`Fin s × Fin (d * (B + 1))` into unfolded LTI Hankel coordinates `(i_B, (a, i_d))` on
`Fin ((s * d) * (B + 1))`. -/
def hankelUnfoldEquiv (s d B : ℕ) : Fin s × Fin (d * (B + 1)) ≃ Fin ((s * d) * (B + 1)) :=
  ((Equiv.refl (Fin s)).prodCongr
      ((Fin.castOrderIso (Nat.mul_comm d (B + 1))).toEquiv.trans finProdFinEquiv.symm)).trans
    (((Equiv.prodComm (Fin s) (Fin (B + 1) × Fin d)).trans
        (Equiv.prodAssoc (Fin (B + 1)) (Fin d) (Fin s))).trans
      (((Equiv.refl (Fin (B + 1))).prodCongr
          ((Equiv.prodComm (Fin d) (Fin s)).trans finProdFinEquiv)).trans
        (finProdFinEquiv.trans (Fin.castOrderIso (Nat.mul_comm (B + 1) (s * d))).toEquiv)))
private lemma hankelUnfoldEquiv_apply_pair (s d B : ℕ)
    (a : Fin s) (b : Fin (B + 1)) (c : Fin d) :
    hankelUnfoldEquiv s d B
        (a, Fin.cast (Nat.mul_comm (B + 1) d) (finProdFinEquiv (b, c))) =
      Fin.cast (Nat.mul_comm (B + 1) (s * d))
        (finProdFinEquiv (b, finProdFinEquiv (a, c))) := by
  simp [hankelUnfoldEquiv]
private lemma hankelUnfoldEquiv_symm_pair (s d B : ℕ) (i : Fin ((s * d) * (B + 1))) :
    let p := finProdFinEquiv.symm (Fin.cast (Nat.mul_comm (s * d) (B + 1)) i)
    let a := finProdFinEquiv.symm p.2
    (hankelUnfoldEquiv s d B).symm i =
      (a.1, Fin.cast (Nat.mul_comm (B + 1) d) (finProdFinEquiv (p.1, a.2))) := by
  rw [Equiv.symm_apply_eq, hankelUnfoldEquiv_apply_pair]
  simp only [Prod.mk.eta, finProdFinEquiv.apply_symm_apply, Fin.cast_cast, Fin.cast_eq_self]
private lemma reindex_mul_reindex {α β γ α' β' γ' R : Type*}
    [Fintype β] [Fintype β'] [NonUnitalNonAssocSemiring R]
    (e₁ : α ≃ α') (e₂ : β ≃ β') (e₃ : γ ≃ γ') (M : Matrix α β R) (N : Matrix β γ R) :
    M.reindex e₁ e₂ * N.reindex e₂ e₃ = (M * N).reindex e₁ e₃ := by
  ext i k
  simp only [Matrix.mul_apply, Matrix.reindex_apply]
  exact Fintype.sum_equiv e₂.symm _ _ fun _ ↦ rfl
private lemma reindex_pow_eq {α α' R : Type*} [Fintype α] [Fintype α']
    [DecidableEq α] [DecidableEq α'] [Semiring R] (e : α ≃ α') (M : Matrix α α R) (j : ℕ) :
    (M.reindex e e) ^ j = (M ^ j).reindex e e := by
  induction j with
  | zero => ext i k; simp [Matrix.reindex_apply, Matrix.one_apply, e.symm.apply_eq_iff_eq]
  | succ j ih => rw [pow_succ, ih, reindex_mul_reindex, ← pow_succ]
theorem ltiMarkovParam_unfoldLinearSystem {n m l s : ℕ} [NeZero s] {R : Type*} [Semiring R]
    (sys : TPDS n m l s R) (j : ℕ) :
    ltiMarkovParam (unfoldLinearSystem R sys) j =
      (bcirc (tpdsMarkovParam sys j)).reindex finProdFinEquiv finProdFinEquiv := by
  rw [ltiMarkovParam_def, unfoldLinearSystem_A, unfoldLinearSystem_B, unfoldLinearSystem_C,
    reindex_pow_eq, reindex_mul_reindex, reindex_mul_reindex, ← bcirc_tpdsMarkovParam]

/-- **Unfolded-LTI generalized Hankel compatibility**: under row and column permutations
`hankelUnfoldEquiv`, the block-circulant matrix `\xi(\mathscr{H})` coincides with the LTI
generalized Hankel matrix of the unfolded system `(\xi(\mathscr{A}), \xi(\mathscr{B}),
\xi(\mathscr{C}))`. -/
theorem bcirc_genHankelTensor_reindex_eq_ltiGenHankelMatrix {n m l s : ℕ} {R : Type*} [Semiring R]
    (sys : TPDS n m l s R) (L T shift : ℕ) :
    (bcirc (genHankelTensor (tpdsMarkovParam sys) L T shift)).reindex
        (hankelUnfoldEquiv s l L) (hankelUnfoldEquiv s m T) =
      ltiGenHankelMatrix (ltiMarkovParam (unfoldLinearSystem R sys)) L T shift := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · ext i; exact (Fin.cast (by ring) i : Fin 0).elim0
  · have : NeZero s := ⟨hs.ne'⟩
    ext i j
    rw [Matrix.reindex_apply, Matrix.submatrix_apply, ltiGenHankelMatrix_apply]
    simp only [ltiMarkovParam_unfoldLinearSystem, Matrix.reindex_apply, Matrix.submatrix_apply]
    rw [hankelUnfoldEquiv_symm_pair s l L i, hankelUnfoldEquiv_symm_pair s m T j,
      bcirc_apply, genHankelTensor_block_apply, bcirc_apply]

/-! ### 3. Algorithm 3 (T-ERA) and exact realization recovery -/

/-- Reduced input-output TPDS produced by T-ERA from snapshot Hankel tensors
`\mathscr{H}, \hat{\mathscr{H}}, \mathscr{H}_{\text{col}}, \mathscr{H}_{\text{row}}` and
truncated T-SVD factors `(\mathscr{U}, \mathscr{S}, \mathscr{V})`. -/
noncomputable def teraReduce {l m L T r s : ℕ} (Z : ℕ → Tensor3 l m s ℝ)
    (U : Tensor3 (l * (L + 1)) r s ℝ) (S : Tensor3 r r s ℝ)
    (V : Tensor3 (m * (T + 1)) r s ℝ) : TPDS r m l s ℝ where
  A := tProd (realFDiagInvSqrt S)
    (tProd (tTranspose U) (tProd (genHankelTensor Z L T 1) (tProd V (realFDiagInvSqrt S))))
  B := tProd (realFDiagInvSqrt S) (tProd (tTranspose U) (hankelCol Z L))
  C := tProd (hankelRow Z T) (tProd V (realFDiagInvSqrt S))
theorem teraReduce_def {l m L T r s : ℕ} (Z : ℕ → Tensor3 l m s ℝ)
    (U : Tensor3 (l * (L + 1)) r s ℝ) (S : Tensor3 r r s ℝ)
    (V : Tensor3 (m * (T + 1)) r s ℝ) :
    teraReduce Z U S V =
      { A := tProd (realFDiagInvSqrt S)
          (tProd (tTranspose U) (tProd (genHankelTensor Z L T 1) (tProd V (realFDiagInvSqrt S))))
        B := tProd (realFDiagInvSqrt S) (tProd (tTranspose U) (hankelCol Z L))
        C := tProd (hankelRow Z T) (tProd V (realFDiagInvSqrt S)) } := by rfl
@[simp, grind =] theorem teraReduce_A {l m L T r s : ℕ} (Z : ℕ → Tensor3 l m s ℝ)
    (U : Tensor3 (l * (L + 1)) r s ℝ) (S : Tensor3 r r s ℝ)
    (V : Tensor3 (m * (T + 1)) r s ℝ) :
    (teraReduce Z U S V).A =
      tProd (realFDiagInvSqrt S)
        (tProd (tTranspose U)
          (tProd (genHankelTensor Z L T 1) (tProd V (realFDiagInvSqrt S)))) := by rfl
@[simp, grind =] theorem teraReduce_B {l m L T r s : ℕ} (Z : ℕ → Tensor3 l m s ℝ)
    (U : Tensor3 (l * (L + 1)) r s ℝ) (S : Tensor3 r r s ℝ)
    (V : Tensor3 (m * (T + 1)) r s ℝ) :
    (teraReduce Z U S V).B =
      tProd (realFDiagInvSqrt S) (tProd (tTranspose U) (hankelCol Z L)) := by rfl
@[simp, grind =] theorem teraReduce_C {l m L T r s : ℕ} (Z : ℕ → Tensor3 l m s ℝ)
    (U : Tensor3 (l * (L + 1)) r s ℝ) (S : Tensor3 r r s ℝ)
    (V : Tensor3 (m * (T + 1)) r s ℝ) :
    (teraReduce Z U S V).C =
      tProd (hankelRow Z T) (tProd V (realFDiagInvSqrt S)) := by rfl
theorem realFourierBlock_teraReduce_A {l m L T r s : ℕ} (Z : ℕ → Tensor3 l m s ℝ)
    (U : Tensor3 (l * (L + 1)) r s ℝ) (S : Tensor3 r r s ℝ)
    (V : Tensor3 (m * (T + 1)) r s ℝ) (k : Fin s) :
    realFourierBlock (teraReduce Z U S V).A k =
      realFourierBlock (realFDiagInvSqrt S) k * (realFourierBlock U k)ᴴ *
        realFourierBlock (genHankelTensor Z L T 1) k *
        realFourierBlock V k * realFourierBlock (realFDiagInvSqrt S) k := by
  rw [teraReduce_A, realFourierBlock_tProd, realFourierBlock_tProd, realFourierBlock_tProd,
    realFourierBlock_tProd, realFourierBlock_tTranspose]
  simp only [Matrix.mul_assoc]
theorem realFourierBlock_teraReduce_B {l m L T r s : ℕ} (Z : ℕ → Tensor3 l m s ℝ)
    (U : Tensor3 (l * (L + 1)) r s ℝ) (S : Tensor3 r r s ℝ)
    (V : Tensor3 (m * (T + 1)) r s ℝ) (k : Fin s) :
    realFourierBlock (teraReduce Z U S V).B k =
      realFourierBlock (realFDiagInvSqrt S) k * (realFourierBlock U k)ᴴ *
        realFourierBlock (hankelCol Z L) k := by
  rw [teraReduce_B, realFourierBlock_tProd, realFourierBlock_tProd, realFourierBlock_tTranspose,
    Matrix.mul_assoc]
theorem realFourierBlock_teraReduce_C {l m L T r s : ℕ} (Z : ℕ → Tensor3 l m s ℝ)
    (U : Tensor3 (l * (L + 1)) r s ℝ) (S : Tensor3 r r s ℝ)
    (V : Tensor3 (m * (T + 1)) r s ℝ) (k : Fin s) :
    realFourierBlock (teraReduce Z U S V).C k =
      realFourierBlock (hankelRow Z T) k * realFourierBlock V k *
        realFourierBlock (realFDiagInvSqrt S) k := by
  rw [teraReduce_C, realFourierBlock_tProd, realFourierBlock_tProd, Matrix.mul_assoc]

/-- Left T-ERA state-space factor
`\mathscr{M}_{\text{L}} = \mathscr{S}^{-1/2} \circledast \mathscr{U}^\top \circledast
\mathscr{O}_L \in \mathbb{R}^{r \times n \times s}`. -/
noncomputable def teraLeftFactor {n m l L r s : ℕ} (sys : TPDS n m l s ℝ)
    (U : Tensor3 (l * (L + 1)) r s ℝ) (S : Tensor3 r r s ℝ) : Tensor3 r n s ℝ :=
  tProd (realFDiagInvSqrt S) (tProd (tTranspose U) (observabilityBlockTensor sys L))
theorem teraLeftFactor_def {n m l L r s : ℕ} (sys : TPDS n m l s ℝ)
    (U : Tensor3 (l * (L + 1)) r s ℝ) (S : Tensor3 r r s ℝ) :
    teraLeftFactor sys U S =
      tProd (realFDiagInvSqrt S) (tProd (tTranspose U) (observabilityBlockTensor sys L)) := by
  rfl
@[simp, grind =] theorem teraLeftFactor_apply {n m l L r s : ℕ} (sys : TPDS n m l s ℝ)
    (U : Tensor3 (l * (L + 1)) r s ℝ) (S : Tensor3 r r s ℝ)
    (d : Fin s) (i : Fin r) (j : Fin n) :
    teraLeftFactor sys U S d i j =
      tProd (realFDiagInvSqrt S) (tProd (tTranspose U) (observabilityBlockTensor sys L))
        d i j := by rfl

/-- Right T-ERA state-space factor
`\mathscr{M}_{\text{R}} = \mathscr{C}_T \circledast \mathscr{V} \circledast \mathscr{S}^{-1/2}
\in \mathbb{R}^{n \times r \times s}`. -/
noncomputable def teraRightFactor {n m l T r s : ℕ} (sys : TPDS n m l s ℝ)
    (V : Tensor3 (m * (T + 1)) r s ℝ) (S : Tensor3 r r s ℝ) : Tensor3 n r s ℝ :=
  tProd (controllabilityBlockTensor sys T) (tProd V (realFDiagInvSqrt S))
theorem teraRightFactor_def {n m l T r s : ℕ} (sys : TPDS n m l s ℝ)
    (V : Tensor3 (m * (T + 1)) r s ℝ) (S : Tensor3 r r s ℝ) :
    teraRightFactor sys V S =
      tProd (controllabilityBlockTensor sys T) (tProd V (realFDiagInvSqrt S)) := by rfl
@[simp, grind =] theorem teraRightFactor_apply {n m l T r s : ℕ} (sys : TPDS n m l s ℝ)
    (V : Tensor3 (m * (T + 1)) r s ℝ) (S : Tensor3 r r s ℝ)
    (d : Fin s) (i : Fin n) (j : Fin r) :
    teraRightFactor sys V S d i j =
      tProd (controllabilityBlockTensor sys T) (tProd V (realFDiagInvSqrt S)) d i j := by rfl

/-- Factorization of the T-ERA reduced TPDS through `teraLeftFactor` and `teraRightFactor`:
`\mathscr{A}_{\text{red}} = \mathscr{M}_{\text{L}} \circledast \mathscr{A} \circledast
\mathscr{M}_{\text{R}}`, `\mathscr{B}_{\text{red}} = \mathscr{M}_{\text{L}} \circledast
\mathscr{B}`, and `\mathscr{C}_{\text{red}} = \mathscr{C} \circledast \mathscr{M}_{\text{R}}`. -/
theorem teraReduce_eq_similarity {n m l L T r s : ℕ} (sys : TPDS n m l s ℝ)
    (U : Tensor3 (l * (L + 1)) r s ℝ) (S : Tensor3 r r s ℝ)
    (V : Tensor3 (m * (T + 1)) r s ℝ) :
    (teraReduce (tpdsMarkovParam sys) U S V).A =
        tProd (tProd (teraLeftFactor sys U S) sys.A) (teraRightFactor sys V S) ∧
      (teraReduce (tpdsMarkovParam sys) U S V).B =
        tProd (teraLeftFactor sys U S) sys.B ∧
      (teraReduce (tpdsMarkovParam sys) U S V).C =
        tProd sys.C (teraRightFactor sys V S) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [teraReduce_A, genHankelTensor_one_eq_obs_tProd_A_tProd_ctrl,
      teraLeftFactor_def, teraRightFactor_def]
    simp only [tProd_assoc]
  · rw [teraReduce_B, hankelCol_eq_obs_tProd_B, teraLeftFactor_def]
    simp only [tProd_assoc]
  · rw [teraReduce_C, hankelRow_eq_C_tProd_ctrl, teraRightFactor_def]
    simp only [tProd_assoc]

private lemma realFourierBlock_fdiag_mul_invSqrt {r s : ℕ} [NeZero s] {S : Tensor3 r r s ℝ}
    (hFDiag : IsFDiag S)
    (hS_re : ∀ (k : Fin s) (i : Fin r), (realFourierBlock S k i i).im = 0)
    (hS_pos : ∀ (k : Fin s) (i : Fin r), 0 < (realFourierBlock S k i i).re) (k : Fin s) :
    realFourierBlock (realFDiagInvSqrt S) k * realFourierBlock S k *
        realFourierBlock (realFDiagInvSqrt S) k = 1 := by
  have hS_diag :
      realFourierBlock S k =
        Matrix.diagonal fun i : Fin r ↦ ((realFourierBlock S k i i).re : ℂ) := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp only [Matrix.diagonal_apply_eq]; exact Complex.ext rfl (hS_re k i)
    · simp only [Matrix.diagonal_apply_ne _ hij, realFourierBlock_def, fourierBlock_apply,
        mapTensor3_apply]
      exact Finset.sum_eq_zero fun d _ ↦ by rw [hFDiag d i j hij, Complex.ofReal_zero, mul_zero]
  rw [realFourierBlock_realFDiagInvSqrt, hS_diag, Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  refine congrArg Matrix.diagonal (funext fun i ↦ ?_)
  have hpos : 0 < (realFourierBlock S k i i).re := hS_pos k i
  have hsq : Real.sqrt (realFourierBlock S k i i).re ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  rw [hS_diag]
  simp only [Matrix.diag_apply, Matrix.diagonal_apply_eq, Complex.ofReal_re,
    ← Complex.ofReal_inv, ← Complex.ofReal_mul]
  refine congrArg Complex.ofReal ?_
  field_simp [hsq]
  exact (Real.sq_sqrt hpos.le).symm

/-- When `r = n` and `(U, S, V)` is an exact rank-`n` T-SVD of `\mathscr{H}` with strictly
positive Fourier-domain singular values, `teraLeftFactor` and `teraRightFactor` are mutual
two-sided T-inverses. -/
theorem isTInverse_teraFactor_when_eq_dim {n m l L T s : ℕ} [NeZero s]
    (sys : TPDS n m l s ℝ) {U : Tensor3 (l * (L + 1)) n s ℝ}
    {S : Tensor3 n n s ℝ} {V : Tensor3 (m * (T + 1)) n s ℝ}
    (hTSVD : IsTruncatedTSVD (genHankelTensor (tpdsMarkovParam sys) L T 0) U S V)
    (hS_re : ∀ (k : Fin s) (i : Fin n), (realFourierBlock S k i i).im = 0)
    (hS_pos : ∀ (k : Fin s) (i : Fin n), 0 < (realFourierBlock S k i i).re) :
    IsTInverse (teraLeftFactor sys U S) (teraRightFactor sys V S) := by
  obtain ⟨hU, hV, hFDiag, hH⟩ := hTSVD
  have hLR : tProd (teraLeftFactor sys U S) (teraRightFactor sys V S) = tId n s := by
    refine eq_of_realFourierBlock_eq fun k ↦ ?_
    have hUk : (realFourierBlock U k)ᴴ * realFourierBlock U k = 1 := by
      rw [← realFourierBlock_tTranspose, ← realFourierBlock_tProd, hU, realFourierBlock_tId]
    have hVk : (realFourierBlock V k)ᴴ * realFourierBlock V k = 1 := by
      rw [← realFourierBlock_tTranspose, ← realFourierBlock_tProd, hV, realFourierBlock_tId]
    have hOC :
        realFourierBlock (observabilityBlockTensor sys L) k *
            realFourierBlock (controllabilityBlockTensor sys T) k =
          realFourierBlock U k * realFourierBlock S k * (realFourierBlock V k)ᴴ := by
      rw [← realFourierBlock_tProd, ← genHankelTensor_zero_eq_obs_tProd_ctrl, hH,
        realFourierBlock_tProd, realFourierBlock_tProd, realFourierBlock_tTranspose]
    rw [realFourierBlock_tProd, teraLeftFactor_def, teraRightFactor_def,
      realFourierBlock_tProd, realFourierBlock_tProd, realFourierBlock_tProd,
      realFourierBlock_tProd, realFourierBlock_tTranspose, realFourierBlock_tId]
    calc realFourierBlock (realFDiagInvSqrt S) k *
          ((realFourierBlock U k)ᴴ * realFourierBlock (observabilityBlockTensor sys L) k) *
          (realFourierBlock (controllabilityBlockTensor sys T) k *
            (realFourierBlock V k * realFourierBlock (realFDiagInvSqrt S) k))
        = realFourierBlock (realFDiagInvSqrt S) k * (realFourierBlock U k)ᴴ *
            (realFourierBlock (observabilityBlockTensor sys L) k *
              realFourierBlock (controllabilityBlockTensor sys T) k) *
            realFourierBlock V k * realFourierBlock (realFDiagInvSqrt S) k := by
          simp only [Matrix.mul_assoc]
      _ = realFourierBlock (realFDiagInvSqrt S) k * ((realFourierBlock U k)ᴴ *
            realFourierBlock U k) * realFourierBlock S k * ((realFourierBlock V k)ᴴ *
            realFourierBlock V k) * realFourierBlock (realFDiagInvSqrt S) k := by
          rw [hOC]; simp only [Matrix.mul_assoc]
      _ = 1 := by
          rw [hUk, hVk, Matrix.mul_one, Matrix.mul_one]
          exact realFourierBlock_fdiag_mul_invSqrt hFDiag hS_re hS_pos k
  have hRL : tProd (teraRightFactor sys V S) (teraLeftFactor sys U S) = tId n s := by
    refine eq_of_realFourierBlock_eq fun k ↦ ?_
    have hk : realFourierBlock (teraLeftFactor sys U S) k *
        realFourierBlock (teraRightFactor sys V S) k = 1 := by
      rw [← realFourierBlock_tProd, hLR, realFourierBlock_tId]
    rw [realFourierBlock_tProd, realFourierBlock_tId]
    exact mul_eq_one_comm.mp hk
  exact ⟨hLR, hRL⟩

private lemma tPow_similarity {n s : ℕ} [NeZero s] {R : Type*} [Semiring R]
    {A M_l M_r : Tensor3 n n s R} (hinv : IsTInverse M_r M_l) (j : ℕ) :
    tPow (tProd (tProd M_l A) M_r) j = tProd (tProd M_l (tPow A j)) M_r := by
  induction j with
  | zero => rw [tPow_zero, tPow_zero, tProd_tId, hinv.2]
  | succ j ih =>
    rw [tPow_succ, ih, tPow_succ]
    calc tProd (tProd (tProd M_l (tPow A j)) M_r) (tProd (tProd M_l A) M_r)
        = tProd (tProd M_l (tProd (tPow A j) (tProd (tProd M_r M_l) A))) M_r := by
          simp only [tProd_assoc]
      _ = tProd (tProd M_l (tProd (tPow A j) A)) M_r := by rw [hinv.1, tId_tProd]

/-- **Exact Ho–Kalman Markov-parameter recovery for T-ERA**: when `r = n` and `(U, S, V)` gives
an exact T-SVD of `\mathscr{H}` with strictly positive Fourier-domain singular values, the
T-ERA reduced TPDS reproduces every Markov parameter `\mathscr{Z}_j` for all `j : ℕ`. -/
theorem teraReduce_markov_eq {n m l L T s : ℕ} [NeZero s]
    (sys : TPDS n m l s ℝ) {U : Tensor3 (l * (L + 1)) n s ℝ}
    {S : Tensor3 n n s ℝ} {V : Tensor3 (m * (T + 1)) n s ℝ}
    (hTSVD : IsTruncatedTSVD (genHankelTensor (tpdsMarkovParam sys) L T 0) U S V)
    (hS_re : ∀ (k : Fin s) (i : Fin n), (realFourierBlock S k i i).im = 0)
    (hS_pos : ∀ (k : Fin s) (i : Fin n), 0 < (realFourierBlock S k i i).re) (j : ℕ) :
    tpdsMarkovParam (teraReduce (tpdsMarkovParam sys) U S V) j = tpdsMarkovParam sys j := by
  have hinv := (isTInverse_teraFactor_when_eq_dim sys hTSVD hS_re hS_pos).symm
  obtain ⟨hA, hB, hC⟩ := teraReduce_eq_similarity sys U S V
  rw [tpdsMarkovParam_def, hA, hB, hC, tPow_similarity hinv j, tpdsMarkovParam_def]
  calc tProd (tProd (tProd sys.C (teraRightFactor sys V S))
          (tProd (tProd (teraLeftFactor sys U S) (tPow sys.A j)) (teraRightFactor sys V S)))
          (tProd (teraLeftFactor sys U S) sys.B)
      = tProd (tProd sys.C (tProd (tProd (teraRightFactor sys V S) (teraLeftFactor sys U S))
          (tProd (tPow sys.A j) (tProd (teraRightFactor sys V S) (teraLeftFactor sys U S)))))
          sys.B := by simp only [tProd_assoc]
    _ = tProd (tProd sys.C (tPow sys.A j)) sys.B := by rw [hinv.1, tProd_tId, tId_tProd]

private lemma teraReduce_fourier_conj {n m l L T s : ℕ} [NeZero s]
    (sys : TPDS n m l s ℝ) {U : Tensor3 (l * (L + 1)) n s ℝ}
    {S : Tensor3 n n s ℝ} {V : Tensor3 (m * (T + 1)) n s ℝ}
    (hTSVD : IsTruncatedTSVD (genHankelTensor (tpdsMarkovParam sys) L T 0) U S V)
    (hS_re : ∀ (k : Fin s) (i : Fin n), (realFourierBlock S k i i).im = 0)
    (hS_pos : ∀ (k : Fin s) (i : Fin n), 0 < (realFourierBlock S k i i).re) (k : Fin s) :
    let ML := realFourierBlock (teraLeftFactor sys U S) k
    let MR := realFourierBlock (teraRightFactor sys V S) k
    MR * ML = 1 ∧ ML * MR = 1 ∧ IsUnit ML ∧ IsUnit MR ∧
      ∀ z : ℂ, z • (1 : Matrix (Fin n) (Fin n) ℂ) -
          realFourierBlock (teraReduce (tpdsMarkovParam sys) U S V).A k =
        ML * (z • (1 : Matrix (Fin n) (Fin n) ℂ) - realFourierBlock sys.A k) * MR := by
  have hinv := (isTInverse_teraFactor_when_eq_dim sys hTSVD hS_re hS_pos).symm
  obtain ⟨hA, _, _⟩ := teraReduce_eq_similarity sys U S V
  have hMk : realFourierBlock (teraRightFactor sys V S) k *
      realFourierBlock (teraLeftFactor sys U S) k = 1 := by
    rw [← realFourierBlock_tProd, hinv.1, realFourierBlock_tId]
  have hMk' : realFourierBlock (teraLeftFactor sys U S) k *
      realFourierBlock (teraRightFactor sys V S) k = 1 := by
    rw [← realFourierBlock_tProd, hinv.2, realFourierBlock_tId]
  refine ⟨hMk, hMk', ⟨⟨_, _, hMk', hMk⟩, rfl⟩, ⟨⟨_, _, hMk, hMk'⟩, rfl⟩, fun z ↦ ?_⟩
  rw [hA, realFourierBlock_tProd, realFourierBlock_tProd, Matrix.mul_sub, Matrix.sub_mul,
    Algebra.mul_smul_comm, Matrix.mul_one, Algebra.smul_mul_assoc, hMk']

/-- **Exact transfer-function recovery for T-ERA**: at every complex frequency `z` where
`z I - \textbf{A}_k` is invertible across all Fourier blocks, the T-ERA reduced TPDS has the
exact same transfer function as `sys`. -/
theorem teraReduce_transferFun_eq {n m l L T s : ℕ} [NeZero s]
    (sys : TPDS n m l s ℝ) {U : Tensor3 (l * (L + 1)) n s ℝ}
    {S : Tensor3 n n s ℝ} {V : Tensor3 (m * (T + 1)) n s ℝ}
    (hTSVD : IsTruncatedTSVD (genHankelTensor (tpdsMarkovParam sys) L T 0) U S V)
    (hS_re : ∀ (k : Fin s) (i : Fin n), (realFourierBlock S k i i).im = 0)
    (hS_pos : ∀ (k : Fin s) (i : Fin n), 0 < (realFourierBlock S k i i).re) {z : ℂ}
    (hz : ∀ k : Fin s, IsUnit (z • (1 : Matrix (Fin n) (Fin n) ℂ) - realFourierBlock sys.A k)) :
    tpdsTransferFun (teraReduce (tpdsMarkovParam sys) U S V) z = tpdsTransferFun sys z := by
  obtain ⟨_, hB, hC⟩ := teraReduce_eq_similarity sys U S V
  let sys_red := teraReduce (tpdsMarkovParam sys) U S V
  have hconj := fun k ↦ teraReduce_fourier_conj sys hTSVD hS_re hS_pos k
  have hz_red : ∀ k : Fin s,
      IsUnit (z • (1 : Matrix (Fin n) (Fin n) ℂ) - realFourierBlock sys_red.A k) := fun k ↦ by
    obtain ⟨_, _, hL, hR, hfz⟩ := hconj k
    change IsUnit (z • (1 : Matrix (Fin n) (Fin n) ℂ) -
      realFourierBlock (teraReduce (tpdsMarkovParam sys) U S V).A k)
    rw [hfz z]; exact (hL.mul (hz k)).mul hR
  refine eq_of_fourierBlock_eq fun k ↦ ?_
  change fourierBlock (tpdsTransferFun sys_red z) k = fourierBlock (tpdsTransferFun sys z) k
  rw [fourierBlock_tpdsTransferFun sys_red hz_red k, fourierBlock_tpdsTransferFun sys hz k]
  obtain ⟨hMk, hMk', _, _, hfz⟩ := hconj k
  let ML := realFourierBlock (teraLeftFactor sys U S) k
  let MR := realFourierBlock (teraRightFactor sys V S) k
  let Z := z • (1 : Matrix (Fin n) (Fin n) ℂ) - realFourierBlock sys.A k
  have hCk : realFourierBlock sys_red.C k = realFourierBlock sys.C k * MR := by
    change realFourierBlock (teraReduce (tpdsMarkovParam sys) U S V).C k = _
    rw [hC, realFourierBlock_tProd]
  have hBk : realFourierBlock sys_red.B k = ML * realFourierBlock sys.B k := by
    change realFourierBlock (teraReduce (tpdsMarkovParam sys) U S V).B k = _
    rw [hB, realFourierBlock_tProd]
  have hZ : Z * Z⁻¹ = 1 := Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (hz k))
  have hInv_mul : (z • (1 : Matrix (Fin n) (Fin n) ℂ) - realFourierBlock sys_red.A k) *
      (ML * Z⁻¹ * MR) = 1 := by
    change (z • (1 : Matrix (Fin n) (Fin n) ℂ) -
      realFourierBlock (teraReduce (tpdsMarkovParam sys) U S V).A k) * _ = 1
    rw [hfz z]
    calc (ML * Z * MR) * (ML * Z⁻¹ * MR)
        = ML * (Z * ((MR * ML) * Z⁻¹)) * MR := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hMk, Matrix.one_mul, hZ, Matrix.mul_one, hMk']
  rw [hCk, hBk, Matrix.inv_eq_right_inv hInv_mul]
  calc (realFourierBlock sys.C k * MR) * (ML * Z⁻¹ * MR) * (ML * realFourierBlock sys.B k)
      = realFourierBlock sys.C k * ((MR * ML) * Z⁻¹) * ((MR * ML) * realFourierBlock sys.B k) := by
        simp only [Matrix.mul_assoc]
    _ = realFourierBlock sys.C k * Z⁻¹ * realFourierBlock sys.B k := by
        rw [hMk, Matrix.one_mul, Matrix.one_mul]

/-- Exact order-`n` T-ERA preserves TPDS Schur stability. -/
theorem teraReduce_isTPDSSchurStable_iff {n m l L T s : ℕ} [NeZero s]
    (sys : TPDS n m l s ℝ) {U : Tensor3 (l * (L + 1)) n s ℝ}
    {S : Tensor3 n n s ℝ} {V : Tensor3 (m * (T + 1)) n s ℝ}
    (hTSVD : IsTruncatedTSVD (genHankelTensor (tpdsMarkovParam sys) L T 0) U S V)
    (hS_re : ∀ (k : Fin s) (i : Fin n), (realFourierBlock S k i i).im = 0)
    (hS_pos : ∀ (k : Fin s) (i : Fin n), 0 < (realFourierBlock S k i i).re) :
    IsTPDSSchurStable (teraReduce (tpdsMarkovParam sys) U S V) ↔ IsTPDSSchurStable sys := by
  rw [isTPDSSchurStable_iff_realFourierBlock, isTPDSSchurStable_iff_realFourierBlock]
  refine forall_congr' fun k ↦ ?_
  obtain ⟨_, _, hL, hR, hfz⟩ := teraReduce_fourier_conj sys hTSVD hS_re hS_pos k
  have hspec :
      spectrum ℂ (realFourierBlock (teraReduce (tpdsMarkovParam sys) U S V).A k) =
        spectrum ℂ (realFourierBlock sys.A k) := by
    ext μ; simp only [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one]
    rw [hfz μ, not_iff_not]; exact hR.mul_right_iff.trans hL.mul_left_iff
  rw [hspec]

private lemma vecMul_inj_of_mul_eq_one {α R : Type*} [Fintype α] [DecidableEq α] [Semiring R]
    {M N : Matrix α α R} (hMN : M * N = 1) : Function.Injective fun v ↦ v ᵥ* M := fun x y h ↦ by
  simpa [Matrix.vecMul_vecMul, hMN] using congrArg (· ᵥ* N) h

private lemma mulVec_inj_of_mul_eq_one {α R : Type*} [Fintype α] [DecidableEq α] [Semiring R]
    {M N : Matrix α α R} (hNM : N * M = 1) : Function.Injective M.mulVec := fun x y h ↦ by
  simpa [Matrix.mulVec_mulVec, hNM] using congrArg (N *ᵥ ·) h

private lemma teraFactor_bcirc_inverses {n m l L T s : ℕ} [NeZero s]
    (sys : TPDS n m l s ℝ) {U : Tensor3 (l * (L + 1)) n s ℝ}
    {S : Tensor3 n n s ℝ} {V : Tensor3 (m * (T + 1)) n s ℝ}
    (hTSVD : IsTruncatedTSVD (genHankelTensor (tpdsMarkovParam sys) L T 0) U S V)
    (hS_re : ∀ (k : Fin s) (i : Fin n), (realFourierBlock S k i i).im = 0)
    (hS_pos : ∀ (k : Fin s) (i : Fin n), 0 < (realFourierBlock S k i i).re) :
    let ML := teraLeftFactor sys U S
    let MR := teraRightFactor sys V S
    bcirc MR * bcirc ML = 1 ∧ bcirc ML * bcirc MR = 1 ∧ (bcirc ML)ᵀ * (bcirc MR)ᵀ = 1 := by
  have hinv := (isTInverse_teraFactor_when_eq_dim sys hTSVD hS_re hS_pos).symm
  have hMR_ML : bcirc (teraRightFactor sys V S) * bcirc (teraLeftFactor sys U S) = 1 := by
    rw [← bcirc_tProd, hinv.1, bcirc_tId]
  have hML_MR : bcirc (teraLeftFactor sys U S) * bcirc (teraRightFactor sys V S) = 1 := by
    rw [← bcirc_tProd, hinv.2, bcirc_tId]
  exact ⟨hMR_ML, hML_MR, by rw [← Matrix.transpose_mul, hMR_ML, Matrix.transpose_one]⟩

/-- Exact order-`n` T-ERA preserves TPDS controllability when `sys` is Schur stable. -/
theorem teraReduce_isTPDSControllable_iff {n m l L T s : ℕ} [NeZero s]
    (sys : TPDS n m l s ℝ) {U : Tensor3 (l * (L + 1)) n s ℝ}
    {S : Tensor3 n n s ℝ} {V : Tensor3 (m * (T + 1)) n s ℝ}
    (hTSVD : IsTruncatedTSVD (genHankelTensor (tpdsMarkovParam sys) L T 0) U S V)
    (hS_re : ∀ (k : Fin s) (i : Fin n), (realFourierBlock S k i i).im = 0)
    (hS_pos : ∀ (k : Fin s) (i : Fin n), 0 < (realFourierBlock S k i i).re)
    (hStab : IsTPDSSchurStable sys) :
    IsTPDSControllable (teraReduce (tpdsMarkovParam sys) U S V) ↔ IsTPDSControllable sys := by
  let sys_red := teraReduce (tpdsMarkovParam sys) U S V
  have hStab_red : IsTPDSSchurStable sys_red :=
    (teraReduce_isTPDSSchurStable_iff sys hTSVD hS_re hS_pos).mpr hStab
  obtain ⟨hMR_ML, hML_MR, hML_T⟩ := teraFactor_bcirc_inverses sys hTSVD hS_re hS_pos
  obtain ⟨hA, hB, _⟩ := teraReduce_eq_similarity sys U S V
  let ML := teraLeftFactor sys U S; let MR := teraRightFactor sys V S
  have hsum_red := hStab_red.hasSummableCtrlGramian
  have hsum_orig := hStab.hasSummableCtrlGramian
  have hAt_red : (bcirc sys_red.A)ᵀ.IsSchurStable := (isTPDSSchurStable_iff.mp hStab_red).transpose
  have hStein_red :
      Matrix.steinLinearMap (bcirc sys_red.A)ᵀ (bcirc (ctrlGramian sys_red)) =
        bcirc sys_red.B * (bcirc sys_red.B)ᵀ := by
    rw [Matrix.steinLinearMap_apply, Matrix.transpose_transpose]
    exact (satisfiesCtrlTLyapunov_iff_bcirc sys_red _).mp
      (ctrlGramian_satisfiesCtrlTLyapunov hsum_red)
  have hStein_orig := (satisfiesCtrlTLyapunov_iff_bcirc sys _).mp
    (ctrlGramian_satisfiesCtrlTLyapunov hsum_orig)
  have hStein_conj :
      Matrix.steinLinearMap (bcirc sys_red.A)ᵀ
          (bcirc ML * bcirc (ctrlGramian sys) * (bcirc ML)ᵀ) =
        bcirc sys_red.B * (bcirc sys_red.B)ᵀ := by
    have hA_b : bcirc sys_red.A = bcirc ML * bcirc sys.A * bcirc MR := by
      change bcirc (teraReduce (tpdsMarkovParam sys) U S V).A = _; rw [hA, bcirc_tProd, bcirc_tProd]
    have hB_b : bcirc sys_red.B = bcirc ML * bcirc sys.B := by
      change bcirc (teraReduce (tpdsMarkovParam sys) U S V).B = _; rw [hB, bcirc_tProd]
    rw [Matrix.steinLinearMap_apply, Matrix.transpose_transpose, hA_b, hB_b,
      Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_mul]
    have hterm :
        (bcirc ML * bcirc sys.A * bcirc MR) * (bcirc ML * bcirc (ctrlGramian sys) * (bcirc ML)ᵀ) *
            ((bcirc MR)ᵀ * ((bcirc sys.A)ᵀ * (bcirc ML)ᵀ)) =
          bcirc ML * (bcirc sys.A * bcirc (ctrlGramian sys) * (bcirc sys.A)ᵀ) * (bcirc ML)ᵀ := by
      calc _ = bcirc ML * (bcirc sys.A * ((bcirc MR * bcirc ML) * bcirc (ctrlGramian sys) *
            ((bcirc ML)ᵀ * (bcirc MR)ᵀ)) * (bcirc sys.A)ᵀ) * (bcirc ML)ᵀ := by
              simp only [Matrix.mul_assoc]
        _ = _ := by rw [hMR_ML, hML_T, Matrix.one_mul, Matrix.mul_one]
    rw [hterm, ← Matrix.sub_mul, ← Matrix.mul_sub, hStein_orig]; simp only [Matrix.mul_assoc]
  have hW_bcirc :
      bcirc (ctrlGramian sys_red) = bcirc ML * bcirc (ctrlGramian sys) * (bcirc ML)ᵀ := by
    rw [hAt_red.eq_steinSeries_of_steinLinearMap_eq hStein_red,
      hAt_red.eq_steinSeries_of_steinLinearMap_eq hStein_conj]
  rw [isTPDSControllable_iff, isTPDSControllable_iff, hW_bcirc]
  refine ⟨fun ⟨_, hpos⟩ ↦ ⟨hsum_orig, ?_⟩, fun ⟨_, hpos⟩ ↦ ⟨hsum_red, ?_⟩⟩
  · have hcong :
        bcirc MR * (bcirc ML * bcirc (ctrlGramian sys) * (bcirc ML)ᵀ) * (bcirc MR)ᴴ =
          bcirc (ctrlGramian sys) := by
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
        hMR_ML, Matrix.one_mul, Matrix.mul_assoc, hML_T, Matrix.mul_one]
    rw [← hcong]; exact hpos.mul_mul_conjTranspose_same (vecMul_inj_of_mul_eq_one hMR_ML)
  · rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hpos.mul_mul_conjTranspose_same (vecMul_inj_of_mul_eq_one hML_MR)

/-- Exact order-`n` T-ERA preserves TPDS observability when `sys` is Schur stable. -/
theorem teraReduce_isTPDSObservable_iff {n m l L T s : ℕ} [NeZero s]
    (sys : TPDS n m l s ℝ) {U : Tensor3 (l * (L + 1)) n s ℝ}
    {S : Tensor3 n n s ℝ} {V : Tensor3 (m * (T + 1)) n s ℝ}
    (hTSVD : IsTruncatedTSVD (genHankelTensor (tpdsMarkovParam sys) L T 0) U S V)
    (hS_re : ∀ (k : Fin s) (i : Fin n), (realFourierBlock S k i i).im = 0)
    (hS_pos : ∀ (k : Fin s) (i : Fin n), 0 < (realFourierBlock S k i i).re)
    (hStab : IsTPDSSchurStable sys) :
    IsTPDSObservable (teraReduce (tpdsMarkovParam sys) U S V) ↔ IsTPDSObservable sys := by
  let sys_red := teraReduce (tpdsMarkovParam sys) U S V
  have hStab_red : IsTPDSSchurStable sys_red :=
    (teraReduce_isTPDSSchurStable_iff sys hTSVD hS_re hS_pos).mpr hStab
  obtain ⟨hMR_ML, hML_MR, hML_T⟩ := teraFactor_bcirc_inverses sys hTSVD hS_re hS_pos
  obtain ⟨hA, _, hC⟩ := teraReduce_eq_similarity sys U S V
  let ML := teraLeftFactor sys U S; let MR := teraRightFactor sys V S
  have hsum_red := hStab_red.hasSummableObsGramian
  have hsum_orig := hStab.hasSummableObsGramian
  have hA_red : (bcirc sys_red.A).IsSchurStable := isTPDSSchurStable_iff.mp hStab_red
  have hStein_red :
      Matrix.steinLinearMap (bcirc sys_red.A) (bcirc (obsGramian sys_red)) =
        (bcirc sys_red.C)ᵀ * bcirc sys_red.C := by
    have hneg := congrArg Neg.neg
      ((satisfiesObsTLyapunov_iff_bcirc sys_red _).mp (obsGramian_satisfiesObsTLyapunov hsum_red))
    rw [Matrix.steinLinearMap_apply]; simpa [Matrix.neg_mul, neg_sub] using hneg
  have hStein_orig :
      bcirc (obsGramian sys) - (bcirc sys.A)ᵀ * bcirc (obsGramian sys) * bcirc sys.A =
        (bcirc sys.C)ᵀ * bcirc sys.C := by
    have hneg := congrArg Neg.neg
      ((satisfiesObsTLyapunov_iff_bcirc sys _).mp (obsGramian_satisfiesObsTLyapunov hsum_orig))
    simpa [Matrix.neg_mul, neg_sub] using hneg
  have hStein_conj :
      Matrix.steinLinearMap (bcirc sys_red.A) ((bcirc MR)ᵀ * bcirc (obsGramian sys) * bcirc MR) =
        (bcirc sys_red.C)ᵀ * bcirc sys_red.C := by
    have hA_b : bcirc sys_red.A = bcirc ML * bcirc sys.A * bcirc MR := by
      change bcirc (teraReduce (tpdsMarkovParam sys) U S V).A = _; rw [hA, bcirc_tProd, bcirc_tProd]
    have hC_b : bcirc sys_red.C = bcirc sys.C * bcirc MR := by
      change bcirc (teraReduce (tpdsMarkovParam sys) U S V).C = _; rw [hC, bcirc_tProd]
    rw [Matrix.steinLinearMap_apply, hA_b, hC_b, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_mul]
    have hterm :
        (bcirc MR)ᵀ * ((bcirc sys.A)ᵀ * (bcirc ML)ᵀ) *
            ((bcirc MR)ᵀ * bcirc (obsGramian sys) * bcirc MR) *
            (bcirc ML * bcirc sys.A * bcirc MR) =
          (bcirc MR)ᵀ * ((bcirc sys.A)ᵀ * bcirc (obsGramian sys) * bcirc sys.A) * bcirc MR := by
      calc _ = (bcirc MR)ᵀ * ((bcirc sys.A)ᵀ * (((bcirc ML)ᵀ * (bcirc MR)ᵀ) *
            bcirc (obsGramian sys) * (bcirc MR * bcirc ML)) * bcirc sys.A) * bcirc MR := by
              simp only [Matrix.mul_assoc]
        _ = _ := by rw [hML_T, hMR_ML, Matrix.one_mul, Matrix.mul_one]
    rw [hterm, ← Matrix.sub_mul, ← Matrix.mul_sub, hStein_orig]; simp only [Matrix.mul_assoc]
  have hW_bcirc :
      bcirc (obsGramian sys_red) = (bcirc MR)ᵀ * bcirc (obsGramian sys) * bcirc MR := by
    rw [hA_red.eq_steinSeries_of_steinLinearMap_eq hStein_red,
      hA_red.eq_steinSeries_of_steinLinearMap_eq hStein_conj]
  rw [isTPDSObservable_iff, isTPDSObservable_iff, hW_bcirc]
  refine ⟨fun ⟨_, hpos⟩ ↦ ⟨hsum_orig, ?_⟩, fun ⟨_, hpos⟩ ↦ ⟨hsum_red, ?_⟩⟩
  · have hcong :
        (bcirc ML)ᴴ * ((bcirc MR)ᵀ * bcirc (obsGramian sys) * bcirc MR) * bcirc ML =
          bcirc (obsGramian sys) := by
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
        hML_T, Matrix.one_mul, Matrix.mul_assoc, hMR_ML, Matrix.mul_one]
    rw [← hcong]; exact hpos.conjTranspose_mul_mul_same (mulVec_inj_of_mul_eq_one hMR_ML)
  · rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hpos.conjTranspose_mul_mul_same (mulVec_inj_of_mul_eq_one hML_MR)

/-- Exact order-`n` T-ERA preserves the TPDS `\mathcal{H}_\infty` norm when `sys` is Schur
stable. -/
theorem teraReduce_hInftyNorm_eq {n m l L T s : ℕ} [NeZero s]
    (sys : TPDS n m l s ℝ) {U : Tensor3 (l * (L + 1)) n s ℝ}
    {S : Tensor3 n n s ℝ} {V : Tensor3 (m * (T + 1)) n s ℝ}
    (hTSVD : IsTruncatedTSVD (genHankelTensor (tpdsMarkovParam sys) L T 0) U S V)
    (hS_re : ∀ (k : Fin s) (i : Fin n), (realFourierBlock S k i i).im = 0)
    (hS_pos : ∀ (k : Fin s) (i : Fin n), 0 < (realFourierBlock S k i i).re)
    (hStab : IsTPDSSchurStable sys) :
    tpdsHInftyNorm (teraReduce (tpdsMarkovParam sys) U S V) = tpdsHInftyNorm sys := by
  rw [tpdsHInftyNorm_def, tpdsHInftyNorm_def, transferHInftyNorm_def, transferHInftyNorm_def]
  refine congrArg sSup (congrArg Set.range (funext fun ω ↦ ?_))
  have hz : 1 ≤ ‖Complex.exp (Complex.I * (ω.1 : ℂ))‖ := by
    simp [Complex.norm_exp_I_mul_ofReal]
  rw [teraReduce_transferFun_eq sys hTSVD hS_re hS_pos
    (hStab.isUnit_smul_one_sub_realFourierBlock hz)]

end Papers.arxiv_2504_14721
