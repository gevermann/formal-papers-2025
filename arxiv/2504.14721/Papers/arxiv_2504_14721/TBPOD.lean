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
# T-Balanced Proper Orthogonal Decomposition (T-BPOD)

This module formalizes T-Balanced Proper Orthogonal Decomposition (T-BPOD, Section III-B, Lemma 5,
Eq. (14), Algorithm 2, and Remarks 3–4 of `arXiv:2504.14721v1`) under standard Lean axioms.

## Main declarations

1. **Impulse snapshots & empirical controllability Gramian**: `tensor3Col`, `channelInputSnapshot`,
   `inputSnapshotTensor`, `empiricalCtrlGramian`, `empiricalCtrlGramian_eq_finiteCtrlGramian`,
   `isTSymm_empiricalCtrlGramian`, `posSemidef_bcirc_empiricalCtrlGramian`,
   `tendsto_empiricalCtrlGramian_ctrlGramian`.
2. **Lemma 5 (`lm:5`) & unfolded LTI system**: `equivPermMatrix`, `linearChannelSnapshot`,
   `linearInputSnapshotMatrix`, `linearEmpiricalCtrlGramian`, `unfoldedLinearSystem`,
   `bcirc_channelInputSnapshot_mul_perm`, `bcirc_inputSnapshotTensor_mul_perm`,
   `bcirc_empiricalCtrlGramian_eq_mul_transpose`, `reindex_bcirc_inputSnapshotTensor_mul_perm`,
   `reindex_bcirc_empiricalCtrlGramian_eq_mul_transpose`.
3. **Adjoint TPDS (Eq. (14)), observability Gramian, & Algorithm 2 (`alg:tbpod`)**: `adjointTPDS`,
   `outputSnapshotTensor`, `empiricalObsGramian`, `empiricalObsGramian_eq_finiteObsGramian`,
   `tbpodHankelTensor`, `tbpodTransformP`, `tbpodTransformQ`, `tbpodReduce`,
   `tTranspose_tbpodTransformQ_tProd_tbpodTransformP`, `balanced_empiricalCtrlGramian_eq_S`,
   `balanced_empiricalObsGramian_eq_S`, `exists_tbpod_balanced_empiricalGramians`.
4. **Remarks 3–4 (parameter counts & complexity)**: `tbpodReducedOrder`,
   `bpodUnfoldedReducedOrder`, `tbpodParamCount_le_linearSystemParamCount`,
   `tbpodParamCount_lt_linearSystemParamCount`, `tbpodParamCount_le_printedUnfoldedParamCount`,
   `tbpod_not_exists_state_equiv_of_not_dvd`, `tbpodComplexity`, `bpodUnfoldedComplexity`,
   `tbpodComplexity_le_three_mul_bpodUnfoldedComplexity`,
   `tbpodComplexity_isBigO_bpodUnfoldedComplexity`.

## Source correspondence

- Section III-B (lines 521–534): `tensor3Col`, `channelInputSnapshot`, `inputSnapshotTensor`,
  `empiricalCtrlGramian`, `empiricalCtrlGramian_eq_finiteCtrlGramian`.
- Section III-B, Lemma 5 (`lm:5`, lines 535–550): `equivPermMatrix`, `linearInputSnapshotMatrix`,
  `linearEmpiricalCtrlGramian`, `unfoldedLinearSystem`, `bcirc_channelInputSnapshot_mul_perm`,
  `bcirc_inputSnapshotTensor_mul_perm`, `bcirc_empiricalCtrlGramian_eq_mul_transpose`,
  `reindex_bcirc_empiricalCtrlGramian_eq_mul_transpose`.
- Section III-B, Eq. (14) & Algorithm 2 (`alg:tbpod`, lines 552–584): `adjointTPDS`,
  `outputSnapshotTensor`, `empiricalObsGramian`, `tbpodHankelTensor`, `tbpodTransformP`,
  `tbpodTransformQ`, `tbpodReduce`, `tTranspose_tbpodTransformQ_tProd_tbpodTransformP`,
  `balanced_empiricalCtrlGramian_eq_S`, `balanced_empiricalObsGramian_eq_S`.
- Section III-B, Remarks 3–4 (lines 589–605): `tbpodReducedOrder`, `bpodUnfoldedReducedOrder`,
  `tbpodParamCount_le_linearSystemParamCount`, `tbpod_not_exists_state_equiv_of_not_dvd`,
  `tbpodComplexity`, `bpodUnfoldedComplexity`, `tbpodComplexity_isBigO_bpodUnfoldedComplexity`.
-/

public section

open scoped BigOperators Kronecker Matrix ComplexOrder

namespace Papers.arxiv_2504_14721

/-! ### 1. Control channel slices, impulse snapshots, and empirical controllability Gramian -/

/-- The `j`-th lateral column slice `\mathscr{B}_j \in R^{n \times 1 \times s}` extracted from a
third-order control tensor `\mathscr{B} \in R^{n \times m \times s}`. -/
def tensor3Col {n m s : ℕ} {R : Type*} (B : Tensor3 n m s R) (j : Fin m) : Tensor3 n 1 s R :=
  fun d ↦ Matrix.of fun i _ ↦ B d i j

theorem tensor3Col_def {n m s : ℕ} {R : Type*} (B : Tensor3 n m s R) (j : Fin m) :
    tensor3Col B j = fun d ↦ Matrix.of fun i _ ↦ B d i j := by rfl

@[simp, grind =] theorem tensor3Col_apply {n m s : ℕ} {R : Type*} (B : Tensor3 n m s R)
    (j : Fin m) (d : Fin s) (i : Fin n) (c : Fin 1) :
    tensor3Col B j d i c = B d i j := by rfl

theorem bcirc_tensor3Col_apply {n m s : ℕ} {R : Type*} (B : Tensor3 n m s R) (j : Fin m)
    (a b : Fin s) (i : Fin n) (c : Fin 1) :
    bcirc (tensor3Col B j) (a, i) (b, c) = bcirc B (a, i) (b, j) := by rfl

theorem bcirc_tensor3Col_eq_submatrix {n m s : ℕ} {R : Type*} (B : Tensor3 n m s R) (j : Fin m) :
    bcirc (tensor3Col B j) = (bcirc B).submatrix id (fun p : Fin s × Fin 1 ↦ (p.1, j)) := by
  ext ⟨a, i⟩ ⟨b, c⟩
  rfl

/-- Left T-multiplication commutes with lateral column extraction:
`\mathscr{M} \circledast \mathscr{B}_j = (\mathscr{M} \circledast \mathscr{B})_j`. -/
theorem tProd_tensor3Col {n h m s : ℕ} {R : Type*} [NonUnitalNonAssocSemiring R]
    (M : Tensor3 n h s R) (B : Tensor3 h m s R) (j : Fin m) :
    tProd M (tensor3Col B j) = tensor3Col (tProd M B) j := by
  ext d i c
  simp only [tProd_frontalSlice, tensor3Col_apply, Matrix.sum_apply, Matrix.mul_apply]

/-- Sum of outer T-products of lateral column slices equals `\mathscr{M} \circledast
\mathscr{M}^\top`. -/
theorem sum_tProd_tensor3Col_tTranspose {n m s : ℕ} {R : Type*} [Semiring R]
    (M : Tensor3 n m s R) :
    (∑ j : Fin m, tProd (tensor3Col M j) (tTranspose (tensor3Col M j))) =
      tProd M (tTranspose M) := by
  ext d i k
  simp only [Finset.sum_apply, Matrix.sum_apply, tProd_frontalSlice, Matrix.mul_apply,
    Fin.sum_univ_one, tTranspose_apply, tensor3Col_apply]
  rw [Finset.sum_comm]

/-- Single-channel state impulse snapshot tensor
`\mathscr{X}^{(j)} = [\mathscr{B}_j\ \mathscr{A} \circledast \mathscr{B}_j\ \cdots\
\mathscr{A}^T \circledast \mathscr{B}_j] \in R^{n \times (T+1) \times s}` over horizon
`t = 0, \dots, T`. -/
def channelInputSnapshot {n m s : ℕ} {R : Type*} [Semiring R]
    (A : Tensor3 n n s R) (B : Tensor3 n m s R) (T : ℕ) (j : Fin m) : Tensor3 n (T + 1) s R :=
  fun d ↦ Matrix.of fun i (t : Fin (T + 1)) ↦ tProd (tPow A (t : ℕ)) (tensor3Col B j) d i 0

theorem channelInputSnapshot_def {n m s : ℕ} {R : Type*} [Semiring R]
    (A : Tensor3 n n s R) (B : Tensor3 n m s R) (T : ℕ) (j : Fin m) :
    channelInputSnapshot A B T j =
      fun d ↦ Matrix.of fun i (t : Fin (T + 1)) ↦
        tProd (tPow A (t : ℕ)) (tensor3Col B j) d i 0 := by rfl

@[simp, grind =] theorem channelInputSnapshot_apply {n m s : ℕ} {R : Type*} [Semiring R]
    (A : Tensor3 n n s R) (B : Tensor3 n m s R) (T : ℕ) (j : Fin m)
    (d : Fin s) (i : Fin n) (t : Fin (T + 1)) :
    channelInputSnapshot A B T j d i t =
      tProd (tPow A (t : ℕ)) (tensor3Col B j) d i 0 := by rfl

theorem tensor3Col_channelInputSnapshot {n m s : ℕ} {R : Type*} [Semiring R]
    (A : Tensor3 n n s R) (B : Tensor3 n m s R) (T : ℕ) (j : Fin m) (t : Fin (T + 1)) :
    tensor3Col (channelInputSnapshot A B T j) t =
      tProd (tPow A (t : ℕ)) (tensor3Col B j) := by
  ext d i c
  rw [Subsingleton.elim c 0]
  rfl

/-- Column `t` of `\mathscr{X}^{(j)}` matches the zero-input TPDS trajectory initialized at
`\mathscr{B}_j`. -/
theorem channelInputSnapshot_col_eq_tpdsState {n m l s : ℕ} [NeZero s] {R : Type*} [Semiring R]
    (sys : TPDS n m l s R) (T : ℕ) (j : Fin m) (t : Fin (T + 1)) :
    tensor3Col (channelInputSnapshot sys.A sys.B T j) t =
      sys.tpdsState (tensor3Col sys.B j) (fun _ ↦ 0) (t : ℕ) := by
  rw [tensor3Col_channelInputSnapshot, tpdsState_zero_input]

/-- Column `t` of `\mathscr{X}^{(j)}` equals the TPDS state at time `t + 1` driven from zero
initial state by a unit slice-0 impulse on input channel `j` at time `0`. -/
theorem channelInputSnapshot_col_eq_impulse_tpdsState {n m l s : ℕ} [NeZero s] {R : Type*}
    [Semiring R] (sys : TPDS n m l s R) (T : ℕ) (j : Fin m) (t : Fin (T + 1)) :
    tensor3Col (channelInputSnapshot sys.A sys.B T j) t =
      sys.tpdsState 0
        (fun k ↦ if k = 0 then tensor3Col (tId m s) j else 0) ((t : ℕ) + 1) := by
  let U : ℕ → Tensor3 m 1 s R := fun k ↦ if k = 0 then tensor3Col (tId m s) j else 0
  have hrec : ∀ k : ℕ, sys.tpdsState 0 U (k + 1) =
      tProd (tPow sys.A k) (tensor3Col sys.B j) := by
    intro k
    induction k with
    | zero =>
      rw [tpdsState_succ, tpdsState_zero, tpdsStep_def, tProd_zero, zero_add]
      simp only [U, ↓reduceIte, tProd_tensor3Col, tProd_tId, tPow_zero, tId_tProd]
    | succ k ih =>
      rw [tpdsState_succ, tpdsStep_def, ih]
      simp only [U, Nat.succ_ne_zero, ↓reduceIte, tProd_zero, add_zero, tPow_succ', tProd_assoc]
  rw [tensor3Col_channelInputSnapshot, hrec (t : ℕ)]

/-- Concatenated input snapshot tensor
`\mathscr{X} = [\mathscr{X}^{(0)}\ \cdots\ \mathscr{X}^{(m-1)}] \in R^{n \times m(T+1) \times s}`
indexed along the second mode via `finProdFinEquiv`. -/
def inputSnapshotTensor {n m s : ℕ} {R : Type*} [Semiring R]
    (A : Tensor3 n n s R) (B : Tensor3 n m s R) (T : ℕ) : Tensor3 n (m * (T + 1)) s R :=
  fun d ↦ Matrix.of fun i c ↦
    let jt := finProdFinEquiv.symm c
    channelInputSnapshot A B T jt.1 d i jt.2

theorem inputSnapshotTensor_def {n m s : ℕ} {R : Type*} [Semiring R]
    (A : Tensor3 n n s R) (B : Tensor3 n m s R) (T : ℕ) :
    inputSnapshotTensor A B T =
      fun d ↦ Matrix.of fun i c ↦
        let jt := finProdFinEquiv.symm c
        channelInputSnapshot A B T jt.1 d i jt.2 := by rfl

@[simp, grind =] theorem inputSnapshotTensor_apply {n m s : ℕ} {R : Type*} [Semiring R]
    (A : Tensor3 n n s R) (B : Tensor3 n m s R) (T : ℕ)
    (d : Fin s) (i : Fin n) (c : Fin (m * (T + 1))) :
    inputSnapshotTensor A B T d i c =
      channelInputSnapshot A B T (finProdFinEquiv.symm c).1 d i
        (finProdFinEquiv.symm c).2 := by rfl

theorem inputSnapshotTensor_apply_finProdFinEquiv {n m s : ℕ} {R : Type*} [Semiring R]
    (A : Tensor3 n n s R) (B : Tensor3 n m s R) (T : ℕ)
    (d : Fin s) (i : Fin n) (j : Fin m) (t : Fin (T + 1)) :
    inputSnapshotTensor A B T d i (finProdFinEquiv (j, t)) =
      channelInputSnapshot A B T j d i t := by
  rw [inputSnapshotTensor_apply, Equiv.symm_apply_apply]

/-- Empirical controllability Gramian
`\mathscr{W}^{\text{c}}_{\text{emp}} = \mathscr{X} \circledast \mathscr{X}^\top \in
R^{n \times n \times s}` formed from the `(T + 1)`-step input snapshot tensor `\mathscr{X}`. -/
def empiricalCtrlGramian {n m l s : ℕ} {R : Type*} [Semiring R]
    (sys : TPDS n m l s R) (T : ℕ) : Tensor3 n n s R :=
  let X := inputSnapshotTensor sys.A sys.B T
  tProd X (tTranspose X)

theorem empiricalCtrlGramian_def {n m l s : ℕ} {R : Type*} [Semiring R]
    (sys : TPDS n m l s R) (T : ℕ) :
    empiricalCtrlGramian sys T =
      tProd (inputSnapshotTensor sys.A sys.B T)
        (tTranspose (inputSnapshotTensor sys.A sys.B T)) := by rfl

@[simp, grind =] theorem empiricalCtrlGramian_apply {n m l s : ℕ} {R : Type*} [Semiring R]
    (sys : TPDS n m l s R) (T : ℕ) (d : Fin s) (i j : Fin n) :
    empiricalCtrlGramian sys T d i j =
      tProd (inputSnapshotTensor sys.A sys.B T)
        (tTranspose (inputSnapshotTensor sys.A sys.B T)) d i j := by rfl

/-- The empirical controllability Gramian `\mathscr{X} \circledast \mathscr{X}^\top` over horizon
`t = 0, \dots, T` equals the finite-horizon controllability Gramian `finiteCtrlGramian sys
(T + 1)`. -/
theorem empiricalCtrlGramian_eq_finiteCtrlGramian {n m l s : ℕ} {R : Type*} [CommSemiring R]
    (sys : TPDS n m l s R) (T : ℕ) :
    empiricalCtrlGramian sys T = finiteCtrlGramian sys (T + 1) := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · ext d; exact d.elim0
  · have : NeZero s := ⟨hs.ne'⟩
    apply bcirc_injective
    rw [empiricalCtrlGramian_def, bcirc_tProd, bcirc_tTranspose, bcirc_finiteCtrlGramian]
    ext ⟨a, i⟩ ⟨b, j'⟩
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.transpose_apply, bcirc_apply,
      inputSnapshotTensor_apply]
    have hswap : ∀ k : Fin s,
        (∑ c : Fin (m * (T + 1)),
          channelInputSnapshot sys.A sys.B T (finProdFinEquiv.symm c).1 (a - k) i
              (finProdFinEquiv.symm c).2 *
            channelInputSnapshot sys.A sys.B T (finProdFinEquiv.symm c).1 (b - k) j'
              (finProdFinEquiv.symm c).2) =
          ∑ j : Fin m, ∑ t : Fin (T + 1),
            tProd (tPow sys.A (t : ℕ)) sys.B (a - k) i j *
              tProd (tPow sys.A (t : ℕ)) sys.B (b - k) j' j := by
      intro k
      rw [← Fintype.sum_prod_type', ← Equiv.sum_comp finProdFinEquiv.symm]
      refine Finset.sum_congr rfl fun ⟨j, t⟩ _ ↦ ?_
      simp only [channelInputSnapshot_apply, tProd_tensor3Col, tensor3Col_apply]
    simp_rw [hswap]
    rw [Finset.sum_comm]
    have hcomm :
        (∑ x : Fin m, ∑ k : Fin s, ∑ t : Fin (T + 1),
          tProd (tPow sys.A (t : ℕ)) sys.B (a - k) i x *
            tProd (tPow sys.A (t : ℕ)) sys.B (b - k) j' x) =
          ∑ t : Fin (T + 1), ∑ k : Fin s, ∑ j : Fin m,
            tProd (tPow sys.A (t : ℕ)) sys.B (a - k) i j *
              tProd (tPow sys.A (t : ℕ)) sys.B (b - k) j' j := by
      simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin s)))]
      rw [Finset.sum_comm]
    rw [hcomm, Matrix.sum_apply, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [← bcirc_ctrlGramianTerm, ctrlGramianTerm_eq_tProd_tTranspose, bcirc_tProd, bcirc_tTranspose,
      Matrix.mul_apply, Fintype.sum_prod_type]
    rfl

/-- The empirical controllability Gramian is T-symmetric over any commutative semiring. -/
theorem isTSymm_empiricalCtrlGramian {n m l s : ℕ} {R : Type*} [CommSemiring R]
    (sys : TPDS n m l s R) (T : ℕ) :
    IsTSymm (empiricalCtrlGramian sys T) :=
  isTSymm_tProd_tTranspose_self _

/-- For a real TPDS, `\xi(\mathscr{W}^{\text{c}}_{\text{emp}})` is positive semidefinite. -/
theorem posSemidef_bcirc_empiricalCtrlGramian {n m l s : ℕ} (sys : TPDS n m l s ℝ) (T : ℕ) :
    (bcirc (empiricalCtrlGramian sys T)).PosSemidef := by
  rw [empiricalCtrlGramian_def, bcirc_tProd, bcirc_tTranspose,
    ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact Matrix.posSemidef_self_mul_conjTranspose _

/-- Entrywise convergence of the empirical controllability Gramian to `\mathscr{W}^{\text{c}}` as
the snapshot horizon `T → ∞`, assuming `HasSummableCtrlGramian sys`. -/
theorem tendsto_empiricalCtrlGramian_ctrlGramian {n m l s : ℕ} {sys : TPDS n m l s ℝ}
    (h : HasSummableCtrlGramian sys) (d : Fin s) (i j : Fin n) :
    Filter.Tendsto (fun T : ℕ ↦ empiricalCtrlGramian sys T d i j) Filter.atTop
      (nhds (ctrlGramian sys d i j)) := by
  have htend :
      Filter.Tendsto (fun K : ℕ ↦ ∑ k ∈ Finset.range K, ctrlGramianTerm sys k d i j)
        Filter.atTop (nhds (ctrlGramian sys d i j)) := by
    simpa [ctrlGramian_apply] using (h d i j).hasSum.tendsto_sum_nat
  refine (htend.comp (Filter.tendsto_add_atTop_nat 1)).congr fun T ↦ ?_
  simp only [Function.comp_apply, empiricalCtrlGramian_eq_finiteCtrlGramian, finiteCtrlGramian_def,
    Finset.sum_apply, Matrix.sum_apply]

/-- Entrywise convergence of the empirical controllability Gramian to `\mathscr{W}^{\text{c}}` as
`T → ∞` for any Schur-stable real TPDS. -/
theorem IsTPDSSchurStable.tendsto_empiricalCtrlGramian_ctrlGramian {n m l s : ℕ}
    {sys : TPDS n m l s ℝ} (hA : IsTPDSSchurStable sys) (d : Fin s) (i j : Fin n) :
    Filter.Tendsto (fun T : ℕ ↦ empiricalCtrlGramian sys T d i j) Filter.atTop
      (nhds (ctrlGramian sys d i j)) :=
  _root_.Papers.arxiv_2504_14721.tendsto_empiricalCtrlGramian_ctrlGramian
    hA.hasSummableCtrlGramian d i j

/-! ### 2. Permutation matrices, unfolded LTI snapshots, and Lemma 5 -/

/-- Permutation matrix `P \in R^{\alpha \times \beta}` induced by a bijection `e : \alpha \simeq
\beta`, satisfying `P_{i, j} = 1` iff `e i = j`. -/
def equivPermMatrix {α β R : Type*} [DecidableEq β] [Zero R] [One R]
    (e : α ≃ β) : Matrix α β R :=
  Matrix.of fun i j ↦ if e i = j then 1 else 0

theorem equivPermMatrix_def {α β R : Type*} [DecidableEq β] [Zero R] [One R] (e : α ≃ β) :
    equivPermMatrix (R := R) e = Matrix.of fun i j ↦ if e i = j then 1 else 0 := by rfl

@[simp, grind =] theorem equivPermMatrix_apply {α β R : Type*} [DecidableEq β] [Zero R] [One R]
    (e : α ≃ β) (i : α) (j : β) :
    equivPermMatrix (R := R) e i j = if e i = j then 1 else 0 := by rfl

theorem equivPermMatrix_mul_transpose {α β R : Type*} [Fintype β] [DecidableEq α] [DecidableEq β]
    [NonAssocSemiring R] (e : α ≃ β) :
    equivPermMatrix (R := R) e * (equivPermMatrix (R := R) e)ᵀ = 1 := by
  ext i₁ i₂
  rw [Matrix.mul_apply, Matrix.one_apply]
  by_cases hi : i₁ = i₂
  · subst hi
    simp only [↓reduceIte]
    rw [Finset.sum_eq_single (e i₁)]
    · simp [equivPermMatrix_apply]
    · intro b _ hb; simp [equivPermMatrix_apply, Ne.symm hb]
    · intro hm; exact absurd (Finset.mem_univ (e i₁)) hm
  · simp only [hi, ↓reduceIte]
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    by_cases hb : e i₁ = b
    · have hne : e i₂ ≠ b := by rw [← hb]; exact e.injective.ne (Ne.symm hi)
      simp [Matrix.transpose_apply, equivPermMatrix_apply, hne]
    · simp [equivPermMatrix_apply, hb]

theorem transpose_equivPermMatrix_mul {α β R : Type*} [Fintype α] [DecidableEq β]
    [NonAssocSemiring R] (e : α ≃ β) :
    (equivPermMatrix (R := R) e)ᵀ * equivPermMatrix (R := R) e = 1 := by
  ext j₁ j₂
  rw [Matrix.mul_apply, Matrix.one_apply]
  by_cases hj : j₁ = j₂
  · subst hj
    simp only [↓reduceIte]
    rw [Finset.sum_eq_single (e.symm j₁)]
    · simp [Matrix.transpose_apply, equivPermMatrix_apply]
    · intro a _ ha
      have hne : e a ≠ j₁ := fun h ↦ ha (by rw [← h, Equiv.symm_apply_apply])
      simp [Matrix.transpose_apply, equivPermMatrix_apply, hne]
    · intro hm; exact absurd (Finset.mem_univ (e.symm j₁)) hm
  · simp only [hj, ↓reduceIte]
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    by_cases ha : e a = j₁
    · have hne : e a ≠ j₂ := by rw [ha]; exact hj
      simp [Matrix.transpose_apply, equivPermMatrix_apply, hne]
    · simp [Matrix.transpose_apply, equivPermMatrix_apply, ha]

theorem mul_equivPermMatrix {γ α β R : Type*} [Fintype α] [DecidableEq β]
    [NonAssocSemiring R] (M : Matrix γ α R) (e : α ≃ β) :
    M * equivPermMatrix (R := R) e = M.submatrix id e.symm := by
  ext i j
  rw [Matrix.mul_apply, Matrix.submatrix_apply, id_eq, Finset.sum_eq_single (e.symm j)]
  · simp [equivPermMatrix_apply]
  · intro a _ ha
    have hne : e a ≠ j := fun h ↦ ha (by rw [← h, Equiv.symm_apply_apply])
    simp [equivPermMatrix_apply, hne]
  · intro hm; exact absurd (Finset.mem_univ (e.symm j)) hm

theorem transpose_mul_equivPermMatrix {γ α β R : Type*} [Fintype α] [DecidableEq β]
    [NonAssocSemiring R] (M : Matrix γ α R) (e : α ≃ β) :
    (M * equivPermMatrix (R := R) e)ᵀ = (equivPermMatrix (R := R) e)ᵀ * Mᵀ := by
  rw [mul_equivPermMatrix]
  ext j i
  rw [Matrix.transpose_apply, Matrix.submatrix_apply, id_eq, Matrix.mul_apply,
    Finset.sum_eq_single (e.symm j)]
  · simp [Matrix.transpose_apply, equivPermMatrix_apply]
  · intro a _ ha
    have hne : e a ≠ j := fun h ↦ ha (by rw [← h, Equiv.symm_apply_apply])
    simp [Matrix.transpose_apply, equivPermMatrix_apply, hne]
  · intro hm; exact absurd (Finset.mem_univ (e.symm j)) hm

theorem mul_equivPermMatrix_mul_transpose {γ α β R : Type*} [Fintype α] [Fintype β]
    [DecidableEq β] [Semiring R] (M : Matrix γ α R) (N : Matrix γ β R)
    (e : α ≃ β) (h : M * equivPermMatrix (R := R) e = N) :
    M * Mᵀ = N * Nᵀ := by
  classical
  rw [← h, transpose_mul_equivPermMatrix, Matrix.mul_assoc,
    ← Matrix.mul_assoc (equivPermMatrix (R := R) e), equivPermMatrix_mul_transpose, Matrix.one_mul]

/-- Column permutation equivalence `Fin s × Fin m ≃ Fin m × (Fin s × Fin 1)` relating the
columns of `\xi(\mathscr{B})` to `[\xi(\mathscr{B}_0)\ \cdots\ \xi(\mathscr{B}_{m-1})]`. -/
@[expose] def bcircTensorColPermEquiv (m s : ℕ) :
    Fin s × Fin m ≃ Fin m × (Fin s × Fin 1) where
  toFun p := (p.2, (p.1, 0))
  invFun q := (q.2.1, q.1)
  left_inv _ := rfl
  right_inv q := by
    rcases q with ⟨j, ⟨k, c⟩⟩
    exact Prod.ext rfl (Prod.ext rfl (Subsingleton.elim 0 c))

/-- Block-column stack `[\xi(\mathscr{B}_0)\ \cdots\ \xi(\mathscr{B}_{m-1})]` formed from the
block-circulant matrices of the lateral slices `\mathscr{B}_j`. -/
def bcircColStack {n m s : ℕ} {R : Type*} (B : Tensor3 n m s R) :
    Matrix (Fin s × Fin n) (Fin m × (Fin s × Fin 1)) R :=
  Matrix.of fun p q ↦ bcirc (tensor3Col B q.1) p q.2

@[simp, grind =] theorem bcircColStack_apply {n m s : ℕ} {R : Type*} (B : Tensor3 n m s R)
    (p : Fin s × Fin n) (q : Fin m × (Fin s × Fin 1)) :
    bcircColStack B p q = bcirc (tensor3Col B q.1) p q.2 := by rfl

theorem bcirc_mul_bcircTensorColPermEquiv {n m s : ℕ} {R : Type*} [Semiring R]
    (B : Tensor3 n m s R) :
    bcirc B * equivPermMatrix (R := R) (bcircTensorColPermEquiv m s) = bcircColStack B := by
  rw [mul_equivPermMatrix]
  ext ⟨a, i⟩ ⟨j, ⟨k, c⟩⟩
  rw [Matrix.submatrix_apply, id_eq, bcircColStack_apply, bcirc_tensor3Col_apply]
  rfl

theorem bcircColStack_mul_perm {n m s : ℕ} {R : Type*} [Semiring R] (B : Tensor3 n m s R) :
    bcircColStack B * equivPermMatrix (R := R) (bcircTensorColPermEquiv m s).symm = bcirc B := by
  rw [mul_equivPermMatrix]
  ext ⟨a, i⟩ ⟨k, j⟩
  rw [Matrix.submatrix_apply, id_eq, bcircColStack_apply, bcirc_tensor3Col_apply]
  rfl

/-- Single-channel impulse-response snapshot matrix
`\textbf{X}^{(j)} = [\textbf{b}_j\ \textbf{A}\textbf{b}_j\ \cdots\ \textbf{A}^T\textbf{b}_j]
\in R^{n \times (T+1)}` of a discrete-time LTI system `(A, B)`. -/
def linearChannelSnapshot {n m : ℕ} {R : Type*} [Semiring R]
    (A : Matrix (Fin n) (Fin n) R) (B : Matrix (Fin n) (Fin m) R)
    (T : ℕ) (j : Fin m) : Matrix (Fin n) (Fin (T + 1)) R :=
  Matrix.of fun i (t : Fin (T + 1)) ↦ (A ^ (t : ℕ) * B) i j

theorem linearChannelSnapshot_def {n m : ℕ} {R : Type*} [Semiring R]
    (A : Matrix (Fin n) (Fin n) R) (B : Matrix (Fin n) (Fin m) R)
    (T : ℕ) (j : Fin m) :
    linearChannelSnapshot A B T j =
      Matrix.of fun i (t : Fin (T + 1)) ↦ (A ^ (t : ℕ) * B) i j := by rfl

@[simp, grind =] theorem linearChannelSnapshot_apply {n m : ℕ} {R : Type*} [Semiring R]
    (A : Matrix (Fin n) (Fin n) R) (B : Matrix (Fin n) (Fin m) R)
    (T : ℕ) (j : Fin m) (i : Fin n) (t : Fin (T + 1)) :
    linearChannelSnapshot A B T j i t = (A ^ (t : ℕ) * B) i j := by rfl

theorem linearChannelSnapshot_col_eq_state {n m l : ℕ} {R : Type*} [Semiring R]
    (sys : LinearSystem n m l R) (T : ℕ) (j : Fin m) (t : Fin (T + 1)) :
    (fun i ↦ linearChannelSnapshot sys.A sys.B T j i t) =
      sys.state (fun i ↦ sys.B i j) (fun _ ↦ 0) (t : ℕ) := by
  suffices h : ∀ k : ℕ, sys.state (fun i ↦ sys.B i j) (fun _ ↦ 0) k =
      (fun i ↦ (sys.A ^ k * sys.B) i j) by
    ext i
    rw [linearChannelSnapshot_apply, h (t : ℕ)]
  intro k
  induction k with
  | zero =>
    change (fun i ↦ sys.B i j) = _
    simp
  | succ k ih =>
    ext i
    change (sys.A *ᵥ sys.state (fun i ↦ sys.B i j) (fun _ ↦ 0) k +
      sys.B *ᵥ (0 : Fin m → R)) i = _
    rw [Matrix.mulVec_zero, add_zero, ih, pow_succ', Matrix.mul_apply]
    simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul,
      mul_assoc]
    exact Finset.sum_comm

/-- Concatenated empirical input snapshot matrix
`\textbf{X} = [\textbf{X}^{(0)}\ \cdots\ \textbf{X}^{(m-1)}] \in R^{n \times m(T+1)}` of a
discrete-time LTI system `(A, B)`. -/
def linearInputSnapshotMatrix {n m : ℕ} {R : Type*} [Semiring R]
    (A : Matrix (Fin n) (Fin n) R) (B : Matrix (Fin n) (Fin m) R)
    (T : ℕ) : Matrix (Fin n) (Fin (m * (T + 1))) R :=
  Matrix.of fun i c ↦
    let jt := finProdFinEquiv.symm c
    linearChannelSnapshot A B T jt.1 i jt.2

theorem linearInputSnapshotMatrix_def {n m : ℕ} {R : Type*} [Semiring R]
    (A : Matrix (Fin n) (Fin n) R) (B : Matrix (Fin n) (Fin m) R) (T : ℕ) :
    linearInputSnapshotMatrix A B T =
      Matrix.of fun i c ↦
        let jt := finProdFinEquiv.symm c
        linearChannelSnapshot A B T jt.1 i jt.2 := by rfl

@[simp, grind =] theorem linearInputSnapshotMatrix_apply {n m : ℕ} {R : Type*} [Semiring R]
    (A : Matrix (Fin n) (Fin n) R) (B : Matrix (Fin n) (Fin m) R) (T : ℕ)
    (i : Fin n) (c : Fin (m * (T + 1))) :
    linearInputSnapshotMatrix A B T i c =
      linearChannelSnapshot A B T (finProdFinEquiv.symm c).1 i
        (finProdFinEquiv.symm c).2 := by rfl

theorem linearInputSnapshotMatrix_apply_finProdFinEquiv {n m : ℕ} {R : Type*}
    [Semiring R] (A : Matrix (Fin n) (Fin n) R) (B : Matrix (Fin n) (Fin m) R) (T : ℕ)
    (i : Fin n) (j : Fin m) (t : Fin (T + 1)) :
    linearInputSnapshotMatrix A B T i (finProdFinEquiv (j, t)) =
      linearChannelSnapshot A B T j i t := by
  rw [linearInputSnapshotMatrix_apply, Equiv.symm_apply_apply]

/-- Empirical controllability Gramian `\textbf{X}\textbf{X}^\top \in R^{n \times n}` of a
discrete-time LTI system. -/
def linearEmpiricalCtrlGramian {n m l : ℕ} {R : Type*} [Semiring R]
    (sys : LinearSystem n m l R) (T : ℕ) : Matrix (Fin n) (Fin n) R :=
  let X := linearInputSnapshotMatrix sys.A sys.B T
  X * Xᵀ

theorem linearEmpiricalCtrlGramian_def {n m l : ℕ} {R : Type*} [Semiring R]
    (sys : LinearSystem n m l R) (T : ℕ) :
    linearEmpiricalCtrlGramian sys T =
      linearInputSnapshotMatrix sys.A sys.B T *
        (linearInputSnapshotMatrix sys.A sys.B T)ᵀ := by rfl

theorem linearEmpiricalCtrlGramian_eq_sum {n m l : ℕ} {R : Type*} [CommSemiring R]
    (sys : LinearSystem n m l R) (T : ℕ) :
    linearEmpiricalCtrlGramian sys T =
      ∑ t ∈ Finset.range (T + 1), sys.A ^ t * sys.B * sys.Bᵀ * (sys.Aᵀ) ^ t := by
  ext i₁ i₂
  rw [linearEmpiricalCtrlGramian_def, Matrix.mul_apply, ← Equiv.sum_comp finProdFinEquiv,
    Fintype.sum_prod_type]
  simp only [Matrix.transpose_apply, linearInputSnapshotMatrix_apply_finProdFinEquiv,
    linearChannelSnapshot_apply]
  rw [Finset.sum_comm, ← Fin.sum_univ_eq_sum_range, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [Matrix.mul_assoc, ← Matrix.transpose_pow, ← Matrix.transpose_mul, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ ↦ rfl

/-- Unfolded discrete-time LTI system `(\xi(\mathscr{A}), \xi(\mathscr{B}), \xi(\mathscr{C}))`
of dimensions `(s * n, s * m, s * l)` indexed via `finProdFinEquiv`. -/
def unfoldedLinearSystem {n m l s : ℕ} {R : Type*} (sys : TPDS n m l s R) :
    LinearSystem (s * n) (s * m) (s * l) R where
  A := Matrix.reindex finProdFinEquiv finProdFinEquiv (bcirc sys.A)
  B := Matrix.reindex finProdFinEquiv finProdFinEquiv (bcirc sys.B)
  C := Matrix.reindex finProdFinEquiv finProdFinEquiv (bcirc sys.C)

theorem unfoldedLinearSystem_def {n m l s : ℕ} {R : Type*} (sys : TPDS n m l s R) :
    unfoldedLinearSystem sys =
      { A := Matrix.reindex finProdFinEquiv finProdFinEquiv (bcirc sys.A)
        B := Matrix.reindex finProdFinEquiv finProdFinEquiv (bcirc sys.B)
        C := Matrix.reindex finProdFinEquiv finProdFinEquiv (bcirc sys.C) } := by rfl

@[simp, grind =] theorem unfoldedLinearSystem_A {n m l s : ℕ} {R : Type*}
    (sys : TPDS n m l s R) :
    (unfoldedLinearSystem sys).A =
      Matrix.reindex finProdFinEquiv finProdFinEquiv (bcirc sys.A) := by rfl

@[simp, grind =] theorem unfoldedLinearSystem_B {n m l s : ℕ} {R : Type*}
    (sys : TPDS n m l s R) :
    (unfoldedLinearSystem sys).B =
      Matrix.reindex finProdFinEquiv finProdFinEquiv (bcirc sys.B) := by rfl

@[simp, grind =] theorem unfoldedLinearSystem_C {n m l s : ℕ} {R : Type*}
    (sys : TPDS n m l s R) :
    (unfoldedLinearSystem sys).C =
      Matrix.reindex finProdFinEquiv finProdFinEquiv (bcirc sys.C) := by rfl

private lemma reindex_bcirc_pow {n s : ℕ} {R : Type*} [Semiring R]
    (A : Tensor3 n n s R) (k : ℕ) :
    (Matrix.reindex finProdFinEquiv finProdFinEquiv (bcirc A)) ^ k =
      Matrix.reindex finProdFinEquiv finProdFinEquiv ((bcirc A) ^ k) := by
  induction k with
  | zero =>
    ext p q
    rw [pow_zero, pow_zero, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.one_apply,
      Matrix.one_apply]
    simp only [finProdFinEquiv.symm.injective.eq_iff]
  | succ k ih =>
    rw [pow_succ, pow_succ, ih, Matrix.reindex_apply, Matrix.reindex_apply,
      Matrix.submatrix_mul_equiv, ← Matrix.reindex_apply]

theorem unfoldedLinearSystem_step {n m l s : ℕ} {R : Type*} [NonUnitalNonAssocSemiring R]
    (sys : TPDS n m l s R) (X : Tensor3 n 1 s R) (U : Tensor3 m 1 s R)
    (k : Fin s) (i : Fin n) :
    (unfoldedLinearSystem sys).step
        (fun p ↦ unfold X (finProdFinEquiv.symm p) 0)
        (fun q ↦ unfold U (finProdFinEquiv.symm q) 0)
        (finProdFinEquiv (k, i)) =
      unfold (sys.tpdsStep X U) (k, i) 0 := by
  rw [unfold_tpdsStep]
  change ((unfoldedLinearSystem sys).A *ᵥ (fun p ↦ unfold X (finProdFinEquiv.symm p) 0) +
    (unfoldedLinearSystem sys).B *ᵥ (fun q ↦ unfold U (finProdFinEquiv.symm q) 0))
    (finProdFinEquiv (k, i)) = _
  simp only [Pi.add_apply, Matrix.add_apply, unfoldedLinearSystem_A, unfoldedLinearSystem_B,
    Matrix.mulVec, Matrix.reindex_apply, Matrix.submatrix_apply, finProdFinEquiv.symm_apply_apply,
    Matrix.mul_apply]
  congr 1
  · rw [← Equiv.sum_comp finProdFinEquiv.symm]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp
  · rw [← Equiv.sum_comp finProdFinEquiv.symm]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    simp

theorem unfoldedLinearSystem_output {n m l s : ℕ} {R : Type*} [NonUnitalNonAssocSemiring R]
    (sys : TPDS n m l s R) (X : Tensor3 n 1 s R) (k : Fin s) (i : Fin l) :
    (unfoldedLinearSystem sys).output
        (fun p ↦ unfold X (finProdFinEquiv.symm p) 0)
        (finProdFinEquiv (k, i)) =
      unfold (sys.tpdsOut X) (k, i) 0 := by
  rw [unfold_tpdsOut]
  change ((unfoldedLinearSystem sys).C *ᵥ (fun p ↦ unfold X (finProdFinEquiv.symm p) 0))
    (finProdFinEquiv (k, i)) = _
  simp only [unfoldedLinearSystem_C, Matrix.mulVec, Matrix.reindex_apply, Matrix.submatrix_apply,
    finProdFinEquiv.symm_apply_apply, Matrix.mul_apply]
  rw [← Equiv.sum_comp finProdFinEquiv.symm]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  simp

/-- Column permutation equivalence `Fin s × Fin (T + 1) ≃ Fin (T + 1) × (Fin s × Fin 1)`
between `\xi(\mathscr{X}^{(j)})` and
`[\xi(\mathscr{B}_j)\ \xi(\mathscr{A})\xi(\mathscr{B}_j)\ \cdots\
\xi(\mathscr{A})^T\xi(\mathscr{B}_j)]`. -/
@[expose] def bcircChannelSnapshotEquiv (T s : ℕ) :
    Fin s × Fin (T + 1) ≃ Fin (T + 1) × (Fin s × Fin 1) where
  toFun p := (p.2, (p.1, 0))
  invFun q := (q.2.1, q.1)
  left_inv _ := rfl
  right_inv q := by
    rcases q with ⟨t, ⟨k, c⟩⟩
    exact Prod.ext rfl (Prod.ext rfl (Subsingleton.elim 0 c))

/-- Block matrix `[\xi(\mathscr{B}_j)\ \xi(\mathscr{A})\xi(\mathscr{B}_j)\ \cdots\
\xi(\mathscr{A})^T\xi(\mathscr{B}_j)]` with columns indexed by `Fin (T + 1) × (Fin s × Fin 1)`. -/
def bcircChannelBlocks {n m s : ℕ} {R : Type*} [Semiring R]
    (A : Tensor3 n n s R) (B : Tensor3 n m s R) (T : ℕ) (j : Fin m) :
    Matrix (Fin s × Fin n) (Fin (T + 1) × (Fin s × Fin 1)) R :=
  Matrix.of fun p q ↦ ((bcirc A) ^ (q.1 : ℕ) * bcirc (tensor3Col B j)) p q.2

@[simp, grind =] theorem bcircChannelBlocks_apply {n m s : ℕ} {R : Type*} [Semiring R]
    (A : Tensor3 n n s R) (B : Tensor3 n m s R) (T : ℕ) (j : Fin m)
    (p : Fin s × Fin n) (q : Fin (T + 1) × (Fin s × Fin 1)) :
    bcircChannelBlocks A B T j p q = ((bcirc A) ^ (q.1 : ℕ) * bcirc (tensor3Col B j)) p q.2 := by
  rfl

/-- Single-channel block-circulant snapshot permutation identity:
`\xi(\mathscr{X}^{(j)}) \textbf{P}_1 = [\xi(\mathscr{B}_j)\ \xi(\mathscr{A})\xi(\mathscr{B}_j)\
\cdots\ \xi(\mathscr{A})^T\xi(\mathscr{B}_j)]`. -/
theorem bcirc_channelInputSnapshot_mul_perm {n m s : ℕ} {R : Type*} [Semiring R]
    (A : Tensor3 n n s R) (B : Tensor3 n m s R) (T : ℕ) (j : Fin m) :
    bcirc (channelInputSnapshot A B T j) *
        equivPermMatrix (R := R) (bcircChannelSnapshotEquiv T s) =
      bcircChannelBlocks A B T j := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · ext ⟨a, _⟩ _; exact a.elim0
  · have : NeZero s := ⟨hs.ne'⟩
    rw [mul_equivPermMatrix]
    ext ⟨a, i⟩ ⟨t, ⟨k, c⟩⟩
    rw [Subsingleton.elim c 0]
    simp only [Matrix.submatrix_apply, id_eq, bcircChannelSnapshotEquiv, Equiv.coe_fn_symm_mk,
      bcirc_apply, channelInputSnapshot_apply, bcircChannelBlocks_apply]
    rw [← bcirc_col_zero (tProd (tPow A (t : ℕ)) (tensor3Col B j)) (a - k) i 0]
    have hshift :
        bcirc (tProd (tPow A (t : ℕ)) (tensor3Col B j)) (a - k, i) (0, 0) =
          bcirc (tProd (tPow A (t : ℕ)) (tensor3Col B j)) (a, i) (k, 0) := by
      simp [bcirc_apply]
    rw [hshift, bcirc_tProd, bcirc_tPow]

theorem bcirc_channelInputSnapshot_eq_blocks_mul_perm {n m s : ℕ} {R : Type*} [Semiring R]
    (A : Tensor3 n n s R) (B : Tensor3 n m s R) (T : ℕ) (j : Fin m) :
    bcirc (channelInputSnapshot A B T j) =
      bcircChannelBlocks A B T j *
        equivPermMatrix (R := R) (bcircChannelSnapshotEquiv T s).symm := by
  rw [← bcirc_channelInputSnapshot_mul_perm, Matrix.mul_assoc, mul_equivPermMatrix]
  have h1 :
      equivPermMatrix (R := R) (bcircChannelSnapshotEquiv T s) *
          (equivPermMatrix (R := R) (bcircChannelSnapshotEquiv T s).symm) = 1 := by
    rw [mul_equivPermMatrix]
    ext ⟨k₁, t₁⟩ ⟨k₂, t₂⟩
    simp [Matrix.one_apply]
  rw [← mul_equivPermMatrix, h1, Matrix.mul_one]

/-- Column permutation equivalence `Fin s × Fin (m * (T + 1)) ≃ Fin m × (Fin s × Fin (T + 1))`
regrouping `\xi(\mathscr{X})` into `[\xi(\mathscr{X}^{(0)})\ \cdots\ \xi(\mathscr{X}^{(m-1)})]`. -/
@[expose] def bcircChannelConcatEquiv (m T s : ℕ) :
    Fin s × Fin (m * (T + 1)) ≃ Fin m × (Fin s × Fin (T + 1)) where
  toFun p :=
    let jt := finProdFinEquiv.symm p.2
    (jt.1, (p.1, jt.2))
  invFun q := (q.2.1, finProdFinEquiv (q.1, q.2.2))
  left_inv p := by rcases p with ⟨k, c⟩; exact Prod.ext rfl (finProdFinEquiv.apply_symm_apply c)
  right_inv q := by rcases q with ⟨j, ⟨k, t⟩⟩; simp

/-- Horizontal concatenation `[\xi(\mathscr{X}^{(0)})\ \cdots\ \xi(\mathscr{X}^{(m-1)})]` of
the block-circulant channel snapshots. -/
def bcircChannelConcat {n m s : ℕ} {R : Type*} [Semiring R]
    (A : Tensor3 n n s R) (B : Tensor3 n m s R) (T : ℕ) :
    Matrix (Fin s × Fin n) (Fin m × (Fin s × Fin (T + 1))) R :=
  Matrix.of fun p q ↦ bcirc (channelInputSnapshot A B T q.1) p q.2

@[simp, grind =] theorem bcircChannelConcat_apply {n m s : ℕ} {R : Type*} [Semiring R]
    (A : Tensor3 n n s R) (B : Tensor3 n m s R) (T : ℕ)
    (p : Fin s × Fin n) (q : Fin m × (Fin s × Fin (T + 1))) :
    bcircChannelConcat A B T p q = bcirc (channelInputSnapshot A B T q.1) p q.2 := by rfl

theorem bcirc_inputSnapshotTensor_mul_channelConcat {n m s : ℕ} {R : Type*} [Semiring R]
    (A : Tensor3 n n s R) (B : Tensor3 n m s R) (T : ℕ) :
    bcirc (inputSnapshotTensor A B T) *
        equivPermMatrix (R := R) (bcircChannelConcatEquiv m T s) =
      bcircChannelConcat A B T := by
  rw [mul_equivPermMatrix]
  ext ⟨a, i⟩ ⟨j, ⟨k, t⟩⟩
  rw [Matrix.submatrix_apply, id_eq, bcircChannelConcatEquiv, Equiv.coe_fn_symm_mk, bcirc_apply,
    inputSnapshotTensor_apply_finProdFinEquiv, bcircChannelConcat_apply, bcirc_apply]

/-- Column permutation equivalence `Fin s × Fin (m * (T + 1)) ≃ (Fin s × Fin m) × Fin (T + 1)`
aligning `\xi(\mathscr{X})` directly with the `(k, j)` input channels and time steps `t`. -/
@[expose] def bcircInputSnapshotEquiv (m T s : ℕ) :
    Fin s × Fin (m * (T + 1)) ≃ (Fin s × Fin m) × Fin (T + 1) where
  toFun p :=
    let jt := finProdFinEquiv.symm p.2
    ((p.1, jt.1), jt.2)
  invFun q := (q.1.1, finProdFinEquiv (q.1.2, q.2))
  left_inv p := by rcases p with ⟨k, c⟩; exact Prod.ext rfl (finProdFinEquiv.apply_symm_apply c)
  right_inv q := by rcases q with ⟨⟨k, j⟩, t⟩; simp

/-- Unfolded input snapshot matrix `\textbf{X}` indexed by `(Fin s × Fin n) × ((Fin s × Fin m) ×
Fin (T + 1))` with column `((k, j), t)` equal to `(\xi(\mathscr{A})^t \xi(\mathscr{B}))_{:, (k,
j)}`. -/
def bcircUnfoldedSnapshotMatrix {n m s : ℕ} {R : Type*} [Semiring R]
    (A : Tensor3 n n s R) (B : Tensor3 n m s R) (T : ℕ) :
    Matrix (Fin s × Fin n) ((Fin s × Fin m) × Fin (T + 1)) R :=
  Matrix.of fun p q ↦ ((bcirc A) ^ (q.2 : ℕ) * bcirc B) p q.1

@[simp, grind =] theorem bcircUnfoldedSnapshotMatrix_apply {n m s : ℕ} {R : Type*} [Semiring R]
    (A : Tensor3 n n s R) (B : Tensor3 n m s R) (T : ℕ)
    (p : Fin s × Fin n) (q : (Fin s × Fin m) × Fin (T + 1)) :
    bcircUnfoldedSnapshotMatrix A B T p q = ((bcirc A) ^ (q.2 : ℕ) * bcirc B) p q.1 := by rfl

/-- Block-circulant input snapshot permutation identity: `\xi(\mathscr{X}) \textbf{P} = \textbf{X}`,
where `\textbf{P}` is the orthogonal column permutation aligning `(k, (j, t))` with `((k, j),
t)`. -/
theorem bcirc_inputSnapshotTensor_mul_perm {n m s : ℕ} {R : Type*} [Semiring R]
    (A : Tensor3 n n s R) (B : Tensor3 n m s R) (T : ℕ) :
    bcirc (inputSnapshotTensor A B T) *
        equivPermMatrix (R := R) (bcircInputSnapshotEquiv m T s) =
      bcircUnfoldedSnapshotMatrix A B T := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · ext ⟨a, _⟩ _; exact a.elim0
  · have : NeZero s := ⟨hs.ne'⟩
    rw [mul_equivPermMatrix]
    ext ⟨a, i⟩ ⟨⟨k, j⟩, t⟩
    simp only [Matrix.submatrix_apply, id_eq, bcircInputSnapshotEquiv, Equiv.coe_fn_symm_mk,
      bcirc_apply, inputSnapshotTensor_apply_finProdFinEquiv, channelInputSnapshot_apply,
      tProd_tensor3Col, tensor3Col_apply, bcircUnfoldedSnapshotMatrix_apply]
    rw [← bcirc_col_zero (tProd (tPow A (t : ℕ)) B) (a - k) i j]
    have hshift :
        bcirc (tProd (tPow A (t : ℕ)) B) (a - k, i) (0, j) =
          bcirc (tProd (tPow A (t : ℕ)) B) (a, i) (k, j) := by
      simp [bcirc_apply]
    rw [hshift, bcirc_tProd, bcirc_tPow]

/-- Block-circulant empirical controllability Gramian factorization:
`\xi(\mathscr{W}^{\text{c}}_{\text{emp}}) = \xi(\mathscr{X})\xi(\mathscr{X})^\top =
\textbf{X}\textbf{X}^\top`, matching the empirical controllability Gramian of `(\xi(\mathscr{A}),
\xi(\mathscr{B}))`. -/
theorem bcirc_empiricalCtrlGramian_eq_mul_transpose {n m l s : ℕ} {R : Type*} [Semiring R]
    (sys : TPDS n m l s R) (T : ℕ) :
    bcirc (empiricalCtrlGramian sys T) =
      bcircUnfoldedSnapshotMatrix sys.A sys.B T *
        (bcircUnfoldedSnapshotMatrix sys.A sys.B T)ᵀ := by
  rw [empiricalCtrlGramian_def, bcirc_tProd, bcirc_tTranspose]
  exact mul_equivPermMatrix_mul_transpose _ _ (bcircInputSnapshotEquiv m T s)
    (bcirc_inputSnapshotTensor_mul_perm sys.A sys.B T)

/-- Column permutation equivalence `Fin s × Fin (m * (T + 1)) ≃ Fin ((s * m) * (T + 1))`
mapping `\xi(\mathscr{X})` columns to the `LinearSystem` snapshot matrix of `unfoldedLinearSystem
sys`. -/
@[expose] def bcircToUnfoldedSnapshotEquiv (m T s : ℕ) :
    Fin s × Fin (m * (T + 1)) ≃ Fin ((s * m) * (T + 1)) :=
  (bcircInputSnapshotEquiv m T s).trans
    ((Equiv.prodCongr finProdFinEquiv (Equiv.refl (Fin (T + 1)))).trans finProdFinEquiv)

/-- Reindexed block-circulant input snapshot permutation identity against `unfoldedLinearSystem
sys`. -/
theorem reindex_bcirc_inputSnapshotTensor_mul_perm {n m l s : ℕ} {R : Type*} [Semiring R]
    (sys : TPDS n m l s R) (T : ℕ) :
    Matrix.reindex finProdFinEquiv (Equiv.refl _) (bcirc (inputSnapshotTensor sys.A sys.B T)) *
        equivPermMatrix (R := R) (bcircToUnfoldedSnapshotEquiv m T s) =
      linearInputSnapshotMatrix (unfoldedLinearSystem sys).A (unfoldedLinearSystem sys).B T := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · ext p; exact (finProdFinEquiv.symm p).1.elim0
  · have : NeZero s := ⟨hs.ne'⟩
    rw [mul_equivPermMatrix]
    ext p q
    obtain ⟨⟨a, i⟩, rfl⟩ := finProdFinEquiv.surjective p
    obtain ⟨⟨kj, t⟩, rfl⟩ := finProdFinEquiv.surjective q
    obtain ⟨⟨k, j⟩, rfl⟩ := finProdFinEquiv.surjective kj
    have hsymm :
        (bcircToUnfoldedSnapshotEquiv m T s).symm
            (finProdFinEquiv (finProdFinEquiv (k, j), t)) =
          (k, finProdFinEquiv (j, t)) := by
      simp [bcircToUnfoldedSnapshotEquiv, bcircInputSnapshotEquiv]
    have hrhs :
        linearInputSnapshotMatrix (unfoldedLinearSystem sys).A (unfoldedLinearSystem sys).B T
            (finProdFinEquiv (a, i)) (finProdFinEquiv (finProdFinEquiv (k, j), t)) =
          ((bcirc sys.A) ^ (t : ℕ) * bcirc sys.B) (a, i) (k, j) := by
      rw [linearInputSnapshotMatrix_apply_finProdFinEquiv, linearChannelSnapshot_apply,
        unfoldedLinearSystem_A, unfoldedLinearSystem_B, reindex_bcirc_pow, Matrix.reindex_apply,
        Matrix.reindex_apply, Matrix.submatrix_mul_equiv]
      simp only [Matrix.submatrix_apply, finProdFinEquiv.symm_apply_apply]
    rw [hrhs]
    simp only [Matrix.submatrix_apply, Matrix.reindex_apply, Equiv.refl_symm, Equiv.refl_apply,
      id_eq, hsymm, finProdFinEquiv.symm_apply_apply, bcirc_apply,
      inputSnapshotTensor_apply_finProdFinEquiv, channelInputSnapshot_apply, tProd_tensor3Col,
      tensor3Col_apply]
    rw [← bcirc_col_zero (tProd (tPow sys.A (t : ℕ)) sys.B) (a - k) i j]
    have hshift :
        bcirc (tProd (tPow sys.A (t : ℕ)) sys.B) (a - k, i) (0, j) =
          bcirc (tProd (tPow sys.A (t : ℕ)) sys.B) (a, i) (k, j) := by
      simp [bcirc_apply]
    rw [hshift, bcirc_tProd, bcirc_tPow]

/-- Reindexed block-circulant empirical controllability Gramian equals the empirical controllability
Gramian `linearEmpiricalCtrlGramian (unfoldedLinearSystem sys) T` of the unfolded LTI system. -/
theorem reindex_bcirc_empiricalCtrlGramian_eq_mul_transpose {n m l s : ℕ} {R : Type*}
    [Semiring R] (sys : TPDS n m l s R) (T : ℕ) :
    Matrix.reindex finProdFinEquiv finProdFinEquiv (bcirc (empiricalCtrlGramian sys T)) =
      linearEmpiricalCtrlGramian (unfoldedLinearSystem sys) T := by
  have h1 :
      Matrix.reindex finProdFinEquiv finProdFinEquiv (bcirc (empiricalCtrlGramian sys T)) =
        Matrix.reindex finProdFinEquiv (Equiv.refl _)
            (bcirc (inputSnapshotTensor sys.A sys.B T)) *
          (Matrix.reindex finProdFinEquiv (Equiv.refl _)
            (bcirc (inputSnapshotTensor sys.A sys.B T)))ᵀ := by
    rw [empiricalCtrlGramian_def, bcirc_tProd, bcirc_tTranspose]
    ext p q
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.mul_apply,
      Equiv.refl_symm, Equiv.refl_apply, Matrix.transpose_apply]
  rw [h1, linearEmpiricalCtrlGramian_def]
  exact mul_equivPermMatrix_mul_transpose _ _ (bcircToUnfoldedSnapshotEquiv m T s)
    (reindex_bcirc_inputSnapshotTensor_mul_perm sys T)

/-! ### 3. Adjoint TPDS, empirical observability Gramian, and Algorithm 2 (T-BPOD) -/

/-- Adjoint TPDS `\mathscr{Y}(t+1) = \mathscr{A}^\top \circledast \mathscr{Y}(t) +
\mathscr{C}^\top \circledast \mathscr{V}(t)` (with output tensor `\mathscr{B}^\top`). -/
def adjointTPDS {n m l s : ℕ} {R : Type*} (sys : TPDS n m l s R) : TPDS n l m s R where
  A := tTranspose sys.A
  B := tTranspose sys.C
  C := tTranspose sys.B

theorem adjointTPDS_def {n m l s : ℕ} {R : Type*} (sys : TPDS n m l s R) :
    adjointTPDS sys =
      { A := tTranspose sys.A
        B := tTranspose sys.C
        C := tTranspose sys.B } := by rfl

@[simp, grind =] theorem adjointTPDS_A {n m l s : ℕ} {R : Type*} (sys : TPDS n m l s R) :
    (adjointTPDS sys).A = tTranspose sys.A := by rfl

@[simp, grind =] theorem adjointTPDS_B {n m l s : ℕ} {R : Type*} (sys : TPDS n m l s R) :
    (adjointTPDS sys).B = tTranspose sys.C := by rfl

@[simp, grind =] theorem adjointTPDS_C {n m l s : ℕ} {R : Type*} (sys : TPDS n m l s R) :
    (adjointTPDS sys).C = tTranspose sys.B := by rfl

@[simp] theorem adjointTPDS_adjointTPDS {n m l s : ℕ} {R : Type*} (sys : TPDS n m l s R) :
    adjointTPDS (adjointTPDS sys) = sys := by
  rcases sys with ⟨A, B, C⟩
  simp [adjointTPDS_def]

theorem adjointTPDS_tpdsStep {n m l s h : ℕ} {R : Type*} [NonUnitalNonAssocSemiring R]
    (sys : TPDS n m l s R) (Y : Tensor3 n h s R) (V : Tensor3 l h s R) :
    (adjointTPDS sys).tpdsStep Y V = tProd (tTranspose sys.A) Y + tProd (tTranspose sys.C) V := by
  rw [tpdsStep_def, adjointTPDS_A, adjointTPDS_B]

theorem adjointTPDS_tpdsState_zero_input {n m l s h : ℕ} [NeZero s] {R : Type*} [Semiring R]
    (sys : TPDS n m l s R) (Y₀ : Tensor3 n h s R) (t : ℕ) :
    (adjointTPDS sys).tpdsState Y₀ (fun _ ↦ 0) t =
      tProd (tPow (tTranspose sys.A) t) Y₀ :=
  tpdsState_zero_input (adjointTPDS sys) Y₀ t

/-- Output snapshot tensor `\mathscr{Y} \in R^{n \times l(L+1) \times s}` generated from
horizon-`L` impulse simulations of the adjoint TPDS `adjointTPDS sys`. -/
def outputSnapshotTensor {n m l s : ℕ} {R : Type*} [Semiring R]
    (sys : TPDS n m l s R) (L : ℕ) : Tensor3 n (l * (L + 1)) s R :=
  inputSnapshotTensor (tTranspose sys.A) (tTranspose sys.C) L

theorem outputSnapshotTensor_def {n m l s : ℕ} {R : Type*} [Semiring R]
    (sys : TPDS n m l s R) (L : ℕ) :
    outputSnapshotTensor sys L =
      inputSnapshotTensor (tTranspose sys.A) (tTranspose sys.C) L := by rfl

@[simp, grind =] theorem outputSnapshotTensor_apply {n m l s : ℕ} {R : Type*} [Semiring R]
    (sys : TPDS n m l s R) (L : ℕ) (d : Fin s) (i : Fin n) (c : Fin (l * (L + 1))) :
    outputSnapshotTensor sys L d i c =
      inputSnapshotTensor (tTranspose sys.A) (tTranspose sys.C) L d i c := by rfl

theorem outputSnapshotTensor_eq_inputSnapshotTensor_adjointTPDS {n m l s : ℕ} {R : Type*}
    [Semiring R] (sys : TPDS n m l s R) (L : ℕ) :
    outputSnapshotTensor sys L =
      inputSnapshotTensor (adjointTPDS sys).A (adjointTPDS sys).B L := by
  rw [outputSnapshotTensor_def, adjointTPDS_A, adjointTPDS_B]

/-- Empirical observability Gramian
`\mathscr{W}^{\text{o}}_{\text{emp}} = \mathscr{Y} \circledast \mathscr{Y}^\top \in
R^{n \times n \times s}` formed from the `(L + 1)`-step output snapshot tensor `\mathscr{Y}`. -/
def empiricalObsGramian {n m l s : ℕ} {R : Type*} [Semiring R]
    (sys : TPDS n m l s R) (L : ℕ) : Tensor3 n n s R :=
  let Y := outputSnapshotTensor sys L
  tProd Y (tTranspose Y)

theorem empiricalObsGramian_def {n m l s : ℕ} {R : Type*} [Semiring R]
    (sys : TPDS n m l s R) (L : ℕ) :
    empiricalObsGramian sys L =
      tProd (outputSnapshotTensor sys L) (tTranspose (outputSnapshotTensor sys L)) := by rfl

@[simp, grind =] theorem empiricalObsGramian_apply {n m l s : ℕ} {R : Type*} [Semiring R]
    (sys : TPDS n m l s R) (L : ℕ) (d : Fin s) (i j : Fin n) :
    empiricalObsGramian sys L d i j =
      tProd (outputSnapshotTensor sys L) (tTranspose (outputSnapshotTensor sys L)) d i j := by rfl

theorem empiricalObsGramian_eq_empiricalCtrlGramian_adjointTPDS {n m l s : ℕ} {R : Type*}
    [Semiring R] (sys : TPDS n m l s R) (L : ℕ) :
    empiricalObsGramian sys L = empiricalCtrlGramian (adjointTPDS sys) L := by
  rw [empiricalObsGramian_def, empiricalCtrlGramian_def,
    outputSnapshotTensor_eq_inputSnapshotTensor_adjointTPDS]

/-- The empirical observability Gramian `\mathscr{Y} \circledast \mathscr{Y}^\top` over horizon
`t = 0, \dots, L` equals the finite-horizon observability Gramian `finiteObsGramian sys
(L + 1)`. -/
theorem empiricalObsGramian_eq_finiteObsGramian {n m l s : ℕ} {R : Type*} [CommSemiring R]
    (sys : TPDS n m l s R) (L : ℕ) :
    empiricalObsGramian sys L = finiteObsGramian sys (L + 1) := by
  rw [empiricalObsGramian_eq_empiricalCtrlGramian_adjointTPDS,
    empiricalCtrlGramian_eq_finiteCtrlGramian]
  simp only [finiteCtrlGramian_def, finiteObsGramian_def, ctrlGramianTerm_def, obsGramianTerm_def,
    adjointTPDS_A, adjointTPDS_B, tTranspose_tTranspose]

/-- The empirical observability Gramian is T-symmetric over any commutative semiring. -/
theorem isTSymm_empiricalObsGramian {n m l s : ℕ} {R : Type*} [CommSemiring R]
    (sys : TPDS n m l s R) (L : ℕ) :
    IsTSymm (empiricalObsGramian sys L) :=
  isTSymm_tProd_tTranspose_self _

/-- For a real TPDS, `\xi(\mathscr{W}^{\text{o}}_{\text{emp}})` is positive semidefinite. -/
theorem posSemidef_bcirc_empiricalObsGramian {n m l s : ℕ} (sys : TPDS n m l s ℝ) (L : ℕ) :
    (bcirc (empiricalObsGramian sys L)).PosSemidef :=
  posSemidef_bcirc_empiricalCtrlGramian (adjointTPDS sys) L

/-- Block-circulant representation of `\mathscr{W}^{\text{o}}_{\text{emp}}` as `\textbf{Y}
\textbf{Y}^\top` for the adjoint snapshot matrix `\textbf{Y}`. -/
theorem bcirc_empiricalObsGramian_eq_mul_transpose {n m l s : ℕ} {R : Type*} [Semiring R]
    (sys : TPDS n m l s R) (L : ℕ) :
    bcirc (empiricalObsGramian sys L) =
      bcircUnfoldedSnapshotMatrix (tTranspose sys.A) (tTranspose sys.C) L *
        (bcircUnfoldedSnapshotMatrix (tTranspose sys.A) (tTranspose sys.C) L)ᵀ :=
  bcirc_empiricalCtrlGramian_eq_mul_transpose (adjointTPDS sys) L

/-- Reindexed block-circulant empirical observability Gramian equals the empirical controllability
Gramian of the adjoint unfolded LTI system `unfoldedLinearSystem (adjointTPDS sys)`. -/
theorem reindex_bcirc_empiricalObsGramian_eq_mul_transpose {n m l s : ℕ} {R : Type*} [Semiring R]
    (sys : TPDS n m l s R) (L : ℕ) :
    Matrix.reindex finProdFinEquiv finProdFinEquiv (bcirc (empiricalObsGramian sys L)) =
      linearEmpiricalCtrlGramian (unfoldedLinearSystem (adjointTPDS sys)) L :=
  reindex_bcirc_empiricalCtrlGramian_eq_mul_transpose (adjointTPDS sys) L

/-- Entrywise convergence of the empirical observability Gramian to `\mathscr{W}^{\text{o}}` as
the snapshot horizon `L → ∞`, assuming `HasSummableObsGramian sys`. -/
theorem tendsto_empiricalObsGramian_obsGramian {n m l s : ℕ} {sys : TPDS n m l s ℝ}
    (h : HasSummableObsGramian sys) (d : Fin s) (i j : Fin n) :
    Filter.Tendsto (fun L : ℕ ↦ empiricalObsGramian sys L d i j) Filter.atTop
      (nhds (obsGramian sys d i j)) := by
  have htend :
      Filter.Tendsto (fun K : ℕ ↦ ∑ k ∈ Finset.range K, obsGramianTerm sys k d i j)
        Filter.atTop (nhds (obsGramian sys d i j)) := by
    simpa [obsGramian_apply] using (h d i j).hasSum.tendsto_sum_nat
  refine (htend.comp (Filter.tendsto_add_atTop_nat 1)).congr fun L ↦ ?_
  simp only [Function.comp_apply, empiricalObsGramian_eq_finiteObsGramian, finiteObsGramian_def,
    Finset.sum_apply, Matrix.sum_apply]

/-- Entrywise convergence of the empirical observability Gramian to `\mathscr{W}^{\text{o}}` as
`L → ∞` for any Schur-stable real TPDS. -/
theorem IsTPDSSchurStable.tendsto_empiricalObsGramian_obsGramian {n m l s : ℕ}
    {sys : TPDS n m l s ℝ} (hA : IsTPDSSchurStable sys) (d : Fin s) (i j : Fin n) :
    Filter.Tendsto (fun L : ℕ ↦ empiricalObsGramian sys L d i j) Filter.atTop
      (nhds (obsGramian sys d i j)) :=
  _root_.Papers.arxiv_2504_14721.tendsto_empiricalObsGramian_obsGramian
    hA.hasSummableObsGramian d i j

/-- Generalized T-BPOD Hankel tensor
`\mathscr{H} = \mathscr{Y}^\top \circledast \mathscr{X} \in
R^{l(L+1) \times m(T+1) \times s}`. -/
def tbpodHankelTensor {n m l s : ℕ} {R : Type*} [Semiring R]
    (sys : TPDS n m l s R) (T L : ℕ) : Tensor3 (l * (L + 1)) (m * (T + 1)) s R :=
  hankelFromFactors (inputSnapshotTensor sys.A sys.B T) (outputSnapshotTensor sys L)

theorem tbpodHankelTensor_def {n m l s : ℕ} {R : Type*} [Semiring R]
    (sys : TPDS n m l s R) (T L : ℕ) :
    tbpodHankelTensor sys T L =
      hankelFromFactors (inputSnapshotTensor sys.A sys.B T) (outputSnapshotTensor sys L) := by rfl

@[simp, grind =] theorem tbpodHankelTensor_apply {n m l s : ℕ} {R : Type*} [Semiring R]
    (sys : TPDS n m l s R) (T L : ℕ) (d : Fin s)
    (r : Fin (l * (L + 1))) (c : Fin (m * (T + 1))) :
    tbpodHankelTensor sys T L d r c =
      tProd (tTranspose (outputSnapshotTensor sys L))
        (inputSnapshotTensor sys.A sys.B T) d r c := by
  rw [tbpodHankelTensor_def, hankelFromFactors_apply]

theorem realFourierBlock_tbpodHankelTensor {n m l s : ℕ}
    (sys : TPDS n m l s ℝ) (T L : ℕ) (k : Fin s) :
    realFourierBlock (tbpodHankelTensor sys T L) k =
      (realFourierBlock (outputSnapshotTensor sys L) k)ᴴ *
        realFourierBlock (inputSnapshotTensor sys.A sys.B T) k := by
  rw [tbpodHankelTensor_def, realFourierBlock_hankelFromFactors]

/-- Each block entry `(i, t₁), (j, t₂)` of the T-BPOD Hankel tensor equals the `(i, j)` entry of
the Markov parameter `\mathscr{C} \circledast \mathscr{A}^{t_1 + t_2} \circledast \mathscr{B}`. -/
theorem tbpodHankelTensor_apply_finProdFinEquiv {n m l s : ℕ} {R : Type*} [CommSemiring R]
    (sys : TPDS n m l s R) (T L : ℕ) (d : Fin s)
    (i : Fin l) (t₁ : Fin (L + 1)) (j : Fin m) (t₂ : Fin (T + 1)) :
    tbpodHankelTensor sys T L d (finProdFinEquiv (i, t₁)) (finProdFinEquiv (j, t₂)) =
      tProd (tProd sys.C (tPow sys.A ((t₁ : ℕ) + (t₂ : ℕ)))) sys.B d i j := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · exact d.elim0
  · have : NeZero s := ⟨hs.ne'⟩
    rw [← bcirc_col_zero (tbpodHankelTensor sys T L), tbpodHankelTensor_def, hankelFromFactors_def,
      bcirc_tProd, bcirc_tTranspose, Matrix.mul_apply, Fintype.sum_prod_type]
    have hsum :
        (∑ k : Fin s, ∑ a : Fin n,
          (bcirc (outputSnapshotTensor sys L))ᵀ (d, finProdFinEquiv (i, t₁)) (k, a) *
            bcirc (inputSnapshotTensor sys.A sys.B T) (k, a) (0, finProdFinEquiv (j, t₂))) =
          ((bcirc sys.C * (bcirc sys.A) ^ (t₁ : ℕ)) *
            ((bcirc sys.A) ^ (t₂ : ℕ) * bcirc sys.B)) (d, i) (0, j) := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
      have hY :
          (bcirc (outputSnapshotTensor sys L))ᵀ (d, finProdFinEquiv (i, t₁)) (k, a) =
            (bcirc sys.C * (bcirc sys.A) ^ (t₁ : ℕ)) (d, i) (k, a) := by
        simp only [Matrix.transpose_apply, bcirc_apply, outputSnapshotTensor_apply,
          inputSnapshotTensor_apply_finProdFinEquiv, channelInputSnapshot_apply,
          tProd_tensor3Col, tensor3Col_apply]
        rw [← bcirc_col_zero (tProd (tPow (tTranspose sys.A) (t₁ : ℕ)) (tTranspose sys.C))
          (k - d) a i]
        have hshift :
            bcirc (tProd (tPow (tTranspose sys.A) (t₁ : ℕ)) (tTranspose sys.C)) (k - d, a)
                (0, i) =
              bcirc (tProd (tPow (tTranspose sys.A) (t₁ : ℕ)) (tTranspose sys.C)) (k, a)
                (d, i) := by
          simp [bcirc_apply]
        rw [hshift, bcirc_tProd, bcirc_tPow, bcirc_tTranspose, bcirc_tTranspose,
          ← Matrix.transpose_pow, ← Matrix.transpose_mul, Matrix.transpose_apply]
      have hX :
          bcirc (inputSnapshotTensor sys.A sys.B T) (k, a) (0, finProdFinEquiv (j, t₂)) =
            ((bcirc sys.A) ^ (t₂ : ℕ) * bcirc sys.B) (k, a) (0, j) := by
        simp only [bcirc_apply, sub_zero, inputSnapshotTensor_apply_finProdFinEquiv,
          channelInputSnapshot_apply, tProd_tensor3Col, tensor3Col_apply]
        rw [← bcirc_col_zero (tProd (tPow sys.A (t₂ : ℕ)) sys.B) k a j, bcirc_tProd, bcirc_tPow]
      rw [hY, hX]
    rw [hsum, Matrix.mul_assoc, ← Matrix.mul_assoc ((bcirc sys.A) ^ (t₁ : ℕ)), ← pow_add,
      ← Matrix.mul_assoc, ← bcirc_tPow, ← bcirc_tProd, ← bcirc_tProd, bcirc_col_zero]

/-- Right T-BPOD balancing transformation tensor
`\mathscr{P} = \mathscr{X} \circledast \mathscr{V} \circledast \mathscr{S}^{-1/2}
\in \mathbb{R}^{n \times r \times s}`. -/
noncomputable def tbpodTransformP {n m l r s : ℕ}
    (sys : TPDS n m l s ℝ) (T : ℕ)
    (V : Tensor3 (m * (T + 1)) r s ℝ) (S : Tensor3 r r s ℝ) : Tensor3 n r s ℝ :=
  tbtTransformP (inputSnapshotTensor sys.A sys.B T) V S

theorem tbpodTransformP_def {n m l r s : ℕ} (sys : TPDS n m l s ℝ) (T : ℕ)
    (V : Tensor3 (m * (T + 1)) r s ℝ) (S : Tensor3 r r s ℝ) :
    tbpodTransformP sys T V S = tbtTransformP (inputSnapshotTensor sys.A sys.B T) V S := by rfl

@[simp, grind =] theorem tbpodTransformP_apply {n m l r s : ℕ} (sys : TPDS n m l s ℝ) (T : ℕ)
    (V : Tensor3 (m * (T + 1)) r s ℝ) (S : Tensor3 r r s ℝ)
    (d : Fin s) (i : Fin n) (j : Fin r) :
    tbpodTransformP sys T V S d i j =
      tbtTransformP (inputSnapshotTensor sys.A sys.B T) V S d i j := by rfl

/-- Left T-BPOD balancing transformation tensor
`\mathscr{Q} = \mathscr{Y} \circledast \mathscr{U} \circledast \mathscr{S}^{-1/2}
\in \mathbb{R}^{n \times r \times s}`. -/
noncomputable def tbpodTransformQ {n m l r s : ℕ}
    (sys : TPDS n m l s ℝ) (L : ℕ)
    (U : Tensor3 (l * (L + 1)) r s ℝ) (S : Tensor3 r r s ℝ) : Tensor3 n r s ℝ :=
  tbtTransformQ (outputSnapshotTensor sys L) U S

theorem tbpodTransformQ_def {n m l r s : ℕ} (sys : TPDS n m l s ℝ) (L : ℕ)
    (U : Tensor3 (l * (L + 1)) r s ℝ) (S : Tensor3 r r s ℝ) :
    tbpodTransformQ sys L U S = tbtTransformQ (outputSnapshotTensor sys L) U S := by rfl

@[simp, grind =] theorem tbpodTransformQ_apply {n m l r s : ℕ} (sys : TPDS n m l s ℝ) (L : ℕ)
    (U : Tensor3 (l * (L + 1)) r s ℝ) (S : Tensor3 r r s ℝ)
    (d : Fin s) (i : Fin n) (j : Fin r) :
    tbpodTransformQ sys L U S d i j =
      tbtTransformQ (outputSnapshotTensor sys L) U S d i j := by rfl

/-- Reduced input-output TPDS produced by T-BPOD Petrov–Galerkin projection from empirical
snapshots: `(\mathscr{Q}^\top \circledast \mathscr{A} \circledast \mathscr{P},
\mathscr{Q}^\top \circledast \mathscr{B}, \mathscr{C} \circledast \mathscr{P})`. -/
noncomputable def tbpodReduce {n m l r s : ℕ}
    (sys : TPDS n m l s ℝ) (T L : ℕ)
    (U : Tensor3 (l * (L + 1)) r s ℝ) (S : Tensor3 r r s ℝ)
    (V : Tensor3 (m * (T + 1)) r s ℝ) : TPDS r m l s ℝ :=
  tbtReduce sys (tbpodTransformP sys T V S) (tbpodTransformQ sys L U S)

theorem tbpodReduce_def {n m l r s : ℕ} (sys : TPDS n m l s ℝ) (T L : ℕ)
    (U : Tensor3 (l * (L + 1)) r s ℝ) (S : Tensor3 r r s ℝ)
    (V : Tensor3 (m * (T + 1)) r s ℝ) :
    tbpodReduce sys T L U S V =
      tbtReduce sys (tbpodTransformP sys T V S) (tbpodTransformQ sys L U S) := by rfl

@[simp, grind =] theorem tbpodReduce_A {n m l r s : ℕ} (sys : TPDS n m l s ℝ) (T L : ℕ)
    (U : Tensor3 (l * (L + 1)) r s ℝ) (S : Tensor3 r r s ℝ)
    (V : Tensor3 (m * (T + 1)) r s ℝ) :
    (tbpodReduce sys T L U S V).A =
      tProd (tProd (tTranspose (tbpodTransformQ sys L U S)) sys.A)
        (tbpodTransformP sys T V S) := by
  rw [tbpodReduce_def, tbtReduce_A]

@[simp, grind =] theorem tbpodReduce_B {n m l r s : ℕ} (sys : TPDS n m l s ℝ) (T L : ℕ)
    (U : Tensor3 (l * (L + 1)) r s ℝ) (S : Tensor3 r r s ℝ)
    (V : Tensor3 (m * (T + 1)) r s ℝ) :
    (tbpodReduce sys T L U S V).B =
      tProd (tTranspose (tbpodTransformQ sys L U S)) sys.B := by
  rw [tbpodReduce_def, tbtReduce_B]

@[simp, grind =] theorem tbpodReduce_C {n m l r s : ℕ} (sys : TPDS n m l s ℝ) (T L : ℕ)
    (U : Tensor3 (l * (L + 1)) r s ℝ) (S : Tensor3 r r s ℝ)
    (V : Tensor3 (m * (T + 1)) r s ℝ) :
    (tbpodReduce sys T L U S V).C = tProd sys.C (tbpodTransformP sys T V S) := by
  rw [tbpodReduce_def, tbtReduce_C]

theorem realFourierBlock_tbpodReduce_A {n m l r s : ℕ} (sys : TPDS n m l s ℝ) (T L : ℕ)
    (U : Tensor3 (l * (L + 1)) r s ℝ) (S : Tensor3 r r s ℝ)
    (V : Tensor3 (m * (T + 1)) r s ℝ) (k : Fin s) :
    realFourierBlock (tbpodReduce sys T L U S V).A k =
      (realFourierBlock (tbpodTransformQ sys L U S) k)ᴴ * realFourierBlock sys.A k *
        realFourierBlock (tbpodTransformP sys T V S) k := by
  rw [tbpodReduce_def, realFourierBlock_tbtReduce_A]

theorem realFourierBlock_tbpodReduce_B {n m l r s : ℕ} (sys : TPDS n m l s ℝ) (T L : ℕ)
    (U : Tensor3 (l * (L + 1)) r s ℝ) (S : Tensor3 r r s ℝ)
    (V : Tensor3 (m * (T + 1)) r s ℝ) (k : Fin s) :
    realFourierBlock (tbpodReduce sys T L U S V).B k =
      (realFourierBlock (tbpodTransformQ sys L U S) k)ᴴ * realFourierBlock sys.B k := by
  rw [tbpodReduce_def, realFourierBlock_tbtReduce_B]

theorem realFourierBlock_tbpodReduce_C {n m l r s : ℕ} (sys : TPDS n m l s ℝ) (T L : ℕ)
    (U : Tensor3 (l * (L + 1)) r s ℝ) (S : Tensor3 r r s ℝ)
    (V : Tensor3 (m * (T + 1)) r s ℝ) (k : Fin s) :
    realFourierBlock (tbpodReduce sys T L U S V).C k =
      realFourierBlock sys.C k * realFourierBlock (tbpodTransformP sys T V S) k := by
  rw [tbpodReduce_def, realFourierBlock_tbtReduce_C]

/-- **Biorthogonality of T-BPOD transformation tensors**: for a truncated T-SVD
`\mathscr{H} = \mathscr{Y}^\top \circledast \mathscr{X} = \mathscr{U} \circledast \mathscr{S}
\circledast \mathscr{V}^\top` with strictly positive Fourier-domain diagonal singular values,
`\mathscr{Q}^\top \circledast \mathscr{P} = \mathscr{I}_r`. -/
theorem tTranspose_tbpodTransformQ_tProd_tbpodTransformP {n m l r s : ℕ} [NeZero s]
    {sys : TPDS n m l s ℝ} {T L : ℕ}
    {U : Tensor3 (l * (L + 1)) r s ℝ} {S : Tensor3 r r s ℝ}
    {V : Tensor3 (m * (T + 1)) r s ℝ}
    (hTSVD : IsTruncatedTSVD (tbpodHankelTensor sys T L) U S V)
    (hS_re : ∀ (k : Fin s) (i : Fin r), (realFourierBlock S k i i).im = 0)
    (hS_pos : ∀ (k : Fin s) (i : Fin r), 0 < (realFourierBlock S k i i).re) :
    tProd (tTranspose (tbpodTransformQ sys L U S)) (tbpodTransformP sys T V S) = tId r s := by
  rw [tbpodTransformQ_def, tbpodTransformP_def]
  exact tTranspose_tbtTransformQ_tProd_tbtTransformP (by simpa [tbpodHankelTensor_def] using hTSVD)
    hS_re hS_pos

/-- Balancing of the empirical controllability Gramian under T-BPOD:
`\mathscr{Q}^\top \circledast \mathscr{W}^{\text{c}}_{\text{emp}} \circledast \mathscr{Q} =
\mathscr{S}`. -/
theorem balanced_empiricalCtrlGramian_eq_S {n m l r s : ℕ} [NeZero s]
    {sys : TPDS n m l s ℝ} {T L : ℕ}
    {U : Tensor3 (l * (L + 1)) r s ℝ} {S : Tensor3 r r s ℝ}
    {V : Tensor3 (m * (T + 1)) r s ℝ}
    (hTSVD : IsTruncatedTSVD (tbpodHankelTensor sys T L) U S V)
    (hS_re : ∀ (k : Fin s) (i : Fin r), (realFourierBlock S k i i).im = 0)
    (hS_pos : ∀ (k : Fin s) (i : Fin r), 0 < (realFourierBlock S k i i).re) :
    tProd (tProd (tTranspose (tbpodTransformQ sys L U S)) (empiricalCtrlGramian sys T))
      (tbpodTransformQ sys L U S) = S := by
  rw [tbpodTransformQ_def]
  exact balanced_ctrlGramian_eq_S (empiricalCtrlGramian_def sys T)
    (by simpa [tbpodHankelTensor_def] using hTSVD) hS_re hS_pos

/-- Balancing of the empirical observability Gramian under T-BPOD:
`\mathscr{P}^\top \circledast \mathscr{W}^{\text{o}}_{\text{emp}} \circledast \mathscr{P} =
\mathscr{S}`. -/
theorem balanced_empiricalObsGramian_eq_S {n m l r s : ℕ} [NeZero s]
    {sys : TPDS n m l s ℝ} {T L : ℕ}
    {U : Tensor3 (l * (L + 1)) r s ℝ} {S : Tensor3 r r s ℝ}
    {V : Tensor3 (m * (T + 1)) r s ℝ}
    (hTSVD : IsTruncatedTSVD (tbpodHankelTensor sys T L) U S V)
    (hS_re : ∀ (k : Fin s) (i : Fin r), (realFourierBlock S k i i).im = 0)
    (hS_pos : ∀ (k : Fin s) (i : Fin r), 0 < (realFourierBlock S k i i).re) :
    tProd (tProd (tTranspose (tbpodTransformP sys T V S)) (empiricalObsGramian sys L))
      (tbpodTransformP sys T V S) = S := by
  rw [tbpodTransformP_def]
  exact balanced_obsGramian_eq_S (empiricalObsGramian_def sys L)
    (by simpa [tbpodHankelTensor_def] using hTSVD) hS_re hS_pos

/-- Non-vacuity witness for T-BPOD: a non-degenerate two-slice real TPDS with state dimension `2`,
reduced order `1`, and positive Hankel singular values satisfying biorthogonality and both balanced
empirical Gramian identities simultaneously. -/
theorem exists_tbpod_balanced_empiricalGramians :
    ∃ (sys : TPDS 2 1 1 2 ℝ) (U S V : Tensor3 1 1 2 ℝ),
      IsTruncatedTSVD (tbpodHankelTensor sys 0 0) U S V ∧
        (∀ (k : Fin 2) (i : Fin 1), (realFourierBlock S k i i).im = 0) ∧
        (∀ (k : Fin 2) (i : Fin 1), 0 < (realFourierBlock S k i i).re) ∧
        tProd (tTranspose (tbpodTransformQ sys 0 U S)) (tbpodTransformP sys 0 V S) = tId 1 2 ∧
        tProd (tProd (tTranspose (tbpodTransformQ sys 0 U S)) (empiricalCtrlGramian sys 0))
          (tbpodTransformQ sys 0 U S) = S ∧
        tProd (tProd (tTranspose (tbpodTransformP sys 0 V S)) (empiricalObsGramian sys 0))
          (tbpodTransformP sys 0 V S) = S := by
  let sys : TPDS 2 1 1 2 ℝ :=
    { A := fun d ↦ if d = 0 then (1 / 2 : ℝ) • 1 else (1 / 4 : ℝ) • 1
      B := fun d ↦ if d = 0 then Matrix.of ![![1], ![0]] else 0
      C := fun d ↦ if d = 0 then Matrix.of ![![2, 0]] else 0 }
  let S : Tensor3 1 1 2 ℝ := (2 : ℝ) • tId 1 2
  have hH : tbpodHankelTensor sys 0 0 = S := by
    ext d i j
    have hi : i = finProdFinEquiv ((0 : Fin 1), (0 : Fin 1)) := Fin.ext (by simp)
    have hj : j = finProdFinEquiv ((0 : Fin 1), (0 : Fin 1)) := Fin.ext (by simp)
    rw [hi, hj, tbpodHankelTensor_apply_finProdFinEquiv]
    simp only [Fin.coe_ofNat_eq_mod, Nat.zero_mod, add_zero, tPow_zero, tProd_tId]
    have hd : ∀ x : Fin 2, (-x) = x := fun x ↦ by fin_cases x <;> rfl
    fin_cases d <;> simp [sys, S, tProd_frontalSlice, Fin.sum_univ_two, tId_def, hd]
  have hU : HasTOrthogonalCols (tId 1 2 : Tensor3 1 1 2 ℝ) := isTOrthogonal_tId.hasTOrthogonalCols
  have hTSVD : IsTruncatedTSVD (tbpodHankelTensor sys 0 0) (tId 1 2) S (tId 1 2) := by
    refine ⟨hU, hU, fun k i j hij ↦ (hij (Subsingleton.elim i j)).elim, ?_⟩
    rw [hH, tId_tProd, tTranspose_tId, tProd_tId]
  have hS_re : ∀ (k : Fin 2) (i : Fin 1), (realFourierBlock S k i i).im = 0 := fun k i ↦ by
    fin_cases i; fin_cases k <;> simp [S, realFourierBlock_def, fourierBlock_apply, tId_def]
  have hS_pos : ∀ (k : Fin 2) (i : Fin 1), 0 < (realFourierBlock S k i i).re := fun k i ↦ by
    fin_cases i; fin_cases k <;>
      simp [S, realFourierBlock_def, fourierBlock_apply, Fin.sum_univ_two, tId_def]
  exact ⟨sys, tId 1 2, S, tId 1 2, hTSVD, hS_re, hS_pos,
    tTranspose_tbpodTransformQ_tProd_tbpodTransformP hTSVD hS_re hS_pos,
    balanced_empiricalCtrlGramian_eq_S hTSVD hS_re hS_pos,
    balanced_empiricalObsGramian_eq_S hTSVD hS_re hS_pos⟩

/-! ### 4. Parameter count and computational complexity comparisons (Remarks 3–4) -/

/-- Reduced state order `r = \min(l(L+1) - k, m(T+1) - k)` in T-BPOD after truncating `k`
singular tuples of `\mathscr{H} \in \mathbb{R}^{l(L+1) \times m(T+1) \times s}`. -/
@[expose] def tbpodReducedOrder (l m L T k : ℕ) : ℕ :=
  min (l * (L + 1) - k) (m * (T + 1) - k)

theorem tbpodReducedOrder_def (l m L T k : ℕ) :
    tbpodReducedOrder l m L T k = min (l * (L + 1) - k) (m * (T + 1) - k) := by rfl

@[simp, grind =] theorem tbpodReducedOrder_apply (l m L T k : ℕ) :
    tbpodReducedOrder l m L T k = min (l * (L + 1) - k) (m * (T + 1) - k) := by rfl

/-- Reduced state order `\hat{r} = \min(l(L+1)s - k, m(T+1)s - k)` in standard BPOD on the
unfolded LTI system after truncating `k` singular values. -/
@[expose] def bpodUnfoldedReducedOrder (l m L T s k : ℕ) : ℕ :=
  min (l * (L + 1) * s - k) (m * (T + 1) * s - k)

theorem bpodUnfoldedReducedOrder_def (l m L T s k : ℕ) :
    bpodUnfoldedReducedOrder l m L T s k = min (l * (L + 1) * s - k) (m * (T + 1) * s - k) := by rfl

@[simp, grind =] theorem bpodUnfoldedReducedOrder_apply (l m L T s k : ℕ) :
    bpodUnfoldedReducedOrder l m L T s k = min (l * (L + 1) * s - k) (m * (T + 1) * s - k) := by rfl

theorem tbpodReducedOrder_pos_iff (l m L T k : ℕ) :
    0 < tbpodReducedOrder l m L T k ↔ k < min (l * (L + 1)) (m * (T + 1)) := by
  simp only [tbpodReducedOrder_def, lt_min_iff, Nat.sub_pos_iff_lt]

theorem tbpodReducedOrder_mul_le_bpodUnfoldedReducedOrder (l m L T k : ℕ) {s : ℕ}
    (hs : 1 ≤ s) :
    tbpodReducedOrder l m L T k * s ≤ bpodUnfoldedReducedOrder l m L T s k := by
  simp only [tbpodReducedOrder_def, bpodUnfoldedReducedOrder_def, le_min_iff]
  have hsub : ∀ a : ℕ, (a - k) * s ≤ a * s - k := fun a ↦ by
    rw [Nat.sub_mul]
    exact Nat.sub_le_sub_left (Nat.le_mul_of_pos_right k (by omega)) (a * s)
  exact ⟨(Nat.mul_le_mul_right s (min_le_left _ _)).trans (hsub (l * (L + 1))),
    (Nat.mul_le_mul_right s (min_le_right _ _)).trans (hsub (m * (T + 1)))⟩

/-- Truncating `k` singular tuples in T-BPOD uses at most as many scalar parameters as the
unscaled-input-output unfolded parameter expression `\hat{r}^2 + \hat{r}m + \hat{r}l`. -/
theorem tbpodParamCount_le_printedUnfoldedParamCount {l m L T k s : ℕ} (hs : 1 ≤ s) :
    tpdsParamCount (tbpodReducedOrder l m L T k) m l s ≤
      linearSystemParamCount (bpodUnfoldedReducedOrder l m L T s k) m l := by
  set r := tbpodReducedOrder l m L T k
  set rHat := bpodUnfoldedReducedOrder l m L T s k
  have hrs : r * s ≤ rHat := tbpodReducedOrder_mul_le_bpodUnfoldedReducedOrder l m L T k hs
  have hr_le : r ≤ r * s := Nat.le_mul_of_pos_right r (by omega)
  simp only [tpdsParamCount_def, linearSystemParamCount_def, sq]
  have h1 : r * r * s ≤ rHat * rHat :=
    Nat.mul_assoc r r s ▸ Nat.mul_le_mul (hr_le.trans hrs) hrs
  have h2 : r * m * s ≤ rHat * m := (by ring : r * m * s = (r * s) * m) ▸ Nat.mul_le_mul_right m hrs
  have h3 : r * l * s ≤ rHat * l := (by ring : r * l * s = (r * s) * l) ▸ Nat.mul_le_mul_right l hrs
  omega

/-- Strict parameter reduction against `\hat{r}^2 + \hat{r}m + \hat{r}l` whenever `s ≥ 2` and
`0 < tbpodReducedOrder l m L T k`. -/
theorem tbpodParamCount_lt_printedUnfoldedParamCount {l m L T k s : ℕ} (hs : 2 ≤ s)
    (hr : 0 < tbpodReducedOrder l m L T k) :
    tpdsParamCount (tbpodReducedOrder l m L T k) m l s <
      linearSystemParamCount (bpodUnfoldedReducedOrder l m L T s k) m l := by
  set r := tbpodReducedOrder l m L T k
  set rHat := bpodUnfoldedReducedOrder l m L T s k
  have hrs : r * s ≤ rHat := tbpodReducedOrder_mul_le_bpodUnfoldedReducedOrder l m L T k (by omega)
  have hr_lt : r < r * s := by nlinarith
  simp only [tpdsParamCount_def, linearSystemParamCount_def, sq]
  have h1 : r * r * s < rHat * rHat := by
    calc r * r * s = r * (r * s) := Nat.mul_assoc _ _ _
      _ < (r * s) * (r * s) := Nat.mul_lt_mul_of_pos_right hr_lt (by nlinarith)
      _ ≤ rHat * rHat := Nat.mul_le_mul hrs hrs
  have h2 : r * m * s ≤ rHat * m := (by ring : r * m * s = (r * s) * m) ▸ Nat.mul_le_mul_right m hrs
  have h3 : r * l * s ≤ rHat * l := (by ring : r * l * s = (r * s) * l) ▸ Nat.mul_le_mul_right l hrs
  omega

/-- Truncating `k` singular tuples in T-BPOD uses at most as many scalar parameters as truncating
`k` singular values in standard BPOD on the unfolded LTI system of dimensions `(m * s, l * s)`. -/
theorem tbpodParamCount_le_linearSystemParamCount {l m L T k s : ℕ} (hs : 1 ≤ s) :
    tpdsParamCount (tbpodReducedOrder l m L T k) m l s ≤
      linearSystemParamCount (bpodUnfoldedReducedOrder l m L T s k) (m * s) (l * s) := by
  refine (tbpodParamCount_le_printedUnfoldedParamCount hs).trans ?_
  simp only [linearSystemParamCount_def]
  have hm := Nat.mul_le_mul_left (bpodUnfoldedReducedOrder l m L T s k)
    (Nat.le_mul_of_pos_right m hs)
  have hl := Nat.mul_le_mul_left (bpodUnfoldedReducedOrder l m L T s k)
    (Nat.le_mul_of_pos_right l hs)
  omega

/-- Strict parameter reduction whenever `s ≥ 2` and the T-BPOD reduced order is positive
(`0 < tbpodReducedOrder l m L T k`). -/
theorem tbpodParamCount_lt_linearSystemParamCount {l m L T k s : ℕ} (hs : 2 ≤ s)
    (hr : 0 < tbpodReducedOrder l m L T k) :
    tpdsParamCount (tbpodReducedOrder l m L T k) m l s <
      linearSystemParamCount (bpodUnfoldedReducedOrder l m L T s k) (m * s) (l * s) := by
  refine lt_of_lt_of_le (tbpodParamCount_lt_printedUnfoldedParamCount hs hr) ?_
  simp only [linearSystemParamCount_def]
  have hm := Nat.mul_le_mul_left (bpodUnfoldedReducedOrder l m L T s k)
    (Nat.le_mul_of_pos_right m (by omega : 0 < s))
  have hl := Nat.mul_le_mul_left (bpodUnfoldedReducedOrder l m L T s k)
    (Nat.le_mul_of_pos_right l (by omega : 0 < s))
  omega

/-- Dimension obstruction: when `s > 0` does not divide `k`, the unfolded BPOD reduced state
dimension `\hat{r}` cannot factor as `Fin s × Fin r` for any TPDS state order `r`. -/
theorem tbpod_not_exists_state_equiv_of_not_dvd {l m L T k s : ℕ} (hs : 0 < s)
    (hk : k ≤ min (l * (L + 1)) (m * (T + 1)) * s) (hndvd : ¬ s ∣ k) :
    ¬ ∃ (r : ℕ), Nonempty (Fin (bpodUnfoldedReducedOrder l m L T s k) ≃ Fin s × Fin r) := by
  have hmin :
      bpodUnfoldedReducedOrder l m L T s k = min (l * (L + 1)) (m * (T + 1)) * s - k := by
    rw [bpodUnfoldedReducedOrder_def]
    rcases le_total (l * (L + 1)) (m * (T + 1)) with h | h
    · rw [min_eq_left h, min_eq_left (Nat.sub_le_sub_right (Nat.mul_le_mul_right s h) k)]
    · rw [min_eq_right h, min_eq_right (Nat.sub_le_sub_right (Nat.mul_le_mul_right s h) k)]
  rw [hmin]
  exact not_exists_state_equiv_of_not_dvd hs hk hndvd

/-- Leading operation count of T-BPOD:
`(nlL + m^2 T^2 + m T l) s \log s + n m T l L s + m^2 T^2 l L s + n^2 m T s + n m^2 T^2 s`. -/
@[expose] noncomputable def tbpodComplexity (n m l T L s : ℕ) : ℝ :=
  ((n * l * L + m ^ 2 * T ^ 2 + m * T * l : ℕ) : ℝ) * (s : ℝ) * Real.log s +
    ((n * m * T * l * L * s + m ^ 2 * T ^ 2 * l * L * s + n ^ 2 * m * T * s +
      n * m ^ 2 * T ^ 2 * s : ℕ) : ℝ)

theorem tbpodComplexity_def (n m l T L s : ℕ) :
    tbpodComplexity n m l T L s =
      ((n * l * L + m ^ 2 * T ^ 2 + m * T * l : ℕ) : ℝ) * (s : ℝ) * Real.log s +
        ((n * m * T * l * L * s + m ^ 2 * T ^ 2 * l * L * s + n ^ 2 * m * T * s +
          n * m ^ 2 * T ^ 2 * s : ℕ) : ℝ) := by rfl

@[simp, grind =] theorem tbpodComplexity_apply (n m l T L s : ℕ) :
    tbpodComplexity n m l T L s =
      ((n * l * L + m ^ 2 * T ^ 2 + m * T * l : ℕ) : ℝ) * (s : ℝ) * Real.log s +
        ((n * m * T * l * L * s + m ^ 2 * T ^ 2 * l * L * s + n ^ 2 * m * T * s +
          n * m ^ 2 * T ^ 2 * s : ℕ) : ℝ) := by rfl

/-- Leading operation count of standard BPOD on the unfolded LTI system:
`n m T l L s^3 + m^2 T^2 l L s^3 + n^2 m T s^3 + n m^2 T s^3`. -/
@[expose] noncomputable def bpodUnfoldedComplexity (n m l T L s : ℕ) : ℝ :=
  ((n * m * T * l * L * s ^ 3 + m ^ 2 * T ^ 2 * l * L * s ^ 3 + n ^ 2 * m * T * s ^ 3 +
    n * m ^ 2 * T * s ^ 3 : ℕ) : ℝ)

theorem bpodUnfoldedComplexity_def (n m l T L s : ℕ) :
    bpodUnfoldedComplexity n m l T L s =
      ((n * m * T * l * L * s ^ 3 + m ^ 2 * T ^ 2 * l * L * s ^ 3 + n ^ 2 * m * T * s ^ 3 +
        n * m ^ 2 * T * s ^ 3 : ℕ) : ℝ) := by rfl

@[simp, grind =] theorem bpodUnfoldedComplexity_apply (n m l T L s : ℕ) :
    bpodUnfoldedComplexity n m l T L s =
      ((n * m * T * l * L * s ^ 3 + m ^ 2 * T ^ 2 * l * L * s ^ 3 + n ^ 2 * m * T * s ^ 3 +
        n * m ^ 2 * T * s ^ 3 : ℕ) : ℝ) := by rfl

/-- Explicit complexity domination: for `1 \le n, m, l, T, L, s` and `T \le s^2`, T-BPOD
complexity is bounded by `3 * bpodUnfoldedComplexity n m l T L s`. -/
theorem tbpodComplexity_le_three_mul_bpodUnfoldedComplexity {n m l T L s : ℕ}
    (hn : 1 ≤ n) (hm : 1 ≤ m) (hl : 1 ≤ l) (hT : 1 ≤ T) (hL : 1 ≤ L)
    (hs : 1 ≤ s) (hTs : T ≤ s ^ 2) :
    tbpodComplexity n m l T L s ≤ 3 * bpodUnfoldedComplexity n m l T L s := by
  have hlog : Real.log s ≤ s := Real.log_le_self (Nat.cast_nonneg s)
  have hs23 : s * s ≤ s ^ 3 := by
    calc s * s = s ^ 2 * 1 := by ring
      _ ≤ s ^ 2 * s := Nat.mul_le_mul_left _ hs
      _ = s ^ 3 := by ring
  have hs13 : s ≤ s ^ 3 := (Nat.le_mul_of_pos_left s hs).trans hs23
  have h1 : n * l * L * s * s ≤ n * m * T * l * L * s ^ 3 := by
    calc n * l * L * s * s = (n * l * L * 1) * (s * s) := by ring
      _ ≤ (n * l * L * (m * T)) * s ^ 3 :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.mul_pos hm hT)) hs23
      _ = n * m * T * l * L * s ^ 3 := by ring
  have h2 : m ^ 2 * T ^ 2 * s * s ≤ m ^ 2 * T ^ 2 * l * L * s ^ 3 := by
    calc m ^ 2 * T ^ 2 * s * s = (m ^ 2 * T ^ 2 * 1) * (s * s) := by ring
      _ ≤ (m ^ 2 * T ^ 2 * (l * L)) * s ^ 3 :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.mul_pos hl hL)) hs23
      _ = m ^ 2 * T ^ 2 * l * L * s ^ 3 := by ring
  have h3 : m * T * l * s * s ≤ n * m * T * l * L * s ^ 3 := by
    calc m * T * l * s * s = (m * T * l * 1) * (s * s) := by ring
      _ ≤ (m * T * l * (n * L)) * s ^ 3 :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.mul_pos hn hL)) hs23
      _ = n * m * T * l * L * s ^ 3 := by ring
  have hnat_log :
      (n * l * L + m ^ 2 * T ^ 2 + m * T * l) * s * s ≤
        2 * (n * m * T * l * L * s ^ 3 + m ^ 2 * T ^ 2 * l * L * s ^ 3 +
          n ^ 2 * m * T * s ^ 3 + n * m ^ 2 * T * s ^ 3) := by
    have hlin : (n * l * L + m ^ 2 * T ^ 2 + m * T * l) * s * s =
        n * l * L * s * s + m ^ 2 * T ^ 2 * s * s + m * T * l * s * s := by ring
    omega
  have hp4 : n * m ^ 2 * T ^ 2 * s ≤ n * m ^ 2 * T * s ^ 3 := by
    calc n * m ^ 2 * T ^ 2 * s = (n * m ^ 2 * T) * (T * s) := by ring
      _ ≤ (n * m ^ 2 * T) * (s ^ 2 * s) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right s hTs)
      _ = n * m ^ 2 * T * s ^ 3 := by ring
  have hnat_poly :
      n * m * T * l * L * s + m ^ 2 * T ^ 2 * l * L * s + n ^ 2 * m * T * s +
          n * m ^ 2 * T ^ 2 * s ≤
        n * m * T * l * L * s ^ 3 + m ^ 2 * T ^ 2 * l * L * s ^ 3 + n ^ 2 * m * T * s ^ 3 +
          n * m ^ 2 * T * s ^ 3 := by
    have hp1 := Nat.mul_le_mul_left (n * m * T * l * L) hs13
    have hp2 := Nat.mul_le_mul_left (m ^ 2 * T ^ 2 * l * L) hs13
    have hp3 := Nat.mul_le_mul_left (n ^ 2 * m * T) hs13
    omega
  have hterm1 :
      ((n * l * L + m ^ 2 * T ^ 2 + m * T * l : ℕ) : ℝ) * (s : ℝ) * Real.log s ≤
        2 * bpodUnfoldedComplexity n m l T L s := by
    refine le_trans (b := ((n * l * L + m ^ 2 * T ^ 2 + m * T * l : ℕ) : ℝ) * s * s)
      (by gcongr) ?_
    rw [bpodUnfoldedComplexity_def]
    exact_mod_cast hnat_log
  have hterm2 :
      ((n * m * T * l * L * s + m ^ 2 * T ^ 2 * l * L * s + n ^ 2 * m * T * s +
          n * m ^ 2 * T ^ 2 * s : ℕ) : ℝ) ≤
        bpodUnfoldedComplexity n m l T L s := by
    rw [bpodUnfoldedComplexity_def]
    exact_mod_cast hnat_poly
  rw [tbpodComplexity_def]
  linarith

/-- Asymptotic complexity bound: for fixed `1 \le n, m, l, T, L`, T-BPOD complexity is
`O(bpodUnfoldedComplexity)` as `s → ∞`. -/
theorem tbpodComplexity_isBigO_bpodUnfoldedComplexity {n m l T L : ℕ}
    (hn : 1 ≤ n) (hm : 1 ≤ m) (hl : 1 ≤ l) (hT : 1 ≤ T) (hL : 1 ≤ L) :
    (fun s : ℕ ↦ tbpodComplexity n m l T L s) =O[Filter.atTop]
      (fun s : ℕ ↦ bpodUnfoldedComplexity n m l T L s) := by
  refine Asymptotics.IsBigO.of_bound 3 ?_
  filter_upwards [Filter.eventually_ge_atTop (max 1 T)] with s hs
  have hs1nat : 1 ≤ s := (le_max_left 1 T).trans hs
  have hTs2 : T ≤ s ^ 2 := ((le_max_right 1 T).trans hs).trans (by nlinarith)
  have hlog0 : 0 ≤ Real.log s := Real.log_nonneg (Nat.one_le_cast.mpr hs1nat)
  have ht0 : 0 ≤ tbpodComplexity n m l T L s := by rw [tbpodComplexity_def]; positivity
  have hb0 : 0 ≤ bpodUnfoldedComplexity n m l T L s := by
    rw [bpodUnfoldedComplexity_def]; positivity
  rw [Real.norm_of_nonneg ht0, Real.norm_of_nonneg hb0]
  exact tbpodComplexity_le_three_mul_bpodUnfoldedComplexity hn hm hl hT hL hs1nat hTs2

/-- Asymptotic complexity bound for snapshot counts `T + 1` and `L + 1`, holding for all
`T, L : ℕ` whenever `1 \le n, m, l`. -/
theorem tbpodComplexity_succ_isBigO_bpodUnfoldedComplexity_succ {n m l T L : ℕ}
    (hn : 1 ≤ n) (hm : 1 ≤ m) (hl : 1 ≤ l) :
    (fun s : ℕ ↦ tbpodComplexity n m l (T + 1) (L + 1) s) =O[Filter.atTop]
      (fun s : ℕ ↦ bpodUnfoldedComplexity n m l (T + 1) (L + 1) s) :=
  tbpodComplexity_isBigO_bpodUnfoldedComplexity hn hm hl (Nat.succ_pos T) (Nat.succ_pos L)

end Papers.arxiv_2504_14721
