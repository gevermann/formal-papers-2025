module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Filip Bělík, Jesse Chan, Akil Narayan,
   "Efficient and Robust Carathéodory-Steinitz Pruning of Positive Discrete Measures",
   arXiv:2510.14916 (v3), https://arxiv.org/abs/2510.14916v3. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_14916.GivensUpDowndate
public import Papers.arxiv_2510_14916.NNLSStability
public import Papers.arxiv_2510_14916.StreamingPruning

/-!
# Givens-QR Streaming Pruning (GSCSP) and Asymptotic Complexity

This module formalizes the Givens-QR accelerated streaming Carathéodory–Steinitz pruning
algorithm (`GSCSP`), its loop invariants and termination, exact behavioral equivalence with
`scspAlgorithm` for $k = 1$ under unique minimum-ratio selection (and Chebyshev systems), and
the Table 1 storage, Givens rotation count, and asymptotic complexity bounds across `CSP`, `SCSP`,
`GSCSP`, and `NNLS`, following Section 3.2, Table 1, and Supplementary Section 3 of
`arXiv:2510.14916` under standard Lean axioms.

## Source correspondence

* `contents.tex` (`arXiv:2510.14916`):
  - Section `\label{ssec:gscsp}` (`contents.tex:222-296`): `GSCSPState`, `gscspInit`,
    `gscspRepairZeroes`, `gscspStep`, `gscspAlgorithm`, `gscspAlgorithm_spec`,
    `gscspAlgorithm_eq_scspAlgorithm`.
  - Sections `\label{ssec:cs-pruning}`, and Table
    `\label{tab:asymptotics}` (`contents.tex:156-158, 220, 298-311`): `gscsp_storage_entries_le`,
    `gscspState_storage_entries_le`, `gscsp_givensRotations_exact_of_unique`,
    `gscsp_total_givens_rotations_le`, `csp_total_qr_work_le`, `scsp_total_qr_work_le`,
    `nnls_worst_case_outer_iters_le`; Section `\label{sec:stability}` (`contents.tex:386`).
* `supp_content.tex` (`arXiv:2510.14916`):
  - Section `\label{sec:gud}`, Algorithm `\label{alg:gud}` (`supp_content.tex:20-56`).
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2510_14916

/-! ### 1. GSCSP State, Dense Initialization, and Givens Repair Loop -/

section GSCSPDefinitions

/-- State of the Givens-QR accelerated streaming Carathéodory–Steinitz pruning algorithm
(`GSCSP`, `contents.tex:292-294`), maintaining the active row index tuple, dense QR factors
$(\mathbf{Q}, \mathbf{R})$, current weights, unvisited stream, and Givens rotation count. -/
structure GSCSPState (M N : ℕ) : Type where
  /-- Current active window dimension $\lvert S \rvert \leq N + k$. -/
  dim : ℕ
  /-- Ordered tuple of active row indices in `[M]`. -/
  activeIdx : Fin dim → Fin M
  /-- Orthogonal factor $\mathbf{Q} \in \mathrm{O}(\mathrm{dim})$ of the active QR factor. -/
  Q : Matrix (Fin dim) (Fin dim) ℝ
  /-- Upper-trapezoidal factor $\mathbf{R} \in \mathbb{R}^{\mathrm{dim} \times N}$. -/
  R : Matrix (Fin dim) (Fin N) ℝ
  /-- Current quadrature weight vector indexed by `[M]`. -/
  wCurr : Fin M → ℝ
  /-- Remaining unvisited stream of candidate row indices in `[M]`. -/
  stream : List (Fin M)
  /-- Cumulative number of planar Givens rotations applied so far. -/
  rotCount : ℕ

/-- Forgetful projection from `GSCSPState M N` to `SCSPState M`. -/
def GSCSPState.toSCSPState {M N : ℕ} (st : GSCSPState M N) : SCSPState M :=
  ⟨List.ofFn st.activeIdx, st.wCurr, st.stream⟩

/-- Definitional unfolding of `GSCSPState.toSCSPState`. -/
theorem toSCSPState_def {M N : ℕ} (st : GSCSPState M N) :
    st.toSCSPState = ⟨List.ofFn st.activeIdx, st.wCurr, st.stream⟩ := by rfl

/-- Active list of `st.toSCSPState`. -/
@[simp]
theorem toSCSPState_active {M N : ℕ} (st : GSCSPState M N) :
    st.toSCSPState.active = List.ofFn st.activeIdx := by rfl

/-- Weight vector of `st.toSCSPState`. -/
@[simp]
theorem toSCSPState_wCurr {M N : ℕ} (st : GSCSPState M N) :
    st.toSCSPState.wCurr = st.wCurr := by rfl

/-- Stream of `st.toSCSPState`. -/
@[simp]
theorem toSCSPState_stream {M N : ℕ} (st : GSCSPState M N) :
    st.toSCSPState.stream = st.stream := by rfl

/-- Initial state of `gscspAlgorithm` (`contents.tex:223, 292, 309`): selects the first
$\min(N+k, M)$ rows under `perm`, computes a single initial dense full QR factorization, and
places the remaining indices in `stream` with zero Givens rotations. -/
noncomputable def gscspInit {M N : ℕ} (V : Matrix (Fin M) (Fin N) ℝ) (k : ℕ)
    (perm : Equiv.Perm (Fin M)) (w : Fin M → ℝ) : GSCSPState M N :=
  let dim₀ := min (N + k) M
  let activeIdx₀ : Fin dim₀ → Fin M :=
    fun i ↦ perm ⟨i.1, lt_of_lt_of_le i.isLt (min_le_right _ _)⟩
  let hex := exists_isFullQRFactorization (V.submatrix activeIdx₀ id)
  ⟨dim₀, activeIdx₀, hex.choose, hex.choose_spec.choose, w, (List.ofFn perm).drop dim₀, 0⟩

/-- Initial active dimension of `gscspInit`. -/
@[simp]
theorem gscspInit_dim {M N : ℕ} (V : Matrix (Fin M) (Fin N) ℝ) (k : ℕ)
    (perm : Equiv.Perm (Fin M)) (w : Fin M → ℝ) :
    (gscspInit V k perm w).dim = min (N + k) M := by rfl

/-- Initial active index map of `gscspInit`. -/
theorem gscspInit_activeIdx {M N : ℕ} (V : Matrix (Fin M) (Fin N) ℝ) (k : ℕ)
    (perm : Equiv.Perm (Fin M)) (w : Fin M → ℝ) (i : Fin (gscspInit V k perm w).dim) :
    (gscspInit V k perm w).activeIdx i =
      perm ⟨i.1, lt_of_lt_of_le (lt_of_lt_of_eq i.isLt (gscspInit_dim V k perm w))
        (min_le_right _ _)⟩ := by rfl

/-- Initial weight vector of `gscspInit`. -/
@[simp]
theorem gscspInit_wCurr {M N : ℕ} (V : Matrix (Fin M) (Fin N) ℝ) (k : ℕ)
    (perm : Equiv.Perm (Fin M)) (w : Fin M → ℝ) :
    (gscspInit V k perm w).wCurr = w := by rfl

/-- Initial stream of `gscspInit`. -/
@[simp]
theorem gscspInit_stream {M N : ℕ} (V : Matrix (Fin M) (Fin N) ℝ) (k : ℕ)
    (perm : Equiv.Perm (Fin M)) (w : Fin M → ℝ) :
    (gscspInit V k perm w).stream = (List.ofFn perm).drop (min (N + k) M) := by rfl

/-- Initial Givens rotation count of `gscspInit`. -/
@[simp]
theorem gscspInit_rotCount {M N : ℕ} (V : Matrix (Fin M) (Fin N) ℝ) (k : ℕ)
    (perm : Equiv.Perm (Fin M)) (w : Fin M → ℝ) :
    (gscspInit V k perm w).rotCount = 0 := by rfl

/-- The initial factors stored by `gscspInit` form a full QR factorization of the initial
active submatrix. -/
theorem gscspInit_isFullQR {M N : ℕ} (V : Matrix (Fin M) (Fin N) ℝ) (k : ℕ)
    (perm : Equiv.Perm (Fin M)) (w : Fin M → ℝ) :
    let st := gscspInit V k perm w
    IsFullQRFactorization (V.submatrix st.activeIdx id) st.Q st.R := by
  dsimp only [gscspInit]; exact (exists_isFullQRFactorization _).choose_spec.choose_spec

/-- Forgetful projection of `gscspInit` coincides identically with `scspInit`. -/
theorem gscspInit_toSCSPState {M N : ℕ} (V : Matrix (Fin M) (Fin N) ℝ) (k : ℕ)
    (perm : Equiv.Perm (Fin M)) (w : Fin M → ℝ) :
    (gscspInit V k perm w).toSCSPState = scspInit N k perm w := by
  ext1
  · refine List.ext_getElem (by simp) fun i hi₁ _ ↦ ?_
    rw [toSCSPState_active, List.length_ofFn] at hi₁
    simpa only [toSCSPState_active, scspInit_active, List.getElem_ofFn, List.getElem_take] using
      gscspInit_activeIdx V k perm w ⟨i, hi₁⟩
  all_goals simp

/-- Row-deletion index map `Fin (S - 1) → Fin S` omitting slot `jRem : Fin S`, coinciding with
`jRem.succAbove` whenever `S` is a successor. -/
def gscspDelIdx {S : ℕ} (jRem : Fin S) (i : Fin (S - 1)) : Fin S :=
  let hpos : 0 < S := lt_of_le_of_lt (Nat.zero_le (jRem : ℕ)) jRem.isLt
  ((jRem.cast (Nat.sub_add_cancel hpos).symm).succAbove i).cast (Nat.sub_add_cancel hpos)

/-- Definitional unfolding of `gscspDelIdx`. -/
theorem gscspDelIdx_def {S : ℕ} (jRem : Fin S) (i : Fin (S - 1)) :
    gscspDelIdx jRem i =
      let hpos : 0 < S := lt_of_le_of_lt (Nat.zero_le (jRem : ℕ)) jRem.isLt
      ((jRem.cast (Nat.sub_add_cancel hpos).symm).succAbove i).cast
        (Nat.sub_add_cancel hpos) := by rfl

private lemma gscspDelIdx_succ {S' : ℕ} (jRem : Fin (S' + 1)) :
    gscspDelIdx jRem = jRem.succAbove := by ext i; simp [gscspDelIdx, Fin.succAbove]

private lemma gscspDelIdx_injective {S : ℕ} (jRem : Fin S) :
    Function.Injective (gscspDelIdx jRem) := by
  cases S with
  | zero => exact Fin.elim0 jRem
  | succ _ => rw [gscspDelIdx_succ]; exact Fin.succAbove_right_injective

private lemma mem_range_gscspDelIdx_iff {S : ℕ} (jRem k : Fin S) :
    k ∈ Set.range (gscspDelIdx jRem) ↔ k ≠ jRem := by
  cases S with
  | zero => exact Fin.elim0 jRem
  | succ _ =>
    rw [gscspDelIdx_succ]
    exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ Fin.succAbove_ne jRem i, Fin.exists_succAbove_eq⟩

private lemma isFullQRFactorization_downdate_of_pos {S N : ℕ}
    {A : Matrix (Fin S) (Fin N) ℝ} {Q : Matrix (Fin S) (Fin S) ℝ}
    {R : Matrix (Fin S) (Fin N) ℝ} (hQR : IsFullQRFactorization A Q R) (jRem : Fin S) :
    let qr := givensRowDowndate Q R jRem
    IsFullQRFactorization (A.submatrix (gscspDelIdx jRem) id)
      (qr.1.submatrix (gscspDelIdx jRem) (gscspDelIdx jRem))
      (qr.2.submatrix (gscspDelIdx jRem) id) := by
  cases S with
  | zero => exact Fin.elim0 jRem
  | succ _ => rw [gscspDelIdx_succ]; exact (givensRowDowndate_spec hQR jRem).2.2.2

private noncomputable def gscspRepairStep {M N : ℕ} (V : Matrix (Fin M) (Fin N) ℝ)
    (st : GSCSPState M N) : GSCSPState M N := by
  classical
  exact if hz : (Finset.univ.filter (fun j ↦ st.wCurr (st.activeIdx j) = 0)).Nonempty then
    let jRem := (Finset.univ.filter (fun j ↦ st.wCurr (st.activeIdx j) = 0)).min' hz
    match st.stream with
    | iNew :: tail =>
      if hN : N < st.dim then
        let qr := givensRowReplaceQR hN st.Q st.R jRem (V iNew)
        ⟨st.dim, Function.update st.activeIdx jRem iNew, qr.1, qr.2, st.wCurr, tail,
          st.rotCount + ((givensDowndateRotations st.Q st.R jRem).length +
            (givensUpdateRotations hN st.Q st.R jRem (V iNew)).length)⟩
      else st
    | [] =>
      let qr := givensRowDowndate st.Q st.R jRem
      let del := gscspDelIdx jRem
      ⟨st.dim - 1, st.activeIdx ∘ del, qr.1.submatrix del del, qr.2.submatrix del id,
        st.wCurr, [], st.rotCount + (givensDowndateRotations st.Q st.R jRem).length⟩
  else st

private lemma gscspRepairStep_wCurr {M N : ℕ} (V : Matrix (Fin M) (Fin N) ℝ)
    (st : GSCSPState M N) : (gscspRepairStep V st).wCurr = st.wCurr := by
  dsimp only [gscspRepairStep]; cases st.stream <;> dsimp only <;> split_ifs <;> rfl

/-- Repair loop for `gscspStep`: while any active slot `jRem` carries zero weight, replaces row
`jRem` with the head of `stream` via `givensRowReplaceQR` if the stream is nonempty (and
$N < \mathrm{dim}$), or deletes row `jRem` via `givensRowDowndate` if `stream = []`. -/
noncomputable def gscspRepairZeroes {M N : ℕ} (V : Matrix (Fin M) (Fin N) ℝ)
    (st : GSCSPState M N) : GSCSPState M N :=
  let next := gscspRepairStep V st
  if _ : next.dim + next.stream.length < st.dim + st.stream.length then
    gscspRepairZeroes V next
  else st
termination_by st.dim + st.stream.length

/-- When all active slots carry nonzero weight, `gscspRepairZeroes` returns `st` unchanged. -/
theorem gscspRepairZeroes_of_forall_ne_zero {M N : ℕ} (V : Matrix (Fin M) (Fin N) ℝ)
    {st : GSCSPState M N} (hne : ∀ j : Fin st.dim, st.wCurr (st.activeIdx j) ≠ 0) :
    gscspRepairZeroes V st = st := by
  classical
  have hnot :
      ¬ (Finset.univ.filter (fun j : Fin st.dim ↦ st.wCurr (st.activeIdx j) = 0)).Nonempty :=
    fun ⟨j, hj⟩ ↦ hne j (Finset.mem_filter.mp hj).2
  have hstep : gscspRepairStep V st = st := by
    dsimp only [gscspRepairStep]; exact dite_eq_right_iff.mpr fun h ↦ absurd h hnot
  rw [gscspRepairZeroes.eq_def]; simp [hstep]

private lemma gscspRepairZeroes_cons_step {M N : ℕ} (V : Matrix (Fin M) (Fin N) ℝ)
    {st : GSCSPState M N} {iNew : Fin M} {tail : List (Fin M)}
    (hstr : st.stream = iNew :: tail) (hN : N < st.dim)
    (hz : ∃ j : Fin st.dim, st.wCurr (st.activeIdx j) = 0) :
    ∃ jRem : Fin st.dim, st.wCurr (st.activeIdx jRem) = 0 ∧
      let qr := givensRowReplaceQR hN st.Q st.R jRem (V iNew)
      let rotLen := (givensDowndateRotations st.Q st.R jRem).length +
        (givensUpdateRotations hN st.Q st.R jRem (V iNew)).length
      gscspRepairZeroes V st = gscspRepairZeroes V
        ⟨st.dim, Function.update st.activeIdx jRem iNew, qr.1, qr.2,
          st.wCurr, tail, st.rotCount + rotLen⟩ := by
  classical
  have hz' :
      (Finset.univ.filter (fun j : Fin st.dim ↦ st.wCurr (st.activeIdx j) = 0)).Nonempty :=
    let ⟨j0, hj0⟩ := hz; ⟨j0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj0⟩⟩
  let jRem := (Finset.univ.filter (fun j : Fin st.dim ↦ st.wCurr (st.activeIdx j) = 0)).min' hz'
  have hstep : gscspRepairStep V st =
      ⟨st.dim, Function.update st.activeIdx jRem iNew,
        (givensRowReplaceQR hN st.Q st.R jRem (V iNew)).1,
        (givensRowReplaceQR hN st.Q st.R jRem (V iNew)).2, st.wCurr, tail,
        st.rotCount + ((givensDowndateRotations st.Q st.R jRem).length +
          (givensUpdateRotations hN st.Q st.R jRem (V iNew)).length)⟩ := by
    dsimp only [gscspRepairStep]; simp only [hstr, hN, ↓reduceDIte]; split_ifs; rfl
  have hdec : (gscspRepairStep V st).dim + (gscspRepairStep V st).stream.length <
      st.dim + st.stream.length := by rw [hstep, hstr]; simp
  refine ⟨jRem, (Finset.mem_filter.mp (Finset.min'_mem _ hz')).2, ?_⟩
  rw [gscspRepairZeroes.eq_def]; dsimp only
  rw [dite_eq_left_iff.mpr (fun h ↦ absurd hdec h), hstep]

private lemma gscspRepairZeroes_nil_step {M N : ℕ} (V : Matrix (Fin M) (Fin N) ℝ)
    {st : GSCSPState M N} (hstr : st.stream = [])
    (hz : ∃ j : Fin st.dim, st.wCurr (st.activeIdx j) = 0) :
    ∃ jRem : Fin st.dim, st.wCurr (st.activeIdx jRem) = 0 ∧
      let qr := givensRowDowndate st.Q st.R jRem
      let rotLen := (givensDowndateRotations st.Q st.R jRem).length
      let del := gscspDelIdx jRem
      gscspRepairZeroes V st = gscspRepairZeroes V
        ⟨st.dim - 1, st.activeIdx ∘ del, qr.1.submatrix del del, qr.2.submatrix del id,
          st.wCurr, [], st.rotCount + rotLen⟩ := by
  classical
  have hz' :
      (Finset.univ.filter (fun j : Fin st.dim ↦ st.wCurr (st.activeIdx j) = 0)).Nonempty :=
    let ⟨j0, hj0⟩ := hz; ⟨j0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj0⟩⟩
  let jRem := (Finset.univ.filter (fun j : Fin st.dim ↦ st.wCurr (st.activeIdx j) = 0)).min' hz'
  have hstep : gscspRepairStep V st =
      ⟨st.dim - 1, st.activeIdx ∘ gscspDelIdx jRem,
        (givensRowDowndate st.Q st.R jRem).1.submatrix (gscspDelIdx jRem) (gscspDelIdx jRem),
        (givensRowDowndate st.Q st.R jRem).2.submatrix (gscspDelIdx jRem) id,
        st.wCurr, [], st.rotCount + (givensDowndateRotations st.Q st.R jRem).length⟩ := by
    dsimp only [gscspRepairStep]; simp only [hstr]; split_ifs; rfl
  have hdec : (gscspRepairStep V st).dim + (gscspRepairStep V st).stream.length <
      st.dim + st.stream.length := by
    have := jRem.pos; rw [hstep, hstr]; simp; omega
  refine ⟨jRem, (Finset.mem_filter.mp (Finset.min'_mem _ hz')).2, ?_⟩
  rw [gscspRepairZeroes.eq_def]; dsimp only
  rw [dite_eq_left_iff.mpr (fun h ↦ absurd hdec h), hstep]

/-- `gscspRepairZeroes` never alters `wCurr`. -/
@[simp]
theorem gscspRepairZeroes_wCurr {M N : ℕ} (V : Matrix (Fin M) (Fin N) ℝ)
    (st : GSCSPState M N) : (gscspRepairZeroes V st).wCurr = st.wCurr := by
  induction hm : st.dim + st.stream.length using Nat.strong_induction_on generalizing st with
  | _ m ih =>
    rw [gscspRepairZeroes.eq_def]; dsimp only; split_ifs with hdec
    · rw [ih _ (hm ▸ hdec) _ rfl, gscspRepairStep_wCurr]
    · rfl

/-- Single while-loop iteration of `gscspAlgorithm` (`contents.tex:292`,
`supp_content.tex:23-56`): when $N < \mathrm{dim}$, slices column $N$ of `st.Q` via
`qrCokernelVec` (requiring zero matrix factorization), computes the pruning step `c` and
updated weights `wNew`, and repairs zeroed entries via `gscspRepairZeroes`. -/
noncomputable def gscspStep {M N : ℕ} (V : Matrix (Fin M) (Fin N) ℝ)
    (sigSelect : ∀ {K : ℕ}, Matrix (Fin K) (Fin N) ℝ → (Fin K → ℝ) → (Fin K → ℝ) → PruneSign)
    (st : GSCSPState M N) : GSCSPState M N := by
  classical
  exact if hN : N < st.dim then
    let n := qrCokernelVec st.Q ⟨N, hN⟩
    if hn : n ≠ 0 then
      let c := selectPruneStep sigSelect (V.submatrix st.activeIdx id)
        (st.wCurr ∘ st.activeIdx) n hn
      let wNew := st.wCurr - c • zeroExtendSubvec st.activeIdx n
      gscspRepairZeroes V ⟨st.dim, st.activeIdx, st.Q, st.R, wNew, st.stream, st.rotCount⟩
    else st
  else st

/-- When `st.dim ≤ N`, `gscspStep` acts as the identity. -/
theorem gscspStep_of_not_lt {M N : ℕ} (V : Matrix (Fin M) (Fin N) ℝ)
    (sigSelect : ∀ {K : ℕ}, Matrix (Fin K) (Fin N) ℝ → (Fin K → ℝ) → (Fin K → ℝ) → PruneSign)
    {st : GSCSPState M N} (hle : st.dim ≤ N) :
    gscspStep V sigSelect st = st := by
  classical
  simp [gscspStep, not_lt.mpr hle]

/-- Entries outside `Set.range st.activeIdx` have unchanged weight under `gscspStep`. -/
theorem gscspStep_wCurr_of_notMem {M N : ℕ} (V : Matrix (Fin M) (Fin N) ℝ)
    (sigSelect : ∀ {K : ℕ}, Matrix (Fin K) (Fin N) ℝ → (Fin K → ℝ) → (Fin K → ℝ) → PruneSign)
    {st : GSCSPState M N} {m : Fin M} (hm : m ∉ Set.range st.activeIdx) :
    (gscspStep V sigSelect st).wCurr m = st.wCurr m := by
  classical
  by_cases hN : N < st.dim
  · simp only [gscspStep, hN, ↓reduceDIte]
    split_ifs with hn
    · rw [gscspRepairZeroes_wCurr]; dsimp only
      rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        zeroExtendSubvec_apply_of_notMem_range hm, mul_zero, sub_zero]
    · rfl
  · rw [gscspStep_of_not_lt V sigSelect (not_lt.mp hN)]

end GSCSPDefinitions

/-! ### 2. Trace, Algorithm Driver, Loop Invariants, and Correctness -/

section GSCSPAlgorithmAndInvariant

/-- Step-indexed iterate of `gscspAlgorithm`, freezing once `stream = []` and `dim ≤ N`
(`contents.tex:210, 292`). -/
noncomputable def gscspStateAt {M N : ℕ} (V : Matrix (Fin M) (Fin N) ℝ)
    (sigSelect : ∀ {K : ℕ}, Matrix (Fin K) (Fin N) ℝ → (Fin K → ℝ) → (Fin K → ℝ) → PruneSign)
    (k : ℕ) (perm : Equiv.Perm (Fin M)) (w : Fin M → ℝ) : ℕ → GSCSPState M N
  | 0 => gscspInit V k perm w
  | j + 1 =>
    let st := gscspStateAt V sigSelect k perm w j
    if !st.stream.isEmpty ∨ N < st.dim then gscspStep V sigSelect st else st

/-- Step `0` of `gscspStateAt` equals `gscspInit`. -/
@[simp]
theorem gscspStateAt_zero {M N : ℕ} (V : Matrix (Fin M) (Fin N) ℝ)
    (sigSelect : ∀ {K : ℕ}, Matrix (Fin K) (Fin N) ℝ → (Fin K → ℝ) → (Fin K → ℝ) → PruneSign)
    (k : ℕ) (perm : Equiv.Perm (Fin M)) (w : Fin M → ℝ) :
    gscspStateAt V sigSelect k perm w 0 = gscspInit V k perm w := by rfl

/-- One-step recurrence of `gscspStateAt`. -/
theorem gscspStateAt_succ {M N : ℕ} (V : Matrix (Fin M) (Fin N) ℝ)
    (sigSelect : ∀ {K : ℕ}, Matrix (Fin K) (Fin N) ℝ → (Fin K → ℝ) → (Fin K → ℝ) → PruneSign)
    (k : ℕ) (perm : Equiv.Perm (Fin M)) (w : Fin M → ℝ) (j : ℕ) :
    gscspStateAt V sigSelect k perm w (j + 1) =
      let st := gscspStateAt V sigSelect k perm w j
      if !st.stream.isEmpty ∨ N < st.dim then gscspStep V sigSelect st else st := by rfl

/-- While `!stream.isEmpty ∨ N < dim`, `gscspStateAt` advances by `gscspStep`. -/
theorem gscspStateAt_succ_of_step {M N : ℕ} (V : Matrix (Fin M) (Fin N) ℝ)
    (sigSelect : ∀ {K : ℕ}, Matrix (Fin K) (Fin N) ℝ → (Fin K → ℝ) → (Fin K → ℝ) → PruneSign)
    (k : ℕ) (perm : Equiv.Perm (Fin M)) (w : Fin M → ℝ) {j : ℕ}
    (hstep : !(gscspStateAt V sigSelect k perm w j).stream.isEmpty ∨
      N < (gscspStateAt V sigSelect k perm w j).dim) :
    gscspStateAt V sigSelect k perm w (j + 1) =
      gscspStep V sigSelect (gscspStateAt V sigSelect k perm w j) := by
  rw [gscspStateAt_succ]; dsimp only; exact ite_eq_left_iff.mpr fun h ↦ absurd hstep h

/-- Recursive execution driver for `gscspAlgorithm`, returning the terminal `GSCSPState` and the
number of while-loop iterations executed. -/
noncomputable def gscspRun {M N : ℕ} (V : Matrix (Fin M) (Fin N) ℝ)
    (sigSelect : ∀ {K : ℕ}, Matrix (Fin K) (Fin N) ℝ → (Fin K → ℝ) → (Fin K → ℝ) → PruneSign)
    (st : GSCSPState M N) : GSCSPState M N × ℕ :=
  if _ : !st.stream.isEmpty ∨ N < st.dim then
    let next := gscspStep V sigSelect st
    if _ : next.dim + next.stream.length < st.dim + st.stream.length then
      let recRes := gscspRun V sigSelect next
      (recRes.1, recRes.2 + 1)
    else (st, 0)
  else (st, 0)
termination_by st.dim + st.stream.length

/-- Givens-QR accelerated streaming Carathéodory–Steinitz pruning (`GSCSP`,
`contents.tex:292-294`, Supplementary Algorithm S1), returning the pruned support `Finset` and
nonnegative weight vector on `Fin M`. -/
noncomputable def gscspAlgorithm {M N : ℕ} (V : Matrix (Fin M) (Fin N) ℝ)
    (sigSelect : ∀ {K : ℕ}, Matrix (Fin K) (Fin N) ℝ → (Fin K → ℝ) → (Fin K → ℝ) → PruneSign)
    {k : ℕ} (_ : 1 ≤ k) (perm : Equiv.Perm (Fin M)) (w : Fin M → ℝ) :
    Finset (Fin M) × (Fin M → ℝ) :=
  let res := (gscspRun V sigSelect (gscspInit V k perm w)).1
  (Finset.univ.image res.activeIdx,
    fun m ↦ if m ∈ Finset.univ.image res.activeIdx then res.wCurr m else 0)

/-- Number of while-loop iterations executed by `gscspAlgorithm` (`contents.tex:210, 292`). -/
noncomputable def gscspAlgorithmSteps {M N : ℕ} (V : Matrix (Fin M) (Fin N) ℝ)
    (sigSelect : ∀ {K : ℕ}, Matrix (Fin K) (Fin N) ℝ → (Fin K → ℝ) → (Fin K → ℝ) → PruneSign)
    {k : ℕ} (_ : 1 ≤ k) (perm : Equiv.Perm (Fin M)) (w : Fin M → ℝ) : ℕ :=
  (gscspRun V sigSelect (gscspInit V k perm w)).2

/-- Total number of planar Givens rotations executed by `gscspAlgorithm` across all row
up-downdate and downdate operations (`contents.tex:222-311`, `supp_content.tex:20-56`). -/
noncomputable def gscspGivensRotationCount {M N : ℕ} (V : Matrix (Fin M) (Fin N) ℝ)
    (sigSelect : ∀ {K : ℕ}, Matrix (Fin K) (Fin N) ℝ → (Fin K → ℝ) → (Fin K → ℝ) → PruneSign)
    {k : ℕ} (_ : 1 ≤ k) (perm : Equiv.Perm (Fin M)) (w : Fin M → ℝ) : ℕ :=
  (gscspRun V sigSelect (gscspInit V k perm w)).1.rotCount

/-- Loop invariant for `gscspAlgorithm`: full QR factorization of the active submatrix, injective
active index map, duplicate-free stream disjoint from the active indices, fixed window size
$N + k$ while the stream is nonempty, strict positivity on active indices, original weights on the
stream, and moment preservation across active plus streamed weights. -/
def GSCSPInvariant {M N : ℕ} (V : Matrix (Fin M) (Fin N) ℝ) (k : ℕ) (w : Fin M → ℝ)
    (st : GSCSPState M N) : Prop :=
  IsFullQRFactorization (V.submatrix st.activeIdx id) st.Q st.R ∧
  Function.Injective st.activeIdx ∧ st.stream.Nodup ∧
  Disjoint (Finset.univ.image st.activeIdx) st.stream.toFinset ∧
  (!st.stream.isEmpty → st.dim = N + k) ∧ st.dim ≤ N + k ∧
  (∀ i : Fin st.dim, 0 < st.wCurr (st.activeIdx i)) ∧
  (∀ m ∈ st.stream, st.wCurr m = w m) ∧
  Vᵀ *ᵥ (fun m ↦
    if m ∈ Finset.univ.image st.activeIdx ∨ m ∈ st.stream then st.wCurr m else 0) = Vᵀ *ᵥ w

/-- Simplification characterization of `GSCSPInvariant`. -/
@[simp, grind =]
theorem gscspInvariant_iff {M N : ℕ} {V : Matrix (Fin M) (Fin N) ℝ} {k : ℕ} {w : Fin M → ℝ}
    {st : GSCSPState M N} :
    GSCSPInvariant V k w st ↔
      IsFullQRFactorization (V.submatrix st.activeIdx id) st.Q st.R ∧
      Function.Injective st.activeIdx ∧ st.stream.Nodup ∧
      Disjoint (Finset.univ.image st.activeIdx) st.stream.toFinset ∧
      (!st.stream.isEmpty → st.dim = N + k) ∧ st.dim ≤ N + k ∧
      (∀ i : Fin st.dim, 0 < st.wCurr (st.activeIdx i)) ∧
      (∀ m ∈ st.stream, st.wCurr m = w m) ∧
      Vᵀ *ᵥ (fun m ↦
        if m ∈ Finset.univ.image st.activeIdx ∨ m ∈ st.stream then st.wCurr m else 0) =
        Vᵀ *ᵥ w := by rfl

/-- `gscspInit` satisfies `GSCSPInvariant` when $\mathbf{w} > \mathbf{0}$. -/
theorem gscspInit_invariant {M N : ℕ} (V : Matrix (Fin M) (Fin N) ℝ) (k : ℕ)
    (perm : Equiv.Perm (Fin M)) {w : Fin M → ℝ} (hw : ∀ m, 0 < w m) :
    GSCSPInvariant V k w (gscspInit V k perm w) := by
  have htake_drop : ((List.ofFn perm).take (min (N + k) M) ++
      (List.ofFn perm).drop (min (N + k) M)).Nodup := by
    simpa [List.take_append_drop] using List.nodup_ofFn.mpr perm.injective
  have hinj : Function.Injective (gscspInit V k perm w).activeIdx := fun a b hab ↦
    Fin.ext (by simpa using congrArg Fin.val (perm.injective hab))
  have hlist_eq : List.ofFn (gscspInit V k perm w).activeIdx =
      (List.ofFn perm).take (min (N + k) M) := by
    refine List.ext_getElem (by simp) fun i hi₁ _ ↦ ?_
    rw [List.length_ofFn] at hi₁
    simpa only [List.getElem_ofFn, List.getElem_take] using
      gscspInit_activeIdx V k perm w ⟨i, hi₁⟩
  refine ⟨gscspInit_isFullQR V k perm w, hinj, htake_drop.of_append_right, ?_, ?_,
    (gscspInit_dim ..).symm ▸ min_le_left _ _, fun _ ↦ hw _, fun _ _ ↦ rfl, ?_⟩
  · have hdisj : (List.ofFn (gscspInit V k perm w).activeIdx).Disjoint
        (gscspInit V k perm w).stream := hlist_eq ▸ List.disjoint_of_nodup_append htake_drop
    rw [Finset.disjoint_left]; rintro m hm₁ hm₂
    rcases Finset.mem_image.mp hm₁ with ⟨i, _, rfl⟩
    exact hdisj (List.mem_ofFn.mpr ⟨i, rfl⟩) (List.mem_toFinset.mp hm₂)
  · intro hne
    have hdrop_pos : 0 < ((List.ofFn perm).drop (min (N + k) M)).length :=
      List.length_pos_iff_ne_nil.mpr (by simpa [gscspInit_stream] using hne)
    rw [List.length_drop, List.length_ofFn] at hdrop_pos; rw [gscspInit_dim]; omega
  · congr 1; ext m
    have hm_all : m ∈ List.ofFn (gscspInit V k perm w).activeIdx ∨
        m ∈ (gscspInit V k perm w).stream := by
      rw [hlist_eq, gscspInit_stream, ← List.mem_append, List.take_append_drop, List.mem_ofFn]
      exact ⟨perm.symm m, perm.apply_symm_apply m⟩
    have hm_mem : m ∈ Finset.univ.image (gscspInit V k perm w).activeIdx ∨
        m ∈ (gscspInit V k perm w).stream :=
      hm_all.elim (fun h ↦ let ⟨i, hi⟩ := List.mem_ofFn.mp h
        Or.inl (hi ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i))) Or.inr
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hm_mem h, gscspInit_wCurr]

private def GSCSPRepairInvariant {M N : ℕ} (V : Matrix (Fin M) (Fin N) ℝ) (k : ℕ) (w : Fin M → ℝ)
    (st : GSCSPState M N) : Prop :=
  IsFullQRFactorization (V.submatrix st.activeIdx id) st.Q st.R ∧
  Function.Injective st.activeIdx ∧ st.stream.Nodup ∧
  Disjoint (Finset.univ.image st.activeIdx) st.stream.toFinset ∧
  (!st.stream.isEmpty → st.dim = N + k) ∧ st.dim ≤ N + k ∧
  (∀ i : Fin st.dim, 0 ≤ st.wCurr (st.activeIdx i)) ∧
  (∀ m ∈ st.stream, st.wCurr m = w m) ∧
  Vᵀ *ᵥ (fun m ↦
    if m ∈ Finset.univ.image st.activeIdx ∨ m ∈ st.stream then st.wCurr m else 0) = Vᵀ *ᵥ w

private lemma sub_one_mul_add {a c : ℕ} (ha : 0 < a) : (a - 1) * c + c = a * c := by
  cases a with | zero => contradiction | succ n => simp [Nat.succ_mul]

private lemma mulVec_ite_mem_eq {M N : ℕ} (V : Matrix (Fin M) (Fin N) ℝ)
    (P₁ P₂ : Fin M → Prop) [DecidablePred P₁] [DecidablePred P₂] (w : Fin M → ℝ)
    (h : ∀ m, (P₁ m ↔ P₂ m) ∨ w m = 0) :
    Vᵀ *ᵥ (fun m ↦ if P₁ m then w m else 0) = Vᵀ *ᵥ (fun m ↦ if P₂ m then w m else 0) := by
  congr 1; ext m; rcases h m with hm | hw0 <;> simp [*]

private lemma gscspRepairZeroes_spec_aux {M N : ℕ} (V : Matrix (Fin M) (Fin N) ℝ)
    {k : ℕ} (hk : 1 ≤ k) {w : Fin M → ℝ} (hw : ∀ m, 0 < w m) :
    ∀ (st : GSCSPState M N), GSCSPRepairInvariant V k w st →
      let res := gscspRepairZeroes V st
      GSCSPInvariant V k w res ∧
        res.dim + res.stream.length ≤ st.dim + st.stream.length ∧
        ((∃ i : Fin st.dim, st.wCurr (st.activeIdx i) = 0) →
          res.dim + res.stream.length < st.dim + st.stream.length) ∧
        res.rotCount + res.stream.length * (2 * N + k - 1) + res.dim * (N + k) ≤
          st.rotCount + st.stream.length * (2 * N + k - 1) + st.dim * (N + k) ∧
        res.rotCount + (res.dim + res.stream.length) * (2 * N + k - 1) ≤
          st.rotCount + (st.dim + st.stream.length) * (2 * N + k - 1) := by
  classical
  intro st
  induction hm : st.dim + st.stream.length using Nat.strong_induction_on generalizing st with
  | _ m ih =>
    rintro ⟨hQR, hinj, hnodup, hdisj, hwin, hle, hnn, hstr, hmom⟩
    by_cases hz : ∃ j : Fin st.dim, st.wCurr (st.activeIdx j) = 0
    · cases hstream : st.stream with
      | cons iNew tail =>
        have hdim_eq : st.dim = N + k := hwin (by simp [hstream])
        have hN : N < st.dim := by omega
        obtain ⟨jRem, hjRem0, heq⟩ := gscspRepairZeroes_cons_step V hstream hN hz
        rw [heq]; dsimp only
        let qr := givensRowReplaceQR hN st.Q st.R jRem (V iNew)
        let rotLen := (givensDowndateRotations st.Q st.R jRem).length +
          (givensUpdateRotations hN st.Q st.R jRem (V iNew)).length
        let idx' := Function.update st.activeIdx jRem iNew
        let st' : GSCSPState M N :=
          ⟨st.dim, idx', qr.1, qr.2, st.wCurr, tail, st.rotCount + rotLen⟩
        have hiNew_not_range : iNew ∉ Set.range st.activeIdx := fun ⟨j, hj⟩ ↦
          Finset.disjoint_right.mp hdisj (List.mem_toFinset.mpr (by simp [hstream]))
            (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, hj⟩)
        have hinj' : Function.Injective idx' := fun a b hab ↦ by
          by_cases ha : a = jRem <;> by_cases hb : b = jRem
          · rw [ha, hb]
          · exact absurd ⟨b, by simpa [idx', ha, hb] using hab.symm⟩ hiNew_not_range
          · exact absurd ⟨a, by simpa [idx', ha, hb] using hab⟩ hiNew_not_range
          · exact hinj (by simpa [idx', ha, hb] using hab)
        have hQR' : IsFullQRFactorization (V.submatrix idx' id) qr.1 qr.2 := by
          rw [show V.submatrix idx' id = (V.submatrix st.activeIdx id).updateRow jRem (V iNew)
            from by ext r col; by_cases hr : r = jRem <;>
              simp [idx', hr, Matrix.updateRow_ne, Function.update_of_ne]]
          exact givensRowReplaceQR_spec hN hQR jRem (V iNew)
        have hdisj' : Disjoint (Finset.univ.image idx') tail.toFinset := by
          rw [Finset.disjoint_left]; rintro x hx₁ hx₂
          rcases Finset.mem_image.mp hx₁ with ⟨j, _, rfl⟩
          rw [List.mem_toFinset] at hx₂; by_cases hj : j = jRem
          · subst hj; exact (List.nodup_cons.mp (hstream ▸ hnodup)).1 (by simpa [idx'] using hx₂)
          · exact Finset.disjoint_left.mp hdisj (Finset.mem_image_of_mem _ (Finset.mem_univ j))
              (List.mem_toFinset.mpr (hstream ▸ List.mem_cons_of_mem _
                (by simpa [idx', hj] using hx₂)))
        have hnn' : ∀ i : Fin st.dim, 0 ≤ st.wCurr (idx' i) := fun i ↦ by
          by_cases hi : i = jRem
          · simpa [idx', hi, hstr iNew (by simp [hstream])] using (hw iNew).le
          · simpa [idx', hi] using hnn i
        have hmom' : Vᵀ *ᵥ (fun m ↦
            if m ∈ Finset.univ.image idx' ∨ m ∈ tail then st'.wCurr m else 0) = Vᵀ *ᵥ w := by
          rw [← hmom]; refine mulVec_ite_mem_eq V _ _ st.wCurr fun x ↦ ?_
          by_cases hx : x = st.activeIdx jRem
          · exact Or.inr (hx ▸ hjRem0)
          · left; rw [hstream, List.mem_cons]
            simp only [Finset.mem_image, Finset.mem_univ, true_and, idx']
            refine ⟨fun h ↦ h.elim (fun ⟨j, hj⟩ ↦ ?_) (fun ht ↦ Or.inr (Or.inr ht)), fun h ↦ ?_⟩
            · by_cases hjj : j = jRem
              · subst hjj; exact Or.inr (Or.inl (by simpa using hj.symm))
              · exact Or.inl ⟨j, by simpa [hjj] using hj⟩
            · rcases h with ⟨j, hj⟩ | rfl | ht
              · have hne : j ≠ jRem := fun h ↦ hx (hj.symm.trans (congrArg st.activeIdx h))
                exact Or.inl ⟨j, by simpa [hne] using hj⟩
              · exact Or.inl ⟨jRem, by simp⟩
              · exact Or.inr ht
        have hinv' : GSCSPRepairInvariant V k w st' :=
          ⟨hQR', hinj', (hstream ▸ hnodup).of_cons, hdisj', fun _ ↦ hdim_eq, hle, hnn',
            fun x hx ↦ hstr x (by rw [hstream]; exact List.mem_cons_of_mem _ hx), hmom'⟩
        have hm_cons : st.dim + (tail.length + 1) = m := by simpa [hstream] using hm
        obtain ⟨hres_inv, hlen_le, _, hpot1, hpot2⟩ :=
          ih _ (by dsimp [st']; omega) st' rfl hinv'
        have hrot_eq : rotLen = 2 * N + k - 1 := by
          dsimp [rotLen]; rw [(givensDowndateRotations_spec st.Q st.R jRem).1,
            (givensUpdateRotations_spec hN st.Q st.R jRem (V iNew)).1, hdim_eq]; omega
        refine ⟨hres_inv, Nat.le_trans hlen_le (by dsimp [st']; omega),
          fun _ ↦ Nat.lt_of_le_of_lt hlen_le (by dsimp [st']; omega),
          hpot1.trans (by dsimp [st']; rw [hrot_eq, Nat.add_mul, one_mul]; omega),
          hpot2.trans (le_of_eq (by dsimp [st']; rw [← hm_cons, hrot_eq]; ring))⟩
      | nil =>
        obtain ⟨jRem, hjRem0, heq⟩ := gscspRepairZeroes_nil_step V hstream hz
        have hpos : 0 < st.dim := jRem.pos
        rw [heq]; dsimp only
        let qr := givensRowDowndate st.Q st.R jRem
        let del := gscspDelIdx jRem
        let idx' := st.activeIdx ∘ del
        let st' : GSCSPState M N := ⟨st.dim - 1, idx', qr.1.submatrix del del,
          qr.2.submatrix del id, st.wCurr, [],
          st.rotCount + (givensDowndateRotations st.Q st.R jRem).length⟩
        have hQR' : IsFullQRFactorization (V.submatrix idx' id)
            (qr.1.submatrix del del) (qr.2.submatrix del id) := by
          simpa [Matrix.submatrix_submatrix, idx'] using
            isFullQRFactorization_downdate_of_pos hQR jRem
        have hmom' : Vᵀ *ᵥ (fun m ↦ if m ∈ Finset.univ.image idx' ∨
            m ∈ ([] : List (Fin M)) then st'.wCurr m else 0) = Vᵀ *ᵥ w := by
          rw [← hmom, hstream]; refine mulVec_ite_mem_eq V _ _ st.wCurr fun x ↦ ?_
          by_cases hx : x = st.activeIdx jRem
          · exact Or.inr (hx ▸ hjRem0)
          · left; simp only [List.not_mem_nil, or_false, Finset.mem_image, Finset.mem_univ,
              true_and]
            refine ⟨fun ⟨i, hi⟩ ↦ ⟨del i, hi⟩, fun ⟨j, hj⟩ ↦ ?_⟩
            obtain ⟨i, hi⟩ := (mem_range_gscspDelIdx_iff jRem j).mpr
              (fun h ↦ hx (hj ▸ congrArg st.activeIdx h))
            exact ⟨i, (congrArg st.activeIdx hi).trans hj⟩
        have hinv' : GSCSPRepairInvariant V k w st' :=
          ⟨hQR', hinj.comp (gscspDelIdx_injective jRem), List.nodup_nil,
            (by rw [List.toFinset_nil]; exact Finset.disjoint_empty_right _),
            fun h ↦ by simp [st'] at h, by dsimp [st']; omega, fun i ↦ hnn (del i),
            fun _ hm' ↦ False.elim (List.not_mem_nil hm'), hmom'⟩
        have hm_nil : st.dim = m := by simpa [hstream] using hm
        obtain ⟨hres_inv, hlen_le, _, hpot1, hpot2⟩ :=
          ih _ (by dsimp [st']; omega) st' rfl hinv'
        have hrot_eq : (givensDowndateRotations st.Q st.R jRem).length = st.dim - 1 :=
          (givensDowndateRotations_spec st.Q st.R jRem).1
        refine ⟨hres_inv, Nat.le_trans hlen_le (by dsimp [st']; omega),
          fun _ ↦ Nat.lt_of_le_of_lt hlen_le (by dsimp [st']; omega), hpot1.trans ?_,
          hpot2.trans ?_⟩
        · dsimp [st']; simp only [zero_mul, add_zero]
          have := sub_one_mul_add hpos (c := N + k); omega
        · dsimp [st']; rw [← hm_nil]; have := sub_one_mul_add hpos (c := 2 * N + k - 1); omega
    · have hne : ∀ j : Fin st.dim, st.wCurr (st.activeIdx j) ≠ 0 := fun j hj ↦ hz ⟨j, hj⟩
      rw [gscspRepairZeroes_of_forall_ne_zero V hne]
      exact ⟨⟨hQR, hinj, hnodup, hdisj, hwin, hle, fun i ↦ lt_of_le_of_ne (hnn i) (hne i).symm,
        hstr, hmom⟩, hm.le, fun ⟨i, hi⟩ ↦ False.elim (hne i hi), le_rfl, hm ▸ le_rfl⟩

private lemma gscspStep_invariant_aux {M N : ℕ} (V : Matrix (Fin M) (Fin N) ℝ)
    (sigSelect : ∀ {K : ℕ}, Matrix (Fin K) (Fin N) ℝ → (Fin K → ℝ) → (Fin K → ℝ) → PruneSign)
    {k : ℕ} (hk : 1 ≤ k) {w : Fin M → ℝ} (hw : ∀ m, 0 < w m) {st : GSCSPState M N}
    (hinv : GSCSPInvariant V k w st) (hstep : !st.stream.isEmpty ∨ N < st.dim) :
    let next := gscspStep V sigSelect st
    GSCSPInvariant V k w next ∧
      next.dim + next.stream.length < st.dim + st.stream.length ∧
      next.rotCount + next.stream.length * (2 * N + k - 1) + next.dim * (N + k) ≤
        st.rotCount + st.stream.length * (2 * N + k - 1) + st.dim * (N + k) ∧
      next.rotCount + (next.dim + next.stream.length) * (2 * N + k - 1) ≤
        st.rotCount + (st.dim + st.stream.length) * (2 * N + k - 1) := by
  classical
  rcases hinv with ⟨hQR, hinj, hnodup, hdisj, hwin, hle, hpos, hstr, hmom⟩
  have hN : N < st.dim := hstep.elim (fun h ↦ by rw [hwin h]; omega) id
  let n := qrCokernelVec st.Q ⟨N, hN⟩
  have hn_spec := qrCokernelVec_mem_ker_transpose hQR (q := ⟨N, hN⟩) le_rfl
  have hn_ne : n ≠ 0 := hn_spec.2.2
  let c := selectPruneStep sigSelect (V.submatrix st.activeIdx id)
    (st.wCurr ∘ st.activeIdx) n hn_ne
  let wNew := st.wCurr - c • zeroExtendSubvec st.activeIdx n
  obtain ⟨_, hnn_idx, i0, _, hi0_zero⟩ := selectPruneStep_spec sigSelect
    (V.submatrix st.activeIdx id) (fun i ↦ (hpos i).le) hn_spec.1 hn_ne
  have hwNew_idx : ∀ i, wNew (st.activeIdx i) = st.wCurr (st.activeIdx i) - c * n i := fun i ↦ by
    dsimp only [wNew, c]; rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      zeroExtendSubvec_apply_idx hinj]
  have hwNew_stream : ∀ m ∈ st.stream, wNew m = w m := fun m hm ↦ by
    have hm_not : m ∉ Set.range st.activeIdx := fun ⟨j, hj⟩ ↦
      Finset.disjoint_left.mp hdisj (Finset.mem_image_of_mem _ (Finset.mem_univ j))
        (hj ▸ List.mem_toFinset.mpr hm)
    dsimp only [wNew]; rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      zeroExtendSubvec_apply_of_notMem_range hm_not, mul_zero, sub_zero, hstr m hm]
  have hmom' :
      Vᵀ *ᵥ (fun m ↦ if m ∈ Finset.univ.image st.activeIdx ∨ m ∈ st.stream then wNew m else 0) =
        Vᵀ *ᵥ w := by
    have hu_eq :
        (fun m ↦ if m ∈ Finset.univ.image st.activeIdx ∨ m ∈ st.stream then wNew m else 0) =
        (fun m ↦ if m ∈ Finset.univ.image st.activeIdx ∨ m ∈ st.stream then st.wCurr m else 0) -
          c • zeroExtendSubvec st.activeIdx n := by
      ext m; dsimp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hm_c : m ∈ Finset.univ.image st.activeIdx ∨ m ∈ st.stream
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hm_c h,
          ite_eq_left_iff.mpr fun h ↦ absurd hm_c h]; rfl
      · have hm_not : m ∉ Set.range st.activeIdx := fun ⟨j, hj⟩ ↦
          hm_c (Or.inl (hj ▸ Finset.mem_image_of_mem _ (Finset.mem_univ j)))
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hm_c,
          ite_eq_right_iff.mpr fun h ↦ absurd h hm_c,
          zeroExtendSubvec_apply_of_notMem_range hm_not, mul_zero, sub_zero]
    rw [hu_eq, Matrix.mulVec_sub, Matrix.mulVec_smul, hmom, transpose_mulVec_zeroExtendSubvec,
      hn_spec.1, smul_zero, sub_zero]
  let st₀ : GSCSPState M N := ⟨st.dim, st.activeIdx, st.Q, st.R, wNew, st.stream, st.rotCount⟩
  have hnext_eq : gscspStep V sigSelect st = gscspRepairZeroes V st₀ := by
    simp [gscspStep, hN, n, hn_ne, c, wNew, st₀]
  obtain ⟨hinv_res, _, hlt_res, hpot1, hpot2⟩ := gscspRepairZeroes_spec_aux V hk hw st₀
    ⟨hQR, hinj, hnodup, hdisj, hwin, hle,
      fun i ↦ by dsimp [st₀]; rw [hwNew_idx i]; exact hnn_idx i, hwNew_stream, hmom'⟩
  rw [hnext_eq]; exact ⟨hinv_res, hlt_res ⟨i0, (hwNew_idx i0).trans hi0_zero⟩, hpot1, hpot2⟩

/-- Step invariance and strict progress for `gscspStep`. -/
theorem gscspStep_invariant {M N : ℕ} (V : Matrix (Fin M) (Fin N) ℝ)
    (sigSelect : ∀ {K : ℕ}, Matrix (Fin K) (Fin N) ℝ → (Fin K → ℝ) → (Fin K → ℝ) → PruneSign)
    {k : ℕ} (hk : 1 ≤ k) {w : Fin M → ℝ} (hw : ∀ m, 0 < w m) {st : GSCSPState M N}
    (hinv : GSCSPInvariant V k w st) (hstep : !st.stream.isEmpty ∨ N < st.dim) :
    GSCSPInvariant V k w (gscspStep V sigSelect st) ∧
      (gscspStep V sigSelect st).dim + (gscspStep V sigSelect st).stream.length <
        st.dim + st.stream.length :=
  let h := gscspStep_invariant_aux V sigSelect hk hw hinv hstep; ⟨h.1, h.2.1⟩

/-- Loop invariant along all iterates `gscspStateAt V sigSelect k perm w j`
(`contents.tex:292`). -/
theorem gscspLoop_invariant {M N : ℕ} (V : Matrix (Fin M) (Fin N) ℝ)
    (sigSelect : ∀ {K : ℕ}, Matrix (Fin K) (Fin N) ℝ → (Fin K → ℝ) → (Fin K → ℝ) → PruneSign)
    {k : ℕ} (hk : 1 ≤ k) (perm : Equiv.Perm (Fin M)) {w : Fin M → ℝ} (hw : ∀ m, 0 < w m)
    (j : ℕ) : GSCSPInvariant V k w (gscspStateAt V sigSelect k perm w j) := by
  induction j with
  | zero => simpa using gscspInit_invariant V k perm hw
  | succ j ih =>
    rw [gscspStateAt_succ]; dsimp only; split_ifs with hstep
    · exact (gscspStep_invariant V sigSelect hk hw ih hstep).1
    · exact ih

private lemma gscspRun_spec_aux {M N : ℕ} (V : Matrix (Fin M) (Fin N) ℝ)
    (sigSelect : ∀ {K : ℕ}, Matrix (Fin K) (Fin N) ℝ → (Fin K → ℝ) → (Fin K → ℝ) → PruneSign)
    {k : ℕ} (hk : 1 ≤ k) {w : Fin M → ℝ} (hw : ∀ m, 0 < w m) :
    ∀ (st : GSCSPState M N), GSCSPInvariant V k w st →
      let out := gscspRun V sigSelect st
      let iter := fun s : GSCSPState M N ↦
        if !s.stream.isEmpty ∨ N < s.dim then gscspStep V sigSelect s else s
      out.1 = iter^[out.2] st ∧
        (∀ t < out.2, !(iter^[t] st).stream.isEmpty ∨ N < (iter^[t] st).dim) ∧
        out.1.stream = [] ∧ out.1.dim ≤ N ∧ GSCSPInvariant V k w out.1 ∧
        out.2 ≤ st.dim + st.stream.length - N ∧
        out.1.dim + out.1.stream.length ≤ st.dim + st.stream.length ∧
        out.1.rotCount + out.1.stream.length * (2 * N + k - 1) + out.1.dim * (N + k) ≤
          st.rotCount + st.stream.length * (2 * N + k - 1) + st.dim * (N + k) ∧
        out.1.rotCount + (out.1.dim + out.1.stream.length) * (2 * N + k - 1) ≤
          st.rotCount + (st.dim + st.stream.length) * (2 * N + k - 1) := by
  intro st
  induction hm : st.dim + st.stream.length using Nat.strong_induction_on generalizing st with
  | _ m ih =>
    intro hinv
    rw [gscspRun.eq_def]; dsimp only
    split_ifs with hstep hdec
    · obtain ⟨hinv', hdec', hpot1, hpot2⟩ :=
        gscspStep_invariant_aux V sigSelect hk hw hinv hstep
      obtain ⟨heq_it, hpre, hst0, hdim0, hinv0, hsteps0, hlen0, hrun1, hrun2⟩ :=
        ih _ (hm ▸ hdec') (gscspStep V sigSelect st) rfl hinv'
      have hN_st : N < st.dim := hstep.elim (fun h ↦ by rw [hinv.2.2.2.2.1 h]; omega) id
      have hiter : (if !st.stream.isEmpty ∨ N < st.dim then gscspStep V sigSelect st else st) =
          gscspStep V sigSelect st := ite_eq_left_iff.mpr fun h ↦ absurd hstep h
      refine ⟨?_, ?_, hst0, hdim0, hinv0, by omega, hlen0.trans (hm ▸ hdec'.le),
        hrun1.trans hpot1, hrun2.trans (hm ▸ hpot2)⟩
      · dsimp only; rw [Function.iterate_succ_apply, hiter]; exact heq_it
      · intro t ht; cases t with
        | zero => simpa using hstep
        | succ t =>
          rw [Function.iterate_succ_apply, hiter]; exact hpre t (Nat.lt_of_succ_lt_succ ht)
    · exact False.elim (hdec (gscspStep_invariant V sigSelect hk hw hinv hstep).2)
    · have hnot := not_or.mp hstep
      exact ⟨rfl, fun _ ht ↦ absurd ht (Nat.not_lt_zero _),
        by simpa [Bool.not_eq_true, List.isEmpty_iff] using hnot.1,
        not_lt.mp hnot.2, hinv, Nat.zero_le _, hm ▸ le_rfl, le_rfl, hm ▸ le_rfl⟩

private lemma gscspStateAt_eq_iterate {M N : ℕ} (V : Matrix (Fin M) (Fin N) ℝ)
    (sigSelect : ∀ {K : ℕ}, Matrix (Fin K) (Fin N) ℝ → (Fin K → ℝ) → (Fin K → ℝ) → PruneSign)
    (k : ℕ) (perm : Equiv.Perm (Fin M)) (w : Fin M → ℝ) (t : ℕ) :
    gscspStateAt V sigSelect k perm w t =
      (fun s : GSCSPState M N ↦
        if !s.stream.isEmpty ∨ N < s.dim then gscspStep V sigSelect s else s)^[t]
        (gscspInit V k perm w) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [gscspStateAt_succ, Function.iterate_succ_apply', ← ih]

/-- Connection between `gscspAlgorithm`, `gscspGivensRotationCount`, and `gscspStateAt` at
`gscspAlgorithmSteps`. -/
theorem gscspAlgorithm_eq_gscspStateAt {M N : ℕ} (V : Matrix (Fin M) (Fin N) ℝ)
    (sigSelect : ∀ {K : ℕ}, Matrix (Fin K) (Fin N) ℝ → (Fin K → ℝ) → (Fin K → ℝ) → PruneSign)
    {k : ℕ} (hk : 1 ≤ k) (perm : Equiv.Perm (Fin M)) {w : Fin M → ℝ} (hw : ∀ m, 0 < w m) :
    let T := gscspAlgorithmSteps V sigSelect hk perm w
    let st := gscspStateAt V sigSelect k perm w T
    gscspAlgorithm V sigSelect hk perm w =
      (Finset.univ.image st.activeIdx,
        fun m ↦ if m ∈ Finset.univ.image st.activeIdx then st.wCurr m else 0) ∧
      gscspGivensRotationCount V sigSelect hk perm w = st.rotCount ∧
      (∀ t < T, !(gscspStateAt V sigSelect k perm w t).stream.isEmpty ∨
        N < (gscspStateAt V sigSelect k perm w t).dim) ∧
      st.stream = [] ∧ st.dim ≤ N := by
  obtain ⟨heq_it, hpre, hstr0, hdim0, _⟩ :=
    gscspRun_spec_aux V sigSelect hk hw (gscspInit V k perm w) (gscspInit_invariant V k perm hw)
  have hst_eq : (gscspRun V sigSelect (gscspInit V k perm w)).1 =
      gscspStateAt V sigSelect k perm w (gscspAlgorithmSteps V sigSelect hk perm w) := by
    rw [heq_it, ← gscspStateAt_eq_iterate]; rfl
  refine ⟨by dsimp only [gscspAlgorithm]; rw [hst_eq], by simp [gscspGivensRotationCount, hst_eq],
    fun t ht ↦ by simpa [gscspStateAt_eq_iterate] using hpre t ht,
    by simpa [hst_eq] using hstr0, by simpa [hst_eq] using hdim0⟩

/-- Exact characterization of `gscspAlgorithmSteps` as the first index where `gscspStateAt`
terminates. -/
theorem gscspAlgorithmSteps_eq_of_done {M N : ℕ} (V : Matrix (Fin M) (Fin N) ℝ)
    (sigSelect : ∀ {K : ℕ}, Matrix (Fin K) (Fin N) ℝ → (Fin K → ℝ) → (Fin K → ℝ) → PruneSign)
    {k : ℕ} (hk : 1 ≤ k) (perm : Equiv.Perm (Fin M)) {w : Fin M → ℝ} (hw : ∀ m, 0 < w m)
    {T : ℕ} (hpre : ∀ t < T, !(gscspStateAt V sigSelect k perm w t).stream.isEmpty ∨
      N < (gscspStateAt V sigSelect k perm w t).dim)
    (hstr : (gscspStateAt V sigSelect k perm w T).stream = [])
    (hdim : (gscspStateAt V sigSelect k perm w T).dim ≤ N) :
    gscspAlgorithmSteps V sigSelect hk perm w = T := by
  obtain ⟨_, _, hpre₀, hstr₀, hdim₀⟩ := gscspAlgorithm_eq_gscspStateAt V sigSelect hk perm hw
  refine le_antisymm ?_ ?_
  · by_contra hlt; have hs := hpre₀ T (Nat.lt_of_not_ge hlt); simp [hstr, not_lt.mpr hdim] at hs
  · by_contra hlt; have hs := hpre _ (Nat.lt_of_not_ge hlt); simp [hstr₀, not_lt.mpr hdim₀] at hs

/-- Main correctness, full QR invariant, and $M - N$ iteration bound of `gscspAlgorithm`
(`contents.tex:292-295`): for $\mathbf{w} > \mathbf{0}$ and $k \geq 1$, `gscspAlgorithm`
terminates in at most $M - N$ steps and outputs $(S, \mathbf{w}_{\mathrm{out}})$ with
$\lvert S \rvert \leq N$, strict positivity on $S$, zeros off $S$, moment conservation
$\mathbf{V}^T \mathbf{w}_{\mathrm{out}} = \mathbf{V}^T \mathbf{w}$, and a valid full QR
factorization of the output active submatrix. -/
theorem gscspAlgorithm_spec {M N : ℕ} (V : Matrix (Fin M) (Fin N) ℝ)
    (sigSelect : ∀ {K : ℕ}, Matrix (Fin K) (Fin N) ℝ → (Fin K → ℝ) → (Fin K → ℝ) → PruneSign)
    {k : ℕ} (hk : 1 ≤ k) (perm : Equiv.Perm (Fin M)) {w : Fin M → ℝ} (hw : ∀ m, 0 < w m) :
    let res := gscspAlgorithm V sigSelect hk perm w
    let finalSt := (gscspRun V sigSelect (gscspInit V k perm w)).1
    res.1.card ≤ N ∧ (∀ s ∈ res.1, 0 < res.2 s) ∧ (∀ s ∉ res.1, res.2 s = 0) ∧
      Vᵀ *ᵥ res.2 = Vᵀ *ᵥ w ∧ gscspAlgorithmSteps V sigSelect hk perm w ≤ M - N ∧
      IsFullQRFactorization (V.submatrix finalSt.activeIdx id) finalSt.Q finalSt.R ∧
      finalSt.dim ≤ N ∧ finalSt.stream = [] ∧ Function.Injective finalSt.activeIdx := by
  obtain ⟨_, _, hstr0, hdim0, hinv0, hsteps, _⟩ :=
    gscspRun_spec_aux V sigSelect hk hw (gscspInit V k perm w) (gscspInit_invariant V k perm hw)
  have hlen_init : (gscspInit V k perm w).dim + (gscspInit V k perm w).stream.length = M := by
    rw [gscspInit_dim, gscspInit_stream, List.length_drop, List.length_ofFn]; omega
  rcases hinv0 with ⟨hQR0, hinj0, _, _, _, _, hpos0, _, hmom0⟩
  set out := (gscspRun V sigSelect (gscspInit V k perm w)).1
  refine ⟨Finset.card_image_le.trans (by rw [Finset.card_fin]; exact hdim0), ?_,
    fun s hs ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hs,
    by dsimp only [gscspAlgorithm]; simpa [hstr0] using hmom0,
    by simpa [gscspAlgorithmSteps, hlen_init] using hsteps, hQR0, hdim0, hstr0, hinj0⟩
  intro s hs; have hs' : s ∈ Finset.univ.image out.activeIdx := hs
  change 0 < if s ∈ Finset.univ.image out.activeIdx then out.wCurr s else 0
  rw [ite_eq_left_iff.mpr fun h ↦ absurd hs' h]
  rcases Finset.mem_image.mp hs' with ⟨i, _, rfl⟩; exact hpos0 i

end GSCSPAlgorithmAndInvariant

/-! ### 3. Equivalence Between `gscspAlgorithm` and `scspAlgorithm` (`k = 1`) -/

section GSCSPEquivalenceWithSCSP

private lemma zeroExtendSubvec_reindex' {K₁ K₂ M : ℕ} (e : Fin K₁ ≃ Fin K₂)
    (idx : Fin K₂ → Fin M) (n : Fin K₂ → ℝ) :
    zeroExtendSubvec (idx ∘ e) (n ∘ e) = zeroExtendSubvec idx n := by
  ext m; simp only [zeroExtendSubvec_apply, Function.comp_apply]
  exact Equiv.sum_comp e (fun t ↦ if idx t = m then n t else 0)

private lemma rank_submatrix_equiv {K N : ℕ} (A : Matrix (Fin K) (Fin N) ℝ)
    (e : Equiv.Perm (Fin K)) : (A.submatrix e id).rank = A.rank := by
  refine le_antisymm (Matrix.rank_submatrix_le A e id) ?_
  conv_lhs => rw [show A = (A.submatrix e id).submatrix e.symm id by ext i j; simp]
  exact Matrix.rank_submatrix_le (A.submatrix e id) e.symm id

private lemma gscspRepairZeroes_single_cons {M N : ℕ} (V : Matrix (Fin M) (Fin N) ℝ)
    {st : GSCSPState M N} {jRem : Fin st.dim} {iNew : Fin M} {tail : List (Fin M)}
    (hstr : st.stream = iNew :: tail) (hN : N < st.dim)
    (hz0 : st.wCurr (st.activeIdx jRem) = 0)
    (hne : ∀ j : Fin st.dim, j ≠ jRem → st.wCurr (st.activeIdx j) ≠ 0)
    (hiNew : st.wCurr iNew ≠ 0) :
    let qr := givensRowReplaceQR hN st.Q st.R jRem (V iNew)
    let rotLen := (givensDowndateRotations st.Q st.R jRem).length +
      (givensUpdateRotations hN st.Q st.R jRem (V iNew)).length
    gscspRepairZeroes V st =
      ⟨st.dim, Function.update st.activeIdx jRem iNew, qr.1, qr.2,
        st.wCurr, tail, st.rotCount + rotLen⟩ := by
  obtain ⟨j0, hj0, heq⟩ := gscspRepairZeroes_cons_step V hstr hN ⟨jRem, hz0⟩
  have hjeq : j0 = jRem := by_contra fun h ↦ hne j0 h hj0
  subst hjeq; rw [heq]
  refine gscspRepairZeroes_of_forall_ne_zero V fun (j : Fin st.dim) ↦ ?_
  dsimp only; by_cases hj : j = j0
  · rw [hj, Function.update_self]; exact hiNew
  · rw [Function.update_of_ne hj]; exact hne j hj

private lemma gscspRepairZeroes_single_nil {M N : ℕ} (V : Matrix (Fin M) (Fin N) ℝ)
    {st : GSCSPState M N} {jRem : Fin st.dim} (hstr : st.stream = [])
    (hz0 : st.wCurr (st.activeIdx jRem) = 0)
    (hne : ∀ j : Fin st.dim, j ≠ jRem → st.wCurr (st.activeIdx j) ≠ 0) :
    let qr := givensRowDowndate st.Q st.R jRem
    let rotLen := (givensDowndateRotations st.Q st.R jRem).length
    let del := gscspDelIdx jRem
    gscspRepairZeroes V st =
      ⟨st.dim - 1, st.activeIdx ∘ del, qr.1.submatrix del del, qr.2.submatrix del id,
        st.wCurr, [], st.rotCount + rotLen⟩ := by
  obtain ⟨j0, hj0, heq⟩ := gscspRepairZeroes_nil_step V hstr ⟨jRem, hz0⟩
  have hjeq : j0 = jRem := by_contra fun h ↦ hne j0 h hj0
  subst hjeq; rw [heq]
  exact gscspRepairZeroes_of_forall_ne_zero V fun (i : Fin (st.dim - 1)) ↦
    hne _ ((mem_range_gscspDelIdx_iff j0 _).mp ⟨i, rfl⟩)

/-- One-step uniqueness formula for `gscspStep` with `minNormSigSelect` when $k = 1$,
$\mathrm{dim} = N + 1$, $\mathrm{rank}(\mathbf{V}_{S\ast}) = N$, and the minimum-ratio selection
has a unique minimizer `m₀` (`contents.tex:292-295, 356-364`, `supp_content.tex:20-56`). When
`stream = iNew :: tail`, `gscspStep` executes one `givensRowReplaceQR` (`givensRowUpDowndate`,
$2N$ Givens rotations) leaving `dim = N + 1`; when `stream = []`, it executes one
`givensRowDowndate` ($N$ Givens rotations) reducing `dim` to $N$. -/
theorem gscspStep_eq_of_unique {M N : ℕ} (V : Matrix (Fin M) (Fin N) ℝ)
    {st : GSCSPState M N} (hinj : Function.Injective st.activeIdx)
    (hdim : st.dim = N + 1)
    (hQR : IsFullQRFactorization (V.submatrix st.activeIdx id) st.Q st.R)
    (hrank : (V.submatrix (st.activeIdx ∘ Fin.cast hdim.symm) id).rank = N)
    (hw : ∀ i : Fin (N + 1), 0 < st.wCurr (st.activeIdx (i.cast hdim.symm)))
    (hstr_pos : ∀ m ∈ st.stream, 0 < st.wCurr m)
    (hdisj : Disjoint (Finset.univ.image st.activeIdx) st.stream.toFinset)
    {n₀ : Fin (N + 1) → ℝ} (hn₀_ne : n₀ ≠ 0)
    (hn₀_ker : (V.submatrix (st.activeIdx ∘ Fin.cast hdim.symm) id)ᵀ *ᵥ n₀ = 0)
    {m₀ : Fin (N + 1)} (hm₀_ne : n₀ m₀ ≠ 0)
    (hlt : ∀ j : Fin (N + 1), j ≠ m₀ → n₀ j ≠ 0 →
      st.wCurr (st.activeIdx (m₀.cast hdim.symm)) / |n₀ m₀| <
        st.wCurr (st.activeIdx (j.cast hdim.symm)) / |n₀ j|) :
    let idx : Fin (N + 1) → Fin M := st.activeIdx ∘ Fin.cast hdim.symm
    let wNew := st.wCurr - (st.wCurr (idx m₀) / n₀ m₀) • zeroExtendSubvec idx n₀
    let next := gscspStep V minNormSigSelect st
    let jRem : Fin st.dim := m₀.cast hdim.symm
    next.wCurr = wNew ∧
      next.wCurr (idx m₀) = 0 ∧
      (∀ j : Fin (N + 1), j ≠ m₀ → 0 < next.wCurr (idx j)) ∧
      Finset.univ.image next.activeIdx =
        (Finset.univ.image st.activeIdx).erase (idx m₀) ∪ (st.stream.take 1).toFinset ∧
      next.stream = st.stream.drop 1 ∧
      (∀ (iNew : Fin M) (tail : List (Fin M)), st.stream = iNew :: tail →
        next.dim = N + 1 ∧
        next.rotCount = st.rotCount + 2 * N ∧
        next.stream = tail ∧
        ∀ hdim' : next.dim = st.dim,
          next.activeIdx ∘ Fin.cast hdim'.symm = Function.update st.activeIdx jRem iNew ∧
          next.Q.submatrix (Fin.cast hdim'.symm) (Fin.cast hdim'.symm) =
            (givensRowReplaceQR (by omega : N < st.dim) st.Q st.R jRem (V iNew)).1 ∧
          next.R.submatrix (Fin.cast hdim'.symm) id =
            (givensRowReplaceQR (by omega : N < st.dim) st.Q st.R jRem (V iNew)).2) ∧
      (st.stream = [] →
        next.dim = N ∧
        next.rotCount = st.rotCount + N ∧
        next.stream = [] ∧
        ∀ hdim' : next.dim = st.dim - 1,
          next.activeIdx ∘ Fin.cast hdim'.symm = st.activeIdx ∘ gscspDelIdx jRem ∧
          next.Q.submatrix (Fin.cast hdim'.symm) (Fin.cast hdim'.symm) =
            (givensRowDowndate st.Q st.R jRem).1.submatrix
              (gscspDelIdx jRem) (gscspDelIdx jRem) ∧
          next.R.submatrix (Fin.cast hdim'.symm) id =
            (givensRowDowndate st.Q st.R jRem).2.submatrix (gscspDelIdx jRem) id) := by
  classical
  have hN : N < st.dim := by omega
  let e : Fin (N + 1) ≃ Fin st.dim := finCongr hdim.symm
  have he_symm_cast : ∀ i : Fin st.dim, (e.symm i).cast hdim.symm = i := e.apply_symm_apply
  let idx : Fin (N + 1) → Fin M := st.activeIdx ∘ Fin.cast hdim.symm
  let n_raw := qrCokernelVec st.Q ⟨N, hN⟩
  have hn_spec := qrCokernelVec_mem_ker_transpose hQR (q := ⟨N, hN⟩) le_rfl
  have hn_ne_raw : n_raw ≠ 0 := hn_spec.2.2
  let n₁ : Fin (N + 1) → ℝ := n_raw ∘ e
  have hn₁_ne : n₁ ≠ 0 := fun h ↦ hn_ne_raw (funext fun i ↦ by
    simpa [n₁] using congrFun h (e.symm i))
  have hidx_e : idx = st.activeIdx ∘ ⇑e := rfl
  have hn₁_ker : (V.submatrix idx id)ᵀ *ᵥ n₁ = 0 := by
    rw [← transpose_mulVec_zeroExtendSubvec, hidx_e, zeroExtendSubvec_reindex',
      transpose_mulVec_zeroExtendSubvec, hn_spec.1]
  obtain ⟨α, hα_eq⟩ := exists_smul_eq_of_rank_eq hrank hn₀_ne hn₀_ker hn₁_ker
  have hα_ne : α ≠ 0 := fun hα ↦ hn₁_ne (by simp [hα_eq, hα])
  have hn_raw_eq : ∀ i : Fin (N + 1), n_raw (e i) = α * n₀ i := fun i ↦ by
    simpa [n₁, Pi.smul_apply, smul_eq_mul] using congrFun hα_eq i
  let jRem : Fin st.dim := e m₀
  have hm_n : n_raw jRem = α * n₀ m₀ := hn_raw_eq m₀
  have hm_idx : st.activeIdx jRem = idx m₀ := rfl
  have hw_nn_raw : ∀ i : Fin st.dim, 0 ≤ (st.wCurr ∘ st.activeIdx) i := fun i ↦ by
    simpa only [Function.comp_apply, he_symm_cast] using (hw (e.symm i)).le
  have hlt_raw : ∀ k ∈ posKernelIndices n_raw ∪ negKernelIndices n_raw, k ≠ jRem →
      (st.wCurr ∘ st.activeIdx) jRem / |n_raw jRem| <
        (st.wCurr ∘ st.activeIdx) k / |n_raw k| := fun k hk hkne ↦ by
    let j := e.symm k
    have hnj_eq : n_raw k = α * n₀ j := (congrArg n_raw (e.apply_symm_apply k)).symm.trans
      (hn_raw_eq j)
    have hnj_ne : n₀ j ≠ 0 := fun h0 ↦
      mem_posKernelIndices_union_negKernelIndices.mp hk (by rw [hnj_eq, h0, mul_zero])
    simp only [Function.comp_apply, hm_idx, show st.activeIdx k = idx j from
      congrArg st.activeIdx (he_symm_cast k).symm, hm_n, hnj_eq, abs_mul, mul_comm |α|,
      div_mul_eq_div_div]
    exact div_lt_div_of_pos_right
      (hlt j (fun h ↦ hkne ((e.apply_symm_apply k).symm.trans (congrArg e h))) hnj_ne)
      (abs_pos.mpr hα_ne)
  have hsel := selectPruneStep_minNormSigSelect_eq_of_lt (V.submatrix st.activeIdx id)
    hw_nn_raw hn_ne_raw (mem_posKernelIndices_union_negKernelIndices.mpr
      (by rw [hm_n]; exact mul_ne_zero hα_ne hm₀_ne)) hlt_raw
  let c_raw := selectPruneStep minNormSigSelect (V.submatrix st.activeIdx id)
    (st.wCurr ∘ st.activeIdx) n_raw hn_ne_raw
  let wNew := st.wCurr - (st.wCurr (idx m₀) / n₀ m₀) • zeroExtendSubvec idx n₀
  have hwNew_eq : st.wCurr - c_raw • zeroExtendSubvec st.activeIdx n_raw = wNew := by
    have hz_eq : zeroExtendSubvec st.activeIdx n_raw = α • zeroExtendSubvec idx n₀ := by
      rw [hidx_e, ← zeroExtendSubvec_reindex' e st.activeIdx n_raw]
      ext m; simp only [zeroExtendSubvec_apply, Function.comp_apply, Pi.smul_apply, smul_eq_mul,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun s _ ↦ by rw [hn_raw_eq s]; split_ifs <;> simp
    have hc_eq : c_raw = st.wCurr (idx m₀) / (α * n₀ m₀) := by
      dsimp only [c_raw]; rw [hsel.1, Function.comp_apply, hm_idx, hm_n]
    dsimp only [wNew]; rw [hz_eq, smul_smul, hc_eq]; congr 2; field_simp [hα_ne, hm₀_ne]
  have hw_idx_zero : wNew (idx m₀) = 0 := by
    rw [← hwNew_eq, ← hm_idx, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      zeroExtendSubvec_apply_idx hinj]; exact hsel.2.1
  have hw_idx_pos : ∀ j : Fin (N + 1), j ≠ m₀ → 0 < wNew (idx j) := fun j hj ↦ by
    change 0 < wNew (st.activeIdx (e j))
    rw [← hwNew_eq, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, zeroExtendSubvec_apply_idx hinj]
    exact hsel.2.2 (e j) (fun h ↦ hj (e.injective h)) (hw j)
  have hw_raw_ne : ∀ j : Fin st.dim, j ≠ jRem → wNew (st.activeIdx j) ≠ 0 := fun j hj ↦ by
    have hp := hw_idx_pos (e.symm j)
      (fun h ↦ hj ((e.apply_symm_apply j).symm.trans (congrArg e h)))
    dsimp only [idx, Function.comp_apply] at hp; rw [he_symm_cast j] at hp; exact hp.ne'
  let st₀ : GSCSPState M N := ⟨st.dim, st.activeIdx, st.Q, st.R, wNew, st.stream, st.rotCount⟩
  have hstep_eq : gscspStep V minNormSigSelect st = gscspRepairZeroes V st₀ := by
    simp [gscspStep, hN, n_raw, hn_ne_raw, c_raw, hwNew_eq, st₀]
  have hcons_eval : ∀ (iNew : Fin M) (tail : List (Fin M)), st.stream = iNew :: tail →
      gscspStep V minNormSigSelect st =
        ⟨st.dim, Function.update st.activeIdx jRem iNew,
          (givensRowReplaceQR hN st.Q st.R jRem (V iNew)).1,
          (givensRowReplaceQR hN st.Q st.R jRem (V iNew)).2, wNew, tail,
          st.rotCount + ((givensDowndateRotations st.Q st.R jRem).length +
            (givensUpdateRotations hN st.Q st.R jRem (V iNew)).length)⟩ := by
    intro iNew tail hstr
    have hiNew_not : iNew ∉ Set.range idx := fun ⟨j, hj⟩ ↦
      Finset.disjoint_right.mp hdisj (List.mem_toFinset.mpr (by simp [hstr]))
        (Finset.mem_image.mpr ⟨e j, Finset.mem_univ _, hj⟩)
    have hw_iNew : wNew iNew ≠ 0 := by
      dsimp only [wNew]; rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        zeroExtendSubvec_apply_of_notMem_range hiNew_not, mul_zero, sub_zero]
      exact (hstr_pos iNew (by simp [hstr])).ne'
    exact hstep_eq ▸
      gscspRepairZeroes_single_cons V (st := st₀) hstr hN hw_idx_zero hw_raw_ne hw_iNew
  have hnil_eval : st.stream = [] →
      gscspStep V minNormSigSelect st =
        ⟨st.dim - 1, st.activeIdx ∘ gscspDelIdx jRem,
          (givensRowDowndate st.Q st.R jRem).1.submatrix (gscspDelIdx jRem) (gscspDelIdx jRem),
          (givensRowDowndate st.Q st.R jRem).2.submatrix (gscspDelIdx jRem) id,
          wNew, [], st.rotCount + (givensDowndateRotations st.Q st.R jRem).length⟩ :=
    fun hstr ↦ hstep_eq ▸ gscspRepairZeroes_single_nil V (st := st₀) hstr hw_idx_zero hw_raw_ne
  have hnext_wCurr : (gscspStep V minNormSigSelect st).wCurr = wNew := by
    rw [hstep_eq, gscspRepairZeroes_wCurr]
  refine ⟨hnext_wCurr, hnext_wCurr ▸ hw_idx_zero,
    fun j hj ↦ hnext_wCurr ▸ hw_idx_pos j hj, ?_, ?_, ?_, ?_⟩
  · cases hstr : st.stream with
    | cons iNew tail =>
      rw [hcons_eval iNew tail hstr]; ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_erase,
        List.take_succ_cons, List.take_zero, List.mem_toFinset, List.mem_singleton]
      refine ⟨?_, ?_⟩
      · rintro ⟨j, rfl⟩
        by_cases hj : j = jRem
        · subst hj; right; simp
        · left; refine ⟨fun h ↦ hj (hinj ?_), j, by simp [hj]⟩
          simpa [hj] using h.trans hm_idx.symm
      · rintro (⟨hxne, j, rfl⟩ | rfl)
        · have hne : j ≠ jRem := fun h ↦ hxne ((congrArg st.activeIdx h).trans hm_idx)
          exact ⟨j, by simp [hne]⟩
        · exact ⟨jRem, by simp⟩
    | nil =>
      rw [hnil_eval hstr]; ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_erase,
        List.take_nil, List.toFinset_nil, Finset.notMem_empty, or_false]
      refine ⟨?_, ?_⟩
      · rintro ⟨i, rfl⟩
        exact ⟨fun h ↦ (mem_range_gscspDelIdx_iff jRem _).mp ⟨i, rfl⟩ (hinj h),
          gscspDelIdx jRem i, rfl⟩
      · rintro ⟨hxne, j, rfl⟩
        obtain ⟨i, hi⟩ := (mem_range_gscspDelIdx_iff jRem j).mpr (fun h ↦ hxne (congrArg _ h))
        exact ⟨i, congrArg st.activeIdx hi⟩
  · cases hstr : st.stream with
    | cons iNew tail => rw [hcons_eval iNew tail hstr]; simp
    | nil => rw [hnil_eval hstr]; simp
  · intro iNew tail hstr; rw [hcons_eval iNew tail hstr]
    exact ⟨hdim, by simp [show (givensDowndateRotations st.Q st.R jRem).length +
        (givensUpdateRotations hN st.Q st.R jRem (V iNew)).length = 2 * N by
      rw [(givensDowndateRotations_spec st.Q st.R jRem).1,
        (givensUpdateRotations_spec hN st.Q st.R jRem (V iNew)).1, hdim]; omega],
      rfl, fun _ ↦ ⟨rfl, rfl, rfl⟩⟩
  · intro hstr; rw [hnil_eval hstr]
    exact ⟨by simp [hdim], by simp [show (givensDowndateRotations st.Q st.R jRem).length = N by
      rw [(givensDowndateRotations_spec st.Q st.R jRem).1, hdim]; omega],
      rfl, fun _ ↦ ⟨rfl, rfl, rfl⟩⟩

private lemma gscsp_scsp_trace_of_unique {M N : ℕ} (V : Matrix (Fin M) (Fin N) ℝ)
    (perm : Equiv.Perm (Fin M)) {w : Fin M → ℝ} (hw : ∀ m, 0 < w m)
    (hunique : ∀ j : ℕ, j < M - N →
      let st := scspStateAt V minNormSigSelect 1 perm w j
      ∀ hlen : st.active.length = N + 1,
        let idx : Fin (N + 1) → Fin M := st.active.get ∘ Fin.cast hlen.symm
        (V.submatrix idx id).rank = N ∧
          ∃ (n₀ : Fin (N + 1) → ℝ) (m₀ : Fin (N + 1)), n₀ ≠ 0 ∧
            (V.submatrix idx id)ᵀ *ᵥ n₀ = 0 ∧ n₀ m₀ ≠ 0 ∧
            ∀ i : Fin (N + 1), i ≠ m₀ → n₀ i ≠ 0 →
              st.wCurr (idx m₀) / |n₀ m₀| < st.wCurr (idx i) / |n₀ i|) :
    (∀ j : ℕ, j ≤ M - N →
      let s := scspStateAt V minNormSigSelect 1 perm w j
      let g := gscspStateAt V minNormSigSelect 1 perm w j
      g.dim = s.active.length ∧
        Finset.univ.image g.activeIdx = s.active.toFinset ∧
        g.wCurr = s.wCurr ∧
        g.stream = s.stream ∧
        (N < M → j ≤ M - N - 1 → g.rotCount = j * (2 * N)) ∧
        (N < M → j = M - N → g.rotCount = (M - N - 1) * (2 * N) + N) ∧
        (M ≤ N → g.rotCount = 0)) ∧
      gscspAlgorithmSteps V minNormSigSelect (le_refl 1) perm w = M - N ∧
      scspAlgorithmSteps V minNormSigSelect (le_refl 1) perm w = M - N ∧
      gscspAlgorithm V minNormSigSelect (le_refl 1) perm w =
        scspAlgorithm V minNormSigSelect (le_refl 1) perm w ∧
      gscspGivensRotationCount V minNormSigSelect (le_refl 1) perm w =
        if N < M then (M - N - 1) * (2 * N) + N else 0 := by
  classical
  obtain ⟨hscsp_steps, hscsp_alg, hscsp_trace, hscsp_str, hscsp_len⟩ :=
    scspAlgorithm_exact_steps_of_unique V perm hw hunique
  have htrace : ∀ j : ℕ, j ≤ M - N →
      let s := scspStateAt V minNormSigSelect 1 perm w j
      let g := gscspStateAt V minNormSigSelect 1 perm w j
      g.dim = s.active.length ∧ Finset.univ.image g.activeIdx = s.active.toFinset ∧
        g.wCurr = s.wCurr ∧ g.stream = s.stream ∧
        (N < M → j ≤ M - N - 1 → g.rotCount = j * (2 * N)) ∧
        (N < M → j = M - N → g.rotCount = (M - N - 1) * (2 * N) + N) ∧
        (M ≤ N → g.rotCount = 0) := by
    intro j hj
    induction j with
    | zero =>
      have h0_eq := gscspInit_toSCSPState V 1 perm w
      refine ⟨?_, ?_, by simp, by simp, fun _ _ ↦ by simp, fun _ _ ↦ by omega, fun _ ↦ rfl⟩
      · simp
      · rw [gscspStateAt_zero, scspStateAt_zero, ← h0_eq, toSCSPState_active]
        ext m; simp only [Finset.mem_image, Finset.mem_univ, true_and,
          List.mem_toFinset, List.mem_ofFn]
    | succ j ih =>
      have hj_lt : j < M - N := by omega
      have hNM : N < M := by omega
      have hlast_cases : (j + 1 ≤ M - N - 1 ∧ 1 ≤ M - (N + 1 + j) ∧ j + 1 < M - N) ∨
          (j + 1 = M - N ∧ M - N - 1 = j ∧ M ≤ N + 1 + j) := by omega
      obtain ⟨hdim_j, hset_j, hw_j, hstr_j, hrot_le, _, _⟩ := ih hj_lt.le
      obtain ⟨hlen_s, hstr_s⟩ := hscsp_trace j hj_lt
      have hdim_j' : (gscspStateAt V minNormSigSelect 1 perm w j).dim = N + 1 :=
        hdim_j.trans hlen_s
      rcases scspInvariant_iff.mp (scspLoop_invariant V minNormSigSelect (le_refl 1) perm hw j)
        with ⟨hnodup_s, _, _, _, hpos_s, _, _⟩
      rcases gscspLoop_invariant V minNormSigSelect (le_refl 1) perm hw j
        with ⟨hQR_g, hinj_g, _, hdisj_g, _, _, hpos_g, hstr_pos_g, _⟩
      obtain ⟨hrank_s, n_s, m_s, hn_s_ne, hn_s_ker, hm_s_ne, hlt_s⟩ := hunique j hj_lt hlen_s
      let s := scspStateAt V minNormSigSelect 1 perm w j
      let g := gscspStateAt V minNormSigSelect 1 perm w j
      let idx₁ : Fin (N + 1) → Fin M := s.active.get ∘ Fin.cast hlen_s.symm
      let idx₂ : Fin (N + 1) → Fin M := g.activeIdx ∘ Fin.cast hdim_j'.symm
      have hidx₂ : Function.Injective idx₂ := hinj_g.comp (Fin.cast_injective _)
      have hrange_eq : Set.range idx₁ = Set.range idx₂ := by
        ext m
        have h1 : m ∈ Set.range idx₁ ↔ m ∈ s.active.toFinset := by
          simp only [idx₁, Set.mem_range, Function.comp_apply, List.mem_toFinset]
          refine ⟨fun ⟨i, hi⟩ ↦ hi ▸ List.get_mem _ _, fun hm ↦ ?_⟩
          obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hm; exact ⟨i.cast hlen_s, by simp⟩
        have h2 : m ∈ Set.range idx₂ ↔ m ∈ Finset.univ.image g.activeIdx := by
          simp only [idx₂, Set.mem_range, Function.comp_apply, Finset.mem_image,
            Finset.mem_univ, true_and]
          exact ⟨fun ⟨i, hi⟩ ↦ ⟨_, hi⟩, fun ⟨i, hi⟩ ↦ ⟨i.cast hdim_j', by simpa using hi⟩⟩
        rw [h1, h2, hset_j]
      have hex : ∀ i : Fin (N + 1), ∃ t : Fin (N + 1), idx₁ t = idx₂ i := fun i ↦
        Set.mem_range.mp (hrange_eq ▸ Set.mem_range_self i)
      let perm_e : Equiv.Perm (Fin (N + 1)) := Equiv.ofBijective (fun i ↦ (hex i).choose)
        (Finite.injective_iff_bijective.mp fun a b hab ↦
          hidx₂ (by rw [← (hex a).choose_spec, ← (hex b).choose_spec, hab]))
      have he_eq : ∀ i, idx₁ (perm_e i) = idx₂ i := fun i ↦ (hex i).choose_spec
      have hrank_g : (V.submatrix idx₂ id).rank = N := by
        rw [show V.submatrix idx₂ id = (V.submatrix idx₁ id).submatrix perm_e id from by
          ext i col; simp [he_eq], rank_submatrix_equiv, hrank_s]
      let n_g : Fin (N + 1) → ℝ := n_s ∘ perm_e
      let m_g : Fin (N + 1) := perm_e.symm m_s
      have hn_g_ne : n_g ≠ 0 := fun h ↦ hn_s_ne (funext fun i ↦ by
        simpa [n_g] using congrFun h (perm_e.symm i))
      have hidx_e : idx₂ = idx₁ ∘ ⇑perm_e := funext fun i ↦ (he_eq i).symm
      have hn_g_ker : (V.submatrix idx₂ id)ᵀ *ᵥ n_g = 0 := by
        rw [← transpose_mulVec_zeroExtendSubvec, hidx_e, zeroExtendSubvec_reindex',
          transpose_mulVec_zeroExtendSubvec, hn_s_ker]
      have hm_n_eq : n_g m_g = n_s m_s := congrArg n_s (perm_e.apply_symm_apply m_s)
      have hm_idx_eq : idx₂ m_g = idx₁ m_s := by rw [← he_eq m_g]; simp [m_g]
      have hlt_g : ∀ i : Fin (N + 1), i ≠ m_g → n_g i ≠ 0 →
          g.wCurr (idx₂ m_g) / |n_g m_g| < g.wCurr (idx₂ i) / |n_g i| := fun i hi hni ↦ by
        rw [hw_j, hm_idx_eq, (he_eq i).symm, hm_n_eq]
        exact hlt_s (perm_e i)
          (fun h ↦ hi ((perm_e.symm_apply_apply i).symm.trans (congrArg perm_e.symm h))) hni
      rcases gscspStep_eq_of_unique V hinj_g hdim_j' hQR_g hrank_g
        (fun i ↦ hpos_g (i.cast hdim_j'.symm)) (fun m hm ↦ by rw [hstr_pos_g m hm]; exact hw m)
        hdisj_g hn_g_ne hn_g_ker (hm_n_eq ▸ hm_s_ne) hlt_g
        with ⟨hg_w, hg_w0, hg_wpos, hg_img, hg_str, hg_cons, hg_nil⟩
      rcases scspStep_eq_of_unique V hnodup_s hlen_s hrank_s
        (fun i ↦ hpos_s _ (List.get_mem _ _)) hn_s_ne hn_s_ker hm_s_ne hlt_s
        with ⟨hs_w, hs_flt, hs_act, hs_str, _, _⟩
      have hsucc_g : gscspStateAt V minNormSigSelect 1 perm w (j + 1) =
          gscspStep V minNormSigSelect g :=
        gscspStateAt_succ_of_step _ _ _ _ _ (Or.inr (hdim_j' ▸ Nat.lt_succ_self N))
      have hsucc_s : scspStateAt V minNormSigSelect 1 perm w (j + 1) =
          scspStep V minNormSigSelect s :=
        scspStateAt_succ_of_step _ _ _ _ _ (Or.inr (hlen_s ▸ Nat.lt_succ_self N))
      have hwNew_same :
          g.wCurr - (g.wCurr (idx₂ m_g) / n_g m_g) • zeroExtendSubvec idx₂ n_g =
            s.wCurr - (s.wCurr (idx₁ m_s) / n_s m_s) • zeroExtendSubvec idx₁ n_s := by
        rw [hw_j, hm_idx_eq, hm_n_eq, hidx_e, zeroExtendSubvec_reindex']
      have hw_next : (gscspStateAt V minNormSigSelect 1 perm w (j + 1)).wCurr =
          (scspStateAt V minNormSigSelect 1 perm w (j + 1)).wCurr := by
        rw [hsucc_g, hsucc_s, hg_w, hs_w, hwNew_same]
      have hstr_next : (gscspStateAt V minNormSigSelect 1 perm w (j + 1)).stream =
          (scspStateAt V minNormSigSelect 1 perm w (j + 1)).stream := by
        rw [hsucc_g, hsucc_s, hg_str, hs_str, hstr_j]
        cases (scspStateAt V minNormSigSelect 1 perm w j).stream <;> simp
      have hset_next :
          Finset.univ.image (gscspStateAt V minNormSigSelect 1 perm w (j + 1)).activeIdx =
            (scspStateAt V minNormSigSelect 1 perm w (j + 1)).active.toFinset := by
        have herase_finset :
            (s.active.eraseIdx (m_s : ℕ)).toFinset = s.active.toFinset.erase (idx₁ m_s) := by
          rw [← hs_flt]; ext m
          simp only [List.mem_toFinset, List.mem_filter, Finset.mem_erase, decide_eq_true_eq]
          refine ⟨fun ⟨hm_a, hne0⟩ ↦ ⟨fun hm_eq ↦ hne0 ?_, hm_a⟩, fun ⟨hm_ne, hm_a⟩ ↦ ?_⟩
          · rw [hm_eq, ← hwNew_same, ← hg_w, ← hm_idx_eq]; exact hg_w0
          · obtain ⟨i_raw, rfl⟩ := List.mem_iff_get.mp hm_a
            have hpos_i := hg_wpos (perm_e.symm (i_raw.cast hlen_s))
              (fun h ↦ hm_ne (by simp [idx₁, ← perm_e.symm.injective h]))
            change 0 < (gscspStep V minNormSigSelect g).wCurr
              (idx₂ (perm_e.symm (i_raw.cast hlen_s))) at hpos_i
            have hidx_eq : idx₂ (perm_e.symm (i_raw.cast hlen_s)) = s.active.get i_raw := by
              rw [← he_eq, perm_e.apply_symm_apply]; rfl
            rw [hidx_eq, hg_w, hwNew_same] at hpos_i; exact ⟨hm_a, hpos_i.ne'⟩
        have hm_idx_g : (g.activeIdx ∘ Fin.cast hdim_j'.symm) m_g = idx₁ m_s := hm_idx_eq
        rw [hsucc_g, hsucc_s, hg_img, hs_act, List.toFinset_append, herase_finset, hset_j,
          hstr_j, hm_idx_g]
        rcases (scspStateAt V minNormSigSelect 1 perm w j).stream with _ | ⟨a, tl⟩ <;> simp [s]
      have hrot_j : g.rotCount = j * (2 * N) := hrot_le hNM (by omega)
      rcases hlast_cases with ⟨hlast, hdrop_pos, hlt_succ⟩ | ⟨heq_last, hj_eq, hM_le⟩
      · obtain ⟨iNew, tail, hcons⟩ : ∃ iNew tail, g.stream = iNew :: tail :=
          List.exists_cons_of_ne_nil (by
            rw [hstr_j, hstr_s]
            exact List.ne_nil_of_length_pos (by rw [List.length_drop, List.length_ofFn]; omega))
        obtain ⟨hdim', hrot', _, _⟩ := hg_cons iNew tail hcons
        refine ⟨by rw [hsucc_g, hdim', (hscsp_trace (j + 1) hlt_succ).1], hset_next, hw_next,
          hstr_next, fun _ _ ↦ by rw [hsucc_g, hrot', hrot_j]; ring,
          fun _ _ ↦ by omega, fun _ ↦ by omega⟩
      · obtain ⟨hdim', hrot', _, _⟩ := hg_nil
          (by rw [hstr_j, hstr_s, List.drop_eq_nil_iff, List.length_ofFn]; exact hM_le)
        refine ⟨by rw [hsucc_g, hdim', heq_last, hscsp_len, min_eq_left hNM.le], hset_next,
          hw_next, hstr_next, fun _ _ ↦ by omega,
          fun _ _ ↦ by rw [hsucc_g, hrot', hrot_j, hj_eq], fun _ ↦ by omega⟩
  obtain ⟨hdim_end, hset_end, hw_end, hstr_end, _, hrot_gt, hrot_le⟩ := htrace (M - N) le_rfl
  have hgscsp_steps : gscspAlgorithmSteps V minNormSigSelect (le_refl 1) perm w = M - N :=
    gscspAlgorithmSteps_eq_of_done V minNormSigSelect (le_refl 1) perm hw (fun t ht ↦
      Or.inr (by rw [(htrace t ht.le).1, (hscsp_trace t ht).1]; exact Nat.lt_succ_self N))
      (hstr_end.trans hscsp_str) (by rw [hdim_end, hscsp_len]; exact min_le_left N M)
  obtain ⟨halg_g, hrot_count, _⟩ :=
    gscspAlgorithm_eq_gscspStateAt V minNormSigSelect (le_refl 1) perm hw
  rw [hgscsp_steps] at halg_g hrot_count
  refine ⟨htrace, hgscsp_steps, hscsp_steps, ?_, ?_⟩
  · rw [halg_g, hscsp_alg]; dsimp only; rw [hset_end, hw_end]; congr 1; ext m
    simp [List.mem_toFinset]
  · rw [hrot_count]; split_ifs with hNM <;> [exact hrot_gt hNM rfl; exact hrot_le (not_lt.mp hNM)]

private lemma scsp_chebyshev_rank {M N : ℕ} {V : Matrix (Fin M) (Fin N) ℝ}
    (hV : IsChebyshevSystem V) (perm : Equiv.Perm (Fin M)) {w : Fin M → ℝ} (hw : ∀ m, 0 < w m)
    {j : ℕ} (hlen : (scspStateAt V minNormSigSelect 1 perm w j).active.length = N + 1) :
    (V.submatrix
      ((scspStateAt V minNormSigSelect 1 perm w j).active.get ∘ Fin.cast hlen.symm) id).rank =
      N := by
  have hnodup :=
    (scspInvariant_iff.mp (scspLoop_invariant V minNormSigSelect (le_refl 1) perm hw j)).1
  exact (hV.rank_submatrix_eq ((List.nodup_iff_injective_get.mp hnodup).comp
    (Fin.cast_injective _)) (Nat.le_succ N)).1

/-- Exact equivalence between `gscspAlgorithm` and `scspAlgorithm` (`k = 1`,
`minNormSigSelect`) under step-wise rank-$N$ active submatrices and unique minimizers
(`contents.tex:292-295, 356-364`): both take `M - N` steps and return the exact same pruned
`Finset` and weight vector, with identical active sets, weights, and streams at every step. -/
theorem gscspAlgorithm_eq_scspAlgorithm {M N : ℕ} (V : Matrix (Fin M) (Fin N) ℝ)
    (perm : Equiv.Perm (Fin M)) {w : Fin M → ℝ} (hw : ∀ m, 0 < w m)
    (hunique : ∀ j : ℕ, j < M - N →
      let st := scspStateAt V minNormSigSelect 1 perm w j
      ∀ hlen : st.active.length = N + 1,
        let idx : Fin (N + 1) → Fin M := st.active.get ∘ Fin.cast hlen.symm
        (V.submatrix idx id).rank = N ∧
          ∃ (n₀ : Fin (N + 1) → ℝ) (m₀ : Fin (N + 1)), n₀ ≠ 0 ∧
            (V.submatrix idx id)ᵀ *ᵥ n₀ = 0 ∧ n₀ m₀ ≠ 0 ∧
            ∀ i : Fin (N + 1), i ≠ m₀ → n₀ i ≠ 0 →
              st.wCurr (idx m₀) / |n₀ m₀| < st.wCurr (idx i) / |n₀ i|) :
    gscspAlgorithmSteps V minNormSigSelect (le_refl 1) perm w =
        scspAlgorithmSteps V minNormSigSelect (le_refl 1) perm w ∧
      scspAlgorithmSteps V minNormSigSelect (le_refl 1) perm w = M - N ∧
      gscspAlgorithm V minNormSigSelect (le_refl 1) perm w =
        scspAlgorithm V minNormSigSelect (le_refl 1) perm w ∧
      ∀ j ≤ M - N,
        let s := scspStateAt V minNormSigSelect 1 perm w j
        let g := gscspStateAt V minNormSigSelect 1 perm w j
        g.dim = s.active.length ∧ Finset.univ.image g.activeIdx = s.active.toFinset ∧
          g.wCurr = s.wCurr ∧ g.stream = s.stream := by
  obtain ⟨htrace, hg, hs, halg, _⟩ := gscsp_scsp_trace_of_unique V perm hw hunique
  exact ⟨hg.trans hs.symm, hs, halg, fun j hj ↦
    let ⟨h1, h2, h3, h4, _⟩ := htrace j hj; ⟨h1, h2, h3, h4⟩⟩

/-- Chebyshev specialization of `gscspAlgorithm_eq_scspAlgorithm`
(`contents.tex:292-295, 386`). -/
theorem gscspAlgorithm_eq_scspAlgorithm_of_chebyshev {M N : ℕ} {V : Matrix (Fin M) (Fin N) ℝ}
    (hV : IsChebyshevSystem V) (perm : Equiv.Perm (Fin M)) {w : Fin M → ℝ} (hw : ∀ m, 0 < w m)
    (hunique : ∀ j : ℕ, j < M - N →
      let st := scspStateAt V minNormSigSelect 1 perm w j
      ∀ hlen : st.active.length = N + 1,
        let idx : Fin (N + 1) → Fin M := st.active.get ∘ Fin.cast hlen.symm
        ∃ (n₀ : Fin (N + 1) → ℝ) (m₀ : Fin (N + 1)), n₀ ≠ 0 ∧
          (V.submatrix idx id)ᵀ *ᵥ n₀ = 0 ∧ n₀ m₀ ≠ 0 ∧
          ∀ i : Fin (N + 1), i ≠ m₀ → n₀ i ≠ 0 →
            st.wCurr (idx m₀) / |n₀ m₀| < st.wCurr (idx i) / |n₀ i|) :
    gscspAlgorithmSteps V minNormSigSelect (le_refl 1) perm w =
        scspAlgorithmSteps V minNormSigSelect (le_refl 1) perm w ∧
      scspAlgorithmSteps V minNormSigSelect (le_refl 1) perm w = M - N ∧
      gscspAlgorithm V minNormSigSelect (le_refl 1) perm w =
        scspAlgorithm V minNormSigSelect (le_refl 1) perm w :=
  let h := gscspAlgorithm_eq_scspAlgorithm V perm hw fun j hj hlen ↦
    ⟨scsp_chebyshev_rank hV perm hw hlen, hunique j hj hlen⟩
  ⟨h.1, h.2.1, h.2.2.1⟩

end GSCSPEquivalenceWithSCSP

/-! ### 4. Table 1 Asymptotic Storage, Givens Count, and Work Bounds -/

section Table1ComplexityAndStorage

/-- Storage entry bound for `GSCSP` (`tab:asymptotics`, `contents.tex:292-311`): storing the
square factor $\mathbf{Q} \in \mathbb{R}^{(N+k)\times(N+k)}$ and upper-trapezoidal factor
$\mathbf{R} \in \mathbb{R}^{(N+k)\times N}$ uses at most $2(N+k)^2$ real entries, independent
of $M$. -/
theorem gscsp_storage_entries_le (N k : ℕ) :
    (N + k) * (N + k) + (N + k) * N ≤ 2 * (N + k) ^ 2 := by nlinarith

/-- Active-state storage bound: under `GSCSPInvariant`, the active QR factors `st.Q` and `st.R`
store at most `(N + k) * (N + k) + (N + k) * N ≤ 2 * (N + k) ^ 2` scalar entries, independent
of $M$. -/
theorem gscspState_storage_entries_le {M N k : ℕ} {V : Matrix (Fin M) (Fin N) ℝ} {w : Fin M → ℝ}
    {st : GSCSPState M N} (hinv : GSCSPInvariant V k w st) :
    st.dim * st.dim + st.dim * N ≤ (N + k) * (N + k) + (N + k) * N ∧
      (N + k) * (N + k) + (N + k) * N ≤ 2 * (N + k) ^ 2 := by
  have hle := hinv.2.2.2.2.2.1
  exact ⟨by gcongr, gscsp_storage_entries_le N k⟩

/-- Exact total Givens rotation count for `GSCSP` with $k = 1$ under step-wise rank-$N$ active
submatrices and unique minimizers (`contents.tex:263, 289-294, 305`, `supp_content.tex:20-56`):
$(M - N - 1)(2N) + N$ when $N < M$ and $0$ when $M \leq N$, hence always $\leq (M - N)(2N)$. -/
theorem gscsp_givensRotations_exact_of_unique {M N : ℕ} (V : Matrix (Fin M) (Fin N) ℝ)
    (perm : Equiv.Perm (Fin M)) {w : Fin M → ℝ} (hw : ∀ m, 0 < w m)
    (hunique : ∀ j : ℕ, j < M - N →
      let st := scspStateAt V minNormSigSelect 1 perm w j
      ∀ hlen : st.active.length = N + 1,
        let idx : Fin (N + 1) → Fin M := st.active.get ∘ Fin.cast hlen.symm
        (V.submatrix idx id).rank = N ∧
          ∃ (n₀ : Fin (N + 1) → ℝ) (m₀ : Fin (N + 1)), n₀ ≠ 0 ∧
            (V.submatrix idx id)ᵀ *ᵥ n₀ = 0 ∧ n₀ m₀ ≠ 0 ∧
            ∀ i : Fin (N + 1), i ≠ m₀ → n₀ i ≠ 0 →
              st.wCurr (idx m₀) / |n₀ m₀| < st.wCurr (idx i) / |n₀ i|) :
    (gscspGivensRotationCount V minNormSigSelect (le_refl 1) perm w =
        if N < M then (M - N - 1) * (2 * N) + N else 0) ∧
      (N < M →
        gscspGivensRotationCount V minNormSigSelect (le_refl 1) perm w =
          (M - N - 1) * (2 * N) + N) ∧
      (M ≤ N → gscspGivensRotationCount V minNormSigSelect (le_refl 1) perm w = 0) ∧
      gscspGivensRotationCount V minNormSigSelect (le_refl 1) perm w ≤ (M - N) * (2 * N) := by
  obtain ⟨_, _, _, _, hrot⟩ := gscsp_scsp_trace_of_unique V perm hw hunique
  refine ⟨hrot, fun hNM ↦ by simp [hrot, hNM], fun hMN ↦ by simp [hrot, not_lt.mpr hMN], ?_⟩
  rw [hrot]; split_ifs with hNM
  · have h1 : (M - N - 1) * (2 * N) + N ≤ ((M - N - 1) + 1) * (2 * N) := by
      rw [add_mul, one_mul]; omega
    rwa [Nat.sub_add_cancel (Nat.sub_pos_of_lt hNM)] at h1
  · exact Nat.zero_le _

/-- Chebyshev specialization of `gscsp_givensRotations_exact_of_unique` (`contents.tex:305,
386`). -/
theorem gscsp_givensRotations_exact_of_chebyshev {M N : ℕ} {V : Matrix (Fin M) (Fin N) ℝ}
    (hV : IsChebyshevSystem V) (perm : Equiv.Perm (Fin M)) {w : Fin M → ℝ} (hw : ∀ m, 0 < w m)
    (hunique : ∀ j : ℕ, j < M - N →
      let st := scspStateAt V minNormSigSelect 1 perm w j
      ∀ hlen : st.active.length = N + 1,
        let idx : Fin (N + 1) → Fin M := st.active.get ∘ Fin.cast hlen.symm
        ∃ (n₀ : Fin (N + 1) → ℝ) (m₀ : Fin (N + 1)), n₀ ≠ 0 ∧
          (V.submatrix idx id)ᵀ *ᵥ n₀ = 0 ∧ n₀ m₀ ≠ 0 ∧
          ∀ i : Fin (N + 1), i ≠ m₀ → n₀ i ≠ 0 →
            st.wCurr (idx m₀) / |n₀ m₀| < st.wCurr (idx i) / |n₀ i|) :
    (N < M →
        gscspGivensRotationCount V minNormSigSelect (le_refl 1) perm w =
          (M - N - 1) * (2 * N) + N) ∧
      (M ≤ N → gscspGivensRotationCount V minNormSigSelect (le_refl 1) perm w = 0) ∧
      gscspGivensRotationCount V minNormSigSelect (le_refl 1) perm w ≤ (M - N) * (2 * N) :=
  let h := gscsp_givensRotations_exact_of_unique V perm hw fun j hj hlen ↦
    ⟨scsp_chebyshev_rank hV perm hw hlen, hunique j hj hlen⟩
  ⟨h.2.1, h.2.2.1, h.2.2.2⟩

/-- General upper bound on total planar Givens rotations executed by `gscspAlgorithm` for
arbitrary $k \geq 1$ and arbitrary sign selector `sigSelect`: bounded unconditionally by
$(M - \min(N+k, M))(2N + k - 1) + \min(N+k, M)(N+k) \leq (M - \min(N+k, M))(2N + k - 1) +
(N+k)^2$, and by $M(2N + k - 1)$. -/
theorem gscsp_total_givens_rotations_le {M N : ℕ} (V : Matrix (Fin M) (Fin N) ℝ)
    (sigSelect : ∀ {K : ℕ}, Matrix (Fin K) (Fin N) ℝ → (Fin K → ℝ) → (Fin K → ℝ) → PruneSign)
    {k : ℕ} (hk : 1 ≤ k) (perm : Equiv.Perm (Fin M)) {w : Fin M → ℝ} (hw : ∀ m, 0 < w m) :
    gscspGivensRotationCount V sigSelect hk perm w ≤
        (M - min (N + k) M) * (2 * N + k - 1) + min (N + k) M * (N + k) ∧
      gscspGivensRotationCount V sigSelect hk perm w ≤
        (M - min (N + k) M) * (2 * N + k - 1) + (N + k) * (N + k) ∧
      gscspGivensRotationCount V sigSelect hk perm w ≤ M * (2 * N + k - 1) := by
  obtain ⟨_, _, _, _, _, _, _, hrun1, hrun2⟩ :=
    gscspRun_spec_aux V sigSelect hk hw (gscspInit V k perm w) (gscspInit_invariant V k perm hw)
  have hlen_stream : (gscspInit V k perm w).stream.length = M - min (N + k) M := by
    rw [gscspInit_stream, List.length_drop, List.length_ofFn]
  have hb1 : gscspGivensRotationCount V sigSelect hk perm w ≤
      (M - min (N + k) M) * (2 * N + k - 1) + min (N + k) M * (N + k) := by
    dsimp [gscspGivensRotationCount]
    rw [gscspInit_rotCount, hlen_stream, gscspInit_dim, zero_add] at hrun1
    exact (Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans hrun1)
  refine ⟨hb1, hb1.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (min_le_left _ _)) _), ?_⟩
  dsimp [gscspGivensRotationCount]
  rw [gscspInit_rotCount, gscspInit_dim, hlen_stream, zero_add,
    show min (N + k) M + (M - min (N + k) M) = M by omega] at hrun2
  exact (Nat.le_add_right _ _).trans hrun2

/-- When the terminal active window size of `gscspAlgorithm` is at least $N$ (in particular when
exact $N$ nodes remain), the total Givens rotation count is bounded by
$(M - N)(2N + k - 1) \leq (M - N)(2N + k)$ (`contents.tex:294, 305`). -/
theorem gscsp_total_givens_rotations_le_of_dim_ge {M N : ℕ} (V : Matrix (Fin M) (Fin N) ℝ)
    (sigSelect : ∀ {K : ℕ}, Matrix (Fin K) (Fin N) ℝ → (Fin K → ℝ) → (Fin K → ℝ) → PruneSign)
    {k : ℕ} (hk : 1 ≤ k) (perm : Equiv.Perm (Fin M)) {w : Fin M → ℝ} (hw : ∀ m, 0 < w m)
    (hdim : N ≤ (gscspRun V sigSelect (gscspInit V k perm w)).1.dim) :
    gscspGivensRotationCount V sigSelect hk perm w ≤ (M - N) * (2 * N + k - 1) ∧
      (M - N) * (2 * N + k - 1) ≤ (M - N) * (2 * N + k) := by
  obtain ⟨_, _, hstr0, _, _, _, hlen_sum, _, hrun2⟩ :=
    gscspRun_spec_aux V sigSelect hk hw (gscspInit V k perm w) (gscspInit_invariant V k perm hw)
  have hsum_init : (gscspInit V k perm w).dim + (gscspInit V k perm w).stream.length = M := by
    rw [gscspInit_dim, gscspInit_stream, List.length_drop, List.length_ofFn]; omega
  rw [gscspInit_rotCount, hsum_init, zero_add, hstr0, List.length_nil, add_zero] at hrun2
  set res := (gscspRun V sigSelect (gscspInit V k perm w)).1
  have hsub : M * (2 * N + k - 1) =
      (M - res.dim) * (2 * N + k - 1) + res.dim * (2 * N + k - 1) := by
    rw [← add_mul, Nat.sub_add_cancel (by omega : res.dim ≤ M)]
  exact ⟨(by omega : res.rotCount ≤ (M - res.dim) * (2 * N + k - 1)).trans
      (Nat.mul_le_mul_right _ (Nat.sub_le_sub_left hdim M)),
    Nat.mul_le_mul_left _ (Nat.sub_le _ 1)⟩

/-- Total QR work bound for `cspAlgorithm` (`tab:asymptotics`, `contents.tex:156, 303`):
$\mathrm{cspAlgorithmSteps} \cdot M N^2 \leq (M - N) M N^2 \leq M N^3 + M^2 N^2$. -/
theorem csp_total_qr_work_le {M N : ℕ} (V : Matrix (Fin M) (Fin N) ℝ)
    (sigSelect : ∀ {K : ℕ}, Matrix (Fin K) (Fin N) ℝ → (Fin K → ℝ) → (Fin K → ℝ) → PruneSign)
    {w : Fin M → ℝ} (hw : ∀ m, 0 < w m) :
    cspAlgorithmSteps V sigSelect w * M * N ^ 2 ≤ (M - N) * M * N ^ 2 ∧
      (M - N) * M * N ^ 2 ≤ M * N ^ 3 + M ^ 2 * N ^ 2 := by
  refine ⟨Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (cspAlgorithm_spec V sigSelect hw).2.2.2.2), ?_⟩
  exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.sub_le M N))).trans
    (by rw [show M * M * N ^ 2 = M ^ 2 * N ^ 2 by ring]; exact Nat.le_add_left _ _)

/-- Total QR work bound for `scspAlgorithm` (`tab:asymptotics`, `contents.tex:220, 304`):
$\mathrm{scspAlgorithmSteps} \cdot (N + k) N^2 \leq (M - N)(N + k) N^2$, and when
$N + k \leq M$, this is bounded by $(M - N) M N^2$. -/
theorem scsp_total_qr_work_le {M N : ℕ} (V : Matrix (Fin M) (Fin N) ℝ)
    (sigSelect : ∀ {K : ℕ}, Matrix (Fin K) (Fin N) ℝ → (Fin K → ℝ) → (Fin K → ℝ) → PruneSign)
    {k : ℕ} (hk : 1 ≤ k) (perm : Equiv.Perm (Fin M)) {w : Fin M → ℝ} (hw : ∀ m, 0 < w m) :
    scspAlgorithmSteps V sigSelect hk perm w * (N + k) * N ^ 2 ≤ (M - N) * (N + k) * N ^ 2 ∧
      (N + k ≤ M →
        scspAlgorithmSteps V sigSelect hk perm w * (N + k) * N ^ 2 ≤ (M - N) * M * N ^ 2) := by
  have h1 : scspAlgorithmSteps V sigSelect hk perm w * (N + k) * N ^ 2 ≤
      (M - N) * (N + k) * N ^ 2 :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (scspAlgorithm_spec V sigSelect hk perm hw).2.2.2.2)
  exact ⟨h1, fun hNM ↦ h1.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hNM))⟩

/-- Worst-case $2^M$ outer-iteration bound for Lawson–Hanson `NNLS` (`tab:asymptotics`,
`contents.tex:307`), specializing `lawsonHansonOuterIters_le_two_pow` to `Fin M`. -/
theorem nnls_worst_case_outer_iters_le {M N : ℕ} (V : Matrix (Fin M) (Fin N) ℝ)
    (η : Fin N → ℝ) : lawsonHansonOuterIters V η ≤ 2 ^ M := by
  simpa using lawsonHansonOuterIters_le_two_pow V η

end Table1ComplexityAndStorage

end Papers.arxiv_2510_14916
