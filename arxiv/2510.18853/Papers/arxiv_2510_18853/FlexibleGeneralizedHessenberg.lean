module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Malena Sabaté Landman, "Flexible inner-product free Krylov methods for inverse problems",
arXiv:2510.18853 (v1), https://arxiv.org/abs/2510.18853v1. Original paper copyright (c) 2025 the
author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2510_18853.FlexibleHessenberg

/-!
# Flexible Generalized Hessenberg Process with Pivoting

Formalization of the flexible inner-product free generalized Hessenberg process for rectangular
matrices from Section 3.2 (Algorithm 2,
`\eqref{eq:Gen_Hessenberg_factorization}`) of Malena Sabaté Landman,
*"Flexible inner-product free Krylov methods for inverse problems"* (`arXiv:2510.18853v1`).

## Main declarations

- **Algorithm 2 (Flexible generalized Hessenberg process with pivoting)**:
  `FlexGenHessState`, `flexGenHessInit`, `flexGenHessStep`, `flexGenHessRun`,
  `flexGenHessRun_succ_Z_firstCols`, `flexGenHessRun_succ_U_firstCols`,
  `flexGenHessRun_succ_V_firstCols`, `flexGenHessRun_succ_H_submatrix`,
  `flexGenHessRun_succ_T_submatrix`, `flexGenHessRun_prefix`,
  `flexGenHessRun_range_Z_le_succ`, `flexGenHessRun_range_Z_mono`, `flexGenHessRun_spec`.
- **Concrete non-trivial witness**: `exists_flexGenHessRun_witness_fin_three_two`.

## Source correspondence

- `main.tex`, Section 3.2 (`\label{alg:gen_hessenberg}`,
  `\eqref{eq:Gen_Hessenberg_factorization}`): `FlexGenHessState`, `flexGenHessInit`,
  `flexGenHessStep`, `flexGenHessRun`, `flexGenHessRun_spec`.

## Formalization notes

- In `\eqref{eq:Gen_Hessenberg_factorization}` (line 178), `Z_k` has `k` columns
  `[P 0 *ᵥ v_0, ..., P (k - 1) *ᵥ v_{k - 1}]`, while `P k *ᵥ v_k` is precomputed at the end of
  step `k - 1` for step `k`.
- In line 181, the pivoting matrices `Π_k^V` and `Π_k^U` place rows `g(i)` and `q(i)` in row `i`,
  matching Mathlib's `g.permMatrix ℝ * V` and `q.permMatrix ℝ * U`.
- In Section 3.2 line 176, `P_k ∈ ℝ^{n × n_L}` is a typographical slip for `ℝ^{n × n}`; in
  Algorithm 2 line 208, `T(j, k)` is a typographical slip for `T_{k+1}(j, k+1)`.
-/

public section

namespace Papers.arxiv_2510_18853

open Matrix
open scoped Matrix

/-! ### 1. Algorithm 2: Flexible generalized Hessenberg process with pivoting -/

section FlexGenHess

/-- State after `k` steps of Algorithm 2 (flexible generalized Hessenberg process with pivoting). -/
structure FlexGenHessState (m n k : ℕ) where
  /-- Left row pivot permutation on `Fin m`. -/
  q : Equiv.Perm (Fin m)
  /-- Right row pivot permutation on `Fin n`. -/
  g : Equiv.Perm (Fin n)
  /-- Initial residual pivot entry `β = r₀ (q₀ 0)`. -/
  beta : ℝ
  /-- Left basis matrix `U_{k+1} : Matrix (Fin m) (Fin (k + 1)) ℝ`. -/
  U : Matrix (Fin m) (Fin (k + 1)) ℝ
  /-- Right basis matrix `V_{k+1} : Matrix (Fin n) (Fin (k + 1)) ℝ`. -/
  V : Matrix (Fin n) (Fin (k + 1)) ℝ
  /-- Preconditioned search-direction matrix `Z_k : Matrix (Fin n) (Fin k) ℝ`. -/
  Z : Matrix (Fin n) (Fin k) ℝ
  /-- Rectangular upper Hessenberg matrix `H_{k+1,k} : Matrix (Fin (k + 1)) (Fin k) ℝ`. -/
  H : Matrix (Fin (k + 1)) (Fin k) ℝ
  /-- Square upper triangular matrix `T_{k+1} : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ`. -/
  T : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ
  /-- Preconditioned next search direction `z_k = P k *ᵥ v_k` for step `k`. -/
  zNext : Fin n → ℝ
  /-- Termination flag (`true` upon zero initial residual, breakdown, or dimension exhaustion). -/
  stopped : Bool

/-- Initialization (lines 1–6) of Algorithm 2. -/
@[expose] noncomputable def flexGenHessInit {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (x₀ : Fin n → ℝ) (P : ℕ → Matrix (Fin n) (Fin n) ℝ) :
    FlexGenHessState m n 0 :=
  let r₀ := b - A *ᵥ x₀
  if hr : 0 < m ∧ r₀ ≠ 0 then
    let q₀ := (1 : Equiv.Perm (Fin m)) * Equiv.swap ⟨0, hr.1⟩ (pivotArgmax r₀ 1 ⟨0, hr.1⟩)
    let β := r₀ (q₀ ⟨0, hr.1⟩); let u₀ := β⁻¹ • r₀
    let U₀ := appendCol (0 : Matrix (Fin m) (Fin 0) ℝ) u₀; let vInit := Aᵀ *ᵥ u₀
    if hv : 0 < n ∧ vInit ≠ 0 then
      let g₀ := (1 : Equiv.Perm (Fin n)) * Equiv.swap ⟨0, hv.1⟩ (pivotArgmax vInit 1 ⟨0, hv.1⟩)
      let t₀₀ := vInit (g₀ ⟨0, hv.1⟩); let v₀ := t₀₀⁻¹ • vInit
      { q := q₀, g := g₀, beta := β, U := U₀, V := appendCol 0 v₀, Z := 0, H := 0,
        T := Matrix.of fun _ _ ↦ t₀₀, zNext := P 0 *ᵥ v₀, stopped := false }
    else
      { q := q₀, g := 1, beta := β, U := U₀, V := 0, Z := 0, H := 0, T := 0,
        zNext := 0, stopped := true }
  else
    { q := 1, g := 1, beta := 0, U := 0, V := 0, Z := 0, H := 0, T := 0,
      zNext := 0, stopped := true }

/-- One iteration (lines 7–27) of Algorithm 2. -/
@[expose] noncomputable def flexGenHessStep {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (P : ℕ → Matrix (Fin n) (Fin n) ℝ) {k : ℕ} (st : FlexGenHessState m n k) :
    FlexGenHessState m n (k + 1) :=
  if st.stopped then
    { q := st.q, g := st.g, beta := st.beta, U := appendCol st.U 0, V := appendCol st.V 0,
      Z := appendCol st.Z st.zNext, H := extendHessenberg st.H 0 0, T := extendUpperTri st.T 0 0,
      zNext := 0, stopped := true }
  else
    let uStart := A *ᵥ st.zNext; let hCol : Fin (k + 1) → ℝ := fun s ↦ elimCoeff st.q st.U uStart s
    let uFinal := elimVec st.q st.U uStart (k + 1)
    if hu : k + 1 < m ∧ uFinal ≠ 0 then
      let q' := st.q * Equiv.swap ⟨k + 1, hu.1⟩ (pivotArgmax uFinal st.q ⟨k + 1, hu.1⟩)
      let hSub := uFinal (q' ⟨k + 1, hu.1⟩); let uNext := hSub⁻¹ • uFinal
      let vStart := Aᵀ *ᵥ uNext; let tCol : Fin (k + 1) → ℝ := fun s ↦ elimCoeff st.g st.V vStart s
      let vFinal := elimVec st.g st.V vStart (k + 1)
      if hv : k + 1 < n ∧ vFinal ≠ 0 then
        let g' := st.g * Equiv.swap ⟨k + 1, hv.1⟩ (pivotArgmax vFinal st.g ⟨k + 1, hv.1⟩)
        let tDiag := vFinal (g' ⟨k + 1, hv.1⟩); let vNext := tDiag⁻¹ • vFinal
        { q := q', g := g', beta := st.beta, U := appendCol st.U uNext, V := appendCol st.V vNext,
          Z := appendCol st.Z st.zNext, H := extendHessenberg st.H hCol hSub,
          T := extendUpperTri st.T tCol tDiag, zNext := P (k + 1) *ᵥ vNext, stopped := false }
      else
        { q := q', g := st.g, beta := st.beta, U := appendCol st.U uNext, V := appendCol st.V 0,
          Z := appendCol st.Z st.zNext, H := extendHessenberg st.H hCol hSub,
          T := extendUpperTri st.T tCol 0, zNext := 0, stopped := true }
    else
      { q := st.q, g := st.g, beta := st.beta, U := appendCol st.U 0, V := appendCol st.V 0,
        Z := appendCol st.Z st.zNext, H := extendHessenberg st.H hCol 0,
        T := extendUpperTri st.T 0 0, zNext := 0, stopped := true }

/-- `k`-step execution of Algorithm 2. -/
@[expose] noncomputable def flexGenHessRun {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (x₀ : Fin n → ℝ) (P : ℕ → Matrix (Fin n) (Fin n) ℝ) :
    (k : ℕ) → FlexGenHessState m n k
  | 0 => flexGenHessInit A b x₀ P
  | k + 1 => flexGenHessStep A P (flexGenHessRun A b x₀ P k)

/-- Step `0` of `flexGenHessRun` equals `flexGenHessInit`. -/
@[simp] theorem flexGenHessRun_zero {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (x₀ : Fin n → ℝ) (P : ℕ → Matrix (Fin n) (Fin n) ℝ) :
    flexGenHessRun A b x₀ P 0 = flexGenHessInit A b x₀ P := rfl
/-- Step `k + 1` of `flexGenHessRun` applies `flexGenHessStep` to step `k`. -/
@[simp] theorem flexGenHessRun_succ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ)
    (x₀ : Fin n → ℝ) (P : ℕ → Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    flexGenHessRun A b x₀ P (k + 1) = flexGenHessStep A P (flexGenHessRun A b x₀ P k) := rfl

private lemma flexGenHessInit_of_pos {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (x₀ : Fin n → ℝ) (P : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (hm : 0 < m) (hr0 : b - A *ᵥ x₀ ≠ 0) (hn : 0 < n)
    (hv0 : let r₀ := b - A *ᵥ x₀
      let q₀ := (1 : Equiv.Perm (Fin m)) * Equiv.swap ⟨0, hm⟩ (pivotArgmax r₀ 1 ⟨0, hm⟩)
      Aᵀ *ᵥ ((r₀ (q₀ ⟨0, hm⟩))⁻¹ • r₀) ≠ 0) :
    let r₀ := b - A *ᵥ x₀
    let q₀ := (1 : Equiv.Perm (Fin m)) * Equiv.swap ⟨0, hm⟩ (pivotArgmax r₀ 1 ⟨0, hm⟩)
    let u₀ := (r₀ (q₀ ⟨0, hm⟩))⁻¹ • r₀; let vInit := Aᵀ *ᵥ u₀
    let g₀ := (1 : Equiv.Perm (Fin n)) * Equiv.swap ⟨0, hn⟩ (pivotArgmax vInit 1 ⟨0, hn⟩)
    let t₀₀ := vInit (g₀ ⟨0, hn⟩); let v₀ := t₀₀⁻¹ • vInit
    flexGenHessInit A b x₀ P =
      { q := q₀, g := g₀, beta := r₀ (q₀ ⟨0, hm⟩), U := appendCol 0 u₀, V := appendCol 0 v₀,
        Z := 0, H := 0, T := Matrix.of fun _ _ ↦ t₀₀, zNext := P 0 *ᵥ v₀, stopped := false } := by
  dsimp only [flexGenHessInit]
  simp only [hm, hr0, hn, hv0, ne_eq, not_false_eq_true, and_self, ↓reduceDIte]

private lemma flexGenHessStep_of_pos {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (P : ℕ → Matrix (Fin n) (Fin n) ℝ) (st : FlexGenHessState m n k) (hst : st.stopped = false)
    (hkm : k + 1 < m) (hu0 : elimVec st.q st.U (A *ᵥ st.zNext) (k + 1) ≠ 0) (hkn : k + 1 < n)
    (hv0 : let uFinal := elimVec st.q st.U (A *ᵥ st.zNext) (k + 1)
      let q' := st.q * Equiv.swap ⟨k + 1, hkm⟩ (pivotArgmax uFinal st.q ⟨k + 1, hkm⟩)
      let uNext := (uFinal (q' ⟨k + 1, hkm⟩))⁻¹ • uFinal
      elimVec st.g st.V (Aᵀ *ᵥ uNext) (k + 1) ≠ 0) :
    let uStart := A *ᵥ st.zNext; let uFinal := elimVec st.q st.U uStart (k + 1)
    let q' := st.q * Equiv.swap ⟨k + 1, hkm⟩ (pivotArgmax uFinal st.q ⟨k + 1, hkm⟩)
    let hSub := uFinal (q' ⟨k + 1, hkm⟩); let uNext := hSub⁻¹ • uFinal
    let vStart := Aᵀ *ᵥ uNext; let vFinal := elimVec st.g st.V vStart (k + 1)
    let g' := st.g * Equiv.swap ⟨k + 1, hkn⟩ (pivotArgmax vFinal st.g ⟨k + 1, hkn⟩)
    let tDiag := vFinal (g' ⟨k + 1, hkn⟩); let vNext := tDiag⁻¹ • vFinal
    flexGenHessStep A P st =
      { q := q', g := g', beta := st.beta, U := appendCol st.U uNext, V := appendCol st.V vNext,
        Z := appendCol st.Z st.zNext,
        H := extendHessenberg st.H (fun s ↦ elimCoeff st.q st.U uStart s) hSub,
        T := extendUpperTri st.T (fun s ↦ elimCoeff st.g st.V vStart s) tDiag,
        zNext := P (k + 1) *ᵥ vNext, stopped := false } := by
  dsimp only [flexGenHessStep]
  simp only [hst, Bool.false_eq_true, ↓reduceIte, hkm, hu0, hkn, hv0, ne_eq, not_false_eq_true,
    and_self, ↓reduceDIte]

/-- Prefix consistency for `Z` in `flexGenHessRun`. -/
theorem flexGenHessRun_succ_Z_firstCols {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (x₀ : Fin n → ℝ) (P : ℕ → Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    (flexGenHessRun A b x₀ P (k + 1)).Z.firstCols = (flexGenHessRun A b x₀ P k).Z := by
  dsimp only [flexGenHessRun, flexGenHessStep]; split <;> [simp; split <;> [split <;> simp; simp]]

/-- Prefix consistency for `U` in `flexGenHessRun`. -/
theorem flexGenHessRun_succ_U_firstCols {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (x₀ : Fin n → ℝ) (P : ℕ → Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    (flexGenHessRun A b x₀ P (k + 1)).U.firstCols = (flexGenHessRun A b x₀ P k).U := by
  dsimp only [flexGenHessRun, flexGenHessStep]; split <;> [simp; split <;> [split <;> simp; simp]]

/-- Prefix consistency for `V` in `flexGenHessRun`. -/
theorem flexGenHessRun_succ_V_firstCols {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (x₀ : Fin n → ℝ) (P : ℕ → Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    (flexGenHessRun A b x₀ P (k + 1)).V.firstCols = (flexGenHessRun A b x₀ P k).V := by
  dsimp only [flexGenHessRun, flexGenHessStep]; split <;> [simp; split <;> [split <;> simp; simp]]

/-- Prefix consistency for `H` in `flexGenHessRun`. -/
theorem flexGenHessRun_succ_H_submatrix {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (x₀ : Fin n → ℝ) (P : ℕ → Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    (flexGenHessRun A b x₀ P (k + 1)).H.submatrix Fin.castSucc Fin.castSucc =
      (flexGenHessRun A b x₀ P k).H := by
  dsimp only [flexGenHessRun, flexGenHessStep]; split <;> [simp; split <;> [split <;> simp; simp]]

/-- Prefix consistency for `T` in `flexGenHessRun`. -/
theorem flexGenHessRun_succ_T_submatrix {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (x₀ : Fin n → ℝ) (P : ℕ → Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    (flexGenHessRun A b x₀ P (k + 1)).T.submatrix Fin.castSucc Fin.castSucc =
      (flexGenHessRun A b x₀ P k).T := by
  dsimp only [flexGenHessRun, flexGenHessStep]; split <;> [simp; split <;> [split <;> simp; simp]]

/-- General `j ≤ k` prefix consistency for `flexGenHessRun`. -/
theorem flexGenHessRun_prefix {m n j k : ℕ} (hjk : j ≤ k) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (x₀ : Fin n → ℝ) (P : ℕ → Matrix (Fin n) (Fin n) ℝ) :
    (flexGenHessRun A b x₀ P k).Z.submatrix id (Fin.castLE hjk) =
        (flexGenHessRun A b x₀ P j).Z ∧
      (flexGenHessRun A b x₀ P k).U.submatrix id (Fin.castLE (Nat.succ_le_succ hjk)) =
        (flexGenHessRun A b x₀ P j).U ∧
      (flexGenHessRun A b x₀ P k).V.submatrix id (Fin.castLE (Nat.succ_le_succ hjk)) =
        (flexGenHessRun A b x₀ P j).V ∧
      (flexGenHessRun A b x₀ P k).H.submatrix (Fin.castLE (Nat.succ_le_succ hjk))
        (Fin.castLE hjk) = (flexGenHessRun A b x₀ P j).H ∧
      (flexGenHessRun A b x₀ P k).T.submatrix (Fin.castLE (Nat.succ_le_succ hjk))
        (Fin.castLE (Nat.succ_le_succ hjk)) = (flexGenHessRun A b x₀ P j).T := by
  induction k, hjk using Nat.le_induction with
  | base => exact ⟨by ext; simp, by ext; simp, by ext; simp, by ext; simp, by ext; simp⟩
  | succ s hjs ih =>
    rcases ih with ⟨ihZ, ihU, ihV, ihH, ihT⟩
    exact ⟨submatrix_castLE_succ_col hjs _ _ id (by rwa [flexGenHessRun_succ_Z_firstCols]),
      submatrix_castLE_succ_col (Nat.succ_le_succ hjs) _ _ id
        (by rwa [flexGenHessRun_succ_U_firstCols]),
      submatrix_castLE_succ_col (Nat.succ_le_succ hjs) _ _ id
        (by rwa [flexGenHessRun_succ_V_firstCols]),
      submatrix_castLE_succ_sq (Nat.succ_le_succ hjs) hjs _ _
        (by rwa [flexGenHessRun_succ_H_submatrix]),
      submatrix_castLE_succ_sq (Nat.succ_le_succ hjs) (Nat.succ_le_succ hjs) _ _
        (by rwa [flexGenHessRun_succ_T_submatrix])⟩

/-- Search-space monotonicity (`k` to `k + 1`) for `flexGenHessRun`. -/
theorem flexGenHessRun_range_Z_le_succ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (x₀ : Fin n → ℝ) (P : ℕ → Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    LinearMap.range (flexGenHessRun A b x₀ P k).Z.mulVecLin ≤
      LinearMap.range (flexGenHessRun A b x₀ P (k + 1)).Z.mulVecLin := by
  dsimp only [flexGenHessRun, flexGenHessStep]; split
  · exact range_mulVecLin_le_appendCol _ _
  · split <;> [split; skip] <;> exact range_mulVecLin_le_appendCol _ _

/-- Search-space monotonicity (`j ≤ k`) for `flexGenHessRun`. -/
theorem flexGenHessRun_range_Z_mono {m n j k : ℕ} (hjk : j ≤ k) (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (x₀ : Fin n → ℝ) (P : ℕ → Matrix (Fin n) (Fin n) ℝ) :
    LinearMap.range (flexGenHessRun A b x₀ P j).Z.mulVecLin ≤
      LinearMap.range (flexGenHessRun A b x₀ P k).Z.mulVecLin := by
  induction k, hjk using Nat.le_induction with
  | base => exact le_rfl
  | succ s _ ih => exact ih.trans (flexGenHessRun_range_Z_le_succ A b x₀ P s)

private lemma flexGenHessRun_core {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : Fin m → ℝ) (x₀ : Fin n → ℝ) (P : ℕ → Matrix (Fin n) (Fin n) ℝ) :
    ∀ k : ℕ, (flexGenHessRun A b x₀ P k).stopped = false →
      let st := flexGenHessRun A b x₀ P k
      (k + 1 ≤ m ∧ k + 1 ≤ n) ∧ A * st.Z = st.U * st.H ∧ Aᵀ * st.U = st.V * st.T ∧
      st.H.IsRectUpperHessenberg ∧ st.T.IsUpperTriangular ∧
      IsUnitLowerTrap (st.q.permMatrix ℝ * st.U) ∧ IsUnitLowerTrap (st.g.permMatrix ℝ * st.V) ∧
      (∀ j : Fin k, st.Z.col j = P j *ᵥ st.V.col j.castSucc) ∧
      st.zNext = P k *ᵥ st.V.col (Fin.last k) ∧
      b - A *ᵥ x₀ = st.beta • (st.U *ᵥ Pi.single 0 1) ∧ st.beta ≠ 0 ∧
      (∀ i : Fin (k + 1), st.T i i ≠ 0)
  | 0, hstop => by
    by_cases hr : 0 < m ∧ b - A *ᵥ x₀ ≠ 0
    · by_cases hv : 0 < n ∧
          let r₀ := b - A *ᵥ x₀
          let q₀ := (1 : Equiv.Perm (Fin m)) * Equiv.swap ⟨0, hr.1⟩ (pivotArgmax r₀ 1 ⟨0, hr.1⟩)
          Aᵀ *ᵥ ((r₀ (q₀ ⟨0, hr.1⟩))⁻¹ • r₀) ≠ 0
      · obtain ⟨hm, hr0⟩ := hr; obtain ⟨hn, hv0⟩ := hv
        rw [flexGenHessRun_zero, flexGenHessInit_of_pos A b x₀ P hm hr0 hn hv0]; dsimp only
        set r₀ := b - A *ᵥ x₀
        set q₀ := (1 : Equiv.Perm (Fin m)) * Equiv.swap ⟨0, hm⟩ (pivotArgmax r₀ 1 ⟨0, hm⟩)
        set β := r₀ (q₀ ⟨0, hm⟩); set u₀ := β⁻¹ • r₀; set vInit := Aᵀ *ᵥ u₀
        set g₀ := (1 : Equiv.Perm (Fin n)) * Equiv.swap ⟨0, hn⟩ (pivotArgmax vInit 1 ⟨0, hn⟩)
        set t₀₀ := vInit (g₀ ⟨0, hn⟩); set v₀ := t₀₀⁻¹ • vInit
        have hβ : β ≠ 0 := by
          simpa [β, q₀, Equiv.Perm.mul_apply] using apply_perm_pivotArgmax_ne_zero
            (k := ⟨0, hm⟩) (v := r₀) 1 (fun j hj ↦ absurd hj (Nat.not_lt_zero j.1)) hr0
        have ht₀₀ : t₀₀ ≠ 0 := by
          simpa [t₀₀, g₀, Equiv.Perm.mul_apply] using apply_perm_pivotArgmax_ne_zero
            (k := ⟨0, hn⟩) (v := vInit) 1 (fun j hj ↦ absurd hj (Nat.not_lt_zero j.1)) hv0
        have hqU : IsUnitLowerTrap (q₀.permMatrix ℝ *
            appendCol (0 : Matrix (Fin m) (Fin 0) ℝ) u₀) :=
          isUnitLowerTrap_permMatrix_mul_appendCol hm 1 0
            ⟨fun _ j _ ↦ j.elim0, fun j _ ↦ j.elim0⟩ (le_pivotArgmax _ _ _)
            (fun _ ht ↦ (Nat.not_lt_zero _ ht).elim)
            (by change β⁻¹ * β = 1; exact inv_mul_cancel₀ hβ)
        have hgV : IsUnitLowerTrap (g₀.permMatrix ℝ *
            appendCol (0 : Matrix (Fin n) (Fin 0) ℝ) v₀) :=
          isUnitLowerTrap_permMatrix_mul_appendCol hn 1 0
            ⟨fun _ j _ ↦ j.elim0, fun j _ ↦ j.elim0⟩ (le_pivotArgmax _ _ _)
            (fun _ ht ↦ (Nat.not_lt_zero _ ht).elim)
            (by change t₀₀⁻¹ * t₀₀ = 1; exact inv_mul_cancel₀ ht₀₀)
        have hAtU : Aᵀ * appendCol (0 : Matrix (Fin m) (Fin 0) ℝ) u₀ =
            appendCol (0 : Matrix (Fin n) (Fin 0) ℝ) v₀ * (Matrix.of fun _ _ ↦ t₀₀) := by
          ext r c; have hc : c = 0 := Fin.ext (Fin.val_eq_zero c); subst hc
          rw [Matrix.mul_apply]; conv_rhs =>
            rw [Matrix.mul_apply, Fin.sum_univ_one, ← Fin.last_zero, appendCol_apply_last,
              Matrix.of_apply]
          simp only [← Fin.last_zero, appendCol_apply_last]
          change (Aᵀ *ᵥ u₀) r = (t₀₀⁻¹ • vInit) r * t₀₀
          rw [show Aᵀ *ᵥ u₀ = vInit from rfl, Pi.smul_apply, smul_eq_mul, mul_comm t₀₀⁻¹,
            mul_assoc, inv_mul_cancel₀ ht₀₀, mul_one]
        have hcol0 : (appendCol (0 : Matrix (Fin m) (Fin 0) ℝ) u₀).col 0 = u₀ := by
          rw [show (0 : Fin 1) = Fin.last 0 from rfl, col_appendCol_last]
        refine ⟨⟨hm, hn⟩, by ext r c; exact c.elim0, hAtU,
          by rw [isRectUpperHessenberg_iff]; intro _ j; exact j.elim0,
          by intro i j hij; fin_cases i; fin_cases j; exact (lt_irrefl _ hij).elim,
          hqU, hgV, fun j ↦ j.elim0, by rw [col_appendCol_last],
          by rw [mulVec_single_one, hcol0, smul_smul, mul_inv_cancel₀ hβ, one_smul],
          hβ, fun _ ↦ ht₀₀⟩
      · rw [flexGenHessRun_zero, show (flexGenHessInit A b x₀ P).stopped = true by
          dsimp only [flexGenHessInit]
          rw [dite_eq_left_of_eq_true (eq_true hr), dite_eq_right_of_eq_false (eq_false hv)]]
          at hstop; cases hstop
    · rw [flexGenHessRun_zero, show (flexGenHessInit A b x₀ P).stopped = true by
        dsimp only [flexGenHessInit]; simp only [hr, ↓reduceDIte]] at hstop; cases hstop
  | k + 1, hstop => by
    set st := flexGenHessRun A b x₀ P k
    by_cases hst : st.stopped = true
    · rw [flexGenHessRun_succ, show (flexGenHessStep A P st).stopped = true by
        dsimp only [flexGenHessStep]; simp only [hst, ↓reduceIte]] at hstop; cases hstop
    · have hst_false : st.stopped = false := Bool.eq_false_iff.mpr hst
      by_cases hu : k + 1 < m ∧ elimVec st.q st.U (A *ᵥ st.zNext) (k + 1) ≠ 0
      · by_cases hv : k + 1 < n ∧
            let uFinal := elimVec st.q st.U (A *ᵥ st.zNext) (k + 1)
            let q' := st.q * Equiv.swap ⟨k + 1, hu.1⟩ (pivotArgmax uFinal st.q ⟨k + 1, hu.1⟩)
            let uNext := (uFinal (q' ⟨k + 1, hu.1⟩))⁻¹ • uFinal
            elimVec st.g st.V (Aᵀ *ᵥ uNext) (k + 1) ≠ 0
        · obtain ⟨hkm, hu0⟩ := hu; obtain ⟨hkn, hv0⟩ := hv
          obtain ⟨⟨_, _⟩, ihAZ, ihAtU, ihH, ihT, ihU, ihV, ihZcol, ihzNext, ihres, ihβ, ihTdiag⟩ :=
            flexGenHessRun_core A b x₀ P k hst_false
          rw [flexGenHessRun_succ, flexGenHessStep_of_pos A P st hst_false hkm hu0 hkn hv0]
          dsimp only
          set uStart := A *ᵥ st.zNext
          set hCol : Fin (k + 1) → ℝ := fun s ↦ elimCoeff st.q st.U uStart s
          set uFinal := elimVec st.q st.U uStart (k + 1)
          set q' := st.q * Equiv.swap ⟨k + 1, hkm⟩ (pivotArgmax uFinal st.q ⟨k + 1, hkm⟩)
          set hSub := uFinal (q' ⟨k + 1, hkm⟩); set uNext := hSub⁻¹ • uFinal
          set vStart := Aᵀ *ᵥ uNext
          set tCol : Fin (k + 1) → ℝ := fun s ↦ elimCoeff st.g st.V vStart s
          set vFinal := elimVec st.g st.V vStart (k + 1)
          set g' := st.g * Equiv.swap ⟨k + 1, hkn⟩ (pivotArgmax vFinal st.g ⟨k + 1, hkn⟩)
          set tDiag := vFinal (g' ⟨k + 1, hkn⟩); set vNext := tDiag⁻¹ • vFinal
          have huzero : ∀ t : Fin m, t < ⟨k + 1, hkm⟩ → uFinal (st.q t) = 0 := fun t ht ↦
            elimVec_apply_perm_eq_zero hkm.le st.q st.U ihU uStart (k + 1) le_rfl t ht
          have hhSub : hSub ≠ 0 := by
            simpa [hSub, q', Equiv.Perm.mul_apply] using
              apply_perm_pivotArgmax_ne_zero st.q huzero hu0
          have hudec : uStart = st.U *ᵥ hCol + hSub • uNext := by
            have hd := elimVec_decompose_full hkm.le st.q st.U uStart
            rwa [show elimVec st.q st.U uStart (k + 1) = uFinal from rfl,
              show uFinal = hSub • uNext by simp [uNext, smul_smul, mul_inv_cancel₀ hhSub]] at hd
          have hvzero : ∀ t : Fin n, t < ⟨k + 1, hkn⟩ → vFinal (st.g t) = 0 := fun t ht ↦
            elimVec_apply_perm_eq_zero hkn.le st.g st.V ihV vStart (k + 1) le_rfl t ht
          have htDiag : tDiag ≠ 0 := by
            simpa [tDiag, g', Equiv.Perm.mul_apply] using
              apply_perm_pivotArgmax_ne_zero st.g hvzero hv0
          have hvdec : vStart = st.V *ᵥ tCol + tDiag • vNext := by
            have hd := elimVec_decompose_full hkn.le st.g st.V vStart
            rwa [show elimVec st.g st.V vStart (k + 1) = vFinal from rfl,
              show vFinal = tDiag • vNext by simp [vNext, smul_smul, mul_inv_cancel₀ htDiag]] at hd
          have hqU' : IsUnitLowerTrap (q'.permMatrix ℝ * appendCol st.U uNext) :=
            isUnitLowerTrap_permMatrix_mul_appendCol hkm st.q st.U ihU (le_pivotArgmax _ _ _)
              (fun t ht ↦ by dsimp only [uNext]; simp [huzero t ht])
              (by dsimp only [uNext, Pi.smul_apply, smul_eq_mul]; exact inv_mul_cancel₀ hhSub)
          have hgV' : IsUnitLowerTrap (g'.permMatrix ℝ * appendCol st.V vNext) :=
            isUnitLowerTrap_permMatrix_mul_appendCol hkn st.g st.V ihV (le_pivotArgmax _ _ _)
              (fun t ht ↦ by dsimp only [vNext]; simp [hvzero t ht])
              (by dsimp only [vNext, Pi.smul_apply, smul_eq_mul]; exact inv_mul_cancel₀ htDiag)
          refine ⟨⟨hkm, hkn⟩, by rw [mul_appendCol, appendCol_mul_extendHessenberg, ihAZ, ← hudec],
            by rw [mul_appendCol, appendCol_mul_extendUpperTri, ihAtU, ← hvdec],
            isRectUpperHessenberg_extendHessenberg ihH hCol hSub,
            isUpperTriangular_extendUpperTri ihT tCol tDiag, hqU', hgV', ?_,
            by rw [col_appendCol_last],
            by rw [mulVec_single_one, show (0 : Fin (k + 2)) = (0 : Fin (k + 1)).castSucc from rfl,
                col_appendCol_castSucc, ← mulVec_single_one]; exact ihres,
            ihβ, ?_⟩
          · intro j; cases j using Fin.lastCases with
            | last => rw [col_appendCol_last, col_appendCol_castSucc]; exact ihzNext
            | cast j' => rw [col_appendCol_castSucc, col_appendCol_castSucc]; exact ihZcol j'
          · intro i; cases i using Fin.lastCases with
            | last => simp [htDiag]
            | cast i' => simp only [extendUpperTri_apply_castSucc_castSucc]; exact ihTdiag i'
        · rw [flexGenHessRun_succ, show (flexGenHessStep A P st).stopped = true by
            dsimp only [flexGenHessStep]; rw [hst_false]; simp only [Bool.false_eq_true, ↓reduceIte]
            rw [dite_eq_left_of_eq_true (eq_true hu), dite_eq_right_of_eq_false (eq_false hv)]]
            at hstop; cases hstop
      · rw [flexGenHessRun_succ, show (flexGenHessStep A P st).stopped = true by
          dsimp only [flexGenHessStep]; rw [hst_false]; simp only [Bool.false_eq_true, ↓reduceIte]
          rw [dite_eq_right_of_eq_false (eq_false hu)]] at hstop; cases hstop

/-- **Main correctness theorem for Algorithm 2**: when `k + 1 ≤ m`,
`k + 1 ≤ n`, and no breakdown occurred through step `k`, `flexGenHessRun A b x₀ P k` produces:
1. the double factorization `A * Z_k = U_{k+1} * H_{k+1,k}` and `Aᵀ * U_{k+1} = V_{k+1} * T_{k+1}`,
2. rectangular upper Hessenberg `H_{k+1,k}` and upper triangular `T_{k+1}` (with nonzero diagonal,
   hence invertible),
3. unit lower trapezoidal `q.permMatrix ℝ * U_{k+1}` and `g.permMatrix ℝ * V_{k+1}` (hence injective
   `mulVec` and full column rank `k + 1` for both `U_{k+1}` and `V_{k+1}`),
4. initial residual alignment `b - A *ᵥ x₀ = beta • (U_{k+1} *ᵥ Pi.single 0 1)`,
5. variable-preconditioned columns `Z_k.col j = P j *ᵥ V_{k+1}.col j.castSucc`, and
6. prefix consistency and nested search subspaces `range Z_k ≤ range Z_{k+1}`. -/
theorem flexGenHessRun_spec {m n k : ℕ} (hkm : k + 1 ≤ m) (hkn : k + 1 ≤ n)
    (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (x₀ : Fin n → ℝ)
    (P : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (hstop : (flexGenHessRun A b x₀ P k).stopped = false) :
    let st := flexGenHessRun A b x₀ P k
    let st' := flexGenHessRun A b x₀ P (k + 1)
    A * st.Z = st.U * st.H ∧ Aᵀ * st.U = st.V * st.T ∧
      st.H.IsRectUpperHessenberg ∧ st.T.IsUpperTriangular ∧ IsUnit st.T ∧
      IsUnitLowerTrap (st.q.permMatrix ℝ * st.U) ∧
      IsUnitLowerTrap (st.g.permMatrix ℝ * st.V) ∧
      Function.Injective st.U.mulVec ∧ Function.Injective st.V.mulVec ∧
      st.U.rank = k + 1 ∧ st.V.rank = k + 1 ∧
      b - A *ᵥ x₀ = st.beta • (st.U *ᵥ Pi.single 0 1) ∧
      (∀ j : Fin k, st.Z.col j = P j *ᵥ st.V.col j.castSucc) ∧
      st'.Z.firstCols = st.Z ∧ st'.U.firstCols = st.U ∧ st'.V.firstCols = st.V ∧
      st'.H.submatrix Fin.castSucc Fin.castSucc = st.H ∧
      st'.T.submatrix Fin.castSucc Fin.castSucc = st.T ∧
      LinearMap.range st.Z.mulVecLin ≤ LinearMap.range st'.Z.mulVecLin := by
  obtain ⟨_, hAZ, hAtU, hH, hT, hqU, hgV, hZcol, _, hres, _, hTdiag⟩ :=
    flexGenHessRun_core A b x₀ P k hstop
  exact ⟨hAZ, hAtU, hH, hT, (isUnit_iff_isUnit_det _).mpr ((hT.det_ne_zero_iff.mpr hTdiag).isUnit),
    hqU, hgV, mulVec_injective_of_permMatrix_mul_isUnitLowerTrap hkm hqU,
    mulVec_injective_of_permMatrix_mul_isUnitLowerTrap hkn hgV,
    rank_eq_of_permMatrix_mul_isUnitLowerTrap hkm hqU,
    rank_eq_of_permMatrix_mul_isUnitLowerTrap hkn hgV, hres, hZcol,
    flexGenHessRun_succ_Z_firstCols A b x₀ P k, flexGenHessRun_succ_U_firstCols A b x₀ P k,
    flexGenHessRun_succ_V_firstCols A b x₀ P k, flexGenHessRun_succ_H_submatrix A b x₀ P k,
    flexGenHessRun_succ_T_submatrix A b x₀ P k, flexGenHessRun_range_Z_le_succ A b x₀ P k⟩

end FlexGenHess

/-! ### 2. Concrete non-trivial witness for Algorithm 2 -/

section ConcreteWitnessGenHess

private lemma elimVec_one_step_gen {m : ℕ} (hm : 0 < m) (p : Equiv.Perm (Fin m))
    (v₀ w : Fin m → ℝ) :
    elimVec p (appendCol (0 : Matrix (Fin m) (Fin 0) ℝ) v₀) w 1 = w - w (p ⟨0, hm⟩) • v₀ := by
  rw [elimVec_succ, elimVec_zero, elimStepAt_def]
  rw [dite_eq_left_of_eq_true (eq_true Nat.zero_lt_one), dite_eq_left_of_eq_true (eq_true hm),
    show (⟨0, Nat.zero_lt_one⟩ : Fin 1) = Fin.last 0 from rfl, col_appendCol_last]

private def witGenA : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 2], ![1, 3]]
private def witGenB : Fin 3 → ℝ := ![0, 0, 2]
private def witGenP (k : ℕ) : Matrix (Fin 2) (Fin 2) ℝ := if k = 1 then diagonal ![5, 3] else 1

/-- Concrete `Fin 3 × Fin 2` rectangular witness for Algorithm 2 (`flexGenHessRun`) with
varying preconditioners `P 0 ≠ P 1`, non-identity row/column pivot permutations `q ≠ 1` and
`g ≠ 1`, non-breakdown at `k = 1`, full column rank `U.rank = 2` and `V.rank = 2`, invertible
upper triangular `T`, exact double factorization `A * Z = U * H` and `Aᵀ * U = V * T`, and two
preconditioned columns in `Z₂`. -/
theorem exists_flexGenHessRun_witness_fin_three_two :
    ∃ (A : Matrix (Fin 3) (Fin 2) ℝ) (b : Fin 3 → ℝ) (x₀ : Fin 2 → ℝ)
      (P : ℕ → Matrix (Fin 2) (Fin 2) ℝ), P 0 ≠ P 1 ∧
      let st₁ := flexGenHessRun A b x₀ P 1; let st₂ := flexGenHessRun A b x₀ P 2
      st₁.stopped = false ∧ st₁.q ≠ 1 ∧ st₁.g ≠ 1 ∧ st₁.U.rank = 2 ∧ st₁.V.rank = 2 ∧
      st₁.T.IsUpperTriangular ∧ IsUnit st₁.T ∧ A * st₁.Z = st₁.U * st₁.H ∧
      Aᵀ * st₁.U = st₁.V * st₁.T ∧ st₁.Z.col 0 = P 0 *ᵥ st₁.V.col 0 ∧
      st₁.zNext = P 1 *ᵥ st₁.V.col 1 ∧ st₂.Z.col 0 = P 0 *ᵥ st₁.V.col 0 ∧
      st₂.Z.col 1 = P 1 *ᵥ st₁.V.col 1 := by
  set run := flexGenHessRun witGenA witGenB 0 witGenP
  have hP_ne : witGenP 0 ≠ witGenP 1 := fun h ↦ by
    have h00 := congr_fun (congr_fun h 0) 0; simp [witGenP] at h00
  have hr₀ : witGenB - witGenA *ᵥ 0 = ![0, 0, 2] := by
    ext i; fin_cases i <;> simp [witGenA, witGenB]
  have hr₀_ne : witGenB - witGenA *ᵥ 0 ≠ 0 := fun h ↦ by
    have h2 := congr_fun h 2; rw [hr₀] at h2; simp at h2
  have hq0_eq : ∀ h : 0 < 3, (1 : Equiv.Perm (Fin 3)) *
      Equiv.swap ⟨0, h⟩ (pivotArgmax (witGenB - witGenA *ᵥ 0) 1 ⟨0, h⟩) = Equiv.swap 0 2 :=
    fun h ↦ by
      rw [show (⟨0, h⟩ : Fin 3) = 0 from rfl, show pivotArgmax (witGenB - witGenA *ᵥ 0) 1 0 = 2 from
        pivotArgmax_eq_of_unique_max (Fin.zero_le 2) fun j _ hle ↦ by
          rw [hr₀] at hle; fin_cases j <;> [(simp at hle; norm_num at hle);
            (simp at hle; norm_num at hle); rfl], one_mul]
  have hu0_eq : ∀ h : 0 < 3, ((witGenB - witGenA *ᵥ 0) (((1 : Equiv.Perm (Fin 3)) *
      Equiv.swap ⟨0, h⟩ (pivotArgmax (witGenB - witGenA *ᵥ 0) 1 ⟨0, h⟩)) ⟨0, h⟩))⁻¹ •
      (witGenB - witGenA *ᵥ 0) = ![0, 0, 1] := fun h ↦ by
    rw [hq0_eq h, hr₀]; ext i; fin_cases i <;> simp
  have hAtu0 : witGenAᵀ *ᵥ (![0, 0, 1] : Fin 3 → ℝ) = ![1, 3] := by
    ext i; fin_cases i <;> simp [witGenA, mulVec, dotProduct, Fin.sum_univ_three]
  have hv0_ne : (![1, 3] : Fin 2 → ℝ) ≠ 0 := fun h ↦ by have h1 := congr_fun h 1; simp at h1
  have hg0_eq : ∀ h : 0 < 2, (1 : Equiv.Perm (Fin 2)) *
      Equiv.swap ⟨0, h⟩ (pivotArgmax ![1, 3] 1 ⟨0, h⟩) = Equiv.swap 0 1 := fun h ↦ by
    rw [show (⟨0, h⟩ : Fin 2) = 0 from rfl, show pivotArgmax (![1, 3] : Fin 2 → ℝ) 1 0 = 1 from
      pivotArgmax_eq_of_unique_max (Fin.zero_le 1) fun j _ hle ↦ by
        fin_cases j <;> [(dsimp at hle; simp at hle); rfl], one_mul]
  have hinit := flexGenHessInit_of_pos witGenA witGenB 0 witGenP (by decide) hr₀_ne (by decide)
    (by dsimp only; rw [hu0_eq, hAtu0]; exact hv0_ne)
  change run 0 = _ at hinit
  have hv0_eq : ((![1, 3] : Fin 2 → ℝ) (Equiv.swap (0 : Fin 2) 1 0))⁻¹ •
      (![1, 3] : Fin 2 → ℝ) = ![1 / 3, 1] := by
    rw [show (![1, 3] : Fin 2 → ℝ) (Equiv.swap (0 : Fin 2) 1 0) = 3 by simp]
    ext i; fin_cases i <;> simp
  have hst0_stop : (run 0).stopped = false := by rw [hinit]
  have hst0_q : (run 0).q = Equiv.swap 0 2 := by rw [hinit]; exact hq0_eq (by decide)
  have hst0_U : (run 0).U = appendCol 0 ![0, 0, 1] := by rw [hinit]; dsimp only; rw [hu0_eq]
  have hst0_g : (run 0).g = Equiv.swap 0 1 := by rw [hinit]; dsimp only; rw [hu0_eq, hAtu0, hg0_eq]
  have hst0_V : (run 0).V = appendCol 0 ![1 / 3, 1] := by
    rw [hinit]; dsimp only; rw [hu0_eq, hAtu0, hg0_eq, show (⟨0, _⟩ : Fin 2) = 0 from rfl, hv0_eq]
  have huFinal1 : elimVec (run 0).q (run 0).U (witGenA *ᵥ (run 0).zNext) 1 = ![1 / 3, 2, 0] := by
    have huStart1 : witGenA *ᵥ (run 0).zNext = ![1 / 3, 2, 10 / 3] := by
      have hst0_z : (run 0).zNext = ![1 / 3, 1] := by
        rw [hinit]; dsimp only
        rw [hu0_eq, hAtu0, hg0_eq, show (⟨0, _⟩ : Fin 2) = 0 from rfl, hv0_eq]
        ext i; fin_cases i <;> simp [witGenP]
      rw [hst0_z]; ext i
      fin_cases i <;> simp [witGenA, mulVec, dotProduct, Fin.sum_univ_two]; norm_num
    rw [hst0_q, hst0_U, huStart1, elimVec_one_step_gen (by decide)]; ext i; fin_cases i <;> simp
  have huFinal1_ne : elimVec (run 0).q (run 0).U (witGenA *ᵥ (run 0).zNext) 1 ≠ 0 := by
    rw [huFinal1]; intro h; have h1 := congr_fun h 1; simp at h1
  have hpivU1 : ∀ h : 0 + 1 < 3,
      pivotArgmax (![1 / 3, 2, 0] : Fin 3 → ℝ) (Equiv.swap 0 2) ⟨0 + 1, h⟩ = 1 := fun h ↦ by
    rw [show (⟨0 + 1, h⟩ : Fin 3) = 1 from rfl]
    refine pivotArgmax_eq_of_unique_max (by decide) fun j hj hle ↦ ?_
    fin_cases j
    · simp at hj
    · rfl
    · dsimp at hle; rw [Equiv.swap_apply_of_ne_of_ne (by decide : (1 : Fin 3) ≠ 0) (by decide),
        Equiv.swap_apply_right] at hle; simp at hle; norm_num at hle
  have hvStart1 : witGenAᵀ *ᵥ ((2 : ℝ)⁻¹ • (![1 / 3, 2, 0] : Fin 3 → ℝ)) = ![1 / 6, 2] := by
    ext i; fin_cases i <;> simp [witGenA, mulVec, dotProduct, Fin.sum_univ_three]; norm_num
  have hvFinal1_val : elimVec (Equiv.swap (0 : Fin 2) 1)
      (appendCol (0 : Matrix (Fin 2) (Fin 0) ℝ) ![1 / 3, 1]) ![1 / 6, 2] 1 = ![-(1 / 2), 0] := by
    rw [elimVec_one_step_gen (by decide)]; ext i; fin_cases i <;> simp; norm_num
  have hsub_val : (![1 / 3, 2, 0] : Fin 3 → ℝ) (Equiv.swap (0 : Fin 3) 2 1) = 2 := by
    rw [Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]; simp
  have hq' : Equiv.swap (0 : Fin 3) 2 * Equiv.swap ⟨0 + 1, by decide⟩ 1 = Equiv.swap 0 2 := by
    rw [show (⟨0 + 1, by decide⟩ : Fin 3) = 1 from rfl, Equiv.swap_self,
      show Equiv.refl (Fin 3) = 1 from rfl, mul_one]
  have hv_cond :
      let uFinal := elimVec (run 0).q (run 0).U (witGenA *ᵥ (run 0).zNext) 1
      let q' := (run 0).q * Equiv.swap ⟨0 + 1, by decide⟩
        (pivotArgmax uFinal (run 0).q ⟨0 + 1, by decide⟩)
      let uNext := (uFinal (q' ⟨0 + 1, by decide⟩))⁻¹ • uFinal
      elimVec (run 0).g (run 0).V (witGenAᵀ *ᵥ uNext) 1 ≠ 0 := by
    dsimp only; rw [huFinal1, hst0_q, hst0_g, hst0_V, hpivU1, hq',
      show (⟨0 + 1, _⟩ : Fin 3) = 1 from rfl, hsub_val, hvStart1, hvFinal1_val]
    intro h; have h0 := congr_fun h 0; simp at h0
  have hstep1 := flexGenHessStep_of_pos witGenA witGenP (run 0) hst0_stop
    (by decide) huFinal1_ne (by decide) hv_cond
  change run 1 = _ at hstep1
  have hpivV1 : ∀ h : 0 + 1 < 2,
      pivotArgmax (![-(1 / 2), 0] : Fin 2 → ℝ) (Equiv.swap 0 1) ⟨0 + 1, h⟩ = 1 := fun h ↦ by
    rw [show (⟨0 + 1, h⟩ : Fin 2) = 1 from rfl]
    refine pivotArgmax_eq_of_unique_max le_rfl fun j hj _ ↦ ?_; fin_cases j <;> [simp at hj; rfl]
  have hst1_stop : (run 1).stopped = false := by rw [hstep1]
  have hst1_q : (run 1).q ≠ 1 := by
    rw [hstep1]; dsimp only; rw [huFinal1, hst0_q, hpivU1, show (⟨0 + 1, _⟩ : Fin 3) = 1 from rfl,
      Equiv.swap_self, show Equiv.refl (Fin 3) = 1 from rfl, mul_one]
    intro h; have h0 := Equiv.congr_fun h 0; simp at h0
  have hst1_g : (run 1).g ≠ 1 := by
    rw [hstep1]; dsimp only; rw [huFinal1, hst0_q, hst0_g, hst0_V, hpivU1, hq',
      show (⟨0 + 1, _⟩ : Fin 3) = 1 from rfl, hsub_val, hvStart1, hvFinal1_val, hpivV1,
      show (⟨0 + 1, _⟩ : Fin 2) = 1 from rfl, Equiv.swap_self,
      show Equiv.refl (Fin 2) = 1 from rfl, mul_one]
    intro h; have h0 := Equiv.congr_fun h 0; simp at h0
  obtain ⟨hAZ1, hAtU1, _, hT1, hTunit1, _, _, _, _, hUrank1, hVrank1, _, hZcol1, _, _, _, _, _⟩ :=
    flexGenHessRun_spec (k := 1) (m := 3) (n := 2) (by decide) le_rfl
      witGenA witGenB 0 witGenP hst1_stop
  have hzNext1 : (run 1).zNext = witGenP 1 *ᵥ (run 1).V.col 1 :=
    (flexGenHessRun_core witGenA witGenB 0 witGenP 1 hst1_stop).2.2.2.2.2.2.2.2.1
  have hz2_0 : (run 2).Z.col 0 = witGenP 0 *ᵥ (run 1).V.col 0 := by
    have hz : (run 2).Z.col 0 = (run 1).Z.col 0 := by
      ext r; change (run 2).Z r (0 : Fin 1).castSucc = (run 1).Z r 0
      rw [← flexGenHessRun_succ_Z_firstCols witGenA witGenB 0 witGenP 1, firstCols_apply]
    exact hz.trans (hZcol1 0)
  have hz2_1 : (run 2).Z.col 1 = witGenP 1 *ᵥ (run 1).V.col 1 := by
    rw [← hzNext1]; change (flexGenHessStep witGenA witGenP (run 1)).Z.col (Fin.last 1) = _
    dsimp only [flexGenHessStep]; split
    · exact col_appendCol_last _ _
    · split <;> [split; skip] <;> exact col_appendCol_last _ _
  exact ⟨witGenA, witGenB, 0, witGenP, hP_ne, hst1_stop, hst1_q, hst1_g, hUrank1, hVrank1,
    hT1, hTunit1, hAZ1, hAtU1, hZcol1 0, hzNext1, hz2_0, hz2_1⟩

end ConcreteWitnessGenHess

end Papers.arxiv_2510_18853
