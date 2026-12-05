module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xingyu Cheng, Reese Lance, Nikhil
   Nagabandi, Andrey Smirnov, "Quantum Difference Equations for Grassmannians", arXiv:2510.21653
   (v1), https://arxiv.org/abs/2510.21653. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_21653.Combinatorics
public import Papers.arxiv_2510_21653.RMatrices
public import Papers.arxiv_2510_21653.SymmetricPolynomials

import Mathlib.LinearAlgebra.Matrix.Block

/-!
# 5-Vertex Lattice-Model Partition Functions and Transfer-Matrix Weights

Definitions of the unified 5-vertex $R$-matrix, monodromy and row transfer operators, physical
spin configurations, cohomological and K-theoretic lattice-model partition functions, exact
single-row transfer weights, and multilinear/telescoping bridge lemmas for
`arXiv:2510.21653v1`, proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

* `fiveVertexR`, `fiveVertexMonodromy`, `fiveVertexRowOp`: unified 5-vertex $R$-matrix, $n$-site
  row monodromy matrix, and row transfer operator.
* `cohMonodromyMatrix`, `cohRowOp`, `cohPartitionFunction`: cohomological monodromy matrix, row
  transfer operator, and $k$-row lattice-model partition function for $\mathrm{Gr}(k, n)$.
* `kPartitionFunctionInv`, `kPartitionFunction`: K-theoretic $k$-row lattice-model partition
  function built from the transposed auxiliary block $C(x)^T$ of the XXZ monodromy matrix.
* `fiveVertexRowOp_stateOfFinset`, `rowWeight1_subsetFinset`, `sum_rowWeight1_mul_boxDiagram`,
  `sum_piFinset_mul_det`, `det_mul_elimMat_eq`, `coh_telescoping_sum`, `k_telescoping_sum`:
  exact single-row weight formulas and multilinear/telescoping identities.
* `cohPartitionFunction_eq_evalFactSchur`, `kPartitionFunctionInv_eq_evalDoubleGrothendieckInv`,
  `kPartitionFunction_eq_evalDoubleGrothendieck`: identification of the cohomological and
  K-theoretic 5-vertex partition functions with factorial Schur and double Grothendieck
  polynomials.
* `partitionFunctions_gr24`: concrete joint non-vacuity verification on $\mathrm{Gr}(2, 4)$.

## Source correspondence

* `maindraft.tex`:
  * Section 3.2 Proposition (`maindraft.tex`, lines 509--513):
    `cohPartitionFunction`, `cohPartitionFunction_eq_evalFactSchur`.
  * Section 4.2 Proposition (`maindraft.tex`, lines 884--894):
    `kPartitionFunction`, `kPartitionFunctionInv`,
    `kPartitionFunctionInv_eq_evalDoubleGrothendieckInv`,
    `kPartitionFunction_eq_evalDoubleGrothendieck`.
-/

@[expose] public section

namespace Papers.arxiv_2510_21653

open Matrix Finset YoungDiagram

/-! ### Unified 5-vertex $R$-matrix, monodromy matrix, and row transfer operator -/

/-- Unified 5-vertex $R$-matrix with off-diagonal weight `α` and diagonal weight `β` in basis
order `(0,0), (0,1), (1,0), (1,1)`. -/
def fiveVertexR {R : Type*} [CommRing R] (α β : R) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) R :=
  Matrix.of fun p q ↦ match p, q with
    | (0, 0), (0, 0) => 1
    | (0, 1), (1, 0) => α
    | (1, 0), (0, 1) => 1
    | (1, 0), (1, 0) => β
    | (1, 1), (1, 1) => 1
    | _, _ => 0

@[simp] theorem fiveVertexR_apply {R : Type*} [CommRing R] (α β : R) (p q : Fin 2 × Fin 2) :
    fiveVertexR α β p q = match p, q with
      | (0, 0), (0, 0) => 1
      | (0, 1), (1, 0) => α
      | (1, 0), (0, 1) => 1
      | (1, 0), (1, 0) => β
      | (1, 1), (1, 1) => 1
      | _, _ => 0 := rfl

/-- Specializing `(α, β) = (1, u)` recovers the rational 5-vertex $R$-matrix `cohRMatrix u`. -/
theorem fiveVertexR_one_eq_cohRMatrix {R : Type*} [CommRing R] (u : R) :
    fiveVertexR 1 u = cohRMatrix u := by ext p q; fin_cases p <;> fin_cases q <;> rfl

/-- Specializing `(α, β) = (t, 1 - t)` recovers the trigonometric 5-vertex $R$-matrix
`kRMatrix t`. -/
theorem fiveVertexR_eq_kRMatrix {R : Type*} [CommRing R] (t : R) :
    fiveVertexR t (1 - t) = kRMatrix t := by ext p q; fin_cases p <;> fin_cases q <;> rfl

/-- The $n$-site row monodromy matrix `R_{a,0}(α_0, β_0) ⋯ R_{a,n-1}(α_{n-1}, β_{n-1})` on
`V_a ⊗ V^{⊗ n}`. -/
def fiveVertexMonodromy {R : Type*} [CommRing R] (n : ℕ) (α β : Fin n → R) :
    Matrix (Fin 2 × (Fin n → Fin 2)) (Fin 2 × (Fin n → Fin 2)) R :=
  ((List.finRange n).map fun i ↦ embedAuxSite n i (fiveVertexR (α i) (β i))).prod

/-- Unfolds `fiveVertexMonodromy`. -/
theorem fiveVertexMonodromy_def {R : Type*} [CommRing R] (n : ℕ) (α β : Fin n → R) :
    fiveVertexMonodromy n α β =
      ((List.finRange n).map fun i ↦ embedAuxSite n i (fiveVertexR (α i) (β i))).prod := rfl

/-- Row transfer operator sending bottom physical configuration `s` to top configuration `s'`
with auxiliary boundary states `1` (left) and `0` (right). -/
def fiveVertexRowOp {R : Type*} [CommRing R] (n : ℕ) (α β : Fin n → R) :
    Matrix (Fin n → Fin 2) (Fin n → Fin 2) R :=
  Matrix.of fun s' s ↦ fiveVertexMonodromy n α β (1, s) (0, s')

@[simp] theorem fiveVertexRowOp_apply {R : Type*} [CommRing R] (n : ℕ) (α β : Fin n → R)
    (s' s : Fin n → Fin 2) :
    fiveVertexRowOp n α β s' s = fiveVertexMonodromy n α β (1, s) (0, s') := rfl

/-- The $n$-site cohomological monodromy matrix `R_{a,0}(x - u_0) ⋯ R_{a,n-1}(x - u_{n-1})`. -/
def cohMonodromyMatrix {R : Type*} [CommRing R] (n : ℕ) (x : R) (u : Fin n → R) :
    Matrix (Fin 2 × (Fin n → Fin 2)) (Fin 2 × (Fin n → Fin 2)) R :=
  fiveVertexMonodromy n (fun _ ↦ 1) (fun i ↦ x - u i)

/-- The cohomological row transfer operator for spectral parameter `x`. -/
def cohRowOp {R : Type*} [CommRing R] (n : ℕ) (x : R) (u : Fin n → R) :
    Matrix (Fin n → Fin 2) (Fin n → Fin 2) R :=
  fiveVertexRowOp n (fun _ ↦ 1) (fun i ↦ x - u i)

/-- Unfolds `cohRowOp`. -/
theorem cohRowOp_def {R : Type*} [CommRing R] (n : ℕ) (x : R) (u : Fin n → R) :
    cohRowOp n x u = fiveVertexRowOp n (fun _ ↦ 1) (fun i ↦ x - u i) := rfl

@[simp] theorem cohRowOp_apply {R : Type*} [CommRing R] (n : ℕ) (x : R) (u : Fin n → R)
    (s' s : Fin n → Fin 2) :
    cohRowOp n x u s' s = fiveVertexRowOp n (fun _ ↦ 1) (fun i ↦ x - u i) s' s := rfl

/-- `kMonodromyMatrix` is the specialization of `fiveVertexMonodromy` to `α_i = x / u_i` and
`β_i = 1 - x / u_i`. -/
theorem kMonodromyMatrix_eq_fiveVertexMonodromy {K : Type*} [Field K] (n : ℕ) (x : K)
    (u : Fin n → K) :
    kMonodromyMatrix n x u =
      fiveVertexMonodromy n (fun i ↦ x / u i) (fun i ↦ 1 - x / u i) := by
  change ((List.finRange n).map fun i ↦ embedAuxSite n i (kRMatrix (x / u i))).prod =
    fiveVertexMonodromy n (fun i ↦ x / u i) (fun i ↦ 1 - x / u i)
  rw [fiveVertexMonodromy_def]; simp only [fiveVertexR_eq_kRMatrix]

/-- The transpose of the K-theoretic auxiliary block `C(x)` equals `fiveVertexRowOp` at
`α_i = x / u_i`, `β_i = 1 - x / u_i`. -/
theorem monodromyC_transpose_eq_fiveVertexRowOp {K : Type*} [Field K] (n : ℕ) (x : K)
    (u : Fin n → K) :
    (monodromyC n x u)ᵀ =
      fiveVertexRowOp n (fun i ↦ x / u i) (fun i ↦ 1 - x / u i) := by
  ext s' s
  change kMonodromyMatrix n x u (1, s) (0, s') =
    fiveVertexRowOp n (fun i ↦ x / u i) (fun i ↦ 1 - x / u i) s' s
  rw [fiveVertexRowOp_apply, ← kMonodromyMatrix_eq_fiveVertexMonodromy]

/-! ### Physical spin states and lattice-model partition functions -/

/-- Spin configuration in `Fin n → Fin 2` with `1` on `S` and `0` outside `S`. -/
def stateOfFinset {n : ℕ} (S : Finset (Fin n)) : Fin n → Fin 2 := fun j ↦ if j ∈ S then 1 else 0

@[simp] theorem stateOfFinset_apply {n : ℕ} (S : Finset (Fin n)) (j : Fin n) :
    stateOfFinset S j = if j ∈ S then 1 else 0 := rfl

/-- Support finset `{j | s j = 1}` of a spin configuration `s : Fin n → Fin 2`. -/
def finsetOfState {n : ℕ} (s : Fin n → Fin 2) : Finset (Fin n) :=
  Finset.univ.filter fun j ↦ s j = 1

private theorem fin2_cases (x : Fin 2) : x = 0 ∨ x = 1 := by fin_cases x <;> simp

@[simp] theorem stateOfFinset_finsetOfState {n : ℕ} (s : Fin n → Fin 2) :
    stateOfFinset (finsetOfState s) = s := by
  funext j; simp only [stateOfFinset, finsetOfState, Finset.mem_filter, Finset.mem_univ, true_and]
  rcases fin2_cases (s j) with h | h <;> simp [h]

@[simp] theorem finsetOfState_stateOfFinset {n : ℕ} (S : Finset (Fin n)) :
    finsetOfState (stateOfFinset S) = S := by ext j; simp [finsetOfState, stateOfFinset]

/-- Bijection between spin configurations `Fin n → Fin 2` and subsets `Finset (Fin n)`. -/
def stateEquivFinset (n : ℕ) : (Fin n → Fin 2) ≃ Finset (Fin n) where
  toFun := finsetOfState; invFun := stateOfFinset
  left_inv := stateOfFinset_finsetOfState; right_inv := finsetOfState_stateOfFinset

/-- Physical spin configuration corresponding to a partition `λ` in the `k × (n - k)` box. -/
def subsetState {k n : ℕ} (hk : k ≤ n) (lam : BoxDiagram k (n - k)) : Fin n → Fin 2 :=
  stateOfFinset (subsetFinset hk lam)

/-- Unfolds `subsetState`. -/
theorem subsetState_def {k n : ℕ} (hk : k ≤ n) (lam : BoxDiagram k (n - k)) :
    subsetState hk lam = stateOfFinset (subsetFinset hk lam) := rfl

@[simp] theorem subsetState_apply {k n : ℕ} (hk : k ≤ n) (lam : BoxDiagram k (n - k)) (j : Fin n) :
    subsetState hk lam j = if j ∈ subsetFinset hk lam then 1 else 0 := rfl

/-- Vacuum spin configuration `|0, …, 0⟩` on `n` sites. -/
def vacuumState (n : ℕ) : Fin n → Fin 2 := fun _ ↦ 0

@[simp] theorem vacuumState_apply (n : ℕ) (j : Fin n) : vacuumState n j = 0 := rfl

/-- The empty subset corresponds to the vacuum state. -/
theorem stateOfFinset_empty (n : ℕ) :
    stateOfFinset (∅ : Finset (Fin n)) = vacuumState n := by
  funext j; simp [stateOfFinset, vacuumState]

/-- The $k$-row cohomological partition function for `λ ∈ BoxDiagram k (n - k)`
(`maindraft.tex`, lines 509--513). -/
def cohPartitionFunction {R : Type*} [CommRing R] (k n : ℕ) (hk : k ≤ n) (x : Fin k → R)
    (u : ℕ → R) (lam : BoxDiagram k (n - k)) : R :=
  ((List.finRange k).reverse.map fun i ↦ cohRowOp n (x i) (fun j ↦ u j.val)).prod
    (subsetState hk lam) (vacuumState n)

/-- Unfolds `cohPartitionFunction`. -/
theorem cohPartitionFunction_def {R : Type*} [CommRing R] (k n : ℕ) (hk : k ≤ n) (x : Fin k → R)
    (u : ℕ → R) (lam : BoxDiagram k (n - k)) :
    cohPartitionFunction k n hk x u lam =
      ((List.finRange k).reverse.map fun i ↦ cohRowOp n (x i) (fun j ↦ u j.val)).prod
        (subsetState hk lam) (vacuumState n) := rfl

/-- Denominator-free K-theoretic partition function in inverse equivariant parameters
`w_m = u_m⁻¹` over any commutative ring `R`. -/
def kPartitionFunctionInv {R : Type*} [CommRing R] (k n : ℕ) (hk : k ≤ n) (x : Fin k → R)
    (w : ℕ → R) (lam : BoxDiagram k (n - k)) : R :=
  ((List.finRange k).reverse.map fun i ↦
    fiveVertexRowOp n (fun j ↦ x i * w j.val) (fun j ↦ 1 - x i * w j.val)).prod
    (subsetState hk lam) (vacuumState n)

/-- Unfolds `kPartitionFunctionInv`. -/
theorem kPartitionFunctionInv_def {R : Type*} [CommRing R] (k n : ℕ) (hk : k ≤ n) (x : Fin k → R)
    (w : ℕ → R) (lam : BoxDiagram k (n - k)) :
    kPartitionFunctionInv k n hk x w lam =
      ((List.finRange k).reverse.map fun i ↦
        fiveVertexRowOp n (fun j ↦ x i * w j.val) (fun j ↦ 1 - x i * w j.val)).prod
        (subsetState hk lam) (vacuumState n) := rfl

/-- The $k$-row K-theoretic partition function for `λ ∈ BoxDiagram k (n - k)`
(`maindraft.tex`, lines 884--894). -/
def kPartitionFunction {K : Type*} [Field K] (k n : ℕ) (hk : k ≤ n) (x : Fin k → K)
    (u : ℕ → K) (lam : BoxDiagram k (n - k)) : K :=
  ((List.finRange k).reverse.map fun i ↦ (monodromyC n (x i) (fun j ↦ u j.val))ᵀ).prod
    (subsetState hk lam) (vacuumState n)

/-- Unfolds `kPartitionFunction`. -/
theorem kPartitionFunction_def {K : Type*} [Field K] (k n : ℕ) (hk : k ≤ n) (x : Fin k → K)
    (u : ℕ → K) (lam : BoxDiagram k (n - k)) :
    kPartitionFunction k n hk x u lam =
      ((List.finRange k).reverse.map fun i ↦ (monodromyC n (x i) (fun j ↦ u j.val))ᵀ).prod
        (subsetState hk lam) (vacuumState n) := rfl

/-- Expresses `kPartitionFunction` in terms of `kPartitionFunctionInv` at `w_m = u_m⁻¹`. -/
theorem kPartitionFunction_eq_kPartitionFunctionInv {K : Type*} [Field K] (k n : ℕ)
    (hk : k ≤ n) (x : Fin k → K) (u : ℕ → K) (lam : BoxDiagram k (n - k)) :
    kPartitionFunction k n hk x u lam =
      kPartitionFunctionInv k n hk x (fun m ↦ (u m)⁻¹) lam := by
  simp [kPartitionFunction, kPartitionFunctionInv, monodromyC_transpose_eq_fiveVertexRowOp,
    div_eq_mul_inv]

/-! ### Exact single-row transfer weight formula -/

private def fiveVertexAuxWeight {R : Type*} [CommRing R] :
    ∀ (n : ℕ), (Fin n → R) → (Fin n → R) → Fin 2 → (Fin n → Fin 2) → (Fin n → Fin 2) → R
  | 0, _, _, a, _, _ => if a = 0 then 1 else 0
  | n + 1, α, β, a, s, s' =>
    let α' := α ∘ Fin.succ; let β' := β ∘ Fin.succ; let s₁ := s ∘ Fin.succ; let s'₁ := s' ∘ Fin.succ
    if a = 0 then
      if s' 0 = 1 then 0 else if s 0 = 0 then fiveVertexAuxWeight n α' β' 0 s₁ s'₁
      else α 0 * fiveVertexAuxWeight n α' β' 1 s₁ s'₁
    else if s 0 = 0 then
      if s' 0 = 0 then β 0 * fiveVertexAuxWeight n α' β' 1 s₁ s'₁
      else fiveVertexAuxWeight n α' β' 0 s₁ s'₁
    else if s' 0 = 0 then 0 else fiveVertexAuxWeight n α' β' 1 s₁ s'₁

private theorem prod_embedAuxSite_succ {R : Type*} [CommRing R] {n : ℕ}
    (l : List (Fin n)) (M : Fin n → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) R)
    (b c : Fin 2) (s s' : Fin (n + 1) → Fin 2) :
    (l.map fun i ↦ embedAuxSite (n + 1) i.succ (M i)).prod (b, s) (c, s') =
      if s 0 = s' 0 then
        (l.map fun i ↦ embedAuxSite n i (M i)).prod (b, s ∘ Fin.succ) (c, s' ∘ Fin.succ)
      else 0 := by
  induction l generalizing b s with
  | nil =>
    simp only [List.map_nil, List.prod_nil, Matrix.one_apply, Prod.mk.injEq]
    by_cases h0 : s 0 = s' 0
    · have hfun : s = s' ↔ s ∘ Fin.succ = s' ∘ Fin.succ :=
        ⟨fun h ↦ by rw [h], fun h ↦ funext (Fin.cases h0 (congrFun h))⟩
      simp [h0, hfun]
    · have hne : s ≠ s' := fun h ↦ h0 (congrFun h 0); simp [h0, hne]
  | cons i tail ih =>
    simp only [List.map_cons, List.prod_cons, Matrix.mul_apply, Fintype.sum_prod_type,
      embedAuxSite_apply, ite_mul, zero_mul]
    by_cases h0 : s 0 = s' 0
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd h0 h)]
      refine Finset.sum_congr rfl fun a'' _ ↦ ?_
      rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n + 1) ↦ Fin 2)), Fintype.sum_prod_type]
      have hsplit : ∀ (x₀ : Fin 2) (x : Fin n → Fin 2),
          (∀ j : Fin (n + 1), j ≠ i.succ → s j = Fin.cons (α := fun _ ↦ Fin 2) x₀ x j) ↔
            x₀ = s 0 ∧ ∀ k : Fin n, k ≠ i → (s ∘ Fin.succ) k = x k := fun x₀ x ↦
        ⟨fun h ↦ ⟨(h 0 (Fin.succ_ne_zero i).symm).symm,
          fun k hk ↦ h k.succ ((Fin.succ_injective n).ne hk)⟩,
          fun ⟨hx₀, hx⟩ ↦ Fin.cases (fun _ ↦ hx₀.symm)
            (fun k hk ↦ hx k (fun h ↦ hk (congrArg Fin.succ h)))⟩
      simp only [Fin.consEquiv_apply, hsplit, ite_and, Finset.sum_ite_irrel, Finset.sum_const_zero]
      rw [Finset.sum_eq_single (s 0)]
      · simp only [↓reduceIte, ih, Fin.cons_zero, h0, Function.comp_def, Fin.cons_succ]
      · intro x₀ _ hx₀; simp [hx₀]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h0)]
      refine Finset.sum_eq_zero fun a'' _ ↦ Finset.sum_eq_zero fun s'' _ ↦ ?_
      split_ifs with h1
      · rw [ih]; split_ifs with h2
        · exact absurd ((h1 0 (Fin.succ_ne_zero i).symm).trans h2) h0
        · simp
      · simp

private theorem fiveVertexMonodromy_eq_auxWeight {R : Type*} [CommRing R] (n : ℕ)
    (α β : Fin n → R) (a : Fin 2) (s s' : Fin n → Fin 2) :
    fiveVertexMonodromy n α β (a, s) (0, s') = fiveVertexAuxWeight n α β a s s' := by
  induction n generalizing a with
  | zero =>
    simp only [fiveVertexMonodromy, List.finRange_zero, List.map_nil, List.prod_nil,
      Matrix.one_apply, Prod.mk.injEq, fiveVertexAuxWeight]
    have hs : s = s' := funext fun i ↦ Fin.elim0 i; simp [hs]
  | succ n ih =>
    simp only [fiveVertexMonodromy, List.finRange_succ, List.map_cons, List.map_map,
      Function.comp_def, List.prod_cons, Matrix.mul_apply, Fintype.sum_prod_type]
    have hstep : ∀ (b : Fin 2),
        (∑ s'' : Fin (n + 1) → Fin 2,
          embedAuxSite (n + 1) 0 (fiveVertexR (α 0) (β 0)) (a, s) (b, s'') *
            ((List.finRange n).map fun i ↦
              embedAuxSite (n + 1) i.succ (fiveVertexR (α i.succ) (β i.succ))).prod
              (b, s'') (0, s')) =
        fiveVertexR (α 0) (β 0) (a, s 0) (b, s' 0) *
          fiveVertexMonodromy n (α ∘ Fin.succ) (β ∘ Fin.succ) (b, s ∘ Fin.succ) (0,
            s' ∘ Fin.succ) := by
      intro b; simp_rw [prod_embedAuxSite_succ]
      rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n + 1) ↦ Fin 2)), Fintype.sum_prod_type]
      simp only [Fin.consEquiv_apply, Fin.cons_zero]
      have hrest : ∀ x : Fin n → Fin 2,
          (∀ j : Fin (n + 1), j ≠ 0 →
            s j = Fin.cons (α := fun _ ↦ Fin 2) (s' 0) x j) ↔ s ∘ Fin.succ = x :=
        fun x ↦ ⟨fun h ↦ funext fun k ↦ h k.succ (Fin.succ_ne_zero k),
          fun h j hj ↦ Fin.cases (fun h0 ↦ absurd rfl h0)
            (fun k _ ↦ congrFun h k) j hj⟩
      rw [Finset.sum_eq_single (s' 0)]
      · simp only [↓reduceIte, embedAuxSite_apply, hrest, ite_mul, zero_mul,
          Finset.sum_ite_eq, Finset.mem_univ, Function.comp_def]
        rfl
      · intro x₀ _ hx₀; simp [hx₀]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hstep, ih]; rw [Fin.sum_univ_two, fiveVertexAuxWeight]
    fin_cases a <;> rcases fin2_cases (s 0) with h0 | h0 <;>
      rcases fin2_cases (s' 0) with h0' | h0' <;> simp [h0, h0', fiveVertexR]

/-- Applying a ring homomorphism entrywise commutes with `fiveVertexRowOp`. -/
theorem map_fiveVertexRowOp {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (n : ℕ) (α β : Fin n → R) :
    f.mapMatrix (fiveVertexRowOp n α β) = fiveVertexRowOp n (f ∘ α) (f ∘ β) := by
  ext s' s
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, fiveVertexRowOp_apply,
    fiveVertexMonodromy_eq_auxWeight]
  have haux : ∀ (l : ℕ) (α₀ β₀ : Fin l → R) (a : Fin 2) (s₁ s₂ : Fin l → Fin 2),
      f (fiveVertexAuxWeight l α₀ β₀ a s₁ s₂) =
        fiveVertexAuxWeight l (f ∘ α₀) (f ∘ β₀) a s₁ s₂ := by
    intro l; induction l with
    | zero => intro α₀ β₀ a s₁ s₂; simp only [fiveVertexAuxWeight]; split_ifs <;> simp
    | succ l ihl =>
      intro α₀ β₀ a s₁ s₂; simp only [fiveVertexAuxWeight]
      split_ifs <;> simp [ihl, Function.comp_def]
  exact haux n α β 1 s s'

/-- Product of diagonal vertex weights `β_p` for `lo ≤ p < hi`. -/
def prodBeta {R : Type*} [CommRing R] (n : ℕ) (β : Fin n → R) (lo hi : ℕ) : R :=
  ∏ p ∈ Finset.Ico lo hi, if hp : p < n then β ⟨p, hp⟩ else 1

/-- Unfolds `prodBeta`. -/
theorem prodBeta_def {R : Type*} [CommRing R] (n : ℕ) (β : Fin n → R) (lo hi : ℕ) :
    prodBeta n β lo hi = ∏ p ∈ Finset.Ico lo hi, if hp : p < n then β ⟨p, hp⟩ else 1 := rfl

/-- Off-diagonal vertex weight `α_p` at site `p`. -/
def evalAlpha {R : Type*} [CommRing R] (n : ℕ) (α : Fin n → R) (p : ℕ) : R :=
  if hp : p < n then α ⟨p, hp⟩ else 0

/-- Unfolds `evalAlpha`. -/
theorem evalAlpha_def {R : Type*} [CommRing R] (n : ℕ) (α : Fin n → R) (p : ℕ) :
    evalAlpha n α p = if hp : p < n then α ⟨p, hp⟩ else 0 := rfl

@[simp] theorem prodBeta_self {R : Type*} [CommRing R] (n : ℕ) (β : Fin n → R) (a : ℕ) :
    prodBeta n β a a = 1 := by simp [prodBeta]

theorem prodBeta_eq_mul_succ {R : Type*} [CommRing R] {n : ℕ} (β : Fin n → R)
    {p hi : ℕ} (hp : p < n) (hphi : p < hi) :
    prodBeta n β p hi = β ⟨p, hp⟩ * prodBeta n β (p + 1) hi := by
  rw [prodBeta, Finset.prod_eq_prod_Ico_succ_bot hphi]; simp [hp, prodBeta]

theorem prodBeta_succ_succ {R : Type*} [CommRing R] {n : ℕ} (β : Fin (n + 1) → R)
    (lo hi : ℕ) :
    prodBeta (n + 1) β (lo + 1) (hi + 1) = prodBeta n (β ∘ Fin.succ) lo hi := by
  simp only [prodBeta]; symm
  refine Finset.prod_bij (fun p _ ↦ p + 1) (fun p hp ↦ ?_) (fun _ _ _ _ h ↦ Nat.succ_injective h)
    (fun q hq ↦ ?_) (fun p _ ↦ ?_)
  · simp only [Finset.mem_Ico] at hp ⊢; omega
  · simp only [Finset.mem_Ico] at hq
    exact ⟨q - 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
  · by_cases hp : p < n
    · simp [hp, Nat.succ_lt_succ hp]
    · simp [hp, show ¬ p + 1 < n + 1 by omega]

theorem evalAlpha_succ {R : Type*} [CommRing R] {n : ℕ} (α : Fin (n + 1) → R) (p : ℕ) :
    evalAlpha (n + 1) α (p + 1) = evalAlpha n (α ∘ Fin.succ) p := by
  by_cases hp : p < n
  · have hp1 : p + 1 < n + 1 := Nat.succ_lt_succ hp
    simp [evalAlpha, hp, hp1]
  · have hp1 : ¬ p + 1 < n + 1 := by omega
    simp [evalAlpha, hp, hp1]

/-- The `q`-th element of `S : Finset (Fin n)` in increasing order. -/
def nthElem {n : ℕ} (S : Finset (Fin n)) (q : ℕ) : ℕ :=
  if h : q < S.card then (S.orderEmbOfFin rfl ⟨q, h⟩ : ℕ) else 0

/-- Interlacing condition for auxiliary state `0` on the left. -/
def Interlaces0 {n : ℕ} (S T : Finset (Fin n)) : Prop :=
  S.card = T.card ∧
    ∀ q < S.card, nthElem S q < nthElem T q ∧ (q + 1 < S.card → nthElem T q ≤ nthElem S (q + 1))

/-- Interlacing condition for auxiliary state `1` on the left. -/
def Interlaces1 {n : ℕ} (S T : Finset (Fin n)) : Prop :=
  S.card + 1 = T.card ∧
    ∀ q < S.card, nthElem T q ≤ nthElem S q ∧ nthElem S q < nthElem T (q + 1)

/-- Single-row transfer weight with left auxiliary state `0` and right auxiliary state `0`. -/
noncomputable def rowWeight0 {R : Type*} [CommRing R] (n : ℕ) (α β : Fin n → R)
    (S T : Finset (Fin n)) : R := by
  classical
  exact if Interlaces0 S T then
    ∏ q ∈ Finset.range S.card,
      (if q = 0 then evalAlpha n α (nthElem S 0)
       else if nthElem S q = nthElem T (q - 1) then 1 else evalAlpha n α (nthElem S q)) *
        prodBeta n β (nthElem S q + 1) (nthElem T q)
  else 0

/-- Single-row transfer weight with left auxiliary state `1` and right auxiliary state `0`. -/
noncomputable def rowWeight1 {R : Type*} [CommRing R] (n : ℕ) (α β : Fin n → R)
    (S T : Finset (Fin n)) : R := by
  classical
  exact if Interlaces1 S T then
    prodBeta n β 0 (nthElem T 0) *
      ∏ q ∈ Finset.range S.card,
        (if nthElem S q = nthElem T q then 1 else evalAlpha n α (nthElem S q)) *
          prodBeta n β (nthElem S q + 1) (nthElem T (q + 1))
  else 0

/-- `rowWeight1` vanishes unless `S.card + 1 = T.card`. -/
theorem rowWeight1_eq_zero_of_card_ne {R : Type*} [CommRing R] (n : ℕ) (α β : Fin n → R)
    {S T : Finset (Fin n)} (hcard : S.card + 1 ≠ T.card) :
    rowWeight1 n α β S T = 0 := by
  unfold rowWeight1
  split_ifs with h1
  · exact absurd h1.1 hcard
  · rfl

private def tailFinset {n : ℕ} (S : Finset (Fin (n + 1))) : Finset (Fin n) :=
  Finset.univ.filter fun j : Fin n ↦ j.succ ∈ S

private theorem stateOfFinset_comp_succ {n : ℕ} (S : Finset (Fin (n + 1))) :
    stateOfFinset S ∘ Fin.succ = stateOfFinset (tailFinset S) := by
  funext j; simp [stateOfFinset, tailFinset]

private theorem card_tailFinset_of_notMem {n : ℕ} {S : Finset (Fin (n + 1))}
    (h0 : (0 : Fin (n + 1)) ∉ S) : (tailFinset S).card = S.card := by
  have hmap : S = (tailFinset S).map ⟨Fin.succ, Fin.succ_injective n⟩ := by
    ext x; refine Fin.cases (by simp [h0]) (fun j ↦ by simp [tailFinset]) x
  have hcard : ((tailFinset S).map ⟨Fin.succ, Fin.succ_injective n⟩).card = (tailFinset S).card :=
    Finset.card_map _
  rw [← hcard, ← hmap]

private theorem card_tailFinset_of_mem {n : ℕ} {S : Finset (Fin (n + 1))}
    (h0 : (0 : Fin (n + 1)) ∈ S) : (tailFinset S).card + 1 = S.card := by
  have hins : S = insert 0 ((tailFinset S).map ⟨Fin.succ, Fin.succ_injective n⟩) := by
    ext x; refine Fin.cases (by simp [h0]) (fun j ↦ by simp [tailFinset]) x
  have hnot : (0 : Fin (n + 1)) ∉ (tailFinset S).map ⟨Fin.succ, Fin.succ_injective n⟩ := by simp
  have hcard : ((tailFinset S).map ⟨Fin.succ, Fin.succ_injective n⟩).card = (tailFinset S).card :=
    Finset.card_map _
  rw [← hcard, ← Finset.card_insert_of_notMem hnot, ← hins]

private theorem nthElem_notMem_zero {n : ℕ} {S : Finset (Fin (n + 1))}
    (h0 : (0 : Fin (n + 1)) ∉ S) (q : ℕ) :
    nthElem S q = if q < (tailFinset S).card then nthElem (tailFinset S) q + 1 else 0 := by
  have hc := card_tailFinset_of_notMem h0
  have hmem : ∀ x : Fin (n + 1),
      x ∈ S ↔ x ∈ (tailFinset S).map ⟨Fin.succ, Fin.succ_injective n⟩ := by
    intro x; refine Fin.cases (by simp [h0]) (fun j ↦ by simp [tailFinset]) x
  by_cases hq : q < (tailFinset S).card
  · have hq' : q < S.card := by omega
    simp only [nthElem, hq, hq', ↓reduceDIte]
    let f : Fin S.card ↪o Fin (n + 1) := ((tailFinset S).orderEmbOfFin hc).trans
      ⟨⟨Fin.succ, Fin.succ_injective n⟩, Fin.succ_le_succ_iff⟩
    have hf : S.orderEmbOfFin rfl = f := (Finset.orderEmbOfFin_unique' rfl fun i ↦
      (hmem _).mpr (Finset.mem_map.mpr ⟨_, Finset.orderEmbOfFin_mem _ _ _, rfl⟩)).symm
    rw [hf]; rfl
  · have hq' : ¬ q < S.card := by omega
    simp [nthElem, hq, hq']

private theorem nthElem_notMem_zero_lt {n : ℕ} {S : Finset (Fin (n + 1))}
    (h0 : (0 : Fin (n + 1)) ∉ S) {q : ℕ} (hq : q < (tailFinset S).card) :
    nthElem S q = nthElem (tailFinset S) q + 1 := by
  rw [nthElem_notMem_zero h0, ite_eq_left_iff.mpr (fun h ↦ absurd hq h)]

private theorem nthElem_mem_zero {n : ℕ} {S : Finset (Fin (n + 1))}
    (h0 : (0 : Fin (n + 1)) ∈ S) :
    nthElem S 0 = 0 ∧ ∀ q : ℕ, nthElem S (q + 1) =
      if q < (tailFinset S).card then nthElem (tailFinset S) q + 1 else 0 := by
  have hc := card_tailFinset_of_mem h0
  have hmem : ∀ x : Fin (n + 1),
      x ∈ S ↔ x = 0 ∨ x ∈ (tailFinset S).map ⟨Fin.succ, Fin.succ_injective n⟩ := by
    intro x; refine Fin.cases (by simp [h0]) (fun j ↦ by simp [tailFinset]) x
  let e' := (tailFinset S).orderEmbOfFin rfl
  let g : Fin S.card → Fin (n + 1) :=
    fun i ↦ if hi : i.val = 0 then 0 else (e' ⟨i.val - 1, by omega⟩).succ
  let f : Fin S.card ↪o Fin (n + 1) := OrderEmbedding.ofStrictMono g
    (fun i j hij ↦ by
      rw [Fin.lt_def] at hij ⊢; dsimp only [g]
      split_ifs with hi hj hj
      · omega
      · exact Fin.succ_pos _
      · omega
      · exact Fin.succ_lt_succ_iff.mpr (e'.strictMono (Fin.lt_def.mpr (by dsimp; omega))))
  have hfg : ∀ i : Fin S.card, f i = g i := fun _ ↦ rfl
  have hf : S.orderEmbOfFin rfl = f := by
    refine (Finset.orderEmbOfFin_unique' rfl fun i ↦ (hmem _).mpr ?_).symm
    rcases Nat.eq_zero_or_pos i.val with hiz | hipos
    · left; rw [hfg]; simp [g, hiz]
    · right; refine Finset.mem_map.mpr ⟨e' ⟨i.val - 1, by omega⟩,
        Finset.orderEmbOfFin_mem _ _ _, ?_⟩
      rw [hfg]; dsimp only [g]
      simp [Nat.ne_of_gt hipos]
  refine ⟨?_, fun q ↦ ?_⟩
  · have hp : 0 < S.card := by omega
    simp only [nthElem, hp, ↓reduceDIte, hf, hfg]; simp [g]
  · by_cases hq : q < (tailFinset S).card
    · have hq' : q + 1 < S.card := by omega
      simp only [nthElem, hq, hq', ↓reduceDIte, hf, hfg]; simp [g, e']
    · have hq' : ¬ q + 1 < S.card := by omega
      simp [nthElem, hq, hq']

private theorem nthElem_mem_zero_succ_lt {n : ℕ} {S : Finset (Fin (n + 1))}
    (h0 : (0 : Fin (n + 1)) ∈ S) {q : ℕ} (hq : q < (tailFinset S).card) :
    nthElem S (q + 1) = nthElem (tailFinset S) q + 1 := by
  rw [(nthElem_mem_zero h0).2, ite_eq_left_iff.mpr (fun h ↦ absurd hq h)]

private theorem rowWeight0_step_notMem_notMem {R : Type*} [CommRing R] {n : ℕ}
    (α β : Fin (n + 1) → R) {S T : Finset (Fin (n + 1))} (hS0 : 0 ∉ S) (hT0 : 0 ∉ T) :
    rowWeight0 (n + 1) α β S T = rowWeight0 n (α ∘ Fin.succ) (β ∘ Fin.succ)
      (tailFinset S) (tailFinset T) := by
  have hcS := card_tailFinset_of_notMem hS0; have hcT := card_tailFinset_of_notMem hT0
  have hiff : Interlaces0 S T ↔ Interlaces0 (tailFinset S) (tailFinset T) :=
    ⟨fun ⟨hc, hq⟩ ↦ ⟨by omega, fun q hq' ↦ by
      have h1 := hq q (by omega)
      rw [nthElem_notMem_zero_lt hS0 hq', nthElem_notMem_zero_lt hT0 (by omega)] at h1
      refine ⟨by omega, fun h2 ↦ ?_⟩; have h3 := h1.2 (by omega)
      rw [nthElem_notMem_zero_lt hS0 h2] at h3; omega⟩,
    fun ⟨hc, hq⟩ ↦ ⟨by omega, fun q hq' ↦ by
      have h1 := hq q (by omega)
      rw [nthElem_notMem_zero_lt hS0 (by omega), nthElem_notMem_zero_lt hT0 (by omega)]
      refine ⟨by omega, fun h2 ↦ ?_⟩; have h3 := h1.2 (by omega)
      rw [nthElem_notMem_zero_lt hS0 (by omega)]; omega⟩⟩
  by_cases h0 : Interlaces0 S T
  · have h0' := hiff.mp h0; have hc := h0'.1
    simp only [rowWeight0, h0, h0', ↓reduceIte, ← hcS]
    refine Finset.prod_congr rfl fun q hq ↦ ?_; rw [Finset.mem_range] at hq
    have hqT : q < (tailFinset T).card := by omega
    have hq0 : (0 : ℕ) < (tailFinset S).card := by omega
    rw [nthElem_notMem_zero_lt hS0 hq, nthElem_notMem_zero_lt hT0 hqT,
      nthElem_notMem_zero_lt hS0 hq0]
    simp_rw [evalAlpha_succ, prodBeta_succ_succ]
    by_cases hqz : q = 0
    · simp [hqz]
    · rw [nthElem_notMem_zero_lt hT0 (by omega : q - 1 < (tailFinset T).card)]; simp [hqz]
  · have h0' : ¬ Interlaces0 (tailFinset S) (tailFinset T) := fun h ↦ h0 (hiff.mpr h)
    simp [rowWeight0, h0, h0']

private theorem rowWeight0_step_mem_notMem {R : Type*} [CommRing R] {n : ℕ}
    (α β : Fin (n + 1) → R) {S T : Finset (Fin (n + 1))} (hS0 : 0 ∈ S) (hT0 : 0 ∉ T) :
    rowWeight0 (n + 1) α β S T = α 0 * rowWeight1 n (α ∘ Fin.succ) (β ∘ Fin.succ)
      (tailFinset S) (tailFinset T) := by
  have hcS := card_tailFinset_of_mem hS0; have hcT := card_tailFinset_of_notMem hT0
  have hs0 := (nthElem_mem_zero hS0).1
  have hiff : Interlaces0 S T ↔ Interlaces1 (tailFinset S) (tailFinset T) := by
    refine ⟨fun ⟨hc, hq⟩ ↦ ⟨by omega, fun q hq' ↦ ?_⟩, fun ⟨hc, hq⟩ ↦ ⟨by omega, fun q hq' ↦ ?_⟩⟩
    · have h1 := (hq q (by omega)).2 (by omega); have h2 := (hq (q + 1) (by omega)).1
      rw [nthElem_notMem_zero_lt hT0 (by omega), nthElem_mem_zero_succ_lt hS0 hq'] at h1 h2; omega
    · rcases Nat.eq_zero_or_pos q with rfl | hqpos
      · refine ⟨by rw [hs0, nthElem_notMem_zero_lt hT0 (by omega)]; omega, fun _ ↦ ?_⟩
        have h1 := (hq 0 (by omega)).1
        rw [nthElem_notMem_zero_lt hT0 (by omega), nthElem_mem_zero_succ_lt hS0 (by omega)]; omega
      · obtain ⟨q', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hqpos)
        simp only [Nat.succ_eq_add_one] at hq' ⊢; have h1 := (hq q' (by omega)).2
        refine ⟨?_, fun _ ↦ ?_⟩
        · rw [nthElem_mem_zero_succ_lt hS0 (by omega), nthElem_notMem_zero_lt hT0 (by omega)]; omega
        · have h3 := (hq (q' + 1) (by omega)).1
          rw [nthElem_notMem_zero_lt hT0 (by omega), nthElem_mem_zero_succ_lt hS0 (by omega)]; omega
  by_cases h0 : Interlaces0 S T
  · have h1 := hiff.mp h0; have hc := h1.1
    simp only [rowWeight0, rowWeight1, h0, h1, ↓reduceIte, ← hcS, Finset.prod_range_succ']
    have hzero : evalAlpha (n + 1) α (nthElem S 0) *
        prodBeta (n + 1) β (nthElem S 0 + 1) (nthElem T 0) =
        α 0 * prodBeta n (β ∘ Fin.succ) 0 (nthElem (tailFinset T) 0) := by
      simp [hs0, evalAlpha, nthElem_notMem_zero_lt hT0 (by omega : 0 < (tailFinset T).card),
        prodBeta_succ_succ]
    rw [hzero, mul_comm _ (α 0 * _), mul_assoc]; congr 1; congr 1
    refine Finset.prod_congr rfl fun r hr ↦ ?_; rw [Finset.mem_range] at hr
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    rw [nthElem_mem_zero_succ_lt hS0 hr, nthElem_notMem_zero_lt hT0 (by omega),
      nthElem_notMem_zero_lt hT0 (by omega : r + 1 < (tailFinset T).card)]
    simp_rw [evalAlpha_succ, prodBeta_succ_succ]; simp
  · simp [rowWeight0, rowWeight1, h0,
      show ¬ Interlaces1 (tailFinset S) (tailFinset T) from fun h ↦ h0 (hiff.mpr h)]

private theorem rowWeight1_step_mem_mem {R : Type*} [CommRing R] {n : ℕ}
    (α β : Fin (n + 1) → R) {S T : Finset (Fin (n + 1))} (hS0 : 0 ∈ S) (hT0 : 0 ∈ T) :
    rowWeight1 (n + 1) α β S T = rowWeight1 n (α ∘ Fin.succ) (β ∘ Fin.succ)
      (tailFinset S) (tailFinset T) := by
  have hcS := card_tailFinset_of_mem hS0; have hcT := card_tailFinset_of_mem hT0
  have hs0 := (nthElem_mem_zero hS0).1; have ht0 := (nthElem_mem_zero hT0).1
  have hiff : Interlaces1 S T ↔ Interlaces1 (tailFinset S) (tailFinset T) := by
    refine ⟨fun ⟨hc, hq⟩ ↦ ⟨by omega, fun q hq' ↦ ?_⟩, fun ⟨hc, hq⟩ ↦ ⟨by omega, fun q hq' ↦ ?_⟩⟩
    · have h1 := hq (q + 1) (by omega)
      rw [nthElem_mem_zero_succ_lt hS0 hq', nthElem_mem_zero_succ_lt hT0 (by omega),
        nthElem_mem_zero_succ_lt hT0 (by omega)] at h1; omega
    · rcases Nat.eq_zero_or_pos q with rfl | hqpos
      · rw [hs0, ht0, nthElem_mem_zero_succ_lt hT0 (by omega)]; omega
      · obtain ⟨q', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hqpos)
        simp only [Nat.succ_eq_add_one] at hq' ⊢; have h1 := hq q' (by omega)
        rw [nthElem_mem_zero_succ_lt hS0 (by omega), nthElem_mem_zero_succ_lt hT0 (by omega),
          nthElem_mem_zero_succ_lt hT0 (by omega)]; omega
  by_cases h1 : Interlaces1 S T
  · have h1' := hiff.mp h1; have hc := h1'.1
    simp only [rowWeight1, h1, h1', ↓reduceIte, ← hcS, Finset.prod_range_succ', ht0, prodBeta_self,
      one_mul]
    have hzero : (if nthElem S 0 = 0 then 1 else evalAlpha (n + 1) α (nthElem S 0)) *
        prodBeta (n + 1) β (nthElem S 0 + 1) (nthElem T (0 + 1)) =
        prodBeta n (β ∘ Fin.succ) 0 (nthElem (tailFinset T) 0) := by
      simp [hs0, nthElem_mem_zero_succ_lt hT0 (by omega : 0 < (tailFinset T).card),
        prodBeta_succ_succ]
    rw [hzero, mul_comm]; congr 1
    refine Finset.prod_congr rfl fun r hr ↦ ?_; rw [Finset.mem_range] at hr
    rw [nthElem_mem_zero_succ_lt hS0 hr, nthElem_mem_zero_succ_lt hT0 (by omega),
      nthElem_mem_zero_succ_lt hT0 (by omega : r + 1 < (tailFinset T).card)]
    simp_rw [evalAlpha_succ, prodBeta_succ_succ]; simp
  · simp [rowWeight1, h1,
      show ¬ Interlaces1 (tailFinset S) (tailFinset T) from fun h ↦ h1 (hiff.mpr h)]

private theorem rowWeight1_step_notMem_mem {R : Type*} [CommRing R] {n : ℕ}
    (α β : Fin (n + 1) → R) {S T : Finset (Fin (n + 1))} (hS0 : 0 ∉ S) (hT0 : 0 ∈ T) :
    rowWeight1 (n + 1) α β S T = rowWeight0 n (α ∘ Fin.succ) (β ∘ Fin.succ)
      (tailFinset S) (tailFinset T) := by
  have hcS := card_tailFinset_of_notMem hS0; have hcT := card_tailFinset_of_mem hT0
  have ht0 := (nthElem_mem_zero hT0).1
  have hiff : Interlaces1 S T ↔ Interlaces0 (tailFinset S) (tailFinset T) := by
    refine ⟨fun ⟨hc, hq⟩ ↦ ⟨by omega, fun q hq' ↦ ?_⟩, fun ⟨hc, hq⟩ ↦ ⟨by omega, fun q hq' ↦ ?_⟩⟩
    · have h1 := (hq q (by omega)).2
      rw [nthElem_notMem_zero_lt hS0 hq', nthElem_mem_zero_succ_lt hT0 (by omega)] at h1
      refine ⟨by omega, fun h2 ↦ ?_⟩; have h3 := (hq (q + 1) (by omega)).1
      rw [nthElem_notMem_zero_lt hS0 h2, nthElem_mem_zero_succ_lt hT0 (by omega)] at h3; omega
    · have h1 := hq q (by omega)
      rw [nthElem_notMem_zero_lt hS0 (by omega), nthElem_mem_zero_succ_lt hT0 (by omega)]
      refine ⟨?_, by omega⟩
      rcases Nat.eq_zero_or_pos q with rfl | hqpos
      · rw [ht0]; omega
      · obtain ⟨q', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hqpos)
        simp only [Nat.succ_eq_add_one]; have h2 := (hq q' (by omega)).2 (by omega)
        rw [nthElem_mem_zero_succ_lt hT0 (by omega)]; omega
  by_cases h1 : Interlaces1 S T
  · have h0' := hiff.mp h1; have hc := h0'.1
    simp only [rowWeight1, rowWeight0, h1, h0', ↓reduceIte, ← hcS, ht0, prodBeta_self, one_mul]
    refine Finset.prod_congr rfl fun q hq ↦ ?_; rw [Finset.mem_range] at hq
    have hqT : q < (tailFinset T).card := by omega
    have hq0 : (0 : ℕ) < (tailFinset S).card := by omega
    rcases Nat.eq_zero_or_pos q with rfl | hqpos
    · rw [nthElem_notMem_zero_lt hS0 hq, nthElem_mem_zero_succ_lt hT0 hqT, ht0]
      simp_rw [evalAlpha_succ, prodBeta_succ_succ]; simp
    · obtain ⟨q', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hqpos)
      rw [nthElem_notMem_zero_lt hS0 hq, nthElem_mem_zero_succ_lt hT0 hqT,
        nthElem_mem_zero_succ_lt hT0 (by omega : q' < (tailFinset T).card)]
      simp_rw [evalAlpha_succ, prodBeta_succ_succ]; simp
  · simp [rowWeight1, rowWeight0, h1,
      show ¬ Interlaces0 (tailFinset S) (tailFinset T) from fun h ↦ h1 (hiff.mpr h)]

private theorem rowWeight1_step_notMem_notMem {R : Type*} [CommRing R] {n : ℕ}
    (α β : Fin (n + 1) → R) {S T : Finset (Fin (n + 1))} (hS0 : 0 ∉ S) (hT0 : 0 ∉ T) :
    rowWeight1 (n + 1) α β S T = β 0 * rowWeight1 n (α ∘ Fin.succ) (β ∘ Fin.succ)
      (tailFinset S) (tailFinset T) := by
  have hcS := card_tailFinset_of_notMem hS0; have hcT := card_tailFinset_of_notMem hT0
  have hiff : Interlaces1 S T ↔ Interlaces1 (tailFinset S) (tailFinset T) := by
    refine ⟨fun ⟨hc, hq⟩ ↦ ⟨by omega, fun q hq' ↦ ?_⟩, fun ⟨hc, hq⟩ ↦ ⟨by omega, fun q hq' ↦ ?_⟩⟩
    · have h1 := hq q (by omega)
      rw [nthElem_notMem_zero_lt hS0 hq', nthElem_notMem_zero_lt hT0 (by omega),
        nthElem_notMem_zero_lt hT0 (by omega)] at h1; omega
    · have h1 := hq q (by omega)
      rw [nthElem_notMem_zero_lt hS0 (by omega), nthElem_notMem_zero_lt hT0 (by omega),
        nthElem_notMem_zero_lt hT0 (by omega)]; omega
  by_cases h1 : Interlaces1 S T
  · have h1' := hiff.mp h1; have hc := h1'.1
    simp only [rowWeight1, h1, h1', ↓reduceIte, ← hcS]
    rw [nthElem_notMem_zero_lt hT0 (by omega : 0 < (tailFinset T).card),
      prodBeta_eq_mul_succ β (Nat.zero_lt_succ n) (Nat.zero_lt_succ _),
      prodBeta_succ_succ, mul_assoc]
    congr 1; congr 1
    refine Finset.prod_congr rfl fun q hq ↦ ?_; rw [Finset.mem_range] at hq
    rw [nthElem_notMem_zero_lt hS0 hq, nthElem_notMem_zero_lt hT0 (by omega),
      nthElem_notMem_zero_lt hT0 (by omega : q + 1 < (tailFinset T).card)]
    simp_rw [evalAlpha_succ, prodBeta_succ_succ]; simp
  · simp [rowWeight1, h1,
      show ¬ Interlaces1 (tailFinset S) (tailFinset T) from fun h ↦ h1 (hiff.mpr h)]

private theorem auxWeight_stateOfFinset {R : Type*} [CommRing R] (n : ℕ) (α β : Fin n → R)
    (S T : Finset (Fin n)) :
    fiveVertexAuxWeight n α β 0 (stateOfFinset S) (stateOfFinset T) = rowWeight0 n α β S T ∧
    fiveVertexAuxWeight n α β 1 (stateOfFinset S) (stateOfFinset T) = rowWeight1 n α β S T := by
  induction n with
  | zero =>
    obtain rfl : S = ∅ := Finset.eq_empty_of_forall_notMem fun x _ ↦ Fin.elim0 x
    obtain rfl : T = ∅ := Finset.eq_empty_of_forall_notMem fun x _ ↦ Fin.elim0 x
    simp [fiveVertexAuxWeight, rowWeight0, rowWeight1,
      show Interlaces0 (∅ : Finset (Fin 0)) ∅ from ⟨rfl, fun _ h ↦ by simp at h⟩,
      show ¬ Interlaces1 (∅ : Finset (Fin 0)) ∅ from fun ⟨h, _⟩ ↦ by simp at h]
  | succ n ih =>
    obtain ⟨ih0, ih1⟩ := ih (α ∘ Fin.succ) (β ∘ Fin.succ) (tailFinset S) (tailFinset T)
    refine ⟨?_, ?_⟩ <;> simp only [fiveVertexAuxWeight, stateOfFinset_apply,
        stateOfFinset_comp_succ]
    · by_cases hT0 : (0 : Fin (n + 1)) ∈ T
      · have hnot : ¬ Interlaces0 S T := fun ⟨hc, hq⟩ ↦ by
          have := (hq 0 (hc ▸ Finset.card_pos.mpr ⟨0, hT0⟩)).1
          rw [(nthElem_mem_zero hT0).1] at this; omega
        simp [hT0, rowWeight0, hnot]
      · by_cases hS0 : (0 : Fin (n + 1)) ∈ S
        · simp [hT0, hS0, ih1, rowWeight0_step_mem_notMem]
        · simp [hT0, hS0, ih0, rowWeight0_step_notMem_notMem]
    · by_cases hS0 : (0 : Fin (n + 1)) ∈ S
      · by_cases hT0 : (0 : Fin (n + 1)) ∈ T
        · simp [hS0, hT0, ih1, rowWeight1_step_mem_mem]
        · have hnot : ¬ Interlaces1 S T := fun ⟨hc, hq⟩ ↦ by
            have hle := (hq 0 (Finset.card_pos.mpr ⟨0, hS0⟩)).1
            have hcT := card_tailFinset_of_notMem hT0
            rw [(nthElem_mem_zero hS0).1, nthElem_notMem_zero_lt hT0 (by omega)] at hle; omega
          simp [hS0, hT0, rowWeight1, hnot]
      · by_cases hT0 : (0 : Fin (n + 1)) ∈ T
        · simp [hS0, hT0, ih0, rowWeight1_step_notMem_mem]
        · simp [hS0, hT0, ih1, rowWeight1_step_notMem_notMem]

/-- Matrix element of `fiveVertexRowOp` between subset states `(stateOfFinset S)` and
`(stateOfFinset T)`. -/
theorem fiveVertexRowOp_stateOfFinset {R : Type*} [CommRing R] (n : ℕ)
    (α β : Fin n → R) (S T : Finset (Fin n)) :
    fiveVertexRowOp n α β (stateOfFinset T) (stateOfFinset S) = rowWeight1 n α β S T := by
  rw [fiveVertexRowOp_apply, fiveVertexMonodromy_eq_auxWeight]
  exact (auxWeight_stateOfFinset n α β S T).2

/-! ### Partition-sum bridge, multilinear column sums, and telescoping identities -/

private theorem nthElem_subsetFinset {k n : ℕ} (hk : k ≤ n) (lam : BoxDiagram k (n - k))
    {q : ℕ} (hq : q < k) :
    nthElem (subsetFinset hk lam) q = (subsetEmb hk lam ⟨q, hq⟩ : ℕ) := by
  have hc := card_subsetFinset hk lam; have hq' : q < (subsetFinset hk lam).card := by omega
  simp only [nthElem, hq', ↓reduceDIte]
  have hemb : (subsetFinset hk lam).orderEmbOfFin rfl =
      (OrderEmbedding.ofStrictMono (fun i : Fin (subsetFinset hk lam).card ↦ finCongr hc i)
        fun _ _ h ↦ h).trans (subsetEmb hk lam) :=
    (Finset.orderEmbOfFin_unique' rfl fun i ↦ (mem_subsetFinset_iff hk).mpr
      ⟨finCongr hc i, rfl⟩).symm
  rw [hemb]; rfl

/-- Evaluates `rowWeight1` between `subsetFinset hm μ` and `subsetFinset hm1 lam`. -/
theorem rowWeight1_subsetFinset {R : Type*} [CommRing R] {m n : ℕ} (hm : m ≤ n)
    (hm1 : m + 1 ≤ n) (α β : Fin n → R) (μ : BoxDiagram m (n - m))
    (lam : BoxDiagram (m + 1) (n - (m + 1))) :
    let s : Fin m → ℕ := fun q ↦ (subsetEmb hm μ q : ℕ)
    let t : Fin (m + 1) → ℕ := fun q ↦ (subsetEmb hm1 lam q : ℕ)
    rowWeight1 n α β (subsetFinset hm μ) (subsetFinset hm1 lam) =
      if ∀ q : Fin m, s q ∈ Finset.Ico (t q.castSucc) (t q.succ) then
        prodBeta n β 0 (t 0) * ∏ q : Fin m,
          (if s q = t q.castSucc then 1 else evalAlpha n α (s q)) *
            prodBeta n β (s q + 1) (t q.succ)
      else 0 := by
  intro s t; have hcS := card_subsetFinset hm μ; have hcT := card_subsetFinset hm1 lam
  have hiff : Interlaces1 (subsetFinset hm μ) (subsetFinset hm1 lam) ↔
      ∀ q : Fin m, s q ∈ Finset.Ico (t q.castSucc) (t q.succ) :=
    ⟨fun ⟨_, hq⟩ q ↦ by
      have h1 := hq q.val (by omega)
      rw [nthElem_subsetFinset hm μ q.isLt, nthElem_subsetFinset hm1 lam (by omega),
        nthElem_subsetFinset hm1 lam (by omega)] at h1; exact Finset.mem_Ico.mpr h1,
    fun hq ↦ ⟨by omega, fun q hq' ↦ by
      have h1 := Finset.mem_Ico.mp (hq ⟨q, by omega⟩)
      rw [nthElem_subsetFinset hm μ (by omega), nthElem_subsetFinset hm1 lam (by omega),
        nthElem_subsetFinset hm1 lam (by omega)]; exact h1⟩⟩
  by_cases h1 : Interlaces1 (subsetFinset hm μ) (subsetFinset hm1 lam)
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd (hiff.mp h1) h]
    simp only [rowWeight1, h1, ↓reduceIte, hcS, ← Fin.prod_univ_eq_prod_range,
      nthElem_subsetFinset hm1 lam (Nat.zero_lt_succ m)]
    congr 1; refine Finset.prod_congr rfl fun q _ ↦ ?_
    rw [nthElem_subsetFinset hm μ q.isLt, nthElem_subsetFinset hm1 lam (by omega),
      nthElem_subsetFinset hm1 lam (by omega)]; rfl
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd (hiff.mpr h) h1]; simp [rowWeight1, h1]

/-- Rewrites a sum over `BoxDiagram m (n - m)` weighted by `rowWeight1` as a `piFinset` sum over
interlacing intervals. -/
theorem sum_rowWeight1_mul_boxDiagram {R : Type*} [CommRing R] {m n : ℕ} (hm : m ≤ n)
    (hm1 : m + 1 ≤ n) (α β : Fin n → R) (lam : BoxDiagram (m + 1) (n - (m + 1)))
    (g : (Fin m → ℕ) → R) :
    let t : Fin (m + 1) → ℕ := fun q ↦ (subsetEmb hm1 lam q : ℕ)
    (∑ μ : BoxDiagram m (n - m),
      rowWeight1 n α β (subsetFinset hm μ) (subsetFinset hm1 lam) *
        g (fun q : Fin m ↦ (subsetEmb hm μ q : ℕ))) =
    prodBeta n β 0 (t 0) *
      ∑ f ∈ Fintype.piFinset (fun q : Fin m ↦ Finset.Ico (t q.castSucc) (t q.succ)),
        (∏ q : Fin m, (if f q = t q.castSucc then 1 else evalAlpha n α (f q)) *
          prodBeta n β (f q + 1) (t q.succ)) * g f := by
  intro t
  let P (μ : BoxDiagram m (n - m)) : Prop :=
    ∀ q : Fin m, (subsetEmb hm μ q : ℕ) ∈ Finset.Ico (t q.castSucc) (t q.succ)
  rw [← Finset.sum_filter_of_ne (p := P)]
  swap
  · intro μ _ hne; by_contra hP; apply hne
    rw [rowWeight1_subsetFinset hm hm1 α β μ lam, ite_eq_right_iff.mpr fun h ↦ absurd h hP,
      zero_mul]
  have hcon : ∀ μ ∈ Finset.univ.filter P,
      rowWeight1 n α β (subsetFinset hm μ) (subsetFinset hm1 lam) *
          g (fun q : Fin m ↦ (subsetEmb hm μ q : ℕ)) =
        prodBeta n β 0 (t 0) * ((∏ q : Fin m, (if (subsetEmb hm μ q : ℕ) = t q.castSucc then 1
          else evalAlpha n α (subsetEmb hm μ q : ℕ)) *
            prodBeta n β ((subsetEmb hm μ q : ℕ) + 1) (t q.succ)) *
          g (fun q : Fin m ↦ (subsetEmb hm μ q : ℕ))) := fun μ hμ ↦ by
    rw [rowWeight1_subsetFinset hm hm1 α β μ lam,
      ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_filter.mp hμ).2 h, mul_assoc]
  rw [Finset.sum_congr rfl hcon, ← Finset.mul_sum]; congr 1
  refine Finset.sum_bij (fun μ _ q ↦ (subsetEmb hm μ q : ℕ))
    (fun μ hμ ↦ Fintype.mem_piFinset.mpr (Finset.mem_filter.mp hμ).2)
    (fun _ _ _ _ h ↦ subsetFinset_injective hm (by
      ext x; simp only [mem_subsetFinset_iff, Fin.ext_iff]
      exact ⟨fun ⟨q, hq⟩ ↦ ⟨q, (congrFun h q).symm.trans hq⟩,
        fun ⟨q, hq⟩ ↦ ⟨q, (congrFun h q).trans hq⟩⟩))
    (fun f hf ↦ ?_) (fun _ _ ↦ rfl)
  have hf' := Fintype.mem_piFinset.mp hf
  let r : Fin m ↪o Fin n := OrderEmbedding.ofStrictMono (fun q : Fin m ↦ (⟨f q, by
      have hfq := Finset.mem_Ico.mp (hf' q); have hlt := (subsetEmb hm1 lam q.succ).isLt
      dsimp only [t] at hfq; omega⟩ : Fin n)) fun a b hab ↦ by
    rw [Fin.lt_def] at hab ⊢; have ha := Finset.mem_Ico.mp (hf' a)
    have hb := Finset.mem_Ico.mp (hf' b)
    have ht_le : (subsetEmb hm1 lam a.succ : ℕ) ≤ (subsetEmb hm1 lam b.castSucc : ℕ) :=
      (subsetEmb hm1 lam).monotone (Fin.le_def.mpr (by dsimp; omega))
    dsimp only [t] at ha hb; dsimp only; omega
  let S : Set.powersetCard (Fin n) m := ⟨Finset.univ.image r, Set.powersetCard.mem_iff.mpr
    (by rw [Finset.card_image_of_injective _ r.injective, Finset.card_fin])⟩
  let μ : BoxDiagram m (n - m) := (boxDiagramEquivPowersetCard hm).symm S
  have hemb : subsetEmb hm μ = r :=
    (Finset.orderEmbOfFin_unique' (card_subsetFinset hm μ) fun i ↦
      (mem_subsetFinset_iff hm).mpr ⟨i, rfl⟩).trans (Finset.orderEmbOfFin_unique'
        (card_subsetFinset hm μ) fun i ↦ by
          rw [subsetFinset_boxDiagramEquivPowersetCard_symm hm S, Finset.mem_image]
          exact ⟨i, Finset.mem_univ i, rfl⟩).symm
  exact ⟨μ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun q ↦ by
    rw [congrArg Fin.val (DFunLike.congr_fun hemb q)]; exact hf' q⟩,
    funext fun q ↦ congrArg Fin.val (DFunLike.congr_fun hemb q)⟩

/-- Multilinear column expansion for a determinant summed over `Fintype.piFinset`. -/
theorem sum_piFinset_mul_det {R : Type*} [CommRing R] {m : ℕ}
    (t : Fin m → Finset ℕ) (w : Fin m → ℕ → R) (v : Fin m → Fin m → ℕ → R) :
    (∑ s ∈ Fintype.piFinset t,
      (∏ r : Fin m, w r (s r)) * (Matrix.of fun i r : Fin m ↦ v r i (s r)).det) =
    (Matrix.of fun i r : Fin m ↦ ∑ a ∈ t r, w r a * v r i a).det := by
  have htr : ∀ (f : Fin m → Fin m → R),
      (Matrix.of fun i r : Fin m ↦ f r i).det = (Matrix.of fun r i : Fin m ↦ f r i).det :=
    fun f ↦ (Matrix.det_transpose (Matrix.of fun i r : Fin m ↦ f r i)).symm
  rw [htr, show (Matrix.of fun r i : Fin m ↦ ∑ a ∈ t r, w r a * v r i a).det =
      Matrix.detRowAlternating (fun r ↦ ∑ a ∈ t r, fun i ↦ w r a * v r i a) from
    congrArg Matrix.detRowAlternating (by ext r i; simp)]
  have hml := (Matrix.detRowAlternating (R := R) (n := Fin m)).toMultilinearMap.map_sum_finset
    (fun r a i ↦ w r a * v r i a) t
  simp only [AlternatingMap.coe_multilinearMap] at hml; rw [hml]
  refine Finset.sum_congr rfl fun s _ ↦ ?_; rw [htr]
  change (∏ r : Fin m, w r (s r)) * (Matrix.of fun r i : Fin m ↦ v r i (s r)).det =
    (Matrix.of fun r i : Fin m ↦ w r (s r) * v r i (s r)).det
  rw [show (Matrix.of fun r i : Fin m ↦ w r (s r) * v r i (s r)) =
      Matrix.diagonal (fun r : Fin m ↦ w r (s r)) * Matrix.of fun r i : Fin m ↦ v r i (s r) from
    by ext r i; simp [Matrix.diagonal_mul], Matrix.det_mul, Matrix.det_diagonal]

private def elimMat {R : Type*} [CommRing R] {m : ℕ} (d : R) (c : Fin m → R) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) R :=
  Matrix.of fun a b : Fin (m + 1) ↦ if a = b then (if a = Fin.last m then 1 else d)
    else if a.val = b.val + 1 then (if hb : b.val < m then -c ⟨b.val, hb⟩ else 0) else 0

/-- Column-elimination determinant identity for an `(m + 1) × (m + 1)` matrix whose last row
is annihilated by adjacent column operations `d * col_j - c_j * col_{j+1}`. -/
theorem det_mul_elimMat_eq {R : Type*} [CommRing R] {m : ℕ}
    (M : Matrix (Fin (m + 1)) (Fin (m + 1)) R) (d : R) (c : Fin m → R)
    (hrow : ∀ j : Fin m, d * M (Fin.last m) j.castSucc - c j * M (Fin.last m) j.succ = 0) :
    M.det * d ^ m = M (Fin.last m) (Fin.last m) * (Matrix.of fun i j : Fin m ↦
      d * M i.castSucc j.castSucc - c j * M i.castSucc j.succ).det := by
  have hdetU : (elimMat d c).det = d ^ m := by
    rw [Matrix.det_of_isLowerTriangular _ (fun i j hij ↦ by
      have hij' : i < j := OrderDual.toDual_lt_toDual.mp hij
      simp [elimMat, ne_of_lt hij', show i.val ≠ j.val + 1 by have := Fin.lt_def.mp hij'; omega]),
      Fin.prod_univ_castSucc]; simp [elimMat, Fin.castSucc_ne_last]
  have hcol_cast : ∀ (i : Fin (m + 1)) (j : Fin m),
      (M * elimMat d c) i j.castSucc = d * M i j.castSucc - c j * M i j.succ := fun i j ↦ by
    simp only [Matrix.mul_apply]
    have hj_ne : j.castSucc ≠ Fin.last m := Fin.castSucc_ne_last j
    have hsucc_ne : j.succ ≠ j.castSucc := (Fin.castSucc_lt_succ (i := j)).ne'
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j.castSucc),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hsucc_ne, Finset.mem_univ j.succ⟩),
      Finset.sum_eq_zero (fun x hx ↦ by
        rw [Finset.mem_erase, Finset.mem_erase] at hx
        simp [elimMat, hx.2.1, show x.val ≠ j.val + 1 from fun h ↦ hx.1 (Fin.ext h)]), add_zero]
    simp only [elimMat, Matrix.of_apply, ↓reduceIte, hj_ne, hsucc_ne,
      Fin.val_succ, Fin.val_castSucc, j.isLt, ↓reduceDIte]; ring
  have hcol_last : ∀ i : Fin (m + 1), (M * elimMat d c) i (Fin.last m) = M i (Fin.last m) :=
    fun i ↦ by
      simp only [Matrix.mul_apply, elimMat, Matrix.of_apply]
      rw [Finset.sum_eq_single (Fin.last m) (fun _ _ hx ↦ by simp [hx])
        (fun h ↦ absurd (Finset.mem_univ _) h)]; simp
  rw [← hdetU, ← Matrix.det_mul, Matrix.det_succ_row (M * elimMat d c) (Fin.last m),
    Fin.sum_univ_castSucc, Finset.sum_eq_zero (fun j _ ↦ by rw [hcol_cast, hrow j, mul_zero,
      zero_mul]), zero_add, hcol_last, show (-1 : R) ^ ((Fin.last m).val + (Fin.last m).val) = 1
        by rw [← two_mul, pow_mul]; simp, one_mul]
  congr 2; ext i j; simp [Matrix.submatrix_apply, Fin.succAbove_last, hcol_cast]

private theorem prodBeta_succ_top {R : Type*} [CommRing R] {n lo k : ℕ} (hle : lo ≤ k)
    (hkn : k < n) (g : ℕ → R) :
    prodBeta n (fun p ↦ g p.val) lo (k + 1) = prodBeta n (fun p ↦ g p.val) lo k * g k := by
  rw [prodBeta_def, prodBeta_def, Finset.prod_Ico_succ_top hle]
  congr 1; simp [hkn]

/-- Telescoping summation identity for cohomological falling factorials. -/
theorem coh_telescoping_sum {R : Type*} [CommRing R] {n a b : ℕ} (hab : a ≤ b)
    (hbn : b ≤ n) (z y : R) (u : ℕ → R) :
    (z - y) * ∑ s ∈ Finset.Ico a b,
        prodBeta n (fun p ↦ y - u p.val) (s + 1) b * cohFallingFact z u s =
      cohFallingFact z u b - prodBeta n (fun p ↦ y - u p.val) a b * cohFallingFact z u a := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← Nat.add_assoc, Finset.sum_Ico_succ_top (by omega),
      show (∑ s ∈ Finset.Ico a (a + d),
          prodBeta n (fun p ↦ y - u p.val) (s + 1) (a + d + 1) * cohFallingFact z u s) =
        (∑ s ∈ Finset.Ico a (a + d),
          prodBeta n (fun p ↦ y - u p.val) (s + 1) (a + d) * cohFallingFact z u s) *
          (y - u (a + d)) from by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun s hs ↦ ?_
        rw [prodBeta_succ_top (Finset.mem_Ico.mp hs).2 (by omega) (y - u ·)]; ring,
      mul_add, ← mul_assoc, ih (by omega) (by omega), prodBeta_self, one_mul,
      prodBeta_succ_top (Nat.le_add_right a d) (by omega) (y - u ·), cohFallingFact_succ]; ring

/-- Telescoping summation identity for inverse K-theoretic falling factorials. -/
theorem k_telescoping_sum {R : Type*} [CommRing R] {n a b : ℕ} (hab : a < b)
    (hbn : b ≤ n) (z y : R) (w : ℕ → R) :
    (y - z) * ∑ s ∈ Finset.Ico a b, (if s = a then 1 else y * w s) *
        prodBeta n (fun p ↦ 1 - y * w p.val) (s + 1) b * kFallingFactInv z w s =
      y * kFallingFactInv z w b -
        z * prodBeta n (fun p ↦ 1 - y * w p.val) a b * kFallingFactInv z w a := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hab)
  have hb : b = a + 1 + d := by omega
  clear hd; subst hb
  induction d with
  | zero =>
    simp only [Nat.add_zero, Nat.Ico_succ_singleton, Finset.sum_singleton, ↓reduceIte,
      prodBeta_self]
    rw [prodBeta_eq_mul_succ (n := n) (fun p ↦ 1 - y * w p.val) (p := a) (hi := a + 1)
      (by omega) (by omega), prodBeta_self, kFallingFactInv_succ]; ring
  | succ d ih =>
    rw [← Nat.add_assoc, Finset.sum_Ico_succ_top (by omega),
      show (∑ s ∈ Finset.Ico a (a + 1 + d), (if s = a then 1 else y * w s) *
          prodBeta n (fun p ↦ 1 - y * w p.val) (s + 1) (a + 1 + d + 1) * kFallingFactInv z w s) =
        (∑ s ∈ Finset.Ico a (a + 1 + d), (if s = a then 1 else y * w s) *
          prodBeta n (fun p ↦ 1 - y * w p.val) (s + 1) (a + 1 + d) * kFallingFactInv z w s) *
          (1 - y * w (a + 1 + d)) from by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun s hs ↦ ?_
        rw [prodBeta_succ_top (Finset.mem_Ico.mp hs).2 (by omega) (fun p ↦ 1 - y * w p)]; ring,
      mul_add, ← mul_assoc, ih (by omega) (by omega), ite_eq_right_iff.mpr (by omega),
      prodBeta_self, prodBeta_succ_top (by omega) (by omega) (fun p ↦ 1 - y * w p),
      kFallingFactInv_succ]; ring

/-! ### Partition function theorems (Sections 3.2 and 4.2) -/

private noncomputable def inlX' (k : ℕ) (i : Fin k) : MvPolynomial (Fin k ⊕ ℕ) ℤ :=
  MvPolynomial.X (Sum.inl i)

private noncomputable def inrX' (k : ℕ) (m : ℕ) : MvPolynomial (Fin k ⊕ ℕ) ℤ :=
  MvPolynomial.X (Sum.inr m)

private theorem injective_inlX' (k : ℕ) : Function.Injective (inlX' k) :=
  fun _ _ h ↦ Sum.inl_injective (MvPolynomial.X_injective h)

private theorem vandermonde_succ_gen {R : Type*} [CommRing R] (g : R → R → R) (m : ℕ)
    (x : Fin (m + 1) → R) :
    (∏ i : Fin (m + 1), ∏ j ∈ Finset.univ.filter (i < ·), g (x i) (x j)) =
      (∏ i : Fin m, ∏ j ∈ Finset.univ.filter (i < ·), g (x i.castSucc) (x j.castSucc)) *
        ∏ i : Fin m, g (x i.castSucc) (x (Fin.last m)) := by
  rw [Fin.prod_univ_castSucc,
    Finset.filter_eq_empty_iff.mpr (fun j _ ↦ not_lt.mpr (Fin.le_last j)),
    Finset.prod_empty, mul_one, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Finset.prod_filter, Fin.prod_univ_castSucc,
    ite_eq_left_iff.mpr (fun h ↦ absurd (Fin.castSucc_lt_last i) h), Finset.prod_filter]; congr 1

private theorem vandermondeDesc_succ {R : Type*} [CommRing R] (m : ℕ) (x : Fin (m + 1) → R) :
    vandermondeDesc (m + 1) x =
      vandermondeDesc m (x ∘ Fin.castSucc) * ∏ i : Fin m, (x i.castSucc - x (Fin.last m)) := by
  simp only [vandermondeDesc_def]
  exact vandermonde_succ_gen (· - ·) m x

private theorem vandermondeAsc_succ {R : Type*} [CommRing R] (m : ℕ) (x : Fin (m + 1) → R) :
    vandermondeAsc (m + 1) x =
      vandermondeAsc m (x ∘ Fin.castSucc) * ∏ i : Fin m, (x (Fin.last m) - x i.castSucc) := by
  simp only [vandermondeAsc_def]
  exact vandermonde_succ_gen (fun a b ↦ b - a) m x

private def rowProdPartitionFunction {R : Type*} [CommRing R] (m n : ℕ) (hm : m ≤ n)
    (α β : Fin m → Fin n → R) (lam : BoxDiagram m (n - m)) : R :=
  ((List.finRange m).reverse.map fun i ↦ fiveVertexRowOp n (α i) (β i)).prod
    (subsetState hm lam) (vacuumState n)

private theorem map_rowProdPartitionFunction {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (m n : ℕ) (hm : m ≤ n) (α β : Fin m → Fin n → R)
    (lam : BoxDiagram m (n - m)) :
    f (rowProdPartitionFunction m n hm α β lam) =
      rowProdPartitionFunction m n hm (fun i j ↦ f (α i j)) (fun i j ↦ f (β i j)) lam := by
  unfold rowProdPartitionFunction
  change (f.mapMatrix
    ((List.finRange m).reverse.map fun i ↦ fiveVertexRowOp n (α i) (β i)).prod)
    (subsetState hm lam) (vacuumState n) = _
  rw [map_list_prod, List.map_map]; simp only [Function.comp_def, map_fiveVertexRowOp]

private theorem rowProdPartitionFunction_zero {R : Type*} [CommRing R] (n : ℕ)
    (h0 : 0 ≤ n) (α β : Fin 0 → Fin n → R) (lam : BoxDiagram 0 (n - 0)) :
    rowProdPartitionFunction 0 n h0 α β lam = 1 := by
  have hsub := Finset.card_eq_zero.mp (card_subsetFinset h0 lam)
  simp [rowProdPartitionFunction, subsetState_def, hsub, stateOfFinset_empty]

private theorem list_finRange_succ_reverse (m : ℕ) : (List.finRange (m + 1)).reverse =
    Fin.last m :: (List.finRange m).reverse.map Fin.castSucc := by
  apply List.ext_getElem (by simp) fun i _ _ ↦ ?_
  cases i with | zero => ext; simp | succ i' => ext; simp; omega

private theorem rowProdPartitionFunction_succ {R : Type*} [CommRing R] {m n : ℕ}
    (hm : m ≤ n) (hm1 : m + 1 ≤ n) (α β : Fin (m + 1) → Fin n → R)
    (lam : BoxDiagram (m + 1) (n - (m + 1))) :
    rowProdPartitionFunction (m + 1) n hm1 α β lam =
      ∑ μ : BoxDiagram m (n - m),
        rowWeight1 n (α (Fin.last m)) (β (Fin.last m))
          (subsetFinset hm μ) (subsetFinset hm1 lam) *
        rowProdPartitionFunction m n hm (α ∘ Fin.castSucc) (β ∘ Fin.castSucc) μ := by
  rw [rowProdPartitionFunction, list_finRange_succ_reverse, List.map_cons, List.prod_cons,
    Matrix.mul_apply, ← Equiv.sum_comp (stateEquivFinset n).symm]
  simp_rw [show ∀ S, (stateEquivFinset n).symm S = stateOfFinset S from fun _ ↦ rfl,
    subsetState_def, fiveVertexRowOp_stateOfFinset, List.map_map, Function.comp_def]
  rw [← Finset.sum_filter_of_ne (p := fun S : Finset (Fin n) ↦ S.card = m)]
  · symm; refine Finset.sum_bij (fun μ _ ↦ subsetFinset hm μ)
      (fun μ _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, card_subsetFinset hm μ⟩)
      (fun _ _ _ _ h ↦ subsetFinset_injective hm h)
        (fun S hS ↦ ⟨(boxDiagramEquivPowersetCard hm).symm
        ⟨S, Set.powersetCard.mem_iff.mpr (Finset.mem_filter.mp hS).2⟩, Finset.mem_univ _,
        subsetFinset_boxDiagramEquivPowersetCard_symm hm _⟩) (fun _ _ ↦ rfl)
  · intro S _ hne; by_contra hcard; apply hne
    rw [rowWeight1_eq_zero_of_card_ne n _ _ (by rw [card_subsetFinset hm1 lam]; omega), zero_mul]

private theorem rowLen_add_sub_eq_subsetEmb_rev {m n : ℕ} (hm : m ≤ n)
    (lam : BoxDiagram m (n - m)) (j : Fin m) :
    lam.1.rowLen j.val + m - 1 - j.val = (subsetEmb hm lam (Fin.revPerm j) : ℕ) := by
  rw [coe_subsetEmb_apply]; simp only [Fin.revPerm_apply, Fin.val_rev]
  have hj := j.isLt; rw [show m - 1 - (m - (j.val + 1)) = j.val by omega]; omega

private theorem revPerm_castSucc_eq_succ_revPerm {m : ℕ} (j : Fin m) :
    Fin.revPerm j.castSucc = (Fin.revPerm j).succ := by ext; simp; omega

private theorem revPerm_succ_eq_castSucc_revPerm {m : ℕ} (j : Fin m) :
    Fin.revPerm j.succ = (Fin.revPerm j).castSucc := by ext; simp

private theorem revPerm_last {m : ℕ} : Fin.revPerm (Fin.last m) = (0 : Fin (m + 1)) := by ext; simp

private theorem revPerm_revPerm {m : ℕ} (j : Fin m) : Fin.revPerm (Fin.revPerm j) = j :=
  Fin.rev_rev j

private theorem prodBeta_mul_range {R : Type*} [CommRing R] {n a b : ℕ}
    (hab : a ≤ b) (hbn : b ≤ n) (f : ℕ → R) :
    prodBeta n (fun p ↦ f p.val) a b * ∏ p ∈ Finset.range a, f p = ∏ p ∈ Finset.range b, f p := by
  rw [prodBeta_def, ← Nat.Ico_zero_eq_range, ← Nat.Ico_zero_eq_range]
  have hcon : (∏ p ∈ Finset.Ico a b, if hp : p < n then f p else 1) =
      ∏ p ∈ Finset.Ico a b, f p := Finset.prod_congr rfl fun p hp ↦ by
    have hpn : p < n := (Finset.mem_Ico.mp hp).2.trans_le hbn; simp [hpn]
  rw [hcon, mul_comm, Finset.prod_Ico_consecutive _ (Nat.zero_le a) hab]

private theorem sign_revPerm_sq {R : Type*} [CommRing R] (m : ℕ) :
    ((Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin m)) : ℤ) : R) *
      ((Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin m)) : ℤ) : R) = 1 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin m))) with h | h <;>
    simp [h]

private theorem cohFallingFact_eq_prod {R : Type*} [CommRing R] (x : R) (u : ℕ → R) (b : ℕ) :
    cohFallingFact x u b = ∏ m ∈ Finset.range b, (x - u m) :=
  cohFallingFact_def x u b

private theorem kFallingFactInv_eq_prod {R : Type*} [CommRing R] (x : R) (w : ℕ → R) (b : ℕ) :
    kFallingFactInv x w b = ∏ m ∈ Finset.range b, (1 - x * w m) := by
  induction b with | zero => simp | succ b ih => simp [Finset.prod_range_succ, ih]

private theorem evalFactSchur_zero {R : Type*} [CommRing R] (lam : YoungDiagram)
    (x : Fin 0 → R) (u : ℕ → R) : evalFactSchur 0 lam x u = 1 := by
  have h := evalFactSchur_mul_vandermondeDesc 0 lam x u
  rw [vandermondeDesc_eq_sign_mul_det_vandermonde] at h; simpa [Matrix.det_isEmpty] using h

private theorem evalDoubleGrothendieckInv_zero {R : Type*} [CommRing R] (lam : YoungDiagram)
    (x : Fin 0 → R) (w : ℕ → R) : evalDoubleGrothendieckInv 0 lam x w = 1 := by
  have h := evalDoubleGrothendieckInv_mul_vandermondeAsc 0 lam x w
  rw [vandermondeAsc_eq_det_vandermonde] at h; simpa [Matrix.det_isEmpty] using h

private theorem cohRowProd_of_poly {m : ℕ}
    (hpoly : ∀ {n : ℕ} (hm : m ≤ n) (lam : BoxDiagram m (n - m)),
      rowProdPartitionFunction m n hm (fun _ _ ↦ (1 : MvPolynomial (Fin m ⊕ ℕ) ℤ))
        (fun i j ↦ inlX' m i - inrX' m j.val) lam =
        evalFactSchur m lam.1 (inlX' m) (inrX' m))
    {R : Type*} [CommRing R] {n : ℕ} (hm : m ≤ n) (x : Fin m → R) (u : ℕ → R)
    (lam : BoxDiagram m (n - m)) :
    rowProdPartitionFunction m n hm (fun _ _ ↦ 1) (fun i j ↦ x i - u j.val) lam =
      evalFactSchur m lam.1 x u := by
  have h := congrArg (MvPolynomial.eval₂Hom (Int.castRingHom R) (Sum.elim x u)) (hpoly hm lam)
  rw [map_rowProdPartitionFunction, map_evalFactSchur] at h
  simpa [inlX', inrX', Function.comp_def] using h

private theorem kRowProdInv_of_poly {m : ℕ}
    (hpoly : ∀ {n : ℕ} (hm : m ≤ n) (lam : BoxDiagram m (n - m)),
      rowProdPartitionFunction m n hm (fun i j ↦ inlX' m i * inrX' m j.val)
        (fun i j ↦ 1 - inlX' m i * inrX' m j.val) lam =
        evalDoubleGrothendieckInv m lam.1 (inlX' m) (inrX' m))
    {R : Type*} [CommRing R] {n : ℕ} (hm : m ≤ n) (x : Fin m → R) (w : ℕ → R)
    (lam : BoxDiagram m (n - m)) :
    rowProdPartitionFunction m n hm (fun i j ↦ x i * w j.val)
      (fun i j ↦ 1 - x i * w j.val) lam = evalDoubleGrothendieckInv m lam.1 x w := by
  have h := congrArg (MvPolynomial.eval₂Hom (Int.castRingHom R) (Sum.elim x w)) (hpoly hm lam)
  rw [map_rowProdPartitionFunction, map_evalDoubleGrothendieckInv] at h
  simpa [inlX', inrX', Function.comp_def] using h

private theorem det_elim_revPerm {R : Type*} [CommRing R] {m : ℕ}
    (M : Matrix (Fin (m + 1)) (Fin (m + 1)) R) (d : R) (c : Fin m → R)
    (A : Matrix (Fin m) (Fin m) R)
    (hsub : A = (Matrix.of fun i j : Fin m ↦
      d * M i.castSucc j.castSucc - c j * M i.castSucc j.succ).submatrix id Fin.revPerm)
    (hrow : ∀ j : Fin m, d * M (Fin.last m) j.castSucc - c j * M (Fin.last m) j.succ = 0) :
    ((Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin m)) : ℤ) : R) *
        (M (Fin.last m) (Fin.last m) * A.det) = M.det * d ^ m := by
  rw [hsub, Matrix.det_permute', mul_left_comm (M (Fin.last m) (Fin.last m)), ← mul_assoc,
    sign_revPerm_sq, one_mul, det_mul_elimMat_eq M d c hrow]

private theorem cohRowProd_poly (m : ℕ) :
    ∀ {n : ℕ} (hm : m ≤ n) (lam : BoxDiagram m (n - m)),
      rowProdPartitionFunction m n hm (fun _ _ ↦ (1 : MvPolynomial (Fin m ⊕ ℕ) ℤ))
        (fun i j ↦ inlX' m i - inrX' m j.val) lam =
        evalFactSchur m lam.1 (inlX' m) (inrX' m) := by
  induction m with
  | zero => intro n h0 lam; rw [rowProdPartitionFunction_zero, evalFactSchur_zero]
  | succ m ih =>
    intro n hm1 lam; have hm : m ≤ n := Nat.le_of_succ_le hm1
    let R := MvPolynomial (Fin (m + 1) ⊕ ℕ) ℤ
    let x : Fin (m + 1) → R := inlX' (m + 1); let u : ℕ → R := inrX' (m + 1)
    let x₀ : Fin m → R := x ∘ Fin.castSucc; let y : R := x (Fin.last m)
    let t : Fin (m + 1) → ℕ := fun q ↦ (subsetEmb hm1 lam q : ℕ)
    let β : Fin n → R := fun j ↦ y - u j.val
    let ε : R := ((Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin m)) : ℤ) : R)
    apply mul_right_cancel₀ (vandermondeDesc_ne_zero_of_injective (injective_inlX' (m + 1)))
    rw [evalFactSchur_mul_vandermondeDesc, vandermondeDesc_succ, ← mul_assoc]
    change rowProdPartitionFunction (m + 1) n hm1 (fun _ _ ↦ 1) (fun i j ↦ x i - u j.val) lam *
      vandermondeDesc m x₀ * (∏ i : Fin m, (x₀ i - y)) = (factAlternantMat (m + 1) x u lam.1).det
    rw [rowProdPartitionFunction_succ hm hm1]
    let Dcoh : R := (Matrix.of fun i q : Fin m ↦ ∑ s ∈ Finset.Ico (t q.castSucc) (t q.succ),
      prodBeta n β (s + 1) (t q.succ) * cohFallingFact (x₀ i) u s).det
    have hsum_ih : (∑ μ : BoxDiagram m (n - m),
        rowWeight1 n (fun _ ↦ 1) β (subsetFinset hm μ) (subsetFinset hm1 lam) *
          rowProdPartitionFunction m n hm (fun _ _ ↦ 1) (fun i j ↦ x₀ i - u j.val) μ) *
        vandermondeDesc m x₀ = ε * (prodBeta n β 0 (t 0) * Dcoh) := by
      rw [Finset.sum_mul]
      have hterm : ∀ μ : BoxDiagram m (n - m),
          rowWeight1 n (fun _ ↦ 1) β (subsetFinset hm μ) (subsetFinset hm1 lam) *
            rowProdPartitionFunction m n hm (fun _ _ ↦ 1) (fun i j ↦ x₀ i - u j.val) μ *
            vandermondeDesc m x₀ =
          ε * (rowWeight1 n (fun _ ↦ 1) β (subsetFinset hm μ) (subsetFinset hm1 lam) *
            (Matrix.of fun i q : Fin m ↦ cohFallingFact (x₀ i) u (subsetEmb hm μ q : ℕ)).det) :=
        fun μ ↦ by
          rw [cohRowProd_of_poly ih hm x₀ u μ, mul_assoc, evalFactSchur_mul_vandermondeDesc,
            show factAlternantMat m x₀ u μ.1 = (Matrix.of fun i q : Fin m ↦
              cohFallingFact (x₀ i) u (subsetEmb hm μ q : ℕ)).submatrix id Fin.revPerm from
              Matrix.ext fun i j ↦ by simp only [factAlternantMat_apply, Matrix.submatrix_apply,
                id_eq, Matrix.of_apply, rowLen_add_sub_eq_subsetEmb_rev hm μ j],
            Matrix.det_permute', mul_left_comm]
      simp_rw [hterm, ← Finset.mul_sum]; congr 1
      rw [sum_rowWeight1_mul_boxDiagram hm hm1 (fun _ ↦ 1) β lam
        (fun r ↦ (Matrix.of fun i q : Fin m ↦ cohFallingFact (x₀ i) u (r q)).det)]; congr 1
      rw [sum_piFinset_mul_det (fun q : Fin m ↦ Finset.Ico (t q.castSucc) (t q.succ))
        (fun q s ↦ (if s = t q.castSucc then (1 : R) else evalAlpha n (fun _ ↦ 1) s) *
          prodBeta n β (s + 1) (t q.succ)) (fun _ i s ↦ cohFallingFact (x₀ i) u s)]
      refine congrArg Matrix.det (Matrix.ext fun i q ↦ ?_); simp only [Matrix.of_apply]
      exact Finset.sum_congr rfl fun s hs ↦ by
        simp [evalAlpha, (Finset.mem_Ico.mp hs).2.trans (subsetEmb hm1 lam q.succ).isLt]
    let A : Matrix (Fin m) (Fin m) R := Matrix.of fun i q : Fin m ↦
      cohFallingFact (x₀ i) u (t q.succ) -
        prodBeta n β (t q.castSucc) (t q.succ) * cohFallingFact (x₀ i) u (t q.castSucc)
    have hdiag : (∏ i : Fin m, (x₀ i - y)) * Dcoh = A.det := by
      rw [← Matrix.det_diagonal, ← Matrix.det_mul]
      refine congrArg Matrix.det (Matrix.ext fun i q ↦ ?_)
      dsimp only [A]; rw [Matrix.diagonal_mul, Matrix.of_apply, Matrix.of_apply]
      exact coh_telescoping_sum ((subsetEmb hm1 lam).monotone (Fin.castSucc_le_succ q))
        (subsetEmb hm1 lam q.succ).isLt.le (x₀ i) y u
    change (∑ μ : BoxDiagram m (n - m),
        rowWeight1 n (fun _ ↦ 1) β (subsetFinset hm μ) (subsetFinset hm1 lam) *
          rowProdPartitionFunction m n hm (fun _ _ ↦ 1) (fun i j ↦ x₀ i - u j.val) μ) *
        vandermondeDesc m x₀ * (∏ i : Fin m, (x₀ i - y)) = _
    rw [hsum_ih, show ε * (prodBeta n β 0 (t 0) * Dcoh) * (∏ i : Fin m, (x₀ i - y)) =
        ε * (prodBeta n β 0 (t 0) * ((∏ i : Fin m, (x₀ i - y)) * Dcoh)) by ring, hdiag]
    let M : Matrix (Fin (m + 1)) (Fin (m + 1)) R := factAlternantMat (m + 1) x u lam.1
    let c : Fin m → R := fun j ↦ prodBeta n β (t (Fin.revPerm j).castSucc) (t (Fin.revPerm j).succ)
    have hlast : M (Fin.last m) (Fin.last m) = prodBeta n β 0 (t 0) := by
      simp only [M, factAlternantMat_apply, rowLen_add_sub_eq_subsetEmb_rev hm1 lam, revPerm_last,
        cohFallingFact_eq_prod]
      have h0 := prodBeta_mul_range (Nat.zero_le (t 0)) (subsetEmb hm1 lam 0).isLt.le (y - u ·)
      simp only [Finset.range_zero, Finset.prod_empty, mul_one] at h0; exact h0.symm
    have hdet := det_elim_revPerm M 1 c A (Matrix.ext fun i j ↦ by
        simp only [A, Matrix.submatrix_apply, id_eq, Matrix.of_apply, one_mul, M, c,
          factAlternantMat_apply, rowLen_add_sub_eq_subsetEmb_rev hm1 lam,
          revPerm_castSucc_eq_succ_revPerm, revPerm_succ_eq_castSucc_revPerm, revPerm_revPerm]; rfl)
      fun j ↦ by
        simp only [M, c, one_mul, factAlternantMat_apply, rowLen_add_sub_eq_subsetEmb_rev hm1 lam,
          revPerm_castSucc_eq_succ_revPerm, revPerm_succ_eq_castSucc_revPerm,
            cohFallingFact_eq_prod]
        rw [prodBeta_mul_range ((subsetEmb hm1 lam).monotone (Fin.castSucc_le_succ _))
          (subsetEmb hm1 lam _).isLt.le (y - u ·), sub_self]
    rw [hlast, one_pow, mul_one] at hdet; exact hdet

private theorem kRowProdInv_poly (m : ℕ) :
    ∀ {n : ℕ} (hm : m ≤ n) (lam : BoxDiagram m (n - m)),
      rowProdPartitionFunction m n hm (fun i j ↦ inlX' m i * inrX' m j.val)
        (fun i j ↦ 1 - inlX' m i * inrX' m j.val) lam =
        evalDoubleGrothendieckInv m lam.1 (inlX' m) (inrX' m) := by
  induction m with
  | zero => intro n h0 lam; rw [rowProdPartitionFunction_zero, evalDoubleGrothendieckInv_zero]
  | succ m ih =>
    intro n hm1 lam; have hm : m ≤ n := Nat.le_of_succ_le hm1
    let R := MvPolynomial (Fin (m + 1) ⊕ ℕ) ℤ
    let x : Fin (m + 1) → R := inlX' (m + 1); let w : ℕ → R := inrX' (m + 1)
    let x₀ : Fin m → R := x ∘ Fin.castSucc; let y : R := x (Fin.last m)
    let t : Fin (m + 1) → ℕ := fun q ↦ (subsetEmb hm1 lam q : ℕ)
    let α : Fin n → R := fun j ↦ y * w j.val; let β : Fin n → R := fun j ↦ 1 - y * w j.val
    let ε : R := ((Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin m)) : ℤ) : R)
    apply mul_right_cancel₀ (vandermondeAsc_ne_zero_of_injective (injective_inlX' (m + 1)))
    apply mul_right_cancel₀ (pow_ne_zero m (MvPolynomial.X_ne_zero _ : y ≠ 0))
    rw [evalDoubleGrothendieckInv_mul_vandermondeAsc, vandermondeAsc_succ, ← mul_assoc]
    change rowProdPartitionFunction (m + 1) n hm1 (fun i j ↦ x i * w j.val)
        (fun i j ↦ 1 - x i * w j.val) lam * vandermondeAsc m x₀ * (∏ i : Fin m, (y - x₀ i)) *
      y ^ m = (grothendieckAlternantMatInv (m + 1) x w lam.1).det * y ^ m
    rw [rowProdPartitionFunction_succ hm hm1]
    let Dk : R := (Matrix.of fun i q : Fin m ↦ ∑ s ∈ Finset.Ico (t q.castSucc) (t q.succ),
      (if s = t q.castSucc then 1 else y * w s) * prodBeta n β (s + 1) (t q.succ) *
        ((x₀ i) ^ (Fin.revPerm q).val * kFallingFactInv (x₀ i) w s)).det
    have hsum_ih : (∑ μ : BoxDiagram m (n - m),
        rowWeight1 n α β (subsetFinset hm μ) (subsetFinset hm1 lam) *
          rowProdPartitionFunction m n hm (fun i j ↦ x₀ i * w j.val)
            (fun i j ↦ 1 - x₀ i * w j.val) μ) *
        vandermondeAsc m x₀ = ε * (prodBeta n β 0 (t 0) * Dk) := by
      rw [Finset.sum_mul]
      have hterm : ∀ μ : BoxDiagram m (n - m),
          rowWeight1 n α β (subsetFinset hm μ) (subsetFinset hm1 lam) *
            rowProdPartitionFunction m n hm (fun i j ↦ x₀ i * w j.val)
              (fun i j ↦ 1 - x₀ i * w j.val) μ * vandermondeAsc m x₀ =
          ε * (rowWeight1 n α β (subsetFinset hm μ) (subsetFinset hm1 lam) *
            (Matrix.of fun i q : Fin m ↦ (x₀ i) ^ (Fin.revPerm q).val *
              kFallingFactInv (x₀ i) w (subsetEmb hm μ q : ℕ)).det) := fun μ ↦ by
        rw [kRowProdInv_of_poly ih hm x₀ w μ, mul_assoc,
          evalDoubleGrothendieckInv_mul_vandermondeAsc, ← Matrix.det_transpose,
          show (grothendieckAlternantMatInv m x₀ w μ.1)ᵀ = (Matrix.of fun i q : Fin m ↦
            (x₀ i) ^ (Fin.revPerm q).val *
              kFallingFactInv (x₀ i) w (subsetEmb hm μ q : ℕ)).submatrix id Fin.revPerm from
            Matrix.ext fun i j ↦ by simp only [Matrix.transpose_apply,
              grothendieckAlternantMatInv_apply, Matrix.submatrix_apply, id_eq, Matrix.of_apply,
              rowLen_add_sub_eq_subsetEmb_rev hm μ j, Fin.revPerm_apply, Fin.rev_rev],
          Matrix.det_permute', mul_left_comm]
      simp_rw [hterm, ← Finset.mul_sum]; congr 1
      rw [sum_rowWeight1_mul_boxDiagram hm hm1 α β lam (fun r ↦ (Matrix.of fun i q : Fin m ↦
        (x₀ i) ^ (Fin.revPerm q).val * kFallingFactInv (x₀ i) w (r q)).det)]; congr 1
      rw [sum_piFinset_mul_det (fun q : Fin m ↦ Finset.Ico (t q.castSucc) (t q.succ))
        (fun q s ↦ (if s = t q.castSucc then (1 : R) else evalAlpha n α s) *
          prodBeta n β (s + 1) (t q.succ))
        (fun q i s ↦ (x₀ i) ^ (Fin.revPerm q).val * kFallingFactInv (x₀ i) w s)]
      refine congrArg Matrix.det (Matrix.ext fun i q ↦ ?_); simp only [Matrix.of_apply]
      exact Finset.sum_congr rfl fun s hs ↦ by
        simp [evalAlpha, α, (Finset.mem_Ico.mp hs).2.trans (subsetEmb hm1 lam q.succ).isLt,
          mul_assoc]
    let A : Matrix (Fin m) (Fin m) R := Matrix.of fun i q : Fin m ↦
      y * ((x₀ i) ^ (Fin.revPerm q).val * kFallingFactInv (x₀ i) w (t q.succ)) -
        prodBeta n β (t q.castSucc) (t q.succ) *
          ((x₀ i) ^ ((Fin.revPerm q).val + 1) * kFallingFactInv (x₀ i) w (t q.castSucc))
    have hdiag : (∏ i : Fin m, (y - x₀ i)) * Dk = A.det := by
      rw [← Matrix.det_diagonal, ← Matrix.det_mul]
      refine congrArg Matrix.det (Matrix.ext fun i q ↦ ?_)
      dsimp only [A]; rw [Matrix.diagonal_mul, Matrix.of_apply, Matrix.of_apply]
      have hfac : (∑ s ∈ Finset.Ico (t q.castSucc) (t q.succ),
            (if s = t q.castSucc then 1 else y * w s) * prodBeta n β (s + 1) (t q.succ) *
              ((x₀ i) ^ (Fin.revPerm q).val * kFallingFactInv (x₀ i) w s)) =
          (x₀ i) ^ (Fin.revPerm q).val * ∑ s ∈ Finset.Ico (t q.castSucc) (t q.succ),
            (if s = t q.castSucc then 1 else y * w s) * prodBeta n β (s + 1) (t q.succ) *
              kFallingFactInv (x₀ i) w s := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      dsimp only [β]
      rw [hfac, mul_left_comm, k_telescoping_sum
        ((subsetEmb hm1 lam).strictMono (Fin.castSucc_lt_succ (i := q)))
        (subsetEmb hm1 lam q.succ).isLt.le (x₀ i) y w, pow_succ]; ring
    change ((∑ μ : BoxDiagram m (n - m),
        rowWeight1 n α β (subsetFinset hm μ) (subsetFinset hm1 lam) *
          rowProdPartitionFunction m n hm (fun i j ↦ x₀ i * w j.val)
            (fun i j ↦ 1 - x₀ i * w j.val) μ) *
        vandermondeAsc m x₀ * (∏ i : Fin m, (y - x₀ i))) * y ^ m = _
    rw [hsum_ih, show (ε * (prodBeta n β 0 (t 0) * Dk) * ∏ i : Fin m, (y - x₀ i)) * y ^ m =
        ε * ((y ^ m * prodBeta n β 0 (t 0)) * ((∏ i : Fin m, (y - x₀ i)) * Dk)) by ring, hdiag]
    let M : Matrix (Fin (m + 1)) (Fin (m + 1)) R :=
      (grothendieckAlternantMatInv (m + 1) x w lam.1)ᵀ
    let c : Fin m → R := fun j ↦ prodBeta n β (t (Fin.revPerm j).castSucc) (t (Fin.revPerm j).succ)
    have hlast : M (Fin.last m) (Fin.last m) = y ^ m * prodBeta n β 0 (t 0) := by
      simp only [M, Matrix.transpose_apply, grothendieckAlternantMatInv_apply]
      rw [rowLen_add_sub_eq_subsetEmb_rev hm1 lam, revPerm_last, Fin.val_last,
        kFallingFactInv_eq_prod]
      have h0 := prodBeta_mul_range (Nat.zero_le (t 0)) (subsetEmb hm1 lam 0).isLt.le (1 - y * w ·)
      simp only [Finset.range_zero, Finset.prod_empty, mul_one] at h0; rw [h0]
    have hdet := det_elim_revPerm M y c A (Matrix.ext fun i j ↦ by
        simp only [A, Matrix.submatrix_apply, id_eq, Matrix.of_apply, Matrix.transpose_apply, M, c,
          grothendieckAlternantMatInv_apply]
        rw [rowLen_add_sub_eq_subsetEmb_rev hm1 lam, rowLen_add_sub_eq_subsetEmb_rev hm1 lam]
        simp only [revPerm_castSucc_eq_succ_revPerm, revPerm_succ_eq_castSucc_revPerm,
          Fin.val_castSucc, Fin.val_succ, revPerm_revPerm]; rfl)
      fun j ↦ by
        simp only [M, c, Matrix.transpose_apply, grothendieckAlternantMatInv_apply]
        rw [rowLen_add_sub_eq_subsetEmb_rev hm1 lam, rowLen_add_sub_eq_subsetEmb_rev hm1 lam]
        simp only [revPerm_castSucc_eq_succ_revPerm, revPerm_succ_eq_castSucc_revPerm,
          Fin.val_castSucc, Fin.val_succ, kFallingFactInv_eq_prod]
        have hmul := prodBeta_mul_range ((subsetEmb hm1 lam).monotone
          (Fin.castSucc_le_succ (Fin.revPerm j))) (subsetEmb hm1 lam _).isLt.le (1 - y * w ·)
        dsimp only [y, t, β]; rw [← hmul, pow_succ]; ring
    rw [hlast, Matrix.det_transpose] at hdet; exact hdet

/-- **Cohomological 5-vertex partition function theorem** (`maindraft.tex`, lines 509--513):
for `k ≤ n` and `λ ∈ BoxDiagram k (n - k)`, the $k$-row cohomological lattice-model partition
function equals the factorial Schur polynomial `s_λ(x; u)` over any commutative ring `R`. -/
theorem cohPartitionFunction_eq_evalFactSchur {R : Type*} [CommRing R] {k n : ℕ}
    (hk : k ≤ n) (x : Fin k → R) (u : ℕ → R) (lam : BoxDiagram k (n - k)) :
    cohPartitionFunction k n hk x u lam = evalFactSchur k lam.1 x u :=
  cohRowProd_of_poly (cohRowProd_poly k) hk x u lam

/-- **Denominator-free K-theoretic 5-vertex partition function theorem**: over any commutative
ring `R` with inverse equivariant parameters `w_m = u_m⁻¹`, the $k$-row partition function equals
the double Grothendieck polynomial `G_λ(x; w)`. -/
theorem kPartitionFunctionInv_eq_evalDoubleGrothendieckInv {R : Type*} [CommRing R] {k n : ℕ}
    (hk : k ≤ n) (x : Fin k → R) (w : ℕ → R) (lam : BoxDiagram k (n - k)) :
    kPartitionFunctionInv k n hk x w lam = evalDoubleGrothendieckInv k lam.1 x w :=
  kRowProdInv_of_poly (kRowProdInv_poly k) hk x w lam

/-- **K-theoretic 5-vertex partition function theorem** (`maindraft.tex`, lines 884--894):
over any field `K`, the $k$-row XXZ lattice-model partition function coincides with the double
Grothendieck polynomial `G_λ(x; u)`. -/
theorem kPartitionFunction_eq_evalDoubleGrothendieck {K : Type*} [Field K] {k n : ℕ}
    (hk : k ≤ n) (x : Fin k → K) (u : ℕ → K) (lam : BoxDiagram k (n - k)) :
    kPartitionFunction k n hk x u lam = evalDoubleGrothendieck k lam.1 x u := by
  rw [kPartitionFunction_eq_kPartitionFunctionInv,
    kPartitionFunctionInv_eq_evalDoubleGrothendieckInv, evalDoubleGrothendieck_def]

/-- Concrete joint non-vacuity check on `Gr(2, 4)` at `λ = (1, 0)`, `x = ![3, 5]`, and
`u_l = l + 1`: both partition functions agree with their polynomial counterparts and evaluate to
the nonzero rational numbers `5` and `-13 / 2`. -/
theorem partitionFunctions_gr24 :
    let hk : 2 ≤ 4 := by decide
    let x : Fin 2 → ℚ := ![3, 5]
    let u : ℕ → ℚ := fun l ↦ (l + 1 : ℚ)
    cohPartitionFunction 2 4 hk x u gr24Part10 = evalFactSchur 2 gr24Part10.1 x u ∧
    cohPartitionFunction 2 4 hk x u gr24Part10 = 5 ∧
    cohPartitionFunction 2 4 hk x u gr24Part10 ≠ 0 ∧
    kPartitionFunction 2 4 hk x u gr24Part10 = evalDoubleGrothendieck 2 gr24Part10.1 x u ∧
    kPartitionFunction 2 4 hk x u gr24Part10 = -13 / 2 ∧
    kPartitionFunction 2 4 hk x u gr24Part10 ≠ 0 := by
  intro hk x u
  have hcoh := cohPartitionFunction_eq_evalFactSchur hk x u gr24Part10
  have hkth := kPartitionFunction_eq_evalDoubleGrothendieck hk x u gr24Part10
  have hmem : ∀ j : Fin 2, (subsetEmb hk gr24Part10 j : ℕ) = 0 ∨
      (subsetEmb hk gr24Part10 j : ℕ) = 2 := fun j ↦ by
    have hm : subsetEmb hk gr24Part10 j ∈ ({0, 2} : Finset (Fin 4)) := by
      rw [← subsetFinset_gr24Part10]; exact (mem_subsetFinset_iff hk).mpr ⟨j, rfl⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hm; exact hm
  have hlt := (subsetEmb hk gr24Part10).strictMono (by decide : (0 : Fin 2) < 1)
  have h0 : (subsetEmb hk gr24Part10 0 : ℕ) = gr24Part10.1.rowLen 1 := by simp [coe_subsetEmb_apply]
  have h1 : (subsetEmb hk gr24Part10 1 : ℕ) = gr24Part10.1.rowLen 0 + 1 := by
    simp [coe_subsetEmb_apply]
  have ⟨hrow0, hrow1⟩ : (gr24Part10 : YoungDiagram).rowLen 0 = 1 ∧
      (gr24Part10 : YoungDiagram).rowLen 1 = 0 := by
    rcases hmem 0 with _ | _ <;> rcases hmem 1 with _ | _ <;> omega
  have hIoi : Finset.Ioi (0 : Fin 2) = {1} ∧ Finset.Ioi (1 : Fin 2) = ∅ := by decide
  have hfact_val : evalFactSchur 2 gr24Part10.1 x u = 5 := by
    have hm := evalFactSchur_mul_vandermondeDesc 2 gr24Part10.1 x u
    have hvan : vandermondeDesc 2 x = -2 := by
      rw [vandermondeDesc_eq_sign_mul_det_vandermonde, Matrix.det_vandermonde, Fin.prod_univ_two]
      simp [hIoi.1, hIoi.2, x]; ring
    have hdet : (factAlternantMat 2 x u gr24Part10.1).det = -10 := by
      rw [Matrix.det_fin_two]; simp only [factAlternantMat_apply, Fin.val_zero, Fin.val_one, hrow0,
        hrow1]; simp [x, u]; ring
    rw [hvan] at hm; exact mul_right_cancel₀ (by decide : (-2 : ℚ) ≠ 0) (by rw [hm, hdet]; ring)
  have hk_val : evalDoubleGrothendieck 2 gr24Part10.1 x u = -13 / 2 := by
    have hm := evalDoubleGrothendieck_mul_vandermondeAsc 2 gr24Part10.1 x u
    have hvan : vandermondeAsc 2 x = 2 := by
      rw [vandermondeAsc_eq_det_vandermonde, Matrix.det_vandermonde, Fin.prod_univ_two]
      simp [hIoi.1, hIoi.2, x]; ring
    have hdet : (grothendieckAlternantMat 2 x u gr24Part10.1).det = -13 := by
      rw [Matrix.det_fin_two]; simp only [grothendieckAlternantMat_apply, Fin.val_zero, Fin.val_one,
        hrow0, hrow1]; simp [x, u]; ring
    rw [hvan] at hm; exact mul_right_cancel₀ (by decide : (2 : ℚ) ≠ 0) (by rw [hm, hdet]; ring)
  exact ⟨hcoh, hcoh.trans hfact_val, by rw [hcoh, hfact_val]; decide, hkth, hkth.trans hk_val,
    by rw [hkth, hk_val]; norm_num⟩

end Papers.arxiv_2510_21653
