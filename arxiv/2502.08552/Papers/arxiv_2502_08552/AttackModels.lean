module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amirhossein Nazerian, Sahand Tangerami,
   Malbor Asllani, David Phillips, Hernan Makse, Francesco Sorrentino, "Extreme vulnerability to
   intruder attacks destabilizes network dynamics", arXiv:2502.08552 (v5),
   https://arxiv.org/abs/2502.08552. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_08552.Basic

/-!
# Intruder Attack Models, Quadratic Form Identities, and Propositions 2–5

This module formalizes the bidirectional and unidirectional intruder attack Laplacian models
(Section II, Eqs. (4)–(5), (9), and Methods IV.B–IV.G), the quadratic-form decompositions and
single-node optimality and nonpositivity theorems (Propositions 2–5, Methods IV.B–IV.E), and
the counterexample for the test-vector index order written in Methods IV.C and IV.E:

- Block-matrix carriers on `ι ⊕ Unit`: `padLaplacian` ($\tilde{L}$), `augBi`
  ($L_{\mathrm{aug}}^b$), `augUni` ($L_{\mathrm{aug}}^u$), `singleAttackVec`, `attackMatBi`,
  `attackMatUni`, and the budget feasibility predicate `IsFeasibleAttack`.
- Symmetry, zero-row-sum, and weight-balance preservation APIs.
- Exact quadratic-form expansions for `padLaplacian`, `augBi`, `augUni`, `attackMatBi`, and
  `attackMatUni`.
- Propositions 2 and 4 (`prop1_bi_single_node_le`, `prop1_bi_single_node_optimal`,
  `prop3_uni_single_node_le`, `prop3_uni_single_node_optimal`): optimal attack allocations
  concentrate the full budget onto a single node.
- Propositions 3 and 5 (`prop2_bi_le_neg_ratio`, `prop2_bi_nonpos`, `prop2_bi_neg_of_pos`,
  `prop4_uni_le_neg_div`, `prop4_uni_nonpos`, `prop4_uni_neg_of_pos`): explicit upper bounds and
  nonpositivity (strict negativity for $c > 0$) via `intruderTestVec` $[-1, \dots, -1, N]^\top$.
- Counterexamples (`erratum3_bi_paperX0_rayleigh`, `erratum3_uni_paperX0_rayleigh`) showing that
  the vector $[N, -1, \dots, -1]^\top$ written in Methods C and E yields Rayleigh quotient
  $3/2 > 0$ on $K_2$ under a node-2 attack, rather than the claimed nonpositive bounds.
-/

public section

namespace Papers.arxiv_2502_08552

open Matrix
open scoped BigOperators

section DefinitionsAndAPI

variable {ι : Type*}

/-- The padded $(N+1) \times (N+1)$ Laplacian $\tilde{L} = \mathrm{diag}(L, 0)$ with an isolated
intruder node indexed by `Sum.inr ()`. -/
def padLaplacian (L : Matrix ι ι ℝ) : Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℝ :=
  Matrix.fromBlocks L 0 0 0

lemma padLaplacian_def (L : Matrix ι ι ℝ) :
    padLaplacian L = Matrix.fromBlocks L 0 0 0 := by rfl

@[simp]
lemma padLaplacian_inl_inl (L : Matrix ι ι ℝ) (i j : ι) :
    padLaplacian L (Sum.inl i) (Sum.inl j) = L i j := by rfl

@[simp]
lemma padLaplacian_inl_inr (L : Matrix ι ι ℝ) (i : ι) (u : Unit) :
    padLaplacian L (Sum.inl i) (Sum.inr u) = 0 := by rfl

@[simp]
lemma padLaplacian_inr_inl (L : Matrix ι ι ℝ) (u : Unit) (j : ι) :
    padLaplacian L (Sum.inr u) (Sum.inl j) = 0 := by rfl

@[simp]
lemma padLaplacian_inr_inr (L : Matrix ι ι ℝ) (u v : Unit) :
    padLaplacian L (Sum.inr u) (Sum.inr v) = 0 := by rfl

/-- The bidirectionally coupled augmented Laplacian $L_{\mathrm{aug}}^b$ for base Laplacian `L`
and attack weight vector `b`. When $\sum_i b_i = -c$, the bottom-right entry equals $-c$. -/
def augBi [Fintype ι] [DecidableEq ι] (L : Matrix ι ι ℝ) (b : ι → ℝ) :
    Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℝ :=
  Matrix.fromBlocks (L + Matrix.diagonal b) (Matrix.of fun i _ ↦ -b i)
    (Matrix.of fun _ j ↦ -b j) (Matrix.of fun _ _ ↦ ∑ i : ι, b i)

lemma augBi_def [Fintype ι] [DecidableEq ι] (L : Matrix ι ι ℝ) (b : ι → ℝ) :
    augBi L b =
      Matrix.fromBlocks (L + Matrix.diagonal b) (Matrix.of fun i _ ↦ -b i)
        (Matrix.of fun _ j ↦ -b j) (Matrix.of fun _ _ ↦ ∑ i : ι, b i) := by rfl

@[simp]
lemma augBi_inl_inl [Fintype ι] [DecidableEq ι] (L : Matrix ι ι ℝ) (b : ι → ℝ) (i j : ι) :
    augBi L b (Sum.inl i) (Sum.inl j) = L i j + if i = j then b i else 0 := by
  simp [augBi_def, Matrix.diagonal_apply]

@[simp]
lemma augBi_inl_inr [Fintype ι] [DecidableEq ι] (L : Matrix ι ι ℝ) (b : ι → ℝ)
    (i : ι) (u : Unit) :
    augBi L b (Sum.inl i) (Sum.inr u) = -b i := by rfl

@[simp]
lemma augBi_inr_inl [Fintype ι] [DecidableEq ι] (L : Matrix ι ι ℝ) (b : ι → ℝ)
    (u : Unit) (j : ι) :
    augBi L b (Sum.inr u) (Sum.inl j) = -b j := by rfl

@[simp]
lemma augBi_inr_inr [Fintype ι] [DecidableEq ι] (L : Matrix ι ι ℝ) (b : ι → ℝ) (u v : Unit) :
    augBi L b (Sum.inr u) (Sum.inr v) = ∑ i : ι, b i := by rfl

/-- The unidirectionally coupled augmented Laplacian $L_{\mathrm{aug}}^u$ for base Laplacian `L`
and attack weight vector `b`. -/
def augUni [DecidableEq ι] (L : Matrix ι ι ℝ) (b : ι → ℝ) :
    Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℝ :=
  Matrix.fromBlocks (L + Matrix.diagonal b) (Matrix.of fun i _ ↦ -b i) 0 0

lemma augUni_def [DecidableEq ι] (L : Matrix ι ι ℝ) (b : ι → ℝ) :
    augUni L b =
      Matrix.fromBlocks (L + Matrix.diagonal b) (Matrix.of fun i _ ↦ -b i) 0 0 := by rfl

@[simp]
lemma augUni_inl_inl [DecidableEq ι] (L : Matrix ι ι ℝ) (b : ι → ℝ) (i j : ι) :
    augUni L b (Sum.inl i) (Sum.inl j) = L i j + if i = j then b i else 0 := by
  simp [augUni_def, Matrix.diagonal_apply]

@[simp]
lemma augUni_inl_inr [DecidableEq ι] (L : Matrix ι ι ℝ) (b : ι → ℝ) (i : ι) (u : Unit) :
    augUni L b (Sum.inl i) (Sum.inr u) = -b i := by rfl

@[simp]
lemma augUni_inr_inl [DecidableEq ι] (L : Matrix ι ι ℝ) (b : ι → ℝ) (u : Unit) (j : ι) :
    augUni L b (Sum.inr u) (Sum.inl j) = 0 := by rfl

@[simp]
lemma augUni_inr_inr [DecidableEq ι] (L : Matrix ι ι ℝ) (b : ι → ℝ) (u v : Unit) :
    augUni L b (Sum.inr u) (Sum.inr v) = 0 := by rfl

/-- Single-node attack weight vector concentrating the entire budget `-c` on node `i`. -/
def singleAttackVec [DecidableEq ι] (i : ι) (c : ℝ) : ι → ℝ :=
  fun j ↦ if j = i then -c else 0

lemma singleAttackVec_def [DecidableEq ι] (i : ι) (c : ℝ) :
    singleAttackVec i c = fun j ↦ if j = i then -c else 0 := by rfl

@[simp]
lemma singleAttackVec_apply [DecidableEq ι] (i : ι) (c : ℝ) (j : ι) :
    singleAttackVec i c j = if j = i then -c else 0 := by rfl

@[simp]
lemma singleAttackVec_zero [DecidableEq ι] (i : ι) :
    singleAttackVec i 0 = 0 := by
  ext j
  simp

lemma sum_singleAttackVec [Fintype ι] [DecidableEq ι] (i : ι) (c : ℝ) :
    ∑ j : ι, singleAttackVec i c j = -c := by
  simp

/-- Unit bidirectional single-node attack perturbation matrix $P_i^b$ targeting node `i`:
entries $-1$ at `(inl i, inl i)` and `(inr (), inr ())`, $+1$ at `(inl i, inr ())` and
`(inr (), inl i)`, and $0$ elsewhere. -/
def attackMatBi [Fintype ι] [DecidableEq ι] (i : ι) : Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℝ :=
  augBi (0 : Matrix ι ι ℝ) (singleAttackVec i 1)

lemma attackMatBi_def [Fintype ι] [DecidableEq ι] (i : ι) :
    attackMatBi i = augBi (0 : Matrix ι ι ℝ) (singleAttackVec i 1) := by rfl

@[simp]
lemma attackMatBi_inl_inl [Fintype ι] [DecidableEq ι] (i j k : ι) :
    attackMatBi i (Sum.inl j) (Sum.inl k) = if j = k then (if j = i then -1 else 0) else 0 := by
  simp [attackMatBi_def]

@[simp]
lemma attackMatBi_inl_inr [Fintype ι] [DecidableEq ι] (i j : ι) (u : Unit) :
    attackMatBi i (Sum.inl j) (Sum.inr u) = if j = i then 1 else 0 := by
  simp only [attackMatBi_def, augBi_inl_inr, singleAttackVec_apply]
  split_ifs <;> ring

@[simp]
lemma attackMatBi_inr_inl [Fintype ι] [DecidableEq ι] (i : ι) (u : Unit) (j : ι) :
    attackMatBi i (Sum.inr u) (Sum.inl j) = if j = i then 1 else 0 := by
  simp only [attackMatBi_def, augBi_inr_inl, singleAttackVec_apply]
  split_ifs <;> ring

@[simp]
lemma attackMatBi_inr_inr [Fintype ι] [DecidableEq ι] (i : ι) (u v : Unit) :
    attackMatBi i (Sum.inr u) (Sum.inr v) = -1 := by
  simp [attackMatBi_def]

/-- Unit unidirectional single-node attack perturbation matrix $P_i^u$ targeting node `i`:
entry $-1$ at `(inl i, inl i)`, $+1$ at `(inl i, inr ())`, and $0$ elsewhere. -/
def attackMatUni [DecidableEq ι] (i : ι) : Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℝ :=
  augUni (0 : Matrix ι ι ℝ) (singleAttackVec i 1)

lemma attackMatUni_def [DecidableEq ι] (i : ι) :
    attackMatUni i = augUni (0 : Matrix ι ι ℝ) (singleAttackVec i 1) := by rfl

@[simp]
lemma attackMatUni_inl_inl [DecidableEq ι] (i j k : ι) :
    attackMatUni i (Sum.inl j) (Sum.inl k) = if j = k then (if j = i then -1 else 0) else 0 := by
  simp [attackMatUni_def]

@[simp]
lemma attackMatUni_inl_inr [DecidableEq ι] (i j : ι) (u : Unit) :
    attackMatUni i (Sum.inl j) (Sum.inr u) = if j = i then 1 else 0 := by
  simp only [attackMatUni_def, augUni_inl_inr, singleAttackVec_apply]
  split_ifs <;> ring

@[simp]
lemma attackMatUni_inr_inl [DecidableEq ι] (i : ι) (u : Unit) (j : ι) :
    attackMatUni i (Sum.inr u) (Sum.inl j) = 0 := by
  simp [attackMatUni_def]

@[simp]
lemma attackMatUni_inr_inr [DecidableEq ι] (i : ι) (u v : Unit) :
    attackMatUni i (Sum.inr u) (Sum.inr v) = 0 := by
  simp [attackMatUni_def]

/-- Feasibility predicate for an intruder attack weight vector `b` with attack budget `c`:
all weights are nonpositive ($b_i \le 0$) and sum to $-c$. -/
def IsFeasibleAttack [Fintype ι] (c : ℝ) (b : ι → ℝ) : Prop :=
  (∀ i : ι, b i ≤ 0) ∧ ∑ i : ι, b i = -c

lemma isFeasibleAttack_def [Fintype ι] (c : ℝ) (b : ι → ℝ) :
    IsFeasibleAttack c b ↔ (∀ i : ι, b i ≤ 0) ∧ ∑ i : ι, b i = -c := by rfl

lemma isFeasibleAttack_nonneg [Fintype ι] {c : ℝ} {b : ι → ℝ} (hb : IsFeasibleAttack c b) :
    0 ≤ c := by
  have hsum : ∑ i : ι, b i ≤ 0 := Finset.sum_nonpos fun i _ ↦ hb.1 i
  linarith [hb.2]

lemma isFeasibleAttack_singleAttackVec [Fintype ι] [DecidableEq ι] (i : ι) {c : ℝ} (hc : 0 ≤ c) :
    IsFeasibleAttack c (singleAttackVec i c) := by
  refine ⟨fun j ↦ ?_, sum_singleAttackVec i c⟩
  simp only [singleAttackVec_apply]
  split_ifs <;> linarith

@[simp]
lemma augBi_zero [Fintype ι] [DecidableEq ι] (L : Matrix ι ι ℝ) :
    augBi L 0 = padLaplacian L := by
  ext a b
  cases a <;> cases b <;> simp

@[simp]
lemma augUni_zero [DecidableEq ι] (L : Matrix ι ι ℝ) :
    augUni L 0 = padLaplacian L := by
  ext a b
  cases a <;> cases b <;> simp

lemma augBi_single [Fintype ι] [DecidableEq ι] (L : Matrix ι ι ℝ) (i : ι) (c : ℝ) :
    augBi L (singleAttackVec i c) = padLaplacian L + c • attackMatBi i := by
  ext a b
  cases a with
  | inl j =>
    cases b with
    | inl k =>
      simp only [augBi_inl_inl, Matrix.add_apply, Matrix.smul_apply, padLaplacian_inl_inl,
        attackMatBi_inl_inl, singleAttackVec_apply, smul_eq_mul]
      split_ifs <;> ring
    | inr u =>
      simp only [augBi_inl_inr, Matrix.add_apply, Matrix.smul_apply, padLaplacian_inl_inr,
        attackMatBi_inl_inr, singleAttackVec_apply, smul_eq_mul]
      split_ifs <;> ring
  | inr u =>
    cases b with
    | inl j =>
      simp only [augBi_inr_inl, Matrix.add_apply, Matrix.smul_apply, padLaplacian_inr_inl,
        attackMatBi_inr_inl, singleAttackVec_apply, smul_eq_mul]
      split_ifs <;> ring
    | inr v => simp

lemma augUni_single [DecidableEq ι] (L : Matrix ι ι ℝ) (i : ι) (c : ℝ) :
    augUni L (singleAttackVec i c) = padLaplacian L + c • attackMatUni i := by
  ext a b
  cases a with
  | inl j =>
    cases b with
    | inl k =>
      simp only [augUni_inl_inl, Matrix.add_apply, Matrix.smul_apply, padLaplacian_inl_inl,
        attackMatUni_inl_inl, singleAttackVec_apply, smul_eq_mul]
      split_ifs <;> ring
    | inr u =>
      simp only [augUni_inl_inr, Matrix.add_apply, Matrix.smul_apply, padLaplacian_inl_inr,
        attackMatUni_inl_inr, singleAttackVec_apply, smul_eq_mul]
      split_ifs <;> ring
  | inr u =>
    cases b <;> simp

lemma isSymm_augBi [Fintype ι] [DecidableEq ι] {L : Matrix ι ι ℝ} (hL : L.IsSymm) (b : ι → ℝ) :
    (augBi L b).IsSymm := by
  ext a d
  cases a with
  | inl i =>
    cases d with
    | inl j =>
      have hij : L j i = L i j := congr_fun (congr_fun hL i) j
      simp only [Matrix.transpose_apply, augBi_inl_inl, hij]
      by_cases h : i = j
      · subst h; simp
      · have hji : j ≠ i := Ne.symm h
        simp [h, hji]
    | inr u => simp
  | inr u =>
    cases d <;> simp

lemma isSymm_attackMatBi [Fintype ι] [DecidableEq ι] (i : ι) :
    (attackMatBi i).IsSymm := by
  rw [attackMatBi_def]
  exact isSymm_augBi (by ext j k; simp) _

lemma isZeroRowSum_padLaplacian [Fintype ι] {L : Matrix ι ι ℝ} (hL : IsZeroRowSum L) :
    IsZeroRowSum (padLaplacian L) := by
  rw [isZeroRowSum_def] at hL ⊢
  intro a
  cases a with
  | inl i => simp [Fintype.sum_sum_type, hL i]
  | inr u => simp [Fintype.sum_sum_type]

lemma isZeroRowSum_augBi [Fintype ι] [DecidableEq ι] {L : Matrix ι ι ℝ} (hL : IsZeroRowSum L)
    (b : ι → ℝ) : IsZeroRowSum (augBi L b) := by
  rw [isZeroRowSum_def] at hL ⊢
  intro a
  cases a with
  | inl i => simp [Fintype.sum_sum_type, Finset.sum_add_distrib, hL i]
  | inr u => simp [Fintype.sum_sum_type, Finset.sum_neg_distrib]

lemma isZeroRowSum_augUni [Fintype ι] [DecidableEq ι] {L : Matrix ι ι ℝ} (hL : IsZeroRowSum L)
    (b : ι → ℝ) : IsZeroRowSum (augUni L b) := by
  rw [isZeroRowSum_def] at hL ⊢
  intro a
  cases a with
  | inl i => simp [Fintype.sum_sum_type, Finset.sum_add_distrib, hL i]
  | inr u => simp [Fintype.sum_sum_type]

lemma isBalanced_padLaplacian [Fintype ι] {L : Matrix ι ι ℝ} (hL : IsBalanced L) :
    IsBalanced (padLaplacian L) := by
  rw [isBalanced_def] at hL ⊢
  refine ⟨isZeroRowSum_padLaplacian hL.1, fun a ↦ ?_⟩
  cases a with
  | inl j => simp [Fintype.sum_sum_type, hL.2 j]
  | inr u => simp [Fintype.sum_sum_type]

lemma isBalanced_augBi [Fintype ι] [DecidableEq ι] {L : Matrix ι ι ℝ} (hL : IsBalanced L)
    (b : ι → ℝ) : IsBalanced (augBi L b) := by
  rw [isBalanced_def] at hL ⊢
  refine ⟨isZeroRowSum_augBi hL.1 b, fun a ↦ ?_⟩
  cases a with
  | inl j => simp [Fintype.sum_sum_type, Finset.sum_add_distrib, hL.2 j]
  | inr u => simp [Fintype.sum_sum_type, Finset.sum_neg_distrib]

end DefinitionsAndAPI

section QuadraticForms

variable {ι : Type*} [Fintype ι]

/-- Quadratic form of the padded Laplacian $\tilde{L}$ restricts to the network coordinates. -/
theorem dotProduct_padLaplacian_mulVec (L : Matrix ι ι ℝ) (y : ι ⊕ Unit → ℝ) :
    y ⬝ᵥ (padLaplacian L *ᵥ y) =
      (fun i ↦ y (Sum.inl i)) ⬝ᵥ (L *ᵥ fun i ↦ y (Sum.inl i)) := by
  simp [dotProduct, Matrix.mulVec, Fintype.sum_sum_type]

/-- Quadratic-form expansion of $L_{\mathrm{aug}}^b$ separating the linear dependence on `b`. -/
theorem dotProduct_augBi_mulVec [DecidableEq ι] (L : Matrix ι ι ℝ) (b : ι → ℝ)
    (y : ι ⊕ Unit → ℝ) :
    y ⬝ᵥ (augBi L b *ᵥ y) =
      (fun i ↦ y (Sum.inl i)) ⬝ᵥ (L *ᵥ fun i ↦ y (Sum.inl i)) +
        (∑ i : ι, b i) * y (Sum.inr ()) ^ 2 +
        ∑ i : ι, (y (Sum.inl i) ^ 2 - 2 * y (Sum.inr ()) * y (Sum.inl i)) * b i := by
  set yr : ι → ℝ := fun i ↦ y (Sum.inl i)
  set yl : ℝ := y (Sum.inr ())
  have hrow_inl : ∀ i : ι,
      (augBi L b *ᵥ y) (Sum.inl i) = (L *ᵥ yr) i + b i * yr i - b i * yl := by
    intro i
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Finset.univ_unique,
      Finset.sum_singleton, augBi_inl_inl, augBi_inl_inr, add_mul, Finset.sum_add_distrib,
      ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, neg_mul]
    ring
  have hrow_inr :
      (augBi L b *ᵥ y) (Sum.inr ()) = -(∑ j : ι, b j * yr j) + (∑ i : ι, b i) * yl := by
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Finset.univ_unique,
      Finset.sum_singleton, augBi_inr_inl, augBi_inr_inr, neg_mul, Finset.sum_neg_distrib]
    rfl
  calc
    y ⬝ᵥ (augBi L b *ᵥ y)
      = (∑ i : ι, yr i * (augBi L b *ᵥ y) (Sum.inl i)) +
          yl * (augBi L b *ᵥ y) (Sum.inr ()) := by
        simp [dotProduct, Fintype.sum_sum_type, yr, yl]
    _ = (∑ i : ι, (yr i * (L *ᵥ yr) i + (yr i ^ 2 - yl * yr i) * b i)) +
          ((∑ i : ι, b i) * yl ^ 2 - ∑ i : ι, (yl * yr i) * b i) := by
        congr 1
        · refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [hrow_inl i]
          ring
        · rw [hrow_inr, mul_add, mul_neg, Finset.mul_sum]
          have hmul : ∑ i : ι, yl * (b i * yr i) = ∑ i : ι, (yl * yr i) * b i :=
            Finset.sum_congr rfl fun i _ ↦ by ring
          rw [hmul]
          ring
    _ = yr ⬝ᵥ (L *ᵥ yr) + (∑ i : ι, b i) * yl ^ 2 +
          ∑ i : ι, (yr i ^ 2 - 2 * yl * yr i) * b i := by
        rw [Finset.sum_add_distrib]
        have hcomb :
            (∑ i : ι, (yr i ^ 2 - yl * yr i) * b i) - ∑ i : ι, (yl * yr i) * b i =
              ∑ i : ι, (yr i ^ 2 - 2 * yl * yr i) * b i := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ by ring
        have hdot : ∑ i : ι, yr i * (L *ᵥ yr) i = yr ⬝ᵥ (L *ᵥ yr) := rfl
        linarith

/-- Sum-of-squares form of the bidirectional augmented Laplacian quadratic form. -/
theorem dotProduct_augBi_mulVec_sq [DecidableEq ι] (L : Matrix ι ι ℝ) (b : ι → ℝ)
    (y : ι ⊕ Unit → ℝ) :
    y ⬝ᵥ (augBi L b *ᵥ y) =
      (fun i ↦ y (Sum.inl i)) ⬝ᵥ (L *ᵥ fun i ↦ y (Sum.inl i)) +
        ∑ i : ι, b i * (y (Sum.inl i) - y (Sum.inr ())) ^ 2 := by
  rw [dotProduct_augBi_mulVec, Finset.sum_mul, add_assoc, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ by ring

/-- Quadratic-form expansion of $L_{\mathrm{aug}}^u$ separating the linear dependence on `b`. -/
theorem dotProduct_augUni_mulVec [DecidableEq ι] (L : Matrix ι ι ℝ) (b : ι → ℝ)
    (y : ι ⊕ Unit → ℝ) :
    y ⬝ᵥ (augUni L b *ᵥ y) =
      (fun i ↦ y (Sum.inl i)) ⬝ᵥ (L *ᵥ fun i ↦ y (Sum.inl i)) +
        ∑ i : ι, (y (Sum.inl i) ^ 2 - y (Sum.inr ()) * y (Sum.inl i)) * b i := by
  set yr : ι → ℝ := fun i ↦ y (Sum.inl i)
  set yl : ℝ := y (Sum.inr ())
  have hrow_inl : ∀ i : ι,
      (augUni L b *ᵥ y) (Sum.inl i) = (L *ᵥ yr) i + b i * yr i - b i * yl := by
    intro i
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Finset.univ_unique,
      Finset.sum_singleton, augUni_inl_inl, augUni_inl_inr, add_mul, Finset.sum_add_distrib,
      ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, neg_mul]
    ring
  have hrow_inr : (augUni L b *ᵥ y) (Sum.inr ()) = 0 := by
    simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  calc
    y ⬝ᵥ (augUni L b *ᵥ y)
      = ∑ i : ι, yr i * (augUni L b *ᵥ y) (Sum.inl i) := by
        simp [dotProduct, Fintype.sum_sum_type, hrow_inr, yr]
    _ = ∑ i : ι, (yr i * (L *ᵥ yr) i + (yr i ^ 2 - yl * yr i) * b i) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hrow_inl i]
        ring
    _ = yr ⬝ᵥ (L *ᵥ yr) + ∑ i : ι, (yr i ^ 2 - yl * yr i) * b i := by
        rw [Finset.sum_add_distrib]
        rfl

/-- Quadratic form of the unit bidirectional single-node attack matrix `attackMatBi i`. -/
theorem dotProduct_attackMatBi_mulVec [DecidableEq ι] (i : ι) (y : ι ⊕ Unit → ℝ) :
    y ⬝ᵥ (attackMatBi i *ᵥ y) = -(y (Sum.inl i) - y (Sum.inr ())) ^ 2 := by
  rw [attackMatBi_def, dotProduct_augBi_mulVec_sq]
  simp [singleAttackVec_apply]

/-- Quadratic form of the unit unidirectional single-node attack matrix `attackMatUni i`. -/
theorem dotProduct_attackMatUni_mulVec [DecidableEq ι] (i : ι) (y : ι ⊕ Unit → ℝ) :
    y ⬝ᵥ (attackMatUni i *ᵥ y) = -(y (Sum.inl i) ^ 2) + y (Sum.inl i) * y (Sum.inr ()) := by
  rw [attackMatUni_def, dotProduct_augUni_mulVec]
  simp only [Matrix.zero_mulVec, dotProduct_zero, zero_add, singleAttackVec_apply, mul_ite,
    mul_neg, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  ring

end QuadraticForms

section Propositions

variable {ι : Type*} [Fintype ι]

/-- Test vector $[-1, \dots, -1, N]^\top \in \mathbb{R}^{N+1}$ with zero entry sum, placing the
value $N = |\iota|$ on the intruder coordinate `Sum.inr ()`. -/
def intruderTestVec : ι ⊕ Unit → ℝ :=
  Sum.elim (fun _ ↦ (-1 : ℝ)) (fun _ ↦ (Fintype.card ι : ℝ))

lemma intruderTestVec_def :
    intruderTestVec (ι := ι) = Sum.elim (fun _ ↦ (-1 : ℝ)) (fun _ ↦ (Fintype.card ι : ℝ)) := by
  rfl

@[simp]
lemma intruderTestVec_inl (i : ι) : intruderTestVec (Sum.inl i) = -1 := by rfl

@[simp]
lemma intruderTestVec_inr (u : Unit) :
    intruderTestVec (ι := ι) (Sum.inr u) = (Fintype.card ι : ℝ) := by rfl

lemma sum_intruderTestVec : ∑ k : ι ⊕ Unit, intruderTestVec k = 0 := by
  simp [Fintype.sum_sum_type]

lemma dotProduct_intruderTestVec :
    intruderTestVec (ι := ι) ⬝ᵥ intruderTestVec =
      (Fintype.card ι : ℝ) ^ 2 + (Fintype.card ι : ℝ) := by
  simp [dotProduct, Fintype.sum_sum_type]
  ring

/-- Linear minimization over the negative simplex: for any weights `β` and feasible attack `b` of
budget `c`, concentrating the full budget `-c` at a maximizer of `β` never increases `∑ β_i b_i`. -/
private lemma exists_single_linear_le [DecidableEq ι] [Nonempty ι] (β : ι → ℝ) {c : ℝ} {b : ι → ℝ}
    (hb : IsFeasibleAttack c b) :
    ∃ iStar : ι, ∑ i : ι, β i * singleAttackVec iStar c i ≤ ∑ i : ι, β i * b i := by
  obtain ⟨iStar, _, hiStar⟩ := Finset.exists_max_image Finset.univ β Finset.univ_nonempty
  refine ⟨iStar, ?_⟩
  have hsingle : ∑ i : ι, β i * singleAttackVec iStar c i = β iStar * (-c) := by
    simp [singleAttackVec_apply]
  rw [hsingle, ← hb.2, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦
    mul_le_mul_of_nonpos_right (hiStar i (Finset.mem_univ i)) (hb.1 i)

/-- For any feasible bidirectional attack `b` of budget `c`, some single-node attack with the same
budget achieves an algebraic connectivity no larger than that of `b`. -/
theorem prop1_bi_single_node_le [DecidableEq ι] [Nonempty ι] (L : Matrix ι ι ℝ) {c : ℝ}
    {b : ι → ℝ} (hb : IsFeasibleAttack c b) :
    ∃ i : ι, algConn (augBi L (singleAttackVec i c)) ≤ algConn (augBi L b) := by
  have : Nontrivial (ι ⊕ Unit) := ⟨⟨Sum.inl (Classical.arbitrary ι), Sum.inr (), Sum.inl_ne_inr⟩⟩
  obtain ⟨y, hy1, hy0, hy_val⟩ := exists_unit_zeroSum_eq_algConn (augBi L b)
  let β : ι → ℝ := fun i ↦ y (Sum.inl i) ^ 2 - 2 * y (Sum.inr ()) * y (Sum.inl i)
  obtain ⟨iStar, hlin⟩ := exists_single_linear_le β hb
  refine ⟨iStar, ?_⟩
  have hquad :
      y ⬝ᵥ (augBi L (singleAttackVec iStar c) *ᵥ y) ≤ y ⬝ᵥ (augBi L b *ᵥ y) := by
    rw [dotProduct_augBi_mulVec, dotProduct_augBi_mulVec, sum_singleAttackVec, hb.2]
    change (fun i ↦ y (Sum.inl i)) ⬝ᵥ (L *ᵥ fun i ↦ y (Sum.inl i)) +
        (-c) * y (Sum.inr ()) ^ 2 + ∑ i : ι, β i * singleAttackVec iStar c i ≤
      (fun i ↦ y (Sum.inl i)) ⬝ᵥ (L *ᵥ fun i ↦ y (Sum.inl i)) +
        (-c) * y (Sum.inr ()) ^ 2 + ∑ i : ι, β i * b i
    linarith [hlin]
  exact (algConn_le_dotProduct (augBi L (singleAttackVec iStar c)) hy1 hy0).trans
    (hquad.trans hy_val.le)

/-- Optimal bidirectional attack theorem: for any nonnegative budget `c`, the minimum algebraic
connectivity over all feasible bidirectional attacks is achieved by allocating the full budget to
a single network node. -/
theorem prop1_bi_single_node_optimal [DecidableEq ι] [Nonempty ι] (L : Matrix ι ι ℝ) {c : ℝ}
    (hc : 0 ≤ c) :
    ∃ iStar : ι, IsFeasibleAttack c (singleAttackVec iStar c) ∧
      ∀ b : ι → ℝ, IsFeasibleAttack c b →
        algConn (augBi L (singleAttackVec iStar c)) ≤ algConn (augBi L b) := by
  obtain ⟨iStar, _, hiStar⟩ :=
    Finset.exists_min_image Finset.univ (fun i : ι ↦ algConn (augBi L (singleAttackVec i c)))
      Finset.univ_nonempty
  refine ⟨iStar, isFeasibleAttack_singleAttackVec iStar hc, fun b hb ↦ ?_⟩
  obtain ⟨i, hi⟩ := prop1_bi_single_node_le L hb
  exact (hiStar i (Finset.mem_univ i)).trans hi

/-- Exact Rayleigh quotient of $L_{\mathrm{aug}}^b$ on `intruderTestVec`. -/
theorem rayleigh_augBi_intruderTestVec [DecidableEq ι] {L : Matrix ι ι ℝ} {c : ℝ} {b : ι → ℝ}
    (hL : IsZeroRowSum L) (hb : IsFeasibleAttack c b) :
    (intruderTestVec ⬝ᵥ (augBi L b *ᵥ intruderTestVec)) /
        (intruderTestVec (ι := ι) ⬝ᵥ intruderTestVec) =
      -((Fintype.card ι : ℝ) + 1) ^ 2 * c /
        ((Fintype.card ι : ℝ) ^ 2 + (Fintype.card ι : ℝ)) := by
  rw [dotProduct_augBi_mulVec_sq, dotProduct_intruderTestVec]
  have hL0 : (fun _ : ι ↦ (-1 : ℝ)) ⬝ᵥ (L *ᵥ fun _ : ι ↦ (-1 : ℝ)) = 0 := by
    rw [hL.mulVec_const (-1), dotProduct_zero]
  have hsum :
      ∑ i : ι, b i * ((-1 : ℝ) - (Fintype.card ι : ℝ)) ^ 2 =
        -((Fintype.card ι : ℝ) + 1) ^ 2 * c := by
    rw [← Finset.sum_mul, hb.2]
    ring
  simp only [intruderTestVec_inl, intruderTestVec_inr, hL0, zero_add, hsum]

/-- Explicit upper bound for bidirectional attacks:
$f(L_{\mathrm{aug}}^b) \le -\frac{N + 1}{N} c$. -/
theorem prop2_bi_le_neg_ratio [DecidableEq ι] [Nonempty ι] {L : Matrix ι ι ℝ} {c : ℝ} {b : ι → ℝ}
    (hL : IsZeroRowSum L) (hb : IsFeasibleAttack c b) :
    algConn (augBi L b) ≤ -(((Fintype.card ι : ℝ) + 1) / (Fintype.card ι : ℝ)) * c := by
  set N : ℝ := (Fintype.card ι : ℝ)
  have hN_pos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hden_pos : 0 < intruderTestVec (ι := ι) ⬝ᵥ intruderTestVec := by
    rw [dotProduct_intruderTestVec]
    positivity
  have hle :
      algConn (augBi L b) ≤
        (intruderTestVec ⬝ᵥ (augBi L b *ᵥ intruderTestVec)) /
          (intruderTestVec (ι := ι) ⬝ᵥ intruderTestVec) := by
    rw [le_div_iff₀ hden_pos]
    exact algConn_mul_dotProduct_le (augBi L b) sum_intruderTestVec
  rw [rayleigh_augBi_intruderTestVec hL hb] at hle
  have hsimp : -((N + 1) ^ 2) * c / (N ^ 2 + N) = -((N + 1) / N) * c := by
    have hN1_ne : N + 1 ≠ 0 := by linarith
    have hN_ne : N ≠ 0 := hN_pos.ne'
    field_simp
  exact hle.trans_eq hsimp

/-- Nonpositivity under any feasible bidirectional attack with nonnegative budget `c`. -/
theorem prop2_bi_nonpos [DecidableEq ι] [Nonempty ι] {L : Matrix ι ι ℝ} {c : ℝ} {b : ι → ℝ}
    (hL : IsZeroRowSum L) (hc : 0 ≤ c) (hb : IsFeasibleAttack c b) :
    algConn (augBi L b) ≤ 0 := by
  have hle := prop2_bi_le_neg_ratio hL hb
  have hN_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hratio_nonneg : 0 ≤ (((Fintype.card ι : ℝ) + 1) / (Fintype.card ι : ℝ)) * c := by
    positivity
  linarith

/-- Strict negativity under any feasible bidirectional attack with positive budget `c > 0`. -/
theorem prop2_bi_neg_of_pos [DecidableEq ι] [Nonempty ι] {L : Matrix ι ι ℝ} {c : ℝ} {b : ι → ℝ}
    (hL : IsZeroRowSum L) (hc : 0 < c) (hb : IsFeasibleAttack c b) :
    algConn (augBi L b) < 0 := by
  have hle := prop2_bi_le_neg_ratio hL hb
  have hN_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hratio_pos : 0 < (((Fintype.card ι : ℝ) + 1) / (Fintype.card ι : ℝ)) * c := by
    positivity
  linarith

/-- For any feasible unidirectional attack `b` of budget `c`, some single-node attack with the
same budget achieves an algebraic connectivity no larger than that of `b`. -/
theorem prop3_uni_single_node_le [DecidableEq ι] [Nonempty ι] (L : Matrix ι ι ℝ) {c : ℝ}
    {b : ι → ℝ} (hb : IsFeasibleAttack c b) :
    ∃ i : ι, algConn (augUni L (singleAttackVec i c)) ≤ algConn (augUni L b) := by
  have : Nontrivial (ι ⊕ Unit) := ⟨⟨Sum.inl (Classical.arbitrary ι), Sum.inr (), Sum.inl_ne_inr⟩⟩
  obtain ⟨y, hy1, hy0, hy_val⟩ := exists_unit_zeroSum_eq_algConn (augUni L b)
  let β : ι → ℝ := fun i ↦ y (Sum.inl i) ^ 2 - y (Sum.inr ()) * y (Sum.inl i)
  obtain ⟨iStar, hlin⟩ := exists_single_linear_le β hb
  refine ⟨iStar, ?_⟩
  have hquad :
      y ⬝ᵥ (augUni L (singleAttackVec iStar c) *ᵥ y) ≤ y ⬝ᵥ (augUni L b *ᵥ y) := by
    rw [dotProduct_augUni_mulVec, dotProduct_augUni_mulVec]
    change (fun i ↦ y (Sum.inl i)) ⬝ᵥ (L *ᵥ fun i ↦ y (Sum.inl i)) +
        ∑ i : ι, β i * singleAttackVec iStar c i ≤
      (fun i ↦ y (Sum.inl i)) ⬝ᵥ (L *ᵥ fun i ↦ y (Sum.inl i)) + ∑ i : ι, β i * b i
    linarith [hlin]
  exact (algConn_le_dotProduct (augUni L (singleAttackVec iStar c)) hy1 hy0).trans
    (hquad.trans hy_val.le)

/-- Optimal unidirectional attack theorem: for any nonnegative budget `c`, the minimum algebraic
connectivity over all feasible unidirectional attacks is achieved by allocating the full budget to
a single network node. -/
theorem prop3_uni_single_node_optimal [DecidableEq ι] [Nonempty ι] (L : Matrix ι ι ℝ) {c : ℝ}
    (hc : 0 ≤ c) :
    ∃ iStar : ι, IsFeasibleAttack c (singleAttackVec iStar c) ∧
      ∀ b : ι → ℝ, IsFeasibleAttack c b →
        algConn (augUni L (singleAttackVec iStar c)) ≤ algConn (augUni L b) := by
  obtain ⟨iStar, _, hiStar⟩ :=
    Finset.exists_min_image Finset.univ (fun i : ι ↦ algConn (augUni L (singleAttackVec i c)))
      Finset.univ_nonempty
  refine ⟨iStar, isFeasibleAttack_singleAttackVec iStar hc, fun b hb ↦ ?_⟩
  obtain ⟨i, hi⟩ := prop3_uni_single_node_le L hb
  exact (hiStar i (Finset.mem_univ i)).trans hi

/-- Exact Rayleigh quotient of $L_{\mathrm{aug}}^u$ on `intruderTestVec`. -/
theorem rayleigh_augUni_intruderTestVec [DecidableEq ι] {L : Matrix ι ι ℝ} {c : ℝ} {b : ι → ℝ}
    (hL : IsZeroRowSum L) (hb : IsFeasibleAttack c b) :
    (intruderTestVec ⬝ᵥ (augUni L b *ᵥ intruderTestVec)) /
        (intruderTestVec (ι := ι) ⬝ᵥ intruderTestVec) =
      -(((Fintype.card ι : ℝ) + 1) * c) /
        ((Fintype.card ι : ℝ) ^ 2 + (Fintype.card ι : ℝ)) := by
  rw [dotProduct_augUni_mulVec, dotProduct_intruderTestVec]
  have hL0 : (fun _ : ι ↦ (-1 : ℝ)) ⬝ᵥ (L *ᵥ fun _ : ι ↦ (-1 : ℝ)) = 0 := by
    rw [hL.mulVec_const (-1), dotProduct_zero]
  have hsum :
      ∑ i : ι, ((-1 : ℝ) ^ 2 - (Fintype.card ι : ℝ) * (-1 : ℝ)) * b i =
        -(((Fintype.card ι : ℝ) + 1) * c) := by
    rw [← Finset.mul_sum, hb.2]
    ring
  simp only [intruderTestVec_inl, intruderTestVec_inr, hL0, zero_add, hsum]

/-- Explicit upper bound for unidirectional attacks:
$f(L_{\mathrm{aug}}^u) \le -\frac{c}{N}$. -/
theorem prop4_uni_le_neg_div [DecidableEq ι] [Nonempty ι] {L : Matrix ι ι ℝ} {c : ℝ} {b : ι → ℝ}
    (hL : IsZeroRowSum L) (hb : IsFeasibleAttack c b) :
    algConn (augUni L b) ≤ -(c / (Fintype.card ι : ℝ)) := by
  set N : ℝ := (Fintype.card ι : ℝ)
  have hN_pos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hden_pos : 0 < intruderTestVec (ι := ι) ⬝ᵥ intruderTestVec := by
    rw [dotProduct_intruderTestVec]
    positivity
  have hle :
      algConn (augUni L b) ≤
        (intruderTestVec ⬝ᵥ (augUni L b *ᵥ intruderTestVec)) /
          (intruderTestVec (ι := ι) ⬝ᵥ intruderTestVec) := by
    rw [le_div_iff₀ hden_pos]
    exact algConn_mul_dotProduct_le (augUni L b) sum_intruderTestVec
  rw [rayleigh_augUni_intruderTestVec hL hb] at hle
  have hsimp : -((N + 1) * c) / (N ^ 2 + N) = -(c / N) := by
    have hN1_ne : N + 1 ≠ 0 := by linarith
    have hN_ne : N ≠ 0 := hN_pos.ne'
    field_simp
  exact hle.trans_eq hsimp

/-- Nonpositivity under any feasible unidirectional attack with nonnegative budget `c`. -/
theorem prop4_uni_nonpos [DecidableEq ι] [Nonempty ι] {L : Matrix ι ι ℝ} {c : ℝ} {b : ι → ℝ}
    (hL : IsZeroRowSum L) (hc : 0 ≤ c) (hb : IsFeasibleAttack c b) :
    algConn (augUni L b) ≤ 0 := by
  have hle := prop4_uni_le_neg_div hL hb
  have hN_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hdiv_nonneg : 0 ≤ c / (Fintype.card ι : ℝ) := div_nonneg hc hN_pos.le
  linarith

/-- Strict negativity under any feasible unidirectional attack with positive budget `c > 0`. -/
theorem prop4_uni_neg_of_pos [DecidableEq ι] [Nonempty ι] {L : Matrix ι ι ℝ} {c : ℝ} {b : ι → ℝ}
    (hL : IsZeroRowSum L) (hc : 0 < c) (hb : IsFeasibleAttack c b) :
    algConn (augUni L b) < 0 := by
  have hle := prop4_uni_le_neg_div hL hb
  have hN_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hdiv_pos : 0 < c / (Fintype.card ι : ℝ) := div_pos hc hN_pos
  linarith

end Propositions

section Erratum3Counterexample

/-- The zero-sum vector $[2, -1, -1]^\top \in \mathbb{R}^3$ matching the entry ordering
$[N, -1, \dots, -1]^\top$ written in the paper's Methods proofs for $N = 2$. -/
def paperX0 : Fin 2 ⊕ Unit → ℝ :=
  Sum.elim ![2, -1] (fun _ ↦ -1)

lemma paperX0_def : paperX0 = Sum.elim ![2, -1] (fun _ ↦ -1) := by rfl

lemma sum_paperX0 : ∑ k : Fin 2 ⊕ Unit, paperX0 k = 0 := by
  simp [paperX0_def, Fintype.sum_sum_type, Fin.sum_univ_two]
  norm_num

lemma dotProduct_paperX0 : paperX0 ⬝ᵥ paperX0 = 6 := by
  simp [paperX0_def, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two]
  norm_num

private lemma quad_K2_paperX0 :
    (fun i : Fin 2 ↦ paperX0 (Sum.inl i)) ⬝ᵥ
      ((⊤ : SimpleGraph (Fin 2)).lapMatrix ℝ *ᵥ fun i : Fin 2 ↦ paperX0 (Sum.inl i)) = 9 := by
  have hdeg : ∀ i : Fin 2, (⊤ : SimpleGraph (Fin 2)).degree i = 1 := by
    intro i
    fin_cases i <;> decide
  simp [paperX0_def, dotProduct, Matrix.mulVec, Fin.sum_univ_two, SimpleGraph.lapMatrix,
    SimpleGraph.degMatrix, hdeg]
  norm_num

/-- Counterexample for the bidirectional Rayleigh quotient evaluation with
$[N, -1, \dots, -1]^\top$: on $K_2$ with a single-node attack on node `1`, `paperX0` yields
Rayleigh quotient $3/2 > 0$, independent of `c`, rather than
$-\frac{(2+1)^2 c}{2^2+2} = -\frac{3}{2} c \le 0$. -/
theorem erratum3_bi_paperX0_rayleigh (c : ℝ) :
    (paperX0 ⬝ᵥ (augBi ((⊤ : SimpleGraph (Fin 2)).lapMatrix ℝ) (singleAttackVec (1 : Fin 2) c) *ᵥ
        paperX0)) / (paperX0 ⬝ᵥ paperX0) = 3 / 2 := by
  rw [dotProduct_augBi_mulVec_sq, quad_K2_paperX0, dotProduct_paperX0]
  simp [paperX0_def]
  norm_num

/-- Counterexample for the unidirectional Rayleigh quotient evaluation with
$[N, -1, \dots, -1]^\top$: on $K_2$ with a single-node attack on node `1`, `paperX0` yields
Rayleigh quotient $3/2 > 0$, independent of `c`, rather than
$-\frac{(2+1) c}{2^2+2} = -\frac{1}{2} c \le 0$. -/
theorem erratum3_uni_paperX0_rayleigh (c : ℝ) :
    (paperX0 ⬝ᵥ (augUni ((⊤ : SimpleGraph (Fin 2)).lapMatrix ℝ) (singleAttackVec (1 : Fin 2) c) *ᵥ
        paperX0)) / (paperX0 ⬝ᵥ paperX0) = 3 / 2 := by
  rw [dotProduct_augUni_mulVec, quad_K2_paperX0, dotProduct_paperX0]
  simp [paperX0_def]
  norm_num

end Erratum3Counterexample

end Papers.arxiv_2502_08552
