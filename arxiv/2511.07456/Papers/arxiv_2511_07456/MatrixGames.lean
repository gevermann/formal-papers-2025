module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ilijas Farah, "Games in the matrix:
   Director's cut", arXiv:2511.07456 (v1), https://arxiv.org/abs/2511.07456v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_07456.MatrixNorms

/-!
# Matrix Ehrenfeucht–Fraïssé Games (`Γ_HS` and `Γ_OP`), Parity Obstruction, and `Γ_HS` Stability

This module formalizes Sections 2.1–2.2 of Ilijas Farah,
*"Games in the matrix: Director's cut"* (`arXiv:2511.07456v1`).

## Main declarations

- **Strict matrix game `Γ_ts(M_l, M_m, n)`**: `MatrixStrictPartialIso`,
  `MatrixStrictDuplicatorStrategy`, `MatrixStrictDuplicatorWins`, `matrixStrictDuplicatorWins_def`,
  `MatrixStrictDuplicatorWins.refl`, `MatrixStrictDuplicatorWins.symm`.
- **Approximate matrix games `Γ_HS(M_l, M_m, n, ε)` and `Γ_OP(M_l, M_m, n, ε)`**:
  `MatrixNormPayoff`, `MatrixNormDuplicatorStrategy`, `MatrixNormChallengerStrategy`,
  `MatrixHSDuplicatorStrategy`, `MatrixHSChallengerStrategy`, `MatrixHSDuplicatorWins`,
  `MatrixHSChallengerWins`, `MatrixOPDuplicatorStrategy`, `MatrixOPChallengerStrategy`,
  `MatrixOPDuplicatorWins`, `MatrixOPChallengerWins`, and strategy exclusion theorems.
- **Theorem 2.2, continuous sentence `ψ`, and
  `k`-divisibility**: `challengerWins_matrixOP_even_odd`, `psiVal`, `psiVal_eq_zero_of_even`,
  `psiVal_ge_of_odd`, `ten_pow_neg_ten_pow_ten_lt_psiVal_of_odd`, `challengerWins_matrixOP_dvd`.
- **Lemma 2.3 and Question 2.4**: `embedMatrixSucc`,
  `truncMatrixSucc`, `hsNorm_sub_embedMatrixSucc_truncMatrixSucc_le`,
  `duplicatorWins_matrixHS_succ`, `Question24`, `question24_def`, `question24_iff`.

## Source correspondence

- `games-in-the-matrix.tex` (`arXiv:2511.07456v1`),
  Sections 2.1–2.2 (lines 289–397).
-/

public section
noncomputable section
open scoped Matrix ComplexOrder
namespace Papers.arxiv_2511_07456
/-! ### 1. Strict Matrix Game `Γ_ts(M_l, M_m, n)` -/
section StrictGame

/-- Exact `*`-algebraic partial isomorphism condition for `r`-tuples of matrices in `M_l(ℂ)` and
`M_m(ℂ)` in the strict game `Γ_ts(M_l, M_m, n)`. -/
@[expose] def MatrixStrictPartialIso {l m r : ℕ} (a : Fin r → Matrix (Fin l) (Fin l) ℂ)
    (b : Fin r → Matrix (Fin m) (Fin m) ℂ) : Prop :=
  (∀ i j k : Fin r, (a i * a j = a k ↔ b i * b j = b k)) ∧
  (∀ (i j k : Fin r) (y z : ℂ), (y • a i + z • a j = a k ↔ y • b i + z • b j = b k)) ∧
  (∀ i j : Fin r, ((a i)ᴴ = a j ↔ (b i)ᴴ = b j))

/-- Definitional unfolding of `MatrixStrictPartialIso`. -/
theorem matrixStrictPartialIso_def {l m r : ℕ} (a : Fin r → Matrix (Fin l) (Fin l) ℂ)
    (b : Fin r → Matrix (Fin m) (Fin m) ℂ) : MatrixStrictPartialIso a b =
      ((∀ i j k : Fin r, (a i * a j = a k ↔ b i * b j = b k)) ∧
       (∀ (i j k : Fin r) (y z : ℂ), (y • a i + z • a j = a k ↔ y • b i + z • b j = b k)) ∧
       (∀ i j : Fin r, ((a i)ᴴ = a j ↔ (b i)ᴴ = b j))) := rfl

/-- Logical characterization of `MatrixStrictPartialIso`. -/
theorem matrixStrictPartialIso_iff {l m r : ℕ} (a : Fin r → Matrix (Fin l) (Fin l) ℂ)
    (b : Fin r → Matrix (Fin m) (Fin m) ℂ) :
    MatrixStrictPartialIso a b ↔
      (∀ i j k : Fin r, (a i * a j = a k ↔ b i * b j = b k)) ∧
      (∀ (i j k : Fin r) (y z : ℂ), (y • a i + z • a j = a k ↔ y • b i + z • b j = b k)) ∧
      (∀ i j : Fin r, ((a i)ᴴ = a j ↔ (b i)ᴴ = b j)) := Iff.rfl

/-- Inductive winning strategy for Duplicator in the strict matrix game `Γ_ts(M_l, M_m, n)`. -/
inductive MatrixStrictDuplicatorStrategy (l m : ℕ) :
    ℕ → {r : ℕ} → (Fin r → Matrix (Fin l) (Fin l) ℂ) →
    (Fin r → Matrix (Fin m) (Fin m) ℂ) → Type where
  /-- At round `0`, Duplicator wins iff the chosen tuples satisfy `MatrixStrictPartialIso`. -/
  | zero {r : ℕ} {a : Fin r → Matrix (Fin l) (Fin l) ℂ}
      {b : Fin r → Matrix (Fin m) (Fin m) ℂ} (h : MatrixStrictPartialIso a b) :
      MatrixStrictDuplicatorStrategy l m 0 a b
  /-- At round `k + 1`, Duplicator provides responses `forth` and `back` with continuations. -/
  | succ {k r : ℕ} {a : Fin r → Matrix (Fin l) (Fin l) ℂ}
      {b : Fin r → Matrix (Fin m) (Fin m) ℂ}
      (forth : Matrix (Fin l) (Fin l) ℂ → Matrix (Fin m) (Fin m) ℂ)
      (back : Matrix (Fin m) (Fin m) ℂ → Matrix (Fin l) (Fin l) ℂ)
      (fcont : ∀ x, MatrixStrictDuplicatorStrategy l m k (Fin.snoc a x) (Fin.snoc b (forth x)))
      (bcont : ∀ y, MatrixStrictDuplicatorStrategy l m k (Fin.snoc a (back y)) (Fin.snoc b y)) :
      MatrixStrictDuplicatorStrategy l m (k + 1) a b

/-- Duplicator has an `n`-round winning strategy in the strict matrix game `Γ_ts(M_l, M_m, n)`. -/
@[expose] def MatrixStrictDuplicatorWins (l m n : ℕ) : Prop :=
  Nonempty (MatrixStrictDuplicatorStrategy l m n ![] ![])

/-- Definitional unfolding of `MatrixStrictDuplicatorWins`. -/
theorem matrixStrictDuplicatorWins_def (l m n : ℕ) :
    MatrixStrictDuplicatorWins l m n =
      Nonempty (MatrixStrictDuplicatorStrategy l m n ![] ![]) := rfl

private def strictCopyStrategy (m : ℕ) :
    ∀ (k : ℕ) {r : ℕ} (a : Fin r → Matrix (Fin m) (Fin m) ℂ),
      MatrixStrictDuplicatorStrategy m m k a a
  | 0, _, _ => .zero ⟨fun _ _ _ ↦ Iff.rfl, fun _ _ _ _ _ ↦ Iff.rfl, fun _ _ ↦ Iff.rfl⟩
  | k + 1, _, a =>
    .succ id id (fun x ↦ strictCopyStrategy m k (Fin.snoc a x))
      (fun y ↦ strictCopyStrategy m k (Fin.snoc a y))

/-- Duplicator wins `Γ_ts(M_m, M_m, n)` for every `m` and `n`. -/
theorem MatrixStrictDuplicatorWins.refl (m n : ℕ) : MatrixStrictDuplicatorWins m m n :=
  ⟨strictCopyStrategy m n ![]⟩

private def strictSymmStrategy {l m : ℕ} :
    ∀ {k r : ℕ} {a : Fin r → Matrix (Fin l) (Fin l) ℂ} {b : Fin r → Matrix (Fin m) (Fin m) ℂ},
      MatrixStrictDuplicatorStrategy l m k a b → MatrixStrictDuplicatorStrategy m l k b a
  | 0, _, _, _, .zero ⟨h1, h2, h3⟩ => .zero
      ⟨fun i j k ↦ (h1 i j k).symm, fun i j k y z ↦ (h2 i j k y z).symm, fun i j ↦ (h3 i j).symm⟩
  | _ + 1, _, _, _, .succ forth back fcont bcont =>
    .succ back forth (fun y ↦ strictSymmStrategy (bcont y)) (fun x ↦ strictSymmStrategy (fcont x))

/-- Symmetry of `MatrixStrictDuplicatorWins`. -/
theorem MatrixStrictDuplicatorWins.symm {l m n : ℕ} (h : MatrixStrictDuplicatorWins l m n) :
    MatrixStrictDuplicatorWins m l n := let ⟨s⟩ := h; ⟨strictSymmStrategy s⟩

end StrictGame

/-! ### 2. Approximate Matrix Games `Γ_HS(M_l, M_m, n, ε)` and `Γ_OP(M_l, M_m, n, ε)` -/

section ApproximateMatrixGames

/-- Payoff condition `(P2)` for `Γ_HS` or `Γ_OP` with norm function `ν` and tolerance `ε`:
for all indices `i, j, k` and scalars `y, z` with `max ‖y‖ ‖z‖ ≤ 1`, the norms of `a_i`,
`a_i * a_j - a_k`, `y • a_i + z • a_j - a_k`, and `a_iᴴ - a_j` match those of `b` within `ε`. -/
@[expose] def MatrixNormPayoff (ν : (d : ℕ) → Matrix (Fin d) (Fin d) ℂ → ℝ)
    {l m r : ℕ} (a : Fin r → Matrix (Fin l) (Fin l) ℂ)
    (b : Fin r → Matrix (Fin m) (Fin m) ℂ) (ε : ℝ) : Prop :=
  (∀ i : Fin r, |ν l (a i) - ν m (b i)| ≤ ε) ∧
  (∀ i j k : Fin r, |ν l (a i * a j - a k) - ν m (b i * b j - b k)| ≤ ε) ∧
  (∀ (i j k : Fin r) (y z : ℂ), max ‖y‖ ‖z‖ ≤ 1 →
    |ν l (y • a i + z • a j - a k) - ν m (y • b i + z • b j - b k)| ≤ ε) ∧
  (∀ i j : Fin r, |ν l ((a i)ᴴ - a j) - ν m ((b i)ᴴ - b j)| ≤ ε)

/-- Definitional unfolding of `MatrixNormPayoff`. -/
theorem matrixNormPayoff_def (ν : (d : ℕ) → Matrix (Fin d) (Fin d) ℂ → ℝ)
    {l m r : ℕ} (a : Fin r → Matrix (Fin l) (Fin l) ℂ)
    (b : Fin r → Matrix (Fin m) (Fin m) ℂ) (ε : ℝ) : MatrixNormPayoff ν a b ε =
      ((∀ i : Fin r, |ν l (a i) - ν m (b i)| ≤ ε) ∧
       (∀ i j k : Fin r, |ν l (a i * a j - a k) - ν m (b i * b j - b k)| ≤ ε) ∧
       (∀ (i j k : Fin r) (y z : ℂ), max ‖y‖ ‖z‖ ≤ 1 →
         |ν l (y • a i + z • a j - a k) - ν m (y • b i + z • b j - b k)| ≤ ε) ∧
       (∀ i j : Fin r, |ν l ((a i)ᴴ - a j) - ν m ((b i)ᴴ - b j)| ≤ ε)) := rfl

/-- Logical characterization of `MatrixNormPayoff`. -/
theorem matrixNormPayoff_iff (ν : (d : ℕ) → Matrix (Fin d) (Fin d) ℂ → ℝ)
    {l m r : ℕ} (a : Fin r → Matrix (Fin l) (Fin l) ℂ)
    (b : Fin r → Matrix (Fin m) (Fin m) ℂ) (ε : ℝ) :
    MatrixNormPayoff ν a b ε ↔
      (∀ i : Fin r, |ν l (a i) - ν m (b i)| ≤ ε) ∧
      (∀ i j k : Fin r, |ν l (a i * a j - a k) - ν m (b i * b j - b k)| ≤ ε) ∧
      (∀ (i j k : Fin r) (y z : ℂ), max ‖y‖ ‖z‖ ≤ 1 →
        |ν l (y • a i + z • a j - a k) - ν m (y • b i + z • b j - b k)| ≤ ε) ∧
      (∀ i j : Fin r, |ν l ((a i)ᴴ - a j) - ν m ((b i)ᴴ - b j)| ≤ ε) := Iff.rfl

/-- Inductive winning strategy for Duplicator in `Γ_ν(M_l, M_m, n, ε)`, enforcing `(P1)`
(`opNorm ≤ 1`) at every move and `(P2)` (`MatrixNormPayoff`) at round `0`. -/
inductive MatrixNormDuplicatorStrategy (ν : (d : ℕ) → Matrix (Fin d) (Fin d) ℂ → ℝ)
    (l m : ℕ) (ε : ℝ) :
    ℕ → {r : ℕ} → (Fin r → Matrix (Fin l) (Fin l) ℂ) →
    (Fin r → Matrix (Fin m) (Fin m) ℂ) → Type where
  /-- At round `0`, Duplicator wins iff `(P2)` holds. -/
  | zero {r : ℕ} {a : Fin r → Matrix (Fin l) (Fin l) ℂ}
      {b : Fin r → Matrix (Fin m) (Fin m) ℂ} (h : MatrixNormPayoff ν a b ε) :
      MatrixNormDuplicatorStrategy ν l m ε 0 a b
  /-- At round `k + 1`, Duplicator maps operator-unit-ball moves into the operator unit ball. -/
  | succ {k r : ℕ} {a : Fin r → Matrix (Fin l) (Fin l) ℂ}
      {b : Fin r → Matrix (Fin m) (Fin m) ℂ}
      (forth : Matrix (Fin l) (Fin l) ℂ → Matrix (Fin m) (Fin m) ℂ)
      (back : Matrix (Fin m) (Fin m) ℂ → Matrix (Fin l) (Fin l) ℂ)
      (hforth : ∀ x, opNorm x ≤ 1 → opNorm (forth x) ≤ 1)
      (hback : ∀ y, opNorm y ≤ 1 → opNorm (back y) ≤ 1)
      (fcont : ∀ x, opNorm x ≤ 1 →
        MatrixNormDuplicatorStrategy ν l m ε k (Fin.snoc a x) (Fin.snoc b (forth x)))
      (bcont : ∀ y, opNorm y ≤ 1 →
        MatrixNormDuplicatorStrategy ν l m ε k (Fin.snoc a (back y)) (Fin.snoc b y)) :
      MatrixNormDuplicatorStrategy ν l m ε (k + 1) a b

/-- Inductive winning strategy for Challenger in `Γ_ν(M_l, M_m, n, ε)`, enforcing `(P1)`
(`opNorm ≤ 1`) on every move and falsifying `(P2)` at round `0`. -/
inductive MatrixNormChallengerStrategy (ν : (d : ℕ) → Matrix (Fin d) (Fin d) ℂ → ℝ)
    (l m : ℕ) (ε : ℝ) :
    ℕ → {r : ℕ} → (Fin r → Matrix (Fin l) (Fin l) ℂ) →
    (Fin r → Matrix (Fin m) (Fin m) ℂ) → Type where
  /-- At round `0`, Challenger wins iff `(P2)` fails. -/
  | zero {r : ℕ} {a : Fin r → Matrix (Fin l) (Fin l) ℂ}
      {b : Fin r → Matrix (Fin m) (Fin m) ℂ} (h : ¬ MatrixNormPayoff ν a b ε) :
      MatrixNormChallengerStrategy ν l m ε 0 a b
  /-- Challenger plays `x ∈ M_l(ℂ)` with `opNorm x ≤ 1` and wins against every valid reply. -/
  | left {k r : ℕ} {a : Fin r → Matrix (Fin l) (Fin l) ℂ}
      {b : Fin r → Matrix (Fin m) (Fin m) ℂ}
      (x : Matrix (Fin l) (Fin l) ℂ) (hx : opNorm x ≤ 1)
      (cont : ∀ y : Matrix (Fin m) (Fin m) ℂ, opNorm y ≤ 1 →
        MatrixNormChallengerStrategy ν l m ε k (Fin.snoc a x) (Fin.snoc b y)) :
      MatrixNormChallengerStrategy ν l m ε (k + 1) a b
  /-- Challenger plays `y ∈ M_m(ℂ)` with `opNorm y ≤ 1` and wins against every valid reply. -/
  | right {k r : ℕ} {a : Fin r → Matrix (Fin l) (Fin l) ℂ}
      {b : Fin r → Matrix (Fin m) (Fin m) ℂ}
      (y : Matrix (Fin m) (Fin m) ℂ) (hy : opNorm y ≤ 1)
      (cont : ∀ x : Matrix (Fin l) (Fin l) ℂ, opNorm x ≤ 1 →
        MatrixNormChallengerStrategy ν l m ε k (Fin.snoc a x) (Fin.snoc b y)) :
      MatrixNormChallengerStrategy ν l m ε (k + 1) a b

/-- Duplicator strategy in the Hilbert--Schmidt matrix game `Γ_HS(M_l, M_m, n, ε)`. -/
abbrev MatrixHSDuplicatorStrategy (l m : ℕ) (ε : ℝ) :
    ℕ → {r : ℕ} → (Fin r → Matrix (Fin l) (Fin l) ℂ) → (Fin r → Matrix (Fin m) (Fin m) ℂ) → Type :=
  MatrixNormDuplicatorStrategy (fun _ ↦ hsNorm) l m ε

/-- Challenger strategy in the Hilbert--Schmidt matrix game `Γ_HS(M_l, M_m, n, ε)`. -/
abbrev MatrixHSChallengerStrategy (l m : ℕ) (ε : ℝ) :
    ℕ → {r : ℕ} → (Fin r → Matrix (Fin l) (Fin l) ℂ) → (Fin r → Matrix (Fin m) (Fin m) ℂ) → Type :=
  MatrixNormChallengerStrategy (fun _ ↦ hsNorm) l m ε

/-- Duplicator wins the `n`-round game `Γ_HS(M_l, M_m, n, ε)`. -/
@[expose] def MatrixHSDuplicatorWins (l m n : ℕ) (ε : ℝ) : Prop :=
  Nonempty (MatrixHSDuplicatorStrategy l m ε n ![] ![])

/-- Definitional unfolding of `MatrixHSDuplicatorWins`. -/
theorem matrixHSDuplicatorWins_def (l m n : ℕ) (ε : ℝ) :
    MatrixHSDuplicatorWins l m n ε = Nonempty (MatrixHSDuplicatorStrategy l m ε n ![] ![]) := rfl

/-- Challenger wins the `n`-round game `Γ_HS(M_l, M_m, n, ε)`. -/
@[expose] def MatrixHSChallengerWins (l m n : ℕ) (ε : ℝ) : Prop :=
  Nonempty (MatrixHSChallengerStrategy l m ε n ![] ![])

/-- Definitional unfolding of `MatrixHSChallengerWins`. -/
theorem matrixHSChallengerWins_def (l m n : ℕ) (ε : ℝ) :
    MatrixHSChallengerWins l m n ε = Nonempty (MatrixHSChallengerStrategy l m ε n ![] ![]) := rfl

/-- Duplicator strategy in the operator-norm matrix game `Γ_OP(M_l, M_m, n, ε)`. -/
abbrev MatrixOPDuplicatorStrategy (l m : ℕ) (ε : ℝ) :
    ℕ → {r : ℕ} → (Fin r → Matrix (Fin l) (Fin l) ℂ) → (Fin r → Matrix (Fin m) (Fin m) ℂ) → Type :=
  MatrixNormDuplicatorStrategy (fun _ ↦ opNorm) l m ε

/-- Challenger strategy in the operator-norm matrix game `Γ_OP(M_l, M_m, n, ε)`. -/
abbrev MatrixOPChallengerStrategy (l m : ℕ) (ε : ℝ) :
    ℕ → {r : ℕ} → (Fin r → Matrix (Fin l) (Fin l) ℂ) → (Fin r → Matrix (Fin m) (Fin m) ℂ) → Type :=
  MatrixNormChallengerStrategy (fun _ ↦ opNorm) l m ε

/-- Duplicator wins the `n`-round game `Γ_OP(M_l, M_m, n, ε)`. -/
@[expose] def MatrixOPDuplicatorWins (l m n : ℕ) (ε : ℝ) : Prop :=
  Nonempty (MatrixOPDuplicatorStrategy l m ε n ![] ![])

/-- Definitional unfolding of `MatrixOPDuplicatorWins`. -/
theorem matrixOPDuplicatorWins_def (l m n : ℕ) (ε : ℝ) :
    MatrixOPDuplicatorWins l m n ε = Nonempty (MatrixOPDuplicatorStrategy l m ε n ![] ![]) := rfl

/-- Challenger wins the `n`-round game `Γ_OP(M_l, M_m, n, ε)`. -/
@[expose] def MatrixOPChallengerWins (l m n : ℕ) (ε : ℝ) : Prop :=
  Nonempty (MatrixOPChallengerStrategy l m ε n ![] ![])

/-- Definitional unfolding of `MatrixOPChallengerWins`. -/
theorem matrixOPChallengerWins_def (l m n : ℕ) (ε : ℝ) :
    MatrixOPChallengerWins l m n ε = Nonempty (MatrixOPChallengerStrategy l m ε n ![] ![]) := rfl

private theorem pitMatrixNormStrategies
    {ν : (d : ℕ) → Matrix (Fin d) (Fin d) ℂ → ℝ} {l m : ℕ} {ε : ℝ}
    {k r : ℕ} {a : Fin r → Matrix (Fin l) (Fin l) ℂ}
    {b : Fin r → Matrix (Fin m) (Fin m) ℂ}
    (ds : MatrixNormDuplicatorStrategy ν l m ε k a b)
    (cs : MatrixNormChallengerStrategy ν l m ε k a b) : False :=
  match k, r, a, b, ds, cs with
  | 0, _, _, _, .zero h, .zero hn => hn h
  | _ + 1, _, _, _, .succ forth _ hforth _ fcont _, .left x hx cont =>
    pitMatrixNormStrategies (fcont x hx) (cont (forth x) (hforth x hx))
  | _ + 1, _, _, _, .succ _ back _ hback _ bcont, .right y hy cont =>
    pitMatrixNormStrategies (bcont y hy) (cont (back y) (hback y hy))

/-- Duplicator and Challenger cannot both win `Γ_HS(M_l, M_m, n, ε)`. -/
theorem not_matrixHSDuplicatorWins_and_challengerWins (l m n : ℕ) (ε : ℝ) :
    ¬ (MatrixHSDuplicatorWins l m n ε ∧ MatrixHSChallengerWins l m n ε) := by
  rintro ⟨⟨ds⟩, ⟨cs⟩⟩; exact pitMatrixNormStrategies ds cs

/-- Duplicator and Challenger cannot both win `Γ_OP(M_l, M_m, n, ε)`. -/
theorem not_matrixOPDuplicatorWins_and_challengerWins (l m n : ℕ) (ε : ℝ) :
    ¬ (MatrixOPDuplicatorWins l m n ε ∧ MatrixOPChallengerWins l m n ε) := by
  rintro ⟨⟨ds⟩, ⟨cs⟩⟩; exact pitMatrixNormStrategies ds cs

end ApproximateMatrixGames

/-! ### 3. Theorem 2.2 (`T.evenodd`), Continuous Sentence `ψ`, and `k`-Divisibility -/

section EvenOddObstruction

section OpNormCalculus
open scoped Matrix.Norms.L2Operator
variable {m : ℕ}
private lemma opNorm_nonneg_aux (A : Matrix (Fin m) (Fin m) ℂ) : 0 ≤ opNorm A := norm_nonneg A
private lemma opNorm_neg_aux (A : Matrix (Fin m) (Fin m) ℂ) : opNorm (-A) = opNorm A := norm_neg A
private lemma opNorm_add_le_aux (A B : Matrix (Fin m) (Fin m) ℂ) :
    opNorm (A + B) ≤ opNorm A + opNorm B := norm_add_le A B
private lemma opNorm_sub_le_aux (A B : Matrix (Fin m) (Fin m) ℂ) :
    opNorm (A - B) ≤ opNorm A + opNorm B := by
  rw [sub_eq_add_neg]; exact (opNorm_add_le_aux A (-B)).trans_eq (by rw [opNorm_neg_aux])
private lemma opNorm_mul_le_aux (A B : Matrix (Fin m) (Fin m) ℂ) :
    opNorm (A * B) ≤ opNorm A * opNorm B := Matrix.l2_opNorm_mul A B
private lemma opNorm_conjTranspose_aux (A : Matrix (Fin m) (Fin m) ℂ) :
    opNorm Aᴴ = opNorm A := Matrix.l2_opNorm_conjTranspose A
private lemma opNorm_conjTranspose_mul_self_aux (A : Matrix (Fin m) (Fin m) ℂ) :
    opNorm (Aᴴ * A) = opNorm A * opNorm A := Matrix.l2_opNorm_conjTranspose_mul_self A
private lemma opNorm_zero_aux : opNorm (0 : Matrix (Fin m) (Fin m) ℂ) = 0 := norm_zero
private lemma opNorm_diagonal_aux (v : Fin m → ℂ) :
    opNorm (Matrix.diagonal v) = ‖v‖ := Matrix.l2_opNorm_diagonal v
private lemma opNorm_mulVec_le_aux (A : Matrix (Fin m) (Fin m) ℂ) (x : EuclideanSpace ℂ (Fin m)) :
    ‖A.toEuclideanLin x‖ ≤ opNorm A * ‖x‖ := Matrix.l2_opNorm_mulVec A x

private lemma opNorm_le_one_of_isStarProjection_conjTranspose_mul_self {m : ℕ}
    {v : Matrix (Fin m) (Fin m) ℂ} (hv : IsStarProjection (vᴴ * v)) : opNorm v ≤ 1 := by
  have hsq : opNorm (vᴴ * v) * opNorm (vᴴ * v) = opNorm (vᴴ * v) := by
    rw [← opNorm_conjTranspose_mul_self_aux]; simp [hv.isIdempotentElem.eq]
  have hp_le : opNorm (vᴴ * v) ≤ 1 := by nlinarith [opNorm_nonneg_aux (vᴴ * v)]
  rw [opNorm_conjTranspose_mul_self_aux] at hp_le; nlinarith [opNorm_nonneg_aux v]
end OpNormCalculus

private lemma forall_fin_snoc {n : ℕ} {α : Type*} (P : α → Prop) (v : Fin n → α) (x : α)
    (hv : ∀ i, P (v i)) (hx : P x) :
    ∀ i : Fin (n + 1), P (Fin.snoc (α := fun _ ↦ α) v x i) :=
  Fin.lastCases (by simpa using hx) (fun i ↦ by simpa using hv i)

private lemma forall_fin_snoc2 {n : ℕ} {α β : Type*} (P : α → β → Prop)
    (v : Fin n → α) (w : Fin n → β) (x : α) (y : β)
    (hvw : ∀ i, P (v i) (w i)) (hxy : P x y) :
    ∀ i : Fin (n + 1), P (Fin.snoc (α := fun _ ↦ α) v x i) (Fin.snoc (α := fun _ ↦ β) w y i) :=
  Fin.lastCases (by simpa using hxy) (fun i ↦ by simpa using hvw i)

private def snocEquiv {r r' : ℕ} (e : Fin r ≃ Fin r') : Fin (r + 1) ≃ Fin (r' + 1) where
  toFun := Fin.lastCases (Fin.last r') fun i ↦ (e i).castSucc
  invFun := Fin.lastCases (Fin.last r) fun j ↦ (e.symm j).castSucc
  left_inv := Fin.lastCases (by simp) (fun i ↦ by simp)
  right_inv := Fin.lastCases (by simp) (fun j ↦ by simp)

private lemma snoc_comp_snocEquiv {r r' : ℕ} {α : Type*} (e : Fin r ≃ Fin r')
    (f : Fin r' → α) (x : α) : (Fin.snoc f x) ∘ snocEquiv e = Fin.snoc (f ∘ e) x := by
  ext i; refine Fin.lastCases ?_ (fun i ↦ ?_) i <;> simp [snocEquiv]

private def reindexChallengerStrategy
    {ν : (d : ℕ) → Matrix (Fin d) (Fin d) ℂ → ℝ} {l m : ℕ} {ε : ℝ} :
    ∀ {k r r' : ℕ} (e : Fin r ≃ Fin r')
      {a' : Fin r' → Matrix (Fin l) (Fin l) ℂ} {b' : Fin r' → Matrix (Fin m) (Fin m) ℂ},
      MatrixNormChallengerStrategy ν l m ε k (a' ∘ e) (b' ∘ e) →
        MatrixNormChallengerStrategy ν l m ε k a' b'
  | 0, _, _, e, _, _, .zero h =>
    .zero fun hpay ↦ h ⟨fun i ↦ hpay.1 (e i), fun i j k ↦ hpay.2.1 (e i) (e j) (e k),
      fun i j k y z hyz ↦ hpay.2.2.1 (e i) (e j) (e k) y z hyz, fun i j ↦ hpay.2.2.2 (e i) (e j)⟩
  | _ + 1, _, _, e, a', b', .left x hx cont =>
    .left x hx fun y hy ↦ reindexChallengerStrategy (snocEquiv e)
      (by rw [snoc_comp_snocEquiv, snoc_comp_snocEquiv]; exact cont y hy)
  | _ + 1, _, _, e, a', b', .right y hy cont =>
    .right y hy fun x hx ↦ reindexChallengerStrategy (snocEquiv e)
      (by rw [snoc_comp_snocEquiv, snoc_comp_snocEquiv]; exact cont x hx)

private def playRightList (ν : (d : ℕ) → Matrix (Fin d) (Fin d) ℂ → ℝ)
    {l m k_rem : ℕ} {ε : ℝ} :
    ∀ (xs : List (Matrix (Fin m) (Fin m) ℂ)), (∀ x ∈ xs, opNorm x ≤ 1) →
      ∀ {r : ℕ} (a : Fin r → Matrix (Fin l) (Fin l) ℂ)
        (b : Fin r → Matrix (Fin m) (Fin m) ℂ),
      (∀ i, opNorm (a i) ≤ 1) → (∀ i, opNorm (b i) ≤ 1) →
      (∀ (a' : Fin (r + xs.length) → Matrix (Fin l) (Fin l) ℂ)
         (b' : Fin (r + xs.length) → Matrix (Fin m) (Fin m) ℂ),
        (∀ i, opNorm (a' i) ≤ 1) → (∀ i, opNorm (b' i) ≤ 1) →
        (∀ i : Fin r, a' (Fin.castAdd xs.length i) = a i ∧
          b' (Fin.castAdd xs.length i) = b i) →
        (∀ idx : Fin xs.length, b' (Fin.natAdd r idx) = xs[idx.1]) →
        MatrixNormChallengerStrategy ν l m ε k_rem a' b') →
      MatrixNormChallengerStrategy ν l m ε (k_rem + xs.length) a b
  | [], _, _, a, b, ha, hb, hleaf =>
    hleaf a b ha hb (fun _ ↦ ⟨rfl, rfl⟩) (fun idx ↦ Fin.elim0 idx)
  | x :: xs, hxs, r, a, b, ha, hb, hleaf =>
    MatrixNormChallengerStrategy.right x (hxs x (List.mem_cons_self ..)) fun u hu ↦
      playRightList ν xs (fun z hz ↦ hxs z (List.mem_cons_of_mem x hz))
        (Fin.snoc a u) (Fin.snoc b x)
        (forall_fin_snoc (fun z ↦ opNorm z ≤ 1) a u ha hu)
        (forall_fin_snoc (fun z ↦ opNorm z ≤ 1) b x hb (hxs x (List.mem_cons_self ..)))
        fun a' b' ha' hb' hpref htail ↦ by
          let e : Fin (r + (x :: xs).length) ≃ Fin ((r + 1) + xs.length) :=
            finCongr (by simp only [List.length_cons]; omega)
          refine reindexChallengerStrategy e (hleaf (a' ∘ e) (b' ∘ e)
            (fun i ↦ ha' (e i)) (fun i ↦ hb' (e i)) (fun i ↦ ?_) (fun idx ↦ ?_))
          · have h1 := hpref (Fin.castSucc i)
            have he : e (Fin.castAdd (x :: xs).length i) =
                Fin.castAdd xs.length (Fin.castSucc i) := Fin.ext rfl
            rw [Fin.snoc_castSucc, Fin.snoc_castSucc] at h1
            rw [Function.comp_apply, Function.comp_apply, he]; exact h1
          · rcases idx with ⟨_ | k, hk⟩
            · have h1 := hpref (Fin.last r)
              have he : e (Fin.natAdd r ⟨0, hk⟩) = Fin.castAdd xs.length (Fin.last r) := Fin.ext rfl
              rw [Function.comp_apply, he]; simp only [Fin.snoc_last] at h1; exact h1.2
            · have h1 := htail ⟨k, Nat.lt_of_succ_lt_succ hk⟩
              have he : e (Fin.natAdd r ⟨k + 1, hk⟩) =
                  Fin.natAdd (r + 1) ⟨k, Nat.lt_of_succ_lt_succ hk⟩ := Fin.ext (by dsimp [e]; omega)
              rw [Function.comp_apply, he]; exact h1
/-- **Theorem 2.2**: for all sufficiently small `ε > 0`, all even `m ≥ 2`,
and all odd `l ≥ 1`, Challenger wins the 6-round operator-norm matrix game
`Γ_OP(M_l, M_m, 6, ε)`. -/
theorem challengerWins_matrixOP_even_odd :
    ∃ ε₀ > 0, ∀ {ε : ℝ}, 0 < ε → ε ≤ ε₀ →
      ∀ {m l : ℕ}, 2 ≤ m → Even m → 1 ≤ l → Odd l →
        MatrixOPChallengerWins l m 6 ε := by
  have hsq5_gt : (2 : ℝ) < Real.sqrt 5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  refine ⟨(Real.sqrt 5 - 2) / 9, by linarith, fun {ε} hε0 hε {m l} hm2 heven hl1 hodd ↦ ?_⟩
  obtain ⟨v, hv_proj, hv_sum⟩ := (exists_partialIsometry_sum_eq_one_iff m).mpr heven
  have hv_op : opNorm v ≤ 1 := opNorm_le_one_of_isStarProjection_conjTranspose_mul_self hv_proj
  have hvH_op : opNorm vᴴ ≤ 1 := by rwa [opNorm_conjTranspose_aux]
  have hvv1_op : opNorm (vᴴ * v) ≤ 1 :=
    (opNorm_mul_le_aux vᴴ v).trans (by nlinarith [opNorm_nonneg_aux v])
  have hvv2_op : opNorm (v * vᴴ) ≤ 1 :=
    (opNorm_mul_le_aux v vᴴ).trans (by nlinarith [opNorm_nonneg_aux v])
  have h1m_op : opNorm (1 : Matrix (Fin m) (Fin m) ℂ) ≤ 1 := by rw [opNorm_one (by omega)]
  have h1l_op : opNorm (1 : Matrix (Fin l) (Fin l) ℂ) ≤ 1 := by rw [opNorm_one (by omega)]
  let xs : List (Matrix (Fin m) (Fin m) ℂ) := [v, vᴴ, vᴴ * v, v * vᴴ, vᴴ * v + v * vᴴ]
  have hxs : ∀ x ∈ xs, opNorm x ≤ 1 := by
    intro x hx; simp only [xs, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact hv_op
    · exact hvH_op
    · exact hvv1_op
    · exact hvv2_op
    · rwa [hv_sum]
  refine ⟨playRightList (fun _ ↦ opNorm) (k_rem := 1) xs hxs
    (![] : Fin 0 → Matrix (Fin l) (Fin l) ℂ) (![] : Fin 0 → Matrix (Fin m) (Fin m) ℂ)
    (fun i ↦ Fin.elim0 i) (fun i ↦ Fin.elim0 i) fun a5 b5 ha5 hb5 _ htail ↦
    MatrixNormChallengerStrategy.left (1 : Matrix (Fin l) (Fin l) ℂ) h1l_op fun y hy ↦
      MatrixNormChallengerStrategy.zero fun hpay ↦ ?_⟩
  let a : Fin 6 → Matrix (Fin l) (Fin l) ℂ := Fin.snoc a5 (1 : Matrix (Fin l) (Fin l) ℂ)
  let b : Fin 6 → Matrix (Fin m) (Fin m) ℂ := Fin.snoc b5 y
  have ha_op : ∀ i : Fin 6, opNorm (a i) ≤ 1 :=
    forall_fin_snoc (fun z ↦ opNorm z ≤ 1) a5 (1 : Matrix (Fin l) (Fin l) ℂ) ha5 h1l_op
  have hb_idx : ∀ (i : Fin 5), b i.castSucc = xs[i.1] := fun i ↦
    ((@Fin.snoc_castSucc 5 (fun _ ↦ Matrix (Fin m) (Fin m) ℂ) y b5 i).trans
      (congrArg b5 (Fin.ext (by simp)))).trans (htail i)
  have hb0 : b 0 = v := hb_idx ⟨0, by decide⟩
  have hb1 : b 1 = vᴴ := hb_idx ⟨1, by decide⟩
  have hb2 : b 2 = vᴴ * v := hb_idx ⟨2, by decide⟩
  have hb3 : b 3 = v * vᴴ := hb_idx ⟨3, by decide⟩
  have hb4 : b 4 = vᴴ * v + v * vᴴ := hb_idx ⟨4, by decide⟩
  have ha5_eq : a 5 = 1 := Fin.snoc_last _ _
  have h01 : opNorm ((a 0)ᴴ - a 1) ≤ ε := by
    have h := hpay.2.2.2 0 1
    change |opNorm ((a 0)ᴴ - a 1) - opNorm ((b 0)ᴴ - b 1)| ≤ ε at h
    rw [hb0, hb1, sub_self, opNorm_zero_aux, sub_zero, abs_of_nonneg (opNorm_nonneg_aux _)] at h
    exact h
  have h102 : opNorm (a 1 * a 0 - a 2) ≤ ε := by
    have h := hpay.2.1 1 0 2
    change |opNorm (a 1 * a 0 - a 2) - opNorm (b 1 * b 0 - b 2)| ≤ ε at h
    rw [hb1, hb0, hb2, sub_self, opNorm_zero_aux, sub_zero,
      abs_of_nonneg (opNorm_nonneg_aux _)] at h; exact h
  have h013 : opNorm (a 0 * a 1 - a 3) ≤ ε := by
    have h := hpay.2.1 0 1 3
    change |opNorm (a 0 * a 1 - a 3) - opNorm (b 0 * b 1 - b 3)| ≤ ε at h
    rw [hb0, hb1, hb3, sub_self, opNorm_zero_aux, sub_zero,
      abs_of_nonneg (opNorm_nonneg_aux _)] at h; exact h
  have h222 : opNorm (a 2 * a 2 - a 2) ≤ ε := by
    have h := hpay.2.1 2 2 2
    change |opNorm (a 2 * a 2 - a 2) - opNorm (b 2 * b 2 - b 2)| ≤ ε at h
    have hid : (vᴴ * v) * (vᴴ * v) - vᴴ * v = 0 := sub_eq_zero.mpr hv_proj.isIdempotentElem.eq
    rw [hb2, hid, opNorm_zero_aux, sub_zero, abs_of_nonneg (opNorm_nonneg_aux _)] at h
    exact h
  have h234 : opNorm (a 2 + a 3 - a 4) ≤ ε := by
    have h := hpay.2.2.1 2 3 4 1 1 (by simp)
    change |opNorm ((1 : ℂ) • a 2 + (1 : ℂ) • a 3 - a 4) -
      opNorm ((1 : ℂ) • b 2 + (1 : ℂ) • b 3 - b 4)| ≤ ε at h
    rw [one_smul, one_smul, one_smul, one_smul, hb2, hb3, hb4, sub_self, opNorm_zero_aux,
      sub_zero, abs_of_nonneg (opNorm_nonneg_aux _)] at h
    exact h
  have h544 : opNorm (b 5 - 1) ≤ ε := by
    have h := hpay.2.1 5 4 4
    change |opNorm (a 5 * a 4 - a 4) - opNorm (b 5 * b 4 - b 4)| ≤ ε at h
    rw [ha5_eq, one_mul, sub_self, opNorm_zero_aux, zero_sub, abs_neg,
      abs_of_nonneg (opNorm_nonneg_aux _), hb4, hv_sum, mul_one] at h
    exact h
  have h45 : opNorm (a 4 - 1) ≤ 2 * ε := by
    have h := hpay.2.2.1 4 4 5 1 0 (by simp)
    change |opNorm ((1 : ℂ) • a 4 + (0 : ℂ) • a 4 - a 5) -
      opNorm ((1 : ℂ) • b 4 + (0 : ℂ) • b 4 - b 5)| ≤ ε at h
    rw [one_smul, zero_smul, add_zero, one_smul, zero_smul, add_zero, ha5_eq, hb4, hv_sum] at h
    have h1 : opNorm (1 - b 5) ≤ ε := by rwa [← opNorm_neg_aux, neg_sub]
    have h2 := (abs_le.mp h).2
    linarith only [h1, h2]
  have hX_a2 : opNorm ((a 0)ᴴ * a 0 - a 2) ≤ 2 * ε := by
    have hsp : (a 0)ᴴ * a 0 - a 2 = ((a 0)ᴴ - a 1) * a 0 + (a 1 * a 0 - a 2) := by
      rw [Matrix.sub_mul]; abel
    have htri : opNorm ((a 0)ᴴ * a 0 - a 2) ≤
        opNorm ((a 0)ᴴ - a 1) * opNorm (a 0) + opNorm (a 1 * a 0 - a 2) := by
      rw [hsp]; exact (opNorm_add_le_aux _ _).trans (add_le_add (opNorm_mul_le_aux _ _) le_rfl)
    have hm : opNorm ((a 0)ᴴ - a 1) * opNorm (a 0) ≤ ε * 1 :=
      mul_le_mul h01 (ha_op 0) (opNorm_nonneg_aux _) (le_of_lt hε0)
    linarith only [htri, hm, h102]
  have hY_a3 : opNorm (a 0 * (a 0)ᴴ - a 3) ≤ 2 * ε := by
    have hsp : a 0 * (a 0)ᴴ - a 3 = a 0 * ((a 0)ᴴ - a 1) + (a 0 * a 1 - a 3) := by
      rw [Matrix.mul_sub]; abel
    have htri : opNorm (a 0 * (a 0)ᴴ - a 3) ≤
        opNorm (a 0) * opNorm ((a 0)ᴴ - a 1) + opNorm (a 0 * a 1 - a 3) := by
      rw [hsp]; exact (opNorm_add_le_aux _ _).trans (add_le_add (opNorm_mul_le_aux _ _) le_rfl)
    have hm : opNorm (a 0) * opNorm ((a 0)ᴴ - a 1) ≤ 1 * ε :=
      mul_le_mul (ha_op 0) h01 (opNorm_nonneg_aux _) zero_le_one
    linarith only [htri, hm, h013]
  have hidem_err : opNorm ((a 0)ᴴ * a 0 - ((a 0)ᴴ * a 0) ^ 2) < 8 * ε := by
    obtain ⟨X, hXdef⟩ : ∃ M, M = (a 0)ᴴ * a 0 := ⟨_, rfl⟩
    obtain ⟨Y, hYdef⟩ : ∃ M, M = a 2 := ⟨_, rfl⟩
    have hX_op : opNorm X ≤ 1 := by
      rw [hXdef, opNorm_conjTranspose_mul_self_aux]
      simpa using mul_le_mul (ha_op 0) (ha_op 0) (opNorm_nonneg_aux _) zero_le_one
    have hsp : X - X ^ 2 = (X - Y) + (Y - Y * Y) + (Y - X) * Y + X * (Y - X) := by
      rw [sq, Matrix.sub_mul, Matrix.mul_sub]; abel
    have hXY : opNorm (X - Y) ≤ 2 * ε := by rw [hXdef, hYdef]; exact hX_a2
    have hYX : opNorm (Y - X) ≤ 2 * ε := by rwa [← opNorm_neg_aux, neg_sub]
    have htri : opNorm (X - X ^ 2) ≤ opNorm (X - Y) + opNorm (Y - Y * Y) +
        opNorm (Y - X) * opNorm Y + opNorm X * opNorm (Y - X) := by
      rw [hsp]; exact (opNorm_add_le_aux _ _).trans (add_le_add
        ((opNorm_add_le_aux _ _).trans
          (add_le_add (opNorm_add_le_aux _ _) (opNorm_mul_le_aux _ _)))
        (opNorm_mul_le_aux _ _))
    have hY2 : opNorm (Y - Y * Y) ≤ ε := by rw [← opNorm_neg_aux, neg_sub, hYdef]; exact h222
    have hY_op : opNorm Y ≤ 1 := by rw [hYdef]; exact ha_op 2
    have hm1 : opNorm (Y - X) * opNorm Y ≤ (2 * ε) * 1 :=
      mul_le_mul hYX hY_op (opNorm_nonneg_aux _) (by linarith only [hε0])
    have hm2 : opNorm X * opNorm (Y - X) ≤ 1 * (2 * ε) :=
      mul_le_mul hX_op hYX (opNorm_nonneg_aux _) zero_le_one
    rw [← hXdef]; linarith only [htri, hXY, hY2, hm1, hm2, hε0]
  have hsum_err : opNorm ((a 0)ᴴ * a 0 + a 0 * (a 0)ᴴ - 1) < 8 * ε := by
    have hsp : (a 0)ᴴ * a 0 + a 0 * (a 0)ᴴ - 1 =
        ((a 0)ᴴ * a 0 - a 2) + (a 0 * (a 0)ᴴ - a 3) + (a 2 + a 3 - a 4) + (a 4 - 1) := by abel
    have htri : opNorm ((a 0)ᴴ * a 0 + a 0 * (a 0)ᴴ - 1) ≤
        opNorm ((a 0)ᴴ * a 0 - a 2) + opNorm (a 0 * (a 0)ᴴ - a 3) +
        opNorm (a 2 + a 3 - a 4) + opNorm (a 4 - 1) := by
      rw [hsp]; exact (opNorm_add_le_aux _ _).trans (add_le_add
        ((opNorm_add_le_aux _ _).trans (add_le_add (opNorm_add_le_aux _ _) le_rfl)) le_rfl)
    linarith only [htri, hX_a2, hY_a3, h234, h45, hε0]
  exact odd_dim_partialIsometry_obstruction hodd (a 0) (by linarith only [hε0])
    (by linarith only [hε, hsq5_gt]) (ha_op 0) hidem_err hsum_err

/-- Evaluation of the continuous first-order sentence
`ψ = inf_{‖x‖_OP ≤ 1} max(‖x^* x - (x^* x)^2‖_OP, ‖x^* x + x x^* - 1‖_OP)` in `M_n(ℂ)`. -/
@[expose] def psiVal (n : ℕ) : ℝ :=
  sInf ((fun x : Matrix (Fin n) (Fin n) ℂ ↦ max (opNorm (xᴴ * x - (xᴴ * x) ^ 2))
    (opNorm (xᴴ * x + x * xᴴ - 1))) '' {x : Matrix (Fin n) (Fin n) ℂ | opNorm x ≤ 1})

/-- Definitional unfolding of `psiVal`. -/
theorem psiVal_def (n : ℕ) : psiVal n =
    sInf ((fun x : Matrix (Fin n) (Fin n) ℂ ↦ max (opNorm (xᴴ * x - (xᴴ * x) ^ 2))
      (opNorm (xᴴ * x + x * xᴴ - 1))) '' {x : Matrix (Fin n) (Fin n) ℂ | opNorm x ≤ 1}) := rfl

/-- In every even dimension `n ≥ 2`, `psiVal n = 0`. -/
theorem psiVal_eq_zero_of_even {n : ℕ} (_hn : 2 ≤ n) (heven : Even n) : psiVal n = 0 := by
  obtain ⟨v, hv_proj, hv_sum⟩ := (exists_partialIsometry_sum_eq_one_iff n).mpr heven
  have hge0 : 0 ≤ psiVal n := le_csInf (Set.Nonempty.image _ ⟨0, by simp [opNorm_zero_aux]⟩)
    (by rintro _ ⟨x, _, rfl⟩; exact le_max_of_le_left (opNorm_nonneg_aux _))
  have hmem : max (opNorm (vᴴ * v - (vᴴ * v) ^ 2)) (opNorm (vᴴ * v + v * vᴴ - 1)) ∈
      (fun x : Matrix (Fin n) (Fin n) ℂ ↦ max (opNorm (xᴴ * x - (xᴴ * x) ^ 2))
        (opNorm (xᴴ * x + x * xᴴ - 1))) '' {x : Matrix (Fin n) (Fin n) ℂ | opNorm x ≤ 1} :=
    ⟨v, opNorm_le_one_of_isStarProjection_conjTranspose_mul_self hv_proj, rfl⟩
  have hle0 : psiVal n ≤ 0 := by
    refine (csInf_le ⟨0, by rintro _ ⟨x, _, rfl⟩; exact le_max_of_le_left (opNorm_nonneg_aux _)⟩
      hmem).trans_eq ?_
    have h1 : vᴴ * v - (vᴴ * v) ^ 2 = 0 := by
      rw [sq]; exact sub_eq_zero.mpr hv_proj.isIdempotentElem.eq.symm
    have h2 : vᴴ * v + v * vᴴ - 1 = 0 := sub_eq_zero.mpr hv_sum
    simp [h1, h2, opNorm_zero_aux]
  exact le_antisymm hle0 hge0
/-- In every odd dimension `n ≥ 1`, `Real.sqrt 5 - 2 ≤ psiVal n`. -/
theorem psiVal_ge_of_odd {n : ℕ} (_hn : 1 ≤ n) (hodd : Odd n) : Real.sqrt 5 - 2 ≤ psiVal n := by
  have hsq5_gt : (2 : ℝ) < Real.sqrt 5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  refine le_csInf (Set.Nonempty.image _ ⟨0, by simp [opNorm_zero_aux]⟩) ?_
  rintro _ ⟨x, hx, rfl⟩; by_contra hlt; push Not at hlt
  let y := max (opNorm (xᴴ * x - (xᴴ * x) ^ 2)) (opNorm (xᴴ * x + x * xᴴ - 1))
  have hy0 : 0 ≤ y := le_max_of_le_left (opNorm_nonneg_aux _)
  let δ := (y + (Real.sqrt 5 - 2)) / 2
  have hyδ : y < δ := by dsimp [δ]; linarith only [hlt]
  exact odd_dim_partialIsometry_obstruction hodd x
    (by dsimp [δ]; linarith only [hy0, hsq5_gt]) (by dsimp [δ]; linarith only [hlt]) hx
    ((le_max_left _ _).trans_lt hyδ) ((le_max_right _ _).trans_lt hyδ)
/-- The exponent `10^{10}` appearing in `10^{-10^{10}} < ψ(M_n)`. -/
@[irreducible] def psiExponent : ℕ := 10 ^ 10
/-- Definitional value `psiExponent = 10 ^ 10`. -/
theorem psiExponent_eq : psiExponent = 10 ^ 10 := by unfold psiExponent; rfl
/-- Concrete lower bound `((10 : ℝ) ^ psiExponent)⁻¹ < psiVal n` (`10^{-10^{10}} < ψ(M_n)`)
for all odd `n ≥ 1`. -/
theorem ten_pow_neg_ten_pow_ten_lt_psiVal_of_odd {n : ℕ} (hn : 1 ≤ n) (hodd : Odd n) :
    ((10 : ℝ) ^ psiExponent)⁻¹ < psiVal n := by
  have h10 : (10 : ℝ) ≤ (10 : ℝ) ^ psiExponent := by
    rw [psiExponent_eq]
    simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10) (by decide : 1 ≤ 10 ^ 10)
  have hsq5 : (21 : ℝ) / 10 < Real.sqrt 5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hge := psiVal_ge_of_odd hn hodd
  exact (inv_anti₀ (by norm_num) h10).trans_lt (by linarith only [hsq5, hge])
private def blockShiftPartialIsometry {k q : ℕ} (j : Fin (k - 1)) :
    Matrix (Fin (k * q)) (Fin (k * q)) ℂ :=
  Matrix.of fun r c : Fin (k * q) ↦
    if (c : ℕ) < q ∧ (r : ℕ) = (c : ℕ) + (j.1 + 1) * q then 1 else 0
private lemma blockShift_conjTranspose_mul_self {k q : ℕ} (j : Fin (k - 1)) :
    (blockShiftPartialIsometry j)ᴴ * blockShiftPartialIsometry j =
      Matrix.diagonal fun c : Fin (k * q) ↦ if (c : ℕ) < q then (1 : ℂ) else 0 := by
  ext c₁ c₂; rw [Matrix.mul_apply, Matrix.diagonal_apply]; have hj := j.isLt
  by_cases hc : c₁ = c₂
  · subst hc; by_cases hlt : (c₁ : ℕ) < q
    · have hbd : (c₁ : ℕ) + (j.1 + 1) * q < k * q := by
        have hmul : (j.1 + 1) * q ≤ (k - 1) * q := Nat.mul_le_mul_right q (by omega)
        have hsum : (k - 1) * q + q = k * q := by
          cases k with | zero => exact Fin.elim0 j | succ k => simp [Nat.succ_mul]
        omega
      simp only [hlt, ↓reduceIte]
      rw [Finset.sum_eq_single ⟨(c₁ : ℕ) + (j.1 + 1) * q, hbd⟩]
      · simp [blockShiftPartialIsometry, hlt]
      · intro r _ hr; simp [blockShiftPartialIsometry, show (r : ℕ) ≠ (c₁ : ℕ) + (j.1 + 1) * q
          from fun h ↦ hr (Fin.ext h)]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · simp only [hlt, ↓reduceIte]; exact Finset.sum_eq_zero fun _ _ ↦ by
        simp [blockShiftPartialIsometry, hlt]
  · simp only [hc, ↓reduceIte]; refine Finset.sum_eq_zero fun r _ ↦ ?_
    by_cases h1 : (c₁ : ℕ) < q ∧ (r : ℕ) = (c₁ : ℕ) + (j.1 + 1) * q
    · have h2 : ¬ ((c₂ : ℕ) < q ∧ (r : ℕ) = (c₂ : ℕ) + (j.1 + 1) * q) := by
        rintro ⟨_, h2⟩; exact hc (Fin.ext (by omega))
      simp only [Matrix.conjTranspose_apply, blockShiftPartialIsometry, Matrix.of_apply,
        apply_ite star, star_one, star_zero]
      split_ifs; simp_all
    · simp only [Matrix.conjTranspose_apply, blockShiftPartialIsometry, Matrix.of_apply,
        apply_ite star, star_one, star_zero]
      split_ifs <;> simp_all

private lemma blockShift_mul_conjTranspose_self {k q : ℕ} (j : Fin (k - 1)) :
    blockShiftPartialIsometry j * (blockShiftPartialIsometry j)ᴴ =
      Matrix.diagonal fun r : Fin (k * q) ↦
        if (j.1 + 1) * q ≤ (r : ℕ) ∧ (r : ℕ) < (j.1 + 2) * q then (1 : ℂ) else 0 := by
  ext r₁ r₂; rw [Matrix.mul_apply, Matrix.diagonal_apply]
  have hj := j.isLt
  by_cases hr : r₁ = r₂
  · subst hr; by_cases hband : (j.1 + 1) * q ≤ (r₁ : ℕ) ∧ (r₁ : ℕ) < (j.1 + 2) * q
    · have hstep : (j.1 + 2) * q = (j.1 + 1) * q + q := by ring
      have hc_lt : (r₁ : ℕ) - (j.1 + 1) * q < q := by omega
      have hk1 : 1 ≤ k := by omega
      have hq_le : q ≤ k * q := Nat.le_mul_of_pos_left q hk1
      have hc_bd : (r₁ : ℕ) - (j.1 + 1) * q < k * q := lt_of_lt_of_le hc_lt hq_le
      simp only [hband, ↓reduceIte]
      rw [Finset.sum_eq_single ⟨(r₁ : ℕ) - (j.1 + 1) * q, hc_bd⟩]
      · have hcond : ((r₁ : ℕ) - (j.1 + 1) * q) < q ∧
            (r₁ : ℕ) = ((r₁ : ℕ) - (j.1 + 1) * q) + (j.1 + 1) * q := ⟨hc_lt, by omega⟩
        simp only [Matrix.conjTranspose_apply, blockShiftPartialIsometry, Matrix.of_apply,
          ite_eq_left_iff.mpr fun h ↦ (h hcond).elim, star_one, mul_one, and_self, ↓reduceIte]
      · intro c _ hc
        have hne : (r₁ : ℕ) ≠ (c : ℕ) + (j.1 + 1) * q :=
          fun h ↦ hc (Fin.ext (show (c : ℕ) = (r₁ : ℕ) - (j.1 + 1) * q by omega))
        simp [Matrix.conjTranspose_apply, blockShiftPartialIsometry, hne]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · simp only [hband, ↓reduceIte]; refine Finset.sum_eq_zero fun c _ ↦ ?_
      have hstep : (j.1 + 2) * q = (j.1 + 1) * q + q := by ring
      have hnot : ¬ ((c : ℕ) < q ∧ (r₁ : ℕ) = (c : ℕ) + (j.1 + 1) * q) := by
        rintro ⟨_, _⟩; apply hband; omega
      simp [Matrix.conjTranspose_apply, blockShiftPartialIsometry, hnot]
  · simp only [hr, ↓reduceIte]; refine Finset.sum_eq_zero fun c _ ↦ ?_
    by_cases h1 : (c : ℕ) < q ∧ (r₁ : ℕ) = (c : ℕ) + (j.1 + 1) * q
    · have h2 : ¬ ((c : ℕ) < q ∧ (r₂ : ℕ) = (c : ℕ) + (j.1 + 1) * q) := by
        rintro ⟨_, h2⟩; exact hr (Fin.ext (by omega))
      simp only [Matrix.conjTranspose_apply, blockShiftPartialIsometry, Matrix.of_apply,
        apply_ite star, star_one, star_zero]
      split_ifs; simp_all
    · simp only [Matrix.conjTranspose_apply, blockShiftPartialIsometry, Matrix.of_apply,
        apply_ite star, star_one, star_zero]
      split_ifs <;> simp_all

private lemma blockShift_prefix_diag {k q : ℕ} (j : Fin (k - 1)) :
    let j0 : Fin (k - 1) := ⟨0, lt_of_le_of_lt (Nat.zero_le _) j.isLt⟩
    (blockShiftPartialIsometry (k := k) (q := q) j0)ᴴ *
        blockShiftPartialIsometry (k := k) (q := q) j0 +
      ∑ t : Fin (k - 1),
        (if t ≤ j then blockShiftPartialIsometry (k := k) (q := q) t *
          (blockShiftPartialIsometry (k := k) (q := q) t)ᴴ else 0) =
      Matrix.diagonal fun c : Fin (k * q) ↦
        if (c : ℕ) < (j.1 + 2) * q then (1 : ℂ) else 0 := by
  intro j0; ext c₁ c₂
  rw [Matrix.add_apply, Matrix.sum_apply, blockShift_conjTranspose_mul_self,
    Matrix.diagonal_apply, Matrix.diagonal_apply]
  by_cases hc : c₁ = c₂
  · subst hc; simp only [↓reduceIte]
    by_cases h0 : (c₁ : ℕ) < q
    · have hbd : (c₁ : ℕ) < (j.1 + 2) * q :=
        lt_of_lt_of_le h0 (Nat.le_mul_of_pos_left q (by omega))
      simp only [h0, hbd, ↓reduceIte]
      have hz : ∑ t : Fin (k - 1), (if t ≤ j then blockShiftPartialIsometry (k := k) (q := q) t *
          (blockShiftPartialIsometry (k := k) (q := q) t)ᴴ else 0) c₁ c₁ = 0 :=
        Finset.sum_eq_zero fun t _ ↦ by
          split_ifs
          · rw [blockShift_mul_conjTranspose_self, Matrix.diagonal_apply]; simp only [↓reduceIte]
            have : ¬ ((t.1 + 1) * q ≤ (c₁ : ℕ) ∧ (c₁ : ℕ) < (t.1 + 2) * q) := by
              rintro ⟨hge, _⟩
              have : q ≤ (t.1 + 1) * q := Nat.le_mul_of_pos_left q (by omega); omega
            simp [this]
          · simp
      rw [hz, add_zero]
    · simp only [h0, ↓reduceIte, zero_add]
      by_cases hbd : (c₁ : ℕ) < (j.1 + 2) * q
      · simp only [hbd, ↓reduceIte]
        have hq_pos : 0 < q := Nat.pos_of_ne_zero fun hq0 ↦ by
          have hlt := c₁.2; simp [hq0] at hlt
        have hdiv_ge : 1 ≤ (c₁ : ℕ) / q := (Nat.le_div_iff_mul_le hq_pos).mpr (by omega)
        have hdiv_le : (c₁ : ℕ) / q ≤ j.1 + 1 := by
          have hlt := (Nat.div_lt_iff_lt_mul hq_pos).mpr hbd; omega
        let tstar : Fin (k - 1) := ⟨(c₁ : ℕ) / q - 1, by omega⟩
        rw [Finset.sum_eq_single tstar]
        · have htle : tstar ≤ j := by rw [Fin.le_def]; dsimp [tstar]; omega
          simp only [htle, ↓reduceIte]
          rw [blockShift_mul_conjTranspose_self, Matrix.diagonal_apply]; simp only [↓reduceIte]
          have ht1 : tstar.1 + 1 = (c₁ : ℕ) / q := by dsimp [tstar]; omega
          have ht2 : tstar.1 + 2 = (c₁ : ℕ) / q + 1 := by dsimp [tstar]; omega
          have hband : (tstar.1 + 1) * q ≤ (c₁ : ℕ) ∧ (c₁ : ℕ) < (tstar.1 + 2) * q := by
            rw [ht1, ht2]; exact ⟨Nat.div_mul_le_self _ _,
              (Nat.lt_mul_div_succ _ hq_pos).trans_eq (Nat.mul_comm _ _)⟩
          simp [hband]
        · intro t _ htne; split_ifs with htle
          · rw [blockShift_mul_conjTranspose_self, Matrix.diagonal_apply]; simp only [↓reduceIte]
            have hnot : ¬ ((t.1 + 1) * q ≤ (c₁ : ℕ) ∧ (c₁ : ℕ) < (t.1 + 2) * q) := by
              rintro ⟨hge, hlt⟩
              have hd1 : t.1 + 1 ≤ (c₁ : ℕ) / q := (Nat.le_div_iff_mul_le hq_pos).mpr hge
              have hd2 : (c₁ : ℕ) / q < t.1 + 2 := (Nat.div_lt_iff_lt_mul hq_pos).mpr hlt
              exact htne (Fin.ext (by dsimp [tstar]; omega))
            simp [hnot]
          · simp
        · intro h; exact (h (Finset.mem_univ _)).elim
      · simp only [hbd, ↓reduceIte]; exact Finset.sum_eq_zero fun t _ ↦ by
          split_ifs with htle
          · rw [blockShift_mul_conjTranspose_self, Matrix.diagonal_apply]; simp only [↓reduceIte]
            have hnot : ¬ ((t.1 + 1) * q ≤ (c₁ : ℕ) ∧ (c₁ : ℕ) < (t.1 + 2) * q) := by
              rintro ⟨_, hlt⟩
              have hle : (t.1 + 2) * q ≤ (j.1 + 2) * q :=
                Nat.mul_le_mul_right q (by rw [Fin.le_def] at htle; omega)
              omega
            simp [hnot]
          · simp
  · simp only [hc, ↓reduceIte]
    have hz : ∑ t : Fin (k - 1), (if t ≤ j then blockShiftPartialIsometry (k := k) (q := q) t *
        (blockShiftPartialIsometry (k := k) (q := q) t)ᴴ else 0) c₁ c₂ = 0 :=
      Finset.sum_eq_zero fun t _ ↦ by
        split_ifs
        · rw [blockShift_mul_conjTranspose_self, Matrix.diagonal_apply]; simp [hc]
        · simp
    rw [hz, add_zero]
/-- **`k`-Divisibility Generalization of Theorem 2.2** (`games-in-the-matrix.tex` line 373):
for every `k ≥ 2`, there exist `n` and `ε > 0` (independent of `m` and `l`) such that whenever
`m ≥ 2`, `k ∣ m`, and `¬ (k ∣ l)`, Challenger wins `Γ_OP(M_l, M_m, n, ε)`. -/
theorem challengerWins_matrixOP_dvd {k : ℕ} (hk : 2 ≤ k) :
    ∃ (n : ℕ) (ε : ℝ), 0 < ε ∧ ∀ {m l : ℕ}, 2 ≤ m → k ∣ m → ¬ k ∣ l →
      MatrixOPChallengerWins l m n ε := by
  let r := k - 1
  have hr : 1 ≤ r := by omega
  let δ₀ : ℝ := 1 / (16 * (k : ℝ) ^ 4)
  have hδ₀ : 0 < δ₀ := by dsimp [δ₀]; positivity
  let C : ℝ := 8 * ((k : ℝ) + 4)
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨5 * r + 1, δ₀ / C, div_pos hδ₀ hC, fun {m l} hm2 hdvd hndvd ↦ ?_⟩
  obtain ⟨q, rfl⟩ := hdvd
  have hl_pos : 0 < l := Nat.pos_of_ne_zero fun hl0 ↦ hndvd ⟨0, by simp [hl0]⟩
  let j0 : Fin r := ⟨0, hr⟩
  let v : Fin r → Matrix (Fin (k * q)) (Fin (k * q)) ℂ := fun j ↦ blockShiftPartialIsometry j
  have hv_proj : ∀ j : Fin r, IsStarProjection ((v j)ᴴ * v j) := fun j ↦ by
    rw [blockShift_conjTranspose_mul_self]; refine ⟨?_, ?_⟩
    · change Matrix.diagonal _ * Matrix.diagonal _ = Matrix.diagonal _
      rw [Matrix.diagonal_mul_diagonal]; congr 1; ext c; split_ifs <;> simp
    · change (Matrix.diagonal _)ᴴ = Matrix.diagonal _; ext c₁ c₂
      by_cases hc : c₁ = c₂
      · subst hc; simp
      · simp [Matrix.conjTranspose_apply, Matrix.diagonal_apply_ne _ hc,
          Matrix.diagonal_apply_ne _ (Ne.symm hc)]
  have hv_op : ∀ j : Fin r, opNorm (v j) ≤ 1 := fun j ↦
    opNorm_le_one_of_isStarProjection_conjTranspose_mul_self (hv_proj j)
  have h1l_op : opNorm (1 : Matrix (Fin l) (Fin l) ℂ) ≤ 1 := by rw [opNorm_one hl_pos]
  let L : List (Fin r) := List.finRange r
  obtain ⟨psum, hpsum_def⟩ : ∃ f : Fin r → Matrix (Fin (k * q)) (Fin (k * q)) ℂ,
      f = fun j ↦ (v j0)ᴴ * v j0 + ∑ t : Fin r, if t ≤ j then v t * (v t)ᴴ else 0 := ⟨_, rfl⟩
  let xs := (L.map v) ++ (L.map fun j ↦ (v j)ᴴ) ++ (L.map fun j ↦ (v j)ᴴ * v j) ++
    (L.map fun j ↦ v j * (v j)ᴴ) ++ (L.map psum)
  have hxs_len : xs.length = 5 * r := by simp [xs, L]; omega
  have hpsum_op : ∀ j : Fin r, opNorm (psum j) ≤ 1 := fun j ↦ by
    rw [hpsum_def]; dsimp only
    rw [blockShift_prefix_diag j, opNorm_diagonal_aux, pi_norm_le_iff_of_nonneg zero_le_one]
    intro c; split_ifs <;> simp
  have hxs_op : ∀ x ∈ xs, opNorm x ≤ 1 := by
    intro x hx; simp only [xs, List.mem_append, List.mem_map] at hx
    rcases hx with ((((⟨j, _, rfl⟩ | ⟨j, _, rfl⟩) | ⟨j, _, rfl⟩) | ⟨j, _, rfl⟩) | ⟨j, _, rfl⟩)
    · exact hv_op j
    · rw [opNorm_conjTranspose_aux]; exact hv_op j
    · exact (opNorm_mul_le_aux _ _).trans
        (by rw [opNorm_conjTranspose_aux]; nlinarith [opNorm_nonneg_aux (v j), hv_op j])
    · exact (opNorm_mul_le_aux _ _).trans
        (by rw [opNorm_conjTranspose_aux]; nlinarith [opNorm_nonneg_aux (v j), hv_op j])
    · exact hpsum_op j
  have hsr_lt : ∀ (s : ℕ), s < 5 → ∀ (j : Fin r), s * r + j.1 < 5 * r := fun s hs j ↦ by
    have := j.isLt; nlinarith
  have hfive_get : ∀ {α : Type} (l0 l1 l2 l3 l4 : List α) (s i : ℕ)
      (h0 : l0.length = r) (h1 : l1.length = r) (h2 : l2.length = r) (h3 : l3.length = r)
      (hi : i < r) (hs : s < 5) (hbd : s * r + i < (l0 ++ l1 ++ l2 ++ l3 ++ l4).length),
      (l0 ++ l1 ++ l2 ++ l3 ++ l4)[s * r + i]'hbd =
        if hs0 : s = 0 then l0[i]'(h0.symm ▸ hi)
        else if hs1 : s = 1 then l1[i]'(h1.symm ▸ hi)
        else if hs2 : s = 2 then l2[i]'(h2.symm ▸ hi)
        else if hs3 : s = 3 then l3[i]'(h3.symm ▸ hi)
        else l4[i]'(by
          have hs4 : s = 4 := by omega
          subst hs4; simp only [List.length_append] at hbd; omega) := by
    intro α l0 l1 l2 l3 l4 s i h0 h1 h2 h3 hi hs hbd
    simp only [List.length_append] at hbd
    interval_cases s
    · simp only [Nat.zero_mul, Nat.zero_add, ↓reduceDIte]
      rw [List.getElem_append_left (by simp only [List.length_append]; omega),
        List.getElem_append_left (by simp only [List.length_append]; omega),
        List.getElem_append_left (by simp only [List.length_append]; omega),
        List.getElem_append_left (by omega)]
    · simp only [one_ne_zero, ↓reduceDIte]
      rw [List.getElem_append_left (by simp only [List.length_append]; omega),
        List.getElem_append_left (by simp only [List.length_append]; omega),
        List.getElem_append_left (by simp only [List.length_append]; omega),
        List.getElem_append_right (by omega)]; congr 1; omega
    · simp only [OfNat.ofNat_ne_zero, Nat.reduceEqDiff, ↓reduceDIte]
      rw [List.getElem_append_left (by simp only [List.length_append]; omega),
        List.getElem_append_left (by simp only [List.length_append]; omega),
        List.getElem_append_right (by simp only [List.length_append]; omega)]
      congr 1; simp only [List.length_append]; omega
    · simp only [OfNat.ofNat_ne_zero, Nat.reduceEqDiff, ↓reduceDIte]
      rw [List.getElem_append_left (by simp only [List.length_append]; omega),
        List.getElem_append_right (by simp only [List.length_append]; omega)]
      congr 1; simp only [List.length_append]; omega
    · simp only [OfNat.ofNat_ne_zero, Nat.reduceEqDiff, ↓reduceDIte]
      rw [List.getElem_append_right (by simp only [List.length_append]; omega)]
      congr 1; simp only [List.length_append]; omega
  have hlen_map : ∀ f : Fin r → Matrix (Fin (k * q)) (Fin (k * q)) ℂ,
      (L.map f).length = r := fun f ↦ by simp [L]
  have hget_map : ∀ (f : Fin r → Matrix (Fin (k * q)) (Fin (k * q)) ℂ) (j : Fin r),
      (L.map f)[j.1]'(by simp [L]) = f j := fun f j ↦ by simp [L]
  have hxs_get : ∀ (s : ℕ) (hs : s < 5) (j : Fin r),
      xs[s * r + j.1]'(by rw [hxs_len]; exact hsr_lt s hs j) =
        if s = 0 then v j else if s = 1 then (v j)ᴴ else if s = 2 then (v j)ᴴ * v j
        else if s = 3 then v j * (v j)ᴴ else psum j :=
    fun s hs j ↦ by
      have hg := hfive_get (L.map v) (L.map fun j ↦ (v j)ᴴ) (L.map fun j ↦ (v j)ᴴ * v j)
        (L.map fun j ↦ v j * (v j)ᴴ) (L.map psum) s j.1
        (hlen_map _) (hlen_map _) (hlen_map _) (hlen_map _) j.isLt hs
        (by rw [hxs_len]; exact hsr_lt s hs j)
      interval_cases s
      · exact hg.trans (by simp [hget_map])
      · exact hg.trans (by simp [hget_map])
      · exact hg.trans (by simp [hget_map])
      · exact hg.trans (by simp [hget_map])
      · exact hg.trans (by simp [hget_map])
  have hstrat : MatrixOPChallengerStrategy l (k * q) (δ₀ / C) (1 + xs.length) ![] ![] := by
    refine playRightList (fun _ ↦ opNorm) (k_rem := 1) xs hxs_op
      (![] : Fin 0 → Matrix (Fin l) (Fin l) ℂ) (![] : Fin 0 → Matrix (Fin (k * q)) (Fin (k * q)) ℂ)
      (fun i ↦ Fin.elim0 i) (fun i ↦ Fin.elim0 i) fun a_mid b_mid ha_mid hb_mid _ htail ↦
      MatrixNormChallengerStrategy.left (1 : Matrix (Fin l) (Fin l) ℂ) h1l_op fun y hy ↦
        MatrixNormChallengerStrategy.zero fun hpay ↦ ?_
    let a : Fin (0 + xs.length + 1) → Matrix (Fin l) (Fin l) ℂ :=
      Fin.snoc a_mid (1 : Matrix (Fin l) (Fin l) ℂ)
    let b : Fin (0 + xs.length + 1) → Matrix (Fin (k * q)) (Fin (k * q)) ℂ := Fin.snoc b_mid y
    have ha_op : ∀ i, opNorm (a i) ≤ 1 :=
      forall_fin_snoc (fun z ↦ opNorm z ≤ 1) a_mid (1 : Matrix (Fin l) (Fin l) ℂ) ha_mid h1l_op
    let ε := δ₀ / C
    have hε : 0 < ε := div_pos hδ₀ hC
    have h0xs : ∀ (s : ℕ) (hs : s < 5) (j : Fin r), s * r + j.1 < 0 + xs.length :=
      fun s hs j ↦ by rw [hxs_len]; have := hsr_lt s hs j; omega
    let idx (s : ℕ) (hs : s < 5) (j : Fin r) : Fin (0 + xs.length + 1) :=
      Fin.castSucc ⟨s * r + j.1, h0xs s hs j⟩
    let idx1 := idx 0 (by omega); let idx2 := idx 1 (by omega)
    let idx3 := idx 2 (by omega); let idx4 := idx 3 (by omega); let idx5 := idx 4 (by omega)
    let idxOne : Fin (0 + xs.length + 1) := Fin.last (0 + xs.length)
    have hb_idx : ∀ (s : ℕ) (hs : s < 5) (j : Fin r),
        b (idx s hs j) = xs[s * r + j.1]'(by rw [hxs_len]; exact hsr_lt s hs j) := fun s hs j ↦ by
      have h := htail ⟨s * r + j.1, by rw [hxs_len]; exact hsr_lt s hs j⟩
      have hcast : b (idx s hs j) =
          b_mid (Fin.natAdd 0 ⟨s * r + j.1, by rw [hxs_len]; exact hsr_lt s hs j⟩) := by
        dsimp [b]; rw [Fin.snoc_castSucc]; congr 1; ext; simp
      exact hcast.trans h
    have hb1 : ∀ j : Fin r, b (idx1 j) = v j := fun j ↦
      (hb_idx 0 (by omega) j).trans (hxs_get 0 (by omega) j)
    have hb2 : ∀ j : Fin r, b (idx2 j) = (v j)ᴴ := fun j ↦
      (hb_idx 1 (by omega) j).trans (hxs_get 1 (by omega) j)
    have hb3 : ∀ j : Fin r, b (idx3 j) = (v j)ᴴ * v j := fun j ↦
      (hb_idx 2 (by omega) j).trans (hxs_get 2 (by omega) j)
    have hb4 : ∀ j : Fin r, b (idx4 j) = v j * (v j)ᴴ := fun j ↦
      (hb_idx 3 (by omega) j).trans (hxs_get 3 (by omega) j)
    have hb5 : ∀ j : Fin r, b (idx5 j) = psum j := fun j ↦
      (hb_idx 4 (by omega) j).trans (hxs_get 4 (by omega) j)
    have haOne : a idxOne = 1 := Fin.snoc_last _ _
    let w : Fin r → Matrix (Fin l) (Fin l) ℂ := fun j ↦ a (idx1 j)
    have hw_op : ∀ j, opNorm (w j) ≤ 1 := fun j ↦ ha_op (idx1 j)
    have h12 : ∀ j : Fin r, opNorm ((w j)ᴴ - a (idx2 j)) ≤ ε := fun j ↦ by
      have h := hpay.2.2.2 (idx1 j) (idx2 j)
      change |opNorm ((w j)ᴴ - a (idx2 j)) - opNorm ((b (idx1 j))ᴴ - b (idx2 j))| ≤ ε at h
      rw [hb1 j, hb2 j, sub_self, opNorm_zero_aux, sub_zero,
        abs_of_nonneg (opNorm_nonneg_aux _)] at h; exact h
    have h213 : ∀ j : Fin r, opNorm (a (idx2 j) * w j - a (idx3 j)) ≤ ε := fun j ↦ by
      have h := hpay.2.1 (idx2 j) (idx1 j) (idx3 j)
      change |opNorm (a (idx2 j) * w j - a (idx3 j)) -
        opNorm (b (idx2 j) * b (idx1 j) - b (idx3 j))| ≤ ε at h
      rw [hb2 j, hb1 j, hb3 j, sub_self, opNorm_zero_aux, sub_zero,
        abs_of_nonneg (opNorm_nonneg_aux _)] at h; exact h
    have h124 : ∀ j : Fin r, opNorm (w j * a (idx2 j) - a (idx4 j)) ≤ ε := fun j ↦ by
      have h := hpay.2.1 (idx1 j) (idx2 j) (idx4 j)
      change |opNorm (w j * a (idx2 j) - a (idx4 j)) -
        opNorm (b (idx1 j) * b (idx2 j) - b (idx4 j))| ≤ ε at h
      rw [hb1 j, hb2 j, hb4 j, sub_self, opNorm_zero_aux, sub_zero,
        abs_of_nonneg (opNorm_nonneg_aux _)] at h; exact h
    have h_init : ∀ j : Fin r, opNorm ((w j)ᴴ * w j - a (idx3 j)) ≤ 2 * ε := fun j ↦ by
      have hsp : (w j)ᴴ * w j - a (idx3 j) =
          ((w j)ᴴ - a (idx2 j)) * w j + (a (idx2 j) * w j - a (idx3 j)) := by
        rw [Matrix.sub_mul]; abel
      have htri : opNorm ((w j)ᴴ * w j - a (idx3 j)) ≤
          opNorm ((w j)ᴴ - a (idx2 j)) * opNorm (w j) + opNorm (a (idx2 j) * w j - a (idx3 j)) := by
        rw [hsp]; exact (opNorm_add_le_aux _ _).trans (add_le_add (opNorm_mul_le_aux _ _) le_rfl)
      have hm : opNorm ((w j)ᴴ - a (idx2 j)) * opNorm (w j) ≤ ε * 1 :=
        mul_le_mul (h12 j) (hw_op j) (opNorm_nonneg_aux _) (le_of_lt hε)
      have h3 := h213 j
      linarith only [htri, hm, h3]
    have h_fin : ∀ j : Fin r, opNorm (w j * (w j)ᴴ - a (idx4 j)) ≤ 2 * ε := fun j ↦ by
      have hsp : w j * (w j)ᴴ - a (idx4 j) =
          w j * ((w j)ᴴ - a (idx2 j)) + (w j * a (idx2 j) - a (idx4 j)) := by
        rw [Matrix.mul_sub]; abel
      have htri : opNorm (w j * (w j)ᴴ - a (idx4 j)) ≤
          opNorm (w j) * opNorm ((w j)ᴴ - a (idx2 j)) + opNorm (w j * a (idx2 j) - a (idx4 j)) := by
        rw [hsp]; exact (opNorm_add_le_aux _ _).trans (add_le_add (opNorm_mul_le_aux _ _) le_rfl)
      have hm : opNorm (w j) * opNorm ((w j)ᴴ - a (idx2 j)) ≤ 1 * ε :=
        mul_le_mul (hw_op j) (h12 j) (opNorm_nonneg_aux _) zero_le_one
      have h4 := h124 j
      linarith only [htri, hm, h4]
    have h_idem : ∀ j : Fin r, opNorm ((w j)ᴴ * w j - ((w j)ᴴ * w j) ^ 2) < δ₀ := fun j ↦ by
      have h333 : opNorm (a (idx3 j) * a (idx3 j) - a (idx3 j)) ≤ ε := by
        have h := hpay.2.1 (idx3 j) (idx3 j) (idx3 j)
        change |opNorm (a (idx3 j) * a (idx3 j) - a (idx3 j)) -
          opNorm (b (idx3 j) * b (idx3 j) - b (idx3 j))| ≤ ε at h
        have hid : ((v j)ᴴ * v j) * ((v j)ᴴ * v j) - (v j)ᴴ * v j = 0 :=
          sub_eq_zero.mpr (hv_proj j).isIdempotentElem.eq
        rw [hb3 j, hid, opNorm_zero_aux, sub_zero, abs_of_nonneg (opNorm_nonneg_aux _)] at h
        exact h
      obtain ⟨X, hXdef⟩ : ∃ M, M = (w j)ᴴ * w j := ⟨_, rfl⟩
      obtain ⟨Y, hYdef⟩ : ∃ M, M = a (idx3 j) := ⟨_, rfl⟩
      rw [← hXdef]
      have hX_op : opNorm X ≤ 1 := by
        rw [hXdef, opNorm_conjTranspose_mul_self_aux]
        simpa using mul_le_mul (hw_op j) (hw_op j) (opNorm_nonneg_aux _) zero_le_one
      have hY_op : opNorm Y ≤ 1 := hYdef ▸ ha_op (idx3 j)
      have hsp : X - X ^ 2 = (X - Y) + (Y - Y * Y) + (Y - X) * Y + X * (Y - X) := by
        rw [sq, Matrix.sub_mul, Matrix.mul_sub]; abel
      have hXY : opNorm (X - Y) ≤ 2 * ε := by rw [hXdef, hYdef]; exact h_init j
      have hYX : opNorm (Y - X) ≤ 2 * ε := by rwa [← opNorm_neg_aux, neg_sub]
      have htri : opNorm (X - X ^ 2) ≤ opNorm (X - Y) + opNorm (Y - Y * Y) +
          opNorm (Y - X) * opNorm Y + opNorm X * opNorm (Y - X) := by
        rw [hsp]; exact (opNorm_add_le_aux _ _).trans (add_le_add
          ((opNorm_add_le_aux _ _).trans
            (add_le_add (opNorm_add_le_aux _ _) (opNorm_mul_le_aux _ _)))
          (opNorm_mul_le_aux _ _))
      have hY2 : opNorm (Y - Y * Y) ≤ ε := by
        rw [← opNorm_neg_aux, neg_sub, hYdef]; exact h333
      have hm1 : opNorm (Y - X) * opNorm Y ≤ (2 * ε) * 1 :=
        mul_le_mul hYX hY_op (opNorm_nonneg_aux _) (by linarith only [hε])
      have hm2 : opNorm X * opNorm (Y - X) ≤ 1 * (2 * ε) :=
        mul_le_mul hX_op hYX (opNorm_nonneg_aux _) zero_le_one
      have hle7 : opNorm (X - X ^ 2) ≤ 7 * ε := by linarith only [htri, hXY, hY2, hm1, hm2]
      have h7lt : 7 * ε < δ₀ := by
        dsimp [ε, C]; have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
        rw [show 7 * (δ₀ / (8 * ((k : ℝ) + 4))) = (7 * δ₀) / (8 * ((k : ℝ) + 4)) by ring,
          div_lt_iff₀ (by linarith only [hk2])]; nlinarith
      exact hle7.trans_lt h7lt
    have h_same : ∀ j : Fin r, opNorm ((w j)ᴴ * w j - (w j0)ᴴ * w j0) < δ₀ := fun j ↦ by
      have h30 : opNorm (a (idx3 j) - a (idx3 j0)) ≤ ε := by
        have h := hpay.2.2.1 (idx3 j) (idx3 j) (idx3 j0) 1 0 (by simp)
        change |opNorm ((1 : ℂ) • a (idx3 j) + (0 : ℂ) • a (idx3 j) - a (idx3 j0)) -
          opNorm ((1 : ℂ) • b (idx3 j) + (0 : ℂ) • b (idx3 j) - b (idx3 j0))| ≤ ε at h
        have heq : (v j)ᴴ * v j = (v j0)ᴴ * v j0 := by
          rw [blockShift_conjTranspose_mul_self, blockShift_conjTranspose_mul_self]
        rw [one_smul, zero_smul, add_zero, one_smul, zero_smul, add_zero, hb3 j, hb3 j0, heq,
          sub_self, opNorm_zero_aux, sub_zero, abs_of_nonneg (opNorm_nonneg_aux _)] at h
        exact h
      have hsp : (w j)ᴴ * w j - (w j0)ᴴ * w j0 =
          ((w j)ᴴ * w j - a (idx3 j)) + (a (idx3 j) - a (idx3 j0)) -
            ((w j0)ᴴ * w j0 - a (idx3 j0)) := by abel
      have htri := (opNorm_sub_le_aux
          ((w j)ᴴ * w j - a (idx3 j) + (a (idx3 j) - a (idx3 j0)))
          ((w j0)ᴴ * w j0 - a (idx3 j0))).trans (add_le_add (opNorm_add_le_aux _ _) le_rfl)
      rw [← hsp] at htri
      have h5lt : 5 * ε < δ₀ := by
        dsimp [ε, C]; have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
        rw [mul_div_assoc', div_lt_iff₀ (by linarith only [hk2])]; nlinarith
      have hj1 := h_init j; have hj0 := h_init j0
      linarith only [htri, hj1, hj0, h30, h5lt]
    have h_prefix : ∀ s (hs : s < r),
        opNorm (a (idx3 j0) +
          (∑ t : Fin r, if t ≤ ⟨s, hs⟩ then a (idx4 t) else 0) - a (idx5 ⟨s, hs⟩)) ≤
            ((s + 1 : ℕ) : ℝ) * ε := by
      intro s; induction s with
      | zero =>
        intro hs
        have h0eq : psum ⟨0, hs⟩ = (v j0)ᴴ * v j0 + v ⟨0, hs⟩ * (v ⟨0, hs⟩)ᴴ := by
          rw [hpsum_def]; dsimp only; congr 1
          rw [Finset.sum_eq_single (⟨0, hs⟩ : Fin r)]
          · simp
          · intro t _ ht
            have hnot : ¬ t ≤ ⟨0, hs⟩ := fun hle ↦ ht (Fin.ext (Nat.eq_zero_of_le_zero hle))
            simp [hnot]
          · intro h; exact (h (Finset.mem_univ _)).elim
        have h := hpay.2.2.1 (idx3 j0) (idx4 ⟨0, hs⟩) (idx5 ⟨0, hs⟩) 1 1 (by simp)
        change |opNorm ((1 : ℂ) • a (idx3 j0) + (1 : ℂ) • a (idx4 ⟨0, hs⟩) - a (idx5 ⟨0, hs⟩)) -
          opNorm ((1 : ℂ) • b (idx3 j0) + (1 : ℂ) • b (idx4 ⟨0, hs⟩) - b (idx5 ⟨0, hs⟩))| ≤ ε at h
        rw [one_smul, one_smul, one_smul, one_smul, hb3 j0, hb4 ⟨0, hs⟩, hb5 ⟨0, hs⟩, h0eq,
          sub_self, opNorm_zero_aux, sub_zero, abs_of_nonneg (opNorm_nonneg_aux _)] at h
        have hsum0 : (∑ t : Fin r, if t ≤ ⟨0, hs⟩ then a (idx4 t) else 0) = a (idx4 ⟨0, hs⟩) := by
          rw [Finset.sum_eq_single (⟨0, hs⟩ : Fin r)]
          · simp
          · intro t _ ht
            have hnot : ¬ t ≤ ⟨0, hs⟩ := fun hle ↦ ht (Fin.ext (Nat.eq_zero_of_le_zero hle))
            simp [hnot]
          · intro h; exact (h (Finset.mem_univ _)).elim
        rw [hsum0]; simpa using h
      | succ s ih =>
        intro hs; have hs' : s < r := by omega
        have hstep_ite : ∀ {α : Type} [AddCommMonoid α] (f : Fin r → α),
            (∑ t : Fin r, if t ≤ ⟨s + 1, hs⟩ then f t else 0) =
              (∑ t : Fin r, if t ≤ ⟨s, hs'⟩ then f t else 0) + f ⟨s + 1, hs⟩ := fun f ↦ by
          have hgt : ¬ (⟨s + 1, hs⟩ : Fin r) ≤ ⟨s, hs'⟩ := by rw [Fin.le_def]; dsimp; omega
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨s + 1, hs⟩ : Fin r)),
            ← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨s + 1, hs⟩ : Fin r))]
          simp only [le_refl, hgt, ↓reduceIte, zero_add]
          rw [add_comm (f _)]; congr 1
          refine Finset.sum_congr rfl fun t ht ↦ ?_
          have hne : t ≠ ⟨s + 1, hs⟩ := Finset.ne_of_mem_erase ht
          have hiff : t ≤ ⟨s + 1, hs⟩ ↔ t ≤ ⟨s, hs'⟩ := by
            simp only [Fin.le_def]
            exact ⟨fun h ↦ by have : t.1 ≠ s + 1 := fun e ↦ hne (Fin.ext e); omega,
              fun h ↦ by omega⟩
          simp [hiff]
        have h := hpay.2.2.1 (idx5 ⟨s, hs'⟩) (idx4 ⟨s + 1, hs⟩) (idx5 ⟨s + 1, hs⟩) 1 1 (by simp)
        change |opNorm ((1 : ℂ) • a (idx5 ⟨s, hs'⟩) +
            (1 : ℂ) • a (idx4 ⟨s + 1, hs⟩) - a (idx5 ⟨s + 1, hs⟩)) -
          opNorm ((1 : ℂ) • b (idx5 ⟨s, hs'⟩) +
            (1 : ℂ) • b (idx4 ⟨s + 1, hs⟩) - b (idx5 ⟨s + 1, hs⟩))| ≤ ε at h
        have hstep_b : psum ⟨s + 1, hs⟩ = psum ⟨s, hs'⟩ + v ⟨s + 1, hs⟩ * (v ⟨s + 1, hs⟩)ᴴ := by
          rw [hpsum_def]; dsimp only; rw [add_assoc, hstep_ite (fun t ↦ v t * (v t)ᴴ)]
        rw [one_smul, one_smul, one_smul, one_smul, hb5 ⟨s, hs'⟩, hb4 ⟨s + 1, hs⟩,
          hb5 ⟨s + 1, hs⟩, hstep_b, sub_self, opNorm_zero_aux, sub_zero,
          abs_of_nonneg (opNorm_nonneg_aux _)] at h
        have hsp : a (idx3 j0) +
            (∑ t : Fin r, if t ≤ ⟨s + 1, hs⟩ then a (idx4 t) else 0) - a (idx5 ⟨s + 1, hs⟩) =
            (a (idx3 j0) + (∑ t : Fin r, if t ≤ ⟨s, hs'⟩ then a (idx4 t) else 0) -
              a (idx5 ⟨s, hs'⟩)) + (a (idx5 ⟨s, hs'⟩) + a (idx4 ⟨s + 1, hs⟩) -
              a (idx5 ⟨s + 1, hs⟩)) := by rw [hstep_ite (fun t ↦ a (idx4 t))]; abel
        have htri := (opNorm_add_le_aux _ _).trans (add_le_add (ih hs') h)
        rw [← hsp] at htri
        have hcast : (((s + 1 + 1 : ℕ) : ℝ)) * ε = ((s + 1 : ℕ) : ℝ) * ε + ε := by
          push_cast; ring
        linarith only [htri, hcast]
    let jlast : Fin r := ⟨r - 1, by omega⟩
    have hpsum_last : psum jlast = 1 := by
      rw [hpsum_def]; dsimp only; rw [blockShift_prefix_diag jlast]
      ext c₁ c₂; rw [Matrix.diagonal_apply, Matrix.one_apply]
      by_cases hc : c₁ = c₂
      · subst hc; have hlt := c₁.isLt
        have hstep : (jlast.1 + 2) * q = k * q := by
          have : jlast.1 + 2 = k := by dsimp [jlast]; omega
          rw [this]
        simp [hlt, hstep]
      · simp [hc]
    have hOne_b : opNorm (b idxOne - 1) ≤ ε := by
      have h := hpay.2.1 idxOne (idx5 jlast) (idx5 jlast)
      change |opNorm (a idxOne * a (idx5 jlast) - a (idx5 jlast)) -
        opNorm (b idxOne * b (idx5 jlast) - b (idx5 jlast))| ≤ ε at h
      rw [haOne, one_mul, sub_self, opNorm_zero_aux, zero_sub, abs_neg,
        abs_of_nonneg (opNorm_nonneg_aux _), hb5 jlast, hpsum_last, mul_one] at h; exact h
    have hlast_one : opNorm (a (idx5 jlast) - 1) ≤ 2 * ε := by
      have h := hpay.2.2.1 (idx5 jlast) (idx5 jlast) idxOne 1 0 (by simp)
      change |opNorm ((1 : ℂ) • a (idx5 jlast) + (0 : ℂ) • a (idx5 jlast) - a idxOne) -
        opNorm ((1 : ℂ) • b (idx5 jlast) + (0 : ℂ) • b (idx5 jlast) - b idxOne)| ≤ ε at h
      rw [one_smul, zero_smul, add_zero, one_smul, zero_smul, add_zero, haOne, hb5 jlast,
        hpsum_last] at h
      have h1 : opNorm (1 - b idxOne) ≤ ε := by rwa [← opNorm_neg_aux, neg_sub]
      have h2 := (abs_le.mp h).2
      linarith only [h1, h2]
    have hsum_fin_tri : ∀ s : Finset (Fin r),
        opNorm (∑ t ∈ s, (w t * (w t)ᴴ - a (idx4 t))) ≤
          ∑ t ∈ s, opNorm (w t * (w t)ᴴ - a (idx4 t)) :=
      fun s ↦ by induction s using Finset.induction_on with
        | empty => simp [opNorm_zero_aux]
        | insert x s hx ih =>
          rw [Finset.sum_insert hx, Finset.sum_insert hx]
          exact (opNorm_add_le_aux _ _).trans (add_le_add le_rfl ih)
    have hsum_fin_le : opNorm (∑ t : Fin r, (w t * (w t)ᴴ - a (idx4 t))) ≤ (r : ℝ) * (2 * ε) := by
      refine (hsum_fin_tri Finset.univ).trans ?_
      simpa [nsmul_eq_mul] using Finset.sum_le_sum fun t (_ : t ∈ Finset.univ) ↦ h_fin t
    have h_sum : opNorm ((w j0)ᴴ * w j0 + ∑ t : Fin r, w t * (w t)ᴴ - 1) < δ₀ := by
      have hall : (∑ t : Fin r, if t ≤ jlast then a (idx4 t) else 0) =
          ∑ t : Fin r, a (idx4 t) :=
        Finset.sum_congr rfl fun t _ ↦ by
          simp [show t ≤ jlast by rw [Fin.le_def]; dsimp [jlast]; omega]
      have hpre := h_prefix (r - 1) (by omega); rw [hall] at hpre
      have hsp : (w j0)ᴴ * w j0 + ∑ t : Fin r, w t * (w t)ᴴ - 1 =
          ((w j0)ᴴ * w j0 - a (idx3 j0)) + (∑ t : Fin r, (w t * (w t)ᴴ - a (idx4 t))) +
          (a (idx3 j0) + (∑ t : Fin r, a (idx4 t)) - a (idx5 jlast)) + (a (idx5 jlast) - 1) := by
        simp only [Finset.sum_sub_distrib]; abel
      have htri : opNorm ((w j0)ᴴ * w j0 + ∑ t : Fin r, w t * (w t)ᴴ - 1) ≤
          opNorm ((w j0)ᴴ * w j0 - a (idx3 j0)) +
          opNorm (∑ t : Fin r, (w t * (w t)ᴴ - a (idx4 t))) +
          opNorm (a (idx3 j0) + (∑ t : Fin r, a (idx4 t)) - a (idx5 jlast)) +
          opNorm (a (idx5 jlast) - 1) := by
        rw [hsp]; exact (opNorm_add_le_aux _ _).trans (add_le_add
          ((opNorm_add_le_aux _ _).trans (add_le_add (opNorm_add_le_aux _ _) le_rfl)) le_rfl)
      have hr1 : ((r - 1 + 1 : ℕ) : ℝ) = (r : ℝ) := by exact_mod_cast (by omega : r - 1 + 1 = r)
      have hr_le_k : (r : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : r ≤ k)
      have htot_le : opNorm ((w j0)ᴴ * w j0 + ∑ t : Fin r, w t * (w t)ᴴ - 1) ≤
          (3 * (k : ℝ) + 4) * ε := by
        rw [hr1] at hpre
        have hlin : 2 * ε + (r : ℝ) * (2 * ε) + (r : ℝ) * ε + 2 * ε ≤ (3 * (k : ℝ) + 4) * ε := by
          nlinarith
        have hj0 := h_init j0
        linarith only [htri, hj0, hsum_fin_le, hpre, hlast_one, hlin]
      have hlt_δ₀ : (3 * (k : ℝ) + 4) * ε < δ₀ := by
        dsimp [ε, C]; have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
        rw [show (3 * (k : ℝ) + 4) * (δ₀ / (8 * ((k : ℝ) + 4))) =
          ((3 * (k : ℝ) + 4) * δ₀) / (8 * ((k : ℝ) + 4)) by ring,
          div_lt_iff₀ (by linarith only [hk2])]; nlinarith
      exact htot_le.trans_lt hlt_δ₀
    exact not_dvd_partialIsometry_obstruction hk hndvd w hδ₀ le_rfl hw_op h_idem h_same h_sum
  have hlen : 1 + xs.length = 5 * r + 1 := by omega
  exact ⟨hlen ▸ hstrat⟩

end EvenOddObstruction

/-! ### 4. Lemma 2.3 (`L.HS.m+1`) and Question 2.4 (`Q1`) -/

section HSSuccessorAndQuestion24

/-- Corner embedding `M_{m+1}(ℂ) → M_{m+2}(ℂ)` padding the last row and column by `0`. -/
def embedMatrixSucc {m : ℕ} (a : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) :
    Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ :=
  Matrix.of (Fin.lastCases (fun _ ↦ 0) fun i ↦ Fin.lastCases 0 fun j ↦ a i j)

/-- Corner truncation `M_{m+2}(ℂ) → M_{m+1}(ℂ)` dropping the last row and column. -/
@[expose] def truncMatrixSucc {m : ℕ} (a : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ :=
  Matrix.of fun i j : Fin (m + 1) ↦ a i.castSucc j.castSucc
@[simp] lemma embedMatrixSucc_castSucc_castSucc {m : ℕ}
    (a : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) (i j : Fin (m + 1)) :
    embedMatrixSucc a i.castSucc j.castSucc = a i j := by simp [embedMatrixSucc]
@[simp] lemma embedMatrixSucc_last_left {m : ℕ}
    (a : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) (j : Fin (m + 2)) :
    embedMatrixSucc a (Fin.last (m + 1)) j = 0 := by simp [embedMatrixSucc]
@[simp] lemma embedMatrixSucc_last_right {m : ℕ}
    (a : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) (i : Fin (m + 2)) :
    embedMatrixSucc a i (Fin.last (m + 1)) = 0 :=
  Fin.lastCases (by simp [embedMatrixSucc]) (fun _ ↦ by simp [embedMatrixSucc]) i
@[simp] lemma truncMatrixSucc_apply {m : ℕ}
    (a : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ) (i j : Fin (m + 1)) :
    truncMatrixSucc a i j = a i.castSucc j.castSucc := rfl
private lemma embedMatrixSucc_add {m : ℕ} (a b : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) :
    embedMatrixSucc (a + b) = embedMatrixSucc a + embedMatrixSucc b := by
  ext i j; refine Fin.lastCases ?_ (fun _ ↦ Fin.lastCases ?_ (fun _ ↦ by simp) j) i <;> simp
private lemma embedMatrixSucc_sub {m : ℕ} (a b : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) :
    embedMatrixSucc (a - b) = embedMatrixSucc a - embedMatrixSucc b := by
  ext i j; refine Fin.lastCases ?_ (fun _ ↦ Fin.lastCases ?_ (fun _ ↦ by simp) j) i <;> simp
private lemma embedMatrixSucc_smul {m : ℕ} (c : ℂ) (a : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) :
    embedMatrixSucc (c • a) = c • embedMatrixSucc a := by
  ext i j; refine Fin.lastCases ?_ (fun _ ↦ Fin.lastCases ?_ (fun _ ↦ by simp) j) i <;> simp
private lemma embedMatrixSucc_conjTranspose {m : ℕ} (a : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) :
    embedMatrixSucc aᴴ = (embedMatrixSucc a)ᴴ := by
  ext i j; refine Fin.lastCases ?_ (fun _ ↦ Fin.lastCases ?_ (fun _ ↦ by simp) j) i <;> simp
private lemma embedMatrixSucc_mul {m : ℕ} (a b : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) :
    embedMatrixSucc (a * b) = embedMatrixSucc a * embedMatrixSucc b := by
  ext i j; refine Fin.lastCases ?_ (fun _ ↦ Fin.lastCases ?_ (fun _ ↦ ?_) j) i
  · simp [Matrix.mul_apply]
  · simp [Matrix.mul_apply]
  · simp [Matrix.mul_apply, Fin.sum_univ_castSucc]
private lemma opNorm_embedMatrixSucc {m : ℕ} (a : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) :
    opNorm (embedMatrixSucc a) = opNorm a := by
  open scoped Matrix.Norms.L2Operator in
  refine le_antisymm ?_ ?_
  · rw [opNorm_def]
    refine (Matrix.toEuclideanCLM (n := Fin (m + 2)) (𝕜 := ℂ) (embedMatrixSucc a)).opNorm_le_bound
      (opNorm_nonneg_aux a) fun x ↦
        (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (opNorm_nonneg_aux a) (norm_nonneg x))).mp ?_
    let x' : EuclideanSpace ℂ (Fin (m + 1)) := WithLp.toLp 2 (fun j ↦ x.ofLp j.castSucc)
    have hx' : ‖x'‖ ^ 2 ≤ ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc (n := m + 1)]
      exact le_add_of_nonneg_right (sq_nonneg (‖x.ofLp (Fin.last (m + 1))‖))
    have hact : ‖(Matrix.toEuclideanCLM (n := Fin (m + 2)) (𝕜 := ℂ) (embedMatrixSucc a) x)‖ ^ 2 =
        ‖a.toEuclideanLin x'‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]
      have hlast : (Matrix.toEuclideanCLM (n := Fin (m + 2)) (𝕜 := ℂ)
          (embedMatrixSucc a) x).ofLp (Fin.last (m + 1)) = 0 := by
        simp [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct]
      rw [hlast, norm_zero, sq, mul_zero, add_zero]
      exact Finset.sum_congr rfl fun _ _ ↦ by
        simp [x', Matrix.ofLp_toEuclideanCLM, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
          Fin.sum_univ_castSucc]
    rw [hact, mul_pow]
    have hmul := pow_le_pow_left₀ (norm_nonneg _) (opNorm_mulVec_le_aux a x') 2
    rw [mul_pow] at hmul
    exact hmul.trans (mul_le_mul_of_nonneg_left hx' (sq_nonneg (opNorm a)))
  · rw [opNorm_def]
    refine (Matrix.toEuclideanCLM (n := Fin (m + 1)) (𝕜 := ℂ) a).opNorm_le_bound
      (opNorm_nonneg_aux (embedMatrixSucc a)) fun y ↦
        (sq_le_sq₀ (norm_nonneg _)
          (mul_nonneg (opNorm_nonneg_aux (embedMatrixSucc a)) (norm_nonneg y))).mp ?_
    let y' : EuclideanSpace ℂ (Fin (m + 2)) :=
      WithLp.toLp 2 (Fin.lastCases 0 fun j ↦ y.ofLp j)
    have hy' : ‖y'‖ ^ 2 = ‖y‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc]; simp [y']
    have hact : ‖(Matrix.toEuclideanCLM (n := Fin (m + 1)) (𝕜 := ℂ) a y)‖ ^ 2 =
        ‖(embedMatrixSucc a).toEuclideanLin y'‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_castSucc (n := m + 1)]
      have hlast : ((embedMatrixSucc a).toEuclideanLin y').ofLp (Fin.last (m + 1)) = 0 := by
        simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
      rw [hlast, norm_zero, sq, mul_zero, add_zero]
      exact Finset.sum_congr rfl fun _ _ ↦ by
        simp [y', Matrix.ofLp_toEuclideanCLM, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
          Fin.sum_univ_castSucc]
    rw [hact]
    exact (pow_le_pow_left₀ (norm_nonneg _)
      (opNorm_mulVec_le_aux (embedMatrixSucc a) y') 2).trans_eq (by rw [mul_pow, hy', mul_pow])
private lemma opNorm_truncMatrixSucc_le {m : ℕ} (a : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ) :
    opNorm (truncMatrixSucc a) ≤ opNorm a := by
  let P : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ :=
    Matrix.diagonal (Fin.lastCases 0 fun _ ↦ (1 : ℂ))
  have hP : opNorm P ≤ 1 := by
    rw [opNorm_diagonal_aux, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i; refine Fin.lastCases ?_ (fun _ ↦ ?_) i <;> simp
  have heq : embedMatrixSucc (truncMatrixSucc a) = P * a * P := by
    ext i j; simp only [P, Matrix.diagonal_mul, Matrix.mul_diagonal]
    refine Fin.lastCases ?_ (fun _ ↦ Fin.lastCases ?_ (fun _ ↦ ?_) j) i <;> simp
  have h1 := (opNorm_mul_le_aux (P * a) P).trans
    (mul_le_mul_of_nonneg_right (opNorm_mul_le_aux P a) (opNorm_nonneg_aux P))
  have h2 : opNorm P * opNorm a ≤ 1 * opNorm a :=
    mul_le_mul_of_nonneg_right hP (opNorm_nonneg_aux a)
  have h3 : opNorm P * opNorm a * opNorm P ≤ 1 * opNorm a * 1 :=
    mul_le_mul h2 hP (opNorm_nonneg_aux P) (by linarith only [opNorm_nonneg_aux a])
  rw [← opNorm_embedMatrixSucc, heq]; linarith only [h1, h3]
private lemma sum_sq_embedMatrixSucc {m : ℕ} (a : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) :
    ∑ i : Fin (m + 2), ∑ j : Fin (m + 2), ‖embedMatrixSucc a i j‖ ^ 2 =
      ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), ‖a i j‖ ^ 2 := by
  rw [Fin.sum_univ_castSucc]
  have hlast : ∑ j : Fin (m + 2), ‖embedMatrixSucc a (Fin.last (m + 1)) j‖ ^ 2 = 0 := by simp
  rw [hlast, add_zero]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [Fin.sum_univ_castSucc]; simp
private lemma hsNorm_embedMatrixSucc_le {m : ℕ} (a : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) :
    hsNorm (embedMatrixSucc a) ≤ hsNorm a := by
  rw [hsNorm_eq_sqrt_sum, hsNorm_eq_sqrt_sum, sum_sq_embedMatrixSucc]
  refine Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right ?_
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  exact inv_anti₀ (by positivity) (by exact_mod_cast (by omega : m + 1 ≤ m + 2))
private lemma abs_hsNorm_embedMatrixSucc_sub_le {m : ℕ}
    (a : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) :
    |hsNorm (embedMatrixSucc a) - hsNorm a| ≤ hsNorm a / (m + 2 : ℝ) := by
  rw [abs_of_nonpos (sub_nonpos.mpr (hsNorm_embedMatrixSucc_le a)), neg_sub,
    hsNorm_eq_sqrt_sum, hsNorm_eq_sqrt_sum, sum_sq_embedMatrixSucc]
  push_cast
  let S := ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), ‖a i j‖ ^ 2
  change Real.sqrt ((m + 1 : ℝ)⁻¹ * S) - Real.sqrt ((m + 2 : ℝ)⁻¹ * S) ≤
    Real.sqrt ((m + 1 : ℝ)⁻¹ * S) / (m + 2 : ℝ)
  have hm1 : (0 : ℝ) < m + 1 := by positivity
  have hm2 : (0 : ℝ) < m + 2 := by positivity
  have hsq_eq : Real.sqrt ((m + 2 : ℝ)⁻¹ * S) =
      Real.sqrt ((m + 1 : ℝ) / (m + 2 : ℝ)) * Real.sqrt ((m + 1 : ℝ)⁻¹ * S) := by
    rw [← Real.sqrt_mul (by positivity), ← mul_assoc]; congr 2; field_simp
  have hratio_le : (m + 1 : ℝ) / (m + 2 : ℝ) ≤ 1 := (div_le_one hm2).mpr (by linarith)
  have hsqrt_ge : (m + 1 : ℝ) / (m + 2 : ℝ) ≤ Real.sqrt ((m + 1 : ℝ) / (m + 2 : ℝ)) :=
    Real.le_sqrt_of_sq_le
      (by nlinarith [hratio_le, show (0 : ℝ) ≤ (m + 1 : ℝ) / (m + 2 : ℝ) by positivity])
  have hdiff_le : 1 - Real.sqrt ((m + 1 : ℝ) / (m + 2 : ℝ)) ≤ 1 / (m + 2 : ℝ) := by
    have : 1 - (m + 1 : ℝ) / (m + 2 : ℝ) = 1 / (m + 2 : ℝ) := by field_simp; ring
    linarith
  calc Real.sqrt ((m + 1 : ℝ)⁻¹ * S) - Real.sqrt ((m + 2 : ℝ)⁻¹ * S)
      = (1 - Real.sqrt ((m + 1 : ℝ) / (m + 2 : ℝ))) * Real.sqrt ((m + 1 : ℝ)⁻¹ * S) := by
        rw [hsq_eq]; ring
    _ ≤ (1 / (m + 2 : ℝ)) * Real.sqrt ((m + 1 : ℝ)⁻¹ * S) :=
        mul_le_mul_of_nonneg_right hdiff_le (Real.sqrt_nonneg _)
    _ = Real.sqrt ((m + 1 : ℝ)⁻¹ * S) / (m + 2 : ℝ) := by ring
/-- **Corner truncation bound in Lemma 2.3**: if `a ∈ M_{m+2}(ℂ)` satisfies `opNorm a ≤ 1`,
then `hsNorm (a - embedMatrixSucc (truncMatrixSucc a)) ≤ √(2 / (m + 2))`. -/
theorem hsNorm_sub_embedMatrixSucc_truncMatrixSucc_le {m : ℕ}
    {a : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ} (ha : opNorm a ≤ 1) :
    hsNorm (a - embedMatrixSucc (truncMatrixSucc a)) ≤ Real.sqrt (2 / (m + 2 : ℝ)) := by
  rw [hsNorm_eq_sqrt_sum]
  let d := a - embedMatrixSucc (truncMatrixSucc a)
  let basis (k : Fin (m + 2)) : EuclideanSpace ℂ (Fin (m + 2)) :=
    WithLp.toLp 2 (fun j ↦ if j = k then (1 : ℂ) else 0)
  have hunit : ∀ k : Fin (m + 2), ‖basis k‖ = 1 := fun k ↦ by
    have hsq : ‖basis k‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Finset.sum_eq_single k]
      · simp [basis]
      · intro j _ hj; simp [basis, hj]
      · intro h; exact (h (Finset.mem_univ _)).elim
    nlinarith [norm_nonneg (basis k)]
  have hcol : ∑ i : Fin (m + 2), ‖a i (Fin.last (m + 1))‖ ^ 2 ≤ 1 := by
    have hact : ∑ i : Fin (m + 2), ‖a i (Fin.last (m + 1))‖ ^ 2 =
        ‖a.toEuclideanLin (basis (Fin.last (m + 1)))‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; exact Finset.sum_congr rfl fun _ _ ↦ by
        simp [basis, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    rw [hact]
    have hle := opNorm_mulVec_le_aux a (basis (Fin.last (m + 1)))
    rw [hunit (Fin.last (m + 1)), mul_one] at hle
    nlinarith [norm_nonneg (a.toEuclideanLin (basis (Fin.last (m + 1))))]
  have hrow : ∑ j : Fin (m + 2), ‖a (Fin.last (m + 1)) j‖ ^ 2 ≤ 1 := by
    have hact : ∑ j : Fin (m + 2), ‖a (Fin.last (m + 1)) j‖ ^ 2 =
        ‖aᴴ.toEuclideanLin (basis (Fin.last (m + 1)))‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; exact Finset.sum_congr rfl fun _ _ ↦ by
        simp [basis, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    rw [hact]
    have hle := opNorm_mulVec_le_aux aᴴ (basis (Fin.last (m + 1)))
    rw [hunit (Fin.last (m + 1)), mul_one, opNorm_conjTranspose_aux] at hle
    nlinarith [norm_nonneg (aᴴ.toEuclideanLin (basis (Fin.last (m + 1))))]
  have hsum : ∑ i : Fin (m + 2), ∑ j : Fin (m + 2), ‖d i j‖ ^ 2 ≤ 2 := by
    rw [Fin.sum_univ_castSucc]
    have hlast_row : ∑ j : Fin (m + 2), ‖d (Fin.last (m + 1)) j‖ ^ 2 ≤ 1 := by simpa [d] using hrow
    have htop_rows : ∑ i : Fin (m + 1), ∑ j : Fin (m + 2), ‖d i.castSucc j‖ ^ 2 ≤ 1 := by
      have hterm : ∀ i : Fin (m + 1),
          ∑ j : Fin (m + 2), ‖d i.castSucc j‖ ^ 2 = ‖a i.castSucc (Fin.last (m + 1))‖ ^ 2 :=
        fun i ↦ by
          rw [Fin.sum_univ_castSucc]
          have hz : ∑ j : Fin (m + 1), ‖d i.castSucc j.castSucc‖ ^ 2 = 0 := by simp [d]
          rw [hz, zero_add]; simp [d]
      simp_rw [hterm]
      have hcol_split : ∑ i : Fin (m + 2), ‖a i (Fin.last (m + 1))‖ ^ 2 =
          (∑ i : Fin (m + 1), ‖a i.castSucc (Fin.last (m + 1))‖ ^ 2) +
            ‖a (Fin.last (m + 1)) (Fin.last (m + 1))‖ ^ 2 := Fin.sum_univ_castSucc _
      linarith [sq_nonneg ‖a (Fin.last (m + 1)) (Fin.last (m + 1))‖]
    linarith
  refine Real.sqrt_le_sqrt ?_; push_cast
  calc (m + 2 : ℝ)⁻¹ * ∑ i : Fin (m + 2), ∑ j : Fin (m + 2), ‖d i j‖ ^ 2
      ≤ (m + 2 : ℝ)⁻¹ * 2 := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 2 / (m + 2 : ℝ) := by ring
private lemma hsNorm_sub_comm {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℂ) :
    hsNorm (A - B) = hsNorm (B - A) := by
  simpa [neg_sub] using hsNorm_smul (-1 : ℂ) (B - A)

private lemma abs_hsNorm_sub_le_hsNorm {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℂ) :
    |hsNorm A - hsNorm B| ≤ hsNorm (A - B) := by
  have h1 : hsNorm A ≤ hsNorm (A - B) + hsNorm B := by
    simpa [sub_add_cancel] using hsNorm_add_le (A - B) B
  have h2 : hsNorm B ≤ hsNorm (A - B) + hsNorm A := by
    rw [hsNorm_sub_comm]; simpa [sub_add_cancel] using hsNorm_add_le (B - A) A
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
private lemma hsNorm_nonneg_aux {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) : 0 ≤ hsNorm A := by
  rw [hsNorm_eq_sqrt_sum]; exact Real.sqrt_nonneg _
private lemma hsNorm_sub_le_aux {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℂ) :
    hsNorm (A - B) ≤ hsNorm A + hsNorm B := by
  rw [sub_eq_add_neg]; have hneg : hsNorm (-B) = hsNorm B := by simpa using hsNorm_smul (-1 : ℂ) B
  exact (hsNorm_add_le A (-B)).trans_eq (by rw [hneg])
private lemma cornerPayoff_of_close {m r : ℕ}
    (a : Fin r → Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)
    (b : Fin r → Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ)
    (ha : ∀ i, opNorm (a i) ≤ 1) (hb : ∀ i, opNorm (b i) ≤ 1)
    {η : ℝ} (hη : ∀ i, hsNorm (b i - embedMatrixSucc (a i)) ≤ η) :
    MatrixNormPayoff (fun _ ↦ hsNorm) a b (3 * η + 3 / (m + 2 : ℝ)) := by
  have hbridge : ∀ (u : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)
      (v : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ), hsNorm u ≤ 3 →
      hsNorm (v - embedMatrixSucc u) ≤ 3 * η →
      |hsNorm u - hsNorm v| ≤ 3 * η + 3 / (m + 2 : ℝ) := by
    intro u v hu huv
    have h1 := abs_hsNorm_embedMatrixSucc_sub_le u
    have h2 : |hsNorm (embedMatrixSucc u) - hsNorm v| ≤ 3 * η :=
      (abs_hsNorm_sub_le_hsNorm (embedMatrixSucc u) v).trans (by rwa [hsNorm_sub_comm])
    have h3 : hsNorm u / (m + 2 : ℝ) ≤ 3 / (m + 2 : ℝ) :=
      div_le_div_of_nonneg_right hu (by positivity)
    have htri := abs_sub_le (hsNorm u) (hsNorm (embedMatrixSucc u)) (hsNorm v)
    rw [abs_sub_comm (hsNorm u) (hsNorm (embedMatrixSucc u))] at htri; linarith
  refine ⟨fun i ↦ hbridge (a i) (b i) ((hsNorm_le_opNorm (a i)).trans (by linarith [ha i]))
      (by linarith [hη i, hsNorm_nonneg_aux (b i - embedMatrixSucc (a i))]),
    fun i j k ↦ ?_, fun i j k y z hyz ↦ ?_, fun i j ↦ ?_⟩
  · refine hbridge (a i * a j - a k) (b i * b j - b k) ?_ ?_
    · have h1 : hsNorm (a i * a j) ≤ 1 := (hsNorm_mul_left_le (a i) (a j)).trans
        (by nlinarith [opNorm_nonneg_aux (a i), ha i, hsNorm_le_opNorm (a j), ha j])
      linarith [hsNorm_sub_le_aux (a i * a j) (a k), (hsNorm_le_opNorm (a k)).trans (ha k)]
    · rw [embedMatrixSucc_sub, embedMatrixSucc_mul]
      have hsp : (b i * b j - b k) - (embedMatrixSucc (a i) * embedMatrixSucc (a j) -
          embedMatrixSucc (a k)) = (b i - embedMatrixSucc (a i)) * b j +
            embedMatrixSucc (a i) * (b j - embedMatrixSucc (a j)) -
            (b k - embedMatrixSucc (a k)) := by rw [Matrix.sub_mul, Matrix.mul_sub]; abel
      rw [hsp]
      have h1 : hsNorm ((b i - embedMatrixSucc (a i)) * b j) ≤ η :=
        (hsNorm_mul_right_le _ _).trans
          (by nlinarith [hsNorm_nonneg_aux (b i - embedMatrixSucc (a i)), hη i, hb j])
      have h2 : hsNorm (embedMatrixSucc (a i) * (b j - embedMatrixSucc (a j))) ≤ η :=
        (hsNorm_mul_left_le _ _).trans
          (by rw [opNorm_embedMatrixSucc]; nlinarith [opNorm_nonneg_aux (a i),
            hsNorm_nonneg_aux (b j - embedMatrixSucc (a j)), ha i, hη j])
      have h3 := hsNorm_sub_le_aux ((b i - embedMatrixSucc (a i)) * b j +
        embedMatrixSucc (a i) * (b j - embedMatrixSucc (a j))) (b k - embedMatrixSucc (a k))
      have h4 := hsNorm_add_le ((b i - embedMatrixSucc (a i)) * b j)
        (embedMatrixSucc (a i) * (b j - embedMatrixSucc (a j)))
      linarith [hη k]
  · refine hbridge (y • a i + z • a j - a k) (y • b i + z • b j - b k) ?_ ?_
    · have hy1 : ‖y‖ ≤ 1 := (le_max_left _ _).trans hyz
      have hz1 : ‖z‖ ≤ 1 := (le_max_right _ _).trans hyz
      have h1 : hsNorm (y • a i) ≤ 1 := by
        rw [hsNorm_smul]; nlinarith [norm_nonneg y, hsNorm_le_opNorm (a i), ha i]
      have h2 : hsNorm (z • a j) ≤ 1 := by
        rw [hsNorm_smul]; nlinarith [norm_nonneg z, hsNorm_le_opNorm (a j), ha j]
      linarith [hsNorm_sub_le_aux (y • a i + z • a j) (a k),
        hsNorm_add_le (y • a i) (z • a j), (hsNorm_le_opNorm (a k)).trans (ha k)]
    · have hy1 : ‖y‖ ≤ 1 := (le_max_left _ _).trans hyz
      have hz1 : ‖z‖ ≤ 1 := (le_max_right _ _).trans hyz
      rw [embedMatrixSucc_sub, embedMatrixSucc_add, embedMatrixSucc_smul, embedMatrixSucc_smul]
      have hsp : (y • b i + z • b j - b k) -
          (y • embedMatrixSucc (a i) + z • embedMatrixSucc (a j) - embedMatrixSucc (a k)) =
          y • (b i - embedMatrixSucc (a i)) + z • (b j - embedMatrixSucc (a j)) -
            (b k - embedMatrixSucc (a k)) := by rw [smul_sub, smul_sub]; abel
      rw [hsp]
      have h1 : hsNorm (y • (b i - embedMatrixSucc (a i))) ≤ η := by
        rw [hsNorm_smul]
        nlinarith [norm_nonneg y, hsNorm_nonneg_aux (b i - embedMatrixSucc (a i)), hη i]
      have h2 : hsNorm (z • (b j - embedMatrixSucc (a j))) ≤ η := by
        rw [hsNorm_smul]
        nlinarith [norm_nonneg z, hsNorm_nonneg_aux (b j - embedMatrixSucc (a j)), hη j]
      have h3 := hsNorm_sub_le_aux (y • (b i - embedMatrixSucc (a i)) +
        z • (b j - embedMatrixSucc (a j))) (b k - embedMatrixSucc (a k))
      have h4 := hsNorm_add_le (y • (b i - embedMatrixSucc (a i)))
        (z • (b j - embedMatrixSucc (a j)))
      linarith [hη k]
  · refine hbridge ((a i)ᴴ - a j) ((b i)ᴴ - b j) ?_ ?_
    · have h1 : hsNorm (a i)ᴴ ≤ 1 := by
        rw [hsNorm_star]; exact (hsNorm_le_opNorm (a i)).trans (ha i)
      linarith [hsNorm_sub_le_aux (a i)ᴴ (a j), (hsNorm_le_opNorm (a j)).trans (ha j)]
    · rw [embedMatrixSucc_sub, embedMatrixSucc_conjTranspose]
      have hsp : ((b i)ᴴ - b j) - ((embedMatrixSucc (a i))ᴴ - embedMatrixSucc (a j)) =
          (b i - embedMatrixSucc (a i))ᴴ - (b j - embedMatrixSucc (a j)) := by
        rw [Matrix.conjTranspose_sub]; abel
      rw [hsp]
      have htri := hsNorm_sub_le_aux (b i - embedMatrixSucc (a i))ᴴ (b j - embedMatrixSucc (a j))
      rw [hsNorm_star] at htri
      linarith [hη i, hη j, hsNorm_nonneg_aux (b i - embedMatrixSucc (a i))]
private def cornerDuplicatorStrategy (m : ℕ) (ε : ℝ)
    (hbd : 3 * Real.sqrt (2 / (m + 2 : ℝ)) + 3 / (m + 2 : ℝ) ≤ ε) :
    ∀ (k : ℕ) {r : ℕ} (a : Fin r → Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ)
      (b : Fin r → Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ), (∀ i, opNorm (a i) ≤ 1) →
      (∀ i, opNorm (b i) ≤ 1) →
      (∀ i, hsNorm (b i - embedMatrixSucc (a i)) ≤ Real.sqrt (2 / (m + 2 : ℝ))) →
      MatrixHSDuplicatorStrategy (m + 1) (m + 2) ε k a b
  | 0, _, a, b, ha, hb, hclose =>
    have hpay := cornerPayoff_of_close a b ha hb hclose
    MatrixNormDuplicatorStrategy.zero
      ⟨fun i ↦ (hpay.1 i).trans hbd, fun i j k ↦ (hpay.2.1 i j k).trans hbd,
       fun i j k y z hyz ↦ (hpay.2.2.1 i j k y z hyz).trans hbd,
       fun i j ↦ (hpay.2.2.2 i j).trans hbd⟩
  | k + 1, _, a, b, ha, hb, hclose =>
    have hz : hsNorm (0 : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ) = 0 := by
      rw [hsNorm_eq_sqrt_sum]; simp
    MatrixNormDuplicatorStrategy.succ embedMatrixSucc truncMatrixSucc
      (fun x hx ↦ by rw [opNorm_embedMatrixSucc]; exact hx)
      (fun y hy ↦ (opNorm_truncMatrixSucc_le y).trans hy)
      (fun x hx ↦ cornerDuplicatorStrategy m ε hbd k (Fin.snoc a x) (Fin.snoc b (embedMatrixSucc x))
        (forall_fin_snoc (fun z ↦ opNorm z ≤ 1) a x ha hx)
        (forall_fin_snoc (fun z ↦ opNorm z ≤ 1) b (embedMatrixSucc x) hb
          (by rw [opNorm_embedMatrixSucc]; exact hx))
        (forall_fin_snoc2 (fun u v ↦ hsNorm (v - embedMatrixSucc u) ≤ Real.sqrt (2 / (m + 2 : ℝ)))
          a b x (embedMatrixSucc x) hclose (by rw [sub_self, hz]; exact Real.sqrt_nonneg _)))
      (fun y hy ↦ cornerDuplicatorStrategy m ε hbd k (Fin.snoc a (truncMatrixSucc y)) (Fin.snoc b y)
        (forall_fin_snoc (fun z ↦ opNorm z ≤ 1) a (truncMatrixSucc y) ha
          ((opNorm_truncMatrixSucc_le y).trans hy))
        (forall_fin_snoc (fun z ↦ opNorm z ≤ 1) b y hb hy)
        (forall_fin_snoc2 (fun u v ↦ hsNorm (v - embedMatrixSucc u) ≤ Real.sqrt (2 / (m + 2 : ℝ)))
          a b (truncMatrixSucc y) y hclose (hsNorm_sub_embedMatrixSucc_truncMatrixSucc_le hy)))

/-- **Lemma 2.3**: for all `n` and `ε > 0`, Duplicator wins
`Γ_HS(M_{m+1}, M_{m+2}, n, ε)` for all sufficiently large `m`. -/
theorem duplicatorWins_matrixHS_succ (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℕ, ∀ m ≥ M, MatrixHSDuplicatorWins (m + 1) (m + 2) n ε := by
  let B : ℝ := max (2 / (ε / 6) ^ 2) (3 / (ε / 2))
  refine ⟨Nat.ceil B, fun m hm ↦ ?_⟩
  have hm_ge : B ≤ (m : ℝ) := (Nat.le_ceil B).trans (Nat.cast_le.mpr hm)
  have hm2_pos : (0 : ℝ) < (m + 2 : ℝ) := by positivity
  have hm2_ge : B ≤ (m + 2 : ℝ) := by linarith
  have h1 : 2 / (m + 2 : ℝ) ≤ (ε / 6) ^ 2 := by
    have hB1 : 2 / (ε / 6) ^ 2 ≤ (m + 2 : ℝ) := (le_max_left _ _).trans hm2_ge
    rw [div_le_iff₀ hm2_pos]; rw [div_le_iff₀ (by positivity)] at hB1; linarith
  have hrt : Real.sqrt (2 / (m + 2 : ℝ)) ≤ ε / 6 :=
    (Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq (by linarith))
  have h3 : 3 / (m + 2 : ℝ) ≤ ε / 2 := by
    have hB2 : 3 / (ε / 2) ≤ (m + 2 : ℝ) := (le_max_right _ _).trans hm2_ge
    rw [div_le_iff₀ hm2_pos]; rw [div_le_iff₀ (by positivity)] at hB2; linarith
  exact ⟨cornerDuplicatorStrategy m ε (by linarith) n ![] ![]
    (fun i ↦ Fin.elim0 i) (fun i ↦ Fin.elim0 i) (fun i ↦ Fin.elim0 i)⟩
/-- **Question 2.4**: given `n` and `ε > 0`, does there exist `M` such that
Duplicator wins `Γ_HS(M_{l+1}, M_{m+1}, n, ε)` whenever `min m l ≥ M`? -/
@[expose] def Question24 : Prop :=
  ∀ (n : ℕ) {ε : ℝ}, 0 < ε → ∃ M : ℕ, ∀ m l : ℕ,
    M ≤ min m l → MatrixHSDuplicatorWins (l + 1) (m + 1) n ε
/-- Definitional unfolding of `Question24`. -/
theorem question24_def : Question24 = (∀ (n : ℕ) {ε : ℝ}, 0 < ε → ∃ M : ℕ, ∀ m l : ℕ,
    M ≤ min m l → MatrixHSDuplicatorWins (l + 1) (m + 1) n ε) := rfl
/-- Logical characterization of `Question24`. -/
theorem question24_iff : Question24 ↔ ∀ (n : ℕ) {ε : ℝ}, 0 < ε → ∃ M : ℕ, ∀ m l : ℕ,
    M ≤ min m l → MatrixHSDuplicatorWins (l + 1) (m + 1) n ε := Iff.rfl
end HSSuccessorAndQuestion24
end Papers.arxiv_2511_07456
