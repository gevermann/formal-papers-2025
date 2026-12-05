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

public import Papers.arxiv_2511_07456.MatrixGames
public import PaperLib.GroupTheory.Sofic.MetricTheory

/-!
# Permutation Matrices, Symmetric Group Normalizer Games `Γ(S_m, S_l, n, ε)`, and Theorem 3.1

This module formalizes Section 3 (`\section{Normalizers}`) of Ilijas Farah,
*"Games in the matrix: Director's cut"* (`arXiv:2511.07456v1`).

## Main declarations

- **Permutation matrices & Hilbert--Schmidt distance identity**: `permMatrix`, `permMatrix_def`,
  `permMatrix_apply`, `permMatrix_one`, `permMatrix_mul`, `permMatrix_conjTranspose`,
  `permMatrix_mem_unitaryGroup`, `permMatrix_opNorm_le_one`, `permMatrix_opNorm_eq_one`,
  `hsNorm_permMatrix_sub`.
- **Symmetric group game `Γ(S_m, S_l, n, ε)` & equivalence of `(N2)` and `(N3)`**:
  `PermGamePayoff`, `PermGameDuplicatorStrategy`, `PermGameChallengerStrategy`,
  `PermGameDuplicatorWins`, `PermGameChallengerWins`, `PermGameHSPayoff`,
  `PermGameHSDuplicatorWins`, `PermGameHSChallengerWins`,
  `permGame_iff_permGameHS_of_small_eps`.
- **Continuous metric-group formulas & Theorem 3.1**:
  `challengerStrategy_of_formula_gap`, `challengerWins_permGame_of_sentence_gap`,
  `AlekseevThomTheorem55Hypothesis`, `alekseevThomTheorem55Hypothesis_iff`,
  `challengerWins_permGame_unbounded`, `permGameDuplicatorWins_three_witness`,
  `permGameChallengerWins_four_three_witness`, `permGame_iff_permGameHS_four_three_witness`.

## Source correspondence

- `games-in-the-matrix.tex` (`arXiv:2511.07456v1`),
  Section 3 (lines 398–434).
-/

public section

noncomputable section

open scoped Matrix

namespace Papers.arxiv_2511_07456

open Group

/-! ### 1. Permutation Matrices and Normalized Hilbert--Schmidt Distance -/

section PermutationMatrices

/-- Permutation matrix `P_π ∈ M_m(ℂ)` associated with `π : Equiv.Perm (Fin m)`, having `1` at
`(π j, j)` and `0` elsewhere so that `permMatrix (π * σ) = permMatrix π * permMatrix σ`. -/
@[expose] def permMatrix {m : ℕ} (π : Equiv.Perm (Fin m)) : Matrix (Fin m) (Fin m) ℂ :=
  Matrix.of fun i j : Fin m ↦ if i = π j then (1 : ℂ) else 0

/-- Definitional unfolding of `permMatrix`. -/
theorem permMatrix_def {m : ℕ} (π : Equiv.Perm (Fin m)) :
    permMatrix π = Matrix.of fun i j : Fin m ↦ if i = π j then (1 : ℂ) else 0 := rfl

/-- Entrywise formula for `permMatrix π`. -/
@[simp] theorem permMatrix_apply {m : ℕ} (π : Equiv.Perm (Fin m)) (i j : Fin m) :
    permMatrix π i j = if i = π j then (1 : ℂ) else 0 := rfl

/-- The identity permutation corresponds to the identity matrix `1_m`. -/
@[simp] theorem permMatrix_one {m : ℕ} :
    permMatrix (1 : Equiv.Perm (Fin m)) = 1 := by
  ext i j; rfl

/-- `permMatrix` is multiplicative: `P_{π σ} = P_π P_σ`. -/
@[simp] theorem permMatrix_mul {m : ℕ} (π σ : Equiv.Perm (Fin m)) :
    permMatrix (π * σ) = permMatrix π * permMatrix σ := by
  ext i j
  rw [permMatrix_apply, Matrix.mul_apply, Equiv.Perm.coe_mul, Function.comp_apply]
  rw [Finset.sum_eq_single (σ j)]
  · simp
  · intro r _ hr; simp [hr]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Conjugate transpose of `permMatrix π` equals `permMatrix π⁻¹`. -/
@[simp] theorem permMatrix_conjTranspose {m : ℕ} (π : Equiv.Perm (Fin m)) :
    (permMatrix π)ᴴ = permMatrix π⁻¹ := by
  ext i j
  simp only [Matrix.conjTranspose_apply, permMatrix_apply]
  by_cases hij : j = π i
  · have hij' : i = π⁻¹ j := (Equiv.eq_symm_apply π).mpr hij.symm
    rw [ite_eq_left hij, ite_eq_left hij', star_one]
  · have hij' : ¬ i = π⁻¹ j := fun h ↦ hij ((Equiv.eq_symm_apply π).mp h).symm
    rw [ite_eq_right hij, ite_eq_right hij', star_zero]

/-- Every permutation matrix `permMatrix π` is unitary. -/
theorem permMatrix_mem_unitary {m : ℕ} (π : Equiv.Perm (Fin m)) :
    permMatrix π ∈ Matrix.unitaryGroup (Fin m) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  calc (permMatrix π)ᴴ * permMatrix π
      = permMatrix π⁻¹ * permMatrix π := by rw [permMatrix_conjTranspose]
    _ = permMatrix (π⁻¹ * π) := (permMatrix_mul π⁻¹ π).symm
    _ = 1 := by rw [inv_mul_cancel, permMatrix_one]

/-- Every permutation matrix has operator norm at most `1`. -/
theorem permMatrix_opNorm_le_one {m : ℕ} (π : Equiv.Perm (Fin m)) :
    opNorm (permMatrix π) ≤ 1 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · open scoped Matrix.Norms.L2Operator in
    have h0 : opNorm (permMatrix π) = 0 := by
      rw [opNorm_def]; exact (norm_zero : ‖(0 : Matrix (Fin 0) (Fin 0) ℂ)‖ = 0)
    linarith
  · open scoped Matrix.Norms.L2Operator in
    have hsq : opNorm (permMatrix π) * opNorm (permMatrix π) = 1 := by
      calc opNorm (permMatrix π) * opNorm (permMatrix π)
          = opNorm ((permMatrix π)ᴴ * permMatrix π) :=
            (Matrix.l2_opNorm_conjTranspose_mul_self (permMatrix π)).symm
        _ = opNorm (1 : Matrix (Fin m) (Fin m) ℂ) := by
            rw [permMatrix_conjTranspose, ← permMatrix_mul, inv_mul_cancel, permMatrix_one]
        _ = 1 := opNorm_one hm
    have hnn : 0 ≤ opNorm (permMatrix π) := norm_nonneg _
    nlinarith

/-- For `0 < m`, every permutation matrix has operator norm `1`. -/
theorem permMatrix_opNorm_eq_one {m : ℕ} (hm : 0 < m) (π : Equiv.Perm (Fin m)) :
    opNorm (permMatrix π) = 1 := by
  have hle := permMatrix_opNorm_le_one π
  open scoped Matrix.Norms.L2Operator in
  have hsq : opNorm (permMatrix π) * opNorm (permMatrix π) = 1 := by
    calc opNorm (permMatrix π) * opNorm (permMatrix π)
        = opNorm ((permMatrix π)ᴴ * permMatrix π) :=
          (Matrix.l2_opNorm_conjTranspose_mul_self (permMatrix π)).symm
      _ = opNorm (1 : Matrix (Fin m) (Fin m) ℂ) := by
          rw [permMatrix_conjTranspose, ← permMatrix_mul, inv_mul_cancel, permMatrix_one]
      _ = 1 := opNorm_one hm
  have hnn : 0 ≤ opNorm (permMatrix π) := norm_nonneg _
  nlinarith

/-- Exact normalized Hilbert--Schmidt distance between permutation matrices:
`‖P_π - P_σ‖_HS = √(2 * d_H(π, σ))` (`games-in-the-matrix.tex` line 418). -/
theorem hsNorm_permMatrix_sub {m : ℕ} (π σ : Equiv.Perm (Fin m)) :
    hsNorm (permMatrix π - permMatrix σ) =
      Real.sqrt (2 * dist (HammingPerm.ofPerm π) (HammingPerm.ofPerm σ)) := by
  rw [hsNorm_eq_sqrt_sum, HammingPerm.dist_eq, HammingPerm.toPerm_ofPerm,
    HammingPerm.toPerm_ofPerm, Equiv.Perm.normHammingDist_eq_filter_card_div, Fintype.card_fin]
  congr 1
  rw [Finset.sum_comm]
  have hcol : ∀ j : Fin m,
      ∑ i : Fin m, ‖(permMatrix π - permMatrix σ) i j‖ ^ 2 =
        if π j ≠ σ j then (2 : ℝ) else 0 := fun j ↦ by
    by_cases hne : π j ≠ σ j
    · simp only [hne, ne_eq, not_false_eq_true, ↓reduceIte]
      have hsplit : ∑ i : Fin m, ‖(permMatrix π - permMatrix σ) i j‖ ^ 2 =
          ∑ i : Fin m, ((if i = π j then (1 : ℝ) else 0) + (if i = σ j then (1 : ℝ) else 0)) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp only [Matrix.sub_apply, permMatrix_apply]
        by_cases hi1 : i = π j
        · subst hi1; simp [hne]
        · by_cases hi2 : i = σ j
          · subst hi2; simp [hi1]
          · simp [hi1, hi2]
      rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
      simp; ring
    · push Not at hne
      simp only [hne, ne_eq, not_true_eq_false, ↓reduceIte]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      simp [hne]
  simp_rw [hcol]
  have hcount : (∑ j : Fin m, if π j ≠ σ j then (2 : ℝ) else 0) =
      2 * ((Finset.univ.filter fun j : Fin m ↦ π j ≠ σ j).card : ℝ) := by
    rw [Finset.sum_ite]; simp [mul_comm]
  rw [hcount]
  ring

end PermutationMatrices

/-! ### 2. Symmetric Group Game `Γ(S_m, S_l, n, ε)` and Equivalence of `(N2)` and `(N3)` -/

section SymmetricGroupGame

/-- Winning payoff condition `(N2)` for `Γ(S_m, S_l, n, ε)`:
`|d_H(a_i a_j, a_k) - d_H(b_i b_j, b_k)| < ε` for all `i, j, k`. -/
@[expose] def PermGamePayoff {m l r : ℕ}
    (a : Fin r → HammingPerm (Fin m)) (b : Fin r → HammingPerm (Fin l)) (ε : ℝ) : Prop :=
  ∀ i j k : Fin r, |dist (a i * a j) (a k) - dist (b i * b j) (b k)| < ε

/-- Definitional unfolding of `PermGamePayoff`. -/
theorem permGamePayoff_def {m l r : ℕ}
    (a : Fin r → HammingPerm (Fin m)) (b : Fin r → HammingPerm (Fin l)) (ε : ℝ) :
    PermGamePayoff a b ε =
      (∀ i j k : Fin r, |dist (a i * a j) (a k) - dist (b i * b j) (b k)| < ε) := rfl

/-- Logical characterization of `PermGamePayoff`. -/
theorem permGamePayoff_iff {m l r : ℕ}
    (a : Fin r → HammingPerm (Fin m)) (b : Fin r → HammingPerm (Fin l)) (ε : ℝ) :
    PermGamePayoff a b ε ↔
      ∀ i j k : Fin r, |dist (a i * a j) (a k) - dist (b i * b j) (b k)| < ε := Iff.rfl

/-- Inductive winning strategy for Duplicator in `Γ(S_m, S_l, n, ε)`. -/
inductive PermGameDuplicatorStrategy (m l : ℕ) (ε : ℝ) :
    ℕ → {r : ℕ} → (Fin r → HammingPerm (Fin m)) →
    (Fin r → HammingPerm (Fin l)) → Type where
  /-- At round `0`, Duplicator wins iff `PermGamePayoff` holds. -/
  | zero {r : ℕ} {a : Fin r → HammingPerm (Fin m)}
      {b : Fin r → HammingPerm (Fin l)} (h : PermGamePayoff a b ε) :
      PermGameDuplicatorStrategy m l ε 0 a b
  /-- At round `k + 1`, Duplicator gives `forth` and `back` responses with continuations. -/
  | succ {k r : ℕ} {a : Fin r → HammingPerm (Fin m)}
      {b : Fin r → HammingPerm (Fin l)}
      (forth : HammingPerm (Fin m) → HammingPerm (Fin l))
      (back : HammingPerm (Fin l) → HammingPerm (Fin m))
      (fcont : ∀ x, PermGameDuplicatorStrategy m l ε k (Fin.snoc a x) (Fin.snoc b (forth x)))
      (bcont : ∀ y, PermGameDuplicatorStrategy m l ε k (Fin.snoc a (back y)) (Fin.snoc b y)) :
      PermGameDuplicatorStrategy m l ε (k + 1) a b

/-- Inductive winning strategy for Challenger in `Γ(S_m, S_l, n, ε)`. -/
inductive PermGameChallengerStrategy (m l : ℕ) (ε : ℝ) :
    ℕ → {r : ℕ} → (Fin r → HammingPerm (Fin m)) →
    (Fin r → HammingPerm (Fin l)) → Type where
  /-- At round `0`, Challenger wins iff `PermGamePayoff` fails. -/
  | zero {r : ℕ} {a : Fin r → HammingPerm (Fin m)}
      {b : Fin r → HammingPerm (Fin l)} (h : ¬ PermGamePayoff a b ε) :
      PermGameChallengerStrategy m l ε 0 a b
  /-- Challenger plays `x ∈ S_m` and wins against every reply `y ∈ S_l`. -/
  | left {k r : ℕ} {a : Fin r → HammingPerm (Fin m)}
      {b : Fin r → HammingPerm (Fin l)} (x : HammingPerm (Fin m))
      (cont : ∀ y : HammingPerm (Fin l),
        PermGameChallengerStrategy m l ε k (Fin.snoc a x) (Fin.snoc b y)) :
      PermGameChallengerStrategy m l ε (k + 1) a b
  /-- Challenger plays `y ∈ S_l` and wins against every reply `x ∈ S_m`. -/
  | right {k r : ℕ} {a : Fin r → HammingPerm (Fin m)}
      {b : Fin r → HammingPerm (Fin l)} (y : HammingPerm (Fin l))
      (cont : ∀ x : HammingPerm (Fin m),
        PermGameChallengerStrategy m l ε k (Fin.snoc a x) (Fin.snoc b y)) :
      PermGameChallengerStrategy m l ε (k + 1) a b

/-- Duplicator wins the `n`-round symmetric group game `Γ(S_m, S_l, n, ε)`. -/
@[expose] def PermGameDuplicatorWins (m l n : ℕ) (ε : ℝ) : Prop :=
  Nonempty (PermGameDuplicatorStrategy m l ε n ![] ![])

/-- Definitional unfolding of `PermGameDuplicatorWins`. -/
theorem permGameDuplicatorWins_def (m l n : ℕ) (ε : ℝ) :
    PermGameDuplicatorWins m l n ε =
      Nonempty (PermGameDuplicatorStrategy m l ε n ![] ![]) := rfl

/-- Challenger wins the `n`-round symmetric group game `Γ(S_m, S_l, n, ε)`. -/
@[expose] def PermGameChallengerWins (m l n : ℕ) (ε : ℝ) : Prop :=
  Nonempty (PermGameChallengerStrategy m l ε n ![] ![])

/-- Definitional unfolding of `PermGameChallengerWins`. -/
theorem permGameChallengerWins_def (m l n : ℕ) (ε : ℝ) :
    PermGameChallengerWins m l n ε =
      Nonempty (PermGameChallengerStrategy m l ε n ![] ![]) := rfl

private theorem pitPermGameStrategies {m l : ℕ} {ε : ℝ}
    {k r : ℕ} {a : Fin r → HammingPerm (Fin m)} {b : Fin r → HammingPerm (Fin l)}
    (ds : PermGameDuplicatorStrategy m l ε k a b)
    (cs : PermGameChallengerStrategy m l ε k a b) : False :=
  match k, r, a, b, ds, cs with
  | 0, _, _, _, .zero h, .zero hn => hn h
  | _ + 1, _, _, _, .succ forth _ fcont _, .left x cont =>
    pitPermGameStrategies (fcont x) (cont (forth x))
  | _ + 1, _, _, _, .succ _ back _ bcont, .right y cont =>
    pitPermGameStrategies (bcont y) (cont (back y))

/-- Duplicator and Challenger cannot both win `Γ(S_m, S_l, n, ε)`. -/
theorem not_permGameDuplicatorWins_and_challengerWins (m l n : ℕ) (ε : ℝ) :
    ¬ (PermGameDuplicatorWins m l n ε ∧ PermGameChallengerWins m l n ε) := by
  rintro ⟨⟨ds⟩, ⟨cs⟩⟩; exact pitPermGameStrategies ds cs

/-- Alternative Hilbert--Schmidt payoff condition `(N3)` (`games-in-the-matrix.tex` line 421):
`|‖P_{a_i} P_{a_j} - P_{a_k}‖_HS - ‖P_{b_i} P_{b_j} - P_{b_k}‖_HS| < ε` for all `i, j, k`. -/
def PermGameHSPayoff {m l r : ℕ}
    (a : Fin r → HammingPerm (Fin m)) (b : Fin r → HammingPerm (Fin l)) (ε : ℝ) : Prop :=
  ∀ i j k : Fin r,
    |hsNorm (permMatrix (a i).toPerm * permMatrix (a j).toPerm - permMatrix (a k).toPerm) -
      hsNorm (permMatrix (b i).toPerm * permMatrix (b j).toPerm - permMatrix (b k).toPerm)| < ε

/-- Inductive winning strategy for Duplicator under payoff `(N3)`. -/
inductive PermGameHSDuplicatorStrategy (m l : ℕ) (ε : ℝ) :
    ℕ → {r : ℕ} → (Fin r → HammingPerm (Fin m)) →
    (Fin r → HammingPerm (Fin l)) → Type where
  /-- At round `0`, Duplicator wins iff `PermGameHSPayoff` holds. -/
  | zero {r : ℕ} {a : Fin r → HammingPerm (Fin m)}
      {b : Fin r → HammingPerm (Fin l)} (h : PermGameHSPayoff a b ε) :
      PermGameHSDuplicatorStrategy m l ε 0 a b
  /-- At round `k + 1`, Duplicator gives `forth` and `back` responses with continuations. -/
  | succ {k r : ℕ} {a : Fin r → HammingPerm (Fin m)}
      {b : Fin r → HammingPerm (Fin l)}
      (forth : HammingPerm (Fin m) → HammingPerm (Fin l))
      (back : HammingPerm (Fin l) → HammingPerm (Fin m))
      (fcont : ∀ x, PermGameHSDuplicatorStrategy m l ε k (Fin.snoc a x) (Fin.snoc b (forth x)))
      (bcont : ∀ y, PermGameHSDuplicatorStrategy m l ε k (Fin.snoc a (back y)) (Fin.snoc b y)) :
      PermGameHSDuplicatorStrategy m l ε (k + 1) a b

/-- Inductive winning strategy for Challenger under payoff `(N3)`. -/
inductive PermGameHSChallengerStrategy (m l : ℕ) (ε : ℝ) :
    ℕ → {r : ℕ} → (Fin r → HammingPerm (Fin m)) →
    (Fin r → HammingPerm (Fin l)) → Type where
  /-- At round `0`, Challenger wins iff `PermGameHSPayoff` fails. -/
  | zero {r : ℕ} {a : Fin r → HammingPerm (Fin m)}
      {b : Fin r → HammingPerm (Fin l)} (h : ¬ PermGameHSPayoff a b ε) :
      PermGameHSChallengerStrategy m l ε 0 a b
  /-- Challenger plays `x ∈ S_m` and wins against every reply `y ∈ S_l`. -/
  | left {k r : ℕ} {a : Fin r → HammingPerm (Fin m)}
      {b : Fin r → HammingPerm (Fin l)} (x : HammingPerm (Fin m))
      (cont : ∀ y : HammingPerm (Fin l),
        PermGameHSChallengerStrategy m l ε k (Fin.snoc a x) (Fin.snoc b y)) :
      PermGameHSChallengerStrategy m l ε (k + 1) a b
  /-- Challenger plays `y ∈ S_l` and wins against every reply `x ∈ S_m`. -/
  | right {k r : ℕ} {a : Fin r → HammingPerm (Fin m)}
      {b : Fin r → HammingPerm (Fin l)} (y : HammingPerm (Fin l))
      (cont : ∀ x : HammingPerm (Fin m),
        PermGameHSChallengerStrategy m l ε k (Fin.snoc a x) (Fin.snoc b y)) :
      PermGameHSChallengerStrategy m l ε (k + 1) a b

/-- Duplicator wins the `n`-round game with payoff `(N3)`. -/
def PermGameHSDuplicatorWins (m l n : ℕ) (ε : ℝ) : Prop :=
  Nonempty (PermGameHSDuplicatorStrategy m l ε n ![] ![])

/-- Challenger wins the `n`-round game with payoff `(N3)`. -/
def PermGameHSChallengerWins (m l n : ℕ) (ε : ℝ) : Prop :=
  Nonempty (PermGameHSChallengerStrategy m l ε n ![] ![])

private def mapPermDupStrategy {m l : ℕ} {ε₁ ε₂ : ℝ}
    (himp : ∀ {r : ℕ} (a : Fin r → HammingPerm (Fin m)) (b : Fin r → HammingPerm (Fin l)),
      PermGamePayoff a b ε₁ → PermGameHSPayoff a b ε₂) :
    ∀ {k r : ℕ} {a : Fin r → HammingPerm (Fin m)} {b : Fin r → HammingPerm (Fin l)},
      PermGameDuplicatorStrategy m l ε₁ k a b → PermGameHSDuplicatorStrategy m l ε₂ k a b
  | 0, _, a, b, .zero h => .zero (himp a b h)
  | _ + 1, _, _, _, .succ forth back fcont bcont =>
    .succ forth back (fun x ↦ mapPermDupStrategy himp (fcont x))
      (fun y ↦ mapPermDupStrategy himp (bcont y))

private def mapPermDupStrategyInv {m l : ℕ} {ε₁ ε₂ : ℝ}
    (himp : ∀ {r : ℕ} (a : Fin r → HammingPerm (Fin m)) (b : Fin r → HammingPerm (Fin l)),
      PermGameHSPayoff a b ε₁ → PermGamePayoff a b ε₂) :
    ∀ {k r : ℕ} {a : Fin r → HammingPerm (Fin m)} {b : Fin r → HammingPerm (Fin l)},
      PermGameHSDuplicatorStrategy m l ε₁ k a b → PermGameDuplicatorStrategy m l ε₂ k a b
  | 0, _, a, b, .zero h => .zero (himp a b h)
  | _ + 1, _, _, _, .succ forth back fcont bcont =>
    .succ forth back (fun x ↦ mapPermDupStrategyInv himp (fcont x))
      (fun y ↦ mapPermDupStrategyInv himp (bcont y))

private def mapPermChalStrategy {m l : ℕ} {ε₁ ε₂ : ℝ}
    (himp : ∀ {r : ℕ} (a : Fin r → HammingPerm (Fin m)) (b : Fin r → HammingPerm (Fin l)),
      PermGameHSPayoff a b ε₂ → PermGamePayoff a b ε₁) :
    ∀ {k r : ℕ} {a : Fin r → HammingPerm (Fin m)} {b : Fin r → HammingPerm (Fin l)},
      PermGameChallengerStrategy m l ε₁ k a b → PermGameHSChallengerStrategy m l ε₂ k a b
  | 0, _, a, b, .zero h => .zero (fun h2 ↦ h (himp a b h2))
  | _ + 1, _, _, _, .left x cont => .left x (fun y ↦ mapPermChalStrategy himp (cont y))
  | _ + 1, _, _, _, .right y cont => .right y (fun x ↦ mapPermChalStrategy himp (cont x))

private def mapPermChalStrategyInv {m l : ℕ} {ε₁ ε₂ : ℝ}
    (himp : ∀ {r : ℕ} (a : Fin r → HammingPerm (Fin m)) (b : Fin r → HammingPerm (Fin l)),
      PermGamePayoff a b ε₂ → PermGameHSPayoff a b ε₁) :
    ∀ {k r : ℕ} {a : Fin r → HammingPerm (Fin m)} {b : Fin r → HammingPerm (Fin l)},
      PermGameHSChallengerStrategy m l ε₁ k a b → PermGameChallengerStrategy m l ε₂ k a b
  | 0, _, a, b, .zero h => .zero (fun h2 ↦ h (himp a b h2))
  | _ + 1, _, _, _, .left x cont => .left x (fun y ↦ mapPermChalStrategyInv himp (cont y))
  | _ + 1, _, _, _, .right y cont => .right y (fun x ↦ mapPermChalStrategyInv himp (cont x))

/-- **Equivalence of `(N2)` and `(N3)`** (`games-in-the-matrix.tex` lines 418–422): for fixed
`m, l, n` and all sufficiently small `ε > 0`, replacing `(N2)` by `(N3)` leaves the outcomes for
both Duplicator and Challenger unchanged. -/
theorem permGame_iff_permGameHS_of_small_eps (m l n : ℕ) :
    ∃ ε₀ > 0, ∀ {ε : ℝ}, 0 < ε → ε ≤ ε₀ →
      (PermGameDuplicatorWins m l n ε ↔ PermGameHSDuplicatorWins m l n ε) ∧
      (PermGameChallengerWins m l n ε ↔ PermGameHSChallengerWins m l n ε) := by
  let Dm : Finset ℝ := (Finset.Icc 0 m).image fun c : ℕ ↦ (c : ℝ) / (m : ℝ)
  let Dl : Finset ℝ := (Finset.Icc 0 l).image fun d : ℕ ↦ (d : ℝ) / (l : ℝ)
  let P : Finset (ℝ × ℝ) := Dm ×ˢ Dl
  let G : Finset ℝ :=
    (P.image fun p ↦ |p.1 - p.2|) ∪ (P.image fun p ↦ |Real.sqrt (2 * p.1) - Real.sqrt (2 * p.2)|)
  let Gpos : Finset ℝ := G.filter fun x ↦ 0 < x
  let ε₀ : ℝ := if h : Gpos.Nonempty then Gpos.min' h else 1
  have hε₀ : 0 < ε₀ := by
    dsimp [ε₀]; split_ifs with h
    · exact (Finset.lt_min'_iff Gpos h).mpr fun x hx ↦ (Finset.mem_filter.mp hx).2
    · exact zero_lt_one
  refine ⟨ε₀, hε₀, fun {ε} hε0 hε ↦ ?_⟩
  have hmem_Dm : ∀ x y : HammingPerm (Fin m), dist x y ∈ Dm := fun x y ↦ by
    rw [HammingPerm.dist_eq, Equiv.Perm.normHammingDist_eq_hammingDist_div, Fintype.card_fin]
    refine Finset.mem_image.mpr ⟨hammingDist ⇑x.toPerm ⇑y.toPerm, ?_, rfl⟩
    refine Finset.mem_Icc.mpr ⟨Nat.zero_le _, ?_⟩
    have hle : hammingDist ⇑x.toPerm ⇑y.toPerm ≤ Fintype.card (Fin m) :=
      hammingDist_le_card_fintype
    rwa [Fintype.card_fin] at hle
  have hmem_Dl : ∀ x y : HammingPerm (Fin l), dist x y ∈ Dl := fun x y ↦ by
    rw [HammingPerm.dist_eq, Equiv.Perm.normHammingDist_eq_hammingDist_div, Fintype.card_fin]
    refine Finset.mem_image.mpr ⟨hammingDist ⇑x.toPerm ⇑y.toPerm, ?_, rfl⟩
    refine Finset.mem_Icc.mpr ⟨Nat.zero_le _, ?_⟩
    have hle : hammingDist ⇑x.toPerm ⇑y.toPerm ≤ Fintype.card (Fin l) :=
      hammingDist_le_card_fintype
    rwa [Fintype.card_fin] at hle
  have hpay_iff : ∀ {r : ℕ} (a : Fin r → HammingPerm (Fin m))
      (b : Fin r → HammingPerm (Fin l)),
      PermGamePayoff a b ε ↔ PermGameHSPayoff a b ε := by
    intro r a b
    have hhs_eq : ∀ i j k : Fin r,
        |hsNorm (permMatrix (a i).toPerm * permMatrix (a j).toPerm - permMatrix (a k).toPerm) -
          hsNorm (permMatrix (b i).toPerm * permMatrix (b j).toPerm - permMatrix (b k).toPerm)| =
        |Real.sqrt (2 * dist (a i * a j) (a k)) - Real.sqrt (2 * dist (b i * b j) (b k))| := by
      intro i j k
      rw [← permMatrix_mul, ← permMatrix_mul, ← HammingPerm.toPerm_mul, ← HammingPerm.toPerm_mul,
        hsNorm_permMatrix_sub, hsNorm_permMatrix_sub]
      simp only [HammingPerm.ofPerm_toPerm]
    refine ⟨fun h i j k ↦ ?_, fun h i j k ↦ ?_⟩
    · rw [hhs_eq]
      have h1 := h i j k
      have heq : dist (a i * a j) (a k) = dist (b i * b j) (b k) := by
        by_contra hne
        have hpos : 0 < |dist (a i * a j) (a k) - dist (b i * b j) (b k)| :=
          abs_sub_pos.mpr hne
        have hmemG : |dist (a i * a j) (a k) - dist (b i * b j) (b k)| ∈ Gpos := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_union_left _ ?_, hpos⟩
          exact Finset.mem_image.mpr ⟨(dist (a i * a j) (a k), dist (b i * b j) (b k)),
            Finset.mem_product.mpr ⟨hmem_Dm _ _, hmem_Dl _ _⟩, rfl⟩
        have hne_emp : Gpos.Nonempty := ⟨_, hmemG⟩
        have hε₀_eq : ε₀ = Gpos.min' hne_emp := by dsimp [ε₀]; split_ifs; rfl
        have hmin : ε₀ ≤ |dist (a i * a j) (a k) - dist (b i * b j) (b k)| :=
          hε₀_eq ▸ Finset.min'_le _ _ hmemG
        linarith
      simp [heq, hε0]
    · have h1 := h i j k
      rw [hhs_eq] at h1
      have heq_rt : Real.sqrt (2 * dist (a i * a j) (a k)) =
          Real.sqrt (2 * dist (b i * b j) (b k)) := by
        by_contra hne
        have hpos : 0 < |Real.sqrt (2 * dist (a i * a j) (a k)) -
            Real.sqrt (2 * dist (b i * b j) (b k))| := abs_sub_pos.mpr hne
        have hmemG : |Real.sqrt (2 * dist (a i * a j) (a k)) -
            Real.sqrt (2 * dist (b i * b j) (b k))| ∈ Gpos := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_union_right _ ?_, hpos⟩
          exact Finset.mem_image.mpr ⟨(dist (a i * a j) (a k), dist (b i * b j) (b k)),
            Finset.mem_product.mpr ⟨hmem_Dm _ _, hmem_Dl _ _⟩, rfl⟩
        have hne_emp : Gpos.Nonempty := ⟨_, hmemG⟩
        have hε₀_eq : ε₀ = Gpos.min' hne_emp := by dsimp [ε₀]; split_ifs; rfl
        have hmin : ε₀ ≤ |Real.sqrt (2 * dist (a i * a j) (a k)) -
            Real.sqrt (2 * dist (b i * b j) (b k))| :=
          hε₀_eq ▸ Finset.min'_le _ _ hmemG
        linarith
      have hsq := congrArg (· ^ 2) heq_rt
      rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)] at hsq
      have heq : dist (a i * a j) (a k) = dist (b i * b j) (b k) := by linarith
      simp [heq, hε0]
  exact ⟨⟨fun ⟨s⟩ ↦ ⟨mapPermDupStrategy (fun a b h ↦ (hpay_iff a b).mp h) s⟩,
          fun ⟨s⟩ ↦ ⟨mapPermDupStrategyInv (fun a b h ↦ (hpay_iff a b).mpr h) s⟩⟩,
         ⟨fun ⟨s⟩ ↦ ⟨mapPermChalStrategy (fun a b h ↦ (hpay_iff a b).mpr h) s⟩,
          fun ⟨s⟩ ↦ ⟨mapPermChalStrategyInv (fun a b h ↦ (hpay_iff a b).mp h) s⟩⟩⟩

end SymmetricGroupGame

/-! ### 3. Continuous Metric-Group Formulas and Theorem 3.1 -/

section ContinuousLogicAndTheorem31

private def PermGameChallengerStrategy.mono_eps {m l : ℕ} {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) :
    ∀ {k r : ℕ} {a : Fin r → HammingPerm (Fin m)} {b : Fin r → HammingPerm (Fin l)},
      PermGameChallengerStrategy m l ε₂ k a b → PermGameChallengerStrategy m l ε₁ k a b
  | 0, _, _, _, .zero h => .zero fun h1 ↦ h fun i j k ↦ (h1 i j k).trans_le hε
  | _ + 1, _, _, _, .left x cont => .left x fun y ↦ (cont y).mono_eps hε
  | _ + 1, _, _, _, .right y cont => .right y fun x ↦ (cont x).mono_eps hε

private def PermGameChallengerStrategy.pad_rounds {m l : ℕ} {ε : ℝ} :
    ∀ {k₁ k₂ r : ℕ} {a : Fin r → HammingPerm (Fin m)} {b : Fin r → HammingPerm (Fin l)},
      k₁ ≤ k₂ → PermGameChallengerStrategy m l ε k₁ a b → PermGameChallengerStrategy m l ε k₂ a b
  | 0, 0, _, _, _, _, cs => cs
  | 0, k₂ + 1, _, _, _, _, .zero h =>
    .left 1 fun _ ↦
      (PermGameChallengerStrategy.zero fun hpay ↦ h fun i j k ↦ by
        simpa [Fin.snoc_castSucc] using hpay i.castSucc j.castSucc k.castSucc).pad_rounds
        (Nat.zero_le k₂)
  | _ + 1, 0, _, _, _, hk, _ => (Nat.not_succ_le_zero _ hk).elim
  | k₁ + 1, k₂ + 1, _, _, _, hk, .left x cont =>
    .left x fun y ↦ (cont y).pad_rounds (Nat.succ_le_succ_iff.mp hk)
  | k₁ + 1, k₂ + 1, _, _, _, hk, .right y cont =>
    .right y fun x ↦ (cont x).pad_rounds (Nat.succ_le_succ_iff.mp hk)

private def PermGameChallengerStrategy.reindex {m l : ℕ} {ε : ℝ} :
    ∀ {k r r' : ℕ} (e : Fin r ≃ Fin r')
      {a' : Fin r' → HammingPerm (Fin m)} {b' : Fin r' → HammingPerm (Fin l)},
      PermGameChallengerStrategy m l ε k (a' ∘ e) (b' ∘ e) →
        PermGameChallengerStrategy m l ε k a' b'
  | 0, _, _, e, _, _, .zero h =>
    .zero fun hpay ↦ h fun i j k ↦ by simpa using hpay (e i) (e j) (e k)
  | k + 1, r, r', e, a', b', .left x cont =>
    .left x fun y ↦ by
      let e' : Fin (r + 1) ≃ Fin (r' + 1) :=
        { toFun := Fin.lastCases (Fin.last r') fun i ↦ (e i).castSucc
          invFun := Fin.lastCases (Fin.last r) fun j ↦ (e.symm j).castSucc
          left_inv := Fin.lastCases (by simp) (fun i ↦ by simp)
          right_inv := Fin.lastCases (by simp) (fun j ↦ by simp) }
      have ha : (Fin.snoc a' x) ∘ e' = Fin.snoc (a' ∘ e) x := by
        ext i; refine Fin.lastCases ?_ (fun i ↦ ?_) i <;> simp [e']
      have hb : (Fin.snoc b' y) ∘ e' = Fin.snoc (b' ∘ e) y := by
        ext i; refine Fin.lastCases ?_ (fun i ↦ ?_) i <;> simp [e']
      have hc : PermGameChallengerStrategy m l ε k ((Fin.snoc a' x) ∘ e')
          ((Fin.snoc b' y) ∘ e') := by rw [ha, hb]; exact cont y
      exact hc.reindex e'
  | k + 1, r, r', e, a', b', .right y cont =>
    .right y fun x ↦ by
      let e' : Fin (r + 1) ≃ Fin (r' + 1) :=
        { toFun := Fin.lastCases (Fin.last r') fun i ↦ (e i).castSucc
          invFun := Fin.lastCases (Fin.last r) fun j ↦ (e.symm j).castSucc
          left_inv := Fin.lastCases (by simp) (fun i ↦ by simp)
          right_inv := Fin.lastCases (by simp) (fun j ↦ by simp) }
      have ha : (Fin.snoc a' x) ∘ e' = Fin.snoc (a' ∘ e) x := by
        ext i; refine Fin.lastCases ?_ (fun i ↦ ?_) i <;> simp [e']
      have hb : (Fin.snoc b' y) ∘ e' = Fin.snoc (b' ∘ e) y := by
        ext i; refine Fin.lastCases ?_ (fun i ↦ ?_) i <;> simp [e']
      have hc : PermGameChallengerStrategy m l ε k ((Fin.snoc a' x) ∘ e')
          ((Fin.snoc b' y) ∘ e') := by rw [ha, hb]; exact cont x
      exact hc.reindex e'

private def termCastSucc {r : ℕ} : MetricGroupTerm r → MetricGroupTerm (r + 1)
  | .var k => .var k.castSucc
  | .one => .one
  | .mul t₁ t₂ => .mul (termCastSucc t₁) (termCastSucc t₂)
  | .inv t => .inv (termCastSucc t)

private lemma termCastSucc_eval {r : ℕ} (G : Type*) [Group G] (a : Fin r → G) (x : G)
    (t : MetricGroupTerm r) :
    (termCastSucc t).eval G (Fin.snoc a x) = t.eval G a := by
  induction t with
  | var k => simp [termCastSucc]
  | one => rfl
  | mul _ _ ih₁ ih₂ => simp [termCastSucc, ih₁, ih₂]
  | inv _ ih => simp [termCastSucc, ih]

private def termSize {r : ℕ} : MetricGroupTerm r → ℕ
  | .var _ => 0
  | .one => 1
  | .mul t₁ t₂ => termSize t₁ + termSize t₂ + 2
  | .inv t => termSize t + 1

private lemma termSize_castSucc {r : ℕ} (t : MetricGroupTerm r) :
    termSize (termCastSucc t) = termSize t := by
  induction t with
  | var _ => rfl
  | one => rfl
  | mul _ _ ih₁ ih₂ => simp [termCastSucc, termSize, ih₁, ih₂]
  | inv _ ih => simp [termCastSucc, termSize, ih]

private lemma termDist_var_var {r : ℕ} (i j : Fin r) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (k : ℕ) (ε : ℝ), 0 < ε ∧ ∀ {m l : ℕ}
      (a : Fin r → HammingPerm (Fin m)) (b : Fin r → HammingPerm (Fin l)),
      δ < |dist (a i) (a j) - dist (b i) (b j)| →
        Nonempty (PermGameChallengerStrategy m l ε k a b) := by
  refine ⟨1, δ / 3, by positivity, fun {m l} a b hgap ↦ ?_⟩
  refine ⟨.left 1 fun y ↦ .zero fun hpay ↦ ?_⟩
  let a' : Fin (r + 1) → HammingPerm (Fin m) := Fin.snoc a 1
  let b' : Fin (r + 1) → HammingPerm (Fin l) := Fin.snoc b y
  have hy1 : dist y 1 < δ / 3 := by
    have h := hpay (Fin.last r) (Fin.last r) (Fin.last r)
    have h1 : dist (a' (Fin.last r) * a' (Fin.last r)) (a' (Fin.last r)) = 0 := by
      simp [a']
    have h2 : dist (b' (Fin.last r) * b' (Fin.last r)) (b' (Fin.last r)) = dist y 1 := by
      have hmul := IsBiInvariantBoundedMetric.dist_mul_left y y 1
      simpa [b'] using hmul
    rw [h1, h2, zero_sub, abs_neg, abs_of_nonneg dist_nonneg] at h
    exact h
  have hij : |dist (a i) (a j) - dist (b i * y) (b j)| < δ / 3 := by
    have h := hpay i.castSucc (Fin.last r) j.castSucc
    simpa [a', b'] using h
  have htri1 := dist_triangle (b i * y) (b i) (b j)
  have htri2 := dist_triangle (b i) (b i * y) (b j)
  have hby : dist (b i * y) (b i) = dist y 1 := by
    have hmul := IsBiInvariantBoundedMetric.dist_mul_left (b i) y 1
    simpa using hmul
  rw [hby] at htri1
  rw [dist_comm (b i) (b i * y), hby] at htri2
  have habs := abs_sub_le (dist (a i) (a j)) (dist (b i * y) (b j)) (dist (b i) (b j))
  have habs2 : |dist (b i * y) (b j) - dist (b i) (b j)| ≤ dist y 1 :=
    abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  linarith

private lemma challengerStrategy_of_term_dist_aux :
    ∀ (N : ℕ) {r : ℕ} (t₁ t₂ : MetricGroupTerm r),
      termSize t₁ + termSize t₂ ≤ N →
      ∀ {δ : ℝ}, 0 < δ →
        ∃ (k : ℕ) (ε : ℝ), 0 < ε ∧ ∀ {m l : ℕ}
          (a : Fin r → HammingPerm (Fin m)) (b : Fin r → HammingPerm (Fin l)),
          δ < |dist (t₁.eval (HammingPerm (Fin m)) a) (t₂.eval (HammingPerm (Fin m)) a) -
            dist (t₁.eval (HammingPerm (Fin l)) b) (t₂.eval (HammingPerm (Fin l)) b)| →
            Nonempty (PermGameChallengerStrategy m l ε k a b) := by
  intro N
  induction N with
  | zero =>
    intro r t₁ t₂ hN δ hδ
    cases t₁ with
    | var i =>
      cases t₂ with
      | var j => exact termDist_var_var i j hδ
      | one => simp [termSize] at hN
      | mul _ _ => simp [termSize] at hN
      | inv _ => simp [termSize] at hN
    | one => simp [termSize] at hN
    | mul _ _ => simp [termSize] at hN
    | inv _ => simp [termSize] at hN
  | succ N ih =>
    have hreduce_left : ∀ {r : ℕ} (t₁ t₂ : MetricGroupTerm r),
        termSize t₁ + termSize t₂ ≤ N + 1 → 0 < termSize t₁ →
        ∀ {δ : ℝ}, 0 < δ →
          ∃ (k : ℕ) (ε : ℝ), 0 < ε ∧ ∀ {m l : ℕ}
            (a : Fin r → HammingPerm (Fin m)) (b : Fin r → HammingPerm (Fin l)),
            δ < |dist (t₁.eval (HammingPerm (Fin m)) a) (t₂.eval (HammingPerm (Fin m)) a) -
              dist (t₁.eval (HammingPerm (Fin l)) b) (t₂.eval (HammingPerm (Fin l)) b)| →
              Nonempty (PermGameChallengerStrategy m l ε k a b) := by
      intro r t₁ t₂ hN ht1 δ hδ
      cases t₁ with
      | var _ => simp [termSize] at ht1
      | one =>
        obtain ⟨k', ε', hε', hrec⟩ := ih (.var (Fin.last r)) (termCastSucc t₂)
          (by simp only [termSize, termSize_castSucc] at hN ⊢; omega) (half_pos hδ)
        refine ⟨k' + 1, min (δ / 6) ε', lt_min (by positivity) hε', fun {m l} a b hgap ↦ ?_⟩
        refine ⟨.left 1 fun y ↦ ?_⟩
        let a' : Fin (r + 1) → HammingPerm (Fin m) := Fin.snoc a 1
        let b' : Fin (r + 1) → HammingPerm (Fin l) := Fin.snoc b y
        by_cases hy : dist y 1 < δ / 2
        · have hsub : δ / 2 <
              |dist ((MetricGroupTerm.var (Fin.last r)).eval _ a')
                ((termCastSucc t₂).eval _ a') -
               dist ((MetricGroupTerm.var (Fin.last r)).eval _ b')
                ((termCastSucc t₂).eval _ b')| := by
            simp only [MetricGroupTerm.eval_var, termCastSucc_eval, a', b', Fin.snoc_last]
            simp only [MetricGroupTerm.eval_one] at hgap
            have h1 := dist_triangle y 1 (t₂.eval (HammingPerm (Fin l)) b)
            have h2 := dist_triangle 1 y (t₂.eval (HammingPerm (Fin l)) b)
            rw [dist_comm 1 y] at h2
            have hd : |dist y (t₂.eval _ b) - dist 1 (t₂.eval _ b)| ≤ dist y 1 :=
              abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
            have habs := abs_sub_le (dist 1 (t₂.eval _ a)) (dist y (t₂.eval _ b))
              (dist 1 (t₂.eval _ b))
            linarith
          exact (Classical.choice (hrec a' b' hsub)).mono_eps (min_le_right _ _)
        · push Not at hy
          refine (PermGameChallengerStrategy.zero fun hpay ↦ ?_).pad_rounds (Nat.zero_le k')
          have h := hpay (Fin.last r) (Fin.last r) (Fin.last r)
          have h1 : dist (a' (Fin.last r) * a' (Fin.last r)) (a' (Fin.last r)) = 0 := by
            simp [a']
          have h2 : dist (b' (Fin.last r) * b' (Fin.last r)) (b' (Fin.last r)) = dist y 1 := by
            have hmul := IsBiInvariantBoundedMetric.dist_mul_left y y 1
            simpa [b'] using hmul
          rw [h1, h2, zero_sub, abs_neg, abs_of_nonneg dist_nonneg] at h
          have hlt := h.trans_le (min_le_left _ _)
          linarith
      | inv s =>
        cases s with
        | var i =>
          obtain ⟨k', ε', hε', hrec⟩ := ih (.var (Fin.last (r + 1)))
            (termCastSucc (termCastSucc t₂))
            (by simp only [termSize, termSize_castSucc] at hN ⊢; omega) (half_pos hδ)
          refine ⟨k' + 2, min (δ / 8) ε', lt_min (by positivity) hε', fun {m l} a b hgap ↦ ?_⟩
          refine ⟨.left 1 fun y₁ ↦ .left (a i)⁻¹ fun y₂ ↦ ?_⟩
          let a₁ : Fin (r + 1) → HammingPerm (Fin m) := Fin.snoc a 1
          let b₁ : Fin (r + 1) → HammingPerm (Fin l) := Fin.snoc b y₁
          let a₂ : Fin (r + 2) → HammingPerm (Fin m) := Fin.snoc a₁ (a i)⁻¹
          let b₂ : Fin (r + 2) → HammingPerm (Fin l) := Fin.snoc b₁ y₂
          by_cases hy1 : dist y₁ 1 < δ / 8
          · by_cases hy2 : dist (b i * y₂) 1 < δ / 4
            · have hy2_inv : dist (b i)⁻¹ y₂ < δ / 4 := by
                have hmul := IsBiInvariantBoundedMetric.dist_mul_left (b i) (b i)⁻¹ y₂
                rw [mul_inv_cancel, dist_comm 1] at hmul
                linarith
              have hsub : δ / 2 <
                  |dist ((MetricGroupTerm.var (Fin.last (r + 1))).eval _ a₂)
                    ((termCastSucc (termCastSucc t₂)).eval _ a₂) -
                   dist ((MetricGroupTerm.var (Fin.last (r + 1))).eval _ b₂)
                    ((termCastSucc (termCastSucc t₂)).eval _ b₂)| := by
                dsimp only [a₂, b₂, a₁, b₁]
                simp only [MetricGroupTerm.eval_var, termCastSucc_eval, Fin.snoc_last]
                simp only [MetricGroupTerm.eval_inv, MetricGroupTerm.eval_var] at hgap
                have h1 := dist_triangle (b i)⁻¹ y₂ (t₂.eval (HammingPerm (Fin l)) b)
                have h2 := dist_triangle y₂ (b i)⁻¹ (t₂.eval (HammingPerm (Fin l)) b)
                rw [dist_comm y₂ (b i)⁻¹] at h2
                have hd : |dist y₂ (t₂.eval _ b) - dist (b i)⁻¹ (t₂.eval _ b)| ≤
                    dist (b i)⁻¹ y₂ :=
                  abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
                have habs := abs_sub_le (dist (a i)⁻¹ (t₂.eval _ a))
                  (dist y₂ (t₂.eval _ b)) (dist (b i)⁻¹ (t₂.eval _ b))
                linarith
              exact (Classical.choice (hrec a₂ b₂ hsub)).mono_eps (min_le_right _ _)
            · push Not at hy2
              refine (PermGameChallengerStrategy.zero fun hpay ↦ ?_).pad_rounds (Nat.zero_le k')
              have h := hpay i.castSucc.castSucc (Fin.last (r + 1)) (Fin.last r).castSucc
              have ha_eq : dist (a₂ i.castSucc.castSucc * a₂ (Fin.last (r + 1)))
                  (a₂ (Fin.last r).castSucc) = 0 := by
                simp [a₂, a₁]
              have hb_eq : dist (b₂ i.castSucc.castSucc * b₂ (Fin.last (r + 1)))
                  (b₂ (Fin.last r).castSucc) = dist (b i * y₂) y₁ := by
                simp [b₂, b₁]
              rw [ha_eq, hb_eq, zero_sub, abs_neg, abs_of_nonneg dist_nonneg] at h
              have hlt := h.trans_le (min_le_left _ _)
              have htri := dist_triangle (b i * y₂) y₁ 1
              linarith
          · push Not at hy1
            refine (PermGameChallengerStrategy.zero fun hpay ↦ ?_).pad_rounds (Nat.zero_le k')
            have h := hpay (Fin.last r).castSucc (Fin.last r).castSucc (Fin.last r).castSucc
            have ha_eq : dist (a₂ (Fin.last r).castSucc * a₂ (Fin.last r).castSucc)
                (a₂ (Fin.last r).castSucc) = 0 := by simp [a₂, a₁]
            have hb_eq : dist (b₂ (Fin.last r).castSucc * b₂ (Fin.last r).castSucc)
                (b₂ (Fin.last r).castSucc) = dist y₁ 1 := by
              have hmul := IsBiInvariantBoundedMetric.dist_mul_left y₁ y₁ 1
              simpa [b₂, b₁] using hmul
            rw [ha_eq, hb_eq, zero_sub, abs_neg, abs_of_nonneg dist_nonneg] at h
            have hlt := h.trans_le (min_le_left _ _)
            linarith
        | one =>
          obtain ⟨k', ε', hε', hrec⟩ := ih (.var (Fin.last r)) (termCastSucc t₂)
            (by simp only [termSize, termSize_castSucc] at hN ⊢; omega) (half_pos hδ)
          refine ⟨k' + 1, min (δ / 6) ε', lt_min (by positivity) hε', fun {m l} a b hgap ↦ ?_⟩
          refine ⟨.left 1 fun y ↦ ?_⟩
          let a' : Fin (r + 1) → HammingPerm (Fin m) := Fin.snoc a 1
          let b' : Fin (r + 1) → HammingPerm (Fin l) := Fin.snoc b y
          by_cases hy : dist y 1 < δ / 2
          · have hsub : δ / 2 <
                |dist ((MetricGroupTerm.var (Fin.last r)).eval _ a')
                  ((termCastSucc t₂).eval _ a') -
                 dist ((MetricGroupTerm.var (Fin.last r)).eval _ b')
                  ((termCastSucc t₂).eval _ b')| := by
              simp only [MetricGroupTerm.eval_var, termCastSucc_eval, a', b', Fin.snoc_last]
              simp only [MetricGroupTerm.eval_inv, MetricGroupTerm.eval_one, inv_one] at hgap
              have h1 := dist_triangle y 1 (t₂.eval (HammingPerm (Fin l)) b)
              have h2 := dist_triangle 1 y (t₂.eval (HammingPerm (Fin l)) b)
              rw [dist_comm 1 y] at h2
              have hd : |dist y (t₂.eval _ b) - dist 1 (t₂.eval _ b)| ≤ dist y 1 :=
                abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
              have habs := abs_sub_le (dist 1 (t₂.eval _ a)) (dist y (t₂.eval _ b))
                (dist 1 (t₂.eval _ b))
              linarith
            exact (Classical.choice (hrec a' b' hsub)).mono_eps (min_le_right _ _)
          · push Not at hy
            refine (PermGameChallengerStrategy.zero fun hpay ↦ ?_).pad_rounds (Nat.zero_le k')
            have h := hpay (Fin.last r) (Fin.last r) (Fin.last r)
            have h1 : dist (a' (Fin.last r) * a' (Fin.last r)) (a' (Fin.last r)) = 0 := by
              simp [a']
            have h2 : dist (b' (Fin.last r) * b' (Fin.last r)) (b' (Fin.last r)) = dist y 1 := by
              have hmul := IsBiInvariantBoundedMetric.dist_mul_left y y 1
              simpa [b'] using hmul
            rw [h1, h2, zero_sub, abs_neg, abs_of_nonneg dist_nonneg] at h
            have hlt := h.trans_le (min_le_left _ _)
            linarith
        | mul s₁ s₂ =>
          obtain ⟨k₁, ε₁, hε₁, hrec1⟩ :=
            ih (.mul (termCastSucc (termCastSucc s₁)) (termCastSucc (termCastSucc s₂)))
              (.var (Fin.last (r + 1)))
              (by simp only [termSize, termSize_castSucc] at hN ⊢; omega)
              (by positivity : 0 < δ / 4)
          obtain ⟨k₂, ε₂, hε₂, hrec2⟩ :=
            ih (.var (Fin.last (r + 2))) (termCastSucc (termCastSucc (termCastSucc t₂)))
              (by simp only [termSize, termSize_castSucc] at hN ⊢; omega) (half_pos hδ)
          refine ⟨max k₁ k₂ + 3, min (δ / 8) (min ε₁ ε₂),
            lt_min (by positivity) (lt_min hε₁ hε₂), fun {m l} a b hgap ↦ ?_⟩
          refine ⟨.left 1 fun y₁ ↦
            .left (s₁.eval (HammingPerm (Fin m)) a * s₂.eval (HammingPerm (Fin m)) a) fun y₂ ↦ ?_⟩
          let a₁ : Fin (r + 1) → HammingPerm (Fin m) := Fin.snoc a 1
          let b₁ : Fin (r + 1) → HammingPerm (Fin l) := Fin.snoc b y₁
          let a₂ : Fin (r + 2) → HammingPerm (Fin m) :=
            Fin.snoc a₁ (s₁.eval (HammingPerm (Fin m)) a * s₂.eval (HammingPerm (Fin m)) a)
          let b₂ : Fin (r + 2) → HammingPerm (Fin l) := Fin.snoc b₁ y₂
          by_cases hy1 : dist y₁ 1 < δ / 8
          · by_cases hy2 : dist (s₁.eval (HammingPerm (Fin l)) b *
                s₂.eval (HammingPerm (Fin l)) b) y₂ ≤ δ / 4
            · refine .left (s₁.eval (HammingPerm (Fin m)) a *
                  s₂.eval (HammingPerm (Fin m)) a)⁻¹ fun y₃ ↦ ?_
              let a₃ : Fin (r + 3) → HammingPerm (Fin m) :=
                Fin.snoc a₂ (s₁.eval (HammingPerm (Fin m)) a * s₂.eval (HammingPerm (Fin m)) a)⁻¹
              let b₃ : Fin (r + 3) → HammingPerm (Fin l) := Fin.snoc b₂ y₃
              by_cases hy3 :
                  dist ((s₁.eval (HammingPerm (Fin l)) b * s₂.eval (HammingPerm (Fin l)) b) * y₃)
                    1 < δ / 2
              · have hy3_inv : dist (s₁.eval (HammingPerm (Fin l)) b *
                    s₂.eval (HammingPerm (Fin l)) b)⁻¹ y₃ < δ / 2 := by
                  have hmul := IsBiInvariantBoundedMetric.dist_mul_left
                    (s₁.eval (HammingPerm (Fin l)) b * s₂.eval (HammingPerm (Fin l)) b)
                    (s₁.eval (HammingPerm (Fin l)) b * s₂.eval (HammingPerm (Fin l)) b)⁻¹ y₃
                  rw [mul_inv_cancel, dist_comm 1] at hmul
                  linarith
                have hsub : δ / 2 <
                    |dist ((MetricGroupTerm.var (Fin.last (r + 2))).eval _ a₃)
                      ((termCastSucc (termCastSucc (termCastSucc t₂))).eval _ a₃) -
                     dist ((MetricGroupTerm.var (Fin.last (r + 2))).eval _ b₃)
                      ((termCastSucc (termCastSucc (termCastSucc t₂))).eval _ b₃)| := by
                  dsimp only [a₃, b₃, a₂, b₂, a₁, b₁]
                  simp only [MetricGroupTerm.eval_var, termCastSucc_eval, Fin.snoc_last]
                  simp only [MetricGroupTerm.eval_inv, MetricGroupTerm.eval_mul] at hgap
                  have h1 := dist_triangle (s₁.eval _ b * s₂.eval _ b)⁻¹ y₃
                    (t₂.eval (HammingPerm (Fin l)) b)
                  have h2 := dist_triangle y₃ (s₁.eval _ b * s₂.eval _ b)⁻¹
                    (t₂.eval (HammingPerm (Fin l)) b)
                  rw [dist_comm y₃ (s₁.eval _ b * s₂.eval _ b)⁻¹] at h2
                  have hd : |dist y₃ (t₂.eval _ b) -
                      dist (s₁.eval _ b * s₂.eval _ b)⁻¹ (t₂.eval _ b)| ≤
                      dist (s₁.eval _ b * s₂.eval _ b)⁻¹ y₃ :=
                    abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
                  have habs := abs_sub_le (dist (s₁.eval _ a * s₂.eval _ a)⁻¹ (t₂.eval _ a))
                    (dist y₃ (t₂.eval _ b)) (dist (s₁.eval _ b * s₂.eval _ b)⁻¹ (t₂.eval _ b))
                  linarith
                exact ((Classical.choice (hrec2 a₃ b₃ hsub)).mono_eps
                  (le_trans (min_le_right _ _) (min_le_right _ _))).pad_rounds (le_max_right _ _)
              · push Not at hy3
                refine (PermGameChallengerStrategy.zero fun hpay ↦ ?_).pad_rounds
                  (Nat.zero_le (max k₁ k₂))
                have h := hpay (Fin.last (r + 1)).castSucc (Fin.last (r + 2))
                  (Fin.last r).castSucc.castSucc
                have ha_eq : dist (a₃ (Fin.last (r + 1)).castSucc * a₃ (Fin.last (r + 2)))
                    (a₃ (Fin.last r).castSucc.castSucc) = 0 := by
                  simp [a₃, a₂, a₁]
                have hb_eq : dist (b₃ (Fin.last (r + 1)).castSucc * b₃ (Fin.last (r + 2)))
                    (b₃ (Fin.last r).castSucc.castSucc) = dist (y₂ * y₃) y₁ := by
                  simp [b₃, b₂, b₁]
                rw [ha_eq, hb_eq, zero_sub, abs_neg, abs_of_nonneg dist_nonneg] at h
                have hlt := h.trans_le (min_le_left _ _)
                have hmul_d : dist ((s₁.eval _ b * s₂.eval _ b) * y₃) (y₂ * y₃) =
                    dist (s₁.eval _ b * s₂.eval _ b) y₂ :=
                  IsBiInvariantBoundedMetric.dist_mul_right _ _ _
                have htri1 := dist_triangle ((s₁.eval _ b * s₂.eval _ b) * y₃) (y₂ * y₃) 1
                have htri2 := dist_triangle (y₂ * y₃) y₁ 1
                linarith
            · push Not at hy2
              have hsub : δ / 4 <
                  |dist ((MetricGroupTerm.mul (termCastSucc (termCastSucc s₁))
                      (termCastSucc (termCastSucc s₂))).eval _ a₂)
                    ((MetricGroupTerm.var (Fin.last (r + 1))).eval _ a₂) -
                   dist ((MetricGroupTerm.mul (termCastSucc (termCastSucc s₁))
                      (termCastSucc (termCastSucc s₂))).eval _ b₂)
                    ((MetricGroupTerm.var (Fin.last (r + 1))).eval _ b₂)| := by
                dsimp only [a₂, b₂, a₁, b₁]
                simp only [MetricGroupTerm.eval_mul, MetricGroupTerm.eval_var, termCastSucc_eval,
                  Fin.snoc_last, dist_self, zero_sub, abs_neg, abs_of_nonneg dist_nonneg]
                exact hy2
              exact ((Classical.choice (hrec1 a₂ b₂ hsub)).mono_eps
                (le_trans (min_le_right _ _) (min_le_left _ _))).pad_rounds
                (Nat.le_succ_of_le (le_max_left _ _))
          · push Not at hy1
            refine (PermGameChallengerStrategy.zero fun hpay ↦ ?_).pad_rounds
              (Nat.zero_le (max k₁ k₂ + 1))
            have h := hpay (Fin.last r).castSucc (Fin.last r).castSucc (Fin.last r).castSucc
            have ha_eq : dist (a₂ (Fin.last r).castSucc * a₂ (Fin.last r).castSucc)
                (a₂ (Fin.last r).castSucc) = 0 := by
              simp [a₂, a₁, Fin.snoc_castSucc, Fin.snoc_last]
            have hb_eq : dist (b₂ (Fin.last r).castSucc * b₂ (Fin.last r).castSucc)
                (b₂ (Fin.last r).castSucc) = dist y₁ 1 := by
              have hmul := IsBiInvariantBoundedMetric.dist_mul_left y₁ y₁ 1
              simpa [b₂, b₁] using hmul
            rw [ha_eq, hb_eq, zero_sub, abs_neg, abs_of_nonneg dist_nonneg] at h
            have hlt := h.trans_le (min_le_left _ _)
            linarith
        | inv s' =>
          have hinv_eq : ∀ {m' : ℕ} (ρ : Fin r → HammingPerm (Fin m')),
              (MetricGroupTerm.inv (.inv s')).eval (HammingPerm (Fin m')) ρ =
                s'.eval (HammingPerm (Fin m')) ρ := fun ρ ↦ by
            simp
          obtain ⟨k', ε', hε', hrec⟩ := ih s' t₂
            (by simp only [termSize] at hN ⊢; omega) hδ
          refine ⟨k', ε', hε', fun a b hgap ↦ ?_⟩
          rw [hinv_eq, hinv_eq] at hgap
          exact hrec a b hgap
      | mul s₁ s₂ =>
        by_cases hs1 : 0 < termSize s₁
        · obtain ⟨k₁, ε₁, hε₁, hrec1⟩ := ih (termCastSucc s₁) (.var (Fin.last r))
            (by simp only [termSize, termSize_castSucc] at hN ⊢; omega) (half_pos hδ)
          obtain ⟨k₂, ε₂, hε₂, hrec2⟩ := ih (.mul (.var (Fin.last r)) (termCastSucc s₂))
            (termCastSucc t₂)
            (by simp only [termSize, termSize_castSucc] at hN ⊢; omega) (half_pos hδ)
          refine ⟨max k₁ k₂ + 1, min ε₁ ε₂, lt_min hε₁ hε₂, fun {m l} a b hgap ↦ ?_⟩
          refine ⟨.left (s₁.eval (HammingPerm (Fin m)) a) fun y ↦ ?_⟩
          let a' : Fin (r + 1) → HammingPerm (Fin m) := Fin.snoc a (s₁.eval (HammingPerm (Fin m)) a)
          let b' : Fin (r + 1) → HammingPerm (Fin l) := Fin.snoc b y
          by_cases hy : dist (s₁.eval (HammingPerm (Fin l)) b) y ≤ δ / 2
          · have hsub : δ / 2 <
                |dist ((MetricGroupTerm.mul (.var (Fin.last r)) (termCastSucc s₂)).eval _ a')
                  ((termCastSucc t₂).eval _ a') -
                 dist ((MetricGroupTerm.mul (.var (Fin.last r)) (termCastSucc s₂)).eval _ b')
                  ((termCastSucc t₂).eval _ b')| := by
              simp only [MetricGroupTerm.eval_mul, MetricGroupTerm.eval_var, termCastSucc_eval,
                a', b', Fin.snoc_last]
              simp only [MetricGroupTerm.eval_mul] at hgap
              have hmul_d : dist (s₁.eval _ b * s₂.eval _ b) (y * s₂.eval _ b) =
                  dist (s₁.eval _ b) y :=
                IsBiInvariantBoundedMetric.dist_mul_right _ _ _
              have h1 := dist_triangle (s₁.eval _ b * s₂.eval _ b) (y * s₂.eval _ b) (t₂.eval _ b)
              have h2 := dist_triangle (y * s₂.eval _ b) (s₁.eval _ b * s₂.eval _ b) (t₂.eval _ b)
              rw [hmul_d] at h1
              rw [dist_comm (y * s₂.eval _ b) (s₁.eval _ b * s₂.eval _ b), hmul_d] at h2
              have hd : |dist (y * s₂.eval _ b) (t₂.eval _ b) -
                  dist (s₁.eval _ b * s₂.eval _ b) (t₂.eval _ b)| ≤ dist (s₁.eval _ b) y :=
                abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
              have habs := abs_sub_le (dist (s₁.eval _ a * s₂.eval _ a) (t₂.eval _ a))
                (dist (y * s₂.eval _ b) (t₂.eval _ b))
                (dist (s₁.eval _ b * s₂.eval _ b) (t₂.eval _ b))
              linarith
            exact ((Classical.choice (hrec2 a' b' hsub)).mono_eps (min_le_right _ _)).pad_rounds
              (le_max_right _ _)
          · push Not at hy
            have hsub : δ / 2 <
                |dist ((termCastSucc s₁).eval _ a') ((MetricGroupTerm.var (Fin.last r)).eval _ a') -
                 dist ((termCastSucc s₁).eval _ b')
                  ((MetricGroupTerm.var (Fin.last r)).eval _ b')| := by
              simp only [termCastSucc_eval, MetricGroupTerm.eval_var, a', b', Fin.snoc_last,
                dist_self, zero_sub, abs_neg, abs_of_nonneg dist_nonneg]
              exact hy
            exact ((Classical.choice (hrec1 a' b' hsub)).mono_eps (min_le_left _ _)).pad_rounds
              (le_max_left _ _)
        · have hs1_zero : termSize s₁ = 0 := Nat.eq_zero_of_not_pos hs1
          cases s₁ with
          | one => simp [termSize] at hs1_zero
          | mul _ _ => simp [termSize] at hs1_zero
          | inv _ => simp [termSize] at hs1_zero
          | var i₁ =>
            by_cases hs2 : 0 < termSize s₂
            · obtain ⟨k₁, ε₁, hε₁, hrec1⟩ := ih (termCastSucc s₂) (.var (Fin.last r))
                (by simp only [termSize, termSize_castSucc] at hN ⊢; omega) (half_pos hδ)
              obtain ⟨k₂, ε₂, hε₂, hrec2⟩ :=
                ih (.mul (.var i₁.castSucc) (.var (Fin.last r))) (termCastSucc t₂)
                  (by simp only [termSize, termSize_castSucc] at hN ⊢; omega) (half_pos hδ)
              refine ⟨max k₁ k₂ + 1, min ε₁ ε₂, lt_min hε₁ hε₂, fun {m l} a b hgap ↦ ?_⟩
              refine ⟨.left (s₂.eval (HammingPerm (Fin m)) a) fun y ↦ ?_⟩
              let a' : Fin (r + 1) → HammingPerm (Fin m) :=
                Fin.snoc a (s₂.eval (HammingPerm (Fin m)) a)
              let b' : Fin (r + 1) → HammingPerm (Fin l) := Fin.snoc b y
              by_cases hy : dist (s₂.eval (HammingPerm (Fin l)) b) y ≤ δ / 2
              · have hsub : δ / 2 <
                    |dist ((MetricGroupTerm.mul (.var i₁.castSucc) (.var (Fin.last r))).eval _ a')
                      ((termCastSucc t₂).eval _ a') -
                     dist ((MetricGroupTerm.mul (.var i₁.castSucc) (.var (Fin.last r))).eval _ b')
                      ((termCastSucc t₂).eval _ b')| := by
                  simp only [MetricGroupTerm.eval_mul, MetricGroupTerm.eval_var,
                    termCastSucc_eval, a', b', Fin.snoc_last, Fin.snoc_castSucc]
                  simp only [MetricGroupTerm.eval_mul, MetricGroupTerm.eval_var] at hgap
                  have hmul_d : dist (b i₁ * s₂.eval _ b) (b i₁ * y) =
                      dist (s₂.eval _ b) y :=
                    IsBiInvariantBoundedMetric.dist_mul_left _ _ _
                  have h1 := dist_triangle (b i₁ * s₂.eval _ b) (b i₁ * y) (t₂.eval _ b)
                  have h2 := dist_triangle (b i₁ * y) (b i₁ * s₂.eval _ b) (t₂.eval _ b)
                  rw [hmul_d] at h1
                  rw [dist_comm (b i₁ * y) (b i₁ * s₂.eval _ b), hmul_d] at h2
                  have hd : |dist (b i₁ * y) (t₂.eval _ b) -
                      dist (b i₁ * s₂.eval _ b) (t₂.eval _ b)| ≤ dist (s₂.eval _ b) y :=
                    abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
                  have habs := abs_sub_le (dist (a i₁ * s₂.eval _ a) (t₂.eval _ a))
                    (dist (b i₁ * y) (t₂.eval _ b))
                    (dist (b i₁ * s₂.eval _ b) (t₂.eval _ b))
                  linarith
                exact ((Classical.choice (hrec2 a' b' hsub)).mono_eps (min_le_right _ _)).pad_rounds
                  (le_max_right _ _)
              · push Not at hy
                have hsub : δ / 2 <
                    |dist ((termCastSucc s₂).eval _ a')
                      ((MetricGroupTerm.var (Fin.last r)).eval _ a') -
                     dist ((termCastSucc s₂).eval _ b')
                      ((MetricGroupTerm.var (Fin.last r)).eval _ b')| := by
                  simp only [termCastSucc_eval, MetricGroupTerm.eval_var, a', b', Fin.snoc_last,
                    dist_self, zero_sub, abs_neg, abs_of_nonneg dist_nonneg]
                  exact hy
                exact ((Classical.choice (hrec1 a' b' hsub)).mono_eps (min_le_left _ _)).pad_rounds
                  (le_max_left _ _)
            · have hs2_zero : termSize s₂ = 0 := Nat.eq_zero_of_not_pos hs2
              cases s₂ with
              | one => simp [termSize] at hs2_zero
              | mul _ _ => simp [termSize] at hs2_zero
              | inv _ => simp [termSize] at hs2_zero
              | var i₂ =>
                obtain ⟨k', ε', hε', hrec⟩ := ih (.var (Fin.last r)) (termCastSucc t₂)
                  (by simp only [termSize, termSize_castSucc] at hN ⊢; omega) (half_pos hδ)
                refine ⟨k' + 1, min (δ / 2) ε', lt_min (by positivity) hε',
                  fun {m l} a b hgap ↦ ?_⟩
                refine ⟨.left (a i₁ * a i₂) fun y ↦ ?_⟩
                let a' : Fin (r + 1) → HammingPerm (Fin m) := Fin.snoc a (a i₁ * a i₂)
                let b' : Fin (r + 1) → HammingPerm (Fin l) := Fin.snoc b y
                by_cases hy : dist (b i₁ * b i₂) y < δ / 2
                · have hsub : δ / 2 <
                      |dist ((MetricGroupTerm.var (Fin.last r)).eval _ a')
                        ((termCastSucc t₂).eval _ a') -
                       dist ((MetricGroupTerm.var (Fin.last r)).eval _ b')
                        ((termCastSucc t₂).eval _ b')| := by
                    simp only [MetricGroupTerm.eval_var, termCastSucc_eval, a', b', Fin.snoc_last]
                    simp only [MetricGroupTerm.eval_mul, MetricGroupTerm.eval_var] at hgap
                    have h1 := dist_triangle (b i₁ * b i₂) y (t₂.eval (HammingPerm (Fin l)) b)
                    have h2 := dist_triangle y (b i₁ * b i₂) (t₂.eval (HammingPerm (Fin l)) b)
                    rw [dist_comm y (b i₁ * b i₂)] at h2
                    have hd : |dist y (t₂.eval _ b) - dist (b i₁ * b i₂) (t₂.eval _ b)| ≤
                        dist (b i₁ * b i₂) y :=
                      abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
                    have habs := abs_sub_le (dist (a i₁ * a i₂) (t₂.eval _ a))
                      (dist y (t₂.eval _ b)) (dist (b i₁ * b i₂) (t₂.eval _ b))
                    linarith
                  exact (Classical.choice (hrec a' b' hsub)).mono_eps (min_le_right _ _)
                · push Not at hy
                  refine (PermGameChallengerStrategy.zero fun hpay ↦ ?_).pad_rounds
                    (Nat.zero_le k')
                  have h := hpay i₁.castSucc i₂.castSucc (Fin.last r)
                  have ha_eq : dist (a' i₁.castSucc * a' i₂.castSucc) (a' (Fin.last r)) = 0 := by
                    simp [a']
                  have hb_eq : dist (b' i₁.castSucc * b' i₂.castSucc) (b' (Fin.last r)) =
                      dist (b i₁ * b i₂) y := by
                    simp [b']
                  rw [ha_eq, hb_eq, zero_sub, abs_neg, abs_of_nonneg dist_nonneg] at h
                  have hlt := h.trans_le (min_le_left _ _)
                  linarith
    intro r t₁ t₂ hN δ hδ
    by_cases ht1 : 0 < termSize t₁
    · exact hreduce_left t₁ t₂ hN ht1 hδ
    · by_cases ht2 : 0 < termSize t₂
      · obtain ⟨k, ε, hε, hrec⟩ := hreduce_left t₂ t₁ (by omega) ht2 hδ
        refine ⟨k, ε, hε, fun a b hgap ↦ hrec a b ?_⟩
        rwa [dist_comm (t₂.eval _ a), dist_comm (t₂.eval _ b)]
      · have h1 : termSize t₁ = 0 := Nat.eq_zero_of_not_pos ht1
        have h2 : termSize t₂ = 0 := Nat.eq_zero_of_not_pos ht2
        cases t₁ with
        | one => simp [termSize] at h1
        | mul _ _ => simp [termSize] at h1
        | inv _ => simp [termSize] at h1
        | var i =>
          cases t₂ with
          | one => simp [termSize] at h2
          | mul _ _ => simp [termSize] at h2
          | inv _ => simp [termSize] at h2
          | var j => exact termDist_var_var i j hδ

/-- **Bridge from Continuous Metric-Group Formulas to `PermGameChallengerStrategy`**:
for any `φ : MetricGroupFormula r` and `δ > 0`, there exist `k` and `ε > 0` (independent of `m` and
`l`) such that whenever `|φ.eval (HammingPerm (Fin m)) a - φ.eval (HammingPerm (Fin l)) b| > δ`,
Challenger has a `k`-round winning strategy in `Γ(S_m, S_l, ·, ε)` from `(a, b)`. -/
theorem challengerStrategy_of_formula_gap {r : ℕ} (φ : MetricGroupFormula r)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (k : ℕ) (ε : ℝ), 0 < ε ∧ ∀ {m l : ℕ}
      (a : Fin r → HammingPerm (Fin m)) (b : Fin r → HammingPerm (Fin l)),
      δ < |φ.eval (HammingPerm (Fin m)) a - φ.eval (HammingPerm (Fin l)) b| →
        Nonempty (PermGameChallengerStrategy m l ε k a b) := by
  induction φ generalizing δ with
  | dist t₁ t₂ =>
    exact challengerStrategy_of_term_dist_aux (termSize t₁ + termSize t₂) t₁ t₂ le_rfl hδ
  | @connective r q f hf ψ ih =>
    by_cases hq : q = 0
    · subst hq
      refine ⟨0, 1, zero_lt_one, fun a b hgap ↦ ?_⟩
      exfalso
      have heq : (fun i : Fin 0 ↦ (ψ i).eval _ a) = fun i : Fin 0 ↦ (ψ i).eval _ b :=
        Subsingleton.elim _ _
      simp only [MetricGroupFormula.eval_connective, heq, sub_self, abs_zero] at hgap
      linarith
    · have hne : (Finset.univ : Finset (Fin q)).Nonempty :=
        Finset.univ_nonempty_iff.mpr ⟨⟨0, Nat.pos_of_ne_zero hq⟩⟩
      let K : Set (Fin q → ℝ) :=
        Set.pi Set.univ fun i ↦ Set.Icc (-(ψ i).evalBound) (ψ i).evalBound
      have huc : UniformContinuousOn f K :=
        (isCompact_univ_pi fun _ ↦ isCompact_Icc).uniformContinuousOn_of_continuous hf.continuousOn
      obtain ⟨η, hη, hη_spec⟩ := Metric.uniformContinuousOn_iff.mp huc δ hδ
      choose ki εi hεi hreci using fun i : Fin q ↦ ih i (half_pos hη)
      let k := Finset.univ.sup ki
      let ε := Finset.univ.inf' hne εi
      have hε : 0 < ε := (Finset.lt_inf'_iff hne).mpr fun i _ ↦ hεi i
      refine ⟨k, ε, hε, fun a b hgap ↦ ?_⟩
      have hex : ∃ i : Fin q, η / 2 < |(ψ i).eval _ a - (ψ i).eval _ b| := by
        by_contra hall
        push Not at hall
        have hdist : dist (fun i ↦ (ψ i).eval _ a) (fun i ↦ (ψ i).eval _ b) < η := by
          rw [dist_pi_lt_iff hη]
          intro i; rw [Real.dist_eq]; linarith [hall i]
        have hlt := hη_spec _ (fun i _ ↦ abs_le.mp ((ψ i).abs_eval_le_evalBound _ a))
          _ (fun i _ ↦ abs_le.mp ((ψ i).abs_eval_le_evalBound _ b)) hdist
        rw [Real.dist_eq] at hlt
        simp only [MetricGroupFormula.eval_connective] at hgap
        linarith
      obtain ⟨i, hi⟩ := hex
      exact ⟨((Classical.choice (hreci i a b hi)).mono_eps
        (Finset.inf'_le εi (Finset.mem_univ i))).pad_rounds
        (Finset.le_sup (Finset.mem_univ i))⟩
  | @sSup r ψ ih =>
    obtain ⟨k', ε', hε', hrec⟩ := ih hδ
    refine ⟨k' + 1, ε', hε', fun {m l} a b hgap ↦ ?_⟩
    let e : Fin (r + 1) ≃ Fin (r + 1) :=
      { toFun := Fin.cases (Fin.last r) fun i ↦ i.castSucc
        invFun := Fin.lastCases 0 fun i ↦ i.succ
        left_inv := Fin.cases (by simp) (fun i ↦ by simp)
        right_inv := Fin.lastCases (by simp) (fun i ↦ by simp) }
    have hsnoc_e : ∀ {d : ℕ} (u : Fin r → HammingPerm (Fin d)) (x : HammingPerm (Fin d)),
        (Fin.snoc u x) ∘ e = Fin.cons x u := by
      intro d u x; ext i; refine Fin.cases ?_ (fun i ↦ ?_) i <;> simp [e]
    rcases lt_or_ge ((MetricGroupFormula.sSup ψ).eval (HammingPerm (Fin m)) a)
        ((MetricGroupFormula.sSup ψ).eval (HammingPerm (Fin l)) b) with hlt | hge
    · rw [abs_of_neg (sub_neg.mpr hlt), neg_sub] at hgap
      obtain ⟨_, ⟨y, rfl⟩, hy⟩ := exists_lt_of_lt_csSup (Set.range_nonempty _)
        (by linarith :
          (MetricGroupFormula.sSup ψ).eval (HammingPerm (Fin m)) a + δ <
            (MetricGroupFormula.sSup ψ).eval (HammingPerm (Fin l)) b)
      refine ⟨.right y fun x ↦ ?_⟩
      have hx_le : ψ.eval (HammingPerm (Fin m)) (Fin.cons x a) ≤
          (MetricGroupFormula.sSup ψ).eval (HammingPerm (Fin m)) a :=
        le_csSup (ψ.bddAbove_range_eval _ a) ⟨x, rfl⟩
      have hsub : δ < |ψ.eval _ ((Fin.snoc a x) ∘ e) - ψ.eval _ ((Fin.snoc b y) ∘ e)| := by
        rw [hsnoc_e, hsnoc_e, abs_sub_comm]
        exact (by linarith : δ < ψ.eval _ (Fin.cons y b) - ψ.eval _ (Fin.cons x a)).trans_le
          (le_abs_self _)
      exact (Classical.choice (hrec ((Fin.snoc a x) ∘ e) ((Fin.snoc b y) ∘ e) hsub)).reindex e
    · rw [abs_of_nonneg (sub_nonneg.mpr hge)] at hgap
      obtain ⟨_, ⟨x, rfl⟩, hx⟩ := exists_lt_of_lt_csSup (Set.range_nonempty _)
        (by linarith :
          (MetricGroupFormula.sSup ψ).eval (HammingPerm (Fin l)) b + δ <
            (MetricGroupFormula.sSup ψ).eval (HammingPerm (Fin m)) a)
      refine ⟨.left x fun y ↦ ?_⟩
      have hy_le : ψ.eval (HammingPerm (Fin l)) (Fin.cons y b) ≤
          (MetricGroupFormula.sSup ψ).eval (HammingPerm (Fin l)) b :=
        le_csSup (ψ.bddAbove_range_eval _ b) ⟨y, rfl⟩
      have hsub : δ < |ψ.eval _ ((Fin.snoc a x) ∘ e) - ψ.eval _ ((Fin.snoc b y) ∘ e)| := by
        rw [hsnoc_e, hsnoc_e]
        exact (by linarith : δ < ψ.eval _ (Fin.cons x a) - ψ.eval _ (Fin.cons y b)).trans_le
          (le_abs_self _)
      exact (Classical.choice (hrec ((Fin.snoc a x) ∘ e) ((Fin.snoc b y) ∘ e) hsub)).reindex e
  | @sInf r ψ ih =>
    obtain ⟨k', ε', hε', hrec⟩ := ih hδ
    refine ⟨k' + 1, ε', hε', fun {m l} a b hgap ↦ ?_⟩
    let e : Fin (r + 1) ≃ Fin (r + 1) :=
      { toFun := Fin.cases (Fin.last r) fun i ↦ i.castSucc
        invFun := Fin.lastCases 0 fun i ↦ i.succ
        left_inv := Fin.cases (by simp) (fun i ↦ by simp)
        right_inv := Fin.lastCases (by simp) (fun i ↦ by simp) }
    have hsnoc_e : ∀ {d : ℕ} (u : Fin r → HammingPerm (Fin d)) (x : HammingPerm (Fin d)),
        (Fin.snoc u x) ∘ e = Fin.cons x u := by
      intro d u x; ext i; refine Fin.cases ?_ (fun i ↦ ?_) i <;> simp [e]
    rcases lt_or_ge ((MetricGroupFormula.sInf ψ).eval (HammingPerm (Fin m)) a)
        ((MetricGroupFormula.sInf ψ).eval (HammingPerm (Fin l)) b) with hlt | hge
    · rw [abs_of_neg (sub_neg.mpr hlt), neg_sub] at hgap
      obtain ⟨_, ⟨x, rfl⟩, hx⟩ := exists_lt_of_csInf_lt (Set.range_nonempty _)
        (by linarith :
          (MetricGroupFormula.sInf ψ).eval (HammingPerm (Fin m)) a <
            (MetricGroupFormula.sInf ψ).eval (HammingPerm (Fin l)) b - δ)
      refine ⟨.left x fun y ↦ ?_⟩
      have hy_ge : (MetricGroupFormula.sInf ψ).eval (HammingPerm (Fin l)) b ≤
          ψ.eval (HammingPerm (Fin l)) (Fin.cons y b) :=
        csInf_le (ψ.bddBelow_range_eval _ b) ⟨y, rfl⟩
      have hsub : δ < |ψ.eval _ ((Fin.snoc a x) ∘ e) - ψ.eval _ ((Fin.snoc b y) ∘ e)| := by
        rw [hsnoc_e, hsnoc_e, abs_sub_comm]
        exact (by linarith : δ < ψ.eval _ (Fin.cons y b) - ψ.eval _ (Fin.cons x a)).trans_le
          (le_abs_self _)
      exact (Classical.choice (hrec ((Fin.snoc a x) ∘ e) ((Fin.snoc b y) ∘ e) hsub)).reindex e
    · rw [abs_of_nonneg (sub_nonneg.mpr hge)] at hgap
      obtain ⟨_, ⟨y, rfl⟩, hy⟩ := exists_lt_of_csInf_lt (Set.range_nonempty _)
        (by linarith :
          (MetricGroupFormula.sInf ψ).eval (HammingPerm (Fin l)) b <
            (MetricGroupFormula.sInf ψ).eval (HammingPerm (Fin m)) a - δ)
      refine ⟨.right y fun x ↦ ?_⟩
      have hx_ge : (MetricGroupFormula.sInf ψ).eval (HammingPerm (Fin m)) a ≤
          ψ.eval (HammingPerm (Fin m)) (Fin.cons x a) :=
        csInf_le (ψ.bddBelow_range_eval _ a) ⟨x, rfl⟩
      have hsub : δ < |ψ.eval _ ((Fin.snoc a x) ∘ e) - ψ.eval _ ((Fin.snoc b y) ∘ e)| := by
        rw [hsnoc_e, hsnoc_e]
        exact (by linarith : δ < ψ.eval _ (Fin.cons x a) - ψ.eval _ (Fin.cons y b)).trans_le
          (le_abs_self _)
      exact (Classical.choice (hrec ((Fin.snoc a x) ∘ e) ((Fin.snoc b y) ∘ e) hsub)).reindex e

/-- **Sentence-Separation Corollary**: if a continuous metric-group sentence `σ` differs on
`HammingPerm (Fin m)` and `HammingPerm (Fin l)` by more than `δ > 0`, then Challenger wins
`Γ(S_m, S_l, n, ε)` for fixed `n` and `ε > 0` depending only on `σ` and `δ`. -/
theorem challengerWins_permGame_of_sentence_gap (σ : MetricGroupSentence)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (n : ℕ) (ε : ℝ), 0 < ε ∧ ∀ {m l : ℕ},
      δ < |σ.eval (HammingPerm (Fin m)) - σ.eval (HammingPerm (Fin l))| →
        PermGameChallengerWins m l n ε := by
  obtain ⟨n, ε, hε, hrec⟩ := challengerStrategy_of_formula_gap σ hδ
  refine ⟨n, ε, hε, fun hgap ↦ ?_⟩
  rw [MetricGroupSentence.eval_def, MetricGroupSentence.eval_def] at hgap
  exact hrec Fin.elim0 Fin.elim0 hgap

/-- **Alekseev–Thom Non-Elementary-Equivalence Preprint Hypothesis**
(V. Alekseev and A. Thom, *On non-isomorphic universal sofic groups*, preprint,
`arXiv:2406.06741` [math.GR] (2024), Theorem 5.5): there exist free (nonprincipal)
ultrafilters `ω₁, ω₂ : Ultrafilter ℕ` such that the universal sofic groups
`UniversalSoficGroup ω₁ (fun m ↦ m + 1)` and `UniversalSoficGroup ω₂ (fun m ↦ m + 1)`
have distinct continuous first-order theories (`¬ Group.MetricGroupElemEquiv`). -/
def AlekseevThomTheorem55Hypothesis : Prop :=
  UniversalSoficGroup.HasNonElemEquivUltraproducts

/-- Logical characterization of `AlekseevThomTheorem55Hypothesis` in terms of free
ultrafilters on `ℕ` and continuous elementary non-equivalence of `UniversalSoficGroup`. -/
theorem alekseevThomTheorem55Hypothesis_iff :
    AlekseevThomTheorem55Hypothesis ↔
      ∃ ω₁ ω₂ : Ultrafilter ℕ, ω₁.IsFree ∧ ω₂.IsFree ∧
        ¬ Group.MetricGroupElemEquiv
          (UniversalSoficGroup ω₁ (fun m ↦ m + 1))
          (UniversalSoficGroup ω₂ (fun m ↦ m + 1)) :=
  UniversalSoficGroup.hasNonElemEquivUltraproducts_iff

/-- **Theorem 3.1**: assuming `AlekseevThomTheorem55Hypothesis` (V. Alekseev and A. Thom,
*On non-isomorphic universal sofic groups*, preprint, `arXiv:2406.06741` [math.GR] (2024),
Theorem 5.5), there exist `n` and `ε > 0` such that there are arbitrarily large `m` and `l`
for which Challenger wins `Γ(S_{m+1}, S_{l+1}, n, ε)`. -/
theorem challengerWins_permGame_unbounded
    (hAT : AlekseevThomTheorem55Hypothesis) :
    ∃ (n : ℕ) (ε : ℝ), 0 < ε ∧ ∀ N : ℕ, ∃ m ≥ N, ∃ l ≥ N,
      PermGameChallengerWins (m + 1) (l + 1) n ε := by
  obtain ⟨σ, δ, hδ, hosc⟩ :=
    UniversalSoficGroup.exists_sentence_oscillation_of_hasNonElemEquivUltraproducts hAT
  obtain ⟨n, ε, hε, hwin⟩ := challengerWins_permGame_of_sentence_gap σ hδ
  refine ⟨n, ε, hε, fun N ↦ ?_⟩
  obtain ⟨m, hmN, l, hlN, hgap⟩ := hosc N
  exact ⟨m, hmN, l, hlN, hwin hgap⟩

private def permDupIdStrategy (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ (k r : ℕ) (a : Fin r → HammingPerm (Fin m)),
      PermGameDuplicatorStrategy m m ε k a a
  | 0, _, _ => .zero fun i j k ↦ by simpa [sub_self, abs_zero] using hε
  | k + 1, _, a =>
    .succ id id (fun x ↦ permDupIdStrategy m hε k _ (Fin.snoc a x))
      (fun y ↦ permDupIdStrategy m hε k _ (Fin.snoc a y))

/-- Unconditional non-degenerate Duplicator witness on the non-abelian group `S₃`:
Duplicator wins `Γ(S₃, S₃, 2, 1/2)`. -/
theorem permGameDuplicatorWins_three_witness :
    PermGameDuplicatorWins 3 3 2 (1 / 2) :=
  ⟨permDupIdStrategy 3 (by norm_num) 2 0 ![]⟩

/-- Unconditional non-degenerate Challenger witness on the non-abelian symmetric groups `S₄`
and `S₃`: Challenger wins `Γ(S₄, S₃, 2, 1/12)` because `S₄` contains a transposition `τ` with
`d_H(1, τ) = 1/2`, whereas in `S₃` every `d_H(1, y)` has denominator `3` and differs from `1/2`
by at least `1/6 > 1/12`. -/
theorem permGameChallengerWins_four_three_witness :
    PermGameChallengerWins 4 3 2 (1 / 12) := by
  let x₀ : HammingPerm (Fin 4) := 1
  let x₁ : HammingPerm (Fin 4) := HammingPerm.ofPerm (Equiv.swap (0 : Fin 4) 1)
  refine ⟨.left x₀ fun y₀ ↦ .left x₁ fun y₁ ↦ .zero fun hpay ↦ ?_⟩
  let a : Fin 2 → HammingPerm (Fin 4) := Fin.snoc (Fin.snoc ![] x₀) x₁
  let b : Fin 2 → HammingPerm (Fin 3) := Fin.snoc (Fin.snoc ![] y₀) y₁
  have h0 : |dist (a 0 * a 0) (a 0) - dist (b 0 * b 0) (b 0)| < 1 / 12 := hpay 0 0 0
  have ha0 : dist (a 0 * a 0) (a 0) = 0 := by simp [a, x₀]
  have hb0 : dist (b 0 * b 0) (b 0) = dist y₀ 1 := by
    have hmul := IsBiInvariantBoundedMetric.dist_mul_left y₀ y₀ 1
    simpa [b] using hmul
  rw [ha0, hb0, zero_sub, abs_neg, abs_of_nonneg dist_nonneg] at h0
  have hy0_dist : (hammingDist ⇑y₀.toPerm ⇑(1 : Equiv.Perm (Fin 3)) : ℝ) / 3 < 1 / 12 := by
    simpa [HammingPerm.dist_eq, Equiv.Perm.normHammingDist_eq_hammingDist_div,
      Fintype.card_fin] using h0
  have hy0_card : hammingDist ⇑y₀.toPerm ⇑(1 : Equiv.Perm (Fin 3)) = 0 := by
    by_contra hne
    have hge1 : (1 : ℝ) ≤ (hammingDist ⇑y₀.toPerm ⇑(1 : Equiv.Perm (Fin 3)) : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero hne
    linarith
  have hy0 : y₀ = 1 := HammingPerm.ext (Equiv.Perm.ext fun i ↦
    hammingDist_eq_zero.mp hy0_card |> fun h ↦ congrFun h i)
  have h1 : |dist (a 0 * a 0) (a 1) - dist (b 0 * b 0) (b 1)| < 1 / 12 := hpay 0 0 1
  have ha1 : dist (a 0 * a 0) (a 1) = 1 / 2 := by
    have ha_eq : a 0 * a 0 = (1 : HammingPerm (Fin 4)) := by simp [a, x₀]
    have ha1_eq : a 1 = x₁ := by simp [a]
    rw [ha_eq, ha1_eq, HammingPerm.dist_eq, HammingPerm.toPerm_one,
      HammingPerm.toPerm_ofPerm, Equiv.Perm.normHammingDist_eq_hammingDist_div, Fintype.card_fin]
    have hd : hammingDist ⇑(1 : Equiv.Perm (Fin 4)) ⇑(Equiv.swap (0 : Fin 4) 1) = 2 := by
      decide
    rw [hd]; norm_num
  have hb1 : dist (b 0 * b 0) (b 1) =
      (hammingDist ⇑(1 : Equiv.Perm (Fin 3)) ⇑y₁.toPerm : ℝ) / 3 := by
    have hb_eq : b 0 * b 0 = (1 : HammingPerm (Fin 3)) := by simp [b, hy0]
    have hb1_eq : b 1 = y₁ := by simp [b]
    rw [hb_eq, hb1_eq, HammingPerm.dist_eq, HammingPerm.toPerm_one,
      Equiv.Perm.normHammingDist_eq_hammingDist_div, Fintype.card_fin]
    norm_num
  rw [ha1, hb1] at h1
  let k : ℕ := hammingDist ⇑(1 : Equiv.Perm (Fin 3)) ⇑y₁.toPerm
  have hodd : (3 : ℤ) - 2 * (k : ℤ) ≠ 0 := by omega
  have hnat : (1 : ℤ) ≤ |(3 : ℤ) - 2 * (k : ℤ)| := Int.one_le_abs hodd
  have hreal : (1 : ℝ) ≤ |(3 : ℝ) - 2 * (k : ℝ)| := by exact_mod_cast hnat
  have hgap : (1 / 6 : ℝ) ≤ |1 / 2 - (k : ℝ) / 3| := by
    rw [show (1 / 2 : ℝ) - (k : ℝ) / 3 = ((3 : ℝ) - 2 * (k : ℝ)) / 6 by ring,
      abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
    linarith
  change |1 / 2 - (k : ℝ) / 3| < 1 / 12 at h1
  linarith

/-- Unconditional non-degenerate witness for the `(N2) ↔ (N3)` equivalence on `(S₄, S₃, 2)`. -/
theorem permGame_iff_permGameHS_four_three_witness :
    ∃ ε₀ > 0, ∀ {ε : ℝ}, 0 < ε → ε ≤ ε₀ →
      (PermGameDuplicatorWins 4 3 2 ε ↔ PermGameHSDuplicatorWins 4 3 2 ε) ∧
      (PermGameChallengerWins 4 3 2 ε ↔ PermGameHSChallengerWins 4 3 2 ε) :=
  permGame_iff_permGameHS_of_small_eps 4 3 2

end ContinuousLogicAndTheorem31

end Papers.arxiv_2511_07456
