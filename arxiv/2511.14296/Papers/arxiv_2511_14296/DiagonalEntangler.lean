module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chinonso Onah, Roman Firt, Kristel
   Michielsen, "Empirical Quantum Advantage in Constrained Optimization from Encoded Unitary
   Designs", arXiv:2511.14296 (v1), https://arxiv.org/abs/2511.14296. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_14296.MomentGap
public import Papers.arxiv_2511_14296.OneDesignSolver

import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.LinearAlgebra.Matrix.Rank
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Topology.Instances.Matrix

/-!
# Diagonal Entangler Criterion, Interaction Graph, and Product-Block Ensembles

This module formalizes the additive factorization equivalence `\eqref{eq:additive-C}`,
the operator-Schmidt diagonal entangler criterion, the induced
block-interaction graph and pairwise penalty calculus, the single-layer CE-QAOA ensemble laws
`\eqref{eq:optionB-layer}` (`ceqaoaCaseILayerMeasure`, `ceqaoaCaseIILayerMeasure`), the local
`{I, SWAP}^m` commutant basis (`blockSwapBasis`), and the resonant-angle counterexample witness for
Errata Item 5 from `arXiv:2511.14296v1` under standard Lean axioms.

## Source correspondence
- `main-ce-qaoa.tex` lines 1528–1605 (`\eqref{eq:additive-C}`, `\eqref{eq:optionB-layer}`,
  `blockSwapBasis`).

## Formalization Notes
- **Errata Item 5 (`\label{thm:global-2design}` Case (ii), `main-ce-qaoa.tex:1572–1580`)**:
  for `K := permConstraintKernel 2 obj` on $m = n = 2$, the block-interaction graph is connected and
  $\pi \in \mathrm{coarseAngleGrid}\,2$, yet $e^{-i\pi H_{\mathrm{pen}}} = I_4$
  (`encodedCostMatrix_permConstraintKernel_two_pi`), so the multi-block ensemble stays trapped in
  $U(2)^{\otimes 2}$ and fails `Matrix.IsApproxUnitaryDesign 2` at every depth $L$
  (`not_isApproxUnitaryDesign_of_resonant_permConstraintKernel_two`).
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2511_14296

open MeasureTheory ProbabilityTheory QuantumInformation
open scoped BigOperators InnerProductSpace Matrix Matrix.Norms.L2Operator MatrixGroups

/-! ### 1. Additive factorization & diagonal entangler criterion (`\ref{prop:diag-entangler}`) -/

section DiagonalEntangler

/-- Operator-Schmidt reshaping matrix mapping a bipartite operator $T$ on $\alpha \times \beta$ to
`Matrix (α × α) (β × β) ℂ` via $(j, j'), (k, k') \mapsto T_{(j, k), (j', k')}$. -/
def operatorSchmidtMatrix {α β : Type*} (T : Matrix (α × β) (α × β) ℂ) :
    Matrix (α × α) (β × β) ℂ :=
  Matrix.of fun p q ↦ T (p.1, q.1) (p.2, q.2)

/-- Operator-Schmidt rank of a bipartite matrix $T$ on $\alpha \times \beta$
(`main-ce-qaoa.tex:1544, 1551`). -/
def operatorSchmidtRank {α β : Type*} [Fintype β]
    (T : Matrix (α × β) (α × β) ℂ) : ℕ :=
  (operatorSchmidtMatrix T).rank

/-- Restricted two-block cost table $C_{b, b'}(j, k)$ obtained by fixing spectator block labels to
$z_0$ (`main-ce-qaoa.tex:1539`). -/
def twoBlockCost {m n : ℕ} (C : (Fin m → Fin n) → ℝ) (z₀ : Fin m → Fin n)
    (b b' : Fin m) (j k : Fin n) : ℝ :=
  C (Function.update (Function.update z₀ b j) b' k)

lemma twoBlockCost_def {m n : ℕ} (C : (Fin m → Fin n) → ℝ) (z₀ : Fin m → Fin n)
    (b b' : Fin m) (j k : Fin n) :
    twoBlockCost C z₀ b b' j k = C (Function.update (Function.update z₀ b j) b' k) := rfl

/-- Restricted two-block phase matrix $M_{j, k} = e^{-i\gamma C_{b, b'}(j, k)}$
(`main-ce-qaoa.tex:1547`). -/
def twoBlockPhaseMatrix {m n : ℕ} (C : (Fin m → Fin n) → ℝ) (z₀ : Fin m → Fin n)
    (b b' : Fin m) (γ : ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun j k ↦ Complex.exp (-Complex.I * γ * twoBlockCost C z₀ b b' j k)

@[simp] lemma twoBlockPhaseMatrix_apply {m n : ℕ} (C : (Fin m → Fin n) → ℝ)
    (z₀ : Fin m → Fin n) (b b' : Fin m) (γ : ℝ) (j k : Fin n) :
    twoBlockPhaseMatrix C z₀ b b' γ j k =
      Complex.exp (-Complex.I * γ * twoBlockCost C z₀ b b' j k) := rfl

/-- Diagonal two-qudit phase gate $U_{b, b'}(\gamma) = \sum_{j, k} e^{-i\gamma C_{b, b'}(j, k)}
|j\rangle\langle j| \otimes |k\rangle\langle k|$ (`main-ce-qaoa.tex:1541`). -/
def twoQuditDiagGate {m n : ℕ} (C : (Fin m → Fin n) → ℝ) (z₀ : Fin m → Fin n)
    (b b' : Fin m) (γ : ℝ) : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ :=
  Matrix.diagonal fun p : Fin n × Fin n ↦
    Complex.exp (-Complex.I * γ * twoBlockCost C z₀ b b' p.1 p.2)

lemma twoQuditDiagGate_def {m n : ℕ} (C : (Fin m → Fin n) → ℝ) (z₀ : Fin m → Fin n)
    (b b' : Fin m) (γ : ℝ) :
    twoQuditDiagGate C z₀ b b' γ = Matrix.diagonal fun p : Fin n × Fin n ↦
      Complex.exp (-Complex.I * γ * twoBlockCost C z₀ b b' p.1 p.2) := rfl

private lemma exp_neg_I_mul_eq_iff {γ x y : ℝ} (hγ : γ ≠ 0) :
    Complex.exp (-Complex.I * (γ : ℂ) * (x : ℂ)) =
      Complex.exp (-Complex.I * (γ : ℂ) * (y : ℂ)) ↔
        ∃ k : ℤ, x - y = (k : ℝ) * (2 * Real.pi / γ) := by
  rw [Complex.exp_eq_exp_iff_exists_int]
  refine ⟨fun ⟨n, hn⟩ ↦ ⟨-n, ?_⟩, fun ⟨k, hk⟩ ↦ ⟨-k, ?_⟩⟩
  · have him := congrArg Complex.im hn
    simp at him
    push_cast; rw [mul_div_assoc', eq_div_iff hγ]; linarith
  · have hmul : (x - y) * γ = (k : ℝ) * (2 * Real.pi) := by
      rw [hk, mul_assoc, div_mul_cancel₀ _ hγ]
    apply Complex.ext
    · simp
    · simp; linarith

private def defaultBlockAddends {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (C : (Fin m → Fin n) → ℝ) : Fin m → Fin n → ℝ :=
  let z₀ : Fin m → Fin n := fun _ ↦ ⟨0, hn⟩
  let b₀ : Fin m := ⟨0, hm⟩
  fun b j ↦ if b = b₀ then C (Function.update z₀ b j) - ((m : ℝ) - 1) * C z₀
    else C (Function.update z₀ b j)

private lemma defaultBlockAddends_mod_of_piKronecker {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (C : (Fin m → Fin n) → ℝ) {γ φ : ℝ} (hγ : γ ≠ 0) {U : Fin m → Matrix (Fin n) (Fin n) ℂ}
    (hfac : encodedCostMatrix C γ = Complex.exp (Complex.I * φ) • Matrix.piKronecker U)
    (z : Fin m → Fin n) :
    ∃ k : ℤ, C z - ∑ b : Fin m, defaultBlockAddends hm hn C b (z b) =
      (k : ℝ) * (2 * Real.pi / γ) := by
  let z₀ : Fin m → Fin n := fun _ ↦ ⟨0, hn⟩
  let b₀ : Fin m := ⟨0, hm⟩
  have hdiag : ∀ w, Complex.exp (-Complex.I * (γ : ℂ) * (C w : ℂ)) =
      Complex.exp (Complex.I * (φ : ℂ)) * ∏ b, U b (w b) (w b) := fun w ↦ by
    simpa [Matrix.piKronecker_apply] using congrArg (fun M ↦ M w w) hfac
  have hprod_upd : ∏ b' : Fin m, Complex.exp (-Complex.I * (γ : ℂ) *
      (C (Function.update z₀ b' (z b')) : ℂ)) =
      Complex.exp (-Complex.I * (γ : ℂ) * (C z : ℂ)) *
        Complex.exp (-Complex.I * (γ : ℂ) * (C z₀ : ℂ)) ^ (m - 1) := by
    simp_rw [hdiag]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hinner : ∀ b, (∏ b', U b (Function.update z₀ b' (z b') b)
        (Function.update z₀ b' (z b') b)) = U b (z b) (z b) * U b (z₀ b) (z₀ b) ^ (m - 1) :=
      fun b ↦ by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ b), Function.update_self]
        congr 1
        have heq : ∀ b' ∈ Finset.univ.erase b, U b (Function.update z₀ b' (z b') b)
            (Function.update z₀ b' (z b') b) = U b (z₀ b) (z₀ b) := fun b' hb' ↦ by
          simp [Function.update_of_ne (Finset.ne_of_mem_erase hb').symm]
        rw [Finset.prod_congr rfl heq, Finset.prod_const,
          Finset.card_erase_of_mem (Finset.mem_univ b), Finset.card_univ, Fintype.card_fin]
    have hcomm : ∏ b', ∏ b, U b (Function.update z₀ b' (z b') b)
        (Function.update z₀ b' (z b') b) =
        (∏ b, U b (z b) (z b)) * (∏ b, U b (z₀ b) (z₀ b)) ^ (m - 1) := by
      rw [Finset.prod_comm]; simp_rw [hinner, Finset.prod_mul_distrib, Finset.prod_pow]
    have hpow : Complex.exp (Complex.I * (φ : ℂ)) ^ m =
        Complex.exp (Complex.I * (φ : ℂ)) ^ (m - 1) * Complex.exp (Complex.I * (φ : ℂ)) := by
      conv_lhs => rw [(Nat.sub_add_cancel hm).symm, pow_succ]
    rw [hcomm, hpow, mul_pow]; ring
  have hexp_lhs : ∏ b' : Fin m, Complex.exp (-Complex.I * (γ : ℂ) *
      (C (Function.update z₀ b' (z b')) : ℂ)) =
      Complex.exp (-Complex.I * (γ : ℂ) *
        ((∑ b' : Fin m, C (Function.update z₀ b' (z b')) : ℝ) : ℂ)) := by
    rw [← Complex.exp_sum, Complex.ofReal_sum, Finset.mul_sum]
  have hexp_rhs : Complex.exp (-Complex.I * (γ : ℂ) * (C z : ℂ)) *
      Complex.exp (-Complex.I * (γ : ℂ) * (C z₀ : ℂ)) ^ (m - 1) =
      Complex.exp (-Complex.I * (γ : ℂ) * ((C z + ((m : ℝ) - 1) * C z₀ : ℝ) : ℂ)) := by
    rw [← Complex.exp_nat_mul, ← Complex.exp_add]; congr 1
    have hmc : ((m - 1 : ℕ) : ℂ) = (m : ℂ) - 1 := by rw [Nat.cast_sub hm, Nat.cast_one]
    push_cast; rw [hmc]; ring
  rw [hexp_lhs, hexp_rhs] at hprod_upd
  have hsum_c : ∑ b, defaultBlockAddends hm hn C b (z b) =
      (∑ b', C (Function.update z₀ b' (z b'))) - ((m : ℝ) - 1) * C z₀ := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ b₀),
      ← Finset.add_sum_erase Finset.univ (fun b' ↦ C (Function.update z₀ b' (z b')))
        (Finset.mem_univ b₀)]
    have hrest : ∑ x ∈ Finset.univ.erase b₀, defaultBlockAddends hm hn C x (z x) =
        ∑ x ∈ Finset.univ.erase b₀, C (Function.update z₀ x (z x)) :=
      Finset.sum_congr rfl fun x hx ↦ by
        simp [defaultBlockAddends, b₀, z₀, Finset.ne_of_mem_erase hx]
    rw [hrest]; simp only [defaultBlockAddends, b₀, z₀, ↓reduceIte]; ring
  obtain ⟨k, hk⟩ := (exp_neg_I_mul_eq_iff hγ).mp hprod_upd.symm
  exact ⟨k, by rw [hsum_c]; linarith⟩

private lemma diagPhase_mem_unitaryGroup {n : ℕ} (f : Fin n → ℝ) (γ : ℝ) :
    (Matrix.diagonal fun j ↦ Complex.exp (-Complex.I * (γ : ℂ) * (f j : ℂ))) ∈
      Matrix.unitaryGroup (Fin n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
    Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one using 2; ext j
  have hnorm : ‖Complex.exp (-Complex.I * (γ : ℂ) * (f j : ℂ))‖ = 1 := by
    rw [Complex.norm_exp, show (-Complex.I * (γ : ℂ) * (f j : ℂ)).re = 0 by simp [mul_assoc],
      Real.exp_zero]
  rw [Pi.star_apply, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm]; simp

/-- **Modulo-$2\pi/\gamma$ characterization of multi-block factorization
(`\eqref{eq:additive-C}`)**: for $m \ge 1$, $n > 0$, and $\gamma \ne 0$, `encodedCostMatrix C γ`
factors as a Kronecker product of single-block unitaries (up to global phase) iff $C$ is
block-additive modulo $2\pi / \gamma$. -/
theorem exists_piKronecker_encodedCostMatrix_iff_mod {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (C : (Fin m → Fin n) → ℝ) {γ : ℝ} (hγ : γ ≠ 0) :
    (∃ (φ : ℝ) (U : Fin m → Matrix (Fin n) (Fin n) ℂ),
      (∀ b, U b ∈ Matrix.unitaryGroup (Fin n) ℂ) ∧
      encodedCostMatrix C γ = Complex.exp (Complex.I * φ) • Matrix.piKronecker U) ↔
    ∃ c : Fin m → Fin n → ℝ, ∀ z : Fin m → Fin n,
      ∃ k : ℤ, C z - ∑ b : Fin m, c b (z b) = (k : ℝ) * (2 * Real.pi / γ) := by
  refine ⟨fun ⟨φ, U, _, hfac⟩ ↦
    ⟨defaultBlockAddends hm hn C, defaultBlockAddends_mod_of_piKronecker hm hn C hγ hfac⟩,
    fun ⟨c, hc⟩ ↦ ⟨0, fun b ↦ Matrix.diagonal fun j ↦
      Complex.exp (-Complex.I * (γ : ℂ) * (c b j : ℂ)),
      fun b ↦ diagPhase_mem_unitaryGroup (c b) γ, ?_⟩⟩
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_smul]; ext z w
  by_cases hzw : z = w
  · subst hzw
    simp only [encodedCostMatrix_apply_same, Matrix.piKronecker_apply, Matrix.diagonal_apply_eq,
      ← Complex.exp_sum, ← Finset.mul_sum, ← Complex.ofReal_sum]
    exact (exp_neg_I_mul_eq_iff hγ).mpr (hc z)
  · rw [encodedCostMatrix_apply_ne _ _ hzw, Matrix.piKronecker_apply]
    obtain ⟨b, hb⟩ : ∃ b, z b ≠ w b := by
      by_contra hall; push Not at hall; exact hzw (funext hall)
    exact (Finset.prod_eq_zero (Finset.mem_univ b)
      (Matrix.diagonal_apply_ne (fun j ↦ Complex.exp (-Complex.I * (γ : ℂ) * (c b j : ℂ)))
        hb)).symm

/-- **Exact all-angle characterization of `\eqref{eq:additive-C}` (`main-ce-qaoa.tex:1528–1534`)**:
for $m \ge 1$ and $n > 0$, `encodedCostMatrix C γ` factors across blocks for every
$\gamma \in \mathbb{R}$ iff $C(z) = \sum_{b=0}^{m-1} c_b(z_b)$ for some per-block functions
$c_b : \mathrm{Fin}\,n \to \mathbb{R}$. -/
theorem forall_exists_piKronecker_encodedCostMatrix_iff_additive {m n : ℕ}
    (hm : 0 < m) (hn : 0 < n) (C : (Fin m → Fin n) → ℝ) :
    (∀ γ : ℝ, ∃ U : Fin m → Matrix (Fin n) (Fin n) ℂ,
      (∀ b, U b ∈ Matrix.unitaryGroup (Fin n) ℂ) ∧
      encodedCostMatrix C γ = Matrix.piKronecker U) ↔
    ∃ c : Fin m → Fin n → ℝ, ∀ z : Fin m → Fin n, C z = ∑ b : Fin m, c b (z b) := by
  refine ⟨fun hall ↦ ⟨defaultBlockAddends hm hn C, fun z ↦ ?_⟩,
    fun ⟨c, hc⟩ γ ↦ ⟨fun b ↦ Matrix.diagonal fun j ↦
      Complex.exp (-Complex.I * (γ : ℂ) * (c b j : ℂ)),
      fun b ↦ diagPhase_mem_unitaryGroup (c b) γ, ?_⟩⟩
  · set Δ : ℝ := C z - ∑ b : Fin m, defaultBlockAddends hm hn C b (z b)
    have hden_pos : 0 < 1 + |Δ| := by positivity
    let γ₀ : ℝ := 2 * Real.pi / (1 + |Δ|)
    have hγ₀_pos : 0 < γ₀ := div_pos (mul_pos zero_lt_two Real.pi_pos) hden_pos
    obtain ⟨U, _, hfac⟩ := hall γ₀
    obtain ⟨k, hk⟩ := defaultBlockAddends_mod_of_piKronecker hm hn C hγ₀_pos.ne'
      (show encodedCostMatrix C γ₀ = Complex.exp (Complex.I * (0 : ℝ)) • Matrix.piKronecker U by
        simp [hfac]) z
    have hdiv : 2 * Real.pi / γ₀ = 1 + |Δ| := by
      dsimp [γ₀]; field_simp [(mul_pos zero_lt_two Real.pi_pos).ne', hden_pos.ne']
    have hk0 : k = 0 := by
      by_contra hkne
      have hk_abs : (1 : ℝ) ≤ |(k : ℝ)| := by
        rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hkne
      have habs : |Δ| = |(k : ℝ)| * (1 + |Δ|) := by
        calc |Δ| = |(k : ℝ) * (2 * Real.pi / γ₀)| := congrArg abs hk
          _ = |(k : ℝ)| * (1 + |Δ|) := by rw [hdiv, abs_mul, abs_of_pos hden_pos]
      nlinarith [mul_le_mul_of_nonneg_right hk_abs hden_pos.le]
    rw [hk0, Int.cast_zero, zero_mul] at hk; exact sub_eq_zero.mp hk
  · ext z w; by_cases hzw : z = w
    · subst hzw; simp [encodedCostMatrix_apply_same, Matrix.piKronecker_apply, ← Complex.exp_sum,
        ← Finset.mul_sum, ← Complex.ofReal_sum, hc z]
    · rw [encodedCostMatrix_apply_ne _ _ hzw, Matrix.piKronecker_apply]
      obtain ⟨b, hb⟩ : ∃ b, z b ≠ w b := by by_contra h; push Not at h; exact hzw (funext h)
      exact (Finset.prod_eq_zero (Finset.mem_univ b)
        (Matrix.diagonal_apply_ne (fun j ↦ Complex.exp (-Complex.I * (γ : ℂ) * (c b j : ℂ)))
          hb)).symm

/-- **Proposition `\ref{prop:diag-entangler}` (part 1: operator-Schmidt rank of diagonal gate)**
(`main-ce-qaoa.tex:1551–1552`): the operator-Schmidt rank of `twoQuditDiagGate C z₀ b b' γ`
equals the matrix rank of `twoBlockPhaseMatrix C z₀ b b' γ`. -/
theorem operatorSchmidtRank_twoQuditDiagGate {m n : ℕ} (C : (Fin m → Fin n) → ℝ)
    (z₀ : Fin m → Fin n) (b b' : Fin m) (γ : ℝ) :
    operatorSchmidtRank (twoQuditDiagGate C z₀ b b' γ) =
      (twoBlockPhaseMatrix C z₀ b b' γ).rank := by
  let M := twoBlockPhaseMatrix C z₀ b b' γ
  let S := operatorSchmidtMatrix (twoQuditDiagGate C z₀ b b' γ)
  let P : Matrix (Fin n × Fin n) (Fin n) ℂ := Matrix.of fun p j ↦ if p.1 = j ∧ p.2 = j then 1 else 0
  let Q : Matrix (Fin n) (Fin n × Fin n) ℂ := Matrix.of fun k q ↦ if q.1 = k ∧ q.2 = k then 1 else 0
  have hS : S = P * M * Q := by
    ext ⟨j, j'⟩ ⟨k, k'⟩
    simp only [S, operatorSchmidtMatrix, twoQuditDiagGate, Matrix.of_apply, Matrix.mul_apply, P, Q]
    by_cases h : j = j' ∧ k = k'
    · rcases h with ⟨rfl, rfl⟩
      rw [Finset.sum_eq_single k (fun b₀ _ hb₀ ↦ by simp [hb₀.symm])
        (fun hk ↦ (hk (Finset.mem_univ _)).elim),
        Finset.sum_eq_single j (fun a _ ha ↦ by simp [ha.symm])
        (fun hj ↦ (hj (Finset.mem_univ _)).elim)]; simp [M]
    · rw [Matrix.diagonal_apply_ne _ fun hp ↦ h ⟨(Prod.ext_iff.mp hp).1, (Prod.ext_iff.mp hp).2⟩]
      symm; refine Finset.sum_eq_zero fun b₀ _ ↦ ?_
      by_cases hk : k = b₀ ∧ k' = b₀
      · have hj : j ≠ j' := fun hj' ↦ h ⟨hj', hk.1.trans hk.2.symm⟩
        rw [Finset.sum_eq_zero fun a _ ↦ by
          simp [show ¬(j = a ∧ j' = a) from fun ⟨h1, h2⟩ ↦ hj (h1.trans h2.symm)], zero_mul]
      · simp [hk]
  have hM : M = Pᵀ * S * Qᵀ := by
    ext j k
    simp only [Matrix.mul_apply, Matrix.transpose_apply, P, Q, S, operatorSchmidtMatrix,
      twoQuditDiagGate, M, twoBlockPhaseMatrix, Matrix.of_apply]
    rw [Finset.sum_eq_single (k, k) (fun q _ hq ↦ by
        simp [show ¬(q.1 = k ∧ q.2 = k) from fun ⟨h1, h2⟩ ↦ hq (Prod.ext h1 h2)])
        (fun hk ↦ (hk (Finset.mem_univ _)).elim),
      Finset.sum_eq_single (j, j) (fun p _ hp ↦ by
        simp [show ¬(p.1 = j ∧ p.2 = j) from fun ⟨h1, h2⟩ ↦ hp (Prod.ext h1 h2)])
        (fun hj ↦ (hj (Finset.mem_univ _)).elim)]; simp
  refine le_antisymm ?_ ?_
  · change S.rank ≤ M.rank; rw [hS]
    exact (Matrix.rank_mul_le_left (P * M) Q).trans (Matrix.rank_mul_le_right P M)
  · change M.rank ≤ S.rank; conv_lhs => rw [hM]
    exact (Matrix.rank_mul_le_left (Pᵀ * S) Qᵀ).trans (Matrix.rank_mul_le_right Pᵀ S)

/-- Rank-$\le 1$ characterization for complex matrices: `M.rank ≤ 1` iff `M` is an outer product
`M j k = a j * b k`. -/
theorem matrix_rank_le_one_iff_exists_mul {α β : Type*} [Fintype β] (M : Matrix α β ℂ) :
    M.rank ≤ 1 ↔ ∃ (a : α → ℂ) (b : β → ℂ), ∀ j k, M j k = a j * b k := by
  classical
  refine ⟨fun hrank ↦ ?_,
    fun ⟨a, b, hab⟩ ↦ by rw [Matrix.ext hab]; exact Matrix.rank_vecMulVec_le a b⟩
  by_cases hM : M = 0
  · exact ⟨0, 0, fun j k ↦ by simp [hM]⟩
  · obtain ⟨j₀, k₀, hjk⟩ : ∃ j k, M j k ≠ 0 := by
      by_contra h; push Not at h; exact hM (Matrix.ext h)
    let v₀ : α → ℂ := M.mulVecLin (Pi.single k₀ 1)
    have hv₀_ne : v₀ ≠ 0 := fun h0 ↦ hjk (by simpa [v₀] using congrFun h0 j₀)
    have hspan_le : Submodule.span ℂ {v₀} ≤ LinearMap.range M.mulVecLin := by
      rw [Submodule.span_le, Set.singleton_subset_iff]; exact ⟨Pi.single k₀ 1, rfl⟩
    have hfin_span : Module.finrank ℂ (Submodule.span ℂ {v₀}) = 1 := finrank_span_singleton hv₀_ne
    have hfin_range : Module.finrank ℂ (LinearMap.range M.mulVecLin) ≤ 1 := hrank
    have hmono := Submodule.finrank_mono hspan_le
    have hspan_eq := Submodule.eq_of_le_of_finrank_eq hspan_le (by omega)
    choose b hb using fun k ↦ Submodule.mem_span_singleton.mp
      (by rw [hspan_eq]; exact ⟨Pi.single k 1, rfl⟩ : M.mulVecLin (Pi.single k 1) ∈ _)
    refine ⟨v₀, b, fun j k ↦ ?_⟩
    have h1 := congrFun (hb k) j
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct] at h1
    rw [Finset.sum_eq_single k (fun x _ hxk ↦ by simp [Pi.single_eq_of_ne hxk])
      (fun hk ↦ (hk (Finset.mem_univ _)).elim)] at h1
    simpa [mul_comm] using h1.symm

/-- **Proposition `\ref{prop:diag-entangler}` (part 2: modulo-$2\pi/\gamma$ additivity criterion)**
(`main-ce-qaoa.tex:1537–1553`): for $n > 0$ and $\gamma \ne 0$, the two-qudit diagonal gate has
operator-Schmidt rank $\le 1$ iff $C_{b, b'}(j, k) = \alpha(j) + \beta(k) \pmod{2\pi/\gamma}$. -/
theorem operatorSchmidtRank_twoQuditDiagGate_le_one_iff {m n : ℕ} (hn : 0 < n)
    (C : (Fin m → Fin n) → ℝ) (z₀ : Fin m → Fin n) (b b' : Fin m) {γ : ℝ} (hγ : γ ≠ 0) :
    operatorSchmidtRank (twoQuditDiagGate C z₀ b b' γ) ≤ 1 ↔
      ∃ α β : Fin n → ℝ, ∀ j k : Fin n,
        ∃ z : ℤ, twoBlockCost C z₀ b b' j k - (α j + β k) = (z : ℝ) * (2 * Real.pi / γ) := by
  rw [operatorSchmidtRank_twoQuditDiagGate, matrix_rank_le_one_iff_exists_mul]
  refine ⟨fun ⟨u, v, huv⟩ ↦ ?_, fun ⟨α, β, hαβ⟩ ↦ ?_⟩
  · let j₀ : Fin n := ⟨0, hn⟩
    refine ⟨fun j ↦ twoBlockCost C z₀ b b' j j₀ - twoBlockCost C z₀ b b' j₀ j₀,
      fun k ↦ twoBlockCost C z₀ b b' j₀ k, fun j k ↦ ?_⟩
    have hcross : twoBlockPhaseMatrix C z₀ b b' γ j k * twoBlockPhaseMatrix C z₀ b b' γ j₀ j₀ =
        twoBlockPhaseMatrix C z₀ b b' γ j j₀ * twoBlockPhaseMatrix C z₀ b b' γ j₀ k := by
      simp only [huv]; ring
    simp only [twoBlockPhaseMatrix_apply, ← Complex.exp_add] at hcross
    have hmul := congrArg (· * Complex.exp (Complex.I * (γ : ℂ) *
      (twoBlockCost C z₀ b b' j₀ j₀ : ℂ))) hcross
    rw [← Complex.exp_add, ← Complex.exp_add] at hmul
    refine (exp_neg_I_mul_eq_iff hγ).mp ?_; convert hmul using 2 <;> push_cast <;> ring
  · refine ⟨fun j ↦ Complex.exp (-Complex.I * (γ : ℂ) * (α j : ℂ)),
      fun k ↦ Complex.exp (-Complex.I * (γ : ℂ) * (β k : ℂ)), fun j k ↦ ?_⟩
    rw [twoBlockPhaseMatrix_apply, ← Complex.exp_add,
      show -Complex.I * (γ : ℂ) * (α j : ℂ) + -Complex.I * (γ : ℂ) * (β k : ℂ) =
        -Complex.I * (γ : ℂ) * ((α j + β k : ℝ) : ℂ) by push_cast; ring,
      exp_neg_I_mul_eq_iff hγ]
    exact hαβ j k

/-- **Proposition `\ref{prop:diag-entangler}` (entangling criterion)**
(`main-ce-qaoa.tex:1544–1548`): for $n > 0$ and $\gamma \ne 0$, the diagonal two-qudit gate has
operator-Schmidt rank $> 1$ (equivalently `1 < (twoBlockPhaseMatrix C z₀ b b' γ).rank`) iff
$C_{b, b'}$ is not additive modulo $2\pi/\gamma$. -/
theorem one_lt_operatorSchmidtRank_twoQuditDiagGate_iff {m n : ℕ} (hn : 0 < n)
    (C : (Fin m → Fin n) → ℝ) (z₀ : Fin m → Fin n) (b b' : Fin m) {γ : ℝ} (hγ : γ ≠ 0) :
    1 < operatorSchmidtRank (twoQuditDiagGate C z₀ b b' γ) ↔
      ¬ ∃ α β : Fin n → ℝ, ∀ j k : Fin n,
        ∃ z : ℤ, twoBlockCost C z₀ b b' j k - (α j + β k) = (z : ℝ) * (2 * Real.pi / γ) := by
  rw [← not_le, operatorSchmidtRank_twoQuditDiagGate_le_one_iff hn C z₀ b b' hγ]

end DiagonalEntangler

/-! ### 2. Block-interaction graph, layer ensembles, and Errata Item 5 witness -/

section BlockInteractionGraphAndErrata

/-- Cross-block non-additive coupling predicate on distinct blocks $b \ne b'$
(`main-ce-qaoa.tex:1561, 1572`). -/
def IsCoupledBlockPair {m n : ℕ} (pen : (Fin m → Fin n) → ℝ) (b b' : Fin m) : Prop :=
  b ≠ b' ∧ ∃ (z₀ : Fin m → Fin n) (j₁ j₂ k₁ k₂ : Fin n),
    twoBlockCost pen z₀ b b' j₁ k₁ + twoBlockCost pen z₀ b b' j₂ k₂ ≠
      twoBlockCost pen z₀ b b' j₁ k₂ + twoBlockCost pen z₀ b b' j₂ k₁

private lemma twoBlockCost_comm {m n : ℕ} (pen : (Fin m → Fin n) → ℝ) (z₀ : Fin m → Fin n)
    {b b' : Fin m} (hbb : b ≠ b') (j k : Fin n) :
    twoBlockCost pen z₀ b' b k j = twoBlockCost pen z₀ b b' j k := by
  simp [twoBlockCost, Function.update_comm hbb.symm]

/-- Induced block-interaction graph of $H_{\mathrm{pen}}$ on `Fin m` (`main-ce-qaoa.tex:1572`). -/
def blockInteractionGraph {m n : ℕ} (pen : (Fin m → Fin n) → ℝ) : SimpleGraph (Fin m) where
  Adj := IsCoupledBlockPair pen
  symm := ⟨fun _ _ ⟨hne, z₀, j₁, j₂, k₁, k₂, hdiff⟩ ↦ ⟨hne.symm, z₀, k₁, k₂, j₁, j₂, by
    simp_rw [twoBlockCost_comm pen z₀ hne]; intro heq; exact hdiff (by linarith)⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

lemma blockInteractionGraph_adj {m n : ℕ} (pen : (Fin m → Fin n) → ℝ) (b b' : Fin m) :
    (blockInteractionGraph pen).Adj b b' ↔ IsCoupledBlockPair pen b b' := Iff.rfl

/-- Distinct blocks $b \ne b'$ are adjacent in `blockInteractionGraph pen` iff ($n > 0$) for some
spectator assignment $z_0$, `twoBlockCost pen z₀ b b'` is not of the additive form
$\alpha(j) + \beta(k)$ (`main-ce-qaoa.tex:1561`). -/
theorem blockInteractionGraph_adj_iff_not_additive {m n : ℕ} (hn : 0 < n)
    (pen : (Fin m → Fin n) → ℝ) {b b' : Fin m} (hbb : b ≠ b') :
    (blockInteractionGraph pen).Adj b b' ↔
      ∃ z₀ : Fin m → Fin n, ¬ ∃ α β : Fin n → ℝ,
        ∀ j k : Fin n, twoBlockCost pen z₀ b b' j k = α j + β k := by
  refine ⟨fun ⟨_, z₀, j₁, j₂, k₁, k₂, hne⟩ ↦ ⟨z₀, fun ⟨α, β, hαβ⟩ ↦ hne (by simp [hαβ]; ring)⟩,
    fun ⟨z₀, hnot⟩ ↦ ⟨hbb, z₀, ?_⟩⟩
  by_contra hall; push Not at hall; let j₀ : Fin n := ⟨0, hn⟩
  refine hnot ⟨fun j ↦ twoBlockCost pen z₀ b b' j j₀ - twoBlockCost pen z₀ b b' j₀ j₀,
    fun k ↦ twoBlockCost pen z₀ b b' j₀ k, fun j k ↦ by linarith [hall j j₀ k j₀]⟩

/-- Two-block cross-difference $\Delta_{b, b'}(j_1, j_2, k_1, k_2; z_0)$ measuring failure of
additivity across $(b, b')$. -/
def twoBlockCrossDiff {m n : ℕ} (pen : (Fin m → Fin n) → ℝ) (z₀ : Fin m → Fin n)
    (b b' : Fin m) (j₁ j₂ k₁ k₂ : Fin n) : ℝ :=
  twoBlockCost pen z₀ b b' j₁ k₁ + twoBlockCost pen z₀ b b' j₂ k₂ -
    twoBlockCost pen z₀ b b' j₁ k₂ - twoBlockCost pen z₀ b b' j₂ k₁

lemma twoBlockCrossDiff_def {m n : ℕ} (pen : (Fin m → Fin n) → ℝ) (z₀ : Fin m → Fin n)
    (b b' : Fin m) (j₁ j₂ k₁ k₂ : Fin n) :
    twoBlockCrossDiff pen z₀ b b' j₁ j₂ k₁ k₂ =
      twoBlockCost pen z₀ b b' j₁ k₁ + twoBlockCost pen z₀ b b' j₂ k₂ -
        twoBlockCost pen z₀ b b' j₁ k₂ - twoBlockCost pen z₀ b b' j₂ k₁ := rfl

/-- Characterization of `1 < operatorSchmidtRank (twoQuditDiagGate C z₀ b b' γ)` as existence
of a non-resonant two-block cross-difference (`Complex.exp (-I * γ * crossDiff) ≠ 1`). -/
theorem one_lt_operatorSchmidtRank_twoQuditDiagGate_iff_exists_exp_ne_one {m n : ℕ} (hn : 0 < n)
    (C : (Fin m → Fin n) → ℝ) (z₀ : Fin m → Fin n) (b b' : Fin m) (γ : ℝ) :
    1 < operatorSchmidtRank (twoQuditDiagGate C z₀ b b' γ) ↔
      ∃ j₁ j₂ k₁ k₂ : Fin n,
        Complex.exp (-Complex.I * (γ : ℂ) *
          (twoBlockCrossDiff C z₀ b b' j₁ j₂ k₁ k₂ : ℂ)) ≠ 1 := by
  rw [operatorSchmidtRank_twoQuditDiagGate, ← not_le, matrix_rank_le_one_iff_exists_mul]
  constructor
  · intro hnot
    by_contra hall; push Not at hall; apply hnot
    let j₀ : Fin n := ⟨0, hn⟩
    refine ⟨fun j ↦ twoBlockPhaseMatrix C z₀ b b' γ j j₀ *
        (twoBlockPhaseMatrix C z₀ b b' γ j₀ j₀)⁻¹,
      fun k ↦ twoBlockPhaseMatrix C z₀ b b' γ j₀ k, fun j k ↦ ?_⟩
    have hcd := hall j j₀ k j₀
    have hmul : twoBlockPhaseMatrix C z₀ b b' γ j k * twoBlockPhaseMatrix C z₀ b b' γ j₀ j₀ =
        twoBlockPhaseMatrix C z₀ b b' γ j j₀ * twoBlockPhaseMatrix C z₀ b b' γ j₀ k := by
      have hdiff : twoBlockPhaseMatrix C z₀ b b' γ j k * twoBlockPhaseMatrix C z₀ b b' γ j₀ j₀ =
          Complex.exp (-Complex.I * (γ : ℂ) * (twoBlockCrossDiff C z₀ b b' j j₀ k j₀ : ℂ)) *
            (twoBlockPhaseMatrix C z₀ b b' γ j j₀ * twoBlockPhaseMatrix C z₀ b b' γ j₀ k) := by
        simp only [twoBlockPhaseMatrix_apply, twoBlockCrossDiff, ← Complex.exp_add]
        congr 1; push_cast; ring
      rw [hdiff, hcd, one_mul]
    have hne : twoBlockPhaseMatrix C z₀ b b' γ j₀ j₀ ≠ 0 := Complex.exp_ne_zero _
    rw [mul_assoc, mul_comm (twoBlockPhaseMatrix C z₀ b b' γ j₀ j₀)⁻¹ _, ← mul_assoc, ← hmul,
      mul_inv_cancel_right₀ hne]
  · rintro ⟨j₁, j₂, k₁, k₂, hne⟩ ⟨u, v, huv⟩
    apply hne
    have h11 := huv j₁ k₁; have h22 := huv j₂ k₂
    have h12 := huv j₁ k₂; have h21 := huv j₂ k₁
    have heq : twoBlockPhaseMatrix C z₀ b b' γ j₁ k₁ * twoBlockPhaseMatrix C z₀ b b' γ j₂ k₂ =
        twoBlockPhaseMatrix C z₀ b b' γ j₁ k₂ * twoBlockPhaseMatrix C z₀ b b' γ j₂ k₁ := by
      rw [h11, h22, h12, h21]; ring
    simp only [twoBlockPhaseMatrix_apply, ← Complex.exp_add] at heq
    have hdiv := congrArg (· * (Complex.exp (-Complex.I * (γ : ℂ) *
      ((twoBlockCost C z₀ b b' j₁ k₂ + twoBlockCost C z₀ b b' j₂ k₁ : ℝ) : ℂ)))⁻¹) heq
    rw [← Complex.exp_neg] at hdiv
    simp only [← Complex.exp_add] at hdiv
    convert hdiv using 2
    · simp only [twoBlockCrossDiff]; push_cast; ring
    · rw [← Complex.exp_zero]; congr 1; push_cast; ring

/-- Pairwise (at-most-2-body across blocks) penalty predicate: for every distinct block pair
$b \ne b'$, `twoBlockCrossDiff pen z₀ b b'` is independent of spectator block assignments $z_0$
(satisfied automatically whenever $m \le 2$ and by all QUBO / pairwise penalties such as
`colCollisionPenalty`). -/
def IsPairwisePenalty {m n : ℕ} (pen : (Fin m → Fin n) → ℝ) : Prop :=
  ∀ {b b' : Fin m}, b ≠ b' → ∀ (z₀ z₁ : Fin m → Fin n) (j₁ j₂ k₁ k₂ : Fin n),
    twoBlockCrossDiff pen z₀ b b' j₁ j₂ k₁ k₂ = twoBlockCrossDiff pen z₁ b b' j₁ j₂ k₁ k₂

private lemma sum_update_update {m n : ℕ} {b b' : Fin m} (hbb : b ≠ b')
    (f : Fin m → Fin n → ℝ) (z : Fin m → Fin n) (j k : Fin n) :
    (∑ x : Fin m, f x (Function.update (Function.update z b j) b' k x)) =
      f b j + f b' k + ∑ x ∈ (Finset.univ.erase b).erase b', f x (z x) := by
  have hb'_mem : b' ∈ Finset.univ.erase b := Finset.mem_erase.mpr ⟨hbb.symm, Finset.mem_univ _⟩
  let g : Fin m → ℝ := fun x ↦ f x (Function.update (Function.update z b j) b' k x)
  rw [← Finset.add_sum_erase Finset.univ g (Finset.mem_univ b),
    ← Finset.add_sum_erase (Finset.univ.erase b) g hb'_mem]
  have hgb : g b = f b j := by simp [g, Function.update_of_ne hbb]
  have hgb' : g b' = f b' k := by simp [g]
  rw [hgb, hgb', ← add_assoc]
  congr 1
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  have hxb' : x ≠ b' := (Finset.mem_erase.mp hx).1
  have hxb : x ≠ b := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
  simp [g, Function.update_of_ne hxb', Function.update_of_ne hxb]

/-- Every constant penalty satisfies `IsPairwisePenalty`. -/
theorem isPairwisePenalty_const {m n : ℕ} (c : ℝ) :
    IsPairwisePenalty (fun _ : Fin m → Fin n ↦ c) := fun _ _ _ _ _ _ _ ↦ by
  simp [twoBlockCrossDiff_def, twoBlockCost_def]

/-- Every block-additive (linear-forbid) penalty satisfies `IsPairwisePenalty`. -/
theorem isPairwisePenalty_additive {m n : ℕ} (f : Fin m → Fin n → ℝ) :
    IsPairwisePenalty (fun z ↦ ∑ b : Fin m, f b (z b)) := fun hbb z₀ z₁ j₁ j₂ k₁ k₂ ↦ by
  simp only [twoBlockCrossDiff_def, twoBlockCost_def, sum_update_update hbb]
  ring

/-- Sums of pairwise penalties remain pairwise. -/
theorem IsPairwisePenalty.add {m n : ℕ} {p₁ p₂ : (Fin m → Fin n) → ℝ}
    (hp₁ : IsPairwisePenalty p₁) (hp₂ : IsPairwisePenalty p₂) :
    IsPairwisePenalty (fun z ↦ p₁ z + p₂ z) := fun hbb z₀ z₁ j₁ j₂ k₁ k₂ ↦ by
  have h₁ := hp₁ hbb z₀ z₁ j₁ j₂ k₁ k₂
  have h₂ := hp₂ hbb z₀ z₁ j₁ j₂ k₁ k₂
  simp only [twoBlockCrossDiff_def, twoBlockCost_def] at h₁ h₂ ⊢
  linarith

/-- Scalar multiples of pairwise penalties remain pairwise. -/
theorem IsPairwisePenalty.smul {m n : ℕ} (a : ℝ) {p : (Fin m → Fin n) → ℝ}
    (hp : IsPairwisePenalty p) :
    IsPairwisePenalty (fun z ↦ a * p z) := fun hbb z₀ z₁ j₁ j₂ k₁ k₂ ↦ by
  have h := hp hbb z₀ z₁ j₁ j₂ k₁ k₂
  simp only [twoBlockCrossDiff_def, twoBlockCost_def] at h ⊢
  linear_combination a * h

/-- Finite sums of pairwise penalties remain pairwise. -/
theorem isPairwisePenalty_finset_sum {ι : Type*} {m n : ℕ} (s : Finset ι)
    (p : ι → (Fin m → Fin n) → ℝ) (hp : ∀ i ∈ s, IsPairwisePenalty (p i)) :
    IsPairwisePenalty (fun z ↦ ∑ i ∈ s, p i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro _ _ _ _ _ _ _ _; simp [twoBlockCrossDiff_def, twoBlockCost_def]
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact IsPairwisePenalty.add (hp i (Finset.mem_insert_self i s))
      (ih fun j hj ↦ hp j (Finset.mem_insert_of_mem hj))

/-- Every single squared affine block constraint $(\sum_b f_b(z_b) - c)^2$ satisfies
`IsPairwisePenalty`. -/
theorem isPairwisePenalty_sq_affine {m n : ℕ} (f : Fin m → Fin n → ℝ) (c : ℝ) :
    IsPairwisePenalty (fun z ↦ ((∑ b : Fin m, f b (z b)) - c) ^ 2) :=
  fun hbb z₀ z₁ j₁ j₂ k₁ k₂ ↦ by
    calc twoBlockCrossDiff (fun z ↦ ((∑ b : Fin m, f b (z b)) - c) ^ 2)
          z₀ _ _ j₁ j₂ k₁ k₂
        = 2 * (f _ j₁ - f _ j₂) * (f _ k₁ - f _ k₂) := by
            simp only [twoBlockCrossDiff_def, twoBlockCost_def, sum_update_update hbb]; ring
      _ = twoBlockCrossDiff (fun z ↦ ((∑ b : Fin m, f b (z b)) - c) ^ 2)
            z₁ _ _ j₁ j₂ k₁ k₂ := by
            simp only [twoBlockCrossDiff_def, twoBlockCost_def, sum_update_update hbb]; ring

/-- Every penalty formed as a weighted sum of squared affine constraints plus a linear forbid term
(as in Definition `\ref{def:kernel-requirement}`(a)) automatically satisfies
`IsPairwisePenalty`. -/
theorem isPairwisePenalty_sum_sq_affine_add_linear {ι : Type*} {m n : ℕ} (s : Finset ι)
    (coeff : ι → ℝ) (f : ι → Fin m → Fin n → ℝ) (c : ι → ℝ) (lin : Fin m → Fin n → ℝ) :
    IsPairwisePenalty (fun z ↦
      (∑ i ∈ s, coeff i * ((∑ b : Fin m, f i b (z b)) - c i) ^ 2) +
        ∑ b : Fin m, lin b (z b)) :=
  IsPairwisePenalty.add
    (isPairwisePenalty_finset_sum s _ fun i _ ↦
      IsPairwisePenalty.smul (coeff i) (isPairwisePenalty_sq_affine (f i) (c i)))
    (isPairwisePenalty_additive lin)

private lemma twoBlockCrossDiff_colCollisionPenalty {n : ℕ} {b b' : Fin n} (hbb : b ≠ b')
    (z₀ : Fin n → Fin n) (j₁ j₂ k₁ k₂ : Fin n) :
    twoBlockCrossDiff (colCollisionPenalty n) z₀ b b' j₁ j₂ k₁ k₂ =
      ∑ l : Fin n, 2 * ((if j₁ = l then (1 : ℝ) else 0) - (if j₂ = l then 1 else 0)) *
        ((if k₁ = l then (1 : ℝ) else 0) - (if k₂ = l then 1 else 0)) := by
  let S_rest : Finset (Fin n) := (Finset.univ.erase b).erase b'
  have hb'_mem : b' ∈ Finset.univ.erase b := Finset.mem_erase.mpr ⟨hbb.symm, Finset.mem_univ _⟩
  have hcard : ∀ (j k l : Fin n),
      ((Finset.univ.filter fun x ↦ Function.update (Function.update z₀ b j) b' k x = l).card : ℝ)
        = (if j = l then 1 else 0) + (if k = l then 1 else 0) +
          ((S_rest.filter fun x ↦ z₀ x = l).card : ℝ) := fun j k l ↦ by
    have huniv : (Finset.univ : Finset (Fin n)) = insert b (insert b' S_rest) := by
      rw [Finset.insert_erase hb'_mem, Finset.insert_erase (Finset.mem_univ b)]
    have hrest_eq : S_rest.filter (fun x ↦
        Function.update (Function.update z₀ b j) b' k x = l) = S_rest.filter (fun x ↦ z₀ x = l) :=
      Finset.filter_congr fun x hx ↦ by
        have hxb' : x ≠ b' := (Finset.mem_erase.mp hx).1
        have hxb : x ≠ b := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
        simp [hxb', hxb]
    rw [huniv, Finset.filter_insert, Finset.filter_insert, hrest_eq]
    have hnb : b ∉ insert b' S_rest := by simp [S_rest, hbb]
    have hnb' : b' ∉ S_rest := Finset.notMem_erase b' _
    simp only [Function.update_self, Function.update_of_ne hbb]
    split_ifs <;> simp_all [Finset.card_insert_of_notMem] <;> ring
  simp only [twoBlockCrossDiff, twoBlockCost, colCollisionPenalty_def, hcard,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun l _ ↦ by ring

/-- `permConstraintKernel n obj` has pairwise (spectator-independent) two-block cross-differences
for every $n$. -/
theorem isPairwisePenalty_permConstraintKernel {n : ℕ} (obj : (Fin n → Fin n) → ℝ) :
    IsPairwisePenalty (permConstraintKernel n obj).pen := fun {_ _} hbb z₀ z₁ j₁ j₂ k₁ k₂ ↦ by
  simp only [permConstraintKernel_pen]
  rw [twoBlockCrossDiff_colCollisionPenalty hbb, twoBlockCrossDiff_colCollisionPenalty hbb]

/-- For $n \ge 2$, `colCollisionPenalty n` couples every pair of distinct blocks, so
`blockInteractionGraph (permConstraintKernel n obj).pen` is the complete graph `⊤`. -/
theorem blockInteractionGraph_permConstraintKernel_eq_top {n : ℕ} (hn : 2 ≤ n)
    (obj : (Fin n → Fin n) → ℝ) :
    blockInteractionGraph (permConstraintKernel n obj).pen = ⊤ := by
  ext b b'; simp only [SimpleGraph.top_adj]; refine ⟨fun h ↦ h.1, fun hbb ↦ ⟨hbb, ?_⟩⟩
  let u0 : Fin n := ⟨0, by omega⟩; let u1 : Fin n := ⟨1, by omega⟩
  have hu01 : u0 ≠ u1 := fun h ↦ by have hv := congrArg Fin.val h; dsimp [u0, u1] at hv; omega
  refine ⟨fun _ ↦ u0, u0, u1, u0, u1, fun heq ↦ ?_⟩
  have h0 : twoBlockCrossDiff (colCollisionPenalty n) (fun _ ↦ u0) b b' u0 u1 u0 u1 = 0 := by
    rw [permConstraintKernel_pen] at heq; unfold twoBlockCrossDiff; linarith
  rw [twoBlockCrossDiff_colCollisionPenalty hbb,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u0),
    ← Finset.add_sum_erase (Finset.univ.erase u0) _
      (Finset.mem_erase.mpr ⟨hu01.symm, Finset.mem_univ u1⟩),
    Finset.sum_eq_zero fun x hx ↦ by
      simp [(Finset.mem_erase.mp hx).1.symm,
        (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1.symm]] at h0
  simp only [↓reduceIte, hu01, hu01.symm] at h0; norm_num at h0

/-- For every $n \ge 1$, the block-interaction graph of `permConstraintKernel n obj` is
connected. -/
theorem connected_blockInteractionGraph_permConstraintKernel {n : ℕ} (hn : 1 ≤ n)
    (obj : (Fin n → Fin n) → ℝ) :
    (blockInteractionGraph (permConstraintKernel n obj).pen).Connected := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rcases eq_or_lt_of_le hn with rfl | hn2
  · rw [SimpleGraph.connected_iff_exists_forall_reachable]
    exact ⟨0, fun v ↦ by rw [Subsingleton.elim v 0]⟩
  · rw [blockInteractionGraph_permConstraintKernel_eq_top hn2 obj]; exact SimpleGraph.connected_top

/-- **Errata Item 5 (resonant penalty unitary on $n = 2$ at $\gamma = \pi$)**:
for `permConstraintKernel 2 obj`, $\pi \in \mathrm{coarseAngleGrid}\,2$, the interaction graph is
connected, yet $e^{-i\pi H_{\mathrm{pen}}} = I_4$ because every $2 \times 2$ column-collision
penalty is an even integer (`0` on permutations, `2` on collisions). -/
theorem encodedCostMatrix_permConstraintKernel_two_pi (obj : (Fin 2 → Fin 2) → ℝ) :
    Real.pi ∈ coarseAngleGrid 2 ∧
      (blockInteractionGraph (permConstraintKernel 2 obj).pen).Connected ∧
      encodedCostMatrix (permConstraintKernel 2 obj).pen Real.pi = 1 := by
  refine ⟨pi_mem_coarseAngleGrid (by decide),
    connected_blockInteractionGraph_permConstraintKernel (by decide) obj, ?_⟩
  ext z w; by_cases hzw : z = w
  · subst hzw; rw [encodedCostMatrix_apply_same, Matrix.one_apply_eq]
    have hpen : (permConstraintKernel 2 obj).pen z = 0 ∨
        (permConstraintKernel 2 obj).pen z = 2 := by
      rw [permConstraintKernel_pen, colCollisionPenalty_def]
      have hcard : ∀ l : Fin 2, ((Finset.univ.filter fun x : Fin 2 ↦ z x = l).card : ℝ) =
          (if z 0 = l then 1 else 0) + (if z 1 = l then 1 else 0) := fun l ↦ by
        rw [Finset.card_eq_sum_ones, Finset.sum_filter, Fin.sum_univ_two]; push_cast; rfl
      simp only [Fin.sum_univ_two, hcard]
      generalize z 0 = a, z 1 = b; fin_cases a <;> fin_cases b <;> norm_num
    rcases hpen with hp0 | hp2
    · simp [hp0]
    · rw [hp2]; push_cast
      rw [show -Complex.I * (Real.pi : ℂ) * (2 : ℂ) = (-1 : ℤ) * (2 * Real.pi * Complex.I) by
        push_cast; ring, Complex.exp_int_mul_two_pi_mul_I]
  · rw [encodedCostMatrix_apply_ne _ _ hzw, Matrix.one_apply_ne hzw]

/-- Bundled unitary-group element $e^{-i\gamma C}$ on `Fin m → Fin n`. -/
def encodedCostUnitary {m n : ℕ} (C : (Fin m → Fin n) → ℝ) (γ : ℝ) :
    Matrix.unitaryGroup (Fin m → Fin n) ℂ :=
  ⟨encodedCostMatrix C γ, encodedCostMatrix_mem_unitaryGroup C γ⟩

@[simp] lemma coe_encodedCostUnitary {m n : ℕ} (C : (Fin m → Fin n) → ℝ) (γ : ℝ) :
    (encodedCostUnitary C γ : Matrix (Fin m → Fin n) (Fin m → Fin n) ℂ) =
      encodedCostMatrix C γ := rfl

lemma continuous_encodedCostUnitary {m n : ℕ} (C : (Fin m → Fin n) → ℝ) :
    Continuous (encodedCostUnitary C) := by
  refine Continuous.subtype_mk (continuous_pi fun z ↦ continuous_pi fun w ↦ ?_) _
  by_cases hzw : z = w
  · subst hzw; simp only [encodedCostMatrix_apply_same]
    exact Complex.continuous_exp.comp
      ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)
  · simp only [encodedCostMatrix_apply_ne _ _ hzw]; exact continuous_const

/-- Per-block Kronecker unitary $\bigotimes_{b=0}^{m-1} R_b$ on `Fin m → Fin n`
(`\eqref{eq:optionB-layer}`). -/
def blockProductUnitary {m n : ℕ} (R : Fin m → Matrix.unitaryGroup (Fin n) ℂ) :
    Matrix.unitaryGroup (Fin m → Fin n) ℂ :=
  ⟨Matrix.piKronecker fun b ↦ (R b : Matrix (Fin n) (Fin n) ℂ), by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
      Matrix.piKronecker_conjTranspose, Matrix.piKronecker_mul]
    have hu : ∀ b : Fin m, (R b : Matrix (Fin n) (Fin n) ℂ) *
        (R b : Matrix (Fin n) (Fin n) ℂ)ᴴ = 1 := fun b ↦ Matrix.mem_unitaryGroup_iff.mp (R b).2
    simp [hu]⟩

@[simp] lemma coe_blockProductUnitary {m n : ℕ}
    (R : Fin m → Matrix.unitaryGroup (Fin n) ℂ) :
    (blockProductUnitary R : Matrix (Fin m → Fin n) (Fin m → Fin n) ℂ) =
      Matrix.piKronecker fun b ↦ (R b : Matrix (Fin n) (Fin n) ℂ) := rfl

lemma continuous_blockProductUnitary {m n : ℕ} :
    Continuous (blockProductUnitary (m := m) (n := n)) :=
  Continuous.subtype_mk (continuous_pi fun z ↦ continuous_pi fun w ↦ by
    simp only [Matrix.piKronecker_apply]
    exact continuous_finsetProd _ fun b _ ↦ (continuous_apply b).subtype_val.matrix_elem _ _) _

/-- Blockwise Kronecker product of single-block two-copy operators $A_b$ on `Fin 2 → Fin n`,
lifted to the global two-copy space `Fin 2 → Fin m → Fin n`. -/
def twoCopyBlockKronecker {m n : ℕ}
    (A : Fin m → Matrix (Fin 2 → Fin n) (Fin 2 → Fin n) ℂ) :
    Matrix (Fin 2 → Fin m → Fin n) (Fin 2 → Fin m → Fin n) ℂ :=
  (Matrix.piKronecker A).submatrix (Equiv.piComm _) (Equiv.piComm _)

@[simp] lemma twoCopyBlockKronecker_apply {m n : ℕ}
    (A : Fin m → Matrix (Fin 2 → Fin n) (Fin 2 → Fin n) ℂ) (σ τ : Fin 2 → Fin m → Fin n) :
    twoCopyBlockKronecker A σ τ = ∏ b : Fin m, A b (fun r ↦ σ r b) (fun r ↦ τ r b) := by
  simp [twoCopyBlockKronecker, Matrix.piKronecker_apply]; rfl

@[simp] lemma twoCopyBlockKronecker_mul {m n : ℕ}
    (A B : Fin m → Matrix (Fin 2 → Fin n) (Fin 2 → Fin n) ℂ) :
    twoCopyBlockKronecker A * twoCopyBlockKronecker B =
      twoCopyBlockKronecker (fun b ↦ A b * B b) := by
  simp [twoCopyBlockKronecker, Matrix.submatrix_mul_equiv, Matrix.piKronecker_mul]

@[simp] lemma twoCopyBlockKronecker_conjTranspose {m n : ℕ}
    (A : Fin m → Matrix (Fin 2 → Fin n) (Fin 2 → Fin n) ℂ) :
    (twoCopyBlockKronecker A)ᴴ = twoCopyBlockKronecker (fun b ↦ (A b)ᴴ) := by
  ext σ τ; simp [twoCopyBlockKronecker, Matrix.piKronecker_apply]

@[simp] lemma twoCopyBlockKronecker_one {m n : ℕ} :
    twoCopyBlockKronecker
      (fun _ : Fin m ↦ (1 : Matrix (Fin 2 → Fin n) (Fin 2 → Fin n) ℂ)) = 1 := by
  simp [twoCopyBlockKronecker, Matrix.piKronecker_one]

@[simp] lemma twoCopyBlockKronecker_trace {m n : ℕ}
    (A : Fin m → Matrix (Fin 2 → Fin n) (Fin 2 → Fin n) ℂ) :
    (twoCopyBlockKronecker A).trace = ∏ b : Fin m, (A b).trace := by
  rw [← Matrix.trace_piKronecker]
  simp only [twoCopyBlockKronecker, Matrix.trace, Matrix.diag_apply, Matrix.submatrix_apply]
  exact Equiv.sum_comp (Equiv.piComm _) fun x ↦ Matrix.piKronecker A x x

@[simp] lemma twoCopyBlockKronecker_swapTensor {m n : ℕ} :
    twoCopyBlockKronecker (fun _ : Fin m ↦ Matrix.swapTensor (Fin n)) =
      Matrix.swapTensor (Fin m → Fin n) := by
  ext σ τ; simp only [twoCopyBlockKronecker_apply, Matrix.swapTensor_apply]
  by_cases h : σ 0 = τ 1 ∧ σ 1 = τ 0
  · simp [h.1, h.2]
  · simp only [h, ↓reduceIte]
    obtain ⟨b, hb⟩ : ∃ b, ¬(σ 0 b = τ 1 b ∧ σ 1 b = τ 0 b) := by
      by_contra hall; push Not at hall
      exact h ⟨funext fun b ↦ (hall b).1, funext fun b ↦ (hall b).2⟩
    exact Finset.prod_eq_zero (Finset.mem_univ b) (by simp [hb])

lemma piKronecker_two_blockProductUnitary {m n : ℕ}
    (R : Fin m → Matrix.unitaryGroup (Fin n) ℂ) :
    Matrix.piKronecker (fun _ : Fin 2 ↦
      (blockProductUnitary R : Matrix (Fin m → Fin n) (Fin m → Fin n) ℂ)) =
      twoCopyBlockKronecker (fun b ↦
        Matrix.piKronecker (fun _ : Fin 2 ↦ (R b : Matrix (Fin n) (Fin n) ℂ))) := by
  ext σ τ
  simp only [coe_blockProductUnitary, Matrix.piKronecker_apply, twoCopyBlockKronecker_apply]
  exact Finset.prod_comm

/-- Local $\{I, \mathrm{SWAP}\}^m$ basis operator `blockSwapBasis η` on `Fin 2 → Fin m → Fin n`
(`main-ce-qaoa.tex:1599`). -/
def blockSwapBasis {m n : ℕ} (η : Fin m → Bool) :
    Matrix (Fin 2 → Fin m → Fin n) (Fin 2 → Fin m → Fin n) ℂ :=
  twoCopyBlockKronecker fun b ↦ if η b then Matrix.swapTensor (Fin n) else 1

lemma blockSwapBasis_def {m n : ℕ} (η : Fin m → Bool) :
    blockSwapBasis η =
      twoCopyBlockKronecker fun b : Fin m ↦ if η b then Matrix.swapTensor (Fin n) else 1 := rfl

@[simp] lemma blockSwapBasis_apply {m n : ℕ} (η : Fin m → Bool)
    (σ τ : Fin 2 → Fin m → Fin n) :
    blockSwapBasis η σ τ = ∏ b : Fin m,
      if (if η b then σ 0 b = τ 1 b ∧ σ 1 b = τ 0 b else σ 0 b = τ 0 b ∧ σ 1 b = τ 1 b)
      then (1 : ℂ) else 0 := by
  simp only [blockSwapBasis_def, twoCopyBlockKronecker_apply]
  refine Finset.prod_congr rfl fun b _ ↦ ?_
  by_cases hη : η b
  · simp [hη, Matrix.swapTensor_apply]
  · simp [hη, Matrix.one_apply, funext_iff, Fin.forall_fin_two]

@[simp] lemma blockSwapBasis_conjTranspose {m n : ℕ} (η : Fin m → Bool) :
    (blockSwapBasis (m := m) (n := n) η)ᴴ = blockSwapBasis η := by
  simp only [blockSwapBasis_def, twoCopyBlockKronecker_conjTranspose]
  congr 1; funext b; by_cases hη : η b <;> simp [hη]

@[simp] lemma blockSwapBasis_mul_self {m n : ℕ} (η : Fin m → Bool) :
    blockSwapBasis (m := m) (n := n) η * blockSwapBasis η = 1 := by
  simp only [blockSwapBasis_def, twoCopyBlockKronecker_mul]
  convert twoCopyBlockKronecker_one (m := m) (n := n) using 2
  funext b; by_cases hη : η b <;> simp [hη]

lemma blockProductUnitary_conj_blockSwapBasis {m n : ℕ}
    (R : Fin m → Matrix.unitaryGroup (Fin n) ℂ) (η : Fin m → Bool) :
    Matrix.piKronecker (fun _ : Fin 2 ↦
        (blockProductUnitary R : Matrix (Fin m → Fin n) (Fin m → Fin n) ℂ)) *
      blockSwapBasis η *
      (Matrix.piKronecker (fun _ : Fin 2 ↦
        (blockProductUnitary R : Matrix (Fin m → Fin n) (Fin m → Fin n) ℂ)))ᴴ =
      blockSwapBasis η := by
  rw [piKronecker_two_blockProductUnitary, blockSwapBasis, twoCopyBlockKronecker_conjTranspose,
    twoCopyBlockKronecker_mul, twoCopyBlockKronecker_mul]
  congr 1; funext b
  have hunit : Matrix.piKronecker (fun _ : Fin 2 ↦ (R b : Matrix (Fin n) (Fin n) ℂ)) *
      (Matrix.piKronecker (fun _ : Fin 2 ↦ (R b : Matrix (Fin n) (Fin n) ℂ)))ᴴ = 1 := by
    rw [Matrix.piKronecker_conjTranspose, Matrix.piKronecker_mul]
    have hR := Matrix.mem_unitaryGroup_iff.mp (R b).2
    convert Matrix.piKronecker_one using 2; funext _; exact hR
  by_cases hη : η b
  · simp only [hη, ↓reduceIte]
    rw [(Matrix.commute_piKronecker_swapTensor (R b : Matrix (Fin n) (Fin n) ℂ)).eq,
      Matrix.mul_assoc, hunit, Matrix.mul_one]
  · simp only [hη, Bool.false_eq_true, ↓reduceIte, Matrix.mul_one, hunit]

/-- Single-block unitary embedding of $u \in U(n)$ at block $b \in \mathrm{Fin}\,m$. -/
def singleBlockUnitary {m n : ℕ} (b : Fin m) (u : Matrix.unitaryGroup (Fin n) ℂ) :
    Matrix.unitaryGroup (Fin m → Fin n) ℂ :=
  blockProductUnitary (Function.update 1 b u)

lemma singleBlockUnitary_def {m n : ℕ} (b : Fin m) (u : Matrix.unitaryGroup (Fin n) ℂ) :
    singleBlockUnitary b u = blockProductUnitary (Function.update 1 b u) := rfl

lemma continuous_singleBlockUnitary {m n : ℕ} (b : Fin m) :
    Continuous (singleBlockUnitary (m := m) (n := n) b) :=
  continuous_blockProductUnitary.comp (continuous_pi fun j ↦ by
    by_cases hj : j = b
    · subst hj; simp only [Function.update_self]; exact continuous_id
    · simp only [Function.update_of_ne hj]; exact continuous_const)

private def mulLR {ι : Type*} [Fintype ι] [DecidableEq ι] (A B : Matrix ι ι ℂ) :
    Matrix ι ι ℂ →L[ℂ] Matrix ι ι ℂ :=
  LinearMap.mkContinuous
    { toFun := fun X ↦ A * X * B
      map_add' := fun X Y ↦ by rw [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c X ↦ by rw [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply] }
    (‖A‖ * ‖B‖) fun X ↦ (Matrix.l2_opNorm_mul _ _).trans
      ((mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)).trans_eq (by ring))

private lemma mul_integral_mul_block {α ι : Type*} [MeasurableSpace α] [Fintype ι] [DecidableEq ι]
    {μ : Measure α} {f : α → Matrix ι ι ℂ} (hf : Integrable f μ) (A B : Matrix ι ι ℂ) :
    A * (∫ x, f x ∂μ) * B = ∫ x, A * f x * B ∂μ := ((mulLR A B).integral_comp_comm hf).symm

/-- Recursive prefix convolution law over blocks $0, \dots, k - 1$. -/
def blockPrefixMeasure {m n : ℕ} (ν : Fin m → Measure (Matrix.unitaryGroup (Fin n) ℂ)) :
    ℕ → Measure (Matrix.unitaryGroup (Fin m → Fin n) ℂ)
  | 0 => Measure.dirac 1
  | k + 1 => if hk : k < m then
      ((ν ⟨k, hk⟩).prod (blockPrefixMeasure ν k)).map fun p ↦ singleBlockUnitary ⟨k, hk⟩ p.1 * p.2
    else blockPrefixMeasure ν k

lemma blockPrefixMeasure_zero {m n : ℕ}
    (ν : Fin m → Measure (Matrix.unitaryGroup (Fin n) ℂ)) :
    blockPrefixMeasure ν 0 = Measure.dirac 1 := rfl

lemma blockPrefixMeasure_succ {m n : ℕ}
    (ν : Fin m → Measure (Matrix.unitaryGroup (Fin n) ℂ)) (k : ℕ) :
    blockPrefixMeasure ν (k + 1) =
      if hk : k < m then
        ((ν ⟨k, hk⟩).prod (blockPrefixMeasure ν k)).map
          fun p ↦ singleBlockUnitary ⟨k, hk⟩ p.1 * p.2
      else blockPrefixMeasure ν k := rfl

instance isProbabilityMeasure_blockPrefixMeasure {m n : ℕ}
    (ν : Fin m → Measure (Matrix.unitaryGroup (Fin n) ℂ))
    [∀ b, IsProbabilityMeasure (ν b)] (k : ℕ) :
    IsProbabilityMeasure (blockPrefixMeasure ν k) := by
  induction k with
  | zero => rw [blockPrefixMeasure]; infer_instance
  | succ k ih =>
    rw [blockPrefixMeasure]; split_ifs with hk
    · have hm : Continuous (fun p : Matrix.unitaryGroup (Fin n) ℂ ×
          Matrix.unitaryGroup (Fin m → Fin n) ℂ ↦ singleBlockUnitary ⟨k, hk⟩ p.1 * p.2) :=
        ((continuous_singleBlockUnitary ⟨k, hk⟩).comp continuous_fst).mul continuous_snd
      exact (Measure.isProbabilityMeasure_map_iff hm.measurable.aemeasurable).mpr inferInstance
    · exact ih

/-- Product law on `Matrix.unitaryGroup (Fin m → Fin n) ℂ` induced by independent per-block random
unitaries $R_b \sim \nu_b$ (`main-ce-qaoa.tex:1568, 1589`). -/
def productBlockMeasure {m n : ℕ} (ν : Fin m → Measure (Matrix.unitaryGroup (Fin n) ℂ)) :
    Measure (Matrix.unitaryGroup (Fin m → Fin n) ℂ) :=
  blockPrefixMeasure ν m

lemma productBlockMeasure_def {m n : ℕ}
    (ν : Fin m → Measure (Matrix.unitaryGroup (Fin n) ℂ)) :
    productBlockMeasure ν = blockPrefixMeasure ν m := rfl

/-- Ideal local product law $\bigotimes_{b=0}^{m-1} \mu_{\mathrm{Haar}}(U(n))$. -/
def haarProductBlockMeasure (m n : ℕ) : Measure (Matrix.unitaryGroup (Fin m → Fin n) ℂ) :=
  productBlockMeasure fun _ ↦ TauCeti.haarProb (Matrix.unitaryGroup (Fin n) ℂ)

lemma haarProductBlockMeasure_def (m n : ℕ) :
    haarProductBlockMeasure m n =
      productBlockMeasure fun _ ↦ TauCeti.haarProb (Matrix.unitaryGroup (Fin n) ℂ) := rfl

instance isProbabilityMeasure_productBlockMeasure {m n : ℕ}
    (ν : Fin m → Measure (Matrix.unitaryGroup (Fin n) ℂ)) [∀ b, IsProbabilityMeasure (ν b)] :
    IsProbabilityMeasure (productBlockMeasure ν) :=
  isProbabilityMeasure_blockPrefixMeasure ν m

instance isProbabilityMeasure_haarProductBlockMeasure (m n : ℕ) :
    IsProbabilityMeasure (haarProductBlockMeasure m n) :=
  isProbabilityMeasure_productBlockMeasure _

/-- Single-layer distribution `\eqref{eq:optionB-layer}` for **Theorem `\ref{thm:global-2design}`
Case (i)**: independent per-block unitaries $R_b \sim \nu_b$ followed by
$e^{-i\gamma H_{\mathrm{pen}}}$ with random angle $\gamma \sim \mu_\gamma$. -/
def ceqaoaCaseILayerMeasure {m n : ℕ} (ν : Fin m → Measure (Matrix.unitaryGroup (Fin n) ℂ))
    (pen : (Fin m → Fin n) → ℝ) (μ_γ : Measure ℝ) :
    Measure (Matrix.unitaryGroup (Fin m → Fin n) ℂ) :=
  ((productBlockMeasure ν).prod μ_γ).map fun p ↦ p.1 * encodedCostUnitary pen p.2

lemma ceqaoaCaseILayerMeasure_def {m n : ℕ}
    (ν : Fin m → Measure (Matrix.unitaryGroup (Fin n) ℂ))
    (pen : (Fin m → Fin n) → ℝ) (μ_γ : Measure ℝ) :
    ceqaoaCaseILayerMeasure ν pen μ_γ =
      ((productBlockMeasure ν).prod μ_γ).map fun p ↦ p.1 * encodedCostUnitary pen p.2 := rfl

instance isProbabilityMeasure_ceqaoaCaseILayerMeasure {m n : ℕ}
    (ν : Fin m → Measure (Matrix.unitaryGroup (Fin n) ℂ)) [∀ b, IsProbabilityMeasure (ν b)]
    (pen : (Fin m → Fin n) → ℝ) (μ_γ : Measure ℝ) [IsProbabilityMeasure μ_γ] :
    IsProbabilityMeasure (ceqaoaCaseILayerMeasure ν pen μ_γ) :=
  (Measure.isProbabilityMeasure_map_iff
    ((continuous_fst.mul ((continuous_encodedCostUnitary pen).comp continuous_snd)).measurable
      |>.aemeasurable)).mpr inferInstance

/-- Single-layer distribution `\eqref{eq:optionB-layer}` for **Theorem `\ref{thm:global-2design}`
Case (ii)**: independent per-block unitaries $R_b \sim \nu_b$ followed by $e^{-i\gamma H_e}$ with
fixed angle $\gamma$ and random edge term $e \sim \mu_{\mathrm{edge}}$. -/
def ceqaoaCaseIILayerMeasure {m n : ℕ} {E : Type*} [MeasurableSpace E]
    (ν : Fin m → Measure (Matrix.unitaryGroup (Fin n) ℂ))
    (penEdge : E → (Fin m → Fin n) → ℝ) (μ_edge : Measure E) (γ : ℝ) :
    Measure (Matrix.unitaryGroup (Fin m → Fin n) ℂ) :=
  ((productBlockMeasure ν).prod μ_edge).map fun p ↦ p.1 * encodedCostUnitary (penEdge p.2) γ

lemma ceqaoaCaseIILayerMeasure_def {m n : ℕ} {E : Type*} [MeasurableSpace E]
    (ν : Fin m → Measure (Matrix.unitaryGroup (Fin n) ℂ))
    (penEdge : E → (Fin m → Fin n) → ℝ) (μ_edge : Measure E) (γ : ℝ) :
    ceqaoaCaseIILayerMeasure ν penEdge μ_edge γ =
      ((productBlockMeasure ν).prod μ_edge).map
        fun p ↦ p.1 * encodedCostUnitary (penEdge p.2) γ := rfl

instance isProbabilityMeasure_ceqaoaCaseIILayerMeasure {m n : ℕ} {E : Type*}
    [MeasurableSpace E] [MeasurableSingletonClass E] [Countable E]
    (ν : Fin m → Measure (Matrix.unitaryGroup (Fin n) ℂ)) [∀ b, IsProbabilityMeasure (ν b)]
    (penEdge : E → (Fin m → Fin n) → ℝ) (μ_edge : Measure E) [IsProbabilityMeasure μ_edge]
    (γ : ℝ) : IsProbabilityMeasure (ceqaoaCaseIILayerMeasure ν penEdge μ_edge γ) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_fst.mul ((measurable_of_countable
    (fun e : E ↦ encodedCostUnitary (penEdge e) γ)).comp measurable_snd)).aemeasurable).mpr
    inferInstance

lemma measureTensorTwirl_singleBlockUnitary_mul {m n : ℕ} (b : Fin m)
    (μ_u : Measure (Matrix.unitaryGroup (Fin n) ℂ)) [IsProbabilityMeasure μ_u]
    (ν_rest : Measure (Matrix.unitaryGroup (Fin m → Fin n) ℂ)) [IsProbabilityMeasure ν_rest]
    (O : Matrix (Fin 2 → Fin m → Fin n) (Fin 2 → Fin m → Fin n) ℂ) :
    Matrix.measureTensorTwirl
      ((μ_u.prod ν_rest).map fun p ↦ singleBlockUnitary b p.1 * p.2) 2 O =
      ∫ u : Matrix.unitaryGroup (Fin n) ℂ,
        Matrix.piKronecker (fun _ : Fin 2 ↦
          (singleBlockUnitary b u : Matrix (Fin m → Fin n) (Fin m → Fin n) ℂ)) *
        (Matrix.measureTensorTwirl ν_rest 2 O) *
        (Matrix.piKronecker (fun _ : Fin 2 ↦
          (singleBlockUnitary b u : Matrix (Fin m → Fin n) (Fin m → Fin n) ℂ)))ᴴ ∂μ_u := by
  let g : Matrix.unitaryGroup (Fin m → Fin n) ℂ →
      Matrix (Fin 2 → Fin m → Fin n) (Fin 2 → Fin m → Fin n) ℂ := fun W ↦
    Matrix.piKronecker (fun _ : Fin 2 ↦ (W : Matrix (Fin m → Fin n) (Fin m → Fin n) ℂ)) * O *
      (Matrix.piKronecker (fun _ : Fin 2 ↦ (W : Matrix (Fin m → Fin n) (Fin m → Fin n) ℂ)))ᴴ
  have hg : Continuous g := Matrix.continuous_unitaryGroup_piKronecker_conj 2 O
  let φ : Matrix.unitaryGroup (Fin n) ℂ × Matrix.unitaryGroup (Fin m → Fin n) ℂ →
      Matrix.unitaryGroup (Fin m → Fin n) ℂ := fun p ↦ singleBlockUnitary b p.1 * p.2
  have hφ : Continuous φ :=
    ((continuous_singleBlockUnitary b).comp continuous_fst).mul continuous_snd
  rw [Matrix.measureTensorTwirl_def]
  change (∫ W, g W ∂((μ_u.prod ν_rest).map φ)) = _
  rw [MeasureTheory.integral_map hφ.measurable.aemeasurable hg.aestronglyMeasurable,
    MeasureTheory.integral_prod (fun p ↦ g (φ p))
      ((hg.comp hφ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  congr 1; funext u
  let Uu := Matrix.piKronecker (fun _ : Fin 2 ↦
    (singleBlockUnitary b u : Matrix (Fin m → Fin n) (Fin m → Fin n) ℂ))
  have hmul : ∀ V, g (φ (u, V)) = Uu * g V * Uuᴴ := fun V ↦ by
    dsimp only [g, φ, Uu]
    rw [Submonoid.coe_mul, ← Matrix.piKronecker_mul, Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  simp_rw [hmul]
  rw [← mul_integral_mul_block
    (Matrix.integrable_unitaryGroup_piKronecker_conj_measure ν_rest 2 O) Uu Uuᴴ]
  rw [Matrix.measureTensorTwirl_def]

/-- **Errata Item 5 (all-depth global 2-design failure at resonant angle $\gamma = \pi$)**:
for `K := permConstraintKernel 2 obj` on $m = n = 2$, the block-interaction graph is connected and
$\pi \in \mathrm{coarseAngleGrid}\,2$, yet for any per-block probability laws $\nu$, any countable
edge distribution $\mu_{\mathrm{edge}}$, any edge decomposition `penEdge` whose gates equal $I_4$
at $\gamma = \pi$ (such as `fun _ ↦ K.pen`), every depth $L \in \mathbb{N}$, and every
$\varepsilon_{\mathrm{glob}} < 3 / 5$, the depth-$L$ circuit law fails
`Matrix.IsApproxUnitaryDesign 2 εGlob`. -/
theorem not_isApproxUnitaryDesign_of_resonant_permConstraintKernel_two
    {E : Type*} [MeasurableSpace E] [MeasurableSingletonClass E] [Countable E]
    (ν : Fin 2 → Measure (Matrix.unitaryGroup (Fin 2) ℂ)) [∀ b, IsProbabilityMeasure (ν b)]
    (μ_edge : Measure E) [IsProbabilityMeasure μ_edge]
    {penEdge : E → (Fin 2 → Fin 2) → ℝ}
    (hres : ∀ e : E, encodedCostMatrix (penEdge e) Real.pi = 1)
    (L : ℕ) {εGlob : ℝ} (hε : εGlob < 3 / 5) :
    ¬ Matrix.IsApproxUnitaryDesign 2 εGlob
      (iteratedCircuitMeasure (ceqaoaCaseIILayerMeasure ν penEdge μ_edge Real.pi) L) := by
  set μ₁ := ceqaoaCaseIILayerMeasure ν penEdge μ_edge Real.pi
  let η₀ : Fin 2 → Bool := ![true, false]; let O := blockSwapBasis (n := 2) η₀
  have hO_herm : Oᴴ = O := blockSwapBasis_conjTranspose η₀
  have hO_sq : O * O = 1 := blockSwapBasis_mul_self η₀
  have hO_norm : ‖O‖ ≤ 1 := by
    have hsq : ‖O‖ * ‖O‖ ≤ 1 := by
      rw [← Matrix.l2_opNorm_conjTranspose_mul_self, hO_herm, hO_sq]; exact Matrix.l2_opNorm_one_le
    nlinarith [norm_nonneg O]
  have hfix_prefix : ∀ k : ℕ,
      Matrix.measureTensorTwirl (blockPrefixMeasure ν k) 2 O = O := fun k ↦ by
    induction k with
    | zero => rw [blockPrefixMeasure]; exact measureTensorTwirl_dirac_one 2 O
    | succ k ih =>
      rw [blockPrefixMeasure]; split_ifs with hk
      · rw [measureTensorTwirl_singleBlockUnitary_mul, ih]
        have hstep : ∀ u : Matrix.unitaryGroup (Fin 2) ℂ,
            Matrix.piKronecker (fun _ : Fin 2 ↦
              (singleBlockUnitary ⟨k, hk⟩ u : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ)) * O *
            (Matrix.piKronecker (fun _ : Fin 2 ↦
              (singleBlockUnitary ⟨k, hk⟩ u : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ)))ᴴ =
            O := fun u ↦ blockProductUnitary_conj_blockSwapBasis (Function.update 1 ⟨k, hk⟩ u) η₀
        simp_rw [hstep, integral_const, probReal_univ, one_smul]
      · exact ih
  have hfix_one : Matrix.measureTensorTwirl μ₁ 2 O = O := by
    have hunit_one : ∀ e : E, encodedCostUnitary (penEdge e) Real.pi = 1 :=
      fun e ↦ Subtype.ext (hres e)
    have hmap : μ₁ = productBlockMeasure ν := by
      dsimp only [μ₁, ceqaoaCaseIILayerMeasure]
      simp_rw [hunit_one, mul_one]
      change ((productBlockMeasure ν).prod μ_edge).map Prod.fst = productBlockMeasure ν
      rw [Measure.map_fst_prod, measure_univ, one_smul]
    rw [hmap]; exact hfix_prefix 2
  have hfix_L : Matrix.measureTensorTwirl (iteratedCircuitMeasure μ₁ L) 2 O = O := by
    induction L with
    | zero => exact measureTensorTwirl_iteratedCircuitMeasure_zero μ₁ 2 O
    | succ L ih => rw [measureTensorTwirl_iteratedCircuitMeasure_succ, ih, hfix_one]
  let σ₀ : Fin 2 → Fin 2 → Fin 2 := fun r b ↦ if r = 1 ∧ b = 1 then 1 else 0
  have hO_σ₀ : O σ₀ σ₀ = 1 := by
    simp [O, blockSwapBasis_apply, Fin.prod_univ_two, η₀, σ₀]
  have htr_O : O.trace = 8 := by
    change (blockSwapBasis (n := 2) η₀).trace = 8
    rw [blockSwapBasis, twoCopyBlockKronecker_trace, Fin.prod_univ_two]; simp [η₀]; norm_num
  have htr_Oswap : (O * Matrix.swapTensor (Fin 2 → Fin 2)).trace = 8 := by
    change (blockSwapBasis (n := 2) η₀ * Matrix.swapTensor (Fin 2 → Fin 2)).trace = 8
    rw [← twoCopyBlockKronecker_swapTensor, blockSwapBasis, twoCopyBlockKronecker_mul,
      twoCopyBlockKronecker_trace, Fin.prod_univ_two]; simp [η₀]; norm_num
  have hhaar_σ₀ : (Matrix.haarTensorTwirl 2 O) σ₀ σ₀ = 2 / 5 := by
    have hcard : Fintype.card (Fin 2 → Fin 2) = 4 := by simp
    have hne : σ₀ 0 ≠ σ₀ 1 := fun h ↦ by have h1 := congrFun h 1; simp [σ₀] at h1
    rw [Matrix.haarTensorTwirl_two_eq (by rw [hcard]; decide) O]
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, Matrix.swapTensor_apply,
      hne, false_and, ↓reduceIte, smul_eq_mul, mul_zero, add_zero, mul_one, htr_O, htr_Oswap,
      hcard]; norm_num
  intro hdes; obtain ⟨_, hε_nn, hbound⟩ := (Matrix.isApproxUnitaryDesign_def 2 εGlob _).mp hdes
  have hle := Matrix.norm_apply_le_l2_opNorm
    (Matrix.measureTensorTwirl (iteratedCircuitMeasure μ₁ L) 2 O - Matrix.haarTensorTwirl 2 O) σ₀ σ₀
  simp only [Matrix.sub_apply, hfix_L, hO_σ₀, hhaar_σ₀] at hle; norm_num at hle
  have h2 := hbound O; rw [hfix_L] at h2
  have h3 : εGlob * ‖O‖ ≤ εGlob := by simpa using mul_le_mul_of_nonneg_left hO_norm hε_nn
  linarith

end BlockInteractionGraphAndErrata

end Papers.arxiv_2511_14296

