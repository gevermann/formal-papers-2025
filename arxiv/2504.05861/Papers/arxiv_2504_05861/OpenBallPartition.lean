module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sujoy Bhore, Timothy M. Chan, Zhengcheng
   Huang, Shakhar Smorodinsky, Csaba D. Toth, "Sparse Bounded Hop-Spanners for Geometric
   Intersection Graphs", arXiv:2504.05861, https://arxiv.org/abs/2504.05861. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_05861.BorsukUlam
public import Papers.arxiv_2504_05861.Defs
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Data.Set.Card
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.MetricSpace.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Compactness.Compact
import Papers.arxiv_2504_05861.CADFiberPartition
import Papers.arxiv_2504_05861.MilnorThom
import Papers.arxiv_2504_05861.PolyPartitionCells

/-!
# Compactness, Uniform Lipschitz Bounds, and Open-Ball Polynomial Partitioning

This helper module provides the compactness and perturbed open-ball polynomial partitioning lemmas
used in Case II of the inductive proof of **Corollary 2.3** (`cor:polypartition`,
`main.tex:388-395`) in `PolyPartitionConnected.lean`:

1. **Uniform Compactness & Lipschitz Lemma** (`exists_delta_of_forall_zeroSet_card_le`): if every
   nonzero polynomial of degree `≤ Δ_0` vanishes on at most `M` points of a finite set `Q ⊆ ℝ^d`,
   then there exist `δ₀ > 0` and `L > 0` such that every unit-normalized degree-`≤ Δ_0` polynomial
   is `L`-Lipschitz on unit balls around `Q` and has `|h(x)| ≤ δ₀` on at most `M` points of `Q`.
2. **Open-Ball Polynomial Partition** (`exists_open_ball_poly_partition`): Schwartz–Zippel + Hall's
   Marriage Theorem + `thm_GK15` placing perturbed points `q_i ∈ Metric.ball (P i) ε` off
   `Z(f_0 * F_U)` so every occupied connected component of `(polyZeroSet (f_0 * F_U))ᶜ` lies inside
   the open semialgebraic set `U`.
-/

namespace Papers.arxiv_2504_05861

public section

/-! ### 1. Compactness & Uniform Lipschitz Lemma on the Unit Sphere of Degree-`≤ Δ_0` Polynomials -/

section CompactnessSphere

/-- **Uniform Compactness & Lipschitz Lemma**: if every nonzero polynomial `h` of degree `≤ Δ_0`
vanishes on at most `M` points of a finite subset `Q ⊆ Fin m`, then there exist `δ₀ > 0` and
`L > 0` such that for every nonzero `h` with `h.totalDegree ≤ Δ_0`, there is a positive scalar
`c > 0` (`c • h`) satisfying:
1. `(Q.filter fun i ↦ |MvPolynomial.eval (P i) (c • h)| ≤ δ₀).card ≤ M`, and
2. `∀ i ∈ Q, ∀ x y ∈ Metric.closedBall (P i) 1, |eval x (c • h) - eval y (c • h)| ≤ L * dist x y`.
-/
theorem exists_delta_of_forall_zeroSet_card_le {d Δ_0 m : ℕ}
    (P : Fin m → (Fin d → ℝ)) (Q : Finset (Fin m)) (M : ℕ)
    (hQ : ∀ h : MvPolynomial (Fin d) ℝ, h ≠ 0 → h.totalDegree ≤ Δ_0 →
      (Q.filter fun i ↦ MvPolynomial.eval (P i) h = 0).card ≤ M) :
    ∃ δ₀ L : ℝ, 0 < δ₀ ∧ 0 < L ∧
      ∀ h : MvPolynomial (Fin d) ℝ, h ≠ 0 → h.totalDegree ≤ Δ_0 →
        ∃ c : ℝ, 0 < c ∧
          (Q.filter fun i ↦ |MvPolynomial.eval (P i) (c • h)| ≤ δ₀).card ≤ M ∧
          ∀ i ∈ Q, ∀ x ∈ Metric.closedBall (P i) 1, ∀ y ∈ Metric.closedBall (P i) 1,
            |MvPolynomial.eval x (c • h) - MvPolynomial.eval y (c • h)| ≤ L * dist x y := by
  classical
  let N := numMonoms d Δ_0
  have hN_pos : 0 < N := by
    obtain ⟨i, _⟩ := exists_monomOf_eq (d := d) (Δ := Δ_0) (α := 0) (by simp)
    exact Fin.pos i
  -- Compact `ℓ_∞` unit sphere `S = {w : Fin N → ℝ | (∀ j, |w j| ≤ 1) ∧ ∃ j, |w j| = 1}`.
  let S : Set (Fin N → ℝ) := {w | (∀ j, |w j| ≤ 1) ∧ ∃ j, |w j| = 1}
  have hS_compact : IsCompact S := by
    have hbox : IsCompact {w : Fin N → ℝ | ∀ j, |w j| ≤ 1} := by
      have heq : {w : Fin N → ℝ | ∀ j, |w j| ≤ 1} =
          Set.pi Set.univ fun _ : Fin N ↦ Set.Icc (-1 : ℝ) 1 := by
        ext w; simp [abs_le, Pi.le_def, forall_and]
      rw [heq]; exact isCompact_univ_pi fun _ ↦ isCompact_Icc
    have hclosed : IsClosed {w : Fin N → ℝ | ∃ j, |w j| = 1} := by
      have heq : {w : Fin N → ℝ | ∃ j, |w j| = 1} =
          ⋃ j : Fin N, (fun w : Fin N → ℝ ↦ |w j|) ⁻¹' {1} := by ext w; simp
      rw [heq]
      exact isClosed_iUnion_of_finite fun j ↦
        isClosed_singleton.preimage (continuous_abs.comp (continuous_apply j))
    exact hbox.inter_right hclosed
  have hS_ne : S.Nonempty := by
    let j₀ : Fin N := ⟨0, hN_pos⟩
    refine ⟨Pi.single j₀ 1, fun j ↦ ?_, j₀, by simp⟩
    by_cases h : j = j₀ <;> simp [h]
  -- Continuity of `w ↦ eval x (polyOfCoeffs d Δ_0 w)`.
  have hcont_sum : ∀ {ι : Type} (s : Finset ι) (f : ι → (Fin N → ℝ) → ℝ),
      (∀ i ∈ s, Continuous (f i)) → Continuous (fun w ↦ ∑ i ∈ s, f i w) := by
    intro ι s f hf
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | @insert a s ha ih =>
      have heq : (fun w ↦ ∑ i ∈ insert a s, f i w) =
          fun w ↦ f a w + ∑ i ∈ s, f i w := by
        ext w; exact Finset.sum_insert ha
      rw [heq]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
  have hev_cont : ∀ x : Fin d → ℝ,
      Continuous (fun w : Fin N → ℝ ↦ MvPolynomial.eval x (polyOfCoeffs d Δ_0 w)) := by
    intro x
    have heq : (fun w : Fin N → ℝ ↦ MvPolynomial.eval x (polyOfCoeffs d Δ_0 w)) =
        fun w ↦ ∑ i : Fin N, w i * ∏ j : Fin d, (x j) ^ (monomOf d Δ_0 i j) := by
      ext w; exact eval_polyOfCoeffs d Δ_0 w x
    rw [heq]
    exact hcont_sum Finset.univ
      (fun i w ↦ w i * ∏ j : Fin d, (x j) ^ (monomOf d Δ_0 i j))
      fun i _ ↦ (continuous_apply i).mul continuous_const
  -- Step 1: Compactness gives `δ₀ > 0` via the minimum over `S` of
  -- `Φ(w) = min_{A ⊆ Q, |A| = M + 1} ∑_{i ∈ A} |eval (P i) (polyOfCoeffs d Δ_0 w)|`.
  let Subs : Finset (Finset (Fin m)) := Q.powersetCard (M + 1)
  have hδ₀_ex : ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ w ∈ S,
      (Q.filter fun i ↦ |MvPolynomial.eval (P i) (polyOfCoeffs d Δ_0 w)| ≤ δ₀).card ≤ M := by
    rcases Subs.eq_empty_or_nonempty with hSubEmp | hSubNe
    · refine ⟨1, zero_lt_one, fun w _ ↦ ?_⟩
      by_contra hgt
      have hge : M + 1 ≤ (Q.filter fun i ↦
          |MvPolynomial.eval (P i) (polyOfCoeffs d Δ_0 w)| ≤ 1).card := by omega
      obtain ⟨A, hA_sub, hA_card⟩ := Finset.exists_subset_card_eq hge
      have hAQ : A ⊆ Q := hA_sub.trans (Finset.filter_subset _ _)
      have hmem : A ∈ Subs := Finset.mem_powersetCard.mpr ⟨hAQ, hA_card⟩
      rw [hSubEmp] at hmem; exact Finset.notMem_empty _ hmem
    · let gA (A : Finset (Fin m)) (w : Fin N → ℝ) : ℝ :=
        ∑ i ∈ A, |MvPolynomial.eval (P i) (polyOfCoeffs d Δ_0 w)|
      let Φ (w : Fin N → ℝ) : ℝ := Subs.inf' hSubNe (fun A ↦ gA A w)
      have hΦ_cont : Continuous Φ := by
        have hcont_inf : ∀ (T : Finset (Finset (Fin m))) (hT : T.Nonempty),
            (∀ A ∈ T, Continuous (gA A)) → Continuous (fun w ↦ T.inf' hT (fun A ↦ gA A w)) := by
          intro T hT hTg
          induction hT using Finset.Nonempty.cons_induction with
          | singleton A =>
            simpa using hTg A (Finset.mem_singleton_self A)
          | cons A T hAT hTne ih =>
            have heq : (fun w ↦ (Finset.cons A T hAT).inf' ⟨A, Finset.mem_cons_self A T⟩
                  (fun B ↦ gA B w)) =
                fun w ↦ min (gA A w) (T.inf' hTne (fun B ↦ gA B w)) := by
              ext w; exact Finset.inf'_cons (f := fun B ↦ gA B w) hTne
            rw [heq]
            exact (hTg A (Finset.mem_cons_self A T)).min
              (ih fun B hB ↦ hTg B (Finset.mem_cons_of_mem hB))
        refine hcont_inf Subs hSubNe fun A _ ↦ ?_
        exact hcont_sum A (fun i w ↦ |MvPolynomial.eval (P i) (polyOfCoeffs d Δ_0 w)|)
          fun i _ ↦ continuous_abs.comp (hev_cont (P i))
      obtain ⟨w₀, hw₀S, hw₀_min⟩ := hS_compact.exists_isMinOn hS_ne hΦ_cont.continuousOn
      have hΦ_pos : 0 < Φ w₀ := by
        rw [Finset.lt_inf'_iff]
        intro A hA
        have hAQ : A ⊆ Q := (Finset.mem_powersetCard.mp hA).1
        have hAcard : A.card = M + 1 := (Finset.mem_powersetCard.mp hA).2
        have hw₀_ne : polyOfCoeffs d Δ_0 w₀ ≠ 0 := by
          intro h0
          obtain ⟨j, hj⟩ := hw₀S.2
          have hc := congrArg (fun p ↦ p.coeff (monomOf d Δ_0 j)) h0
          simp only [coeff_polyOfCoeffs, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hc
          simp [hc] at hj
        have hbad := hQ (polyOfCoeffs d Δ_0 w₀) hw₀_ne (polyOfCoeffs_totalDegree_le d Δ_0 w₀)
        have hex_nz : ∃ i ∈ A, MvPolynomial.eval (P i) (polyOfCoeffs d Δ_0 w₀) ≠ 0 := by
          by_contra hall; push Not at hall
          have hsub : A ⊆ Q.filter fun i ↦
              MvPolynomial.eval (P i) (polyOfCoeffs d Δ_0 w₀) = 0 :=
            fun i hi ↦ Finset.mem_filter.mpr ⟨hAQ hi, hall i hi⟩
          have := (Finset.card_le_card hsub).trans hbad
          omega
        obtain ⟨i₀, hi₀A, hi₀_nz⟩ := hex_nz
        exact Finset.sum_pos' (fun _ _ ↦ abs_nonneg _) ⟨i₀, hi₀A, abs_pos.mpr hi₀_nz⟩
      let δ₀ : ℝ := Φ w₀ / (2 * ((M + 1 : ℕ) : ℝ))
      have hδ₀_pos : 0 < δ₀ := div_pos hΦ_pos (by positivity)
      refine ⟨δ₀, hδ₀_pos, fun w hwS ↦ ?_⟩
      by_contra hgt
      have hge : M + 1 ≤ (Q.filter fun i ↦
          |MvPolynomial.eval (P i) (polyOfCoeffs d Δ_0 w)| ≤ δ₀).card := by omega
      obtain ⟨A, hA_sub, hA_card⟩ := Finset.exists_subset_card_eq hge
      have hA_mem : A ∈ Subs :=
        Finset.mem_powersetCard.mpr ⟨hA_sub.trans (Finset.filter_subset _ _), hA_card⟩
      have hle1 : Φ w₀ ≤ gA A w := (hw₀_min hwS).trans (Finset.inf'_le (fun B ↦ gA B w) hA_mem)
      have hle2 : gA A w ≤ ((M + 1 : ℕ) : ℝ) * δ₀ := by
        calc gA A w = ∑ i ∈ A, |MvPolynomial.eval (P i) (polyOfCoeffs d Δ_0 w)| := rfl
          _ ≤ ∑ _i ∈ A, δ₀ := Finset.sum_le_sum fun i hi ↦ (Finset.mem_filter.mp (hA_sub hi)).2
          _ = (A.card : ℝ) * δ₀ := by simp
          _ = ((M + 1 : ℕ) : ℝ) * δ₀ := by rw [hA_card]
      have hlt : ((M + 1 : ℕ) : ℝ) * δ₀ < Φ w₀ := by
        dsimp only [δ₀]
        have hMpos : (0 : ℝ) < ((M + 1 : ℕ) : ℝ) := by positivity
        field_simp [hMpos.ne']
        linarith
      linarith
  obtain ⟨δ₀, hδ₀_pos, hδ₀_bound⟩ := hδ₀_ex
  -- Step 2: Uniform Lipschitz constant `L > 0` for all `w ∈ S` on `⋃ i ∈ Q, closedBall (P i) 1`.
  let M_P : ℝ := if hQne : Q.Nonempty then Q.sup' hQne (fun i ↦ ‖P i‖) else 0
  have hMP_nonneg : 0 ≤ M_P := by
    dsimp only [M_P]
    split_ifs with hQne
    · obtain ⟨i₀, hi₀⟩ := hQne
      exact (norm_nonneg (P i₀)).trans (Finset.le_sup' (fun i ↦ ‖P i‖) hi₀)
    · exact le_rfl
  have hMP_le : ∀ i ∈ Q, ‖P i‖ ≤ M_P := by
    intro i hi
    have hQne : Q.Nonempty := ⟨i, hi⟩
    dsimp only [M_P]
    split_ifs
    exact Finset.le_sup' (fun a ↦ ‖P a‖) hi
  let R_box : ℝ := 2 + M_P
  have hR_ge1 : 1 ≤ R_box := by dsimp only [R_box]; linarith
  have hmonom_lip : ∀ (α : Fin d →₀ ℕ), α.degree ≤ Δ_0 →
      ∀ x y : Fin d → ℝ, (∀ j, |x j| ≤ R_box) → (∀ j, |y j| ≤ R_box) →
        |(∏ j : Fin d, (x j) ^ α j) - (∏ j : Fin d, (y j) ^ α j)| ≤
          ((Δ_0 : ℝ) * R_box ^ Δ_0) * dist x y := by
    intro α hα x y hx hy
    have hpow_lip : ∀ (k : ℕ) (a b : ℝ), |a| ≤ R_box → |b| ≤ R_box →
        |a ^ k - b ^ k| ≤ (k : ℝ) * R_box ^ (k - 1) * |a - b| := by
      intro k a b ha hb
      induction k with
      | zero => simp
      | succ k ih =>
        have hdecomp : a ^ (k + 1) - b ^ (k + 1) =
            (a - b) * a ^ k + b * (a ^ k - b ^ k) := by ring
        rw [hdecomp]
        have h1 : |(a - b) * a ^ k| ≤ R_box ^ k * |a - b| := by
          rw [abs_mul, abs_pow, mul_comm]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg a) ha k) (abs_nonneg _)
        have h2 : |b * (a ^ k - b ^ k)| ≤ (k : ℝ) * R_box ^ k * |a - b| := by
          rw [abs_mul]
          rcases Nat.eq_zero_or_pos k with rfl | hk
          · simp
          · have hpow : R_box * R_box ^ (k - 1) = R_box ^ k := by
              rw [← pow_succ', Nat.sub_add_cancel hk]
            calc |b| * |a ^ k - b ^ k|
                ≤ R_box * ((k : ℝ) * R_box ^ (k - 1) * |a - b|) :=
                  mul_le_mul hb ih (abs_nonneg _) (by linarith)
              _ = (k : ℝ) * (R_box * R_box ^ (k - 1)) * |a - b| := by ring
              _ = (k : ℝ) * R_box ^ k * |a - b| := by rw [hpow]
        calc |(a - b) * a ^ k + b * (a ^ k - b ^ k)|
            ≤ |(a - b) * a ^ k| + |b * (a ^ k - b ^ k)| := abs_add_le _ _
          _ ≤ R_box ^ k * |a - b| + (k : ℝ) * R_box ^ k * |a - b| := add_le_add h1 h2
          _ = ((k + 1 : ℕ) : ℝ) * R_box ^ ((k + 1) - 1) * |a - b| := by
              simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]; ring
    have hprod_lip : ∀ s : Finset (Fin d),
        |(∏ j ∈ s, (x j) ^ α j) - (∏ j ∈ s, (y j) ^ α j)| ≤
          ((∑ j ∈ s, α j : ℕ) : ℝ) * R_box ^ (∑ j ∈ s, α j) * dist x y := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert j s hj ih =>
        rw [Finset.prod_insert hj, Finset.prod_insert hj, Finset.sum_insert hj]
        have hsplit : (x j) ^ α j * (∏ k ∈ s, (x k) ^ α k) -
            (y j) ^ α j * (∏ k ∈ s, (y k) ^ α k) =
            ((x j) ^ α j - (y j) ^ α j) * (∏ k ∈ s, (x k) ^ α k) +
            (y j) ^ α j * ((∏ k ∈ s, (x k) ^ α k) - (∏ k ∈ s, (y k) ^ α k)) := by ring
        rw [hsplit]
        have hx_prod : |∏ k ∈ s, (x k) ^ α k| ≤ R_box ^ (∑ k ∈ s, α k) := by
          clear ih hsplit hj
          induction s using Finset.induction_on with
          | empty => simp
          | @insert a t hat iht =>
            rw [Finset.prod_insert hat, Finset.sum_insert hat, abs_mul, pow_add]
            have ha_le : |(x a) ^ α a| ≤ R_box ^ α a := by
              rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hx a) _
            exact mul_le_mul ha_le iht (abs_nonneg _) (by positivity)
        have hy_pow : |(y j) ^ α j| ≤ R_box ^ α j := by
          rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hy j) _
        have hdist_j : |x j - y j| ≤ dist x y := by
          rw [← Real.dist_eq]; exact dist_le_pi_dist x y j
        have h1 : |((x j) ^ α j - (y j) ^ α j) * ∏ k ∈ s, (x k) ^ α k| ≤
            (α j : ℝ) * R_box ^ (α j + ∑ k ∈ s, α k) * dist x y := by
          rw [abs_mul]
          have hpow_le : R_box ^ (α j - 1) * R_box ^ (∑ k ∈ s, α k) ≤
              R_box ^ (α j + ∑ k ∈ s, α k) := by
            rw [← pow_add]
            exact pow_le_pow_right₀ hR_ge1 (by omega)
          calc |(x j) ^ α j - (y j) ^ α j| * |∏ k ∈ s, (x k) ^ α k|
              ≤ ((α j : ℝ) * R_box ^ (α j - 1) * |x j - y j|) * R_box ^ (∑ k ∈ s, α k) :=
                mul_le_mul (hpow_lip (α j) (x j) (y j) (hx j) (hy j)) hx_prod
                  (abs_nonneg _) (by positivity)
            _ = (α j : ℝ) * (R_box ^ (α j - 1) * R_box ^ (∑ k ∈ s, α k)) * |x j - y j| := by ring
            _ ≤ (α j : ℝ) * R_box ^ (α j + ∑ k ∈ s, α k) * dist x y :=
                mul_le_mul (mul_le_mul_of_nonneg_left hpow_le (Nat.cast_nonneg _))
                  hdist_j (abs_nonneg _) (by positivity)
        have h2 : |(y j) ^ α j * ((∏ k ∈ s, (x k) ^ α k) - (∏ k ∈ s, (y k) ^ α k))| ≤
            ((∑ k ∈ s, α k : ℕ) : ℝ) * R_box ^ (α j + ∑ k ∈ s, α k) * dist x y := by
          rw [abs_mul]
          calc |(y j) ^ α j| * |(∏ k ∈ s, (x k) ^ α k) - (∏ k ∈ s, (y k) ^ α k)|
              ≤ R_box ^ α j *
                  (((∑ k ∈ s, α k : ℕ) : ℝ) * R_box ^ (∑ k ∈ s, α k) * dist x y) :=
                mul_le_mul hy_pow ih (abs_nonneg _) (by positivity)
            _ = ((∑ k ∈ s, α k : ℕ) : ℝ) *
                  (R_box ^ α j * R_box ^ (∑ k ∈ s, α k)) * dist x y := by
                ring
            _ = ((∑ k ∈ s, α k : ℕ) : ℝ) * R_box ^ (α j + ∑ k ∈ s, α k) * dist x y := by
                rw [pow_add]
        calc |((x j) ^ α j - (y j) ^ α j) * (∏ k ∈ s, (x k) ^ α k) +
              (y j) ^ α j * ((∏ k ∈ s, (x k) ^ α k) - (∏ k ∈ s, (y k) ^ α k))|
            ≤ |((x j) ^ α j - (y j) ^ α j) * ∏ k ∈ s, (x k) ^ α k| +
              |(y j) ^ α j * ((∏ k ∈ s, (x k) ^ α k) - (∏ k ∈ s, (y k) ^ α k))| := abs_add_le _ _
          _ ≤ (α j : ℝ) * R_box ^ (α j + ∑ k ∈ s, α k) * dist x y +
              ((∑ k ∈ s, α k : ℕ) : ℝ) * R_box ^ (α j + ∑ k ∈ s, α k) * dist x y :=
              add_le_add h1 h2
          _ = ((α j + ∑ k ∈ s, α k : ℕ) : ℝ) * R_box ^ (α j + ∑ k ∈ s, α k) * dist x y := by
              push_cast; ring
    have hdeg_eq : ∑ j : Fin d, α j = α.degree := (Finsupp.degree_eq_sum α).symm
    have hfin := hprod_lip Finset.univ
    rw [hdeg_eq] at hfin
    calc |(∏ j : Fin d, (x j) ^ α j) - (∏ j : Fin d, (y j) ^ α j)|
        ≤ (α.degree : ℝ) * R_box ^ α.degree * dist x y := hfin
      _ ≤ ((Δ_0 : ℝ) * R_box ^ Δ_0) * dist x y := by
          refine mul_le_mul_of_nonneg_right ?_ dist_nonneg
          exact mul_le_mul (Nat.cast_le.mpr hα) (pow_le_pow_right₀ hR_ge1 hα)
            (by positivity) (Nat.cast_nonneg _)
  let L : ℝ := 1 + (N : ℝ) * ((Δ_0 : ℝ) * R_box ^ Δ_0)
  have hL_pos : 0 < L := by positivity
  refine ⟨δ₀, L, hδ₀_pos, hL_pos, fun h hh_ne hh_deg ↦ ?_⟩
  let v : Fin N → ℝ := coeffsOfPoly d Δ_0 h
  have hv_ne : v ≠ 0 := coeffsOfPoly_ne_zero hh_deg hh_ne
  have hex_nz : ∃ j : Fin N, v j ≠ 0 := by
    by_contra hall; push Not at hall; exact hv_ne (funext hall)
  have hN_ne : (Finset.univ : Finset (Fin N)).Nonempty :=
    let ⟨j, _⟩ := hex_nz; ⟨j, Finset.mem_univ j⟩
  let M_norm : ℝ := (Finset.univ : Finset (Fin N)).sup' hN_ne fun j ↦ |v j|
  have hM_pos : 0 < M_norm := by
    obtain ⟨j, hj⟩ := hex_nz
    exact lt_of_lt_of_le (abs_pos.mpr hj) (Finset.le_sup' (fun k ↦ |v k|) (Finset.mem_univ j))
  let c : ℝ := M_norm⁻¹
  have hc_pos : 0 < c := inv_pos.mpr hM_pos
  let w : Fin N → ℝ := fun j ↦ c * v j
  have hwS : w ∈ S := by
    constructor
    · intro j
      dsimp only [w, c]
      rw [abs_mul, abs_of_pos (inv_pos.mpr hM_pos)]
      exact (inv_mul_le_one₀ hM_pos).mpr (Finset.le_sup' (fun k ↦ |v k|) (Finset.mem_univ j))
    · obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_sup' hN_ne (fun j : Fin N ↦ |v j|)
      refine ⟨j₀, ?_⟩
      dsimp only [w, c]
      rw [abs_mul, abs_of_pos (inv_pos.mpr hM_pos), ← hj₀]
      exact inv_mul_cancel₀ hM_pos.ne'
  have hch_eq : c • h = polyOfCoeffs d Δ_0 w := by
    rw [← polyOfCoeffs_coeffsOfPoly hh_deg]
    ext α
    rw [MvPolynomial.coeff_smul, smul_eq_mul]
    by_cases hα : α.degree ≤ Δ_0
    · obtain ⟨i, rfl⟩ := exists_monomOf_eq hα
      rw [coeff_polyOfCoeffs, coeff_polyOfCoeffs]
    · have h0 : ∀ u : Fin N → ℝ, (polyOfCoeffs d Δ_0 u).coeff α = 0 := fun u ↦ by
        by_contra hne
        have hmem : α ∈ (polyOfCoeffs d Δ_0 u).support := MvPolynomial.mem_support_iff.mpr hne
        have hdeg : α.degree ≤ (polyOfCoeffs d Δ_0 u).totalDegree := by
          rw [Finsupp.degree_eq_sum, ← Finsupp.sum_fintype α (fun _ e ↦ e) (fun _ ↦ rfl)]
          exact Finset.le_sup (f := fun s : Fin d →₀ ℕ ↦ s.sum fun _ e ↦ e) hmem
        exact hα (hdeg.trans (polyOfCoeffs_totalDegree_le d Δ_0 u))
      rw [h0, h0, mul_zero]
  refine ⟨c, hc_pos, ?_, ?_⟩
  · rw [hch_eq]; exact hδ₀_bound w hwS
  · intro i hiQ x hx y hy
    rw [hch_eq, eval_polyOfCoeffs, eval_polyOfCoeffs, ← Finset.sum_sub_distrib]
    have hx_box : ∀ j : Fin d, |x j| ≤ R_box := fun j ↦ by
      have hdist : |x j - P i j| ≤ 1 := by
        rw [← Real.dist_eq]
        exact (dist_le_pi_dist x (P i) j).trans (Metric.mem_closedBall.mp hx)
      have hPi : |P i j| ≤ ‖P i‖ := by
        simpa [Real.norm_eq_abs] using norm_le_pi_norm (P i) j
      have hsup : ‖P i‖ ≤ M_P := hMP_le i hiQ
      have htri : |x j| ≤ |x j - P i j| + |P i j| := by
        have := abs_add_le (x j - P i j) (P i j); simpa using this
      dsimp only [R_box]; linarith
    have hy_box : ∀ j : Fin d, |y j| ≤ R_box := fun j ↦ by
      have hdist : |y j - P i j| ≤ 1 := by
        rw [← Real.dist_eq]
        exact (dist_le_pi_dist y (P i) j).trans (Metric.mem_closedBall.mp hy)
      have hPi : |P i j| ≤ ‖P i‖ := by
        simpa [Real.norm_eq_abs] using norm_le_pi_norm (P i) j
      have hsup : ‖P i‖ ≤ M_P := hMP_le i hiQ
      have htri : |y j| ≤ |y j - P i j| + |P i j| := by
        have := abs_add_le (y j - P i j) (P i j); simpa using this
      dsimp only [R_box]; linarith
    calc |∑ k : Fin N, (w k * ∏ j : Fin d, (x j) ^ (monomOf d Δ_0 k j) -
            w k * ∏ j : Fin d, (y j) ^ (monomOf d Δ_0 k j))|
        ≤ ∑ k : Fin N, |w k * ∏ j : Fin d, (x j) ^ (monomOf d Δ_0 k j) -
            w k * ∏ j : Fin d, (y j) ^ (monomOf d Δ_0 k j)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k : Fin N, ((Δ_0 : ℝ) * R_box ^ Δ_0) * dist x y := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          rw [← mul_sub, abs_mul]
          calc |w k| * |(∏ j : Fin d, (x j) ^ (monomOf d Δ_0 k j)) -
                  (∏ j : Fin d, (y j) ^ (monomOf d Δ_0 k j))|
              ≤ 1 * (((Δ_0 : ℝ) * R_box ^ Δ_0) * dist x y) :=
                mul_le_mul (hwS.1 k)
                  (hmonom_lip (monomOf d Δ_0 k) (monomOf_degree_le d Δ_0 k) x y hx_box hy_box)
                  (abs_nonneg _) zero_le_one
            _ = ((Δ_0 : ℝ) * R_box ^ Δ_0) * dist x y := one_mul _
      _ = (N : ℝ) * ((Δ_0 : ℝ) * R_box ^ Δ_0) * dist x y := by simp [mul_assoc]
      _ ≤ L * dist x y :=
          mul_le_mul_of_nonneg_right (by dsimp only [L]; linarith) dist_nonneg

end CompactnessSphere

/-! ### 2. Open-Ball Perturbed Polynomial Partition Inside an Open Semialgebraic Set `U` -/

section OpenBallPartition

/-- **Open-Ball Perturbed Polynomial Partition**: for constants `d ≥ 1` and `(s_U, Δ_U)`, there
exists `A_deg > 0` such that for any open semialgebraic set `U ⊆ ℝ^d` of complexity `(s_U, Δ_U)`,
any `m ≥ 1`, `P : Fin m → (Fin d → ℝ)`, `Q : Finset (Fin m)` with `1 < k'`, and `ε > 0` such that
`∀ i ∈ Q, Metric.ball (P i) ε ⊆ U`, there exist a polynomial `f : MvPolynomial (Fin d) ℝ` of degree
`≤ A_deg * (k') ^ (1 / d)` and perturbed points `q : Q → (Fin d → ℝ)` such that:
1. `∀ i : Q, q i ∈ Metric.ball (P i.1) ε`,
2. `∀ i : Q, q i ∈ (polyZeroSet f)ᶜ`,
3. `∀ i : Q, connectedComponentIn (polyZeroSet f)ᶜ (q i) ⊆ U`, and
4. every connected component `C` of `(polyZeroSet f)ᶜ` contains at most `max 1 (Q.card / k')`
   indices `i : Q` with `q i ∈ C`! -/
theorem exists_open_ball_poly_partition (d s_U Δ_U : ℕ) (hd : 1 ≤ d) :
    ∃ A_deg : ℝ, 0 < A_deg ∧
      ∀ (U : Set (Fin d → ℝ)), HasBoundedDescriptionComplexity s_U Δ_U U →
        ∀ {m k' : ℕ} (P : Fin m → (Fin d → ℝ)) (Q : Finset (Fin m)) {ε : ℝ},
          0 < ε → (∀ i ∈ Q, Metric.ball (P i) ε ⊆ U) → 1 < k' →
          ∃ (f : MvPolynomial (Fin d) ℝ) (q : Q → (Fin d → ℝ)),
            (f.totalDegree : ℝ) ≤ A_deg * (k' : ℝ) ^ ((1 : ℝ) / (d : ℝ)) ∧
            (∀ i : Q, q i ∈ Metric.ball (P i.1) ε) ∧
            (∀ i : Q, q i ∈ (polyZeroSet f)ᶜ) ∧
            (∀ i : Q, connectedComponentIn (polyZeroSet f)ᶜ (q i) ⊆ U) ∧
            (∀ x ∈ (polyZeroSet f)ᶜ,
              ({i : Q | q i ∈ connectedComponentIn (polyZeroSet f)ᶜ x}).ncard ≤
                max 1 (Q.card / k')) := by
  classical
  obtain ⟨C_GK, hC_GK, hGK⟩ := thm_GK15 d hd
  let A_deg : ℝ := C_GK * (4 : ℝ) ^ ((1 : ℝ) / (d : ℝ)) + ((s_U * Δ_U : ℕ) : ℝ) + 1
  have hA_pos : 0 < A_deg := by positivity
  refine ⟨A_deg, hA_pos, fun U hU m k' P Q ε hε hballU hk'1 ↦ ?_⟩
  obtain ⟨u, Ψ_U, hu_deg, hU_eq⟩ := hU
  let nzU : Finset (Fin s_U) := Finset.univ.filter fun r ↦ u r ≠ 0
  let F_U : MvPolynomial (Fin d) ℝ := ∏ r ∈ nzU, u r
  have hFU_ne : F_U ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun r hr ↦ (Finset.mem_filter.mp hr).2
  have hFU_deg : F_U.totalDegree ≤ s_U * Δ_U := by
    have hprod_deg : ∀ s : Finset (Fin s_U),
        (∏ r ∈ s, u r).totalDegree ≤ ∑ r ∈ s, (u r).totalDegree := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert r s hr ih =>
        rw [Finset.prod_insert hr, Finset.sum_insert hr]
        exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add_left ih _)
    calc F_U.totalDegree ≤ ∑ r ∈ nzU, (u r).totalDegree := hprod_deg nzU
      _ ≤ ∑ _r ∈ nzU, Δ_U := Finset.sum_le_sum fun r _ ↦ hu_deg r
      _ = nzU.card * Δ_U := by simp
      _ ≤ s_U * Δ_U := Nat.mul_le_mul_right Δ_U
          ((Finset.card_le_card (Finset.subset_univ _)).trans (by simp))
  rcases Q.eq_empty_or_nonempty with rfl | hQne
  · refine ⟨1, fun i ↦ (Finset.notMem_empty i.1 i.2).elim, ?_,
      fun i ↦ (Finset.notMem_empty i.1 i.2).elim,
      fun i ↦ (Finset.notMem_empty i.1 i.2).elim,
      fun i ↦ (Finset.notMem_empty i.1 i.2).elim, fun x _ ↦ ?_⟩
    · have : (1 : MvPolynomial (Fin d) ℝ).totalDegree = 0 := MvPolynomial.totalDegree_one
      rw [this, Nat.cast_zero]; positivity
    · have hemp : ({i : (∅ : Finset (Fin m)) |
          (Finset.notMem_empty i.1 i.2).elim ∈ connectedComponentIn (polyZeroSet 1)ᶜ x} :
            Set _) = ∅ :=
        Set.eq_empty_of_forall_notMem fun i _ ↦ Finset.notMem_empty i.1 i.2
      rw [hemp]; simp
  let R_deg : ℕ := Nat.floor (A_deg * (k' : ℝ) ^ ((1 : ℝ) / (d : ℝ)))
  have hk'1R : (1 : ℝ) ≤ (k' : ℝ) ^ ((1 : ℝ) / (d : ℝ)) :=
    Real.one_le_rpow (by exact_mod_cast (show 1 ≤ k' by omega)) (by positivity)
  have hR_ge : C_GK * ((4 * k' : ℕ) : ℝ) ^ ((1 : ℝ) / (d : ℝ)) + ((s_U * Δ_U : ℕ) : ℝ) ≤
      (R_deg : ℝ) := by
    have hmul : ((4 * k' : ℕ) : ℝ) ^ ((1 : ℝ) / (d : ℝ)) =
        (4 : ℝ) ^ ((1 : ℝ) / (d : ℝ)) * (k' : ℝ) ^ ((1 : ℝ) / (d : ℝ)) := by
      push_cast; exact Real.mul_rpow (by positivity) (by positivity)
    have hlt := Nat.lt_floor_add_one (A_deg * (k' : ℝ) ^ ((1 : ℝ) / (d : ℝ)))
    have hle1 : ((s_U * Δ_U : ℕ) : ℝ) + 1 ≤ (((s_U * Δ_U : ℕ) : ℝ) + 1) *
        (k' : ℝ) ^ ((1 : ℝ) / (d : ℝ)) := le_mul_of_one_le_right (by positivity) hk'1R
    have hA_exp : A_deg * (k' : ℝ) ^ ((1 : ℝ) / (d : ℝ)) =
        C_GK * (4 : ℝ) ^ ((1 : ℝ) / (d : ℝ)) * (k' : ℝ) ^ ((1 : ℝ) / (d : ℝ)) +
        (((s_U * Δ_U : ℕ) : ℝ) + 1) * (k' : ℝ) ^ ((1 : ℝ) / (d : ℝ)) := by
      dsimp only [A_deg]; ring
    rw [hmul]; linarith
  let L : ℕ := max (2 * R_deg + 2) (4 * k' + 1)
  have hL_pos : 0 < L := by omega
  let gridTbl (i : Q) (j : Fin d) (a : Fin L) : ℝ :=
    P i.1 j + (ε / 2) * ((a.1 : ℝ) / (L : ℝ))
  let gridPt (i : Q) (a : Fin d → Fin L) : Fin d → ℝ := fun j ↦ gridTbl i j (a j)
  have hgridTbl_inj : ∀ (i : Q) (j : Fin d), Function.Injective (gridTbl i j) := by
    intro i j a b hab
    have hLposR : (0 : ℝ) < (L : ℝ) := by positivity
    have h1 : (ε / 2) * ((a.1 : ℝ) / (L : ℝ)) = (ε / 2) * ((b.1 : ℝ) / (L : ℝ)) := by
      dsimp only [gridTbl] at hab; linarith
    have h2 := mul_left_cancel₀ (show ε / 2 ≠ 0 by positivity) h1
    exact Fin.ext (Nat.cast_injective ((div_left_inj₀ hLposR.ne').mp h2))
  have hgridPt_ball : ∀ (i : Q) (a : Fin d → Fin L), gridPt i a ∈ Metric.ball (P i.1) ε := by
    intro i a
    rw [Metric.mem_ball, dist_pi_lt_iff hε]
    intro j
    rw [Real.dist_eq]
    dsimp only [gridPt, gridTbl]
    have hdiv_nn : 0 ≤ ((a j).1 : ℝ) / (L : ℝ) := by positivity
    have hdiv_lt : ((a j).1 : ℝ) / (L : ℝ) < 1 :=
      (div_lt_one (by positivity : (0 : ℝ) < (L : ℝ))).mpr (by exact_mod_cast (a j).2)
    rw [add_sub_cancel_left, abs_of_nonneg (mul_nonneg (by positivity) hdiv_nn)]
    nlinarith
  have hcard_grid : Fintype.card (Q × (Fin d → Fin L)) = Q.card * L ^ d := by
    rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_pi, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, Fintype.card_fin]
  let eGrid : Fin (Q.card * L ^ d) ≃ Q × (Fin d → Fin L) :=
    (Fintype.equivFinOfCardEq hcard_grid).symm
  let Pgrid : Fin (Q.card * L ^ d) → (Fin d → ℝ) := fun idx ↦ gridPt (eGrid idx).1 (eGrid idx).2
  have h4k_lt : 4 * k' < Q.card * L ^ d := by
    have hQpos : 1 ≤ Q.card := Finset.one_le_card.mpr hQne
    have hL_le : L ≤ L ^ d := Nat.le_self_pow (by omega) L
    have h4k_lt_L : 4 * k' < L := by omega
    calc 4 * k' < L := h4k_lt_L
      _ ≤ L ^ d := hL_le
      _ = 1 * L ^ d := (one_mul _).symm
      _ ≤ Q.card * L ^ d := Nat.mul_le_mul_right _ hQpos
  obtain ⟨f₀, hf₀_ne, hf₀_deg, hf₀_cap⟩ :=
    hGK (Q.card * L ^ d) (4 * k') Pgrid (by omega) h4k_lt
  let f : MvPolynomial (Fin d) ℝ := f₀ * F_U
  have hf_ne : f ≠ 0 := mul_ne_zero hf₀_ne hFU_ne
  have hf_deg_R : (f.totalDegree : ℝ) ≤ (R_deg : ℝ) := by
    have h1 : (f.totalDegree : ℝ) ≤ (f₀.totalDegree : ℝ) + (F_U.totalDegree : ℝ) := by
      exact_mod_cast MvPolynomial.totalDegree_mul f₀ F_U
    have h2 : (F_U.totalDegree : ℝ) ≤ ((s_U * Δ_U : ℕ) : ℝ) := by exact_mod_cast hFU_deg
    linarith
  have hf_deg_nat : f.totalDegree ≤ R_deg := by exact_mod_cast hf_deg_R
  have hf_deg_A : (f.totalDegree : ℝ) ≤ A_deg * (k' : ℝ) ^ ((1 : ℝ) / (d : ℝ)) :=
    hf_deg_R.trans (Nat.floor_le (by positivity))
  have hf_cap : ∀ x ∈ (polyZeroSet f)ᶜ,
      ({idx : Fin (Q.card * L ^ d) |
        Pgrid idx ∈ connectedComponentIn (polyZeroSet f)ᶜ x}).ncard ≤
        (Q.card * L ^ d) / (4 * k') := by
    intro x hx
    have hsub_compl : (polyZeroSet f)ᶜ ⊆ (polyZeroSet f₀)ᶜ := fun z hz h0 ↦
      hz (by simp only [mem_polyZeroSet_iff, f, map_mul]; exact mul_eq_zero_of_left h0 _)
    have hx₀ : x ∈ (polyZeroSet f₀)ᶜ := hsub_compl hx
    have hsub_cc : connectedComponentIn (polyZeroSet f)ᶜ x ⊆
        connectedComponentIn (polyZeroSet f₀)ᶜ x :=
      connectedComponentIn_mono x hsub_compl
    have hsub_idx :
        {idx : Fin (Q.card * L ^ d) | Pgrid idx ∈ connectedComponentIn (polyZeroSet f)ᶜ x} ⊆
        {idx : Fin (Q.card * L ^ d) | Pgrid idx ∈ connectedComponentIn (polyZeroSet f₀)ᶜ x} :=
      fun _ hi ↦ hsub_cc hi
    exact (Set.ncard_le_ncard hsub_idx (Set.toFinite _)).trans (hf₀_cap x hx₀)
  let goodGrid (i : Q) : Finset (Fin d → Fin L) :=
    Finset.univ.filter fun a ↦ gridPt i a ∈ (polyZeroSet f)ᶜ
  have hgood_card : ∀ i : Q, L ^ d ≤ 2 * (goodGrid i).card := by
    intro i
    have hbad : ((Finset.univ : Finset (Fin d → Fin L)).filter fun a ↦
        MvPolynomial.eval (gridPt i a) f = 0).card ≤ f.totalDegree * L ^ (d - 1) :=
      card_eval_eq_zero_productGrid_le (gridTbl i) (hgridTbl_inj i) f hf_ne
    have hpart : (goodGrid i).card +
        ((Finset.univ : Finset (Fin d → Fin L)).filter fun a ↦
          MvPolynomial.eval (gridPt i a) f = 0).card = L ^ d := by
      have htot : (Finset.univ : Finset (Fin d → Fin L)).card = L ^ d := by
        rw [Finset.card_univ, Fintype.card_pi, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin, Fintype.card_fin]
      rw [← htot]
      have hdisj : Disjoint (goodGrid i) ((Finset.univ : Finset (Fin d → Fin L)).filter fun a ↦
          MvPolynomial.eval (gridPt i a) f = 0) := by
        rw [Finset.disjoint_left]
        intro a ha1 ha2
        exact (Finset.mem_filter.mp ha1).2 (Finset.mem_filter.mp ha2).2
      have hunion : goodGrid i ∪ ((Finset.univ : Finset (Fin d → Fin L)).filter fun a ↦
          MvPolynomial.eval (gridPt i a) f = 0) = Finset.univ := by
        ext a
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true,
          goodGrid, Set.mem_compl_iff, mem_polyZeroSet_iff]
        exact em' _
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    have hdeg_half : 2 * (f.totalDegree * L ^ (d - 1)) ≤ L ^ d := by
      have hpow : L ^ d = L * L ^ (d - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hd, pow_succ']
      rw [hpow, ← mul_assoc]
      exact Nat.mul_le_mul_right _ (by omega)
    omega
  let B : ℕ := max 1 (Q.card / k')
  have hQ_le_2Bk : (Q.card : ℝ) ≤ 2 * (B : ℝ) * (k' : ℝ) := by
    by_cases hlt : Q.card < k'
    · have hB1 : 1 ≤ B := le_max_left _ _
      have h1 : (Q.card : ℝ) ≤ (k' : ℝ) := by exact_mod_cast hlt.le
      have h2 : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB1
      nlinarith
    · push Not at hlt
      have hdiv_ge1 : 1 ≤ Q.card / k' := Nat.div_pos hlt (by omega)
      have hB_le : Q.card / k' ≤ B := le_max_right _ _
      have hmod : Q.card < (Q.card / k' + 1) * k' := by
        have := Nat.div_add_mod Q.card k'
        have := Nat.mod_lt Q.card (by omega : 0 < k')
        nlinarith
      have hnat : Q.card ≤ 2 * B * k' := by nlinarith
      exact_mod_cast hnat
  have hcomp_fin := (ncard_components_compl_polyZeroSet_le f hf_deg_nat).1
  let comps : Finset (Set (Fin d → ℝ)) := hcomp_fin.toFinset
  let hitComps (i : Q) : Finset (Set (Fin d → ℝ)) :=
    comps.filter fun C ↦ ∃ a ∈ goodGrid i, gridPt i a ∈ C
  let N (i : Q) : Finset (Set (Fin d → ℝ) × Fin B) := (hitComps i) ×ˢ Finset.univ
  have hhall : ∀ A : Finset Q, A.card ≤ (A.biUnion N).card := by
    intro A
    let Ucomps : Finset (Set (Fin d → ℝ)) := A.biUnion hitComps
    have hcard_rhs : (A.biUnion N).card = Ucomps.card * B := by
      have heq : A.biUnion N = Ucomps ×ˢ (Finset.univ : Finset (Fin B)) := by
        ext ⟨C, b⟩; simp [N, Ucomps]
      rw [heq, Finset.card_product, Finset.card_univ, Fintype.card_fin]
    rw [hcard_rhs]
    have hL_posR : (0 : ℝ) < ((L ^ d : ℕ) : ℝ) := by positivity
    have hgood_posR : ∀ i : Q, (0 : ℝ) < ((goodGrid i).card : ℝ) := fun i ↦ by
      have h1 := hgood_card i
      have h2 : 0 < L ^ d := pow_pos hL_pos d
      exact_mod_cast (by omega : 0 < (goodGrid i).card)
    have hrow : ∀ i ∈ A,
        (1 : ℝ) = ∑ C ∈ Ucomps,
          (((goodGrid i).filter fun a ↦ gridPt i a ∈ C).card : ℝ) / ((goodGrid i).card : ℝ) := by
      intro i hiA
      rw [← Finset.sum_div, eq_div_iff (hgood_posR i).ne', one_mul]
      norm_cast
      have hpart : goodGrid i =
          Ucomps.biUnion fun C ↦ (goodGrid i).filter fun a ↦ gridPt i a ∈ C := by
        ext a; simp only [Finset.mem_biUnion, Finset.mem_filter]
        constructor
        · intro ha
          let C₀ := connectedComponentIn (polyZeroSet f)ᶜ (gridPt i a)
          have hC₀_comps : C₀ ∈ comps :=
            hcomp_fin.mem_toFinset.mpr ⟨gridPt i a, (Finset.mem_filter.mp ha).2, rfl⟩
          have haC₀ : gridPt i a ∈ C₀ := mem_connectedComponentIn (Finset.mem_filter.mp ha).2
          have hC₀_hit : C₀ ∈ hitComps i := Finset.mem_filter.mpr ⟨hC₀_comps, a, ha, haC₀⟩
          exact ⟨C₀, Finset.mem_biUnion.mpr ⟨i, hiA, hC₀_hit⟩, ha, haC₀⟩
        · rintro ⟨_, _, ha, _⟩; exact ha
      have hdisj : Set.PairwiseDisjoint (Ucomps : Set (Set (Fin d → ℝ)))
          (fun C ↦ (goodGrid i).filter fun a ↦ gridPt i a ∈ C) := by
        intro C₁ hC₁ C₂ hC₂ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro a ha1 ha2
        have hC₁_mem : C₁ ∈ comps :=
          (Finset.mem_filter.mp (Finset.mem_biUnion.mp hC₁).choose_spec.2).1
        have hC₂_mem : C₂ ∈ comps :=
          (Finset.mem_filter.mp (Finset.mem_biUnion.mp hC₂).choose_spec.2).1
        obtain ⟨x₁, _, rfl⟩ := hcomp_fin.mem_toFinset.mp hC₁_mem
        obtain ⟨x₂, _, rfl⟩ := hcomp_fin.mem_toFinset.mp hC₂_mem
        exact hne ((connectedComponentIn_eq (Finset.mem_filter.mp ha1).2).trans
          (connectedComponentIn_eq (Finset.mem_filter.mp ha2).2).symm)
      conv_lhs => rw [hpart]
      exact Finset.card_biUnion hdisj
    have hcol : ∀ C ∈ Ucomps,
        (∑ i ∈ A, (((goodGrid i).filter fun a ↦ gridPt i a ∈ C).card : ℝ) /
          ((goodGrid i).card : ℝ)) ≤ (B : ℝ) := by
      intro C hCU
      have hC_comps : C ∈ comps :=
        (Finset.mem_filter.mp (Finset.mem_biUnion.mp hCU).choose_spec.2).1
      obtain ⟨xC, hxC, rfl⟩ := hcomp_fin.mem_toFinset.mp hC_comps
      have hsum_nat : (∑ i ∈ A, ((goodGrid i).filter fun a ↦
          gridPt i a ∈ connectedComponentIn (polyZeroSet f)ᶜ xC).card) ≤
          (Q.card * L ^ d) / (4 * k') := by
        let bigS : Finset (Q × (Fin d → Fin L)) :=
          (A.sigma fun i ↦ (goodGrid i).filter fun a ↦
            gridPt i a ∈ connectedComponentIn (polyZeroSet f)ᶜ xC).map
          ⟨fun p ↦ (p.1, p.2), fun p q h ↦ by cases p; cases q; cases h; rfl⟩
        have hbig_card : bigS.card = ∑ i ∈ A, ((goodGrid i).filter fun a ↦
            gridPt i a ∈ connectedComponentIn (polyZeroSet f)ᶜ xC).card := by simp [bigS]
        rw [← hbig_card]
        have hsub : ((bigS.image eGrid.symm : Finset _) : Set _) ⊆
            {idx : Fin (Q.card * L ^ d) |
              Pgrid idx ∈ connectedComponentIn (polyZeroSet f)ᶜ xC} := by
          intro idx hidx
          obtain ⟨⟨i, a⟩, hia, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hidx)
          simp only [bigS, Finset.mem_map, Finset.mem_sigma] at hia
          obtain ⟨⟨i', a'⟩, ⟨_, ha'⟩, heq⟩ := hia
          cases heq
          simpa [Pgrid] using (Finset.mem_filter.mp ha').2
        calc bigS.card = (bigS.image eGrid.symm).card :=
              (Finset.card_image_of_injective _ eGrid.symm.injective).symm
          _ = ((bigS.image eGrid.symm : Finset _) : Set _).ncard := (Set.ncard_coe_finset _).symm
          _ ≤ ({idx | Pgrid idx ∈ connectedComponentIn (polyZeroSet f)ᶜ xC}).ncard :=
              Set.ncard_le_ncard hsub (Set.toFinite _)
          _ ≤ (Q.card * L ^ d) / (4 * k') := hf_cap xC hxC
      have hterm : ∀ i ∈ A,
          (((goodGrid i).filter fun a ↦
            gridPt i a ∈ connectedComponentIn (polyZeroSet f)ᶜ xC).card : ℝ) /
            ((goodGrid i).card : ℝ) ≤
          (2 / ((L ^ d : ℕ) : ℝ)) *
            (((goodGrid i).filter fun a ↦
              gridPt i a ∈ connectedComponentIn (polyZeroSet f)ᶜ xC).card : ℝ) := by
        intro i _
        rw [div_eq_mul_inv, mul_comm (2 / ((L ^ d : ℕ) : ℝ))]
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        rw [le_div_iff₀ hL_posR, inv_mul_le_iff₀ (hgood_posR i)]
        have h1 : ((L ^ d : ℕ) : ℝ) ≤ 2 * ((goodGrid i).card : ℝ) := by
          exact_mod_cast hgood_card i
        linarith
      have hcapR : (((Q.card * L ^ d) / (4 * k') : ℕ) : ℝ) ≤
          ((Q.card : ℝ) * ((L ^ d : ℕ) : ℝ)) / (4 * (k' : ℝ)) := by
        rw [le_div_iff₀ (by positivity)]
        have hR : ((((Q.card * L ^ d) / (4 * k')) * (4 * k') : ℕ) : ℝ) ≤
            ((Q.card * L ^ d : ℕ) : ℝ) := Nat.cast_le.mpr (Nat.div_mul_le_self _ _)
        push_cast at hR ⊢; linarith
      calc (∑ i ∈ A, (((goodGrid i).filter fun a ↦
              gridPt i a ∈ connectedComponentIn (polyZeroSet f)ᶜ xC).card : ℝ) /
            ((goodGrid i).card : ℝ))
          ≤ ∑ i ∈ A, (2 / ((L ^ d : ℕ) : ℝ)) *
              (((goodGrid i).filter fun a ↦
                gridPt i a ∈ connectedComponentIn (polyZeroSet f)ᶜ xC).card : ℝ) :=
            Finset.sum_le_sum hterm
        _ = (2 / ((L ^ d : ℕ) : ℝ)) *
              ((∑ i ∈ A, ((goodGrid i).filter fun a ↦
                gridPt i a ∈ connectedComponentIn (polyZeroSet f)ᶜ xC).card : ℕ) : ℝ) := by
            rw [← Finset.mul_sum]; push_cast; rfl
        _ ≤ (2 / ((L ^ d : ℕ) : ℝ)) * (((Q.card * L ^ d) / (4 * k') : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hsum_nat) (by positivity)
        _ ≤ (2 / ((L ^ d : ℕ) : ℝ)) * (((Q.card : ℝ) * ((L ^ d : ℕ) : ℝ)) / (4 * (k' : ℝ))) :=
            mul_le_mul_of_nonneg_left hcapR (by positivity)
        _ = (Q.card : ℝ) / (2 * (k' : ℝ)) := by
            field_simp [hL_posR.ne', (show (k' : ℝ) ≠ 0 by positivity)]; ring
        _ ≤ (B : ℝ) := by rw [div_le_iff₀ (by positivity)]; linarith [hQ_le_2Bk]
    have hA_leR : (A.card : ℝ) ≤ (Ucomps.card : ℝ) * (B : ℝ) := by
      calc (A.card : ℝ) = ∑ _i ∈ A, (1 : ℝ) := by simp
        _ = ∑ i ∈ A, ∑ C ∈ Ucomps,
              (((goodGrid i).filter fun a ↦ gridPt i a ∈ C).card : ℝ) /
              ((goodGrid i).card : ℝ) := Finset.sum_congr rfl hrow
        _ = ∑ C ∈ Ucomps, ∑ i ∈ A,
              (((goodGrid i).filter fun a ↦ gridPt i a ∈ C).card : ℝ) /
              ((goodGrid i).card : ℝ) := Finset.sum_comm
        _ ≤ ∑ _C ∈ Ucomps, (B : ℝ) := Finset.sum_le_sum hcol
        _ = (Ucomps.card : ℝ) * (B : ℝ) := by simp
    exact_mod_cast hA_leR
  obtain ⟨φ, hφ_inj, hφ_mem⟩ :=
    (Finset.all_card_le_biUnion_card_iff_existsInjective' N).mp hhall
  have hq_ex : ∀ i : Q, ∃ a ∈ goodGrid i, gridPt i a ∈ (φ i).1 := fun i ↦
    (Finset.mem_filter.mp (Finset.mem_product.mp (hφ_mem i)).1).2
  choose a_of ha_good ha_mem using hq_ex
  let q : Q → (Fin d → ℝ) := fun i ↦ gridPt i (a_of i)
  have hq_cc : ∀ i : Q, connectedComponentIn (polyZeroSet f)ᶜ (q i) = (φ i).1 := by
    intro i
    have hC_comps : (φ i).1 ∈ comps :=
      (Finset.mem_filter.mp (Finset.mem_product.mp (hφ_mem i)).1).1
    obtain ⟨x₀, _, hx₀⟩ := hcomp_fin.mem_toFinset.mp hC_comps
    dsimp only at hx₀
    have hmem : q i ∈ connectedComponentIn (polyZeroSet f)ᶜ x₀ := by
      rw [hx₀]; exact ha_mem i
    rw [← hx₀]
    exact (connectedComponentIn_eq hmem).symm
  refine ⟨f, q, hf_deg_A, fun i ↦ hgridPt_ball i (a_of i),
    fun i ↦ (Finset.mem_filter.mp (ha_good i)).2, ?_, ?_⟩
  · intro i z hz
    have hqiU : q i ∈ U := hballU i.1 i.2 (hgridPt_ball i (a_of i))
    rw [hU_eq] at hqiU ⊢
    have hsig_eq : (fun r : Fin s_U ↦ SignType.sign (MvPolynomial.eval z (u r))) =
        (fun r : Fin s_U ↦ SignType.sign (MvPolynomial.eval (q i) (u r))) := by
      ext r
      by_cases hur : u r = 0
      · simp [hur]
      · have hnz_cc : ∀ y ∈ connectedComponentIn (polyZeroSet f)ᶜ (q i),
            MvPolynomial.eval y (u r) ≠ 0 := by
          intro y hy h0
          have hyf : MvPolynomial.eval y f ≠ 0 := connectedComponentIn_subset _ _ hy
          apply hyf
          simp only [f, F_U, map_mul, map_prod]
          have hr_mem : r ∈ nzU := Finset.mem_filter.mpr ⟨Finset.mem_univ r, hur⟩
          rw [Finset.prod_eq_zero hr_mem h0, mul_zero]
        have hqi_nz : MvPolynomial.eval (q i) (u r) ≠ 0 :=
          hnz_cc (q i) (mem_connectedComponentIn (Finset.mem_filter.mp (ha_good i)).2)
        have hz_nz : MvPolynomial.eval z (u r) ≠ 0 := hnz_cc z hz
        have himg : IsPreconnected ((fun y ↦ MvPolynomial.eval y (u r)) ''
            connectedComponentIn (polyZeroSet f)ᶜ (q i)) :=
          isPreconnected_connectedComponentIn.image _
            (MvPolynomial.continuous_eval (u r)).continuousOn
        rcases lt_or_gt_of_ne hz_nz with hzn | hzp <;> rcases lt_or_gt_of_ne hqi_nz with hqn | hqp
        · rw [sign_neg hzn, sign_neg hqn]
        · obtain ⟨y, hyC, hy0⟩ := himg.Icc_subset ⟨z, hz, rfl⟩
            ⟨q i, mem_connectedComponentIn (Finset.mem_filter.mp (ha_good i)).2, rfl⟩
            ⟨hzn.le, hqp.le⟩
          exact (hnz_cc y hyC hy0).elim
        · obtain ⟨y, hyC, hy0⟩ := himg.Icc_subset
            ⟨q i, mem_connectedComponentIn (Finset.mem_filter.mp (ha_good i)).2, rfl⟩
            ⟨z, hz, rfl⟩ ⟨hqn.le, hzp.le⟩
          exact (hnz_cc y hyC hy0).elim
        · rw [sign_pos hzp, sign_pos hqp]
    simpa [hsig_eq] using hqiU
  · intro x _
    let Sx : Finset Q := Finset.univ.filter fun i : Q ↦
      q i ∈ connectedComponentIn (polyZeroSet f)ᶜ x
    have hnc : ({i : Q | q i ∈ connectedComponentIn (polyZeroSet f)ᶜ x}).ncard = Sx.card := by
      have : ({i : Q | q i ∈ connectedComponentIn (polyZeroSet f)ᶜ x}) = (Sx : Set Q) := by
        ext i; simp [Sx]
      rw [this, Set.ncard_coe_finset]
    rw [hnc]
    have hinj : Set.InjOn (fun i : Q ↦ (φ i).2) Sx := by
      intro i₁ hi₁ i₂ hi₂ heq2
      have h1 : (φ i₁).1 = connectedComponentIn (polyZeroSet f)ᶜ x := by
        rw [← hq_cc i₁]; exact (connectedComponentIn_eq (Finset.mem_filter.mp hi₁).2).symm
      have h2 : (φ i₂).1 = connectedComponentIn (polyZeroSet f)ᶜ x := by
        rw [← hq_cc i₂]; exact (connectedComponentIn_eq (Finset.mem_filter.mp hi₂).2).symm
      exact hφ_inj (Prod.ext (h1.trans h2.symm) heq2)
    calc Sx.card = (Sx.image fun i ↦ (φ i).2).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.univ : Finset (Fin B)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = B := by simp

end OpenBallPartition

end

end Papers.arxiv_2504_05861
