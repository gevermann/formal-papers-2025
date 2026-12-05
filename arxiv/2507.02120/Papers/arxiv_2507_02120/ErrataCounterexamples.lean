module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitris Bertsimas, Dick den Hertog,
   Thodoris Koukouvinos, "A novel exact approach to polynomial optimization", arXiv:2507.02120,
   https://arxiv.org/abs/2507.02120v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Basic
public import Papers.arxiv_2507_02120.Defs
public import Papers.arxiv_2507_02120.DegreeThree
public import Papers.arxiv_2507_02120.DegreeFour

import Mathlib.Analysis.InnerProductSpace.PiL2
import Papers.arxiv_2507_02120.DegreeFourSDP
import Papers.arxiv_2507_02120.GershgorinDegreeThree

/-!
# Source Discrepancy Counterexamples and Non-Vacuity Witnesses

This module documents compiling counterexamples for the three statement/proof discrepancies in
Dimitris Bertsimas, Dick den Hertog, and Thodoris Koukouvinos, *"A novel exact approach to
polynomial optimization"* (`arXiv:2507.02120`, `RPT_paper1.tex`),
and verifies intended-domain non-vacuity on a non-degenerate bivariate ($n = 2$) RPT point:

1. **Section 3.1, Proof of Theorem 3.1 (`\label{thm:exist_degree4}`, lines 397 and 406)**:
   - `erratum_degree4_missing_factor_x_i`: omitting the multiplier $x_i$ in
     $\sum_{i=1}^n p_2^i(\boldsymbol{x})$ on line 406 fails on $n = 1$, $p_4(x) = -x_0^2$ at
     $x = (1/2) \in [0, 1]^1$ ($-7/8 \ne -1/4$).
   - `erratum_degree4_missing_diagonal_two`: even after restoring $x_i$ in
     $\sum_{i=1}^n x_i p_2^i(\boldsymbol{x})$, setting $q_2^{ij}(\boldsymbol{x}) =
     \alpha \|\boldsymbol{x}\|^2$ uniformly for all $i, j$ (factor $1$ instead of $2$ on the
     diagonal $i = j$) fails on $n = 1$, $p_4(x) = -x_0^2$ at $x = (1/2) \in [0, 1]^1$
     ($-5/16 \ne -1/4$).
2. **Section 4.1, Theorem 6 (`\label{thm:exists_degree_arb}`, lines 534–545)**:
   - `erratum_arbitrary_degree_subset_basis_fails`: defining $f_{\mathcal{I},\mathcal{J}}$ over
     disjoint **subsets** $\mathcal{I}, \mathcal{J} \subseteq [n]$ with
     $|\mathcal{I} \cup \mathcal{J}| \le d - 2$ restricts every coordinate degree to at most $3$,
     so no choice of quadratics $q_{\mathcal{I},\mathcal{J}}$ represents $p_4(\boldsymbol{x}) =
     x_0^4$ on $[0, 1]^n$ for any $n \ge 1$ and $d = 4$.
3. **Appendix B, Theorem 8 (`\label{thm:arb_degree_first}`, lines 780–786)**:
   - `erratum_first_type_global_convexity_fails`: requiring $p_{d-1}^i, q_{d-1}^i$ to be convex on
     all of $\mathbb{R}^n$ (rather than on $[0, 1]^n$ as in the proof at line 793) fails for
     $n = 1$, $d = 4$, $p_4(\boldsymbol{x}) = x_0^4$, because any cubic polynomial convex on
     $\mathbb{R}$ has degree at most $2$.
4. **Intended-domain joint satisfiability (`nonvacuity_degree3_sdp_n2`)**:
   - Exhibits an interior bivariate ($n = 2$, $x = (1/2, 1/2)$, $U_{ij} = 1/4$) instance
     satisfying all hypotheses of `reformulation_degree3` simultaneously.

## Main declarations

- `Papers.«arxiv-2507.02120».subsetBasisFactor`,
  `Papers.«arxiv-2507.02120».erratum_degree4_missing_factor_x_i`,
  `Papers.«arxiv-2507.02120».erratum_degree4_missing_diagonal_two`,
  `Papers.«arxiv-2507.02120».erratum_arbitrary_degree_subset_basis_fails`,
  `Papers.«arxiv-2507.02120».erratum_first_type_global_convexity_fails`,
  `Papers.«arxiv-2507.02120».nonvacuity_degree3_sdp_n2`.

## Source correspondence

- `RPT_paper1.tex`, lines 397 & 406 (`\label{thm:exist_degree4}`),
  lines 534–545 (`\label{thm:exists_degree_arb}`), and lines 780–786
  (`\label{thm:arb_degree_first}`).
-/

public section

namespace Papers.arxiv_2507_02120

open Matrix

/-! ### Erratum 1: Proof of Theorem 4 (`\label{thm:exist_degree4}`, lines 397 and 406) -/

/-- **Erratum 1a (`RPT_paper1.tex`, line 406)**: On $n = 1$ with $p_4(x) = -x_0^2$
($\alpha = 1$), evaluating the literal line-406 display with $\sum_{i=1}^n p_2^i(\boldsymbol{x})$
(omitting the multiplier $x_i$) at $x = (1/2) \in [0, 1]^1$ yields $-7/8 \ne -1/4 = p_4(1/2)$,
even when the diagonal correction $q_2^{00}(\boldsymbol{x}) = 2\alpha \|\boldsymbol{x}\|^2$ is
included. -/
theorem erratum_degree4_missing_factor_x_i :
    let c4 : Fin 1 → Fin 1 → Fin 1 → Fin 1 → ℝ := fun _ _ _ _ ↦ 0
    let c3 : Fin 1 → Fin 1 → Fin 1 → ℝ := fun _ _ _ ↦ 0
    let c2 : Matrix (Fin 1) (Fin 1) ℝ := -(1 : Matrix (Fin 1) (Fin 1) ℝ)
    let c1 : Fin 1 → ℝ := 0
    let c0 : ℝ := 0
    let α : ℝ := 1
    let p2ij : Fin 1 → Fin 1 → (Fin 1 → ℝ) → ℝ := fun _ _ x ↦ α * quadNormSq x
    let q2ij : Fin 1 → Fin 1 → (Fin 1 → ℝ) → ℝ := fun i j x ↦
      (if i = j then (2 : ℝ) else 1) * (α * quadNormSq x)
    let t2ij : Fin 1 → Fin 1 → (Fin 1 → ℝ) → ℝ := fun _ _ x ↦ α * quadNormSq x
    let p2i : Fin 1 → (Fin 1 → ℝ) → ℝ := fun i x ↦ α * quadNormSq x - 3 * α * x i
    let q2i : Fin 1 → (Fin 1 → ℝ) → ℝ := fun _ x ↦ α * quadNormSq x
    let beta2 : (Fin 1 → ℝ) → ℝ := fun x ↦ dotProduct x (c2 *ᵥ x) + α * quadNormSq x
    let x : Fin 1 → ℝ := fun _ ↦ (1 / 2 : ℝ)
    x ∈ Set.Icc (0 : Fin 1 → ℝ) 1 ∧
      (∑ i : Fin 1, ∑ j ∈ Finset.Ici i, x i * x j * p2ij i j x) +
      (∑ i : Fin 1, ∑ j : Fin 1, x i * (1 - x j) * q2ij i j x) +
      (∑ i : Fin 1, ∑ j ∈ Finset.Ici i, (1 - x i) * (1 - x j) * t2ij i j x) +
      (∑ i : Fin 1, p2i i x) +
      (∑ i : Fin 1, (1 - x i) * q2i i x) + beta2 x ≠
      poly4Eval c4 c3 c2 c1 c0 x := by
  dsimp only
  refine ⟨⟨fun _ ↦ by norm_num, fun _ ↦ by norm_num⟩, ?_⟩
  rw [poly4Eval_def, quadEval_def, quadNormSq_eq_sum]
  simp [dotProduct, mulVec]
  norm_num

/-- **Erratum 1b (`RPT_paper1.tex`, line 397)**: Even after restoring the multiplier $x_i$ in
$\sum_{i=1}^n x_i p_2^i(\boldsymbol{x})$, setting $q_2^{ij}(\boldsymbol{x}) =
\alpha \|\boldsymbol{x}\|^2$ uniformly for all $i, j \in [n]$ (missing the factor $2$ on the
diagonal $i = j$) fails on $n = 1$, $p_4(x) = -x_0^2$ ($\alpha = 1$) at $x = (1/2) \in [0, 1]^1$,
yielding $-5/16 \ne -1/4 = p_4(1/2)$. -/
theorem erratum_degree4_missing_diagonal_two :
    let c4 : Fin 1 → Fin 1 → Fin 1 → Fin 1 → ℝ := fun _ _ _ _ ↦ 0
    let c3 : Fin 1 → Fin 1 → Fin 1 → ℝ := fun _ _ _ ↦ 0
    let c2 : Matrix (Fin 1) (Fin 1) ℝ := -(1 : Matrix (Fin 1) (Fin 1) ℝ)
    let c1 : Fin 1 → ℝ := 0
    let c0 : ℝ := 0
    let α : ℝ := 1
    let p2ij : Fin 1 → Fin 1 → (Fin 1 → ℝ) → ℝ := fun _ _ x ↦ α * quadNormSq x
    let q2ij : Fin 1 → Fin 1 → (Fin 1 → ℝ) → ℝ := fun _ _ x ↦ α * quadNormSq x
    let t2ij : Fin 1 → Fin 1 → (Fin 1 → ℝ) → ℝ := fun _ _ x ↦ α * quadNormSq x
    let p2i : Fin 1 → (Fin 1 → ℝ) → ℝ := fun i x ↦ α * quadNormSq x - 3 * α * x i
    let q2i : Fin 1 → (Fin 1 → ℝ) → ℝ := fun _ x ↦ α * quadNormSq x
    let beta2 : (Fin 1 → ℝ) → ℝ := fun x ↦ dotProduct x (c2 *ᵥ x) + α * quadNormSq x
    let x : Fin 1 → ℝ := fun _ ↦ (1 / 2 : ℝ)
    x ∈ Set.Icc (0 : Fin 1 → ℝ) 1 ∧
      (∑ i : Fin 1, ∑ j ∈ Finset.Ici i, x i * x j * p2ij i j x) +
      (∑ i : Fin 1, ∑ j : Fin 1, x i * (1 - x j) * q2ij i j x) +
      (∑ i : Fin 1, ∑ j ∈ Finset.Ici i, (1 - x i) * (1 - x j) * t2ij i j x) +
      (∑ i : Fin 1, x i * p2i i x) +
      (∑ i : Fin 1, (1 - x i) * q2i i x) + beta2 x ≠
      poly4Eval c4 c3 c2 c1 c0 x := by
  dsimp only
  refine ⟨⟨fun _ ↦ by norm_num, fun _ ↦ by norm_num⟩, ?_⟩
  rw [poly4Eval_def, quadEval_def, quadNormSq_eq_sum]
  simp [dotProduct, mulVec]
  norm_num

/-! ### Erratum 2: Subset vs. multiset basis in Theorem 6 (`\label{thm:exists_degree_arb}`) -/

/-- Literal subset-indexed basis product $f_{\mathcal{I},\mathcal{J}}(\boldsymbol{x}) =
$\prod_{i \in \mathcal{I}} x_i \prod_{j \in \mathcal{J}} (1 - x_j)$ from Equation (10) of
`RPT_paper1.tex` (line 534), where $\mathcal{I}, \mathcal{J} \subseteq [n]$ are subsets. -/
noncomputable def subsetBasisFactor {n : ℕ} (I J : Finset (Fin n)) (x : Fin n → ℝ) : ℝ :=
  (∏ i ∈ I, x i) * ∏ j ∈ J, (1 - x j)

private lemma fourth_diff_cubic_eq_zero (a₃ a₂ a₁ a₀ : ℝ) :
    let g : ℝ → ℝ := fun t ↦ a₃ * t ^ 3 + a₂ * t ^ 2 + a₁ * t + a₀
    g 1 - 4 * g (3 / 4) + 6 * g (1 / 2) - 4 * g (1 / 4) + g 0 = 0 := by
  dsimp only; ring

private lemma subsetBasisFactor_ray_is_cubic {n : ℕ} (hn : 1 ≤ n) (I J : Finset (Fin n))
    (hdisj : Disjoint I J) (P : Matrix (Fin n) (Fin n) ℝ) (r : Fin n → ℝ) (w : ℝ) :
    ∃ a₃ a₂ a₁ a₀ : ℝ, ∀ t : ℝ,
      subsetBasisFactor I J (fun i ↦ if i = ⟨0, hn⟩ then t else 0) *
        quadEval P r w (fun i ↦ if i = ⟨0, hn⟩ then t else 0) =
      a₃ * t ^ 3 + a₂ * t ^ 2 + a₁ * t + a₀ := by
  let i₀ : Fin n := ⟨0, hn⟩
  let ray : ℝ → Fin n → ℝ := fun t i ↦ if i = i₀ then t else 0
  have hprodI : ∃ cI dI : ℝ, ∀ t : ℝ, (∏ i ∈ I, ray t i) = cI * t + dI := by
    by_cases hIsub : I ⊆ {i₀}
    · by_cases hi₀ : i₀ ∈ I
      · have hIeq : I = {i₀} := Finset.Subset.antisymm hIsub (Finset.singleton_subset_iff.mpr hi₀)
        refine ⟨1, 0, fun t ↦ ?_⟩; simp [hIeq, ray]
      · have hIeq : I = ∅ := Finset.eq_empty_of_forall_notMem fun x hx ↦ by
          rcases Finset.mem_singleton.mp (hIsub hx) with rfl; exact hi₀ hx
        refine ⟨0, 1, fun t ↦ ?_⟩; simp [hIeq]
    · obtain ⟨k, hkI, hkNot⟩ := Finset.not_subset.mp hIsub
      have hkne : k ≠ i₀ := by simpa using hkNot
      refine ⟨0, 0, fun t ↦ ?_⟩
      simp only [zero_mul, add_zero]
      exact Finset.prod_eq_zero hkI (by simp [ray, hkne])
  have hprodJ : ∃ cJ dJ : ℝ, ∀ t : ℝ, (∏ j ∈ J, (1 - ray t j)) = cJ * t + dJ := by
    by_cases hj₀ : i₀ ∈ J
    · refine ⟨-1, 1, fun t ↦ ?_⟩
      rw [← Finset.mul_prod_erase J _ hj₀]
      have herase : (∏ j ∈ J.erase i₀, (1 - ray t j)) = 1 :=
        Finset.prod_eq_one fun j hj ↦ by simp [ray, (Finset.mem_erase.mp hj).1]
      simp [ray, herase]; ring
    · refine ⟨0, 1, fun t ↦ ?_⟩
      have hall : (∏ j ∈ J, (1 - ray t j)) = 1 :=
        Finset.prod_eq_one fun j hj ↦ by
          have hne : j ≠ i₀ := fun h ↦ hj₀ (h ▸ hj)
          simp [ray, hne]
      simp [hall]
  have hquad : ∃ b₂ b₁ b₀ : ℝ, ∀ t : ℝ, quadEval P r w (ray t) = b₂ * t ^ 2 + b₁ * t + b₀ := by
    refine ⟨P i₀ i₀, r i₀, w, fun t ↦ ?_⟩
    rw [quadEval_def]
    have h1 : dotProduct (ray t) (P *ᵥ ray t) = P i₀ i₀ * t ^ 2 := by
      simp only [dotProduct, mulVec, ray, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte, mul_ite, mul_zero]; ring
    have h2 : dotProduct r (ray t) = r i₀ * t := by
      simp only [dotProduct, ray, mul_ite, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]
    rw [h1, h2]
  obtain ⟨cI, dI, hcI⟩ := hprodI
  obtain ⟨cJ, dJ, hcJ⟩ := hprodJ
  obtain ⟨b₂, b₁, b₀, hb⟩ := hquad
  by_cases hi₀I : i₀ ∈ I
  · have hj₀ : i₀ ∉ J := Finset.disjoint_left.mp hdisj hi₀I
    have hJ1 : ∀ t : ℝ, (∏ j ∈ J, (1 - ray t j)) = 1 := fun t ↦
      Finset.prod_eq_one fun j hj ↦ by
        have hne : j ≠ i₀ := fun h ↦ hj₀ (h ▸ hj)
        simp [ray, hne]
    refine ⟨cI * b₂, cI * b₁ + dI * b₂, cI * b₀ + dI * b₁, dI * b₀, fun t ↦ ?_⟩
    dsimp [subsetBasisFactor]; rw [hcI t, hJ1 t, hb t]; ring
  · have hIconst : ∀ t : ℝ, (∏ i ∈ I, ray t i) = dI := fun t ↦ by
      have h0 := hcI t; have h0' := hcI 0; simp only [mul_zero, zero_add] at h0'
      by_cases hIsub : I ⊆ {i₀}
      · have hIeq : I = ∅ := Finset.eq_empty_of_forall_notMem fun x hx ↦ by
          rcases Finset.mem_singleton.mp (hIsub hx) with rfl; exact hi₀I hx
        subst hIeq; simp only [Finset.prod_empty] at h0' ⊢; exact h0'
      · obtain ⟨k, hkI, hkNot⟩ := Finset.not_subset.mp hIsub
        have hkne : k ≠ i₀ := by simpa using hkNot
        have hp : (∏ i ∈ I, ray t i) = 0 := Finset.prod_eq_zero hkI (by simp [ray, hkne])
        have hp0 : (∏ i ∈ I, ray 0 i) = 0 := Finset.prod_eq_zero hkI (by simp [ray])
        linarith
    refine ⟨dI * cJ * b₂, dI * (cJ * b₁ + dJ * b₂), dI * (cJ * b₀ + dJ * b₁), dI * dJ * b₀,
      fun t ↦ ?_⟩
    dsimp [subsetBasisFactor]; rw [hIconst t, hcJ t, hb t]; ring

/-- **Erratum 2 (`RPT_paper1.tex`, lines 534–545, `\label{thm:exists_degree_arb}`)**:
With disjoint **subsets** $\mathcal{I}, \mathcal{J} \subseteq [n]$ (`Disjoint I J`,
`(I ∪ J).card ≤ 2`), no choice of quadratic forms $q_{\mathcal{I},\mathcal{J}}$ (even without
requiring convexity) can represent $p_4(\boldsymbol{x}) = x_0^4$ ($d = 4$, $n \ge 1$) on the
hypercube $[0, 1]^n$. -/
theorem erratum_arbitrary_degree_subset_basis_fails {n : ℕ} (hn : 1 ≤ n)
    (P : Finset (Fin n) → Finset (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (r : Finset (Fin n) → Finset (Fin n) → Fin n → ℝ)
    (w : Finset (Fin n) → Finset (Fin n) → ℝ) :
    ¬ ∀ x ∈ Set.Icc (0 : Fin n → ℝ) 1,
      (∑ I : Finset (Fin n), ∑ J : Finset (Fin n),
        if Disjoint I J ∧ (I ∪ J).card ≤ 2 then
          subsetBasisFactor I J x * quadEval (P I J) (r I J) (w I J) x
        else 0) = x ⟨0, hn⟩ ^ 4 := by
  intro hall
  let i₀ : Fin n := ⟨0, hn⟩
  let ray : ℝ → Fin n → ℝ := fun t i ↦ if i = i₀ then t else 0
  have hmem : ∀ (t : ℝ), 0 ≤ t → t ≤ 1 → ray t ∈ Set.Icc (0 : Fin n → ℝ) 1 := fun t ht0 ht1 ↦
    ⟨fun i ↦ by dsimp [ray]; split_ifs <;> linarith,
     fun i ↦ by dsimp [ray]; split_ifs <;> linarith⟩
  have hval : ∀ (t : ℝ), 0 ≤ t → t ≤ 1 →
      (∑ I : Finset (Fin n), ∑ J : Finset (Fin n),
        if Disjoint I J ∧ (I ∪ J).card ≤ 2 then
          subsetBasisFactor I J (ray t) * quadEval (P I J) (r I J) (w I J) (ray t)
        else 0) = t ^ 4 := fun t ht0 ht1 ↦ by
    simpa [ray, i₀] using hall (ray t) (hmem t ht0 ht1)
  have hdiff_term : ∀ I J : Finset (Fin n),
      let f : ℝ → ℝ := fun t ↦ if Disjoint I J ∧ (I ∪ J).card ≤ 2 then
        subsetBasisFactor I J (ray t) * quadEval (P I J) (r I J) (w I J) (ray t) else 0
      f 1 - 4 * f (3 / 4) + 6 * f (1 / 2) - 4 * f (1 / 4) + f 0 = 0 := by
    intro I J
    by_cases hcond : Disjoint I J ∧ (I ∪ J).card ≤ 2
    · obtain ⟨a₃, a₂, a₁, a₀, hc⟩ :=
        subsetBasisFactor_ray_is_cubic hn I J hcond.1 (P I J) (r I J) (w I J)
      dsimp only; simp only [hcond, and_self, ↓reduceIte]
      rw [hc 1, hc (3 / 4), hc (1 / 2), hc (1 / 4), hc 0]
      exact fourth_diff_cubic_eq_zero a₃ a₂ a₁ a₀
    · dsimp only; simp only [hcond, ↓reduceIte]; ring
  have hdiff_sum :
      let F : ℝ → ℝ := fun t ↦ ∑ I : Finset (Fin n), ∑ J : Finset (Fin n),
        if Disjoint I J ∧ (I ∪ J).card ≤ 2 then
          subsetBasisFactor I J (ray t) * quadEval (P I J) (r I J) (w I J) (ray t)
        else 0
      F 1 - 4 * F (3 / 4) + 6 * F (1 / 2) - 4 * F (1 / 4) + F 0 = 0 := by
    dsimp only
    simp only [sub_eq_add_neg, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_eq_zero fun I _ ↦ Finset.sum_eq_zero fun J _ ↦ ?_
    have hd := hdiff_term I J
    dsimp only at hd
    linarith
  have h0 := hval 0 (by norm_num) (by norm_num)
  have h1 := hval (1 / 4) (by norm_num) (by norm_num)
  have h2 := hval (1 / 2) (by norm_num) (by norm_num)
  have h3 := hval (3 / 4) (by norm_num) (by norm_num)
  have h4 := hval 1 (by norm_num) (by norm_num)
  dsimp only at hdiff_sum
  rw [h4, h3, h2, h1, h0] at hdiff_sum
  norm_num at hdiff_sum

/-! ### Erratum 3: Global vs. `[0, 1]^n` convexity in Theorem 8 (`\label{thm:arb_degree_first}`) -/

private lemma cubic_eval_fin_one (g : MvPolynomial (Fin 1) ℝ) (hg : g.totalDegree ≤ 3) :
    ∃ a₃ a₂ a₁ a₀ : ℝ, ∀ t : ℝ,
      MvPolynomial.eval (fun _ : Fin 1 ↦ t) g = a₃ * t ^ 3 + a₂ * t ^ 2 + a₁ * t + a₀ := by
  classical
  refine ⟨g.coeff (Finsupp.single 0 3), g.coeff (Finsupp.single 0 2),
    g.coeff (Finsupp.single 0 1), g.coeff 0, fun t ↦ ?_⟩
  rw [MvPolynomial.eval_eq']
  let S : Finset (Fin 1 →₀ ℕ) :=
    {0, Finsupp.single 0 1, Finsupp.single 0 2, Finsupp.single 0 3}
  have hsub : g.support ⊆ S := by
    intro m hm
    have hdeg : m 0 ≤ 3 := by
      have hle : m.degree ≤ 3 := (MvPolynomial.le_totalDegree hm).trans hg
      have h0 : m 0 ≤ m.degree := Finsupp.le_degree 0 m
      omega
    have hm_eq : m = Finsupp.single 0 (m 0) := by
      refine Finsupp.ext fun i ↦ ?_; fin_cases i; simp
    have hcases : m 0 = 0 ∨ m 0 = 1 ∨ m 0 = 2 ∨ m 0 = 3 := by omega
    rcases hcases with h0 | h1 | h2 | h3
    · rw [hm_eq, h0]; simp [S]
    · rw [hm_eq, h1]; simp [S]
    · rw [hm_eq, h2]; simp [S]
    · rw [hm_eq, h3]; simp [S]
  rw [Finset.sum_subset hsub fun m _ hmNot ↦ by simp [MvPolynomial.notMem_support_iff.mp hmNot]]
  have hne01 : (0 : Fin 1 →₀ ℕ) ≠ Finsupp.single 0 1 := by
    intro h; have := DFunLike.congr_fun h 0; simp at this
  have hne02 : (0 : Fin 1 →₀ ℕ) ≠ Finsupp.single 0 2 := by
    intro h; have := DFunLike.congr_fun h 0; simp at this
  have hne03 : (0 : Fin 1 →₀ ℕ) ≠ Finsupp.single 0 3 := by
    intro h; have := DFunLike.congr_fun h 0; simp at this
  have hne12 : (Finsupp.single (0 : Fin 1) 1) ≠ Finsupp.single 0 2 := by
    intro h; have := DFunLike.congr_fun h 0; simp at this
  have hne13 : (Finsupp.single (0 : Fin 1) 1) ≠ Finsupp.single 0 3 := by
    intro h; have := DFunLike.congr_fun h 0; simp at this
  have hne23 : (Finsupp.single (0 : Fin 1) 2) ≠ Finsupp.single 0 3 := by
    intro h; have := DFunLike.congr_fun h 0; simp at this
  dsimp [S]
  rw [Finset.sum_insert (by simp [hne01, hne02, hne03]),
    Finset.sum_insert (by simp [hne12, hne13]),
    Finset.sum_insert (by simp [hne23]), Finset.sum_singleton]
  simp only [Finsupp.zero_apply, pow_zero, Finset.prod_const_one, mul_one,
    Fin.prod_univ_one, Finsupp.single_eq_same, pow_one]
  ring

private lemma convex_cubic_coeff_three_eq_zero {a₃ a₂ a₁ a₀ : ℝ}
    (hconv : ConvexOn ℝ Set.univ (fun t : ℝ ↦ a₃ * t ^ 3 + a₂ * t ^ 2 + a₁ * t + a₀)) :
    a₃ = 0 := by
  have hmid : ∀ t : ℝ, 0 ≤ 3 * a₃ * t + a₂ := by
    intro t
    have hseg := hconv.2 (Set.mem_univ (t + 1)) (Set.mem_univ (t - 1))
      (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
    have hpt : (1 / 2 : ℝ) • (t + 1) + (1 / 2 : ℝ) • (t - 1) = t := by
      simp only [smul_eq_mul]; ring
    rw [hpt] at hseg
    simp only [smul_eq_mul] at hseg
    linarith [show (1 / 2 : ℝ) * (a₃ * (t + 1) ^ 3 + a₂ * (t + 1) ^ 2 + a₁ * (t + 1) + a₀) +
        (1 / 2 : ℝ) * (a₃ * (t - 1) ^ 3 + a₂ * (t - 1) ^ 2 + a₁ * (t - 1) + a₀) -
        (a₃ * t ^ 3 + a₂ * t ^ 2 + a₁ * t + a₀) = 3 * a₃ * t + a₂ by ring]
  by_contra hne
  have hbad := hmid (-(a₂ + 1) / (3 * a₃))
  have hcancel : 3 * a₃ * (-(a₂ + 1) / (3 * a₃)) + a₂ = -1 := by
    have h3 : 3 * a₃ ≠ 0 := mul_ne_zero (by norm_num) hne
    field_simp [h3]; ring
  linarith

/-- **Erratum 3 (`RPT_paper1.tex`, lines 780–786, `\label{thm:arb_degree_first}`)**:
Theorem 8 states that $p_{d-1}^i, q_{d-1}^i$ are convex polynomials of degree $d - 1$ without
restricting convexity to $[0, 1]^n$ (whereas the proof at line 793 restricts to
$\boldsymbol{x} \in [0, 1]^n$). On $n = 1$, $d = 4$, no degree-$\le 3$ polynomials $p_1, q_1$
convex on all of $\mathbb{R}^1$ satisfy $x_0 p_1(x) + (1 - x_0) q_1(x) = x_0^4$ on $\mathbb{R}^1$.
-/
theorem erratum_first_type_global_convexity_fails :
    ¬ ∃ (p₁ q₁ : Fin 1 → MvPolynomial (Fin 1) ℝ),
      (∀ i : Fin 1, (p₁ i).totalDegree ≤ 3) ∧
      (∀ i : Fin 1, (q₁ i).totalDegree ≤ 3) ∧
      (∀ i : Fin 1, ConvexOn ℝ Set.univ (fun x ↦ MvPolynomial.eval x (p₁ i))) ∧
      (∀ i : Fin 1, ConvexOn ℝ Set.univ (fun x ↦ MvPolynomial.eval x (q₁ i))) ∧
      ∀ x : Fin 1 → ℝ,
        (∑ i : Fin 1, x i * MvPolynomial.eval x (p₁ i)) +
          (∑ i : Fin 1, (1 - x i) * MvPolynomial.eval x (q₁ i)) =
          MvPolynomial.eval x ((MvPolynomial.X 0 : MvPolynomial (Fin 1) ℝ) ^ 4) := by
  rintro ⟨p₁, q₁, hpdeg, hqdeg, hpconv, hqconv, heq⟩
  obtain ⟨a₃, a₂, a₁, a₀, hp_eval⟩ := cubic_eval_fin_one (p₁ 0) (hpdeg 0)
  obtain ⟨b₃, b₂, b₁, b₀, hq_eval⟩ := cubic_eval_fin_one (q₁ 0) (hqdeg 0)
  have hp_univ : ConvexOn ℝ Set.univ (fun t : ℝ ↦ a₃ * t ^ 3 + a₂ * t ^ 2 + a₁ * t + a₀) := by
    refine ⟨convex_univ, fun t₁ _ t₂ _ u v hu hv huv ↦ ?_⟩
    have hseg := (hpconv 0).2 (Set.mem_univ (fun _ : Fin 1 ↦ t₁))
      (Set.mem_univ (fun _ : Fin 1 ↦ t₂)) hu hv huv
    have hpt : u • (fun _ : Fin 1 ↦ t₁) + v • (fun _ : Fin 1 ↦ t₂) =
        fun _ : Fin 1 ↦ u * t₁ + v * t₂ := by
      ext i; fin_cases i; simp [smul_eq_mul]
    rw [hpt] at hseg
    simpa only [hp_eval, smul_eq_mul] using hseg
  have hq_univ : ConvexOn ℝ Set.univ (fun t : ℝ ↦ b₃ * t ^ 3 + b₂ * t ^ 2 + b₁ * t + b₀) := by
    refine ⟨convex_univ, fun t₁ _ t₂ _ u v hu hv huv ↦ ?_⟩
    have hseg := (hqconv 0).2 (Set.mem_univ (fun _ : Fin 1 ↦ t₁))
      (Set.mem_univ (fun _ : Fin 1 ↦ t₂)) hu hv huv
    have hpt : u • (fun _ : Fin 1 ↦ t₁) + v • (fun _ : Fin 1 ↦ t₂) =
        fun _ : Fin 1 ↦ u * t₁ + v * t₂ := by
      ext i; fin_cases i; simp [smul_eq_mul]
    rw [hpt] at hseg
    simpa only [hq_eval, smul_eq_mul] using hseg
  have ha₃ : a₃ = 0 := convex_cubic_coeff_three_eq_zero hp_univ
  have hb₃ : b₃ = 0 := convex_cubic_coeff_three_eq_zero hq_univ
  have hpoly : ∀ t : ℝ,
      (a₂ - b₂) * t ^ 3 + (a₁ + b₂ - b₁) * t ^ 2 + (a₀ + b₁ - b₀) * t + b₀ = t ^ 4 := by
    intro t
    have ht := heq (fun _ : Fin 1 ↦ t)
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      hp_eval, hq_eval, ha₃, hb₃, map_pow, MvPolynomial.eval_X] at ht
    linarith [show t * (0 * t ^ 3 + a₂ * t ^ 2 + a₁ * t + a₀) +
        (1 - t) * (0 * t ^ 3 + b₂ * t ^ 2 + b₁ * t + b₀) =
        (a₂ - b₂) * t ^ 3 + (a₁ + b₂ - b₁) * t ^ 2 + (a₀ + b₁ - b₀) * t + b₀ by ring]
  have hd := fourth_diff_cubic_eq_zero (a₂ - b₂) (a₁ + b₂ - b₁) (a₀ + b₁ - b₀) b₀
  dsimp only at hd
  rw [hpoly 1, hpoly (3 / 4), hpoly (1 / 2), hpoly (1 / 4), hpoly 0] at hd
  norm_num at hd

/-! ### Non-vacuity witness on a non-degenerate interior bivariate ($n = 2$) RPT point -/

/-- **Intended-domain joint non-vacuity (`n = 2`, interior RPT point)**:
Verifies that all hypotheses of `reformulation_degree3` (`hbox`, `hSlater`, `hDualFeas`) hold
simultaneously on a concrete bivariate ($n = 2$, $m = 1$) instance at the interior point
$x = (1/2, 1/2)$ with rank-1 lifted matrix $U = x x^T$. -/
theorem nonvacuity_degree3_sdp_n2 :
    let x₀ : Fin 2 → ℝ := fun _ ↦ (1 / 2 : ℝ)
    let U₀ : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ (1 / 4 : ℝ)
    let Xbar : Set ((Fin 2 → ℝ) × (Fin 2 → Fin 2 → ℝ)) := {(x₀, U₀)}
    let M₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ (1 / 8 : ℝ)
    have hM₁ : M₁.IsSymm := by ext i j; simp [M₁]
    let A₀ : Matrix.SymmFrobenius (Fin 2) :=
      Matrix.SymmFrobenius.ofIsSymm (M₁ + 1) (hM₁.add Matrix.isSymm_one)
    let A : Fin 1 → Fin 2 → Matrix.SymmFrobenius (Fin 2) := fun _ _ ↦ A₀
    let B : Fin 1 → Fin 2 → Matrix.SymmFrobenius (Fin 2) := fun _ _ ↦ A₀
    let Xi : Fin 1 → Matrix.SymmFrobenius (Fin 2) := fun _ ↦
      Matrix.SymmFrobenius.ofIsSymm (Matrix.of (fun _ _ ↦ (1 / 4 : ℝ)) + 1)
        ((Matrix.IsSymm.ext fun _ _ ↦ rfl).add Matrix.isSymm_one)
    let c : Fin 1 → Fin 2 → Fin 2 → ℝ := fun _ i ↦ U₀ i
    let d : Fin 1 → Fin 2 → Fin 2 → ℝ := fun _ i ↦ x₀ - U₀ i
    let omega : Fin 1 → Fin 2 → ℝ := fun _ ↦ x₀
    let mu : Fin 1 → Fin 2 → ℝ := fun _ ↦ x₀
    let nu : Fin 1 → Fin 2 → ℝ := fun _ i ↦ 1 - x₀ i
    let gamma : Fin 1 → ℝ := fun _ ↦ 1
    let Z₀ : SlcParams3 2 :=
      { P := fun _ ↦ Matrix.SymmFrobenius.ofIsSymm 1 Matrix.isSymm_one,
        Q := fun _ ↦ Matrix.SymmFrobenius.ofIsSymm 1 Matrix.isSymm_one,
        r := 0, f := 0, w := 0, g := 0,
        P' := Matrix.SymmFrobenius.ofIsSymm 1 Matrix.isSymm_one,
        r' := 0, w' := 0 }
    let s : Fin 1 → ℝ := fun j ↦
      slcEqLhs3 (A j) (B j) (Xi j) (c j) (d j) (omega j) (mu j) (nu j) (gamma j) Z₀
    (∀ x U, (x, U) ∈ Xbar →
      ∀ i : Fin 2, 0 ≤ x i ∧ x i ≤ 1 ∧ (x i = 0 → U i = 0) ∧ (x i = 1 → U i = x)) ∧
    IsStrictValidSlc3 A B Xi c d omega mu nu gamma s Z₀ ∧
    ∃ Y R Y' lam, IsDualFeasible3 A B Xi c d omega mu nu gamma x₀ U₀ Y R Y' lam := by
  intro x₀ U₀ Xbar M₁ hM₁ A₀ A B Xi c d omega mu nu gamma Z₀ s
  let Y₀ : Matrix.SymmFrobenius (Fin 2) := Matrix.SymmFrobenius.ofIsSymm M₁ hM₁
  have hM₁_psd : M₁.PosSemidef := by
    have hvec : M₁ = Matrix.vecMulVec (fun _ : Fin 2 ↦ (1 / (2 * Real.sqrt 2)))
        (fun _ : Fin 2 ↦ (1 / (2 * Real.sqrt 2))) := by
      ext i j
      simp only [M₁, Matrix.of_apply, Matrix.vecMulVec_apply]
      have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      field_simp; linarith
    rw [hvec]; exact Matrix.posSemidef_vecMulVec_self_star _
  have hArr : (arrowBlock M₁ (U₀ 0) (x₀ 0)).PosSemidef := by
    rw [posSemidef_arrowBlock_iff hM₁ (by norm_num [x₀])]
    refine ⟨hM₁_psd, fun h0 ↦ by norm_num [x₀] at h0, fun _ ↦ ?_⟩
    have heq : M₁ - (x₀ 0)⁻¹ • Matrix.vecMulVec (U₀ 0) (U₀ 0) = 0 := by
      ext i j; simp [M₁, U₀, x₀, Matrix.vecMulVec_apply]; norm_num
    rw [heq]; exact Matrix.PosSemidef.zero
  have hArrTop : (arrowBlock (Matrix.of (fun _ _ ↦ (1 / 4 : ℝ))) x₀ 1).PosSemidef := by
    rw [posSemidef_arrowBlock_iff (Matrix.IsSymm.ext fun _ _ ↦ rfl) zero_le_one]
    refine ⟨?_, fun h0 ↦ absurd h0 one_ne_zero, fun _ ↦ ?_⟩
    · have hvec : Matrix.of (fun _ _ : Fin 2 ↦ (1 / 4 : ℝ)) =
          Matrix.vecMulVec x₀ x₀ := by ext i j; simp [x₀, Matrix.vecMulVec_apply]; norm_num
      rw [hvec]; exact Matrix.posSemidef_vecMulVec_self_star _
    · have heq : Matrix.of (fun _ _ : Fin 2 ↦ (1 / 4 : ℝ)) -
          (1 : ℝ)⁻¹ • Matrix.vecMulVec x₀ x₀ = 0 := by
        ext i j; simp [x₀, Matrix.vecMulVec_apply]; norm_num
      rw [heq]; exact Matrix.PosSemidef.zero
  refine ⟨?_, ?_, fun _ ↦ Y₀, fun _ ↦ Y₀,
    Matrix.SymmFrobenius.ofIsSymm (Matrix.of fun _ _ ↦ (1 / 4 : ℝ))
      (Matrix.IsSymm.ext fun _ _ ↦ rfl), fun _ ↦ (-1 : ℝ), ?_⟩
  · rintro x U hx i
    rcases Set.mem_singleton_iff.mp hx with ⟨rfl, rfl⟩
    refine ⟨by norm_num [x₀], by norm_num [x₀], fun h0 ↦ ?_, fun h1 ↦ ?_⟩
    · norm_num [x₀] at h0
    · norm_num [x₀] at h1
  · rw [IsStrictValidSlc3_def]
    refine ⟨fun _ ↦ rfl, fun _ ↦ ?_, fun _ ↦ ?_, ?_⟩
    · simp only [Z₀, Matrix.SymmFrobenius.toMatrix_ofIsSymm]; exact Matrix.PosDef.one
    · simp only [Z₀, Matrix.SymmFrobenius.toMatrix_ofIsSymm]; exact Matrix.PosDef.one
    · simp only [Z₀, Matrix.SymmFrobenius.toMatrix_ofIsSymm]; exact Matrix.PosDef.one
  · rw [IsDualFeasible3_def]
    refine ⟨fun i ↦ ?_, fun i ↦ ?_, ?_, fun i ↦ ?_, fun i ↦ ?_, ?_, fun i ↦ ?_, fun i ↦ ?_, ?_,
      fun i ↦ ?_, fun i ↦ ?_, ?_⟩
    · have h1 : (-(Y₀ + ∑ j : Fin 1, (-1 : ℝ) • A j i)).toMatrix = 1 := by
        ext a b
        simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, A, Y₀, A₀,
          map_neg, map_add, map_smul, Matrix.SymmFrobenius.toMatrix_ofIsSymm,
          Matrix.neg_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        ring
      rw [h1]; exact Matrix.PosSemidef.one
    · have h1 : (-(Y₀ + ∑ j : Fin 1, (-1 : ℝ) • B j i)).toMatrix = 1 := by
        ext a b
        simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, B, Y₀, A₀,
          map_neg, map_add, map_smul, Matrix.SymmFrobenius.toMatrix_ofIsSymm,
          Matrix.neg_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        ring
      rw [h1]; exact Matrix.PosSemidef.one
    · have h1 : (-(Matrix.SymmFrobenius.ofIsSymm (Matrix.of fun _ _ : Fin 2 ↦ (1 / 4 : ℝ))
          (Matrix.IsSymm.ext fun _ _ ↦ rfl) + ∑ j : Fin 1, (-1 : ℝ) • Xi j)).toMatrix = 1 := by
        ext a b
        simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Xi,
          map_neg, map_add, map_smul, Matrix.SymmFrobenius.toMatrix_ofIsSymm,
          Matrix.neg_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        ring
      rw [h1]; exact Matrix.PosSemidef.one
    · simp [c]
    · simp [d]
    · simp [omega]
    · simp [mu]
    · simp [nu]
    · simp [gamma]
    · fin_cases i <;> exact hArr
    · fin_cases i
      · have hU : x₀ - U₀ 0 = U₀ 0 := by ext k; fin_cases k <;> simp [x₀, U₀] <;> norm_num
        have hx1 : 1 - x₀ 0 = x₀ 0 := by simp [x₀]; norm_num
        simpa [Y₀, Matrix.SymmFrobenius.toMatrix_ofIsSymm, hU, hx1] using hArr
      · have hU : x₀ - U₀ 1 = U₀ 0 := by ext k; fin_cases k <;> simp [x₀, U₀] <;> norm_num
        have hx1 : 1 - x₀ 1 = x₀ 0 := by simp [x₀]; norm_num
        simpa [Y₀, Matrix.SymmFrobenius.toMatrix_ofIsSymm, hU, hx1] using hArr
    · simpa [Matrix.SymmFrobenius.toMatrix_ofIsSymm] using hArrTop

end Papers.arxiv_2507_02120
