module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Berg, Ryszard Szwarc,
   "Indeterminate Jacobi operators II", arXiv:2510.04690, https://arxiv.org/abs/2510.04690v2, DOI:
   https://doi.org/10.1007/s43036-026-00537-2. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_04690.EntireFunctions
public import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# The Two- and One-Variable Nevanlinna Entire Functions

This module formalizes the two-variable and one-variable Nevanlinna entire functions from Section 1
of `arXiv:2510.04690` (`besz10.tex:138-158, 227, 378-391`):

1. Two-variable Nevanlinna functions `nevA`, `nevB`, `nevC`, `nevD` (`eq:A`–`eq:D`), convergence
   from the finite-rank approximants `nevAn`–`nevDn`, joint continuity on $\mathbb{C} \times
   \mathbb{C}$, holomorphicity (`Differentiable`, `AnalyticOnNhd`), swap and conjugation symmetries,
   determinant identity `eq:2vardet`, and three-parameter composition identities.
2. One-variable Nevanlinna functions `nevA1`, `nevB1`, `nevC1`, `nevD1` (`eq:A-D`), determinant
   identity `eq:det`, reduction formulas for $A(u,v)$–$D(u,v)$, and derivative Wronskians
   $B'(x) D(x) - D'(x) B(x) = \|\mathfrak{p}_x\|^2 > 0$ and
   $A'(x) C(x) - C'(x) A(x) = \|\mathfrak{q}_x\|^2 > 0$.

## Main declarations

* `Papers.arxiv_2510_04690.nevA`, `Papers.arxiv_2510_04690.nevB`,
  `Papers.arxiv_2510_04690.nevC`, `Papers.arxiv_2510_04690.nevD`: `eq:A`–`eq:D`.
* `Papers.arxiv_2510_04690.nevA1`, `Papers.arxiv_2510_04690.nevB1`,
  `Papers.arxiv_2510_04690.nevC1`, `Papers.arxiv_2510_04690.nevD1`: `eq:A-D`.
* `Papers.arxiv_2510_04690.nevA_mul_nevD_sub_nevB_mul_nevC` (`eq:2vardet`),
  `Papers.arxiv_2510_04690.nevA1_mul_nevD1_sub_nevB1_mul_nevC1` (`eq:det`).
* `Papers.arxiv_2510_04690.inner_vecP_vecP_of_real_ne`,
  `Papers.arxiv_2510_04690.deriv_nevB1_mul_nevD1_sub`.

## Source correspondence

Corresponds to `besz10.tex` (`arXiv:2510.04690`):
* Section 1 (`besz10.tex:138-158, 227`): `nevA`–`nevD`, `nevA1`–`nevD1`, `eq:2vardet`, `eq:det`.
* Section 3 (`besz10.tex:378-391`): `nevB_eq_nevB1_mul_nevC1_sub`, `nevD_eq_nevB1_mul_nevD1_sub`.

## Formalization Notes

None in this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2510_04690

open MeasureTheory Polynomial JacobiOperator Filter
open scoped ENNReal InnerProductSpace LinearPMap Topology

local notation "ℓ²" => lp (fun _ : ℕ ↦ ℂ) 2

/-! ### Two-Variable Nevanlinna Functions (`eq:A`–`eq:D`) -/

/-- Nevanlinna entire function $A(u, v) = (u - v) \sum_{k=0}^\infty q_k(u) q_k(v)$
(`eq:A`, `besz10.tex:140`). -/
def nevA (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b) (u v : ℂ) : ℂ :=
  (u - v) * ⟪conjVec (vecQ a b ha hind u), vecQ a b ha hind v⟫_ℂ

/-- Nevanlinna entire function $B(u, v) = -1 + (u - v) \sum_{k=0}^\infty p_k(u) q_k(v)$
(`eq:B`, `besz10.tex:141`). -/
def nevB (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b) (u v : ℂ) : ℂ :=
  -1 + (u - v) * ⟪conjVec (vecP a b ha hind u), vecQ a b ha hind v⟫_ℂ

/-- Nevanlinna entire function $C(u, v) = 1 + (u - v) \sum_{k=0}^\infty q_k(u) p_k(v)$
(`eq:C`, `besz10.tex:142`). -/
def nevC (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b) (u v : ℂ) : ℂ :=
  1 + (u - v) * ⟪conjVec (vecQ a b ha hind u), vecP a b ha hind v⟫_ℂ

/-- Nevanlinna entire function $D(u, v) = (u - v) \sum_{k=0}^\infty p_k(u) p_k(v)$
(`eq:D`, `besz10.tex:143`). -/
def nevD (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b) (u v : ℂ) : ℂ :=
  (u - v) * ⟪conjVec (vecP a b ha hind u), vecP a b ha hind v⟫_ℂ

lemma nevA_def (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b) (u v : ℂ) :
    nevA a b ha hind u v =
      (u - v) * ⟪conjVec (vecQ a b ha hind u), vecQ a b ha hind v⟫_ℂ := by rfl

lemma nevB_def (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b) (u v : ℂ) :
    nevB a b ha hind u v =
      -1 + (u - v) * ⟪conjVec (vecP a b ha hind u), vecQ a b ha hind v⟫_ℂ := by rfl

lemma nevC_def (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b) (u v : ℂ) :
    nevC a b ha hind u v =
      1 + (u - v) * ⟪conjVec (vecQ a b ha hind u), vecP a b ha hind v⟫_ℂ := by rfl

lemma nevD_def (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b) (u v : ℂ) :
    nevD a b ha hind u v =
      (u - v) * ⟪conjVec (vecP a b ha hind u), vecP a b ha hind v⟫_ℂ := by rfl

lemma nevA_eq_tsum (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b) (u v : ℂ) :
    nevA a b ha hind u v =
      (u - v) * ∑' k : ℕ, aeval u (secondKindPoly a b k) * aeval v (secondKindPoly a b k) := by
  rw [nevA_def, inner_conjVec_left]
  simp only [vecQ_apply]

lemma nevB_eq_tsum (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b) (u v : ℂ) :
    nevB a b ha hind u v =
      -1 + (u - v) * ∑' k : ℕ, aeval u (orthoPoly a b k) * aeval v (secondKindPoly a b k) := by
  rw [nevB_def, inner_conjVec_left]
  simp only [vecP_apply, vecQ_apply]

lemma nevC_eq_tsum (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b) (u v : ℂ) :
    nevC a b ha hind u v =
      1 + (u - v) * ∑' k : ℕ, aeval u (secondKindPoly a b k) * aeval v (orthoPoly a b k) := by
  rw [nevC_def, inner_conjVec_left]
  simp only [vecQ_apply, vecP_apply]

lemma nevD_eq_tsum (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b) (u v : ℂ) :
    nevD a b ha hind u v =
      (u - v) * ∑' k : ℕ, aeval u (orthoPoly a b k) * aeval v (orthoPoly a b k) := by
  rw [nevD_def, inner_conjVec_left]
  simp only [vecP_apply]

lemma tendsto_nevAn (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b) (u v : ℂ) :
    Tendsto (fun n : ℕ ↦ nevAn a b n u v) atTop (𝓝 (nevA a b ha hind u v)) := by
  have hsum : Summable (fun k : ℕ ↦
      aeval u (secondKindPoly a b k) * aeval v (secondKindPoly a b k)) :=
    summable_mul_of_memℓp (memℓp_secondKindPoly_of_isIndeterminate ha hind u)
      (memℓp_secondKindPoly_of_isIndeterminate ha hind v)
  have hlim : Tendsto (fun n : ℕ ↦ (u - v) * ∑ k ∈ Finset.range (n + 1),
        aeval u (secondKindPoly a b k) * aeval v (secondKindPoly a b k)) atTop
      (𝓝 ((u - v) * ∑' k : ℕ,
        aeval u (secondKindPoly a b k) * aeval v (secondKindPoly a b k))) :=
    tendsto_const_nhds.mul (hsum.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1))
  rw [nevA_eq_tsum]
  simpa only [nevAn_def] using hlim

lemma tendsto_nevBn (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b) (u v : ℂ) :
    Tendsto (fun n : ℕ ↦ nevBn a b n u v) atTop (𝓝 (nevB a b ha hind u v)) := by
  have hsum : Summable (fun k : ℕ ↦
      aeval u (orthoPoly a b k) * aeval v (secondKindPoly a b k)) :=
    summable_mul_of_memℓp (memℓp_orthoPoly_of_isIndeterminate ha hind u)
      (memℓp_secondKindPoly_of_isIndeterminate ha hind v)
  have hlim : Tendsto (fun n : ℕ ↦ -1 + (u - v) * ∑ k ∈ Finset.range (n + 1),
        aeval u (orthoPoly a b k) * aeval v (secondKindPoly a b k)) atTop
      (𝓝 (-1 + (u - v) * ∑' k : ℕ,
        aeval u (orthoPoly a b k) * aeval v (secondKindPoly a b k))) :=
    tendsto_const_nhds.add
      (tendsto_const_nhds.mul (hsum.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)))
  rw [nevB_eq_tsum]
  simpa only [nevBn_def] using hlim

lemma tendsto_nevCn (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b) (u v : ℂ) :
    Tendsto (fun n : ℕ ↦ nevCn a b n u v) atTop (𝓝 (nevC a b ha hind u v)) := by
  have hsum : Summable (fun k : ℕ ↦
      aeval u (secondKindPoly a b k) * aeval v (orthoPoly a b k)) :=
    summable_mul_of_memℓp (memℓp_secondKindPoly_of_isIndeterminate ha hind u)
      (memℓp_orthoPoly_of_isIndeterminate ha hind v)
  have hlim : Tendsto (fun n : ℕ ↦ 1 + (u - v) * ∑ k ∈ Finset.range (n + 1),
        aeval u (secondKindPoly a b k) * aeval v (orthoPoly a b k)) atTop
      (𝓝 (1 + (u - v) * ∑' k : ℕ,
        aeval u (secondKindPoly a b k) * aeval v (orthoPoly a b k))) :=
    tendsto_const_nhds.add
      (tendsto_const_nhds.mul (hsum.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)))
  rw [nevC_eq_tsum]
  simpa only [nevCn_def] using hlim

lemma tendsto_nevDn (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b) (u v : ℂ) :
    Tendsto (fun n : ℕ ↦ nevDn a b n u v) atTop (𝓝 (nevD a b ha hind u v)) := by
  have hsum : Summable (fun k : ℕ ↦
      aeval u (orthoPoly a b k) * aeval v (orthoPoly a b k)) :=
    summable_mul_of_memℓp (memℓp_orthoPoly_of_isIndeterminate ha hind u)
      (memℓp_orthoPoly_of_isIndeterminate ha hind v)
  have hlim : Tendsto (fun n : ℕ ↦ (u - v) * ∑ k ∈ Finset.range (n + 1),
        aeval u (orthoPoly a b k) * aeval v (orthoPoly a b k)) atTop
      (𝓝 ((u - v) * ∑' k : ℕ,
        aeval u (orthoPoly a b k) * aeval v (orthoPoly a b k))) :=
    tendsto_const_nhds.mul (hsum.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1))
  rw [nevD_eq_tsum]
  simpa only [nevDn_def] using hlim

theorem continuous_nevA (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b) :
    Continuous (fun p : ℂ × ℂ ↦ nevA a b ha hind p.1 p.2) := by
  have heq : (fun p : ℂ × ℂ ↦ nevA a b ha hind p.1 p.2) = fun p : ℂ × ℂ ↦
      (p.1 - p.2) * ⟪conjVec (vecQ a b ha hind p.1), vecQ a b ha hind p.2⟫_ℂ :=
    funext fun p ↦ nevA_def a b ha hind p.1 p.2
  rw [heq]
  exact (continuous_fst.sub continuous_snd).mul
    ((continuous_conjVec.comp ((continuous_vecQ ha hind).comp continuous_fst)).inner
      ((continuous_vecQ ha hind).comp continuous_snd))

theorem continuous_nevB (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b) :
    Continuous (fun p : ℂ × ℂ ↦ nevB a b ha hind p.1 p.2) := by
  have heq : (fun p : ℂ × ℂ ↦ nevB a b ha hind p.1 p.2) = fun p : ℂ × ℂ ↦
      -1 + (p.1 - p.2) * ⟪conjVec (vecP a b ha hind p.1), vecQ a b ha hind p.2⟫_ℂ :=
    funext fun p ↦ nevB_def a b ha hind p.1 p.2
  rw [heq]
  exact continuous_const.add ((continuous_fst.sub continuous_snd).mul
    ((continuous_conjVec.comp ((continuous_vecP ha hind).comp continuous_fst)).inner
      ((continuous_vecQ ha hind).comp continuous_snd)))

theorem continuous_nevC (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b) :
    Continuous (fun p : ℂ × ℂ ↦ nevC a b ha hind p.1 p.2) := by
  have heq : (fun p : ℂ × ℂ ↦ nevC a b ha hind p.1 p.2) = fun p : ℂ × ℂ ↦
      1 + (p.1 - p.2) * ⟪conjVec (vecQ a b ha hind p.1), vecP a b ha hind p.2⟫_ℂ :=
    funext fun p ↦ nevC_def a b ha hind p.1 p.2
  rw [heq]
  exact continuous_const.add ((continuous_fst.sub continuous_snd).mul
    ((continuous_conjVec.comp ((continuous_vecQ ha hind).comp continuous_fst)).inner
      ((continuous_vecP ha hind).comp continuous_snd)))

theorem continuous_nevD (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b) :
    Continuous (fun p : ℂ × ℂ ↦ nevD a b ha hind p.1 p.2) := by
  have heq : (fun p : ℂ × ℂ ↦ nevD a b ha hind p.1 p.2) = fun p : ℂ × ℂ ↦
      (p.1 - p.2) * ⟪conjVec (vecP a b ha hind p.1), vecP a b ha hind p.2⟫_ℂ :=
    funext fun p ↦ nevD_def a b ha hind p.1 p.2
  rw [heq]
  exact (continuous_fst.sub continuous_snd).mul
    ((continuous_conjVec.comp ((continuous_vecP ha hind).comp continuous_fst)).inner
      ((continuous_vecP ha hind).comp continuous_snd))

theorem differentiable_nevA_snd (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b)
    (u : ℂ) : Differentiable ℂ (fun v : ℂ ↦ nevA a b ha hind u v) := by
  have heq : (fun v : ℂ ↦ nevA a b ha hind u v) = fun v : ℂ ↦
      (u - v) * entireG a b ha hind (vecQ a b ha hind u) v := by
    ext v; rw [nevA_def, entireG_def]
  rw [heq]
  exact (differentiable_const u |>.sub differentiable_id).mul (differentiable_entireG a b ha hind _)

theorem differentiable_nevB_snd (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b)
    (u : ℂ) : Differentiable ℂ (fun v : ℂ ↦ nevB a b ha hind u v) := by
  have heq : (fun v : ℂ ↦ nevB a b ha hind u v) = fun v : ℂ ↦
      -1 + (u - v) * entireG a b ha hind (vecP a b ha hind u) v := by
    ext v; rw [nevB_def, entireG_def]
  rw [heq]
  exact (differentiable_const (-1)).add
    ((differentiable_const u |>.sub differentiable_id).mul (differentiable_entireG a b ha hind _))

theorem differentiable_nevC_snd (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b)
    (u : ℂ) : Differentiable ℂ (fun v : ℂ ↦ nevC a b ha hind u v) := by
  have heq : (fun v : ℂ ↦ nevC a b ha hind u v) = fun v : ℂ ↦
      1 + (u - v) * entireF a b ha hind (vecQ a b ha hind u) v := by
    ext v; rw [nevC_def, entireF_def]
  rw [heq]
  exact (differentiable_const 1).add
    ((differentiable_const u |>.sub differentiable_id).mul (differentiable_entireF a b ha hind _))

theorem differentiable_nevD_snd (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b)
    (u : ℂ) : Differentiable ℂ (fun v : ℂ ↦ nevD a b ha hind u v) := by
  have heq : (fun v : ℂ ↦ nevD a b ha hind u v) = fun v : ℂ ↦
      (u - v) * entireF a b ha hind (vecP a b ha hind u) v := by
    ext v; rw [nevD_def, entireF_def]
  rw [heq]
  exact (differentiable_const u |>.sub differentiable_id).mul (differentiable_entireF a b ha hind _)

@[simp] lemma nevA_self (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b) (u : ℂ) :
    nevA a b ha hind u u = 0 := by simp [nevA_def]

@[simp] lemma nevB_self (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b) (u : ℂ) :
    nevB a b ha hind u u = -1 := by simp [nevB_def]

@[simp] lemma nevC_self (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b) (u : ℂ) :
    nevC a b ha hind u u = 1 := by simp [nevC_def]

@[simp] lemma nevD_self (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b) (u : ℂ) :
    nevD a b ha hind u u = 0 := by simp [nevD_def]

theorem nevA_swap (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b) (u v : ℂ) :
    nevA a b ha hind v u = -nevA a b ha hind u v :=
  tendsto_nhds_unique (tendsto_nevAn a b ha hind v u)
    (((tendsto_nevAn a b ha hind u v).neg).congr fun n ↦ (nevAn_swap a b n u v).symm)

theorem nevD_swap (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b) (u v : ℂ) :
    nevD a b ha hind v u = -nevD a b ha hind u v :=
  tendsto_nhds_unique (tendsto_nevDn a b ha hind v u)
    (((tendsto_nevDn a b ha hind u v).neg).congr fun n ↦ (nevDn_swap a b n u v).symm)

theorem nevB_swap (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b) (u v : ℂ) :
    nevB a b ha hind v u = -nevC a b ha hind u v :=
  tendsto_nhds_unique (tendsto_nevBn a b ha hind v u)
    (((tendsto_nevCn a b ha hind u v).neg).congr fun n ↦ (nevBn_swap a b n u v).symm)

theorem nevC_swap (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b) (u v : ℂ) :
    nevC a b ha hind v u = -nevB a b ha hind u v :=
  tendsto_nhds_unique (tendsto_nevCn a b ha hind v u)
    (((tendsto_nevBn a b ha hind u v).neg).congr fun n ↦ (nevCn_swap a b n u v).symm)

theorem differentiable_nevA_fst (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b)
    (v : ℂ) : Differentiable ℂ (fun u : ℂ ↦ nevA a b ha hind u v) := by
  have heq : (fun u : ℂ ↦ nevA a b ha hind u v) = fun u : ℂ ↦ -nevA a b ha hind v u := by
    ext u; rw [nevA_swap]
  rw [heq]
  exact (differentiable_nevA_snd a b ha hind v).neg

theorem differentiable_nevB_fst (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b)
    (v : ℂ) : Differentiable ℂ (fun u : ℂ ↦ nevB a b ha hind u v) := by
  have heq : (fun u : ℂ ↦ nevB a b ha hind u v) = fun u : ℂ ↦ -nevC a b ha hind v u := by
    ext u; rw [nevC_swap, neg_neg]
  rw [heq]
  exact (differentiable_nevC_snd a b ha hind v).neg

theorem differentiable_nevC_fst (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b)
    (v : ℂ) : Differentiable ℂ (fun u : ℂ ↦ nevC a b ha hind u v) := by
  have heq : (fun u : ℂ ↦ nevC a b ha hind u v) = fun u : ℂ ↦ -nevB a b ha hind v u := by
    ext u; rw [nevB_swap, neg_neg]
  rw [heq]
  exact (differentiable_nevB_snd a b ha hind v).neg

theorem differentiable_nevD_fst (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b)
    (v : ℂ) : Differentiable ℂ (fun u : ℂ ↦ nevD a b ha hind u v) := by
  have heq : (fun u : ℂ ↦ nevD a b ha hind u v) = fun u : ℂ ↦ -nevD a b ha hind v u := by
    ext u; rw [nevD_swap]
  rw [heq]
  exact (differentiable_nevD_snd a b ha hind v).neg

theorem analyticOnNhd_nevA_fst (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b)
    (v : ℂ) : AnalyticOnNhd ℂ (fun u : ℂ ↦ nevA a b ha hind u v) Set.univ :=
  Complex.analyticOnNhd_univ_iff_differentiable.mpr (differentiable_nevA_fst a b ha hind v)

theorem analyticOnNhd_nevB_fst (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b)
    (v : ℂ) : AnalyticOnNhd ℂ (fun u : ℂ ↦ nevB a b ha hind u v) Set.univ :=
  Complex.analyticOnNhd_univ_iff_differentiable.mpr (differentiable_nevB_fst a b ha hind v)

theorem analyticOnNhd_nevC_fst (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b)
    (v : ℂ) : AnalyticOnNhd ℂ (fun u : ℂ ↦ nevC a b ha hind u v) Set.univ :=
  Complex.analyticOnNhd_univ_iff_differentiable.mpr (differentiable_nevC_fst a b ha hind v)

theorem analyticOnNhd_nevD_fst (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b)
    (v : ℂ) : AnalyticOnNhd ℂ (fun u : ℂ ↦ nevD a b ha hind u v) Set.univ :=
  Complex.analyticOnNhd_univ_iff_differentiable.mpr (differentiable_nevD_fst a b ha hind v)

theorem nevA_conj (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b) (u v : ℂ) :
    nevA a b ha hind (star u) (star v) = star (nevA a b ha hind u v) :=
  tendsto_nhds_unique (tendsto_nevAn a b ha hind (star u) (star v))
    ((continuous_star.tendsto _).comp (tendsto_nevAn a b ha hind u v) |>.congr fun n ↦
      (nevAn_conj a b n u v).symm)

theorem nevB_conj (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b) (u v : ℂ) :
    nevB a b ha hind (star u) (star v) = star (nevB a b ha hind u v) :=
  tendsto_nhds_unique (tendsto_nevBn a b ha hind (star u) (star v))
    ((continuous_star.tendsto _).comp (tendsto_nevBn a b ha hind u v) |>.congr fun n ↦
      (nevBn_conj a b n u v).symm)

theorem nevC_conj (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b) (u v : ℂ) :
    nevC a b ha hind (star u) (star v) = star (nevC a b ha hind u v) :=
  tendsto_nhds_unique (tendsto_nevCn a b ha hind (star u) (star v))
    ((continuous_star.tendsto _).comp (tendsto_nevCn a b ha hind u v) |>.congr fun n ↦
      (nevCn_conj a b n u v).symm)

theorem nevD_conj (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b) (u v : ℂ) :
    nevD a b ha hind (star u) (star v) = star (nevD a b ha hind u v) :=
  tendsto_nhds_unique (tendsto_nevDn a b ha hind (star u) (star v))
    ((continuous_star.tendsto _).comp (tendsto_nevDn a b ha hind u v) |>.congr fun n ↦
      (nevDn_conj a b n u v).symm)

lemma nevA_real_im (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b) (u v : ℝ) :
    (nevA a b ha hind (u : ℂ) (v : ℂ)).im = 0 := by
  have h := nevA_conj a b ha hind (u : ℂ) (v : ℂ)
  rw [Complex.star_def, Complex.conj_ofReal, Complex.conj_ofReal] at h
  exact Complex.conj_eq_iff_im.mp h.symm

lemma nevB_real_im (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b) (u v : ℝ) :
    (nevB a b ha hind (u : ℂ) (v : ℂ)).im = 0 := by
  have h := nevB_conj a b ha hind (u : ℂ) (v : ℂ)
  rw [Complex.star_def, Complex.conj_ofReal, Complex.conj_ofReal] at h
  exact Complex.conj_eq_iff_im.mp h.symm

lemma nevC_real_im (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b) (u v : ℝ) :
    (nevC a b ha hind (u : ℂ) (v : ℂ)).im = 0 := by
  have h := nevC_conj a b ha hind (u : ℂ) (v : ℂ)
  rw [Complex.star_def, Complex.conj_ofReal, Complex.conj_ofReal] at h
  exact Complex.conj_eq_iff_im.mp h.symm

lemma nevD_real_im (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b) (u v : ℝ) :
    (nevD a b ha hind (u : ℂ) (v : ℂ)).im = 0 := by
  have h := nevD_conj a b ha hind (u : ℂ) (v : ℂ)
  rw [Complex.star_def, Complex.conj_ofReal, Complex.conj_ofReal] at h
  exact Complex.conj_eq_iff_im.mp h.symm

/-- **Fundamental two-variable determinant identity** `eq:2vardet` (`besz10.tex:146-148`):
$A(u, v) D(u, v) - B(u, v) C(u, v) = 1$. -/
theorem nevA_mul_nevD_sub_nevB_mul_nevC (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n)
    (hind : IsIndeterminate a b) (u v : ℂ) :
    nevA a b ha hind u v * nevD a b ha hind u v -
      nevB a b ha hind u v * nevC a b ha hind u v = 1 := by
  have ht := ((tendsto_nevAn a b ha hind u v).mul (tendsto_nevDn a b ha hind u v)).sub
    ((tendsto_nevBn a b ha hind u v).mul (tendsto_nevCn a b ha hind u v))
  refine tendsto_nhds_unique ht ?_
  have hc : (fun n ↦ nevAn a b n u v * nevDn a b n u v - nevBn a b n u v * nevCn a b n u v) =
      fun _ ↦ (1 : ℂ) :=
    funext fun n ↦ nevAn_mul_nevDn_sub_nevBn_mul_nevCn b (fun k ↦ (ha k).ne') n u v
  rw [hc]
  exact tendsto_const_nhds

theorem nevA_comp (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b)
    (u₁ v₀ u₂ : ℂ) :
    nevA a b ha hind u₁ u₂ =
      nevC a b ha hind u₁ v₀ * nevA a b ha hind v₀ u₂ -
        nevA a b ha hind u₁ v₀ * nevB a b ha hind v₀ u₂ := by
  have ht := ((tendsto_nevCn a b ha hind u₁ v₀).mul (tendsto_nevAn a b ha hind v₀ u₂)).sub
    ((tendsto_nevAn a b ha hind u₁ v₀).mul (tendsto_nevBn a b ha hind v₀ u₂))
  refine tendsto_nhds_unique (tendsto_nevAn a b ha hind u₁ u₂) (ht.congr fun n ↦ ?_)
  exact (nevAn_comp b (fun k ↦ (ha k).ne') n u₁ v₀ u₂).symm

theorem nevB_comp (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b)
    (u₁ v₀ u₂ : ℂ) :
    nevB a b ha hind u₁ u₂ =
      nevD a b ha hind u₁ v₀ * nevA a b ha hind v₀ u₂ -
        nevB a b ha hind u₁ v₀ * nevB a b ha hind v₀ u₂ := by
  have ht := ((tendsto_nevDn a b ha hind u₁ v₀).mul (tendsto_nevAn a b ha hind v₀ u₂)).sub
    ((tendsto_nevBn a b ha hind u₁ v₀).mul (tendsto_nevBn a b ha hind v₀ u₂))
  refine tendsto_nhds_unique (tendsto_nevBn a b ha hind u₁ u₂) (ht.congr fun n ↦ ?_)
  exact (nevBn_comp b (fun k ↦ (ha k).ne') n u₁ v₀ u₂).symm

theorem nevC_comp (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b)
    (u₁ v₀ u₂ : ℂ) :
    nevC a b ha hind u₁ u₂ =
      nevC a b ha hind u₁ v₀ * nevC a b ha hind v₀ u₂ -
        nevA a b ha hind u₁ v₀ * nevD a b ha hind v₀ u₂ := by
  have ht := ((tendsto_nevCn a b ha hind u₁ v₀).mul (tendsto_nevCn a b ha hind v₀ u₂)).sub
    ((tendsto_nevAn a b ha hind u₁ v₀).mul (tendsto_nevDn a b ha hind v₀ u₂))
  refine tendsto_nhds_unique (tendsto_nevCn a b ha hind u₁ u₂) (ht.congr fun n ↦ ?_)
  exact (nevCn_comp b (fun k ↦ (ha k).ne') n u₁ v₀ u₂).symm

theorem nevD_comp (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b)
    (u₁ v₀ u₂ : ℂ) :
    nevD a b ha hind u₁ u₂ =
      nevD a b ha hind u₁ v₀ * nevC a b ha hind v₀ u₂ -
        nevB a b ha hind u₁ v₀ * nevD a b ha hind v₀ u₂ := by
  have ht := ((tendsto_nevDn a b ha hind u₁ v₀).mul (tendsto_nevCn a b ha hind v₀ u₂)).sub
    ((tendsto_nevBn a b ha hind u₁ v₀).mul (tendsto_nevDn a b ha hind v₀ u₂))
  refine tendsto_nhds_unique (tendsto_nevDn a b ha hind u₁ u₂) (ht.congr fun n ↦ ?_)
  exact (nevDn_comp b (fun k ↦ (ha k).ne') n u₁ v₀ u₂).symm

/-! ### One-Variable Nevanlinna Functions (`eq:A-D`, `eq:det`) and Identities -/

/-- One-variable Nevanlinna function $A(u) = A(u, 0)$ (`eq:A-D`, `besz10.tex:152`). -/
def nevA1 (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b) (u : ℂ) : ℂ :=
  nevA a b ha hind u 0

/-- One-variable Nevanlinna function $B(u) = B(u, 0)$ (`eq:A-D`, `besz10.tex:152`). -/
def nevB1 (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b) (u : ℂ) : ℂ :=
  nevB a b ha hind u 0

/-- One-variable Nevanlinna function $C(u) = C(u, 0)$ (`eq:A-D`, `besz10.tex:152`). -/
def nevC1 (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b) (u : ℂ) : ℂ :=
  nevC a b ha hind u 0

/-- One-variable Nevanlinna function $D(u) = D(u, 0)$ (`eq:A-D`, `besz10.tex:152`). -/
def nevD1 (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b) (u : ℂ) : ℂ :=
  nevD a b ha hind u 0

lemma nevA1_def (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b) (u : ℂ) :
    nevA1 a b ha hind u = nevA a b ha hind u 0 := by rfl

lemma nevB1_def (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b) (u : ℂ) :
    nevB1 a b ha hind u = nevB a b ha hind u 0 := by rfl

lemma nevC1_def (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b) (u : ℂ) :
    nevC1 a b ha hind u = nevC a b ha hind u 0 := by rfl

lemma nevD1_def (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b) (u : ℂ) :
    nevD1 a b ha hind u = nevD a b ha hind u 0 := by rfl

@[simp] lemma nevA1_zero (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b) :
    nevA1 a b ha hind 0 = 0 := nevA_self a b ha hind 0

@[simp] lemma nevB1_zero (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b) :
    nevB1 a b ha hind 0 = -1 := nevB_self a b ha hind 0

@[simp] lemma nevC1_zero (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b) :
    nevC1 a b ha hind 0 = 1 := nevC_self a b ha hind 0

@[simp] lemma nevD1_zero (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b) :
    nevD1 a b ha hind 0 = 0 := nevD_self a b ha hind 0

theorem differentiable_nevA1 (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b) :
    Differentiable ℂ (nevA1 a b ha hind) := differentiable_nevA_fst a b ha hind 0

theorem differentiable_nevB1 (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b) :
    Differentiable ℂ (nevB1 a b ha hind) := differentiable_nevB_fst a b ha hind 0

theorem differentiable_nevC1 (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b) :
    Differentiable ℂ (nevC1 a b ha hind) := differentiable_nevC_fst a b ha hind 0

theorem differentiable_nevD1 (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b) :
    Differentiable ℂ (nevD1 a b ha hind) := differentiable_nevD_fst a b ha hind 0

theorem analyticOnNhd_nevA1 (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b) :
    AnalyticOnNhd ℂ (nevA1 a b ha hind) Set.univ := analyticOnNhd_nevA_fst a b ha hind 0

theorem analyticOnNhd_nevB1 (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b) :
    AnalyticOnNhd ℂ (nevB1 a b ha hind) Set.univ := analyticOnNhd_nevB_fst a b ha hind 0

theorem analyticOnNhd_nevC1 (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b) :
    AnalyticOnNhd ℂ (nevC1 a b ha hind) Set.univ := analyticOnNhd_nevC_fst a b ha hind 0

theorem analyticOnNhd_nevD1 (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b) :
    AnalyticOnNhd ℂ (nevD1 a b ha hind) Set.univ := analyticOnNhd_nevD_fst a b ha hind 0

lemma nevA1_conj (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b) (u : ℂ) :
    nevA1 a b ha hind (star u) = star (nevA1 a b ha hind u) := by
  simpa only [nevA1_def, star_zero] using nevA_conj a b ha hind u 0

lemma nevB1_conj (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b) (u : ℂ) :
    nevB1 a b ha hind (star u) = star (nevB1 a b ha hind u) := by
  simpa only [nevB1_def, star_zero] using nevB_conj a b ha hind u 0

lemma nevC1_conj (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b) (u : ℂ) :
    nevC1 a b ha hind (star u) = star (nevC1 a b ha hind u) := by
  simpa only [nevC1_def, star_zero] using nevC_conj a b ha hind u 0

lemma nevD1_conj (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b) (u : ℂ) :
    nevD1 a b ha hind (star u) = star (nevD1 a b ha hind u) := by
  simpa only [nevD1_def, star_zero] using nevD_conj a b ha hind u 0

lemma nevA1_real_im (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b) (u : ℝ) :
    (nevA1 a b ha hind (u : ℂ)).im = 0 := nevA_real_im a b ha hind u 0

lemma nevB1_real_im (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b) (u : ℝ) :
    (nevB1 a b ha hind (u : ℂ)).im = 0 := nevB_real_im a b ha hind u 0

lemma nevC1_real_im (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b) (u : ℝ) :
    (nevC1 a b ha hind (u : ℂ)).im = 0 := nevC_real_im a b ha hind u 0

lemma nevD1_real_im (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b) (u : ℝ) :
    (nevD1 a b ha hind (u : ℂ)).im = 0 := nevD_real_im a b ha hind u 0

/-- **One-variable determinant identity** `eq:det` (`besz10.tex:157`):
$A(u) D(u) - B(u) C(u) = 1$. -/
theorem nevA1_mul_nevD1_sub_nevB1_mul_nevC1 (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n)
    (hind : IsIndeterminate a b) (u : ℂ) :
    nevA1 a b ha hind u * nevD1 a b ha hind u -
      nevB1 a b ha hind u * nevC1 a b ha hind u = 1 :=
  nevA_mul_nevD_sub_nevB_mul_nevC a b ha hind u 0

theorem nevA_eq_nevA1_mul_nevC1_sub (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n)
    (hind : IsIndeterminate a b) (u v : ℂ) :
    nevA a b ha hind u v =
      nevA1 a b ha hind u * nevC1 a b ha hind v - nevC1 a b ha hind u * nevA1 a b ha hind v := by
  rw [nevA_comp a b ha hind u 0 v, nevA_swap a b ha hind v 0, nevB_swap a b ha hind v 0]
  simp only [nevA1_def, nevC1_def]
  ring

/-- Relation `B(u, v) = B(u) C(v) - D(u) A(v)` (`besz10.tex:378`). -/
theorem nevB_eq_nevB1_mul_nevC1_sub (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n)
    (hind : IsIndeterminate a b) (u v : ℂ) :
    nevB a b ha hind u v =
      nevB1 a b ha hind u * nevC1 a b ha hind v - nevD1 a b ha hind u * nevA1 a b ha hind v := by
  rw [nevB_comp a b ha hind u 0 v, nevA_swap a b ha hind v 0, nevB_swap a b ha hind v 0]
  simp only [nevD1_def, nevB1_def, nevA1_def, nevC1_def]
  ring

theorem nevC_eq_nevA1_mul_nevD1_sub (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n)
    (hind : IsIndeterminate a b) (u v : ℂ) :
    nevC a b ha hind u v =
      nevA1 a b ha hind u * nevD1 a b ha hind v - nevC1 a b ha hind u * nevB1 a b ha hind v := by
  rw [nevC_comp a b ha hind u 0 v, nevC_swap a b ha hind v 0, nevD_swap a b ha hind v 0]
  simp only [nevA1_def, nevB1_def, nevC1_def, nevD1_def]
  ring

/-- Relation `D(u, v) = B(u) D(v) - D(u) B(v)` (`besz10.tex:389-391`). -/
theorem nevD_eq_nevB1_mul_nevD1_sub (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n)
    (hind : IsIndeterminate a b) (u v : ℂ) :
    nevD a b ha hind u v =
      nevB1 a b ha hind u * nevD1 a b ha hind v - nevD1 a b ha hind u * nevB1 a b ha hind v := by
  rw [nevD_comp a b ha hind u 0 v, nevC_swap a b ha hind v 0, nevD_swap a b ha hind v 0]
  simp only [nevD1_def, nevB1_def]
  ring

/-- Inner product formula $\langle \mathfrak{p}_{u_1}, \mathfrak{p}_{u_2}\rangle =
\frac{D(u_1, u_2)}{u_1 - u_2}$ for $u_1 \ne u_2 \in \mathbb{R}$ (`besz10.tex:227`). -/
theorem inner_vecP_vecP_of_real_ne (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n)
    (hind : IsIndeterminate a b) {u₁ u₂ : ℝ} (hne : u₁ ≠ u₂) :
    ⟪vecP a b ha hind (u₁ : ℂ), vecP a b ha hind (u₂ : ℂ)⟫_ℂ =
      nevD a b ha hind (u₁ : ℂ) (u₂ : ℂ) / ((u₁ : ℂ) - (u₂ : ℂ)) := by
  have hsub : (u₁ : ℂ) - (u₂ : ℂ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hne)
  have hconj : conjVec (vecP a b ha hind (u₁ : ℂ)) = vecP a b ha hind (u₁ : ℂ) := by
    rw [conjVec_vecP, Complex.star_def, Complex.conj_ofReal]
  have hd := nevD_def a b ha hind (u₁ : ℂ) (u₂ : ℂ)
  rw [hconj] at hd
  exact (eq_div_iff_mul_eq hsub).mpr (by rw [mul_comm, ← hd])

lemma hasDerivAt_nevD_fst_self (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b)
    (v : ℂ) :
    HasDerivAt (fun u : ℂ ↦ nevD a b ha hind u v)
      (entireF a b ha hind (vecP a b ha hind v) v) v := by
  have heq : (fun u : ℂ ↦ nevD a b ha hind u v) = fun u : ℂ ↦
      (u - v) * entireF a b ha hind (vecP a b ha hind v) u := by
    ext u
    rw [← neg_neg (nevD a b ha hind u v), ← nevD_swap, nevD_def, entireF_def]
    ring
  rw [heq]
  have h1 : HasDerivAt (fun u : ℂ ↦ u - v) 1 v := (hasDerivAt_id v).sub_const v
  have h2 := (differentiable_entireF a b ha hind (vecP a b ha hind v) v).hasDerivAt
  convert h1.mul h2 using 1
  ring

lemma hasDerivAt_nevA_fst_self (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b)
    (v : ℂ) :
    HasDerivAt (fun u : ℂ ↦ nevA a b ha hind u v)
      (entireG a b ha hind (vecQ a b ha hind v) v) v := by
  have heq : (fun u : ℂ ↦ nevA a b ha hind u v) = fun u : ℂ ↦
      (u - v) * entireG a b ha hind (vecQ a b ha hind v) u := by
    ext u
    rw [← neg_neg (nevA a b ha hind u v), ← nevA_swap, nevA_def, entireG_def]
    ring
  rw [heq]
  have h1 : HasDerivAt (fun u : ℂ ↦ u - v) 1 v := (hasDerivAt_id v).sub_const v
  have h2 := (differentiable_entireG a b ha hind (vecQ a b ha hind v) v).hasDerivAt
  convert h1.mul h2 using 1
  ring

/-- Wronskian derivative identity $B'(x) D(x) - D'(x) B(x) = \|\mathfrak{p}_x\|^2$ for
$x \in \mathbb{R}$. -/
theorem deriv_nevB1_mul_nevD1_sub (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b)
    (x : ℝ) :
    deriv (nevB1 a b ha hind) (x : ℂ) * nevD1 a b ha hind (x : ℂ) -
      deriv (nevD1 a b ha hind) (x : ℂ) * nevB1 a b ha hind (x : ℂ) =
      (‖vecP a b ha hind (x : ℂ)‖ ^ 2 : ℂ) := by
  have heq : (fun u : ℂ ↦ nevD a b ha hind u (x : ℂ)) = fun u : ℂ ↦
      nevB1 a b ha hind u * nevD1 a b ha hind (x : ℂ) -
        nevD1 a b ha hind u * nevB1 a b ha hind (x : ℂ) :=
    funext fun u ↦ nevD_eq_nevB1_mul_nevD1_sub a b ha hind u (x : ℂ)
  have hd1 := hasDerivAt_nevD_fst_self a b ha hind (x : ℂ)
  have hd2 : HasDerivAt (fun u : ℂ ↦
        nevB1 a b ha hind u * nevD1 a b ha hind (x : ℂ) -
          nevD1 a b ha hind u * nevB1 a b ha hind (x : ℂ))
      (deriv (nevB1 a b ha hind) (x : ℂ) * nevD1 a b ha hind (x : ℂ) -
        deriv (nevD1 a b ha hind) (x : ℂ) * nevB1 a b ha hind (x : ℂ)) (x : ℂ) :=
    ((differentiable_nevB1 a b ha hind (x : ℂ)).hasDerivAt.mul_const _).sub
      ((differentiable_nevD1 a b ha hind (x : ℂ)).hasDerivAt.mul_const _)
  rw [← heq] at hd2
  have hun := hd2.unique hd1
  rw [hun, entireF_def, conjVec_vecP, Complex.star_def, Complex.conj_ofReal,
    inner_self_eq_norm_sq_to_K]
  simp

theorem deriv_nevD1_zero (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b) :
    deriv (nevD1 a b ha hind) 0 = (‖vecP a b ha hind 0‖ ^ 2 : ℂ) := by
  have h := deriv_nevB1_mul_nevD1_sub a b ha hind 0
  simpa only [Complex.ofReal_zero, nevD1_zero, mul_zero, nevB1_zero, mul_neg, mul_one, zero_sub,
    neg_neg] using h

theorem deriv_nevA1_zero (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b) :
    deriv (nevA1 a b ha hind) 0 = (‖vecQ a b ha hind 0‖ ^ 2 : ℂ) := by
  have heq : (fun u : ℂ ↦ nevA a b ha hind u 0) = nevA1 a b ha hind := rfl
  have hd1 := hasDerivAt_nevA_fst_self a b ha hind 0
  rw [heq] at hd1
  rw [hd1.deriv, entireG_def, conjVec_vecQ, star_zero, inner_self_eq_norm_sq_to_K]
  simp

end Papers.arxiv_2510_04690

end
