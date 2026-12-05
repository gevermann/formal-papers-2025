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

public import Papers.arxiv_2510_04690.Extensions
public import PaperLib.Analysis.UnboundedOperator.SpectralTheorem
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.CompactResolvent

import TauCeti.Analysis.InnerProductSpace.HilbertSchmidt.Columns
import TauCeti.Analysis.InnerProductSpace.LinearPMap.Eigenbasis
import TauCeti.Analysis.Normed.Lp.Basic

/-!
# Compact Resolvents, N-Extremal Measures $\mu_t$, M. Riesz Density, and `eq:Npar`

This module formalizes the spectral theory of the self-adjoint extensions $T_t$ and N-extremal
measures $\mu_t$ from Section 2 of `arXiv:2510.04690v2` (`besz10v2.tex:279-300`):

1. Explicit Green-kernel resolvent formula on the standard orthonormal basis for any self-adjoint
   extension $S$ of $T$, Hilbert–Schmidt compactness of $S.\mathrm{resolvent}\,i$, and
   `HasCompactResolvent` (both in general and for `saExt`).
2. Orthonormal eigenbasis `(e, lam)` of any self-adjoint extension $S \ge T$ with simple real
   eigenvalues and eigenvectors proportional to $(p_n(\lambda_k))$, proving that the spectral
   measure at $e_0$ lies in `momentSet a b`.
3. Definition of `nExtremalMeasure a b ha hind t` ($\mu_t$, `eq:Next`), membership $\mu_t \in V$,
   surjectivity of `polyIsometry` / M. Riesz polynomial density in $L^2(\mu_t)$, and
   Nevanlinna's resolvent parametrization formula `eq:Npar` (`integral_inv_sub_nExtremalMeasure`).

## Main declarations

* `Papers.arxiv_2510_04690.greenTail`,
  `Papers.arxiv_2510_04690.resolvent_single_of_jacobiClosure_le_of_isSelfAdjoint`: resolvent on
  standard basis vectors.
* `Papers.arxiv_2510_04690.hasCompactResolvent_of_jacobiClosure_le_of_isSelfAdjoint`,
  `Papers.arxiv_2510_04690.hasCompactResolvent_saExt`: compact resolvent.
* `Papers.arxiv_2510_04690.exists_eigenbasis_of_jacobiClosure_le_of_isSelfAdjoint`,
  `Papers.arxiv_2510_04690.exists_eigenbasis_saExt`: eigenbasis with simple spectrum.
* `Papers.arxiv_2510_04690.nExtremalMeasure` (`eq:Next`),
  `Papers.arxiv_2510_04690.nExtremalMeasure_mem_momentSet`,
  `Papers.arxiv_2510_04690.surjective_polyIsometry_nExtremalMeasure`,
  `Papers.arxiv_2510_04690.dense_span_orthoPoly_Lp_nExtremalMeasure` (M. Riesz density).
* `Papers.arxiv_2510_04690.integral_inv_sub_nExtremalMeasure` (`eq:Npar`).

## Source correspondence

Corresponds to `besz10v2.tex` (`arXiv:2510.04690v2`):
* Section 2 (`besz10v2.tex:288-300`): `eq:Next`, M. Riesz polynomial density in $L^2(\mu_t)$, and
  Nevanlinna's formula `eq:Npar`.
-/

public section

noncomputable section

namespace Papers.arxiv_2510_04690

open MeasureTheory Polynomial JacobiOperator Filter TauCeti.ProjValMeasure
open scoped ENNReal InnerProductSpace LinearPMap Topology

local notation "ℓ²" => lp (fun _ : ℕ ↦ ℂ) 2

/-! ### Standard Basis, Countability Helper, and Green Kernel Resolvent -/

private def stdBasis : HilbertBasis ℕ ℂ ℓ² :=
  HilbertBasis.mkOfOrthogonalEqBot
    (v := fun n : ℕ ↦ lp.single (E := fun _ : ℕ ↦ ℂ) 2 n (1 : ℂ))
    (orthonormal_iff_ite.mpr fun m n ↦ by
      rw [lp.inner_single_left, lp.single_apply, RCLike.inner_apply, map_one, mul_one]
      by_cases h : m = n
      · subst h; simp
      · simp [h])
    (by
      rw [Submodule.eq_bot_iff]
      intro y hy
      ext n
      have h0 : ⟪lp.single (E := fun _ : ℕ ↦ ℂ) 2 n (1 : ℂ), y⟫_ℂ = 0 :=
        (Submodule.mem_orthogonal _ y).mp hy _ (Submodule.subset_span ⟨n, rfl⟩)
      simpa [lp.inner_single_left] using h0)

private lemma stdBasis_apply (n : ℕ) :
    stdBasis n = lp.single (E := fun _ : ℕ ↦ ℂ) 2 n (1 : ℂ) := by
  exact congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot _ _) n

private lemma countable_of_orthonormal_lp {κ : Type} {v : κ → ℓ²}
    (hv : Orthonormal ℂ v) : Countable κ := by
  have : TopologicalSpace.SeparableSpace ℓ² := lp.separableSpace (by norm_num)
  refine Pairwise.countable_of_isOpen_disjoint
    (s := fun i ↦ Metric.ball (v i) (1 / 2)) ?_
    (fun _ ↦ Metric.isOpen_ball) (fun i ↦ ⟨v i, Metric.mem_ball_self (by norm_num)⟩)
  intro i j hij
  rw [Function.onFun]
  refine Metric.ball_disjoint_ball ?_
  have hsq : ‖v i - v j‖ ^ 2 = 2 := by
    rw [@norm_sub_sq ℂ, hv.norm_eq_one i, hv.norm_eq_one j, hv.inner_eq_zero hij]
    norm_num
  have hnorm : 1 ≤ ‖v i - v j‖ := by
    have hle : (1 : ℝ) ^ 2 ≤ ‖v i - v j‖ ^ 2 := by linarith
    exact (sq_le_sq₀ zero_le_one (norm_nonneg _)).mp hle
  rw [dist_eq_norm]
  linarith

private lemma norm_add_sq_le_two_mul {x y : ℓ²} :
    ‖x + y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
  have h1 : ‖x + y‖ ≤ ‖x‖ + ‖y‖ := norm_add_le x y
  have h2 : (‖x‖ + ‖y‖) ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
    nlinarith [sq_nonneg (‖x‖ - ‖y‖)]
  exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2

private lemma complex_norm_sub_sq_le_two_mul {x y : ℂ} :
    ‖x - y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
  have h1 : ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
  have h2 : (‖x‖ + ‖y‖) ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
    nlinarith [sq_nonneg (‖x‖ - ‖y‖)]
  exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2

/-- Finite-support Green-kernel tail $\sum_{n < k} (p_k(z) q_n(z) - q_k(z) p_n(z)) e_n$ solving
$(z - J_{\min})(\text{tail}) = e_k - p_k(z) e_0$. -/
def greenTail (a b : ℕ → ℝ) (z : ℂ) (k : ℕ) : ℓ² :=
  ∑ n ∈ Finset.range k,
    (aeval z (orthoPoly a b k) * aeval z (secondKindPoly a b n) -
      aeval z (secondKindPoly a b k) * aeval z (orthoPoly a b n)) •
      lp.single (E := fun _ : ℕ ↦ ℂ) 2 n (1 : ℂ)

lemma greenTail_mem_finiteSupport (a b : ℕ → ℝ) (z : ℂ) (k : ℕ) :
    greenTail a b z k ∈ finiteSupportSubmodule :=
  Submodule.sum_mem _ fun n _ ↦ Submodule.smul_mem _ _ (single_mem_finiteSupportSubmodule n)

lemma greenTail_apply (a b : ℕ → ℝ) (z : ℂ) (k n : ℕ) :
    greenTail a b z k n = if n < k then
      aeval z (orthoPoly a b k) * aeval z (secondKindPoly a b n) -
        aeval z (secondKindPoly a b k) * aeval z (orthoPoly a b n) else 0 := by
  classical
  simp only [greenTail, lp.coeFn_sum, lp.coeFn_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  by_cases hn : n < k
  · simp only [hn, ↓reduceIte]
    rw [Finset.sum_eq_single n]
    · simp
    · intro m _ hmn
      rw [lp.single_apply_ne (E := fun _ : ℕ ↦ ℂ) 2 m 1 (Ne.symm hmn), mul_zero]
    · intro hmem; exact absurd (Finset.mem_range.mpr hn) hmem
  · simp only [hn, ↓reduceIte]
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    have hmn : n ≠ m := by rw [Finset.mem_range] at hm; omega
    rw [lp.single_apply_ne (E := fun _ : ℕ ↦ ℂ) 2 m 1 hmn, mul_zero]

private lemma smul_sub_greenTail (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (z : ℂ) (k : ℕ) :
    z • greenTail a b z k -
        (maximalHalfLineJacobi a b) ⟨greenTail a b z k,
          (minimalHalfLineJacobi_le_maximalHalfLineJacobi a b).1
            ((minimalHalfLineJacobi_domain a b).symm ▸ greenTail_mem_finiteSupport a b z k)⟩ =
      (-(aeval z (orthoPoly a b k)) • lp.single (E := fun _ : ℕ ↦ ℂ) 2 0 (1 : ℂ)) +
        lp.single (E := fun _ : ℕ ↦ ℂ) 2 k (1 : ℂ) := by
  have ha0 : ∀ n, a n ≠ 0 := fun n ↦ (ha n).ne'
  let p : ℕ → ℂ := fun n ↦ aeval z (orthoPoly a b n)
  let q : ℕ → ℂ := fun n ↦ aeval z (secondKindPoly a b n)
  let w : ℕ → ℂ := fun n ↦ p k * q n - q k * p n
  have hw0 : halfLineFormalDiff a b w 0 = p k + z * w 0 := by
    have hp0 := halfLineFormalDiff_orthoPoly b ha0 z 0
    have hq0 := halfLineFormalDiff_secondKindPoly b ha0 z 0
    simp only [halfLineFormalDiff_zero, ↓reduceIte] at hp0 hq0 ⊢
    dsimp only [w, p, q] at hp0 hq0 ⊢
    linear_combination p k * hq0 - q k * hp0
  have hw_succ : ∀ m, halfLineFormalDiff a b w (m + 1) = z * w (m + 1) := fun m ↦ by
    have hpm := halfLineFormalDiff_orthoPoly b ha0 z (m + 1)
    have hqm := halfLineFormalDiff_secondKindPoly b ha0 z (m + 1)
    simp only [halfLineFormalDiff_succ, Nat.succ_ne_zero, ↓reduceIte, zero_add] at hpm hqm ⊢
    dsimp only [w, p, q] at hpm hqm ⊢
    linear_combination p k * hqm - q k * hpm
  have hw_k : w k = 0 := by dsimp only [w]; ring
  ext n
  rw [lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    maximalHalfLineJacobi_apply, lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul]
  have hs_eq : (greenTail a b z k : ℕ → ℂ) = fun m ↦ if m < k then w m else 0 :=
    funext (greenTail_apply a b z k)
  rw [hs_eq]
  rcases k with _ | m
  · simp [orthoPoly_zero, aeval_one]
    cases n <;> simp [halfLineFormalDiff_zero, halfLineFormalDiff_succ]
  · cases n with
    | zero =>
      rw [halfLineFormalDiff_zero]
      dsimp only
      have hs0 : (if (0 : ℕ) < m + 1 then w 0 else 0) = w 0 := by
        simp only [Nat.succ_pos, ↓reduceIte]
      have hs1 : (if (1 : ℕ) < m + 1 then w 1 else 0) = w 1 := by
        by_cases hm : m = 0
        · subst hm; simp [hw_k]
        · simp only [show 1 < m + 1 by omega, ↓reduceIte]
      rw [hs0, hs1]
      have h0' : z * w 0 - ((a 0 : ℂ) * w 1 + (b 0 : ℂ) * w 0) = -p (m + 1) := by
        rw [halfLineFormalDiff_zero] at hw0
        linear_combination -hw0
      rw [h0', lp.single_apply_self,
        lp.single_apply_ne (E := fun _ : ℕ ↦ ℂ) 2 (m + 1) 1 (Ne.symm (Nat.succ_ne_zero m))]
      dsimp only [p]
      ring
    | succ j =>
      rw [halfLineFormalDiff_succ]
      dsimp only
      by_cases hj : j + 1 < m + 1
      · have hs0 : (if j < m + 1 then w j else 0) = w j := by
          simp only [show j < m + 1 by omega, ↓reduceIte]
        have hs1 : (if j + 1 < m + 1 then w (j + 1) else 0) = w (j + 1) := by
          simp only [hj, ↓reduceIte]
        have hs2 : (if j + 2 < m + 1 then w (j + 2) else 0) = w (j + 2) := by
          by_cases hj2 : j + 2 = m + 1
          · simp [hj2, hw_k]
          · simp only [show j + 2 < m + 1 by omega, ↓reduceIte]
        rw [hs0, hs1, hs2]
        have hdiff : z * w (j + 1) - ((a (j + 1) : ℂ) * w (j + 2) +
            (b (j + 1) : ℂ) * w (j + 1) + (a j : ℂ) * w j) = 0 := by
          have hwj := hw_succ j
          rw [halfLineFormalDiff_succ] at hwj
          linear_combination -hwj
        rw [hdiff, lp.single_apply_ne (E := fun _ : ℕ ↦ ℂ) 2 0 1 (Nat.succ_ne_zero j),
          lp.single_apply_ne (E := fun _ : ℕ ↦ ℂ) 2 (m + 1) 1 (by omega)]
        ring
      · by_cases hjm : j = m
        · subst hjm
          have hsm : (if j < j + 1 then w j else 0) = w j := by
            simp only [Nat.lt_succ_self, ↓reduceIte]
          have hsm1 : (if j + 1 < j + 1 then w (j + 1) else 0) = 0 := by
            simp only [lt_irrefl, ↓reduceIte]
          have hsm2 : (if j + 2 < j + 1 then w (j + 2) else 0) = 0 := by
            simp only [show ¬(j + 2 < j + 1) by omega, ↓reduceIte]
          rw [hsm, hsm1, hsm2]
          have hwr := a_mul_wronskian_secondKind_ortho b ha0 j z
          have hval : z * 0 - ((a (j + 1) : ℂ) * 0 + (b (j + 1) : ℂ) * 0 + (a j : ℂ) * w j) =
              1 := by
            dsimp only [w, p, q] at hwr ⊢
            linear_combination hwr
          rw [hval, lp.single_apply_ne (E := fun _ : ℕ ↦ ℂ) 2 0 1 (Nat.succ_ne_zero j),
            lp.single_apply_self]
          ring
        · have hs0 : (if j < m + 1 then w j else 0) = 0 := by
            simp only [show ¬(j < m + 1) by omega, ↓reduceIte]
          have hs1 : (if j + 1 < m + 1 then w (j + 1) else 0) = 0 := by
            simp only [hj, ↓reduceIte]
          have hs2 : (if j + 2 < m + 1 then w (j + 2) else 0) = 0 := by
            simp only [show ¬(j + 2 < m + 1) by omega, ↓reduceIte]
          rw [hs0, hs1, hs2, lp.single_apply_ne (E := fun _ : ℕ ↦ ℂ) 2 0 1 (Nat.succ_ne_zero j),
            lp.single_apply_ne (E := fun _ : ℕ ↦ ℂ) 2 (m + 1) 1 (by omega)]
          ring

/-- Resolvent action on standard basis vectors for any self-adjoint extension $S$ of
`jacobiClosure a b`: $(S - z)^{-1} e_k = \mathrm{greenTail}_{z, k} + p_k(z) (S - z)^{-1} e_0$. -/
theorem resolvent_single_of_jacobiClosure_le_of_isSelfAdjoint {a b : ℕ → ℝ}
    (ha : ∀ n, 0 < a n) {S : ℓ² →ₗ.[ℂ] ℓ²}
    (hTS : jacobiClosure a b ≤ S) (hS : IsSelfAdjoint S) {z : ℂ} (hz : z.im ≠ 0) (k : ℕ) :
    S.resolvent z (lp.single (E := fun _ : ℕ ↦ ℂ) 2 k (1 : ℂ)) =
      greenTail a b z k + aeval z (orthoPoly a b k) •
        S.resolvent z (lp.single (E := fun _ : ℕ ↦ ℂ) 2 0 (1 : ℂ)) := by
  have hz' : RCLike.im z ≠ 0 := by simpa using hz
  have hres := hS.mem_resolventSet_of_im_ne_zero hz'
  let e₀ : ℓ² := lp.single (E := fun _ : ℕ ↦ ℂ) 2 0 (1 : ℂ)
  let u₀ : ℓ² := S.resolvent z e₀
  have hu₀_dom : u₀ ∈ S.domain := LinearPMap.resolvent_mem_domain hres e₀
  have hu₀_act : z • u₀ - S ⟨u₀, hu₀_dom⟩ = e₀ :=
    LinearPMap.smul_sub_apply_resolvent hres e₀
  have hgt_min : greenTail a b z k ∈ (minimalHalfLineJacobi a b).domain :=
    (minimalHalfLineJacobi_domain a b).symm ▸ greenTail_mem_finiteSupport a b z k
  have hgt_dom : greenTail a b z k ∈ S.domain :=
    hTS.1 ((minimalHalfLineJacobi_le_jacobiClosure a b).1 hgt_min)
  have hS_le_max : S ≤ maximalHalfLineJacobi a b := by
    rw [← adjoint_jacobiClosure_eq_maximal]
    calc S = S† := (LinearPMap.isSelfAdjoint_def.mp hS).symm
      _ ≤ (jacobiClosure a b)† := LinearPMap.adjoint_antitone (dense_jacobiClosure_domain a b) hTS
  have hgt_max := (minimalHalfLineJacobi_le_maximalHalfLineJacobi a b).1 hgt_min
  have hgt_eq : S ⟨greenTail a b z k, hgt_dom⟩ =
      maximalHalfLineJacobi a b ⟨greenTail a b z k, hgt_max⟩ :=
    hS_le_max.2 (x := ⟨greenTail a b z k, hgt_dom⟩) (y := ⟨greenTail a b z k, hgt_max⟩) rfl
  have hgt_act : z • greenTail a b z k - S ⟨greenTail a b z k, hgt_dom⟩ =
      -(aeval z (orthoPoly a b k) • e₀) + lp.single (E := fun _ : ℕ ↦ ℂ) 2 k (1 : ℂ) := by
    rw [hgt_eq]
    simpa only [neg_smul] using smul_sub_greenTail a b ha z k
  have hu_dom : greenTail a b z k + aeval z (orthoPoly a b k) • u₀ ∈ S.domain :=
    S.domain.add_mem hgt_dom (S.domain.smul_mem _ hu₀_dom)
  have hsplit : (⟨greenTail a b z k + aeval z (orthoPoly a b k) • u₀, hu_dom⟩ : S.domain) =
      ⟨greenTail a b z k, hgt_dom⟩ + aeval z (orthoPoly a b k) • ⟨u₀, hu₀_dom⟩ := rfl
  have htotal : z • (greenTail a b z k + aeval z (orthoPoly a b k) • u₀) -
      S ⟨greenTail a b z k + aeval z (orthoPoly a b k) • u₀, hu_dom⟩ =
      lp.single (E := fun _ : ℕ ↦ ℂ) 2 k (1 : ℂ) := by
    rw [hsplit, LinearPMap.map_add, LinearPMap.map_smul]
    calc z • (greenTail a b z k + aeval z (orthoPoly a b k) • u₀) -
          (S ⟨greenTail a b z k, hgt_dom⟩ + aeval z (orthoPoly a b k) • S ⟨u₀, hu₀_dom⟩)
        = (z • greenTail a b z k - S ⟨greenTail a b z k, hgt_dom⟩) +
            aeval z (orthoPoly a b k) • (z • u₀ - S ⟨u₀, hu₀_dom⟩) := by module
      _ = (-(aeval z (orthoPoly a b k) • e₀) + lp.single (E := fun _ : ℕ ↦ ℂ) 2 k (1 : ℂ)) +
            aeval z (orthoPoly a b k) • e₀ := by rw [hgt_act, hu₀_act]
      _ = lp.single (E := fun _ : ℕ ↦ ℂ) 2 k (1 : ℂ) := by module
  have hfin := LinearPMap.resolvent_smul_sub_apply hres
    ⟨greenTail a b z k + aeval z (orthoPoly a b k) • u₀, hu_dom⟩
  rwa [htotal] at hfin

/-! ### Compact Resolvent and Eigenbasis for Any Self-Adjoint Extension -/

/-- Any self-adjoint extension $S$ of $T$ has compact resolvent whenever $(p_n(i))$ and
$(q_n(i))$ lie in $\ell^2$. -/
theorem hasCompactResolvent_of_jacobiClosure_le_of_isSelfAdjoint {a b : ℕ → ℝ} (ha : ∀ n, 0 < a n)
    (hpI : Memℓp (fun n ↦ aeval Complex.I (orthoPoly a b n)) 2)
    (hqI : Memℓp (fun n ↦ aeval Complex.I (secondKindPoly a b n)) 2)
    {S : ℓ² →ₗ.[ℂ] ℓ²} (hTS : jacobiClosure a b ≤ S) (hS : IsSelfAdjoint S) :
    S.HasCompactResolvent := by
  rw [hS.hasCompactResolvent_iff_isCompactOperator_resolvent (z := Complex.I) (by simp)]
  refine ContinuousLinearMap.isCompactOperator_of_hilbertSchmidtEnergy_ne_top (b := stdBasis) ?_
  rw [ContinuousLinearMap.hilbertSchmidtEnergy_ne_top_iff_summable]
  have hp_sum : Summable fun k : ℕ ↦ ‖aeval Complex.I (orthoPoly a b k)‖ ^ 2 := by
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)] at hpI
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hpI
  have hq_sum : Summable fun k : ℕ ↦ ‖aeval Complex.I (secondKindPoly a b k)‖ ^ 2 := by
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)] at hqI
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hqI
  let ψ : ℓ² := S.resolvent Complex.I (lp.single (E := fun _ : ℕ ↦ ℂ) 2 0 (1 : ℂ))
  let pNormSq : ℝ := ∑' n : ℕ, ‖aeval Complex.I (orthoPoly a b n)‖ ^ 2
  let qNormSq : ℝ := ∑' n : ℕ, ‖aeval Complex.I (secondKindPoly a b n)‖ ^ 2
  have hp_nonneg : 0 ≤ pNormSq := tsum_nonneg fun _ ↦ sq_nonneg _
  have hq_nonneg : 0 ≤ qNormSq := tsum_nonneg fun _ ↦ sq_nonneg _
  have hgt_bound : ∀ k : ℕ, ‖greenTail a b Complex.I k‖ ^ 2 ≤
      2 * qNormSq * ‖aeval Complex.I (orthoPoly a b k)‖ ^ 2 +
        2 * pNormSq * ‖aeval Complex.I (secondKindPoly a b k)‖ ^ 2 := fun k ↦ by
    have h2 := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
      (greenTail a b Complex.I k)
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h2
    rw [h2, tsum_eq_sum (s := Finset.range k) (fun n hn ↦ by
      rw [Finset.mem_range] at hn
      simp [greenTail_apply, hn])]
    have hstep : ∀ n ∈ Finset.range k, ‖greenTail a b Complex.I k n‖ ^ 2 ≤
        2 * ‖aeval Complex.I (orthoPoly a b k)‖ ^ 2 *
            ‖aeval Complex.I (secondKindPoly a b n)‖ ^ 2 +
          2 * ‖aeval Complex.I (secondKindPoly a b k)‖ ^ 2 *
            ‖aeval Complex.I (orthoPoly a b n)‖ ^ 2 := fun n hn ↦ by
      rw [greenTail_apply]
      simp only [Finset.mem_range.mp hn, ↓reduceIte]
      have hsq := complex_norm_sub_sq_le_two_mul
        (x := aeval Complex.I (orthoPoly a b k) * aeval Complex.I (secondKindPoly a b n))
        (y := aeval Complex.I (secondKindPoly a b k) * aeval Complex.I (orthoPoly a b n))
      simpa only [norm_mul, mul_pow, mul_assoc] using hsq
    calc ∑ n ∈ Finset.range k, ‖greenTail a b Complex.I k n‖ ^ 2
        ≤ ∑ n ∈ Finset.range k,
            (2 * ‖aeval Complex.I (orthoPoly a b k)‖ ^ 2 *
                ‖aeval Complex.I (secondKindPoly a b n)‖ ^ 2 +
              2 * ‖aeval Complex.I (secondKindPoly a b k)‖ ^ 2 *
                ‖aeval Complex.I (orthoPoly a b n)‖ ^ 2) := Finset.sum_le_sum hstep
      _ = 2 * ‖aeval Complex.I (orthoPoly a b k)‖ ^ 2 *
              (∑ n ∈ Finset.range k, ‖aeval Complex.I (secondKindPoly a b n)‖ ^ 2) +
            2 * ‖aeval Complex.I (secondKindPoly a b k)‖ ^ 2 *
              (∑ n ∈ Finset.range k, ‖aeval Complex.I (orthoPoly a b n)‖ ^ 2) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ 2 * ‖aeval Complex.I (orthoPoly a b k)‖ ^ 2 * qNormSq +
            2 * ‖aeval Complex.I (secondKindPoly a b k)‖ ^ 2 * pNormSq := by
            refine add_le_add (mul_le_mul_of_nonneg_left ?_ (by positivity))
              (mul_le_mul_of_nonneg_left ?_ (by positivity))
            · exact hq_sum.sum_le_tsum (Finset.range k) fun _ _ ↦ sq_nonneg _
            · exact hp_sum.sum_le_tsum (Finset.range k) fun _ _ ↦ sq_nonneg _
      _ = 2 * qNormSq * ‖aeval Complex.I (orthoPoly a b k)‖ ^ 2 +
            2 * pNormSq * ‖aeval Complex.I (secondKindPoly a b k)‖ ^ 2 := by ring
  have hdom : Summable fun k : ℕ ↦
      (4 * qNormSq + 2 * ‖ψ‖ ^ 2) * ‖aeval Complex.I (orthoPoly a b k)‖ ^ 2 +
        (4 * pNormSq) * ‖aeval Complex.I (secondKindPoly a b k)‖ ^ 2 :=
    (hp_sum.mul_left _).add (hq_sum.mul_left _)
  refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun k ↦ ?_) hdom
  rw [stdBasis_apply,
    resolvent_single_of_jacobiClosure_le_of_isSelfAdjoint ha hTS hS (by simp : Complex.I.im ≠ 0) k]
  have hadd := norm_add_sq_le_two_mul (x := greenTail a b Complex.I k)
    (y := aeval Complex.I (orthoPoly a b k) • ψ)
  rw [norm_smul, mul_pow] at hadd
  calc ‖greenTail a b Complex.I k + aeval Complex.I (orthoPoly a b k) • ψ‖ ^ 2
      ≤ 2 * ‖greenTail a b Complex.I k‖ ^ 2 +
          2 * (‖aeval Complex.I (orthoPoly a b k)‖ ^ 2 * ‖ψ‖ ^ 2) := hadd
    _ ≤ 2 * (2 * qNormSq * ‖aeval Complex.I (orthoPoly a b k)‖ ^ 2 +
            2 * pNormSq * ‖aeval Complex.I (secondKindPoly a b k)‖ ^ 2) +
          2 * (‖aeval Complex.I (orthoPoly a b k)‖ ^ 2 * ‖ψ‖ ^ 2) := by
          linarith [hgt_bound k]
    _ = _ := by ring

/-- Every self-adjoint extension $T_t$ has compact resolvent (`HasCompactResolvent`). -/
theorem hasCompactResolvent_saExt (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n)
    (hind : IsIndeterminate a b) (t : Option ℝ) :
    (saExt a b ha hind t).HasCompactResolvent :=
  hasCompactResolvent_of_jacobiClosure_le_of_isSelfAdjoint ha
    (memℓp_orthoPoly_of_isIndeterminate ha hind Complex.I)
    (memℓp_secondKindPoly_of_isIndeterminate ha hind Complex.I)
    (jacobiClosure_le_saExt a b ha hind t) (isSelfAdjoint_saExt a b ha hind t)

theorem exists_eigenbasis_of_jacobiClosure_le_of_isSelfAdjoint {a b : ℕ → ℝ} (ha : ∀ n, 0 < a n)
    (hpI : Memℓp (fun n ↦ aeval Complex.I (orthoPoly a b n)) 2)
    (hqI : Memℓp (fun n ↦ aeval Complex.I (secondKindPoly a b n)) 2)
    {S : ℓ² →ₗ.[ℂ] ℓ²} (hTS : jacobiClosure a b ≤ S) (hS : IsSelfAdjoint S) :
    ∃ (κ : Type) (_ : Countable κ) (e : HilbertBasis κ ℂ ℓ²) (lam : κ → ℝ) (p : κ → ℓ²),
      Function.Injective lam ∧
      (∀ k : κ, ∃ hk : e k ∈ S.domain, S ⟨e k, hk⟩ = (lam k : ℂ) • e k) ∧
      (∀ k : κ, (∀ n : ℕ, p k n = aeval (lam k : ℂ) (orthoPoly a b n)) ∧
        e k = (e k 0) • p k ∧ e k 0 ≠ 0 ∧ ‖e k 0‖ ^ 2 = (‖p k‖ ^ 2)⁻¹) := by
  obtain ⟨κ, e, lam, he⟩ := hS.exists_hilbertBasis_forall_apply_eq_smul_of_hasCompactResolvent
    (hasCompactResolvent_of_jacobiClosure_le_of_isSelfAdjoint ha hpI hqI hTS hS)
  have hS_le_max : S ≤ maximalHalfLineJacobi a b := by
    rw [← adjoint_jacobiClosure_eq_maximal]
    calc S = S† := (LinearPMap.isSelfAdjoint_def.mp hS).symm
      _ ≤ (jacobiClosure a b)† := LinearPMap.adjoint_antitone (dense_jacobiClosure_domain a b) hTS
  have hcoord : ∀ k : κ, ∀ n : ℕ, e k n = e k 0 * aeval (lam k : ℂ) (orthoPoly a b n) := fun k ↦ by
    obtain ⟨hk, hek⟩ := he k
    have hk_max : e k ∈ (maximalHalfLineJacobi a b).domain := hS_le_max.1 hk
    have hek_max : maximalHalfLineJacobi a b ⟨e k, hk_max⟩ = (lam k : ℂ) • e k := by
      rw [← hS_le_max.2 (x := ⟨e k, hk⟩) (y := ⟨e k, hk_max⟩) rfl, hek]
    have hdiff : ∀ n : ℕ, halfLineFormalDiff a b (e k : ℕ → ℂ) n = (lam k : ℂ) * e k n :=
      fun n ↦ by
        have hn := congrArg (fun v : ℓ² ↦ v n) hek_max
        simpa only [maximalHalfLineJacobi_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul] using hn
    exact eq_smul_orthoPoly_of_halfLineFormalDiff_eq_smul (fun j ↦ (ha j).ne') hdiff
  have hzero_ne : ∀ k : κ, e k 0 ≠ 0 := fun k h0 ↦ by
    have he0 : e k = 0 := by ext n; simp [hcoord k n, h0]
    have hnorm := e.orthonormal.1 k
    rw [he0, norm_zero] at hnorm
    exact zero_ne_one hnorm
  let p : κ → ℓ² := fun k ↦ (e k 0)⁻¹ • e k
  have hp_apply : ∀ k : κ, ∀ n : ℕ, p k n = aeval (lam k : ℂ) (orthoPoly a b n) := fun k n ↦ by
    dsimp only [p]
    rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, hcoord k n]
    field_simp [hzero_ne k]
  have hvec : ∀ k : κ, e k = (e k 0) • p k := fun k ↦ by
    dsimp only [p]
    rw [smul_smul, mul_inv_cancel₀ (hzero_ne k), one_smul]
  have hnorm_sq : ∀ k : κ, ‖e k 0‖ ^ 2 = (‖p k‖ ^ 2)⁻¹ := fun k ↦ by
    have h1 : ‖e k‖ ^ 2 = 1 := by rw [e.orthonormal.1 k, one_pow]
    conv_lhs at h1 => rw [hvec k, norm_smul, mul_pow]
    exact eq_inv_of_mul_eq_one_left h1
  have hinj : Function.Injective lam := by
    intro k₁ k₂ hlam
    by_contra hne
    have horth := e.orthonormal.2 hne
    dsimp only at horth
    have hlam' : p k₁ = p k₂ := by
      ext n
      rw [hp_apply k₁ n, hp_apply k₂ n, hlam]
    rw [hvec k₁, hvec k₂, hlam', inner_smul_left, inner_smul_right,
      inner_self_eq_norm_sq_to_K] at horth
    have hstar : starRingEnd ℂ (e k₁ 0) ≠ 0 := star_ne_zero.mpr (hzero_ne k₁)
    have hp0 : p k₂ ≠ 0 := fun h0 ↦ by
      have hp_zero := congrArg (fun v : ℓ² ↦ v 0) h0
      rw [hp_apply k₂ 0, orthoPoly_zero, aeval_one] at hp_zero
      exact one_ne_zero hp_zero
    have hnorm : ((‖p k₂‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 (norm_ne_zero_iff.mpr hp0))
    push_cast at hnorm
    exact mul_ne_zero (mul_ne_zero hstar (hzero_ne k₂)) hnorm (by linear_combination horth)
  exact ⟨κ, countable_of_orthonormal_lp e.orthonormal, e, lam, p, hinj, he,
    fun k ↦ ⟨hp_apply k, hvec k, hzero_ne k, hnorm_sq k⟩⟩

theorem exists_eigenbasis_saExt (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n)
    (hind : IsIndeterminate a b) (t : Option ℝ) :
    ∃ (κ : Type) (_ : Countable κ) (e : HilbertBasis κ ℂ ℓ²) (lam : κ → ℝ),
      Function.Injective lam ∧
      (∀ k : κ, ∃ hk : e k ∈ (saExt a b ha hind t).domain,
        saExt a b ha hind t ⟨e k, hk⟩ = (lam k : ℂ) • e k) ∧
      (∀ k : κ, e k = (e k 0) • vecP a b ha hind (lam k : ℂ) ∧ e k 0 ≠ 0 ∧
        ‖e k 0‖ ^ 2 = (‖vecP a b ha hind (lam k : ℂ)‖ ^ 2)⁻¹) := by
  obtain ⟨κ, hcnt, e, lam, p, hinj, he, hspec⟩ :=
    exists_eigenbasis_of_jacobiClosure_le_of_isSelfAdjoint ha
      (memℓp_orthoPoly_of_isIndeterminate ha hind Complex.I)
      (memℓp_secondKindPoly_of_isIndeterminate ha hind Complex.I)
      (jacobiClosure_le_saExt a b ha hind t) (isSelfAdjoint_saExt a b ha hind t)
  have hp_eq : ∀ k : κ, p k = vecP a b ha hind (lam k : ℂ) := fun k ↦ by
    ext n
    rw [(hspec k).1 n, vecP_apply]
  refine ⟨κ, hcnt, e, lam, hinj, he, fun k ↦ ?_⟩
  rcases hspec k with ⟨_, hvec, h0, hsq⟩
  rw [hp_eq k] at hvec hsq
  exact ⟨hvec, h0, hsq⟩

/-! ### Spectral Measures in `momentSet`, N-Extremal Measures, M. Riesz, and `eq:Npar` -/

theorem diag_e0_eq_measure_sum_of_eigenbasis {S : ℓ² →ₗ.[ℂ] ℓ²} (hS : IsSelfAdjoint S)
    {κ : Type} (e : HilbertBasis κ ℂ ℓ²) {lam : κ → ℝ}
    (he : ∀ k : κ, ∃ hk : e k ∈ S.domain, S ⟨e k, hk⟩ = (lam k : ℂ) • e k)
    {w : κ → ℝ} (hw : ∀ k : κ, ‖e k 0‖ ^ 2 = w k) :
    (S.realSpectralPVM hS).diag (lp.single (E := fun _ : ℕ ↦ ℂ) 2 0 (1 : ℂ)) =
      Measure.sum fun k : κ ↦ ENNReal.ofReal (w k) • Measure.dirac (lam k) := by
  rw [LinearPMap.realSpectralPVM_eq_eigenbasisPVM hS e he, eigenbasisPVM_diag]
  congr 1
  ext1 k
  have hinn : ‖⟪e k, lp.single (E := fun _ : ℕ ↦ ℂ) 2 0 (1 : ℂ)⟫_ℂ‖ₑ ^ 2 =
      ENNReal.ofReal (w k) := by
    rw [lp.inner_single_right, RCLike.inner_apply, one_mul, ← ofReal_norm, RCLike.norm_conj,
      ← ENNReal.ofReal_pow (norm_nonneg _), hw k]
  rw [hinn]

theorem diag_e0_mem_momentSet_of_jacobiClosure_le_of_isSelfAdjoint {a b : ℕ → ℝ}
    (ha : ∀ n, 0 < a n)
    (hpI : Memℓp (fun n ↦ aeval Complex.I (orthoPoly a b n)) 2)
    (hqI : Memℓp (fun n ↦ aeval Complex.I (secondKindPoly a b n)) 2)
    {S : ℓ² →ₗ.[ℂ] ℓ²} (hTS : jacobiClosure a b ≤ S) (hS : IsSelfAdjoint S) :
    (S.realSpectralPVM hS).diag (lp.single (E := fun _ : ℕ ↦ ℂ) 2 0 (1 : ℂ)) ∈
      momentSet a b := by
  obtain ⟨κ, _, e, lam, p, _, he, hspec⟩ :=
    exists_eigenbasis_of_jacobiClosure_le_of_isSelfAdjoint ha hpI hqI hTS hS
  let w : κ → ℝ := fun k ↦ (‖p k‖ ^ 2)⁻¹
  have hw_nonneg : ∀ k : κ, 0 ≤ w k := fun k ↦ inv_nonneg.mpr (sq_nonneg _)
  have hμ_eq := diag_e0_eq_measure_sum_of_eigenbasis hS e he (fun k ↦ (hspec k).2.2.2)
  have hfin : IsFiniteMeasure
      ((S.realSpectralPVM hS).diag (lp.single (E := fun _ : ℕ ↦ ℂ) 2 0 (1 : ℂ))) :=
    (S.realSpectralPVM hS).diag_finite _
  rw [mem_momentSet_iff_ortho ha]
  have hparseval : ∀ m n : ℕ,
      HasSum (fun k : κ ↦ w k * ((orthoPoly a b m).eval (lam k) * (orthoPoly a b n).eval (lam k)))
        (if m = n then 1 else 0) := fun m n ↦ by
    have hcomp := e.hasSum_inner_mul_inner (lp.single (E := fun _ : ℕ ↦ ℂ) 2 m (1 : ℂ))
      (lp.single (E := fun _ : ℕ ↦ ℂ) 2 n (1 : ℂ))
    have hre := Complex.reCLM.hasSum hcomp
    have hL : ∀ k : κ, Complex.reCLM
        (⟪lp.single (E := fun _ : ℕ ↦ ℂ) 2 m (1 : ℂ), e k⟫_ℂ *
          ⟪e k, lp.single (E := fun _ : ℕ ↦ ℂ) 2 n (1 : ℂ)⟫_ℂ) =
        w k * ((orthoPoly a b m).eval (lam k) * (orthoPoly a b n).eval (lam k)) := fun k ↦ by
      rw [lp.inner_single_left, lp.inner_single_right, RCLike.inner_apply, RCLike.inner_apply,
        map_one, mul_one, one_mul]
      have hk_eval : ∀ r : ℕ,
          (e k : ℕ → ℂ) r = e k 0 * (((orthoPoly a b r).eval (lam k) : ℝ) : ℂ) := fun r ↦ by
        have hv := congrArg (fun v : ℓ² ↦ v r) (hspec k).2.1
        rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, (hspec k).1 r,
          ← Complex.coe_algebraMap, Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval,
          Complex.coe_algebraMap] at hv
        exact hv
      rw [hk_eval m, hk_eval n, map_mul (starRingEnd ℂ), Complex.conj_ofReal]
      have hsq : e k 0 * starRingEnd ℂ (e k 0) = (w k : ℂ) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, (hspec k).2.2.2]
      have hprod : e k 0 * (((orthoPoly a b m).eval (lam k) : ℝ) : ℂ) *
          (starRingEnd ℂ (e k 0) * (((orthoPoly a b n).eval (lam k) : ℝ) : ℂ)) =
          ((w k * ((orthoPoly a b m).eval (lam k) * (orthoPoly a b n).eval (lam k)) : ℝ) : ℂ) := by
        calc e k 0 * (((orthoPoly a b m).eval (lam k) : ℝ) : ℂ) *
              (starRingEnd ℂ (e k 0) * (((orthoPoly a b n).eval (lam k) : ℝ) : ℂ))
            = (e k 0 * starRingEnd ℂ (e k 0)) *
                ((((orthoPoly a b m).eval (lam k) * (orthoPoly a b n).eval (lam k) : ℝ) : ℂ)) := by
              push_cast; ring
          _ = _ := by rw [hsq]; push_cast; ring
      change (e k 0 * (((orthoPoly a b m).eval (lam k) : ℝ) : ℂ) *
          (starRingEnd ℂ (e k 0) * (((orthoPoly a b n).eval (lam k) : ℝ) : ℂ))).re = _
      rw [hprod, Complex.ofReal_re]
    have hR : Complex.reCLM
        ⟪lp.single (E := fun _ : ℕ ↦ ℂ) 2 m (1 : ℂ),
          lp.single (E := fun _ : ℕ ↦ ℂ) 2 n (1 : ℂ)⟫_ℂ = if m = n then 1 else 0 := by
      rw [lp.inner_single_left, lp.single_apply]
      by_cases hmn : m = n
      · subst hmn; simp
      · simp [hmn]
    simpa only [hL, hR] using hre
  have hsum_sq : ∀ n : ℕ, Summable fun k : κ ↦ w k * (orthoPoly a b n).eval (lam k) ^ 2 :=
    fun n ↦ (hparseval n n).summable.congr fun k ↦ by rw [sq]
  have hint_P : ∀ P : ℝ[X], Summable fun k : κ ↦ w k * ‖P.eval (lam k)‖ := fun P ↦ by
    obtain ⟨c, hPc⟩ := exists_eq_sum_orthoPoly b (fun j ↦ (ha j).ne') P
    let N : ℕ := P.natDegree + 1
    have hdom_sq : Summable fun k : κ ↦
        w k * (N : ℝ) * ∑ j ∈ Finset.range N, (c j) ^ 2 * (orthoPoly a b j).eval (lam k) ^ 2 := by
      have heq : (fun k : κ ↦ w k * (N : ℝ) *
            ∑ j ∈ Finset.range N, (c j) ^ 2 * (orthoPoly a b j).eval (lam k) ^ 2) =
          fun k : κ ↦ ∑ j ∈ Finset.range N,
            ((N : ℝ) * c j ^ 2) * (w k * (orthoPoly a b j).eval (lam k) ^ 2) := by
        ext k; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
      rw [heq]
      exact summable_sum fun j _ ↦ (hsum_sq j).mul_left _
    have hw_sum : Summable w := by
      simpa [orthoPoly_zero, eval_one, mul_one] using (hparseval 0 0).summable
    refine Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (hw_nonneg k) (norm_nonneg _))
      (fun k ↦ ?_) (hw_sum.add hdom_sq)
    have hcs : P.eval (lam k) ^ 2 ≤
        (N : ℝ) * ∑ j ∈ Finset.range N, (c j) ^ 2 * (orthoPoly a b j).eval (lam k) ^ 2 := by
      have hPc_k : P.eval (lam k) =
          ∑ j ∈ Finset.range N, c j * (orthoPoly a b j).eval (lam k) := by
        conv_lhs => rw [hPc, eval_finsetSum]
        refine Finset.sum_congr rfl fun j _ ↦ by simp
      rw [hPc_k]
      have h2 := sq_sum_le_card_mul_sum_sq (s := Finset.range N)
        (f := fun j ↦ c j * (orthoPoly a b j).eval (lam k))
      simpa only [Finset.card_range, mul_pow] using h2
    have hnorm_le : ‖P.eval (lam k)‖ ≤ 1 + P.eval (lam k) ^ 2 := by
      rw [Real.norm_eq_abs]; nlinarith [sq_abs (P.eval (lam k)), abs_nonneg (P.eval (lam k))]
    have hmul := mul_le_mul_of_nonneg_left (hnorm_le.trans (add_le_add le_rfl hcs)) (hw_nonneg k)
    linarith
  have hint_sum_measure : ∀ P : ℝ[X],
      Integrable (fun x : ℝ ↦ P.eval x)
        ((S.realSpectralPVM hS).diag (lp.single (E := fun _ : ℕ ↦ ℂ) 2 0 (1 : ℂ))) := fun P ↦ by
    rw [hμ_eq]
    refine integrable_sum_measure (fun k ↦ (integrable_dirac (by simp)).smul_measure
        ENNReal.ofReal_ne_top) ?_
    refine (hint_P P).congr fun k ↦ ?_
    rw [integral_smul_measure, integral_dirac _ (lam k),
      ENNReal.toReal_ofReal (hw_nonneg k), smul_eq_mul]
  refine ⟨⟨hfin, fun k ↦ ?_⟩, fun m n ↦ ?_⟩
  · simpa only [eval_X_pow] using hint_sum_measure (X ^ k)
  · have hint_mn := hint_sum_measure (orthoPoly a b m * orthoPoly a b n)
    have hev_mn : (fun x : ℝ ↦ (orthoPoly a b m).eval x * (orthoPoly a b n).eval x) =
        fun x : ℝ ↦ (orthoPoly a b m * orthoPoly a b n).eval x := funext fun x ↦ by simp
    rw [hev_mn, hμ_eq]
    rw [hμ_eq] at hint_mn
    rw [integral_sum_measure hint_mn]
    have hterm : ∀ k : κ, ∫ x : ℝ, (orthoPoly a b m * orthoPoly a b n).eval x ∂
          (ENNReal.ofReal (‖p k‖ ^ 2)⁻¹ • Measure.dirac (lam k)) =
        w k * ((orthoPoly a b m).eval (lam k) * (orthoPoly a b n).eval (lam k)) := fun k ↦ by
      rw [integral_smul_measure, integral_dirac _ (lam k),
        ENNReal.toReal_ofReal (hw_nonneg k), smul_eq_mul, eval_mul]
    simp_rw [hterm]
    exact (hparseval m n).tsum_eq

/-- The N-extremal measure $\mu_t(\cdot) := \langle E_t(\cdot) e_0, e_0 \rangle$ associated with the
self-adjoint extension $T_t$ (`eq:Next`, `besz10v2.tex:289-292`). -/
def nExtremalMeasure (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b)
    (t : Option ℝ) : Measure ℝ :=
  ((saExt a b ha hind t).realSpectralPVM (isSelfAdjoint_saExt a b ha hind t)).diag
    (lp.single (E := fun _ : ℕ ↦ ℂ) 2 0 (1 : ℂ))

lemma nExtremalMeasure_def (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b)
    (t : Option ℝ) :
    nExtremalMeasure a b ha hind t =
      ((saExt a b ha hind t).realSpectralPVM (isSelfAdjoint_saExt a b ha hind t)).diag
        (lp.single (E := fun _ : ℕ ↦ ℂ) 2 0 (1 : ℂ)) := by rfl

theorem isProbabilityMeasure_nExtremalMeasure (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n)
    (hind : IsIndeterminate a b) (t : Option ℝ) :
    IsProbabilityMeasure (nExtremalMeasure a b ha hind t) := by
  refine ⟨?_⟩
  rw [nExtremalMeasure_def, TauCeti.ProjValMeasure.diag_univ]
  have h1 : ‖lp.single (E := fun _ : ℕ ↦ ℂ) 2 0 (1 : ℂ)‖ = 1 := by simp [lp.norm_single]
  rw [← ofReal_norm, h1, ENNReal.ofReal_one, one_pow]

theorem nExtremalMeasure_eq_measure_sum_of_eigenbasis {a b : ℕ → ℝ} (ha : ∀ n, 0 < a n)
    (hind : IsIndeterminate a b) (t : Option ℝ) {κ : Type} (e : HilbertBasis κ ℂ ℓ²)
    {lam : κ → ℝ}
    (he : ∀ k : κ, ∃ hk : e k ∈ (saExt a b ha hind t).domain,
      saExt a b ha hind t ⟨e k, hk⟩ = (lam k : ℂ) • e k)
    (hvec : ∀ k : κ, ‖e k 0‖ ^ 2 = (‖vecP a b ha hind (lam k : ℂ)‖ ^ 2)⁻¹) :
    nExtremalMeasure a b ha hind t =
      Measure.sum fun k : κ ↦
        ENNReal.ofReal (‖vecP a b ha hind (lam k : ℂ)‖ ^ 2)⁻¹ • Measure.dirac (lam k) := by
  rw [nExtremalMeasure_def]
  exact diag_e0_eq_measure_sum_of_eigenbasis (isSelfAdjoint_saExt a b ha hind t) e he hvec

/-- Every N-extremal measure $\mu_t$ lies in `momentSet a b` (`besz10v2.tex:288-294`). -/
theorem nExtremalMeasure_mem_momentSet (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n)
    (hind : IsIndeterminate a b) (t : Option ℝ) :
    nExtremalMeasure a b ha hind t ∈ momentSet a b := by
  rw [nExtremalMeasure_def]
  exact diag_e0_mem_momentSet_of_jacobiClosure_le_of_isSelfAdjoint ha
    (memℓp_orthoPoly_of_isIndeterminate ha hind Complex.I)
    (memℓp_secondKindPoly_of_isIndeterminate ha hind Complex.I)
    (jacobiClosure_le_saExt a b ha hind t) (isSelfAdjoint_saExt a b ha hind t)

/-- M. Riesz's theorem for N-extremal measures (`besz10v2.tex:294`): `polyIsometry` onto
$L^2(\mu_t)$ is surjective. -/
theorem surjective_polyIsometry_nExtremalMeasure (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n)
    (hind : IsIndeterminate a b) (t : Option ℝ) :
    Function.Surjective
      (polyIsometry ha (nExtremalMeasure_mem_momentSet a b ha hind t)) := by
  intro f
  obtain ⟨κ, _, e, lam, _, he, hspec⟩ := exists_eigenbasis_saExt a b ha hind t
  have hμ_mem := nExtremalMeasure_mem_momentSet a b ha hind t
  have hμ_eq := nExtremalMeasure_eq_measure_sum_of_eigenbasis ha hind t e he
    (fun k ↦ (hspec k).2.2)
  let w : κ → ℝ := fun k ↦ (‖vecP a b ha hind (lam k : ℂ)‖ ^ 2)⁻¹
  have hw_pos : ∀ k : κ, 0 < w k := fun k ↦
    inv_pos.mpr (pow_pos (norm_pos_iff.mpr (vecP_ne_zero a b ha hind _)) 2)
  have hsq_summ : Summable fun k : κ ↦ w k * ‖(f : ℝ → ℂ) (lam k)‖ ^ 2 := by
    have hf2 : Integrable (fun x : ℝ ↦ ‖(f : ℝ → ℂ) x‖ ^ 2) (nExtremalMeasure a b ha hind t) :=
      (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).mp (Lp.memLp f)
    have hf2' : Integrable (fun x : ℝ ↦ ‖(f : ℝ → ℂ) x‖ ^ 2)
        (Measure.sum fun k : κ ↦ ENNReal.ofReal (w k) • Measure.dirac (lam k)) := by
      rwa [← hμ_eq]
    have hsum := (integrable_sum_measure_iff.mp hf2').2
    refine hsum.congr fun k ↦ ?_
    rw [integral_smul_measure, integral_dirac _ (lam k),
      ENNReal.toReal_ofReal (hw_pos k).le, smul_eq_mul, Real.norm_of_nonneg (sq_nonneg _)]
  let α : κ → ℂ := fun k ↦ star ((f : ℝ → ℂ) (lam k) * e k 0)
  have hα_mem : Memℓp α 2 := by
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    refine hsq_summ.congr fun k ↦ ?_
    dsimp only [α]
    rw [norm_star, norm_mul, mul_pow, (hspec k).2.2, mul_comm (w k)]
  let u : ℓ² := e.repr.symm ⟨α, hα_mem⟩
  let c : ℓ² := conjVec u
  refine ⟨c, ?_⟩
  have hsum_ae : ∀ {P : ℝ → Prop},
      (∀ᵐ x ∂(nExtremalMeasure a b ha hind t), P x) → ∀ k : κ, P (lam k) := by
    intro P hP k
    by_contra hnk
    have h0 : (nExtremalMeasure a b ha hind t) {x : ℝ | ¬ P x} = 0 := ae_iff.mp hP
    rw [hμ_eq] at h0
    have hle := Measure.le_sum (fun j : κ ↦ ENNReal.ofReal (w j) • Measure.dirac (lam j)) k
      {x : ℝ | ¬ P x}
    rw [h0, nonpos_iff_eq_zero, smul_apply, smul_eq_mul,
      Measure.dirac_apply_of_mem hnk, mul_one, ENNReal.ofReal_eq_zero] at hle
    linarith [hw_pos k]
  have hF_lam : ∀ k : κ, entireF a b ha hind c (lam k : ℂ) = (f : ℝ → ℂ) (lam k) := fun k ↦ by
    have hu_k : ⟪e k, u⟫_ℂ = α k := by
      rw [← e.repr_apply_apply]
      exact congrArg (fun g : lp (fun _ : κ ↦ ℂ) 2 ↦ g k) (e.repr.apply_symm_apply ⟨α, hα_mem⟩)
    have hpk : vecP a b ha hind (lam k : ℂ) = (e k 0)⁻¹ • e k := by
      have h' := congrArg (fun v : ℓ² ↦ (e k 0)⁻¹ • v) (hspec k).1
      simpa only [smul_smul, inv_mul_cancel₀ (hspec k).2.1, one_smul] using h'.symm
    rw [entireF_def, conjVec_conjVec, hpk, inner_smul_right,
      show ⟪u, e k⟫_ℂ = starRingEnd ℂ ⟪e k, u⟫_ℂ from (inner_conj_symm _ _).symm, hu_k]
    dsimp only [α]
    rw [RCLike.star_def, Complex.conj_conj, mul_comm ((f : ℝ → ℂ) (lam k)), ← mul_assoc,
      inv_mul_cancel₀ (hspec k).2.1, one_mul]
  have hdiff_int : Integrable
      (fun x : ℝ ↦ ‖((polyIsometry ha hμ_mem c - f : Lp ℂ 2 (nExtremalMeasure a b ha hind t)) :
          ℝ → ℂ) x‖ ^ 2)
      (nExtremalMeasure a b ha hind t) :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).mp (Lp.memLp _)
  have hdiff_norm : ‖polyIsometry ha hμ_mem c - f‖ ^ 2 =
      ∫ x : ℝ, ‖((polyIsometry ha hμ_mem c - f : Lp ℂ 2 (nExtremalMeasure a b ha hind t)) :
          ℝ → ℂ) x‖ ^ 2 ∂(nExtremalMeasure a b ha hind t) := by
    have hnorm : (‖polyIsometry ha hμ_mem c - f‖ ^ 2 : ℝ) =
        (⟪polyIsometry ha hμ_mem c - f, polyIsometry ha hμ_mem c - f⟫_ℂ).re := by
      simpa using (@norm_sq_eq_re_inner ℂ (Lp ℂ 2 (nExtremalMeasure a b ha hind t)) _ _ _
        (polyIsometry ha hμ_mem c - f))
    rw [hnorm, L2.inner_def]
    have hae : (fun x : ℝ ↦
          ⟪((polyIsometry ha hμ_mem c - f : Lp ℂ 2 (nExtremalMeasure a b ha hind t)) : ℝ → ℂ) x,
            ((polyIsometry ha hμ_mem c - f : Lp ℂ 2 (nExtremalMeasure a b ha hind t)) :
              ℝ → ℂ) x⟫_ℂ) =
        fun x : ℝ ↦ Complex.ofRealCLM
          (‖((polyIsometry ha hμ_mem c - f : Lp ℂ 2 (nExtremalMeasure a b ha hind t)) :
            ℝ → ℂ) x‖ ^ 2) := by
      ext x
      rw [RCLike.inner_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        Complex.ofRealCLM_apply]
    rw [hae, Complex.ofRealCLM.integral_comp_comm hdiff_int, Complex.ofRealCLM_apply,
      Complex.ofReal_re]
  have hae_diff : ∀ᵐ x ∂(nExtremalMeasure a b ha hind t),
      ((polyIsometry ha hμ_mem c - f : Lp ℂ 2 (nExtremalMeasure a b ha hind t)) : ℝ → ℂ) x =
        entireF a b ha hind c (x : ℂ) - (f : ℝ → ℂ) x := by
    filter_upwards [Lp.coeFn_sub (polyIsometry ha hμ_mem c) f,
      polyIsometry_eq_ae_entireF ha hind hμ_mem c] with x hx1 hx2
    rw [hx1, Pi.sub_apply, hx2]
  have hzero_lam : ∀ k : κ,
      ((polyIsometry ha hμ_mem c - f : Lp ℂ 2 (nExtremalMeasure a b ha hind t)) : ℝ → ℂ)
        (lam k) = 0 := fun k ↦ by
    rw [hsum_ae hae_diff k, hF_lam k, sub_self]
  let gfn : ℝ → ℝ := fun x : ℝ ↦
    ‖((polyIsometry ha hμ_mem c - f : Lp ℂ 2 (nExtremalMeasure a b ha hind t)) : ℝ → ℂ) x‖ ^ 2
  have hdiff_int' : Integrable gfn
      (Measure.sum fun k : κ ↦ ENNReal.ofReal (w k) • Measure.dirac (lam k)) := by
    rwa [← hμ_eq]
  have hint_eq : ∫ x : ℝ, gfn x ∂(nExtremalMeasure a b ha hind t) =
      ∫ x : ℝ, gfn x ∂(Measure.sum fun k : κ ↦ ENNReal.ofReal (w k) • Measure.dirac (lam k)) :=
    congrArg (fun m ↦ ∫ x : ℝ, gfn x ∂m) hμ_eq
  rw [hint_eq, integral_sum_measure hdiff_int'] at hdiff_norm
  have hzero_sum : (∑' k : κ, ∫ x : ℝ, gfn x ∂(ENNReal.ofReal (w k) • Measure.dirac (lam k))) =
      ∑' _ : κ, (0 : ℝ) := by
    refine tsum_congr fun k ↦ ?_
    rw [integral_smul_measure, integral_dirac _ (lam k)]
    dsimp only [gfn]
    rw [hzero_lam k, norm_zero, zero_pow two_ne_zero, smul_zero]
  rw [hzero_sum, tsum_zero] at hdiff_norm
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff_norm))

/-- Density of polynomial linear combinations of `orthoPoly` in $L^2(\mu_t)$ (M. Riesz,
`besz10v2.tex:294`). -/
theorem dense_span_orthoPoly_Lp_nExtremalMeasure (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n)
    (hind : IsIndeterminate a b) (t : Option ℝ) :
    Dense ((Submodule.span ℂ (Set.range fun n : ℕ ↦
      polyIsometry ha (nExtremalMeasure_mem_momentSet a b ha hind t)
        (lp.single (E := fun _ : ℕ ↦ ℂ) 2 n (1 : ℂ))) :
      Submodule ℂ (Lp ℂ 2 (nExtremalMeasure a b ha hind t))) :
      Set (Lp ℂ 2 (nExtremalMeasure a b ha hind t))) := by
  have hcl : (Submodule.span ℂ (Set.range fun n : ℕ ↦
        polyIsometry ha (nExtremalMeasure_mem_momentSet a b ha hind t)
          (lp.single (E := fun _ : ℕ ↦ ℂ) 2 n (1 : ℂ)))).topologicalClosure = ⊤ := by
    rw [eq_top_iff]
    intro f _
    obtain ⟨c, rfl⟩ := surjective_polyIsometry_nExtremalMeasure a b ha hind t f
    have hmap : finiteSupportSubmodule.map
        (polyIsometry ha (nExtremalMeasure_mem_momentSet a b ha hind t)).toLinearMap =
        Submodule.span ℂ (Set.range fun n : ℕ ↦
          polyIsometry ha (nExtremalMeasure_mem_momentSet a b ha hind t)
            (lp.single (E := fun _ : ℕ ↦ ℂ) 2 n (1 : ℂ))) := by
      rw [finiteSupportSubmodule_def, Submodule.map_span, ← Set.range_comp]
      rfl
    have hc_cl : c ∈ (finiteSupportSubmodule.topologicalClosure : Set ℓ²) := by
      rw [Submodule.topologicalClosure_coe, dense_finiteSupportSubmodule.closure_eq]
      trivial
    rw [← hmap]
    have himg : (polyIsometry ha (nExtremalMeasure_mem_momentSet a b ha hind t)) ''
          _root_.closure (finiteSupportSubmodule : Set ℓ²) ⊆
        _root_.closure ((polyIsometry ha (nExtremalMeasure_mem_momentSet a b ha hind t)) ''
          (finiteSupportSubmodule : Set ℓ²)) :=
      image_closure_subset_closure_image
        (polyIsometry ha (nExtremalMeasure_mem_momentSet a b ha hind t)).continuous
    change (polyIsometry ha (nExtremalMeasure_mem_momentSet a b ha hind t)) c ∈
      (((Submodule.map (polyIsometry ha
        (nExtremalMeasure_mem_momentSet a b ha hind t)).toLinearMap
        finiteSupportSubmodule).topologicalClosure) :
          Set (Lp ℂ 2 (nExtremalMeasure a b ha hind t)))
    rw [Submodule.topologicalClosure_coe]
    refine himg ⟨c, hc_cl, rfl⟩
  rw [Submodule.dense_iff_topologicalClosure_eq_top]
  exact hcl

/-! ### Nevanlinna Parametrization Formula `eq:Npar` (`besz10v2.tex:296-300`) -/

private def fundamentalSol (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hind : IsIndeterminate a b)
    (t : Option ℝ) (z : ℂ) : ℓ² :=
  -vecQ a b ha hind z +
    (sympForm a b ⟨extSeed a b ha hind t, extSeed_mem_adjoint_domain a b ha hind t⟩
        ⟨vecQ a b ha hind z, vecQ_mem_adjoint_domain ha hind z⟩ /
      sympForm a b ⟨extSeed a b ha hind t, extSeed_mem_adjoint_domain a b ha hind t⟩
        ⟨vecP a b ha hind z, vecP_mem_adjoint_domain ha hind z⟩) •
      vecP a b ha hind z

private lemma fundamentalSol_mem_domain (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n)
    (hind : IsIndeterminate a b) (t : Option ℝ) {z : ℂ} (hz : z.im ≠ 0) :
    fundamentalSol a b ha hind t z ∈ (saExt a b ha hind t).domain := by
  have hadj : fundamentalSol a b ha hind t z ∈ (jacobiClosure a b)†.domain :=
    (jacobiClosure a b)†.domain.add_mem ((jacobiClosure a b)†.domain.neg_mem
      (vecQ_mem_adjoint_domain ha hind z))
      ((jacobiClosure a b)†.domain.smul_mem _ (vecP_mem_adjoint_domain ha hind z))
  rw [saExt_domain, mem_extDomain_iff_sympForm_extSeed a b ha hind t hadj]
  have hmk : (⟨fundamentalSol a b ha hind t z, hadj⟩ : (jacobiClosure a b)†.domain) =
      (-1 : ℂ) • ⟨vecQ a b ha hind z, vecQ_mem_adjoint_domain ha hind z⟩ +
        (sympForm a b ⟨extSeed a b ha hind t, extSeed_mem_adjoint_domain a b ha hind t⟩
            ⟨vecQ a b ha hind z, vecQ_mem_adjoint_domain ha hind z⟩ /
          sympForm a b ⟨extSeed a b ha hind t, extSeed_mem_adjoint_domain a b ha hind t⟩
            ⟨vecP a b ha hind z, vecP_mem_adjoint_domain ha hind z⟩) •
          ⟨vecP a b ha hind z, vecP_mem_adjoint_domain ha hind z⟩ := by
    ext n; simp [fundamentalSol]
  have hden := sympForm_extSeed_vecP_ne_zero_of_im_ne_zero a b ha hind t hz
  rw [hmk, sympForm_add_right, sympForm_smul_right, sympForm_smul_right,
    div_mul_cancel₀ _ hden]
  ring

/-- **Nevanlinna parametrization formula** `eq:Npar` (`besz10v2.tex:296-300`): for every
$z \in \mathbb{C} \setminus \mathbb{R}$,
$\int_{\mathbb{R}} (x - z)^{-1}\,d\mu_t(x) = -\frac{A(z) + t C(z)}{B(z) + t D(z)}$ for
`t = some r`, and $= -\frac{C(z)}{D(z)}$ for `t = none` ($\infty$). -/
theorem integral_inv_sub_nExtremalMeasure (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n)
    (hind : IsIndeterminate a b) (t : Option ℝ) {z : ℂ} (hz : z.im ≠ 0) :
    ∫ x : ℝ, ((x : ℂ) - z)⁻¹ ∂(nExtremalMeasure a b ha hind t) =
      match t with
      | some r => -((nevA1 a b ha hind z + (r : ℂ) * nevC1 a b ha hind z) /
          (nevB1 a b ha hind z + (r : ℂ) * nevD1 a b ha hind z))
      | none => -(nevC1 a b ha hind z / nevD1 a b ha hind z) := by
  let A := saExt a b ha hind t
  have hA := isSelfAdjoint_saExt a b ha hind t
  let e₀ : ℓ² := lp.single (E := fun _ : ℕ ↦ ℂ) 2 0 (1 : ℂ)
  have hres_int := integral_diag_eq_inner_integral (A.realSpectralPVM hA)
    (resolventSymbol z hz) e₀
  rw [← LinearPMap.resolvent_eq_integral_realSpectralPVM hA hz] at hres_int
  have hneg : (fun x : ℝ ↦ ((x : ℂ) - z)⁻¹) = fun x : ℝ ↦ -(resolventSymbol z hz x) := by
    ext x
    rw [resolventSymbol_apply, ← inv_neg, neg_sub]
  dsimp only [A] at hres_int
  rw [← nExtremalMeasure_def] at hres_int
  rw [hneg, integral_neg, hres_int]
  have hz' : RCLike.im z ≠ 0 := by simpa using hz
  have hres := hA.mem_resolventSet_of_im_ne_zero hz'
  have hψ_dom := fundamentalSol_mem_domain a b ha hind t hz
  have hψ_act : z • fundamentalSol a b ha hind t z -
      saExt a b ha hind t ⟨fundamentalSol a b ha hind t z, hψ_dom⟩ = e₀ := by
    rw [saExt_apply a b ha hind t ⟨fundamentalSol a b ha hind t z, hψ_dom⟩
      (extDomain_le_adjoint_domain a b ha hind t (saExt_domain a b ha hind t ▸ hψ_dom))]
    have hadj := extDomain_le_adjoint_domain a b ha hind t (saExt_domain a b ha hind t ▸ hψ_dom)
    have hmk : (⟨fundamentalSol a b ha hind t z, hadj⟩ : (jacobiClosure a b)†.domain) =
        (-1 : ℂ) • ⟨vecQ a b ha hind z, vecQ_mem_adjoint_domain ha hind z⟩ +
          (sympForm a b ⟨extSeed a b ha hind t, extSeed_mem_adjoint_domain a b ha hind t⟩
              ⟨vecQ a b ha hind z, vecQ_mem_adjoint_domain ha hind z⟩ /
            sympForm a b ⟨extSeed a b ha hind t, extSeed_mem_adjoint_domain a b ha hind t⟩
              ⟨vecP a b ha hind z, vecP_mem_adjoint_domain ha hind z⟩) •
            ⟨vecP a b ha hind z, vecP_mem_adjoint_domain ha hind z⟩ := by
      ext n; simp [fundamentalSol]
    rw [hmk, LinearPMap.map_add, LinearPMap.map_smul, LinearPMap.map_smul,
      adjoint_jacobiClosure_vecQ ha hind z, adjoint_jacobiClosure_vecP ha hind z]
    dsimp only [fundamentalSol]
    module
  have hres0 : (saExt a b ha hind t).resolvent z e₀ = fundamentalSol a b ha hind t z := by
    have hfin := LinearPMap.resolvent_smul_sub_apply hres ⟨fundamentalSol a b ha hind t z, hψ_dom⟩
    rwa [hψ_act] at hfin
  have hinn : ⟪e₀, (saExt a b ha hind t).resolvent z e₀⟫_ℂ =
      sympForm a b ⟨extSeed a b ha hind t, extSeed_mem_adjoint_domain a b ha hind t⟩
          ⟨vecQ a b ha hind z, vecQ_mem_adjoint_domain ha hind z⟩ /
        sympForm a b ⟨extSeed a b ha hind t, extSeed_mem_adjoint_domain a b ha hind t⟩
          ⟨vecP a b ha hind z, vecP_mem_adjoint_domain ha hind z⟩ := by
    rw [hres0, lp.inner_single_left, RCLike.inner_apply, map_one, mul_one]
    change (fundamentalSol a b ha hind t z) 0 = _
    rw [fundamentalSol, lp.coeFn_add, lp.coeFn_neg, lp.coeFn_smul, Pi.add_apply, Pi.neg_apply,
      Pi.smul_apply, smul_eq_mul, vecQ_apply, secondKindPoly_zero, map_zero, neg_zero, zero_add,
      vecP_apply, orthoPoly_zero, map_one, mul_one]
  rw [hinn, sympForm_extSeed_vecQ_eq, sympForm_extSeed_vecP_eq]
  cases t with
  | none => rw [neg_div_neg_eq]
  | some r => rw [neg_div_neg_eq]

end Papers.arxiv_2510_04690

end
