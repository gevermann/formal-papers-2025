module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hukmashabiyya Ariq Gumilar, Al Azhary
   Masta, Siti Fatimah, "Generalized Discrete Orlicz-Morrey Spaces", arXiv:2511.04004,
   https://arxiv.org/abs/2511.04004. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_04004.OrliczMorreySpace

import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Quasi-Banach Completeness, Power-Function Examples, and Classical Reduction

This module establishes the completeness of generalized discrete Orlicz-Morrey spaces
$(\ell_{\phi, \Phi_s}, \|\cdot\|_{\ell_{\phi, \Phi_s}})$ as quasi-Banach spaces over
$\mathbb{R}$, evaluates the explicit geometric-decay sequence family in Section 3.2, proves the
non-normability of $\|\cdot\|_{\ell_{\phi, \Phi_s}}$ for $s = 1/2$ (including both the exact
evaluation $\|x + x\| = 2$ for proportional sequences and the disjoint-support counterexample
$\|\delta_0 + \delta_1\| = 4 > 2$), and proves that the $s = 1$ specialization reduces to a
classical Banach discrete Orlicz-Morrey space.

## Main declarations

* `Papers.arxiv_2511_04004.abs_apply_le_sYoungInv_mul_norm`: coordinate evaluation bound
  $|x_j| \le \Phi_s^{-1}(1 / \phi(1)) \|x\|_{\ell_{\phi, \Phi_s}}$.
* `Papers.arxiv_2511_04004.isQuasiComplete_discreteOrliczMorreySpace`,
  `Papers.arxiv_2511_04004.isQuasiBanach_discreteOrliczMorreySpace`: sequential
  quasi-completeness (`NormedSpace.IsQuasiComplete`) and bundled quasi-Banach space structure of
  `DiscreteOrliczMorreySpace s φ Φ`.
* `Papers.arxiv_2511_04004.isSYoungFunction_examplePower`,
  `Papers.arxiv_2511_04004.localOrliczMorreyNorm_rpow_eq`,
  `Papers.arxiv_2511_04004.exampleSeq`,
  `Papers.arxiv_2511_04004.localOrliczMorreyNorm_zero_exampleSeq`,
  `Papers.arxiv_2511_04004.discreteOrliczMorreyNorm_exampleSeq`,
  `Papers.arxiv_2511_04004.memDiscreteOrliczMorrey_exampleSeq`: explicit norm evaluation for
  $x_k = D^{-(|k|+1)/p}$ ($D > 1$) under $\Phi_s(t) = t^p$ and $\phi(2N + 1) = 2N + 1$.
* `Papers.arxiv_2511_04004.discreteOrliczMorreyNorm_example_half_self_add`,
  `Papers.arxiv_2511_04004.not_norm_triangle_discreteOrliczMorreyNorm`,
  `Papers.arxiv_2511_04004.not_memDiscreteOrliczMorrey_const_one_half`,
  `Papers.arxiv_2511_04004.not_isQuasiNorm_one_discreteOrliczMorreySpace_half`,
  `Papers.arxiv_2511_04004.witness_quasiBanach_nonNormable_half`: Subsection 3.3 analysis at
  $s = p = 1/2$, including exact norm evaluation for $x + x$ on the proportional sequence with
  $D = 1 + \sqrt{2}$, non-membership of the constant sequence $k \mapsto 1$, sharp
  disjoint-support violation $\|\delta_0 + \delta_1\| = 4 > \|\delta_0\| + \|\delta_1\| = 2$,
  non-normability of `DiscreteOrliczMorreySpace (1 / 2) φ Φ`, and an unconditional
  joint-hypothesis non-vacuity witness.
* `Papers.arxiv_2511_04004.discreteOrliczMorreyNorm_add_le_of_isYoungFunction`,
  `Papers.arxiv_2511_04004.isNorm_discreteOrliczMorreySpace_one`,
  `Papers.arxiv_2511_04004.isBanach_discreteOrliczMorreySpace_one`,
  `Papers.arxiv_2511_04004.witness_banach_classical_sq`: reduction to classical discrete
  Orlicz-Morrey Banach spaces when $s = 1$ and unconditional joint-hypothesis non-vacuity
  witness for $\Phi(t) = t^2$.

## Source correspondence

* `Template.tex` (Section 3, `arXiv:2511.04004`):
  - Subsection 3.2 (`Template.tex:225-245`): `isSYoungFunction_examplePower`, `exampleSeq`,
    `localOrliczMorreyNorm_zero_exampleSeq`, `discreteOrliczMorreyNorm_exampleSeq`,
    `memDiscreteOrliczMorrey_exampleSeq`.
  - Subsection 3.3 (`Template.tex:247-257`): `discreteOrliczMorreyNorm_example_half_self_add`,
    `not_norm_triangle_discreteOrliczMorreyNorm`, `not_memDiscreteOrliczMorrey_const_one_half`,
    `not_isQuasiNorm_one_discreteOrliczMorreySpace_half`,
    `witness_quasiBanach_nonNormable_half`.
  - Theorem 3.8 (`Template.tex:528-575`): `abs_apply_le_sYoungInv_mul_norm`,
    `isQuasiComplete_discreteOrliczMorreySpace`, `isQuasiBanach_discreteOrliczMorreySpace`.
  - Abstract & Section 4 (`Template.tex:65, 578`):
    `discreteOrliczMorreyNorm_add_le_of_isYoungFunction`,
    `isNorm_discreteOrliczMorreySpace_one`, `isBanach_discreteOrliczMorreySpace_one`,
    `witness_banach_classical_sq`.

## Formalization Notes

* Subsection 3.3 (`Template.tex:249-256`, `arXiv:2511.04004`): for $s = p = 1/2$,
  $\Phi_s(t) = t^{1/2}$, $\phi(2N+1) = 2N+1$, and
  $x_k = y_k = (1 + \sqrt{2})^{-2(|k|+1)}$, the source evaluates $\|x\| = \|y\| = 1$ accurately
  but claims $\|x + y\|_{\ell_{\phi, \Phi_s}} = 4 > 1 + 1$; because $y = x$, we have
  $x + y = 2x$ and $\|x + y\|_{\ell_{\phi, \Phi_s}} = 2 = \|x\| + \|y\|$
  (`discreteOrliczMorreyNorm_example_half_self_add`), whereas choosing $u = \delta_0$,
  $v = \delta_1$ gives $\|u\| = \|v\| = 1$ and $\|u + v\| = 4 > 2$
  (`not_norm_triangle_discreteOrliczMorreyNorm`), confirming that $\|\cdot\|_{\ell_{\phi, \Phi_s}}$
  is not a norm (`not_isQuasiNorm_one_discreteOrliczMorreySpace_half`). See
  `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2511_04004

open Filter Finset MeasureTheory Set Topology
open scoped BigOperators ENNReal

/-! ### Coordinate Bound and Quasi-Banach Completeness (Theorem 3.8) -/

/-- Coordinate evaluation bound on `ℓ_{φ, Φ_s}`:
`|x j| ≤ sYoungInv Φ (1 / φ 1) * ‖x‖_{ℓ_{φ, Φ_s}}` for every `j : ℤ`. -/
theorem abs_apply_le_sYoungInv_mul_norm {s : ℝ} {φ : ℕ → ℝ} {Φ : ℝ → ℝ}
    (hφ : IsMorreyWeight φ) (hΦ : IsSYoungFunction s Φ) {x : ℤ → ℝ}
    (hx : MemDiscreteOrliczMorrey φ Φ x) (j : ℤ) :
    |x j| ≤ sYoungInv Φ (1 / φ 1) * discreteOrliczMorreyNorm φ Φ x := by
  set L : ℝ := localOrliczMorreyNorm φ Φ x j 0
  have hL_nn : 0 ≤ L := localOrliczMorreyNorm_nonneg φ Φ x j 0
  have hL_le_norm : L ≤ discreteOrliczMorreyNorm φ Φ x :=
    localOrliczMorreyNorm_le_norm hx j 0
  rcases eq_or_lt_of_le hL_nn with hL0 | hL_pos
  · have hsum0 :=
      (localOrliczMorreySum_mul_eq_zero_iff_norm_eq_zero hφ hΦ x j 0 zero_lt_one).2 hL0.symm
    simp only [discreteSymmInterval_zero, Finset.sum_singleton, one_mul, mul_eq_zero,
      div_eq_zero_iff] at hsum0
    rcases hsum0 with (hφ0 | hcard0) | hΦ0
    · exact absurd hφ0 (hφ.pos 0).ne'
    · exact absurd hcard0 (by simp)
    · have hxj : x j = 0 := abs_eq_zero.1 ((hΦ.eq_zero_iff (abs_nonneg (x j))).1 hΦ0)
      rw [hxj, abs_zero]
      exact mul_nonneg (hΦ.sYoungInv_nonneg _) (discreteOrliczMorreyNorm_nonneg φ Φ x)
  · have hsum_le1 : localOrliczMorreySum φ Φ x j 0 L ≤ 1 :=
      localOrliczMorreySum_div_norm_le_one hφ hΦ x j 0 hL_pos.ne'
    rw [localOrliczMorreySum_def, discreteSymmInterval_zero, Finset.card_singleton,
      Finset.sum_singleton, Nat.cast_one, mul_zero, zero_add] at hsum_le1
    have hΦ_le : Φ (|x j| / L) ≤ 1 / φ 1 := by
      have hdiv : (φ 1 / 1) * Φ (|x j| / L) ≤ 1 := hsum_le1
      rw [div_one, mul_comm, ← le_div_iff₀ (hφ.pos 0)] at hdiv
      exact hdiv
    have hinv_le : |x j| / L ≤ sYoungInv Φ (1 / φ 1) := by
      calc |x j| / L = sYoungInv Φ (Φ (|x j| / L)) :=
            (hΦ.sYoungInv_apply (div_nonneg (abs_nonneg _) hL_pos.le)).symm
        _ ≤ sYoungInv Φ (1 / φ 1) :=
            hΦ.monotoneOn_sYoungInv (hΦ.nonneg (div_nonneg (abs_nonneg _) hL_pos.le))
              (div_nonneg zero_le_one (hφ.nonneg 0)) hΦ_le
    have hxj_le : |x j| ≤ sYoungInv Φ (1 / φ 1) * L :=
      (div_le_iff₀ hL_pos).1 hinv_le
    exact hxj_le.trans (mul_le_mul_of_nonneg_left hL_le_norm (hΦ.sYoungInv_nonneg _))

private lemma tendsto_localOrliczMorreySum_of_tendsto {s : ℝ} {φ : ℕ → ℝ} {Φ : ℝ → ℝ}
    (hΦ : IsSYoungFunction s Φ) {u : ℕ → ℤ → ℝ} {x : ℤ → ℝ}
    (hpt : ∀ j : ℤ, Tendsto (fun k ↦ u k j) atTop (𝓝 (x j)))
    (n : ℕ) (m : ℤ) (N : ℕ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun k ↦ localOrliczMorreySum φ Φ (u n - u k) m N ε)
      atTop (𝓝 (localOrliczMorreySum φ Φ (u n - x) m N ε)) := by
  simp_rw [localOrliczMorreySum_def]
  refine tendsto_const_nhds.mul ?_
  have hsum : ∀ j ∈ discreteSymmInterval m N,
      Tendsto (fun k ↦ Φ (|(u n - u k) j| / ε)) atTop (𝓝 (Φ (|(u n - x) j| / ε))) := by
    intro j _
    have harg : Tendsto (fun k ↦ |(u n - u k) j| / ε) atTop (𝓝 (|(u n - x) j| / ε)) := by
      simp only [Pi.sub_apply]
      exact ((tendsto_const_nhds.sub (hpt j)).abs).div_const ε
    have harg_within :
        Tendsto (fun k ↦ |(u n - u k) j| / ε) atTop (𝓝[Ici 0] (|(u n - x) j| / ε)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ harg
        (Eventually.of_forall fun _ ↦ div_nonneg (abs_nonneg _) hε.le)
    exact ((hΦ.continuousOn (|(u n - x) j| / ε)
      (mem_Ici.2 (div_nonneg (abs_nonneg _) hε.le))).tendsto).comp harg_within
  suffices ∀ (s : Finset ℤ), (∀ j ∈ s,
      Tendsto (fun k ↦ Φ (|(u n - u k) j| / ε)) atTop (𝓝 (Φ (|(u n - x) j| / ε)))) →
      Tendsto (fun k ↦ ∑ j ∈ s, Φ (|(u n - u k) j| / ε)) atTop
        (𝓝 (∑ j ∈ s, Φ (|(u n - x) j| / ε))) from this (discreteSymmInterval m N) hsum
  intro s hs
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hs a (Finset.mem_insert_self a s)).add
      (ih fun j hj ↦ hs j (Finset.mem_insert_of_mem hj))

/-- **Theorem 3.8**: Every generalized discrete Orlicz-Morrey space
`DiscreteOrliczMorreySpace s φ Φ` is sequentially quasi-complete
(`NormedSpace.IsQuasiComplete`), hence a quasi-Banach space together with
`DiscreteOrliczMorreySpace.isQuasiNorm`. -/
theorem isQuasiComplete_discreteOrliczMorreySpace (s : ℝ) (φ : ℕ → ℝ) (Φ : ℝ → ℝ)
    [hφ : Fact (IsMorreyWeight φ)] [hΦ : Fact (IsSYoungFunction s Φ)] :
    NormedSpace.IsQuasiComplete (DiscreteOrliczMorreySpace s φ Φ) := by
  intro u hu
  have hpt_cauchy : ∀ j : ℤ, CauchySeq (fun k ↦ u k j) := by
    intro j
    rw [Metric.cauchySeq_iff]
    intro ε hε
    set C : ℝ := sYoungInv Φ (1 / φ 1) + 1
    have hC_pos : 0 < C :=
      add_pos_of_nonneg_of_pos (hΦ.out.sYoungInv_nonneg _) zero_lt_one
    obtain ⟨K, hK⟩ := hu (ε / C) (div_pos hε hC_pos)
    refine ⟨K, fun m hm n hn ↦ ?_⟩
    rw [Real.dist_eq]
    have hcoord : |u m j - u n j| ≤ sYoungInv Φ (1 / φ 1) * ‖u m - u n‖ :=
      abs_apply_le_sYoungInv_mul_norm hφ.out hΦ.out (u m - u n).mem' j
    have hnorm_lt : ‖u m - u n‖ < ε / C := hK m hm n hn
    calc |u m j - u n j|
        ≤ sYoungInv Φ (1 / φ 1) * ‖u m - u n‖ := hcoord
      _ ≤ C * ‖u m - u n‖ :=
          mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
            (discreteOrliczMorreyNorm_nonneg φ Φ _)
      _ < C * (ε / C) := mul_lt_mul_of_pos_left hnorm_lt hC_pos
      _ = ε := mul_div_cancel₀ ε hC_pos.ne'
  choose x' hx' using fun j ↦ cauchySeq_tendsto_of_complete (hpt_cauchy j)
  have htail : ∀ ε > 0, ∃ K₀ : ℕ, ∀ n ≥ K₀,
      discreteOrliczMorreyENorm φ Φ ((u n : ℤ → ℝ) - x') ≤ ENNReal.ofReal ε := by
    intro ε hε
    obtain ⟨K₀, hK₀⟩ := hu ε hε
    refine ⟨K₀, fun n hn ↦ iSup₂_le fun m N ↦ ENNReal.ofReal_le_ofReal ?_⟩
    refine localOrliczMorreyNorm_le_of_sum_le_one φ Φ _ m N hε ?_
    refine le_of_tendsto (tendsto_localOrliczMorreySum_of_tendsto hΦ.out hx' n m N hε)
      (eventually_atTop.2 ⟨K₀, fun k hk ↦ ?_⟩)
    have hlt : localOrliczMorreyNorm φ Φ ((u n : ℤ → ℝ) - (u k : ℤ → ℝ)) m N < ε :=
      (localOrliczMorreyNorm_le_norm (u n - u k).mem' m N).trans_lt (hK₀ n hn k hk)
    exact localOrliczMorreySum_le_one_of_norm_lt hφ.out hΦ.out hlt
  obtain ⟨K₁, hK₁⟩ := htail 1 zero_lt_one
  have hdiff_mem : MemDiscreteOrliczMorrey φ Φ ((u K₁ : ℤ → ℝ) - x') :=
    (hK₁ K₁ le_rfl).trans_lt ENNReal.ofReal_lt_top
  have hx'_mem : MemDiscreteOrliczMorrey φ Φ x' := by
    have heq : x' = (u K₁ : ℤ → ℝ) - ((u K₁ : ℤ → ℝ) - x') := by funext j; simp
    rw [heq]
    exact (u K₁).mem'.sub hφ.out hΦ.out hdiff_mem
  refine ⟨⟨x', hx'_mem⟩, (NormedSpace.quasiTendsto_iff_forall_lt
    (X := DiscreteOrliczMorreySpace s φ Φ)
    (fun z ↦ discreteOrliczMorreyNorm_nonneg φ Φ z)).2 fun ε hε ↦ ?_⟩
  obtain ⟨K₀, hK₀⟩ := htail (ε / 2) (half_pos hε)
  refine ⟨K₀, fun n hn ↦ ?_⟩
  change discreteOrliczMorreyNorm φ Φ ((u n : ℤ → ℝ) - x') < ε
  have hle : discreteOrliczMorreyNorm φ Φ ((u n : ℤ → ℝ) - x') ≤ ε / 2 := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hK₀ n hn)
    rwa [ENNReal.toReal_ofReal (half_pos hε).le] at h
  exact hle.trans_lt (half_lt_self hε)

/-- **Theorem 3.8 (bundled quasi-Banach statement)**: `DiscreteOrliczMorreySpace s φ Φ`
is both a `2 ^ (1 / s)`-quasi-normed vector space and sequentially quasi-complete. -/
theorem isQuasiBanach_discreteOrliczMorreySpace (s : ℝ) (φ : ℕ → ℝ) (Φ : ℝ → ℝ)
    [hφ : Fact (IsMorreyWeight φ)] [hΦ : Fact (IsSYoungFunction s Φ)] :
    NormedSpace.IsQuasiNorm ℝ (DiscreteOrliczMorreySpace s φ Φ) ((2 : ℝ) ^ (1 / s)) ∧
      NormedSpace.IsQuasiComplete (DiscreteOrliczMorreySpace s φ Φ) :=
  ⟨DiscreteOrliczMorreySpace.isQuasiNorm s φ Φ,
    isQuasiComplete_discreteOrliczMorreySpace s φ Φ⟩

/-! ### Explicit Power-Function Example (Subsection 3.2) -/

/-- For `p ∈ [1, ∞) ∪ {1 / (n + 1) | n : ℕ}`, `t ↦ t ^ p` is an `$s$-Young function` for
`s = min 1 p ∈ (0, 1]`. -/
theorem isSYoungFunction_examplePower {p : ℝ}
    (hp : 1 ≤ p ∨ ∃ n : ℕ, p = 1 / ((n : ℝ) + 1)) :
    IsSYoungFunction (min 1 p) (fun t : ℝ ↦ t ^ p) := by
  rcases hp with hp1 | ⟨n, rfl⟩
  · rw [min_eq_left hp1]
    exact (isYoungFunction_rpow_of_one_le hp1).isSYoungFunction_one
  · have hp0 : 0 < 1 / ((n : ℝ) + 1) := by positivity
    have hp1 : 1 / ((n : ℝ) + 1) ≤ 1 :=
      div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
    rw [min_eq_right hp1]
    exact isSYoungFunction_rpow_of_pos_le_one hp0 hp1

/-- Exact local norm formula for `Φ(t) = t ^ p` (`0 < p`) and `φ = Nat.cast`
(`φ (2 * N + 1) = 2 * N + 1`):
`‖x‖_{φ, Φ, m, N} = (∑ k ∈ S_{m,N}, |x k| ^ p) ^ (1 / p)`. -/
theorem localOrliczMorreyNorm_rpow_eq {p : ℝ} (hp : 0 < p) (x : ℤ → ℝ) (m : ℤ) (N : ℕ) :
    localOrliczMorreyNorm (fun n : ℕ ↦ (n : ℝ)) (fun t : ℝ ↦ t ^ p) x m N =
      (∑ k ∈ discreteSymmInterval m N, |x k| ^ p) ^ (1 / p) := by
  set S : ℝ := ∑ k ∈ discreteSymmInterval m N, |x k| ^ p
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) p
  have hsum_eq : ∀ b : ℝ, 0 < b →
      localOrliczMorreySum (fun n : ℕ ↦ (n : ℝ)) (fun t : ℝ ↦ t ^ p) x m N b = S / b ^ p := by
    intro b hb
    rw [localOrliczMorreySum_def, card_discreteSymmInterval]
    have hcard : (0 : ℝ) < ((2 * N + 1 : ℕ) : ℝ) := by positivity
    rw [div_self hcard.ne', one_mul]
    simp_rw [Real.div_rpow (abs_nonneg _) hb.le, div_eq_mul_inv]
    rw [← Finset.sum_mul]
  rw [localOrliczMorreyNorm_def]
  refine le_antisymm ?_ ?_
  · rcases eq_or_lt_of_le hS_nn with hS0 | hS_pos
    · rw [← hS0, Real.zero_rpow (one_div_pos.2 hp).ne']
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      rw [zero_add]
      refine csInf_le ⟨0, fun _ h ↦ h.1.le⟩ ⟨hε, ?_⟩
      rw [hsum_eq ε hε, ← hS0, zero_div]
      exact zero_le_one
    · have hR_pos : 0 < S ^ (1 / p) := Real.rpow_pos_of_pos hS_pos _
      refine csInf_le ⟨0, fun _ h ↦ h.1.le⟩ ⟨hR_pos, ?_⟩
      rw [hsum_eq (S ^ (1 / p)) hR_pos, ← Real.rpow_mul hS_nn, one_div_mul_cancel hp.ne',
        Real.rpow_one, div_self hS_pos.ne']
  · refine le_csInf ?_ ?_
    · refine ⟨max 1 (S ^ (1 / p)), zero_lt_one.trans_le (le_max_left _ _), ?_⟩
      set B : ℝ := max 1 (S ^ (1 / p))
      have hB_pos : 0 < B := zero_lt_one.trans_le (le_max_left _ _)
      rw [hsum_eq B hB_pos, div_le_one (Real.rpow_pos_of_pos hB_pos p)]
      calc S = (S ^ (1 / p)) ^ p := by
            rw [← Real.rpow_mul hS_nn, one_div_mul_cancel hp.ne', Real.rpow_one]
        _ ≤ B ^ p := Real.rpow_le_rpow (Real.rpow_nonneg hS_nn _) (le_max_right _ _) hp.le
    · rintro b ⟨hb, hle⟩
      rw [hsum_eq b hb, div_le_one (Real.rpow_pos_of_pos hb p)] at hle
      calc S ^ (1 / p) ≤ (b ^ p) ^ (1 / p) :=
            Real.rpow_le_rpow hS_nn hle (one_div_nonneg.2 hp.le)
        _ = b := by rw [← Real.rpow_mul hb.le, mul_one_div_cancel hp.ne', Real.rpow_one]

/-- The geometric-decay sequence `x_k = 1 / D ^ ((|k| + 1) / p)` from Subsection 3.2. -/
noncomputable def exampleSeq (D p : ℝ) (k : ℤ) : ℝ :=
  1 / D ^ (((k.natAbs : ℝ) + 1) / p)

theorem exampleSeq_def (D p : ℝ) (k : ℤ) :
    exampleSeq D p k = 1 / D ^ (((k.natAbs : ℝ) + 1) / p) :=
  rfl

private lemma exampleSeq_abs_rpow {D p : ℝ} (hD : 1 < D) (hp : 0 < p) (k : ℤ) :
    |exampleSeq D p k| ^ p = (1 / D) ^ (k.natAbs + 1) := by
  have hD0 : 0 < D := zero_lt_one.trans hD
  rw [exampleSeq_def, abs_of_pos (div_pos zero_lt_one (Real.rpow_pos_of_pos hD0 _)),
    Real.div_rpow zero_le_one (Real.rpow_nonneg hD0.le _), Real.one_rpow,
    ← Real.rpow_mul hD0.le, div_mul_cancel₀ _ hp.ne', ← Nat.cast_add_one,
    Real.rpow_natCast, one_div, one_div, inv_pow]

private lemma sum_Icc_one_rpow_neg {D : ℝ} (hD : 1 < D) (N : ℕ) :
    ∑ k ∈ Finset.Icc (1 : ℤ) (N : ℤ), (1 / D) ^ (k.natAbs + 1) =
      (1 / D) ^ 2 * (1 - (1 / D) ^ N) / (1 - 1 / D) := by
  have hD0 : 0 < D := zero_lt_one.trans hD
  have hne : (1 / D : ℝ) ≠ 1 := by
    rw [one_div]; exact inv_ne_one.2 hD.ne'
  have hbij : ∑ k ∈ Finset.Icc (1 : ℤ) (N : ℤ), (1 / D) ^ (k.natAbs + 1) =
      ∑ i ∈ Finset.range N, (1 / D) ^ (i + 2) := by
    refine Finset.sum_nbij (fun k : ℤ ↦ (k - 1).toNat) ?_ ?_ ?_ ?_
    · intro k hk
      rw [Finset.mem_Icc] at hk
      rw [Finset.mem_range]
      omega
    · intro k₁ hk₁ k₂ hk₂ hEq
      rw [Finset.mem_coe, Finset.mem_Icc] at hk₁ hk₂
      dsimp only at hEq
      omega
    · intro i hi
      rw [Finset.mem_coe, Finset.mem_range] at hi
      refine ⟨(i : ℤ) + 1, Finset.mem_coe.2 (Finset.mem_Icc.2 ⟨by omega, by omega⟩), ?_⟩
      simp
    · intro k hk
      rw [Finset.mem_Icc] at hk
      congr 1
      omega
  rw [hbij]
  have hshift : ∑ i ∈ Finset.range N, (1 / D) ^ (i + 2) =
      (1 / D) ^ 2 * ∑ i ∈ Finset.range N, (1 / D) ^ i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by rw [pow_add, mul_comm]
  rw [hshift, geom_sum_eq hne,
    show ((1 / D) ^ N - 1) / (1 / D - 1) = (1 - (1 / D) ^ N) / (1 - 1 / D) by
      rw [← neg_div_neg_eq, neg_sub, neg_sub],
    mul_div_assoc]

/-- Exact finite geometric sum on `S_{0,N}` from Subsection 3.2:
`∑ k ∈ S_{0,N}, (1 / D) ^ (|k| + 1) = (D + 1) / (D * (D - 1)) - 2 * (1 / D) ^ N / (D * (D - 1))`. -/
theorem sum_symmInterval_zero_rpow_neg {D : ℝ} (hD : 1 < D) (N : ℕ) :
    ∑ k ∈ discreteSymmInterval 0 N, (1 / D) ^ (k.natAbs + 1) =
      (D + 1) / (D * (D - 1)) - 2 * (1 / D) ^ N / (D * (D - 1)) := by
  have hD0 : 0 < D := zero_lt_one.trans hD
  have hDm1 : 0 < D - 1 := sub_pos.2 hD
  have hdecomp : discreteSymmInterval 0 N =
      Finset.Icc (-(N : ℤ)) (-1) ∪ ({0} ∪ Finset.Icc (1 : ℤ) (N : ℤ)) := by
    ext k; simp only [mem_discreteSymmInterval, Finset.mem_union, Finset.mem_Icc,
      Finset.mem_singleton]; omega
  have hdisj1 : Disjoint (Finset.Icc (-(N : ℤ)) (-1)) ({0} ∪ Finset.Icc (1 : ℤ) (N : ℤ)) := by
    rw [Finset.disjoint_left]; intro k hk1 hk2
    simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_singleton] at hk1 hk2; omega
  have hdisj2 : Disjoint ({0} : Finset ℤ) (Finset.Icc (1 : ℤ) (N : ℤ)) := by
    rw [Finset.disjoint_left]; intro k hk1 hk2
    simp only [Finset.mem_singleton, Finset.mem_Icc] at hk1 hk2; omega
  have hneg_eq : ∑ k ∈ Finset.Icc (-(N : ℤ)) (-1), (1 / D) ^ (k.natAbs + 1) =
      ∑ k ∈ Finset.Icc (1 : ℤ) (N : ℤ), (1 / D) ^ (k.natAbs + 1) := by
    refine Finset.sum_nbij (fun k : ℤ ↦ -k) ?_ ?_ ?_ ?_
    · intro k hk; rw [Finset.mem_Icc] at hk ⊢; omega
    · intro k₁ _ k₂ _ hEq; dsimp only at hEq; omega
    · intro k hk; rw [Finset.mem_coe, Finset.mem_Icc] at hk
      exact ⟨-k, Finset.mem_coe.2 (Finset.mem_Icc.2 ⟨by omega, by omega⟩), by simp⟩
    · intro k _; simp [Int.natAbs_neg]
  rw [hdecomp, Finset.sum_union hdisj1, Finset.sum_union hdisj2, Finset.sum_singleton, hneg_eq,
    sum_Icc_one_rpow_neg hD N]
  simp only [Int.natAbs_zero, zero_add, pow_one]
  field_simp [hD0.ne', hDm1.ne']
  ring

/-- Local norm at `m = 0, N` for `exampleSeq D p` (Subsection 3.2):
`‖x‖_{φ, Φ_s, 0, N} = ((D + 1) / (D * (D - 1)) - 2 * (1 / D) ^ N / (D * (D - 1))) ^ (1 / p)`. -/
theorem localOrliczMorreyNorm_zero_exampleSeq {D p : ℝ} (hD : 1 < D) (hp : 0 < p) (N : ℕ) :
    localOrliczMorreyNorm (fun n : ℕ ↦ (n : ℝ)) (fun t : ℝ ↦ t ^ p) (exampleSeq D p) 0 N =
      ((D + 1) / (D * (D - 1)) - 2 * (1 / D) ^ N / (D * (D - 1))) ^ (1 / p) := by
  rw [localOrliczMorreyNorm_rpow_eq hp]
  simp_rw [exampleSeq_abs_rpow hD hp]
  rw [sum_symmInterval_zero_rpow_neg hD N]

/-- Global norm of `exampleSeq D p` in `ℓ_{φ, Φ_s}` (Subsection 3.2):
`‖x‖_{ℓ_{φ, Φ_s}} = ((D + 1) / (D * (D - 1))) ^ (1 / p)`. -/
theorem discreteOrliczMorreyNorm_exampleSeq {D p : ℝ} (hD : 1 < D) (hp : 0 < p) :
    discreteOrliczMorreyNorm (fun n : ℕ ↦ (n : ℝ)) (fun t : ℝ ↦ t ^ p) (exampleSeq D p) =
      ((D + 1) / (D * (D - 1))) ^ (1 / p) := by
  have hD0 : 0 < D := zero_lt_one.trans hD
  have hDm1 : 0 < D - 1 := sub_pos.2 hD
  set L : ℝ := ((D + 1) / (D * (D - 1))) ^ (1 / p)
  have hL_nn : 0 ≤ L := Real.rpow_nonneg (by positivity) _
  have hsum_le_all : ∀ (m : ℤ) (N : ℕ),
      ∑ k ∈ discreteSymmInterval m N, |exampleSeq D p k| ^ p ≤ (D + 1) / (D * (D - 1)) := by
    intro m N
    set M : ℕ := max (m - N).natAbs (m + N).natAbs
    have hsub : discreteSymmInterval m N ⊆ discreteSymmInterval 0 M := by
      intro k hk
      rw [mem_discreteSymmInterval] at hk ⊢
      have hk_abs : k.natAbs ≤ M := by
        have h1 : k.natAbs ≤ max (m - N).natAbs (m + N).natAbs := by omega
        exact h1
      omega
    calc ∑ k ∈ discreteSymmInterval m N, |exampleSeq D p k| ^ p
        ≤ ∑ k ∈ discreteSymmInterval 0 M, |exampleSeq D p k| ^ p :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ Real.rpow_nonneg (abs_nonneg _) p
      _ = (D + 1) / (D * (D - 1)) - 2 * (1 / D) ^ M / (D * (D - 1)) := by
          simp_rw [exampleSeq_abs_rpow hD hp]; exact sum_symmInterval_zero_rpow_neg hD M
      _ ≤ (D + 1) / (D * (D - 1)) := by
          have hrem : 0 ≤ 2 * (1 / D) ^ M / (D * (D - 1)) := by positivity
          linarith
  have henorm_eq :
      discreteOrliczMorreyENorm (fun n : ℕ ↦ (n : ℝ)) (fun t : ℝ ↦ t ^ p) (exampleSeq D p) =
        ENNReal.ofReal L := by
    refine le_antisymm ?_ ?_
    · refine iSup₂_le fun m N ↦ ENNReal.ofReal_le_ofReal ?_
      rw [localOrliczMorreyNorm_rpow_eq hp]
      exact Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) p)
        (hsum_le_all m N) (one_div_nonneg.2 hp.le)
    · have hfin : discreteOrliczMorreyENorm (fun n : ℕ ↦ (n : ℝ))
          (fun t : ℝ ↦ t ^ p) (exampleSeq D p) ≠ ⊤ :=
        ((iSup₂_le fun m M ↦ ENNReal.ofReal_le_ofReal (by
          rw [localOrliczMorreyNorm_rpow_eq hp]
          exact Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) p)
            (hsum_le_all m M) (one_div_nonneg.2 hp.le))).trans_lt ENNReal.ofReal_lt_top).ne
      rw [← ENNReal.ofReal_toReal hfin, ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg]
      have htend :
          Tendsto (fun N : ℕ ↦ localOrliczMorreyNorm (fun n : ℕ ↦ (n : ℝ))
            (fun t : ℝ ↦ t ^ p) (exampleSeq D p) 0 N) atTop (𝓝 L) := by
        simp_rw [localOrliczMorreyNorm_zero_exampleSeq hD hp]
        have hpow : Tendsto (fun N : ℕ ↦ (1 / D : ℝ) ^ N) atTop (𝓝 0) :=
          tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) ((div_lt_one hD0).2 hD)
        have hbase :
            Tendsto (fun N : ℕ ↦
              (D + 1) / (D * (D - 1)) - 2 * (1 / D) ^ N / (D * (D - 1)))
              atTop (𝓝 ((D + 1) / (D * (D - 1)))) := by
          simpa using tendsto_const_nhds.sub ((hpow.const_mul 2).div_const (D * (D - 1)))
        exact hbase.rpow_const (Or.inr (one_div_nonneg.2 hp.le))
      exact le_of_tendsto htend (Eventually.of_forall fun N ↦
        localOrliczMorreyNorm_le_norm hfin.lt_top 0 N)
  rw [discreteOrliczMorreyNorm_def, henorm_eq, ENNReal.toReal_ofReal hL_nn]

/-- Membership witness (Subsection 3.2): `exampleSeq D p ∈ ℓ_{φ, Φ_s}` for `D > 1` and `p > 0`. -/
theorem memDiscreteOrliczMorrey_exampleSeq {D p : ℝ} (hD : 1 < D) (hp : 0 < p) :
    MemDiscreteOrliczMorrey (fun n : ℕ ↦ (n : ℝ)) (fun t : ℝ ↦ t ^ p) (exampleSeq D p) := by
  have hD0 : 0 < D := zero_lt_one.trans hD
  have hDm1 : 0 < D - 1 := sub_pos.2 hD
  rw [memDiscreteOrliczMorrey_iff]
  have hnorm := discreteOrliczMorreyNorm_exampleSeq hD hp
  rw [discreteOrliczMorreyNorm_def] at hnorm
  by_contra htop
  rw [not_lt, top_le_iff] at htop
  rw [htop, ENNReal.toReal_top] at hnorm
  have hpos : 0 < ((D + 1) / (D * (D - 1))) ^ (1 / p) := Real.rpow_pos_of_pos (by positivity) _
  linarith

/-! ### Non-Norm Counterexample for $s = 1/2$ (Subsection 3.3) -/

private lemma one_add_sqrt_two_ratio :
    ((1 + Real.sqrt 2) + 1) / ((1 + Real.sqrt 2) * ((1 + Real.sqrt 2) - 1)) = 1 := by
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
  have hpos : 0 < Real.sqrt 2 := Real.sqrt_pos.2 zero_lt_two
  have h1 : 1 + Real.sqrt 2 ≠ 0 := by positivity
  have h2 : (1 + Real.sqrt 2) - 1 ≠ 0 := by linarith
  field_simp [h1, h2]
  nlinarith

/-- Exact evaluation on the proportional sequence `x = exampleSeq (1 + √2) (1 / 2)` for
`s = p = 1 / 2` and `φ(2N + 1) = 2N + 1`: `‖x‖ = 1` and `‖x + x‖ = 2 = ‖x‖ + ‖x‖`. -/
theorem discreteOrliczMorreyNorm_example_half_self_add :
    let x := exampleSeq (1 + Real.sqrt 2) (1 / 2)
    discreteOrliczMorreyNorm (fun n : ℕ ↦ (n : ℝ)) (fun t : ℝ ↦ t ^ (1 / 2 : ℝ)) x = 1 ∧
      discreteOrliczMorreyNorm (fun n : ℕ ↦ (n : ℝ)) (fun t : ℝ ↦ t ^ (1 / 2 : ℝ)) (x + x) = 2 := by
  intro x
  have hD : 1 < 1 + Real.sqrt 2 := lt_add_of_pos_right 1 (Real.sqrt_pos.2 zero_lt_two)
  have hx : discreteOrliczMorreyNorm (fun n : ℕ ↦ (n : ℝ)) (fun t : ℝ ↦ t ^ (1 / 2 : ℝ)) x = 1 := by
    rw [discreteOrliczMorreyNorm_exampleSeq hD (by norm_num), one_add_sqrt_two_ratio,
      Real.one_rpow]
  refine ⟨hx, ?_⟩
  have hxx : x + x = (2 : ℝ) • x := by ext k; simp [two_mul]
  have hΦ := isSYoungFunction_rpow_of_pos_le_one (s := 1 / 2) (by norm_num) (by norm_num)
  rw [hxx, discreteOrliczMorreyNorm_smul hΦ 2 x, hx, abs_of_pos zero_lt_two, mul_one]

/-- **Subsection 3.3 Counterexample**: For `s = 1 / 2`, `Φ_s(t) = t ^ (1 / 2)`, and
`φ(2N + 1) = 2N + 1`, the functional `‖·‖_{ℓ_{φ, Φ_s}}` is not a norm: taking
`u = Pi.single 0 1` and `v = Pi.single 1 1` gives `‖u‖ = 1`, `‖v‖ = 1`, and
`‖u + v‖ = 4 > 2 = ‖u‖ + ‖v‖`. -/
theorem not_norm_triangle_discreteOrliczMorreyNorm :
    let φ : ℕ → ℝ := fun n ↦ (n : ℝ)
    let Φ : ℝ → ℝ := fun t ↦ t ^ (1 / 2 : ℝ)
    let u : ℤ → ℝ := Pi.single 0 1
    let v : ℤ → ℝ := Pi.single 1 1
    MemDiscreteOrliczMorrey φ Φ u ∧ MemDiscreteOrliczMorrey φ Φ v ∧
      MemDiscreteOrliczMorrey φ Φ (u + v) ∧
      discreteOrliczMorreyNorm φ Φ u = 1 ∧ discreteOrliczMorreyNorm φ Φ v = 1 ∧
      discreteOrliczMorreyNorm φ Φ (u + v) = 4 ∧
      discreteOrliczMorreyNorm φ Φ u + discreteOrliczMorreyNorm φ Φ v <
        discreteOrliczMorreyNorm φ Φ (u + v) := by
  intro φ Φ u v
  have hp : (0 : ℝ) < 1 / 2 := by norm_num
  have hsingle_norm : ∀ a : ℤ,
      discreteOrliczMorreyNorm φ Φ (Pi.single a 1) = 1 := by
    intro a
    have henorm : discreteOrliczMorreyENorm φ Φ (Pi.single a 1) = 1 := by
      refine le_antisymm ?_ ?_
      · refine iSup₂_le fun m N ↦ ?_
        rw [localOrliczMorreyNorm_rpow_eq hp]
        by_cases ha : a ∈ discreteSymmInterval m N
        · rw [Finset.sum_eq_single a
            (fun k _ hka ↦ by simp [Pi.single_eq_of_ne hka])
            (fun h ↦ absurd ha h)]
          simp
        · rw [Finset.sum_eq_zero fun k hk ↦ by
            have hka : k ≠ a := fun h ↦ ha (h ▸ hk)
            simp [Pi.single_eq_of_ne hka]]
          simp
      · have h0 := ofReal_localOrliczMorreyNorm_le_enorm φ Φ (Pi.single a 1) a 0
        rw [localOrliczMorreyNorm_rpow_eq hp, discreteSymmInterval_zero, Finset.sum_singleton] at h0
        simpa using h0
    rw [discreteOrliczMorreyNorm_def, henorm, ENNReal.toReal_one]
  have hu_norm : discreteOrliczMorreyNorm φ Φ u = 1 := hsingle_norm 0
  have hv_norm : discreteOrliczMorreyNorm φ Φ v = 1 := hsingle_norm 1
  have huv_enorm : discreteOrliczMorreyENorm φ Φ (u + v) = ENNReal.ofReal 4 := by
    refine le_antisymm ?_ ?_
    · refine iSup₂_le fun m N ↦ ENNReal.ofReal_le_ofReal ?_
      rw [localOrliczMorreyNorm_rpow_eq hp]
      have hsum_le : ∑ k ∈ discreteSymmInterval m N, |(u + v) k| ^ (1 / 2 : ℝ) ≤ 2 := by
        have hsub : discreteSymmInterval m N ∩ ({0, 1} : Finset ℤ) ⊆ ({0, 1} : Finset ℤ) :=
          Finset.inter_subset_right
        have hsupp : ∑ k ∈ discreteSymmInterval m N, |(u + v) k| ^ (1 / 2 : ℝ) =
            ∑ k ∈ discreteSymmInterval m N ∩ ({0, 1} : Finset ℤ),
              |(u + v) k| ^ (1 / 2 : ℝ) := by
          rw [← Finset.sum_subset Finset.inter_subset_left]
          intro k _ hnot
          simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at hnot
          have hk0 : k ≠ 0 := fun h ↦ hnot ⟨‹_›, Or.inl h⟩
          have hk1 : k ≠ 1 := fun h ↦ hnot ⟨‹_›, Or.inr h⟩
          simp [u, v, Pi.single_eq_of_ne hk0, Pi.single_eq_of_ne hk1]
        rw [hsupp]
        calc ∑ k ∈ discreteSymmInterval m N ∩ ({0, 1} : Finset ℤ),
              |(u + v) k| ^ (1 / 2 : ℝ)
            ≤ ∑ k ∈ ({0, 1} : Finset ℤ), |(u + v) k| ^ (1 / 2 : ℝ) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦
                Real.rpow_nonneg (abs_nonneg _) _
          _ = 2 := by
              rw [Finset.sum_pair (by omega)]
              simp [u, v]
              norm_num
      calc (∑ k ∈ discreteSymmInterval m N, |(u + v) k| ^ (1 / 2 : ℝ)) ^ (1 / (1 / 2 : ℝ))
          ≤ (2 : ℝ) ^ (1 / (1 / 2 : ℝ)) :=
            Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
              hsum_le (by norm_num)
        _ = 4 := by norm_num
    · have h01 := ofReal_localOrliczMorreyNorm_le_enorm φ Φ (u + v) 0 1
      rw [localOrliczMorreyNorm_rpow_eq hp] at h01
      have hIcc : discreteSymmInterval 0 1 = ({-1, 0, 1} : Finset ℤ) := by decide
      rw [hIcc] at h01
      have hval : (∑ k ∈ ({-1, 0, 1} : Finset ℤ), |(u + v) k| ^ (1 / 2 : ℝ)) ^
          (1 / (1 / 2 : ℝ)) = 4 := by
        simp [u, v]
        norm_num
      rwa [hval] at h01
  have huv_norm : discreteOrliczMorreyNorm φ Φ (u + v) = 4 := by
    rw [discreteOrliczMorreyNorm_def, huv_enorm, ENNReal.toReal_ofReal (by norm_num)]
  have hu_mem : MemDiscreteOrliczMorrey φ Φ u := by
    rw [memDiscreteOrliczMorrey_iff]
    have h := hu_norm
    rw [discreteOrliczMorreyNorm_def] at h
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.toReal_top] at h
    norm_num at h
  have hv_mem : MemDiscreteOrliczMorrey φ Φ v := by
    rw [memDiscreteOrliczMorrey_iff]
    have h := hv_norm
    rw [discreteOrliczMorreyNorm_def] at h
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.toReal_top] at h
    norm_num at h
  have huv_mem : MemDiscreteOrliczMorrey φ Φ (u + v) := by
    rw [memDiscreteOrliczMorrey_iff, huv_enorm]
    exact ENNReal.ofReal_lt_top
  refine ⟨hu_mem, hv_mem, huv_mem, hu_norm, hv_norm, huv_norm, ?_⟩
  linarith

/-- Non-membership witness (Subsection 3.3): the constant sequence `k ↦ 1` does not belong to
`ℓ_{φ, Φ_s}` for `φ(n) = n` and `Φ_s(t) = t ^ (1 / 2)`. -/
theorem not_memDiscreteOrliczMorrey_const_one_half :
    ¬ MemDiscreteOrliczMorrey (fun n : ℕ ↦ (n : ℝ)) (fun t : ℝ ↦ t ^ (1 / 2 : ℝ))
      (fun _ : ℤ ↦ (1 : ℝ)) := by
  intro h
  obtain ⟨N, hN⟩ := exists_nat_gt
    (discreteOrliczMorreyNorm (fun n : ℕ ↦ (n : ℝ)) (fun t : ℝ ↦ t ^ (1 / 2 : ℝ))
      (fun _ : ℤ ↦ (1 : ℝ)))
  have hle := localOrliczMorreyNorm_le_norm h 0 N
  rw [localOrliczMorreyNorm_rpow_eq (by norm_num)] at hle
  have hsum : ∑ k ∈ discreteSymmInterval 0 N, |(fun _ : ℤ ↦ (1 : ℝ)) k| ^ (1 / 2 : ℝ) =
      ((2 * N + 1 : ℕ) : ℝ) := by
    simp [card_discreteSymmInterval]
  rw [hsum, show (1 / (1 / 2 : ℝ)) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at hle
  have hM1 : (1 : ℝ) ≤ ((2 * N + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * N + 1)
  have hMN : (N : ℝ) < ((2 * N + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : N < 2 * N + 1)
  nlinarith

/-- Non-normability of the bundled space `DiscreteOrliczMorreySpace (1 / 2) φ Φ` for
`φ(n) = n` and `Φ(t) = t ^ (1 / 2)`: it is not a `1`-quasi-normed (i.e. normed) space. -/
theorem not_isQuasiNorm_one_discreteOrliczMorreySpace_half :
    let _ : Fact (IsMorreyWeight (fun n : ℕ ↦ (n : ℝ))) := ⟨isMorreyWeight_natCast⟩
    let _ : Fact (IsSYoungFunction (1 / 2) (fun t : ℝ ↦ t ^ (1 / 2 : ℝ))) :=
      ⟨isSYoungFunction_rpow_of_pos_le_one (by norm_num) (by norm_num)⟩
    ¬ NormedSpace.IsQuasiNorm ℝ
      (DiscreteOrliczMorreySpace (1 / 2) (fun n : ℕ ↦ (n : ℝ))
        (fun t : ℝ ↦ t ^ (1 / 2 : ℝ))) 1 := by
  intro _ _ h
  obtain ⟨hu, hv, _, hu_norm, hv_norm, huv_norm, _⟩ :=
    not_norm_triangle_discreteOrliczMorreyNorm
  have htri := h.norm_add_le
    ⟨Pi.single (M := fun _ : ℤ ↦ ℝ) 0 1, hu⟩
    ⟨Pi.single (M := fun _ : ℤ ↦ ℝ) 1 1, hv⟩
  rw [DiscreteOrliczMorreySpace.norm_def, DiscreteOrliczMorreySpace.norm_def,
    DiscreteOrliczMorreySpace.norm_def, DiscreteOrliczMorreySpace.coe_add,
    DiscreteOrliczMorreySpace.coe_mk, DiscreteOrliczMorreySpace.coe_mk] at htri
  linarith

/-- Unconditional joint-hypothesis non-vacuity witness for Theorems 3.7 and 3.8 on the concrete
non-degenerate, non-normable space `(s = 1 / 2, φ(n) = n, Φ(t) = t ^ (1 / 2))`. -/
theorem witness_quasiBanach_nonNormable_half :
    let φ : ℕ → ℝ := fun n ↦ (n : ℝ)
    let Φ : ℝ → ℝ := fun t ↦ t ^ (1 / 2 : ℝ)
    let _ : Fact (IsMorreyWeight φ) := ⟨isMorreyWeight_natCast⟩
    let _ : Fact (IsSYoungFunction (1 / 2) Φ) :=
      ⟨isSYoungFunction_rpow_of_pos_le_one (by norm_num) (by norm_num)⟩
    IsMorreyWeight φ ∧ IsSYoungFunction (1 / 2) Φ ∧
      Nontrivial (DiscreteOrliczMorreySpace (1 / 2) φ Φ) ∧
      NormedSpace.IsQuasiNorm ℝ (DiscreteOrliczMorreySpace (1 / 2) φ Φ)
        ((2 : ℝ) ^ (1 / (1 / 2 : ℝ))) ∧
      NormedSpace.IsQuasiComplete (DiscreteOrliczMorreySpace (1 / 2) φ Φ) ∧
      ¬ NormedSpace.IsQuasiNorm ℝ (DiscreteOrliczMorreySpace (1 / 2) φ Φ) 1 := by
  intro φ Φ _ _
  exact ⟨isMorreyWeight_natCast, isSYoungFunction_rpow_of_pos_le_one (by norm_num) (by norm_num),
    inferInstance, DiscreteOrliczMorreySpace.isQuasiNorm (1 / 2) φ Φ,
    isQuasiComplete_discreteOrliczMorreySpace (1 / 2) φ Φ,
    not_isQuasiNorm_one_discreteOrliczMorreySpace_half⟩

/-! ### Reduction to Classical Discrete Orlicz-Morrey Spaces ($s = 1$) -/

/-- When `s = 1` (i.e. `Φ` is a convex Young function), `‖·‖_{ℓ_{φ, Φ}}` satisfies the exact
triangle inequality `‖x + y‖ ≤ ‖x‖ + ‖y‖`, reducing `ℓ_{φ, Φ_s}` to the classical discrete
Orlicz-Morrey Banach space `ℓ_{φ, Φ}`. -/
theorem discreteOrliczMorreyNorm_add_le_of_isYoungFunction {φ : ℕ → ℝ} {Φ : ℝ → ℝ}
    (hφ : IsMorreyWeight φ) (hΦ : IsYoungFunction Φ) {x y : ℤ → ℝ}
    (hx : MemDiscreteOrliczMorrey φ Φ x) (hy : MemDiscreteOrliczMorrey φ Φ y) :
    discreteOrliczMorreyNorm φ Φ (x + y) ≤
      discreteOrliczMorreyNorm φ Φ x + discreteOrliczMorreyNorm φ Φ y := by
  have hΦ1 := hΦ.isSYoungFunction_one
  have hloc : ∀ (m : ℤ) (N : ℕ),
      localOrliczMorreyNorm φ Φ (x + y) m N ≤
        localOrliczMorreyNorm φ Φ x m N + localOrliczMorreyNorm φ Φ y m N := by
    intro m N
    set X : ℝ := localOrliczMorreyNorm φ Φ x m N
    set Y : ℝ := localOrliczMorreyNorm φ Φ y m N
    have hX0 : 0 ≤ X := localOrliczMorreyNorm_nonneg φ Φ x m N
    have hY0 : 0 ≤ Y := localOrliczMorreyNorm_nonneg φ Φ y m N
    rcases eq_or_lt_of_le hX0 with hX_eq | hX_pos
    · have hX_zero : localOrliczMorreyNorm φ Φ x m N = 0 := hX_eq.symm
      rw [← hX_eq, zero_add]
      have hsum0 := (localOrliczMorreySum_mul_eq_zero_iff_norm_eq_zero hφ hΦ1 x m N zero_lt_one).2
        hX_zero
      rw [mul_eq_zero,
        or_iff_right (div_pos (hφ.pos N) (by rw [card_discreteSymmInterval]; positivity)).ne']
        at hsum0
      have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
        hΦ1.nonneg (mul_nonneg zero_le_one (abs_nonneg _))).1 hsum0
      have hx_zero : ∀ k ∈ discreteSymmInterval m N, x k = 0 := fun k hk ↦ by
        have h0' := (hΦ1.eq_zero_iff (mul_nonneg zero_le_one (abs_nonneg (x k)))).1 (hterm k hk)
        simpa using h0'
      have hnorm_eq : localOrliczMorreyNorm φ Φ (x + y) m N = localOrliczMorreyNorm φ Φ y m N := by
        rw [localOrliczMorreyNorm_def, localOrliczMorreyNorm_def]
        congr 2; ext b; simp only [and_congr_right_iff]; intro _
        have hsum_eq : ∑ k ∈ discreteSymmInterval m N, Φ (|(x + y) k| / b) =
            ∑ k ∈ discreteSymmInterval m N, Φ (|y k| / b) :=
          Finset.sum_congr rfl fun k hk ↦ by simp [hx_zero k hk]
        simp only [localOrliczMorreySum_def, hsum_eq]
      exact hnorm_eq.le
    · rcases eq_or_lt_of_le hY0 with hY_eq | hY_pos
      · have hY_zero : localOrliczMorreyNorm φ Φ y m N = 0 := hY_eq.symm
        rw [← hY_eq, add_zero]
        have hsum0 :=
          (localOrliczMorreySum_mul_eq_zero_iff_norm_eq_zero hφ hΦ1 y m N zero_lt_one).2 hY_zero
        rw [mul_eq_zero,
          or_iff_right (div_pos (hφ.pos N) (by rw [card_discreteSymmInterval]; positivity)).ne']
          at hsum0
        have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
          hΦ1.nonneg (mul_nonneg zero_le_one (abs_nonneg _))).1 hsum0
        have hy_zero : ∀ k ∈ discreteSymmInterval m N, y k = 0 := fun k hk ↦ by
          have h0' := (hΦ1.eq_zero_iff (mul_nonneg zero_le_one (abs_nonneg (y k)))).1 (hterm k hk)
          simpa using h0'
        have hnorm_eq :
            localOrliczMorreyNorm φ Φ (x + y) m N = localOrliczMorreyNorm φ Φ x m N := by
          rw [localOrliczMorreyNorm_def, localOrliczMorreyNorm_def]
          congr 2; ext b; simp only [and_congr_right_iff]; intro _
          have hsum_eq : ∑ k ∈ discreteSymmInterval m N, Φ (|(x + y) k| / b) =
              ∑ k ∈ discreteSymmInterval m N, Φ (|x k| / b) :=
            Finset.sum_congr rfl fun k hk ↦ by simp [hy_zero k hk]
          simp only [localOrliczMorreySum_def, hsum_eq]
        exact hnorm_eq.le
      · have hXY_pos : 0 < X + Y := add_pos hX_pos hY_pos
        have hab : X / (X + Y) + Y / (X + Y) = 1 := by rw [← add_div, div_self hXY_pos.ne']
        refine localOrliczMorreyNorm_le_of_sum_le_one φ Φ (x + y) m N hXY_pos ?_
        have hpoint : ∀ k ∈ discreteSymmInterval m N,
            Φ (|(x + y) k| / (X + Y)) ≤
              (X / (X + Y)) * Φ (|x k| / X) + (Y / (X + Y)) * Φ (|y k| / Y) := fun k _ ↦ by
          have habs : |(x + y) k| / (X + Y) ≤
              (X / (X + Y)) * (|x k| / X) + (Y / (X + Y)) * (|y k| / Y) := by
            calc |(x + y) k| / (X + Y) ≤ (|x k| + |y k|) / (X + Y) :=
                  div_le_div_of_nonneg_right (abs_add_le (x k) (y k)) hXY_pos.le
              _ = (X / (X + Y)) * (|x k| / X) + (Y / (X + Y)) * (|y k| / Y) := by
                  field_simp [hX_pos.ne', hY_pos.ne', hXY_pos.ne']
          have hconv :
              Φ ((X / (X + Y)) * (|x k| / X) + (Y / (X + Y)) * (|y k| / Y)) ≤
                (X / (X + Y)) * Φ (|x k| / X) + (Y / (X + Y)) * Φ (|y k| / Y) := by
            simpa only [smul_eq_mul] using
              hΦ.1.2 (mem_Ici.2 (div_nonneg (abs_nonneg (x k)) hX_pos.le))
                (mem_Ici.2 (div_nonneg (abs_nonneg (y k)) hY_pos.le))
                (div_nonneg hX_pos.le hXY_pos.le) (div_nonneg hY_pos.le hXY_pos.le) hab
          exact (hΦ1.monotoneOn (mem_Ici.2 (div_nonneg (abs_nonneg _) hXY_pos.le))
            (mem_Ici.2 (by positivity)) habs).trans hconv
        have hX_sum := localOrliczMorreySum_div_norm_le_one hφ hΦ1 x m N hX_pos.ne'
        have hY_sum := localOrliczMorreySum_div_norm_le_one hφ hΦ1 y m N hY_pos.ne'
        rw [localOrliczMorreySum_def]
        calc (φ (2 * N + 1) / ((discreteSymmInterval m N).card : ℝ)) *
              ∑ k ∈ discreteSymmInterval m N, Φ (|(x + y) k| / (X + Y))
            ≤ (φ (2 * N + 1) / ((discreteSymmInterval m N).card : ℝ)) *
                ∑ k ∈ discreteSymmInterval m N,
                  ((X / (X + Y)) * Φ (|x k| / X) + (Y / (X + Y)) * Φ (|y k| / Y)) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpoint)
                (div_nonneg (hφ.nonneg N) (Nat.cast_nonneg _))
          _ = (X / (X + Y)) * localOrliczMorreySum φ Φ x m N X +
                (Y / (X + Y)) * localOrliczMorreySum φ Φ y m N Y := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
                localOrliczMorreySum_def, localOrliczMorreySum_def]
              ring
          _ ≤ (X / (X + Y)) * 1 + (Y / (X + Y)) * 1 :=
              add_le_add (mul_le_mul_of_nonneg_left hX_sum (div_nonneg hX_pos.le hXY_pos.le))
                (mul_le_mul_of_nonneg_left hY_sum (div_nonneg hY_pos.le hXY_pos.le))
          _ = 1 := by linarith
  have henorm_le : discreteOrliczMorreyENorm φ Φ (x + y) ≤
      discreteOrliczMorreyENorm φ Φ x + discreteOrliczMorreyENorm φ Φ y := by
    refine iSup₂_le fun m N ↦ ?_
    calc ENNReal.ofReal (localOrliczMorreyNorm φ Φ (x + y) m N)
        ≤ ENNReal.ofReal (localOrliczMorreyNorm φ Φ x m N + localOrliczMorreyNorm φ Φ y m N) :=
          ENNReal.ofReal_le_ofReal (hloc m N)
      _ = ENNReal.ofReal (localOrliczMorreyNorm φ Φ x m N) +
            ENNReal.ofReal (localOrliczMorreyNorm φ Φ y m N) :=
          ENNReal.ofReal_add (localOrliczMorreyNorm_nonneg φ Φ x m N)
            (localOrliczMorreyNorm_nonneg φ Φ y m N)
      _ ≤ discreteOrliczMorreyENorm φ Φ x + discreteOrliczMorreyENorm φ Φ y :=
          add_le_add (ofReal_localOrliczMorreyNorm_le_enorm φ Φ x m N)
            (ofReal_localOrliczMorreyNorm_le_enorm φ Φ y m N)
  calc discreteOrliczMorreyNorm φ Φ (x + y)
      ≤ (discreteOrliczMorreyENorm φ Φ x + discreteOrliczMorreyENorm φ Φ y).toReal :=
        ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hx.ne, hy.ne⟩) henorm_le
    _ = discreteOrliczMorreyNorm φ Φ x + discreteOrliczMorreyNorm φ Φ y :=
        ENNReal.toReal_add hx.ne hy.ne

/-- Classical norm reduction ($s = 1$): when `Φ` is a Young function,
`DiscreteOrliczMorreySpace 1 φ Φ` is a `1`-quasi-normed (i.e. normed) vector space over `ℝ`. -/
theorem isNorm_discreteOrliczMorreySpace_one (φ : ℕ → ℝ) (Φ : ℝ → ℝ)
    [hφ : Fact (IsMorreyWeight φ)] [hΦ : Fact (IsYoungFunction Φ)] :
    let _ : Fact (IsSYoungFunction 1 Φ) := ⟨hΦ.out.isSYoungFunction_one⟩
    NormedSpace.IsQuasiNorm ℝ (DiscreteOrliczMorreySpace 1 φ Φ) 1 := by
  intro _
  have hqn := DiscreteOrliczMorreySpace.isQuasiNorm 1 φ Φ
  refine ⟨le_rfl, hqn.norm_nonneg, hqn.norm_eq_zero, hqn.norm_smul, fun x y ↦ ?_⟩
  rw [one_mul]
  exact discreteOrliczMorreyNorm_add_le_of_isYoungFunction hφ.out hΦ.out x.mem' y.mem'

/-- Classical Banach reduction ($s = 1$): when `Φ` is a Young function,
`DiscreteOrliczMorreySpace 1 φ Φ` is a `1`-quasi-normed (normed) vector space and is
sequentially quasi-complete. -/
theorem isBanach_discreteOrliczMorreySpace_one (φ : ℕ → ℝ) (Φ : ℝ → ℝ)
    [hφ : Fact (IsMorreyWeight φ)] [hΦ : Fact (IsYoungFunction Φ)] :
    let _ : Fact (IsSYoungFunction 1 Φ) := ⟨hΦ.out.isSYoungFunction_one⟩
    NormedSpace.IsQuasiNorm ℝ (DiscreteOrliczMorreySpace 1 φ Φ) 1 ∧
      NormedSpace.IsQuasiComplete (DiscreteOrliczMorreySpace 1 φ Φ) := by
  intro _
  exact ⟨isNorm_discreteOrliczMorreySpace_one φ Φ,
    isQuasiComplete_discreteOrliczMorreySpace 1 φ Φ⟩

/-- Unconditional joint-hypothesis non-vacuity witness for the classical `$s = 1$` Banach
reduction with `φ(n) = n` and `Φ(t) = t ^ (2 : ℝ)`. -/
theorem witness_banach_classical_sq :
    let φ : ℕ → ℝ := fun n ↦ (n : ℝ)
    let Φ : ℝ → ℝ := fun t ↦ t ^ (2 : ℝ)
    let _ : Fact (IsMorreyWeight φ) := ⟨isMorreyWeight_natCast⟩
    let _ : Fact (IsSYoungFunction 1 Φ) :=
      ⟨(isYoungFunction_rpow_of_one_le (by norm_num)).isSYoungFunction_one⟩
    IsMorreyWeight φ ∧ IsYoungFunction Φ ∧
      Nontrivial (DiscreteOrliczMorreySpace 1 φ Φ) ∧
      NormedSpace.IsQuasiNorm ℝ (DiscreteOrliczMorreySpace 1 φ Φ) 1 ∧
      NormedSpace.IsQuasiComplete (DiscreteOrliczMorreySpace 1 φ Φ) := by
  intro φ Φ _ _
  let _ : Fact (IsYoungFunction Φ) := ⟨isYoungFunction_rpow_of_one_le (by norm_num)⟩
  exact ⟨isMorreyWeight_natCast, isYoungFunction_rpow_of_one_le (by norm_num), inferInstance,
    isNorm_discreteOrliczMorreySpace_one φ Φ,
    isQuasiComplete_discreteOrliczMorreySpace 1 φ Φ⟩

end Papers.arxiv_2511_04004
