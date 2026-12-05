module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Halyun Jeong, Deanna Needell, Chi-Hao Wu,
   "A federated Kaczmarz algorithm", arXiv:2505.09061v1, https://arxiv.org/abs/2505.09061v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_09061.Algorithms
public import Papers.arxiv_2505_09061.SphereGeometry

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Probability.Kernel.Composition.CompMap

/-!
# Convergence of Federated Kaczmarz and Hard-Thresholding Algorithm

This module completes the theoretical analysis of *A federated Kaczmarz algorithm*
(`arXiv:2505.09061`) by establishing linear expected-squared-error convergence in all three main
regimes alongside the hard-thresholding federated Kaczmarz variant:

1. **Algorithm 2 (`\label{algorithm3}`)**: hard thresholding $T_s$ onto the $s$ largest-magnitude
   coordinates, its sparsity, norm-contraction, best $s$-sparse approximation, and Borel
   measurability properties, together with the Markov transition kernel and path law for
   thresholded FedRK.
2. **Theorem 1 (`\label{introthm2}`)**: geometric convergence of Algorithm 1 with finitely many
   local Strohmer–Vershynin RK steps ($\tau \ge 1$) and a single server iteration ($\tau_g = 1$)
   via a uniform-subset double-counting identity.
3. **Repaired Lemma 2 (`\label{mainlem2}`) and Theorem 2 (`\label{introthm1}`)**: diagonal
   decay rate $g_N(x, x) \le \beta < 1$ on $\bigcup_s K_{s,\varepsilon}$ for
   $0 < \varepsilon \le \sqrt{2}$ and global geometric convergence of Algorithm 1 at $\tau = \infty$
   for every $\tau_g \ge 1$ on overdetermined homogeneous systems.
4. **Corollary 1 (`\label{introcor1}`)**: extension of exact-projection convergence to arbitrary
   (possibly underdetermined) consistent linear systems, proving geometric decay of
   $\mathbb{E}\|X^{(t)} - P_C X^{(0)}\|^2 \le \beta^t \|P_{C^\perp} X^{(0)}\|^2 \le$
   $\beta^t \|X^{(0)}\|^2$.

## Main declarations

* `FedKaczmarz.hardThresholdSupport`, `FedKaczmarz.hardThreshold`,
  `FedKaczmarz.fedRKThresholdKernel`, `FedKaczmarz.fedRKThresholdChainLaw`: hard thresholding
  operator $T_s$ and Markov transition kernel / path law for **Algorithm 2** (`\label{algorithm3}`).
* `FedKaczmarz.sum_uniformCardSubsetPMF_client_avg`,
  `FedKaczmarz.fedRK_strohmerVershynin_converges`: uniform-subset double-counting identity and
  finite-$\tau$, $\tau_g = 1$ linear convergence (`Theorem` `\label{introthm2}`).
* `FedKaczmarz.pair_mem_decayDomain_singleton_of_mem_avoidingSubspaceSphereSet`,
  `FedKaczmarz.fedRKCardAvg_diagonal_lt_one_of_avoiding`: repaired diagonal version of
  `\label{mainlem2}`.
* `FedKaczmarz.fedRK_exactProj_converges_of_iInf_eq_bot`,
  `FedKaczmarz.fedRK_exactProj_converges_of_isOverdeterminedZero`: exact-projection
  ($\tau = \infty$) convergence for arbitrary $\tau_g \ge 1$ (`Theorem` `\label{introthm1}`).
* `FedKaczmarz.fedRK_exactProj_underdetermined_converges`,
  `FedKaczmarz.fedRK_exactProj_underdetermined_converges_matrix`: orthogonal decomposition and
  convergence onto $\bigcap_{i=1}^M C_i$ for general systems (`Corollary` `\label{introcor1}`).

## Source correspondence

`sn-article.tex`:
* `\label{algorithm3}`: `FedKaczmarz.hardThreshold`, `FedKaczmarz.fedRKThresholdKernel`,
  `FedKaczmarz.fedRKThresholdChainLaw`.
* `\label{introthm2}`: `FedKaczmarz.fedRK_strohmerVershynin_converges`.
* `\label{mainlem2}`: `FedKaczmarz.fedRKCardAvg_diagonal_lt_one_of_avoiding`.
* `\label{introthm1}`: `FedKaczmarz.fedRK_exactProj_converges_of_iInf_eq_bot`,
  `FedKaczmarz.fedRK_exactProj_converges_of_isOverdeterminedZero`.
* `\label{introcor1}`: `FedKaczmarz.fedRK_exactProj_underdetermined_converges`,
  `FedKaczmarz.fedRK_exactProj_underdetermined_converges_matrix`.

-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal InnerProductSpace Matrix.Norms.Frobenius

namespace Papers.arxiv_2505_09061.FedKaczmarz

/-! ### 1. Hard thresholding operator and Algorithm 2 (`\label{algorithm3}`) -/

section HardThresholding

private def magnitudeBeats {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (j i : Fin n) : Prop :=
  |x i| < |x j| ∨ (|x i| = |x j| ∧ j < i)

private lemma magnitudeBeats_trans {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} {a b c : Fin n}
    (hab : magnitudeBeats x a b) (hbc : magnitudeBeats x b c) : magnitudeBeats x a c := by
  rcases hab with hlt | ⟨heq, hij⟩ <;> rcases hbc with hlt' | ⟨heq', hjk⟩
  · exact Or.inl (hlt'.trans hlt)
  · exact Or.inl (heq'.symm ▸ hlt)
  · exact Or.inl (heq ▸ hlt')
  · exact Or.inr ⟨heq'.trans heq, hij.trans hjk⟩

private lemma magnitudeBeats_irrefl {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (a : Fin n) :
    ¬ magnitudeBeats x a a := by
  rintro (h | ⟨_, h⟩) <;> exact lt_irrefl _ h

private lemma magnitudeBeats_trichotomy {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) {a b : Fin n}
    (hab : a ≠ b) : magnitudeBeats x a b ∨ magnitudeBeats x b a := by
  rcases lt_trichotomy |x a| |x b| with hlt | heq | hgt
  · exact Or.inr (Or.inl hlt)
  · rcases lt_trichotomy a b with ha | rfl | hb
    · exact Or.inl (Or.inr ⟨heq.symm, ha⟩)
    · exact (hab rfl).elim
    · exact Or.inr (Or.inr ⟨heq, hb⟩)
  · exact Or.inl (Or.inl hgt)

private def magnitudeRank {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) : ℕ := by
  classical exact (Finset.univ.filter fun j : Fin n ↦ magnitudeBeats x j i).card

private lemma magnitudeRank_lt_of_beats {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} {a b : Fin n}
    (h : magnitudeBeats x a b) : magnitudeRank x a < magnitudeRank x b := by
  classical
  have hsub : (Finset.univ.filter fun j : Fin n ↦ magnitudeBeats x j a) ⊆
      (Finset.univ.filter fun j : Fin n ↦ magnitudeBeats x j b) := by
    intro j hj
    rw [Finset.mem_filter] at hj ⊢
    exact ⟨Finset.mem_univ j, magnitudeBeats_trans hj.2 h⟩
  refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset hsub).mpr ?_)
  exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, h⟩,
    fun ha ↦ magnitudeBeats_irrefl x a (Finset.mem_filter.mp ha).2⟩

private lemma magnitudeRank_injective {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    Function.Injective (magnitudeRank x) := by
  intro a b hab
  by_contra hne
  rcases magnitudeBeats_trichotomy x hne with h | h
  · exact (magnitudeRank_lt_of_beats h).ne hab
  · exact (magnitudeRank_lt_of_beats h).ne hab.symm

private lemma magnitudeRank_lt_n {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    magnitudeRank x i < n := by
  classical
  have hsub :
      (Finset.univ.filter fun j : Fin n ↦ magnitudeBeats x j i) ⊆ Finset.univ.erase i := by
    intro j hj
    rw [Finset.mem_filter] at hj
    refine Finset.mem_erase.mpr ⟨fun hji ↦ magnitudeBeats_irrefl x i (hji ▸ hj.2),
      Finset.mem_univ j⟩
  have hle : (Finset.univ.filter fun j : Fin n ↦ magnitudeBeats x j i).card ≤
      (Finset.univ.erase i).card := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin] at hle
  have hpos : 0 < n := Fin.pos i
  dsimp only [magnitudeRank]
  omega

/-- Index support selected by the hard-thresholding operator $T_s$ at sparsity level `s`: the
`min s n` coordinates with largest magnitudes (breaking ties canonically toward smaller indices). -/
def hardThresholdSupport {n : ℕ} (s : ℕ) (x : EuclideanSpace ℝ (Fin n)) : Finset (Fin n) := by
  classical exact Finset.univ.filter fun i : Fin n ↦ magnitudeRank x i < s

private lemma magnitudeRank_eq_card {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    magnitudeRank x i = (by classical exact (Finset.univ.filter fun j : Fin n ↦
      |x i| < |x j| ∨ (|x i| = |x j| ∧ j < i)).card) := by
  classical
  dsimp only [magnitudeRank]
  congr 1
  ext j
  rw [Finset.mem_filter, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, magnitudeBeats]

/-- Definitional expansion of `FedKaczmarz.hardThresholdSupport`. -/
theorem hardThresholdSupport_def {n : ℕ} (s : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    hardThresholdSupport s x =
      by classical exact Finset.univ.filter fun i : Fin n ↦
        (Finset.univ.filter fun j : Fin n ↦
          |x i| < |x j| ∨ (|x i| = |x j| ∧ j < i)).card < s := by
  ext i
  rw [hardThresholdSupport, Finset.mem_filter, Finset.mem_filter, magnitudeRank_eq_card]

/-- Membership criterion for `FedKaczmarz.hardThresholdSupport`. -/
@[simp, grind =]
theorem mem_hardThresholdSupport_iff {n : ℕ} {s : ℕ} {x : EuclideanSpace ℝ (Fin n)} {i : Fin n} :
    i ∈ hardThresholdSupport s x ↔
      (by classical exact (Finset.univ.filter fun j : Fin n ↦
        |x i| < |x j| ∨ (|x i| = |x j| ∧ j < i)).card) < s := by
  rw [hardThresholdSupport, Finset.mem_filter, magnitudeRank_eq_card]
  exact and_iff_right (Finset.mem_univ i)

/-- Every coordinate inside `hardThresholdSupport s x` has magnitude at least every coordinate
outside `hardThresholdSupport s x`. -/
theorem abs_le_of_mem_hardThresholdSupport {n : ℕ} {s : ℕ} {x : EuclideanSpace ℝ (Fin n)}
    {i j : Fin n} (hi : i ∈ hardThresholdSupport s x) (hj : j ∉ hardThresholdSupport s x) :
    |x j| ≤ |x i| := by
  classical
  have hri : magnitudeRank x i < s := by simpa [hardThresholdSupport] using hi
  have hrj : s ≤ magnitudeRank x j := by simpa [hardThresholdSupport] using hj
  have hlt : magnitudeRank x i < magnitudeRank x j := lt_of_lt_of_le hri hrj
  by_contra hnot
  push Not at hnot
  have hbeat : magnitudeBeats x j i := Or.inl hnot
  exact hlt.not_gt (magnitudeRank_lt_of_beats hbeat)

/-- Exact cardinality `(hardThresholdSupport s x).card = min s n`. -/
theorem card_hardThresholdSupport_eq {n : ℕ} (s : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    (hardThresholdSupport s x).card = min s n := by
  classical
  let f : Fin n → Fin n := fun i ↦ ⟨magnitudeRank x i, magnitudeRank_lt_n x i⟩
  have hf_inj : Function.Injective f := fun a b hab ↦
    magnitudeRank_injective x (congrArg Fin.val hab)
  have hf_bij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hf_inj, rfl⟩
  have himg : (hardThresholdSupport s x).image f = Finset.univ.filter fun k : Fin n ↦ k.1 < s := by
    ext k
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      hardThresholdSupport]
    refine ⟨?_, fun hk ↦ ?_⟩
    · rintro ⟨i, hi, rfl⟩
      exact hi
    · obtain ⟨i, hi⟩ := hf_bij.2 k
      exact ⟨i, by simpa [f, ← hi] using hk, hi⟩
  have hcard1 : (hardThresholdSupport s x).card =
      ((hardThresholdSupport s x).image f).card := (Finset.card_image_of_injective _ hf_inj).symm
  rw [hcard1, himg]
  let g : Fin (min s n) ↪ Fin n :=
    ⟨fun k ↦ ⟨k.1, lt_of_lt_of_le k.2 (min_le_right s n)⟩, fun a b hab ↦
      Fin.ext (by simpa using congrArg Fin.val hab)⟩
  have himg2 : Finset.univ.map g = Finset.univ.filter fun k : Fin n ↦ k.1 < s := by
    ext k
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_filter, g]
    refine ⟨?_, fun hk ↦ ⟨⟨k.1, lt_min hk k.2⟩, Fin.ext rfl⟩⟩
    rintro ⟨a, rfl⟩
    exact lt_of_lt_of_le a.2 (min_le_left s n)
  rw [← himg2, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- Hard thresholding operator `T_s : ℝ^n → ℝ^n` orthogonally projecting `x` onto the coordinates
in `hardThresholdSupport s x`. -/
def hardThreshold {n : ℕ} (s : ℕ) (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦ if i ∈ hardThresholdSupport s x then x i else 0

/-- Definitional expansion of `FedKaczmarz.hardThreshold`. -/
theorem hardThreshold_def {n : ℕ} (s : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    hardThreshold s x = WithLp.toLp 2 fun i ↦ if i ∈ hardThresholdSupport s x then x i else 0 := by
  rfl

/-- Coordinate evaluation of `FedKaczmarz.hardThreshold`. -/
@[simp, grind =]
theorem hardThreshold_apply {n : ℕ} (s : ℕ) (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    hardThreshold s x i = if i ∈ hardThresholdSupport s x then x i else 0 := by rfl

/-- The number of nonzero entries of `hardThreshold s x` is at most `min s n` (hence `≤ s`). -/
theorem card_supp_hardThreshold_le {n : ℕ} (s : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    (Finset.univ.filter fun i : Fin n ↦ hardThreshold s x i ≠ 0).card ≤ min s n := by
  classical
  have hsub : (Finset.univ.filter fun i : Fin n ↦ hardThreshold s x i ≠ 0) ⊆
      hardThresholdSupport s x := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hardThreshold_apply] at hi
    by_contra hnot
    simp [hnot] at hi
  exact (Finset.card_le_card hsub).trans_eq (card_hardThresholdSupport_eq s x)

/-- Norm nonexpansiveness `‖hardThreshold s x‖ ≤ ‖x‖`. -/
theorem norm_hardThreshold_le {n : ℕ} (s : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    ‖hardThreshold s x‖ ≤ ‖x‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [hardThreshold_apply]
  split_ifs
  · exact le_rfl
  · simp [sq_nonneg]

/-- Best `s`-sparse Euclidean approximation property: for any `z ∈ ℝ^n` with at most `s` nonzero
entries, `‖x - hardThreshold s x‖ ≤ ‖x - z‖`. -/
theorem norm_sub_hardThreshold_le_of_card_le {n : ℕ} (s : ℕ) (x z : EuclideanSpace ℝ (Fin n))
    (hz : (Finset.univ.filter fun i : Fin n ↦ z i ≠ 0).card ≤ s) :
    ‖x - hardThreshold s x‖ ≤ ‖x - z‖ := by
  classical
  let S := hardThresholdSupport s x
  let T := Finset.univ.filter fun i : Fin n ↦ z i ≠ 0
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq]
  have hS_card : S.card = min s n := card_hardThresholdSupport_eq s x
  have hT_le_n : T.card ≤ n := (Finset.card_le_univ T).trans_eq (Fintype.card_fin n)
  have hTS : T.card ≤ S.card := by
    rw [hS_card]
    exact le_min hz hT_le_n
  have h_lhs : ∑ i : Fin n, (x - hardThreshold s x) i ^ 2 = ∑ i ∈ Finset.univ \ S, (x i) ^ 2 := by
    have hsplit := Finset.sum_sdiff (Finset.subset_univ S) (f := fun i : Fin n ↦
      (x - hardThreshold s x) i ^ 2)
    have h0 : ∑ i ∈ S, (x - hardThreshold s x) i ^ 2 = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by simp [S, hi]
    have h1 : ∑ i ∈ Finset.univ \ S, (x - hardThreshold s x) i ^ 2 =
        ∑ i ∈ Finset.univ \ S, (x i) ^ 2 :=
      Finset.sum_congr rfl fun i hi ↦ by
        simp [S, (Finset.mem_sdiff.mp hi).2]
    linarith
  have h_rhs : ∑ i ∈ Finset.univ \ T, (x i) ^ 2 ≤ ∑ i : Fin n, (x - z) i ^ 2 := by
    calc ∑ i ∈ Finset.univ \ T, (x i) ^ 2
        = ∑ i ∈ Finset.univ \ T, (x - z) i ^ 2 := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hzi : z i = 0 := by
            by_contra hne
            exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
          simp [hzi]
      _ ≤ ∑ i : Fin n, (x - z) i ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.sdiff_subset) fun _ _ _ ↦ sq_nonneg _
  have hdiff : ∑ i ∈ T \ S, (x i) ^ 2 ≤ ∑ j ∈ S \ T, (x j) ^ 2 := by
    by_cases hne : (T \ S).Nonempty
    · obtain ⟨i₀, hi₀, hi₀_max⟩ := Finset.exists_max_image (T \ S) (fun i ↦ (x i) ^ 2) hne
      have hcard_diff : (T \ S).card ≤ (S \ T).card := by
        have h1 := Finset.card_sdiff_add_card_inter T S
        have h2 := Finset.card_sdiff_add_card_inter S T
        rw [Finset.inter_comm] at h2
        omega
      have hSne : (S \ T).Nonempty :=
        Finset.card_pos.mp (lt_of_lt_of_le (Finset.card_pos.mpr hne) hcard_diff)
      have hle : ∀ j ∈ S \ T, (x i₀) ^ 2 ≤ (x j) ^ 2 := fun j hj ↦ by
        have hjS : j ∈ S := (Finset.mem_sdiff.mp hj).1
        have hi₀S : i₀ ∉ S := (Finset.mem_sdiff.mp hi₀).2
        exact sq_le_sq.mpr (abs_le_of_mem_hardThresholdSupport hjS hi₀S)
      calc ∑ i ∈ T \ S, (x i) ^ 2
          ≤ ∑ _i ∈ T \ S, (x i₀) ^ 2 := Finset.sum_le_sum fun i hi ↦ hi₀_max i hi
        _ = ((T \ S).card : ℝ) * (x i₀) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((S \ T).card : ℝ) * (x i₀) ^ 2 :=
            mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard_diff) (sq_nonneg _)
        _ = ∑ _j ∈ S \ T, (x i₀) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ j ∈ S \ T, (x j) ^ 2 := Finset.sum_le_sum hle
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
      exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hS_decomp : ∑ i ∈ Finset.univ \ S, (x i) ^ 2 =
      ∑ i ∈ Finset.univ \ (S ∪ T), (x i) ^ 2 + ∑ i ∈ T \ S, (x i) ^ 2 := by
    have hunion : Finset.univ \ S = (Finset.univ \ (S ∪ T)) ∪ (T \ S) := by
      ext i; simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_univ, true_and]; tauto
    have hdisj : Disjoint (Finset.univ \ (S ∪ T)) (T \ S) := by
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_univ, true_and, not_or] at hi1 hi2
      exact hi1.2 hi2.1
    rw [hunion, Finset.sum_union hdisj]
  have hT_decomp : ∑ i ∈ Finset.univ \ T, (x i) ^ 2 =
      ∑ i ∈ Finset.univ \ (S ∪ T), (x i) ^ 2 + ∑ j ∈ S \ T, (x j) ^ 2 := by
    have hunion : Finset.univ \ T = (Finset.univ \ (S ∪ T)) ∪ (S \ T) := by
      ext i; simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_univ, true_and]; tauto
    have hdisj : Disjoint (Finset.univ \ (S ∪ T)) (S \ T) := by
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_univ, true_and, not_or] at hi1 hi2
      exact hi1.1 hi2.1
    rw [hunion, Finset.sum_union hdisj]
  linarith

/-- Measurability of `FedKaczmarz.hardThreshold s`. -/
@[fun_prop]
theorem measurable_hardThreshold {n : ℕ} (s : ℕ) :
    Measurable (hardThreshold (n := n) s) := by
  classical
  have hcoord : ∀ i : Fin n, Measurable fun x : EuclideanSpace ℝ (Fin n) ↦ x i := fun i ↦
    (EuclideanSpace.proj i).continuous.measurable
  have hci : ∀ i : Fin n, Continuous fun x : EuclideanSpace ℝ (Fin n) ↦ |x i| := fun i ↦
    continuous_abs.comp (EuclideanSpace.proj i).continuous
  have hbeat : ∀ i j : Fin n,
      MeasurableSet {x : EuclideanSpace ℝ (Fin n) | magnitudeBeats x j i} := by
    intro i j
    have hlt : MeasurableSet {x : EuclideanSpace ℝ (Fin n) | |x i| < |x j|} :=
      (isOpen_lt (hci i) (hci j)).measurableSet
    have heq : MeasurableSet {x : EuclideanSpace ℝ (Fin n) | |x i| = |x j|} :=
      (isClosed_eq (hci i) (hci j)).measurableSet
    by_cases hji : j < i
    · convert hlt.union heq using 1
      ext x
      simp [magnitudeBeats, hji]
    · convert hlt using 1
      ext x
      simp [magnitudeBeats, hji]
  have hrank : ∀ i : Fin n, Measurable fun x : EuclideanSpace ℝ (Fin n) ↦ magnitudeRank x i := by
    intro i
    have heq : (fun x : EuclideanSpace ℝ (Fin n) ↦ magnitudeRank x i) =
        fun x ↦ ∑ j : Fin n, if magnitudeBeats x j i then 1 else 0 := by
      ext x
      dsimp only [magnitudeRank]
      rw [Finset.card_filter]
    rw [heq]
    exact Finset.measurable_sum Finset.univ fun j _ ↦
      Measurable.ite (hbeat i j) measurable_const measurable_const
  have hmem : ∀ i : Fin n,
      MeasurableSet {x : EuclideanSpace ℝ (Fin n) | i ∈ hardThresholdSupport s x} := by
    intro i
    have heq : {x : EuclideanSpace ℝ (Fin n) | i ∈ hardThresholdSupport s x} =
        {x : EuclideanSpace ℝ (Fin n) | magnitudeRank x i < s} := by
      ext x
      rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq]
      dsimp only [hardThresholdSupport]
      rw [Finset.mem_filter]
      exact and_iff_right (Finset.mem_univ i)
    rw [heq]
    exact measurableSet_lt (hrank i) measurable_const
  have hfun : (hardThreshold (n := n) s) =
      (EuclideanSpace.equiv (Fin n) ℝ).symm ∘
        fun x i ↦ if i ∈ hardThresholdSupport s x then x i else 0 := by
    ext x i
    rfl
  rw [hfun]
  refine (EuclideanSpace.equiv (Fin n) ℝ).symm.continuous.measurable.comp ?_
  exact measurable_pi_iff.mpr fun i ↦ Measurable.ite (hmem i) (hcoord i) measurable_const

/-- One-round Markov transition kernel of hard-thresholded FedRK: one FedRK round followed by
hard thresholding `hardThreshold s`. -/
def fedRKThresholdKernel {M n : ℕ} (μS : PMF (Finset (Fin M)))
    (κloc : (i : Fin M) → Kernel (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (τ_g s : ℕ) : Kernel (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) :=
  (fedRKKernel μS κloc τ_g).map (hardThreshold s)

/-- Definitional expansion of `FedKaczmarz.fedRKThresholdKernel`. -/
theorem fedRKThresholdKernel_def {M n : ℕ} (μS : PMF (Finset (Fin M)))
    (κloc : (i : Fin M) → Kernel (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    (τ_g s : ℕ) :
    fedRKThresholdKernel μS κloc τ_g s = (fedRKKernel μS κloc τ_g).map (hardThreshold s) := by rfl

/-- `FedKaczmarz.fedRKThresholdKernel` is a Markov kernel when every client kernel is a Markov
kernel. -/
instance isMarkovKernel_fedRKThresholdKernel {M n : ℕ} (μS : PMF (Finset (Fin M)))
    (κloc : (i : Fin M) → Kernel (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    [∀ i, IsMarkovKernel (κloc i)] (τ_g s : ℕ) :
    IsMarkovKernel (fedRKThresholdKernel μS κloc τ_g s) :=
  Kernel.IsMarkovKernel.map _ (measurable_hardThreshold s)

/-- Path law on `ℕ → EuclideanSpace ℝ (Fin n)` of hard-thresholded FedRK started at `x₀`. -/
def fedRKThresholdChainLaw {M n : ℕ} (μS : PMF (Finset (Fin M)))
    (κloc : (i : Fin M) → Kernel (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    [∀ i, IsMarkovKernel (κloc i)] (τ_g s : ℕ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    Measure (ℕ → EuclideanSpace ℝ (Fin n)) :=
  TauCeti.Probability.markovChainLaw (Measure.dirac x₀) (fedRKThresholdKernel μS κloc τ_g s)

/-- Definitional expansion of `FedKaczmarz.fedRKThresholdChainLaw`. -/
theorem fedRKThresholdChainLaw_def {M n : ℕ} (μS : PMF (Finset (Fin M)))
    (κloc : (i : Fin M) → Kernel (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    [∀ i, IsMarkovKernel (κloc i)] (τ_g s : ℕ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    fedRKThresholdChainLaw μS κloc τ_g s x₀ =
      TauCeti.Probability.markovChainLaw (Measure.dirac x₀)
        (fedRKThresholdKernel μS κloc τ_g s) := by rfl

/-- `FedKaczmarz.fedRKThresholdChainLaw` is a probability measure. -/
instance isProbabilityMeasure_fedRKThresholdChainLaw {M n : ℕ} (μS : PMF (Finset (Fin M)))
    (κloc : (i : Fin M) → Kernel (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    [∀ i, IsMarkovKernel (κloc i)] (τ_g s : ℕ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    IsProbabilityMeasure (fedRKThresholdChainLaw μS κloc τ_g s x₀) := by
  rw [fedRKThresholdChainLaw_def]
  infer_instance

/-- Every step of `fedRKThresholdKernel` is almost surely `min s n`-sparse and norm-nonexpansive
relative to `0` when local kernels are exact projections. -/
theorem ae_supp_and_norm_le_fedRKThresholdKernel_exactProj {M n : ℕ}
    (μS : PMF (Finset (Fin M))) (C : Fin M → Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (τ_g s : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    ∀ᵐ z ∂(fedRKThresholdKernel μS (exactProjKernels C) τ_g s x),
      (Finset.univ.filter fun i : Fin n ↦ z i ≠ 0).card ≤ min s n ∧ ‖z‖ ≤ ‖x‖ := by
  classical
  have hmeas : MeasurableSet {z : EuclideanSpace ℝ (Fin n) |
      (Finset.univ.filter fun i : Fin n ↦ z i ≠ 0).card ≤ min s n ∧ ‖z‖ ≤ ‖x‖} := by
    have hm1 : MeasurableSet {z : EuclideanSpace ℝ (Fin n) |
        (Finset.univ.filter fun i : Fin n ↦ z i ≠ 0).card ≤ min s n} := by
      have hmcard : Measurable fun z : EuclideanSpace ℝ (Fin n) ↦
          (Finset.univ.filter fun i : Fin n ↦ z i ≠ 0).card := by
        have heq : (fun z : EuclideanSpace ℝ (Fin n) ↦
              (Finset.univ.filter fun i : Fin n ↦ z i ≠ 0).card) =
            fun z ↦ ∑ i : Fin n, if z i ≠ 0 then 1 else 0 := by
          ext z; simp [Finset.card_filter]
        rw [heq]
        exact Finset.measurable_sum Finset.univ fun i _ ↦
          Measurable.ite
            (isClosed_eq (EuclideanSpace.proj i).continuous continuous_const).measurableSet.compl
            measurable_const measurable_const
      exact measurableSet_le hmcard measurable_const
    exact hm1.inter (isClosed_le continuous_norm continuous_const).measurableSet
  rw [fedRKThresholdKernel_def, Kernel.map_apply _ (measurable_hardThreshold s),
    ae_map_iff (measurable_hardThreshold s).aemeasurable hmeas]
  filter_upwards [ae_norm_le_fedRKKernel_exactProj μS C τ_g x] with w hw
  exact ⟨card_supp_hardThreshold_le s w, (norm_hardThreshold_le s w).trans hw⟩

end HardThresholding

/-! ### 2. Double-counting identity and Theorem 1 (`\label{introthm2}`) -/

section Theorem1FiniteTau

private lemma choose_pred_div_choose_mul {M N : ℕ} (hN₁ : 1 ≤ N) (hNM : N ≤ M) :
    (Nat.choose (M - 1) (N - 1) : ℝ) / ((Nat.choose M N : ℝ) * (N : ℝ)) = (M : ℝ)⁻¹ := by
  have hM₁ : 1 ≤ M := hN₁.trans hNM
  have hch_nat : M * Nat.choose (M - 1) (N - 1) = Nat.choose M N * N := by
    simpa [Nat.sub_add_cancel hM₁, Nat.sub_add_cancel hN₁] using
      Nat.add_one_mul_choose_eq (M - 1) (N - 1)
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hch_pos : (0 : ℝ) < Nat.choose M N := Nat.cast_pos.mpr (Nat.choose_pos hNM)
  have hch_real : (M : ℝ) * (Nat.choose (M - 1) (N - 1) : ℝ) =
      (Nat.choose M N : ℝ) * (N : ℝ) := by exact_mod_cast hch_nat
  rw [div_eq_iff (mul_ne_zero hch_pos.ne' hN_ne)]
  calc (Nat.choose (M - 1) (N - 1) : ℝ)
      = (M : ℝ)⁻¹ * ((M : ℝ) * (Nat.choose (M - 1) (N - 1) : ℝ)) := by
        rw [← mul_assoc, inv_mul_cancel₀ hM_ne, one_mul]
    _ = (M : ℝ)⁻¹ * ((Nat.choose M N : ℝ) * (N : ℝ)) := by rw [hch_real]

/-- Uniform-subset double-counting identity: averaging a uniform average over an `N`-client subset
with respect to `uniformCardSubsetPMF M N hNM` (`1 ≤ N ≤ M`) recovers the global client average. -/
theorem sum_uniformCardSubsetPMF_client_avg {M N : ℕ} (hN₁ : 1 ≤ N) (hNM : N ≤ M)
    (c : Fin M → ℝ) :
    ∑ S : Finset (Fin M),
        (uniformCardSubsetPMF M N hNM S).toReal * ((S.card : ℝ)⁻¹ * ∑ i ∈ S, c i) =
      (M : ℝ)⁻¹ * ∑ i : Fin M, c i := by
  classical
  have hsupp : ∑ S : Finset (Fin M),
        (uniformCardSubsetPMF M N hNM S).toReal * ((S.card : ℝ)⁻¹ * ∑ i ∈ S, c i) =
      ∑ S ∈ (Finset.univ : Finset (Fin M)).powersetCard N,
        ((Nat.choose M N : ℝ)⁻¹ * ((N : ℝ)⁻¹ * ∑ i ∈ S, c i)) := by
    rw [← Finset.sum_subset (Finset.subset_univ _)]
    · refine Finset.sum_congr rfl fun S hS ↦ ?_
      have hcard : S.card = N := (Finset.mem_powersetCard.mp hS).2
      rw [uniformCardSubsetPMF_toReal_of_card_eq hNM hcard, hcard]
    · intro S _ hS
      have hcard : S.card ≠ N := fun hc ↦
        hS (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hc⟩)
      have h0 : uniformCardSubsetPMF M N hNM S = 0 := by
        rw [uniformCardSubsetPMF_apply, ite_eq_right hcard]
      simp [h0]
  rw [hsupp]
  have hswap : (∑ S ∈ (Finset.univ : Finset (Fin M)).powersetCard N,
        ((Nat.choose M N : ℝ)⁻¹ * ((N : ℝ)⁻¹ * ∑ i ∈ S, c i))) =
      ∑ i : Fin M, ∑ S ∈ ((Finset.univ : Finset (Fin M)).powersetCard N).filter ({i} ⊆ ·),
        ((Nat.choose M N : ℝ)⁻¹ * ((N : ℝ)⁻¹ * c i)) := by
    simp_rw [Finset.mul_sum]
    have hinner : ∀ S ∈ (Finset.univ : Finset (Fin M)).powersetCard N,
        (∑ i ∈ S, (Nat.choose M N : ℝ)⁻¹ * ((N : ℝ)⁻¹ * c i)) =
          ∑ i : Fin M, if ({i} : Finset (Fin M)) ⊆ S then
            (Nat.choose M N : ℝ)⁻¹ * ((N : ℝ)⁻¹ * c i) else 0 := fun S _ ↦ by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext i
      simp
    rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_filter]
  rw [hswap, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hcard_filt :
      (((Finset.univ : Finset (Fin M)).powersetCard N).filter ({i} ⊆ ·)).card =
        Nat.choose (M - 1) (N - 1) := by
    simpa [Finset.card_univ, Fintype.card_fin] using
      Finset.card_filter_powersetCard_subset ({i} : Finset (Fin M)) Finset.univ N
        (Finset.subset_univ _) (by simpa using hN₁)
  rw [Finset.sum_const, hcard_filt, nsmul_eq_mul]
  have hconst : (Nat.choose (M - 1) (N - 1) : ℝ) *
      ((Nat.choose M N : ℝ)⁻¹ * ((N : ℝ)⁻¹ * c i)) =
      ((Nat.choose (M - 1) (N - 1) : ℝ) / ((Nat.choose M N : ℝ) * (N : ℝ))) * c i := by ring
  rw [hconst, choose_pred_div_choose_mul hN₁ hNM]

private lemma norm_sq_toEuclideanLin_le_frobenius {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖A.toEuclideanLin x‖ ^ 2 ≤ ‖A‖ ^ 2 * ‖x‖ ^ 2 := by
  rw [← sum_sq_inner_matrixRowVec_eq_norm_sq, frobenius_norm_sq_eq_sum_row, Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hcs : |⟪matrixRowVec A j, x⟫_ℝ| ≤ ‖matrixRowVec A j‖ * ‖x‖ := abs_real_inner_le_norm _ _
  calc ⟪matrixRowVec A j, x⟫_ℝ ^ 2
      = |⟪matrixRowVec A j, x⟫_ℝ| ^ 2 := (sq_abs _).symm
    _ ≤ (‖matrixRowVec A j‖ * ‖x‖) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) hcs 2
    _ = ‖matrixRowVec A j‖ ^ 2 * ‖x‖ ^ 2 := mul_pow _ _ 2

/-- Finite-`τ`, single-server-step (`τ_g = 1`) geometric mean-squared-error convergence of FedRK
on an overdetermined homogeneous system (`isOverdeterminedZero A`) where every client holds a
nonzero block (`A i ≠ 0`), under fixed client subset size `1 ≤ N ≤ M` and `1 ≤ τ` local
Strohmer–Vershynin RK steps: there exists `0 < β < 1` such that for every initial vector `x₀`
and every round `t`, `w ↦ ‖w t‖^2` is integrable under `fedRKChainLaw` and
`E[‖X^{(t)}‖^2] ≤ β^t ‖x₀‖^2`. -/
theorem fedRK_strohmerVershynin_converges {M n : ℕ} {m : Fin M → ℕ}
    (A : (i : Fin M) → Matrix (Fin (m i)) (Fin n) ℝ)
    (hover : isOverdeterminedZero A) (hA_ne : ∀ i : Fin M, A i ≠ 0)
    {N τ : ℕ} (hN₁ : 1 ≤ N) (hNM : N ≤ M) (hτ : 1 ≤ τ) :
    ∃ β : ℝ, 0 < β ∧ β < 1 ∧
      ∀ (x₀ : EuclideanSpace ℝ (Fin n)) (t : ℕ),
        Integrable (fun w : ℕ → EuclideanSpace ℝ (Fin n) ↦ ‖w t‖ ^ 2)
          (fedRKChainLaw (uniformCardSubsetPMF M N hNM) (clientSVRKKernels A 0 τ) 1 x₀) ∧
        ∫ w : ℕ → EuclideanSpace ℝ (Fin n), ‖w t‖ ^ 2
            ∂(fedRKChainLaw (uniformCardSubsetPMF M N hNM) (clientSVRKKernels A 0 τ) 1 x₀) ≤
          β ^ t * ‖x₀‖ ^ 2 := by
  let μS := uniformCardSubsetPMF M N hNM
  let κloc := clientSVRKKernels A 0 τ
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (lt_of_lt_of_le hN₁ hNM)
  have hμS_ne : ∀ S ∈ μS.support, S.Nonempty := fun S hS ↦ by
    have hcard : S.card = N := (mem_support_uniformCardSubsetPMF_iff hNM S).mp hS
    exact Finset.card_pos.mp (hcard ▸ hN₁)
  let φ : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦
    ‖x‖ ^ 2 - (M : ℝ)⁻¹ * ∑ i : Fin M, ‖(A i).toEuclideanLin x‖ ^ 2 / ‖A i‖ ^ 2
  have hφ_nonneg : ∀ x : EuclideanSpace ℝ (Fin n), 0 ≤ φ x := fun x ↦ by
    have hsum : (M : ℝ)⁻¹ * ∑ i : Fin M, ‖(A i).toEuclideanLin x‖ ^ 2 / ‖A i‖ ^ 2 ≤ ‖x‖ ^ 2 := by
      calc (M : ℝ)⁻¹ * ∑ i : Fin M, ‖(A i).toEuclideanLin x‖ ^ 2 / ‖A i‖ ^ 2
          ≤ (M : ℝ)⁻¹ * ∑ _i : Fin M, ‖x‖ ^ 2 := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_)
              (inv_nonneg.mpr hM_pos.le)
            have hAi_pos : 0 < ‖A i‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (hA_ne i))
            exact (div_le_iff₀ hAi_pos).mpr
              ((norm_sq_toEuclideanLin_le_frobenius (A i) x).trans_eq (mul_comm _ _))
        _ = ‖x‖ ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
              inv_mul_cancel₀ hM_pos.ne', one_mul]
    dsimp only [φ]
    linarith
  have hφ_hom : ∀ (c : ℝ) (x : EuclideanSpace ℝ (Fin n)), φ (c • x) = c ^ 2 * φ x := by
    intro c x
    dsimp only [φ]
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have hsum : ∑ i : Fin M, ‖(A i).toEuclideanLin (c • x)‖ ^ 2 / ‖A i‖ ^ 2 =
        c ^ 2 * ∑ i : Fin M, ‖(A i).toEuclideanLin x‖ ^ 2 / ‖A i‖ ^ 2 := by
      simp_rw [map_smul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, mul_div_assoc,
        ← Finset.mul_sum]
    rw [hsum]
    ring
  have hφ_lt_one : ∀ {x : EuclideanSpace ℝ (Fin n)}, ‖x‖ = 1 → φ x < 1 := by
    intro x hx
    have hx_ne : x ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hx; norm_num at hx
    have hx_not_inf : x ∉ ⨅ i : Fin M, clientSubspace (A i) := by
      rw [(isOverdeterminedZero_iff_iInf_eq_bot A).mp hover]
      exact hx_ne
    rw [Submodule.mem_iInf] at hx_not_inf
    push Not at hx_not_inf
    obtain ⟨i₀, hi₀⟩ := hx_not_inf
    have hAi₀_ne : (A i₀).toEuclideanLin x ≠ 0 := mem_clientSubspace_iff.not.mp hi₀
    have hterm_pos : 0 < ‖(A i₀).toEuclideanLin x‖ ^ 2 / ‖A i₀‖ ^ 2 :=
      div_pos (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hAi₀_ne))
        (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (hA_ne i₀)))
    have hsum_pos : 0 < ∑ i : Fin M, ‖(A i).toEuclideanLin x‖ ^ 2 / ‖A i‖ ^ 2 :=
      lt_of_lt_of_le hterm_pos (Finset.single_le_sum
        (f := fun i : Fin M ↦ ‖(A i).toEuclideanLin x‖ ^ 2 / ‖A i‖ ^ 2)
        (fun i _ ↦ div_nonneg (sq_nonneg _) (sq_nonneg _)) (Finset.mem_univ i₀))
    have hmul_pos : 0 < (M : ℝ)⁻¹ * ∑ i : Fin M, ‖(A i).toEuclideanLin x‖ ^ 2 / ‖A i‖ ^ 2 :=
      mul_pos (inv_pos.mpr hM_pos) hsum_pos
    dsimp only [φ]
    rw [hx, one_pow]
    linarith
  have h_step : ∀ (α : ℝ), (∀ x : EuclideanSpace ℝ (Fin n), ‖x‖ = 1 → φ x ≤ α) →
      ∀ x : EuclideanSpace ℝ (Fin n), ∫ w, ‖w‖ ^ 2 ∂(fedRKKernel μS κloc 1 x) ≤ α * ‖x‖ ^ 2 := by
    intro α hα x
    have h1 := integral_fedRKKernel_one_norm_sq_le A hA_ne μS hμS_ne hτ x
    have hrhs : (∑ S : Finset (Fin M), (μS S).toReal *
          ((S.card : ℝ)⁻¹ * ∑ i ∈ S, (‖x‖ ^ 2 - ‖(A i).toEuclideanLin x‖ ^ 2 / ‖A i‖ ^ 2))) =
        φ x := by
      have havg := sum_uniformCardSubsetPMF_client_avg hN₁ hNM
        fun i : Fin M ↦ ‖x‖ ^ 2 - ‖(A i).toEuclideanLin x‖ ^ 2 / ‖A i‖ ^ 2
      rw [havg]
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_sub, ← mul_assoc, inv_mul_cancel₀ hM_pos.ne', one_mul]
      dsimp only [φ]
    have hφ_le : φ x ≤ α * ‖x‖ ^ 2 := by
      by_cases hx0 : x = 0
      · subst hx0
        simp [φ]
      · have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx0
        let u := ‖x‖⁻¹ • x
        have hu : ‖u‖ = 1 := norm_smul_inv_norm hx0
        have hdecomp : x = ‖x‖ • u := by simp [u, smul_smul, mul_inv_cancel₀ hnx.ne']
        calc φ x = φ (‖x‖ • u) := by rw [← hdecomp]
          _ = ‖x‖ ^ 2 * φ u := hφ_hom ‖x‖ u
          _ ≤ ‖x‖ ^ 2 * α := mul_le_mul_of_nonneg_left (hα u hu) (sq_nonneg _)
          _ = α * ‖x‖ ^ 2 := mul_comm _ _
    exact (h1.trans_eq hrhs).trans hφ_le
  have hae : ∀ x : EuclideanSpace ℝ (Fin n), ∀ᵐ w ∂(fedRKKernel μS κloc 1 x), ‖w‖ ≤ 1 * ‖x‖ :=
    fun x ↦ by
      rw [one_mul]
      exact ae_norm_le_fedRKKernel_one μS κloc x fun i ↦ ae_norm_le_clientSVRKKernels A τ i x
  by_cases hn0 : n = 0
  · subst hn0
    refine ⟨1 / 2, by norm_num, by norm_num, fun x₀ t ↦ ?_⟩
    rw [fedRKChainLaw_def]
    exact markovChainLaw_integral_norm_sq_le_pow (fedRKKernel μS κloc 1) zero_le_one hae
      (by norm_num) (h_step (1 / 2) fun x hx ↦ by
        have h0 : x = 0 := Subsingleton.elim x 0
        rw [h0, norm_zero] at hx
        norm_num at hx) x₀ t
  · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
    have hne : ({x : EuclideanSpace ℝ (Fin n) | ‖x‖ = 1}).Nonempty :=
      ⟨EuclideanSpace.single ⟨0, hn_pos⟩ 1, by simp⟩
    have hcomp : IsCompact {x : EuclideanSpace ℝ (Fin n) | ‖x‖ = 1} :=
      (isCompact_sphere (0 : EuclideanSpace ℝ (Fin n)) 1).of_isClosed_subset
        (isClosed_eq continuous_norm continuous_const)
        (fun _ hx ↦ by simpa [Metric.mem_sphere, dist_zero_right] using hx)
    have hcont : Continuous φ := by
      refine (continuous_norm.pow 2).sub
        (continuous_const.mul (continuous_finsetSum _ fun i _ ↦ ?_))
      exact ((A i).toEuclideanLin.continuous_of_finiteDimensional.norm.pow 2).div_const _
    obtain ⟨x_max, hx_max, hx_isMax⟩ := hcomp.exists_isMaxOn hne hcont.continuousOn
    let α := max (φ x_max) (1 / 2 : ℝ)
    have hα_pos : 0 < α := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
    have hα_lt : α < 1 := max_lt (hφ_lt_one hx_max) (by norm_num)
    refine ⟨α, hα_pos, hα_lt, fun x₀ t ↦ ?_⟩
    rw [fedRKChainLaw_def]
    exact markovChainLaw_integral_norm_sq_le_pow (fedRKKernel μS κloc 1) zero_le_one hae
      hα_pos.le (h_step α fun x hx ↦ (hx_isMax hx).trans (le_max_left _ _)) x₀ t

end Theorem1FiniteTau

/-! ### 3. Repaired Lemma 2 (`\label{mainlem2}`) and Theorem 2 (`\label{introthm1}`) -/

section ExactProjOverdetermined

/-- Diagonal membership in `decayDomain C {s} ε`: if `0 < ε ≤ √2` and
`x ∈ avoidingSubspaceSphereSet C s ε`, then `(x, x)` belongs to `decayDomain C {s} ε`. -/
theorem pair_mem_decayDomain_singleton_of_mem_avoidingSubspaceSphereSet {M n : ℕ}
    {C : Fin M → Submodule ℝ (EuclideanSpace ℝ (Fin n))} {s : Fin M} {ε : ℝ}
    (hε0 : 0 < ε) (hε2 : ε ≤ Real.sqrt 2) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ avoidingSubspaceSphereSet C s ε) :
    (x, x) ∈ decayDomain C {s} ε := by
  have hx_norm : ‖x‖ = 1 := (mem_avoidingSubspaceSphereSet_iff.mp hx).1
  have hx_good : x ∈ goodSphereSet C {s} ε := by
    rw [goodSphereSet_singleton_eq]
    exact hx
  refine mem_decayDomain_iff.mpr ⟨hx_good, hx_norm, fun yStar hyStar ↦ ?_⟩
  obtain ⟨hyStar_norm, hyStar_orth⟩ := mem_orthUnitSphere_iff.mp hyStar
  have hinner_eq : ⟪x, yStar⟫_ℝ = ⟪(C s).starProjection x, yStar⟫_ℝ := by
    have h0 : ⟪subspaceResidual (C s) x, yStar⟫_ℝ = 0 := hyStar_orth s (Finset.mem_singleton_self s)
    rw [subspaceResidual_def, inner_sub_left] at h0
    linarith
  have hdist_sq : ∀ w : EuclideanSpace ℝ (Fin n), ‖w‖ = 1 →
      dist x w ^ 2 = 2 - 2 * ⟪x, w⟫_ℝ := fun w hw ↦ by
    rw [dist_eq_norm, norm_sub_sq_real, hx_norm, hw]
    ring
  have hε_sq : ε ^ 2 ≤ dist x yStar ^ 2 := by
    by_cases hp : (C s).starProjection x = 0
    · rw [hdist_sq yStar hyStar_norm, hinner_eq, hp, inner_zero_left, mul_zero, sub_zero]
      exact (pow_le_pow_left₀ hε0.le hε2 2).trans_eq (Real.sq_sqrt (by norm_num))
    · set p := (C s).starProjection x
      have hp_norm_pos : 0 < ‖p‖ := norm_pos_iff.mpr hp
      let z := ‖p‖⁻¹ • p
      have hz_mem : z ∈ C s := Submodule.smul_mem (C s) _ ((C s).starProjection_apply_mem x)
      have hz_norm : ‖z‖ = 1 := norm_smul_inv_norm hp
      have hxz_dist : ε ≤ dist x z := (mem_avoidingSubspaceSphereSet_iff.mp hx).2 z hz_mem hz_norm
      have hxz_sq : ε ^ 2 ≤ dist x z ^ 2 := pow_le_pow_left₀ hε0.le hxz_dist 2
      have hxp : ⟪x, p⟫_ℝ = ‖p‖ ^ 2 := by
        have horth : ⟪subspaceResidual (C s) x, p⟫_ℝ = 0 :=
          inner_subspaceResidual_eq_zero_of_mem (C s) x ((C s).starProjection_apply_mem x)
        rw [subspaceResidual_def, inner_sub_left] at horth
        have hself : ⟪p, p⟫_ℝ = ‖p‖ ^ 2 := real_inner_self_eq_norm_sq p
        linarith
      have hxz_inner : ⟪x, z⟫_ℝ = ‖p‖ := by
        rw [show z = ‖p‖⁻¹ • p from rfl, inner_smul_right, hxp, pow_two, ← mul_assoc,
          inv_mul_cancel₀ hp_norm_pos.ne', one_mul]
      have hpy : ⟪p, yStar⟫_ℝ ≤ ‖p‖ := by
        calc ⟪p, yStar⟫_ℝ ≤ |⟪p, yStar⟫_ℝ| := le_abs_self _
          _ ≤ ‖p‖ * ‖yStar‖ := abs_real_inner_le_norm p yStar
          _ = ‖p‖ := by rw [hyStar_norm, mul_one]
      have hin : ⟪x, yStar⟫_ℝ ≤ ⟪x, z⟫_ℝ := by linarith
      rw [hdist_sq z hz_norm] at hxz_sq
      rw [hdist_sq yStar hyStar_norm]
      linarith
  exact (Real.sqrt_le_sqrt hε_sq).trans_eq (by simp [dist_nonneg]) |>.trans_eq'
    (Real.sqrt_sq hε0.le)

/-- Diagonal fixed-cardinality decay bound: if `1 ≤ N ≤ M`, `0 < ε ≤ √2`, and
`x ∈ avoidingSubspaceSphereSet C s ε`, then the fixed-cardinality subset decay average satisfies
`fedRKCardAvg C N x x ≤ ((M : ℝ) - 1 + singletonDecayRate C s hε0) / (M : ℝ) < 1`. -/
theorem fedRKCardAvg_diagonal_lt_one_of_avoiding {M n : ℕ}
    (C : Fin M → Submodule ℝ (EuclideanSpace ℝ (Fin n))) {N : ℕ} (hN₁ : 1 ≤ N) (hNM : N ≤ M)
    {s : Fin M} {ε : ℝ} (hε0 : 0 < ε) (hε2 : ε ≤ Real.sqrt 2) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ avoidingSubspaceSphereSet C s ε) :
    let βs : ℝ := ((M : ℝ) - 1 + singletonDecayRate C s hε0) / (M : ℝ)
    βs < 1 ∧ fedRKCardAvg C N x x ≤ βs := by
  classical
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (lt_of_lt_of_le hN₁ hNM)
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN₁
  have hspec := singletonDecayRate_spec C s hε0
  have hβ_lt : ((M : ℝ) - 1 + singletonDecayRate C s hε0) / (M : ℝ) < 1 := by
    rw [div_lt_one hM_pos]
    linarith [hspec.2.1]
  refine ⟨hβ_lt, ?_⟩
  have hpair : (x, x) ∈ decayDomain C {s} ε :=
    pair_mem_decayDomain_singleton_of_mem_avoidingSubspaceSphereSet hε0 hε2 hx
  have hx_norm : ‖x‖ = 1 := (mem_avoidingSubspaceSphereSet_iff.mp hx).1
  have hx_not_Cs : x ∉ C s := notMem_subspace_of_mem_avoidingSubspaceSphereSet hε0 hx
  let P := (Finset.univ : Finset (Fin M)).powersetCard N
  let γ := ((N : ℝ) - 1) / (N : ℝ) + singletonDecayRate C s hε0 / (N : ℝ)
  have h_in_bound : ∀ S ∈ P.filter (fun S : Finset (Fin M) ↦ ({s} : Finset (Fin M)) ⊆ S),
      fedRKSubsetDecay C S x x ≤ γ := by
    intro S hS
    have hSN : S.card = N := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).2
    have hsS : s ∈ S := (Finset.mem_filter.mp hS).2 (Finset.mem_singleton_self s)
    let Sx := activeClientSet C S x
    have hsSx : s ∈ Sx := mem_activeClientSet_iff.mpr ⟨hsS, hx_not_Cs⟩
    have hSx_ne : Sx.Nonempty := ⟨s, hsSx⟩
    have hSx_pos : (0 : ℝ) < Sx.card := Nat.cast_pos.mpr (Finset.card_pos.mpr hSx_ne)
    have hSx_le : (Sx.card : ℝ) ≤ (N : ℝ) := by
      have hcard_le : Sx.card ≤ S.card := Finset.card_le_card (activeClientSet_subset C S x)
      exact_mod_cast hcard_le.trans_eq hSN
    have hE : (x, x) ∈ exceptActiveDecayDomain C Sx s ε :=
      mem_exceptActiveDecayDomain_iff.mpr ⟨hpair, fun s' hs' ↦
        (mem_activeClientSet_iff.mp hs').2⟩
    have hcov := fedRKAvg_uniform_exceptActiveDecayDomain_lt_one C hsSx hε0
    have h1 := hcov.2 x x hE
    rw [fedRKSubsetDecay_of_nonempty C hSx_ne]
    refine h1.trans ?_
    have hrewrite1 : ((Sx.card : ℝ) - 1) / (Sx.card : ℝ) +
        singletonDecayRate C s hε0 / (Sx.card : ℝ) =
        1 - (1 - singletonDecayRate C s hε0) / (Sx.card : ℝ) := by
      field_simp [hSx_pos.ne']
      ring
    have hrewrite2 : γ = 1 - (1 - singletonDecayRate C s hε0) / (N : ℝ) := by
      dsimp only [γ]
      field_simp [hN_pos.ne']
      ring
    rw [hrewrite1, hrewrite2]
    have hsub : (1 - singletonDecayRate C s hε0) / (N : ℝ) ≤
        (1 - singletonDecayRate C s hε0) / (Sx.card : ℝ) :=
      div_le_div_of_nonneg_left (sub_nonneg.mpr hspec.2.1.le) hSx_pos hSx_le
    linarith
  have h_out_bound : ∀ S ∈ P.filter (fun S : Finset (Fin M) ↦ ¬ ({s} : Finset (Fin M)) ⊆ S),
      fedRKSubsetDecay C S x x ≤ 1 := fun S _ ↦ by
    simpa [hx_norm] using fedRKSubsetDecay_le_norm_sq C S x x
  have hsplit : ∑ S ∈ P, fedRKSubsetDecay C S x x =
      ∑ S ∈ P.filter (fun S : Finset (Fin M) ↦ ({s} : Finset (Fin M)) ⊆ S),
          fedRKSubsetDecay C S x x +
        ∑ S ∈ P.filter (fun S : Finset (Fin M) ↦ ¬ ({s} : Finset (Fin M)) ⊆ S),
          fedRKSubsetDecay C S x x :=
    (Finset.sum_filter_add_sum_filter_not P
      (fun S : Finset (Fin M) ↦ ({s} : Finset (Fin M)) ⊆ S)
      fun S ↦ fedRKSubsetDecay C S x x).symm
  have hcard_in : (P.filter (fun S : Finset (Fin M) ↦ ({s} : Finset (Fin M)) ⊆ S)).card =
      Nat.choose (M - 1) (N - 1) := by
    simpa [P, Finset.card_univ, Fintype.card_fin] using
      Finset.card_filter_powersetCard_subset ({s} : Finset (Fin M)) Finset.univ N
        (Finset.subset_univ _) (by simpa using hN₁)
  have hcard_P : P.card = Nat.choose M N := by simp [P]
  have hcard_sum :
      (P.filter (fun S : Finset (Fin M) ↦ ({s} : Finset (Fin M)) ⊆ S)).card +
        (P.filter (fun S : Finset (Fin M) ↦ ¬ ({s} : Finset (Fin M)) ⊆ S)).card = P.card :=
    Finset.card_filter_add_card_filter_not (s := P)
      (fun S : Finset (Fin M) ↦ ({s} : Finset (Fin M)) ⊆ S)
  have hcard_out : (P.filter (fun S : Finset (Fin M) ↦ ¬ ({s} : Finset (Fin M)) ⊆ S)).card =
      Nat.choose M N - Nat.choose (M - 1) (N - 1) := by
    omega
  have hch_pos : (0 : ℝ) < Nat.choose M N := Nat.cast_pos.mpr (Nat.choose_pos hNM)
  have hch_le : Nat.choose (M - 1) (N - 1) ≤ Nat.choose M N := by
    rw [← hcard_in, ← hcard_P]
    exact Finset.card_filter_le _ _
  have hfrac : (Nat.choose (M - 1) (N - 1) : ℝ) / (Nat.choose M N : ℝ) = (N : ℝ) / (M : ℝ) := by
    have hch := choose_pred_div_choose_mul hN₁ hNM
    calc (Nat.choose (M - 1) (N - 1) : ℝ) / (Nat.choose M N : ℝ)
        = (N : ℝ) * ((Nat.choose (M - 1) (N - 1) : ℝ) / ((Nat.choose M N : ℝ) * (N : ℝ))) := by
          field_simp [hN_pos.ne']
      _ = (N : ℝ) * (M : ℝ)⁻¹ := by rw [hch]
      _ = (N : ℝ) / (M : ℝ) := by ring
  rw [fedRKCardAvg_def, hsplit]
  have hsum_le :
      ∑ S ∈ P.filter (fun S : Finset (Fin M) ↦ ({s} : Finset (Fin M)) ⊆ S),
          fedRKSubsetDecay C S x x +
        ∑ S ∈ P.filter (fun S : Finset (Fin M) ↦ ¬ ({s} : Finset (Fin M)) ⊆ S),
          fedRKSubsetDecay C S x x ≤
      (Nat.choose (M - 1) (N - 1) : ℝ) * γ +
        ((Nat.choose M N : ℝ) - (Nat.choose (M - 1) (N - 1) : ℝ)) * 1 := by
    have hs1 : ∑ S ∈ P.filter (fun S : Finset (Fin M) ↦ ({s} : Finset (Fin M)) ⊆ S),
          fedRKSubsetDecay C S x x ≤
        (Nat.choose (M - 1) (N - 1) : ℝ) * γ := by
      calc ∑ S ∈ P.filter (fun S : Finset (Fin M) ↦ ({s} : Finset (Fin M)) ⊆ S),
              fedRKSubsetDecay C S x x
          ≤ ∑ _S ∈ P.filter (fun S : Finset (Fin M) ↦ ({s} : Finset (Fin M)) ⊆ S), γ :=
            Finset.sum_le_sum h_in_bound
        _ = (Nat.choose (M - 1) (N - 1) : ℝ) * γ := by
            rw [Finset.sum_const, hcard_in, nsmul_eq_mul]
    have hs2 : ∑ S ∈ P.filter (fun S : Finset (Fin M) ↦ ¬ ({s} : Finset (Fin M)) ⊆ S),
          fedRKSubsetDecay C S x x ≤
        ((Nat.choose M N : ℝ) - (Nat.choose (M - 1) (N - 1) : ℝ)) * 1 := by
      calc ∑ S ∈ P.filter (fun S : Finset (Fin M) ↦ ¬ ({s} : Finset (Fin M)) ⊆ S),
              fedRKSubsetDecay C S x x
          ≤ ∑ _S ∈ P.filter (fun S : Finset (Fin M) ↦ ¬ ({s} : Finset (Fin M)) ⊆ S), (1 : ℝ) :=
            Finset.sum_le_sum h_out_bound
        _ = ((P.filter (fun S : Finset (Fin M) ↦ ¬ ({s} : Finset (Fin M)) ⊆ S)).card : ℝ) * 1 := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ = ((Nat.choose M N : ℝ) - (Nat.choose (M - 1) (N - 1) : ℝ)) * 1 := by
            rw [hcard_out, Nat.cast_sub hch_le]
    exact add_le_add hs1 hs2
  calc (Nat.choose M N : ℝ)⁻¹ * (
          ∑ S ∈ P.filter (fun S : Finset (Fin M) ↦ ({s} : Finset (Fin M)) ⊆ S),
            fedRKSubsetDecay C S x x +
          ∑ S ∈ P.filter (fun S : Finset (Fin M) ↦ ¬ ({s} : Finset (Fin M)) ⊆ S),
            fedRKSubsetDecay C S x x)
      ≤ (Nat.choose M N : ℝ)⁻¹ * ((Nat.choose (M - 1) (N - 1) : ℝ) * γ +
          ((Nat.choose M N : ℝ) - (Nat.choose (M - 1) (N - 1) : ℝ)) * 1) :=
        mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hch_pos.le)
    _ = ((Nat.choose (M - 1) (N - 1) : ℝ) / (Nat.choose M N : ℝ)) * γ +
          (1 - (Nat.choose (M - 1) (N - 1) : ℝ) / (Nat.choose M N : ℝ)) := by
        field_simp [hch_pos.ne']
    _ = ((N : ℝ) / (M : ℝ)) * γ + (1 - (N : ℝ) / (M : ℝ)) := by rw [hfrac]
    _ = ((M : ℝ) - 1 + singletonDecayRate C s hε0) / (M : ℝ) := by
        dsimp only [γ]
        field_simp [hM_pos.ne', hN_pos.ne']
        ring

/-- Exact-projection (`τ = ∞`) geometric convergence of FedRK for any overdetermined family of
linear subspaces `(⨅ i, C i) = ⊥`, fixed client subset size `1 ≤ N ≤ M`, and any `τ_g ≥ 1`
global server iterations: there exists `0 < β < 1` such that `E[‖X^{(t)}‖^2] ≤ β^t ‖x₀‖^2` for
all `x₀` and `t`. -/
theorem fedRK_exactProj_converges_of_iInf_eq_bot {M n : ℕ}
    (C : Fin M → Submodule ℝ (EuclideanSpace ℝ (Fin n))) (hC : (⨅ i : Fin M, C i) = ⊥)
    {N τ_g : ℕ} (hN₁ : 1 ≤ N) (hNM : N ≤ M) (hτg : 1 ≤ τ_g) :
    ∃ β : ℝ, 0 < β ∧ β < 1 ∧
      ∀ (x₀ : EuclideanSpace ℝ (Fin n)) (t : ℕ),
        Integrable (fun w : ℕ → EuclideanSpace ℝ (Fin n) ↦ ‖w t‖ ^ 2)
          (fedRKChainLaw (uniformCardSubsetPMF M N hNM) (exactProjKernels C) τ_g x₀) ∧
        ∫ w : ℕ → EuclideanSpace ℝ (Fin n), ‖w t‖ ^ 2
            ∂(fedRKChainLaw (uniformCardSubsetPMF M N hNM) (exactProjKernels C) τ_g x₀) ≤
          β ^ t * ‖x₀‖ ^ 2 := by
  let μS := uniformCardSubsetPMF M N hNM
  let κ := fedRKKernel μS (exactProjKernels C) τ_g
  obtain ⟨ε₀, hε₀, heq_empty⟩ := exists_pos_iInter_unitSphereSubspaceNbhd_eq_empty C hC
  let ε := min ε₀ 1
  have hε_pos : 0 < ε := lt_min hε₀ zero_lt_one
  have hε_le_two : ε ≤ Real.sqrt 2 := by
    have h1 : (1 : ℝ) ≤ Real.sqrt 2 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by norm_num)
    exact (min_le_right ε₀ 1).trans h1
  have hM_ne : M ≠ 0 := by omega
  have : NeZero M := ⟨hM_ne⟩
  obtain ⟨s_max, _, hs_max⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin M))
    (fun s ↦ ((M : ℝ) - 1 + singletonDecayRate C s hε_pos) / (M : ℝ)) Finset.univ_nonempty
  let βraw := ((M : ℝ) - 1 + singletonDecayRate C s_max hε_pos) / (M : ℝ)
  have hβraw_nonneg : 0 ≤ βraw := by
    have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast (lt_of_lt_of_le hN₁ hNM)
    have hdec := (singletonDecayRate_spec C s_max hε_pos).1
    exact div_nonneg (by linarith) (by positivity)
  have hβraw_lt : βraw < 1 := by
    have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (lt_of_lt_of_le hN₁ hNM)
    rw [div_lt_one hM_pos]
    linarith [(singletonDecayRate_spec C s_max hε_pos).2.1]
  let β := max βraw (1 / 2 : ℝ)
  have hβ_pos : 0 < β := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hβ_lt : β < 1 := max_lt hβraw_lt (by norm_num)
  have h_one_sum : ∀ x : EuclideanSpace ℝ (Fin n),
      ∑ S : Finset (Fin M), (μS S).toReal * fedRKSubsetDecay C S x x = fedRKCardAvg C N x x := by
    intro x
    rw [fedRKCardAvg_def, Finset.mul_sum, ← Finset.sum_subset (Finset.subset_univ _)]
    · refine Finset.sum_congr rfl fun S hS ↦ ?_
      rw [uniformCardSubsetPMF_toReal_of_card_eq hNM (Finset.mem_powersetCard.mp hS).2]
    · intro S _ hS
      have hcard : S.card ≠ N := fun hc ↦
        hS (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hc⟩)
      have h0 : μS S = 0 := by
        dsimp only [μS]
        rw [uniformCardSubsetPMF_apply, ite_eq_right hcard]
      simp [h0]
  have h_step : ∀ x : EuclideanSpace ℝ (Fin n), ∫ w, ‖w‖ ^ 2 ∂(κ x) ≤ β * ‖x‖ ^ 2 := by
    intro x
    have hpow := (fedRKKernel_exactProj_pow_norm_sq_le μS C hτg x).trans_eq (h_one_sum x)
    refine hpow.trans ?_
    by_cases hx0 : x = 0
    · subst hx0
      simpa using fedRKCardAvg_le_norm_sq C hNM 0 0
    · have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      let u := ‖x‖⁻¹ • x
      have hu : ‖u‖ = 1 := norm_smul_inv_norm hx0
      have hdecomp : x = ‖x‖ • u := by simp [u, smul_smul, mul_inv_cancel₀ hnx.ne']
      have hu_not_all : ¬ ∀ s : Fin M, u ∈ unitSphereSubspaceNbhd (C s) ε₀ := by
        intro hall
        have hmem : u ∈ {y : EuclideanSpace ℝ (Fin n) |
            ‖y‖ = 1 ∧ ∀ s : Fin M, y ∈ unitSphereSubspaceNbhd (C s) ε₀} := ⟨hu, hall⟩
        rw [heq_empty] at hmem
        exact hmem
      push Not at hu_not_all
      obtain ⟨s₀, hs₀⟩ := hu_not_all
      have hu_av : u ∈ avoidingSubspaceSphereSet C s₀ ε := by
        refine mem_avoidingSubspaceSphereSet_iff.mpr ⟨hu, fun z hzC hzn ↦ ?_⟩
        by_contra hlt
        push Not at hlt
        exact hs₀ (mem_unitSphereSubspaceNbhd_iff.mpr
          ⟨hu, z, hzC, hzn, hlt.trans_le (min_le_left ε₀ 1)⟩)
      have hdiag := (fedRKCardAvg_diagonal_lt_one_of_avoiding C hN₁ hNM hε_pos hε_le_two hu_av).2
      have hdiag_le : fedRKCardAvg C N u u ≤ β :=
        hdiag.trans ((hs_max s₀ (Finset.mem_univ s₀)).trans (le_max_left _ _))
      calc fedRKCardAvg C N x x = fedRKCardAvg C N (‖x‖ • u) (‖x‖ • u) := by rw [← hdecomp]
        _ = ‖x‖ ^ 2 * fedRKCardAvg C N u u := by
            rw [fedRKCardAvg_smul_left C N hnx.ne', fedRKCardAvg_smul_right]
        _ ≤ ‖x‖ ^ 2 * β := mul_le_mul_of_nonneg_left hdiag_le (sq_nonneg _)
        _ = β * ‖x‖ ^ 2 := mul_comm _ _
  have hae : ∀ x : EuclideanSpace ℝ (Fin n), ∀ᵐ w ∂(κ x), ‖w‖ ≤ 1 * ‖x‖ := fun x ↦ by
    rw [one_mul]
    exact ae_norm_le_fedRKKernel_exactProj μS C τ_g x
  refine ⟨β, hβ_pos, hβ_lt, fun x₀ t ↦ ?_⟩
  rw [fedRKChainLaw_def]
  exact markovChainLaw_integral_norm_sq_le_pow κ zero_le_one hae hβ_pos.le h_step x₀ t

/-- Exact-projection (`τ = ∞`) geometric convergence of FedRK specialized to block-partitioned
homogeneous matrices `A i ∈ ℝ^{m_i × n}` under `isOverdeterminedZero A`. -/
theorem fedRK_exactProj_converges_of_isOverdeterminedZero {M n : ℕ} {m : Fin M → ℕ}
    (A : (i : Fin M) → Matrix (Fin (m i)) (Fin n) ℝ) (hover : isOverdeterminedZero A)
    {N τ_g : ℕ} (hN₁ : 1 ≤ N) (hNM : N ≤ M) (hτg : 1 ≤ τ_g) :
    ∃ β : ℝ, 0 < β ∧ β < 1 ∧
      ∀ (x₀ : EuclideanSpace ℝ (Fin n)) (t : ℕ),
        Integrable (fun w : ℕ → EuclideanSpace ℝ (Fin n) ↦ ‖w t‖ ^ 2)
          (fedRKChainLaw (uniformCardSubsetPMF M N hNM)
            (exactProjKernels fun i ↦ clientSubspace (A i)) τ_g x₀) ∧
        ∫ w : ℕ → EuclideanSpace ℝ (Fin n), ‖w t‖ ^ 2
            ∂(fedRKChainLaw (uniformCardSubsetPMF M N hNM)
              (exactProjKernels fun i ↦ clientSubspace (A i)) τ_g x₀) ≤
          β ^ t * ‖x₀‖ ^ 2 :=
  fedRK_exactProj_converges_of_iInf_eq_bot (fun i ↦ clientSubspace (A i))
    ((isOverdeterminedZero_iff_iInf_eq_bot A).mp hover) hN₁ hNM hτg

end ExactProjOverdetermined

/-! ### 4. Corollary 1 (`\label{introcor1}`): Underdetermined Systems -/

section UnderdeterminedSystems

private lemma isMarkovKernel_pow {E : Type*} [MeasurableSpace E] (κ : Kernel E E)
    [IsMarkovKernel κ] : ∀ k : ℕ, IsMarkovKernel (κ ^ k)
  | 0 => by
    change IsMarkovKernel Kernel.id
    infer_instance
  | k + 1 => by
    have hk := isMarkovKernel_pow κ k
    rw [Kernel.pow_add, pow_one]
    exact Kernel.IsMarkovKernel.comp (κ ^ k) κ

private lemma kernel_pow_map_comm {E₁ E₂ : Type*} [MeasurableSpace E₁] [MeasurableSpace E₂]
    (κ₁ : Kernel E₁ E₁) (κ₂ : Kernel E₂ E₂) [IsMarkovKernel κ₁] [IsMarkovKernel κ₂]
    {f : E₁ → E₂} (hf : Measurable f) (hcomm : ∀ u, κ₂ (f u) = (κ₁ u).map f) (k : ℕ) (u : E₁) :
    (κ₂ ^ k) (f u) = ((κ₁ ^ k) u).map f := by
  induction k generalizing u with
  | zero =>
    change Kernel.id (f u) = (Kernel.id u).map f
    rw [Kernel.id_apply, Kernel.id_apply, Measure.map_dirac' hf]
  | succ k ih =>
    have hmk1 := isMarkovKernel_pow κ₁ k
    have hmk2 := isMarkovKernel_pow κ₂ k
    simp_rw [Kernel.pow_add, pow_one, Kernel.comp_apply]
    rw [hcomm u, Measure.bind_map hf.aemeasurable (κ₂ ^ k).measurable.aemeasurable,
      Measure.map_bind (κ₁ ^ k).measurable.aemeasurable hf.aemeasurable]
    exact Measure.bind_congr_right (ae_of_all _ fun u₁ ↦ ih u₁)

private lemma markovChainLaw_map_eval_comm {E₁ E₂ : Type*} [MeasurableSpace E₁]
    [MeasurableSpace E₂] (κ₁ : Kernel E₁ E₁) (κ₂ : Kernel E₂ E₂) [IsMarkovKernel κ₁]
    [IsMarkovKernel κ₂] {f : E₁ → E₂} (hf : Measurable f)
    (hcomm : ∀ u, κ₂ (f u) = (κ₁ u).map f) (u₀ : E₁) (t : ℕ) :
    (TauCeti.Probability.markovChainLaw (Measure.dirac (f u₀)) κ₂).map (fun w ↦ w t) =
      (TauCeti.Probability.markovChainLaw (Measure.dirac u₀) κ₁).map (fun w ↦ f (w t)) := by
  have hmk1 := isMarkovKernel_pow κ₁ t
  have hmk2 := isMarkovKernel_pow κ₂ t
  rw [Measure.markovChainLaw_map_eval, Measure.dirac_bind (κ₂ ^ t).measurable,
    kernel_pow_map_comm κ₁ κ₂ hf hcomm t u₀, ← Measure.dirac_bind (κ₁ ^ t).measurable,
    ← Measure.markovChainLaw_map_eval, Measure.map_map hf (measurable_pi_apply t)]
  rfl

private lemma fedRK_exactProj_underdetermined_transport {M d n : ℕ}
    (μS : PMF (Finset (Fin M)))
    (C' : Fin M → Submodule ℝ (EuclideanSpace ℝ (Fin d)))
    (C : Fin M → Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (e : EuclideanSpace ℝ (Fin d) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) (τ_g : ℕ)
    (hproj_comm : ∀ i u, (C i).starProjection (e u) = e ((C' i).starProjection u))
    {v : EuclideanSpace ℝ (Fin n)} (hv_mem : v ∈ ⨅ i : Fin M, C i)
    (z₀ : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    Integrable (fun w : ℕ → EuclideanSpace ℝ (Fin n) ↦ ‖w t - v‖ ^ 2)
        (fedRKChainLaw μS (exactProjKernels C) τ_g (e z₀ + v)) ∧
      ∫ w : ℕ → EuclideanSpace ℝ (Fin n), ‖w t - v‖ ^ 2
          ∂(fedRKChainLaw μS (exactProjKernels C) τ_g (e z₀ + v)) =
        ∫ w : ℕ → EuclideanSpace ℝ (Fin d), ‖w t‖ ^ 2
          ∂(fedRKChainLaw μS (exactProjKernels C') τ_g z₀) := by
  let κ := fedRKKernel μS (exactProjKernels C) τ_g
  let κ' := fedRKKernel μS (exactProjKernels C') τ_g
  have hshift_comm : ∀ x : EuclideanSpace ℝ (Fin n),
      κ (x + v) = (κ x).map (fun w ↦ w + v) := fun x ↦
    fedRKKernel_exactProj_map_add_mem_iInf μS C τ_g x hv_mem
  have hiso_comm : ∀ z : EuclideanSpace ℝ (Fin d), κ (e z) = (κ' z).map e := fun z ↦
    fedRKKernel_exactProj_map_linearIsometry μS C' C e τ_g hproj_comm z
  have hshift_meas : Measurable fun w : EuclideanSpace ℝ (Fin n) ↦ w + v :=
    measurable_id.add measurable_const
  have hlaw_shift :
      (TauCeti.Probability.markovChainLaw (Measure.dirac (e z₀ + v)) κ).map (fun w ↦ w t) =
        (TauCeti.Probability.markovChainLaw (Measure.dirac (e z₀)) κ).map
          (fun w ↦ w t + v) :=
    markovChainLaw_map_eval_comm κ κ hshift_meas hshift_comm (e z₀) t
  have hlaw_iso :
      (TauCeti.Probability.markovChainLaw (Measure.dirac (e z₀)) κ).map (fun w ↦ w t) =
        (TauCeti.Probability.markovChainLaw (Measure.dirac z₀) κ').map (fun w ↦ e (w t)) :=
    markovChainLaw_map_eval_comm κ' κ e.continuous.measurable hiso_comm z₀ t
  have hm_t : Measurable fun w : ℕ → EuclideanSpace ℝ (Fin n) ↦ w t := measurable_pi_apply t
  have hm_td : Measurable fun w : ℕ → EuclideanSpace ℝ (Fin d) ↦ w t := measurable_pi_apply t
  have hm_shift : Measurable fun w : ℕ → EuclideanSpace ℝ (Fin n) ↦ w t + v :=
    hm_t.add measurable_const
  have hm_e : Measurable fun w : ℕ → EuclideanSpace ℝ (Fin d) ↦ e (w t) :=
    e.continuous.measurable.comp hm_td
  have hpow_ae : ∀ k : ℕ, ∀ᵐ x ∂((κ ^ k) (e z₀)), ‖x‖ ≤ ‖e z₀‖ := fun k ↦ by
    induction k with
    | zero =>
      change ∀ᵐ x ∂(Kernel.id (e z₀)), ‖x‖ ≤ ‖e z₀‖
      rw [Kernel.id_apply, ae_dirac_iff
        (isClosed_le continuous_norm continuous_const).measurableSet]
    | succ k ih =>
      have hmk := isMarkovKernel_pow κ k
      rw [show k + 1 = 1 + k from Nat.add_comm k 1, Kernel.pow_add, pow_one,
        Kernel.ae_comp_iff (isClosed_le continuous_norm continuous_const).measurableSet]
      filter_upwards [ih] with y hy
      filter_upwards [ae_norm_le_fedRKKernel_exactProj μS C τ_g y] with z hz
      exact hz.trans hy
  have hpow_t : ∀ᵐ w ∂(TauCeti.Probability.markovChainLaw (Measure.dirac (e z₀)) κ),
      ‖w t‖ ≤ ‖e z₀‖ := by
    have hmk := isMarkovKernel_pow κ t
    have hae_eval : ∀ᵐ x ∂((TauCeti.Probability.markovChainLaw (Measure.dirac (e z₀)) κ).map
        fun w ↦ w t), ‖x‖ ≤ ‖e z₀‖ := by
      rw [Measure.markovChainLaw_map_eval, Measure.dirac_bind (κ ^ t).measurable]
      exact hpow_ae t
    exact ae_of_ae_map hm_t.aemeasurable hae_eval
  have h_ae_sub : ∀ᵐ w ∂(fedRKChainLaw μS (exactProjKernels C) τ_g (e z₀ + v)),
      ‖w t - v‖ ≤ ‖e z₀‖ := by
    have hmeas_sub : MeasurableSet {x : EuclideanSpace ℝ (Fin n) | ‖x - v‖ ≤ ‖e z₀‖} :=
      (isClosed_le (continuous_norm.comp (continuous_id.sub continuous_const))
        continuous_const).measurableSet
    have hpow_shift : ∀ᵐ x ∂((TauCeti.Probability.markovChainLaw (Measure.dirac (e z₀ + v)) κ).map
        fun w ↦ w t), ‖x - v‖ ≤ ‖e z₀‖ := by
      rw [hlaw_shift, ae_map_iff hm_shift.aemeasurable hmeas_sub]
      filter_upwards [hpow_t] with w hw
      simpa [add_sub_cancel_right] using hw
    rw [fedRKChainLaw_def]
    exact ae_of_ae_map hm_t.aemeasurable hpow_shift
  have hint : Integrable (fun w : ℕ → EuclideanSpace ℝ (Fin n) ↦ ‖w t - v‖ ^ 2)
      (fedRKChainLaw μS (exactProjKernels C) τ_g (e z₀ + v)) := by
    refine Integrable.of_bound (Continuous.aestronglyMeasurable (by fun_prop)) (‖e z₀‖ ^ 2) ?_
    filter_upwards [h_ae_sub] with w hw
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) hw 2
  have hcont_sub : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x - v‖ ^ 2)
      ((TauCeti.Probability.markovChainLaw (Measure.dirac (e z₀ + v)) κ).map fun w ↦ w t) :=
    Continuous.aestronglyMeasurable (by fun_prop)
  have hm_sub : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ 2)
      ((TauCeti.Probability.markovChainLaw (Measure.dirac (e z₀)) κ).map fun w ↦ w t) :=
    Continuous.aestronglyMeasurable (by fun_prop)
  refine ⟨hint, ?_⟩
  rw [fedRKChainLaw_def, fedRKChainLaw_def, ← integral_map hm_t.aemeasurable hcont_sub,
    hlaw_shift, integral_map hm_shift.aemeasurable (by rw [← hlaw_shift]; exact hcont_sub)]
  simp only [add_sub_cancel_right]
  rw [← integral_map hm_t.aemeasurable hm_sub, hlaw_iso,
    integral_map hm_e.aemeasurable (Continuous.aestronglyMeasurable (by fun_prop))]
  refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
  dsimp only
  rw [e.norm_map]

/-- Exact-projection (`τ = ∞`) geometric convergence for arbitrary (possibly underdetermined)
client subspaces `C i`, fixed subset size `1 ≤ N ≤ M`, and any `τ_g ≥ 1`: the chain converges
geometrically to the orthogonal projection `C_int.starProjection x₀` onto `C_int = ⨅ i, C i`,
with `E[‖X^{(t)} - P_{C_int} x₀‖^2] ≤ β^t ‖P_{C_int⊥} x₀‖^2 ≤ β^t ‖x₀‖^2` for some `0 < β < 1`. -/
theorem fedRK_exactProj_underdetermined_converges {M n : ℕ}
    (C : Fin M → Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    {N τ_g : ℕ} (hN₁ : 1 ≤ N) (hNM : N ≤ M) (hτg : 1 ≤ τ_g) :
    let C_int : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := ⨅ i : Fin M, C i
    ∃ β : ℝ, 0 < β ∧ β < 1 ∧
      ∀ (x₀ : EuclideanSpace ℝ (Fin n)) (t : ℕ),
        Integrable (fun w : ℕ → EuclideanSpace ℝ (Fin n) ↦ ‖w t - C_int.starProjection x₀‖ ^ 2)
          (fedRKChainLaw (uniformCardSubsetPMF M N hNM) (exactProjKernels C) τ_g x₀) ∧
        ∫ w : ℕ → EuclideanSpace ℝ (Fin n), ‖w t - C_int.starProjection x₀‖ ^ 2
            ∂(fedRKChainLaw (uniformCardSubsetPMF M N hNM) (exactProjKernels C) τ_g x₀) ≤
          β ^ t * ‖C_intᗮ.starProjection x₀‖ ^ 2 ∧
        β ^ t * ‖C_intᗮ.starProjection x₀‖ ^ 2 ≤ β ^ t * ‖x₀‖ ^ 2 := by
  dsimp only
  let μS := uniformCardSubsetPMF M N hNM
  let C_int : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := ⨅ i : Fin M, C i
  let d : ℕ := Module.finrank ℝ ↥(C_intᗮ)
  let b : OrthonormalBasis (Fin d) ℝ ↥(C_intᗮ) := stdOrthonormalBasis ℝ ↥(C_intᗮ)
  let e : EuclideanSpace ℝ (Fin d) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
    C_intᗮ.subtypeₗᵢ.comp b.repr.symm.toLinearIsometry
  let C' : Fin M → Submodule ℝ (EuclideanSpace ℝ (Fin d)) := fun i ↦ (C i).comap e.toLinearMap
  have he_mem : ∀ u : EuclideanSpace ℝ (Fin d), e u ∈ C_intᗮ := fun u ↦ (b.repr.symm u).2
  have he_surj : ∀ y ∈ C_intᗮ, ∃ u : EuclideanSpace ℝ (Fin d), e u = y := fun y hy ↦ by
    refine ⟨b.repr ⟨y, hy⟩, ?_⟩
    change ((b.repr.symm (b.repr ⟨y, hy⟩) : ↥(C_intᗮ)) : EuclideanSpace ℝ (Fin n)) = y
    simp
  have hC'_bot : (⨅ i : Fin M, C' i) = ⊥ := by
    rw [eq_bot_iff]
    intro u hu
    rw [Submodule.mem_iInf] at hu
    have he_int : e u ∈ C_int := Submodule.mem_iInf _ |>.mpr fun i ↦ hu i
    have he_0 : e u = 0 := Submodule.disjoint_def.mp C_int.orthogonal_disjoint (e u) he_int
      (he_mem u)
    rw [Submodule.mem_bot]
    exact e.injective (he_0.trans (map_zero e).symm)
  have hproj_comm : ∀ i u, (C i).starProjection (e u) = e ((C' i).starProjection u) := by
    intro i u
    have he_sub : e ((C' i).starProjection u) ∈ C i :=
      Submodule.mem_comap.mp ((C' i).starProjection_apply_mem u)
    refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero he_sub fun w hw ↦ ?_
    let w₁ := C_int.starProjection w
    let w₂ := C_intᗮ.starProjection w
    have hw₁ : w₁ ∈ C_int := C_int.starProjection_apply_mem w
    have hw₂ : w₂ ∈ C_intᗮ := C_intᗮ.starProjection_apply_mem w
    have hw_eq : w = w₁ + w₂ := by
      dsimp only [w₁, w₂]
      rw [Submodule.starProjection_orthogonal_val]
      abel
    have hdiff_orth : e u - e ((C' i).starProjection u) ∈ C_intᗮ :=
      C_intᗮ.sub_mem (he_mem u) (he_mem _)
    have h1 : ⟪e u - e ((C' i).starProjection u), w₁⟫_ℝ = 0 := by
      rw [real_inner_comm]
      exact (Submodule.mem_orthogonal C_int _).mp hdiff_orth w₁ hw₁
    obtain ⟨w', hw'⟩ := he_surj w₂ hw₂
    have hw₂_Ci : w₂ ∈ C i := by
      have hw₁_Ci : w₁ ∈ C i := Submodule.mem_iInf _ |>.mp hw₁ i
      have hsub : w₂ = w - w₁ := by
        dsimp only [w₁, w₂]
        exact C_int.starProjection_orthogonal_val w
      rw [hsub]
      exact (C i).sub_mem hw hw₁_Ci
    have hw'_mem : w' ∈ C' i := by rwa [Submodule.mem_comap, LinearIsometry.coe_toLinearMap, hw']
    have h2 : ⟪e u - e ((C' i).starProjection u), w₂⟫_ℝ = 0 := by
      rw [← hw', ← map_sub, e.inner_map_map]
      exact (C' i).starProjection_inner_eq_zero u w' hw'_mem
    rw [hw_eq, inner_add_right, h1, h2, add_zero]
  obtain ⟨β, hβ_pos, hβ_lt, hconv'⟩ :=
    fedRK_exactProj_converges_of_iInf_eq_bot C' hC'_bot hN₁ hNM hτg
  refine ⟨β, hβ_pos, hβ_lt, fun x₀ t ↦ ?_⟩
  let v := C_int.starProjection x₀
  let u₀ := C_intᗮ.starProjection x₀
  have hv_mem : v ∈ C_int := C_int.starProjection_apply_mem x₀
  obtain ⟨z₀, hz₀⟩ := he_surj u₀ (C_intᗮ.starProjection_apply_mem x₀)
  have hx₀_eq : x₀ = e z₀ + v := by
    rw [hz₀]
    dsimp only [u₀, v]
    rw [Submodule.starProjection_orthogonal_val]
    abel
  obtain ⟨hint, hint_eq⟩ := fedRK_exactProj_underdetermined_transport μS C' C e τ_g hproj_comm
    hv_mem z₀ t
  rw [← hx₀_eq] at hint hint_eq
  have hnorm_u₀ : ‖z₀‖ ^ 2 = ‖u₀‖ ^ 2 := by rw [← hz₀, e.norm_map]
  have hres_le : ‖u₀‖ ^ 2 ≤ ‖x₀‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (C_intᗮ.norm_starProjection_apply_le x₀) 2
  refine ⟨hint, ?_, mul_le_mul_of_nonneg_left hres_le (pow_nonneg hβ_pos.le t)⟩
  calc ∫ w, ‖w t - v‖ ^ 2 ∂(fedRKChainLaw μS (exactProjKernels C) τ_g x₀)
      = ∫ w, ‖w t‖ ^ 2 ∂(fedRKChainLaw μS (exactProjKernels C') τ_g z₀) := hint_eq
    _ ≤ β ^ t * ‖z₀‖ ^ 2 := (hconv' z₀ t).2
    _ = β ^ t * ‖u₀‖ ^ 2 := by rw [hnorm_u₀]

/-- Exact-projection (`τ = ∞`) convergence specialized to block-partitioned homogeneous matrices
`A i ∈ ℝ^{m_i × n}`, where `C = ker(blockStackMatrix A) = ⨅ i, clientSubspace (A i)`. -/
theorem fedRK_exactProj_underdetermined_converges_matrix {M n : ℕ} {m : Fin M → ℕ}
    (A : (i : Fin M) → Matrix (Fin (m i)) (Fin n) ℝ)
    {N τ_g : ℕ} (hN₁ : 1 ≤ N) (hNM : N ≤ M) (hτg : 1 ≤ τ_g) :
    let C : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
      LinearMap.ker (blockStackMatrix A).toEuclideanLin
    ∃ β : ℝ, 0 < β ∧ β < 1 ∧
      ∀ (x₀ : EuclideanSpace ℝ (Fin n)) (t : ℕ),
        Integrable (fun w : ℕ → EuclideanSpace ℝ (Fin n) ↦ ‖w t - C.starProjection x₀‖ ^ 2)
          (fedRKChainLaw (uniformCardSubsetPMF M N hNM)
            (exactProjKernels fun i ↦ clientSubspace (A i)) τ_g x₀) ∧
        ∫ w : ℕ → EuclideanSpace ℝ (Fin n), ‖w t - C.starProjection x₀‖ ^ 2
            ∂(fedRKChainLaw (uniformCardSubsetPMF M N hNM)
              (exactProjKernels fun i ↦ clientSubspace (A i)) τ_g x₀) ≤
          β ^ t * ‖Cᗮ.starProjection x₀‖ ^ 2 ∧
        β ^ t * ‖Cᗮ.starProjection x₀‖ ^ 2 ≤ β ^ t * ‖x₀‖ ^ 2 := by
  dsimp only
  rw [← iInf_clientSubspace_eq_ker_blockStackMatrix A]
  exact fedRK_exactProj_underdetermined_converges (fun i ↦ clientSubspace (A i)) hN₁ hNM hτg

end UnderdeterminedSystems

end Papers.arxiv_2505_09061.FedKaczmarz

end
