module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Teyssier, "Every cutoff profile is
   possible", arXiv:2509.23069, https://arxiv.org/abs/2509.23069, DOI:
   https://doi.org/10.1214/26-ejp1541. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2509.23069/README.md.
-/

public import PaperLib.Probability.MarkovChain.GroupActionMixing
public import PaperLib.Probability.MixingCutoff.Basic
public import PaperLib.RepresentationTheory.SymmetricGroup.RandomTranspositions

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.GroupTheory.SpecificGroups.Alternating

/-!
# Pseudo-Laziness for Conjugacy-Invariant Random Walks on $\mathfrak{S}_n$

This module formalizes the conjugacy-invariant Cayley-graph random walk on the symmetric group
$\mathfrak{S}_n$ whose step distribution is uniform on $\mathfrak{A}_n \cup \mathcal{C}_2^{(n)}$
(the union of the alternating group and the conjugacy class of transpositions):

1. **Support decomposition and cardinalities**: `evenPermFinset n` ($|\mathfrak{A}_n| = n! / 2$ for
   $n \ge 2$), `transpositionFinset n` ($|\mathcal{C}_2^{(n)}| = \binom{n}{2}$), and their disjoint
   union `pseudoLazySupport n`.
2. **Conjugacy-invariant Markov chain**: `pseudoLazyDist n` and `pseudoLazyMatrix n`, with
   conjugacy invariance, symmetry, row-stochasticity, uniform stationarity, and translation
   invariance of worst-case total-variation distance `pseudoLazyTvDist n`.
3. **Abrupt step-$1$ drop and slow exponential tail**:
   * at $t = 0$, $d^{(n)}(0) = 1 - 1 / n! \to 1$;
   * at $t = 1$ ($n \ge 4$), $d^{(n)}(1) = \frac{1}{2} - \binom{n}{2} / n! \to \frac{1}{2}$;
   * for all $n \ge 4$ and $t \ge 1$, exact parity-projection matrix algebra yields
     $|d^{(n)}(t) - \frac{1}{2} (1 - 2 p_n)^t| \le \frac{3}{2} p_n^t$ where
     $p_n = |\mathcal{C}_2^{(n)}| / (|\mathfrak{A}_n| + |\mathcal{C}_2^{(n)}|)$;
   * at the slow exponential scale $s_n = |\mathfrak{A}_n| / |\mathcal{C}_2^{(n)}| \sim n! / n^2$,
     $d^{(n)}(\lfloor c s_n \rfloor) \to \frac{1}{2} e^{-2c}$ for every $c > 0$, and no cutoff
     scale exists (`not_hasCutoff_pseudoLazyTvDist`).

## Main declarations

* `evenPermFinset`, `transpositionFinset`, `pseudoLazySupport`,
  `disjoint_evenPermFinset_transpositionFinset`, `card_evenPermFinset`, `card_transpositionFinset`,
  `card_pseudoLazySupport`.
* `pseudoLazyDist`, `pseudoLazyDist_inv`, `pseudoLazyDist_conj`, `isProbDist_pseudoLazyDist`,
  `pseudoLazyMatrix`, `isSymm_pseudoLazyMatrix`, `isStochasticMatrix_pseudoLazyMatrix`,
  `isStationaryMeasure_pseudoLazyMatrix_uniformDist`, `pseudoLazyTvDist`,
  `pseudoLazyTvDist_eq_tvDistVec_one`.
* `pseudoLazyTvDist_zero`, `tendsto_pseudoLazyTvDist_zero`, `pseudoLazyTvDist_one`,
  `tendsto_pseudoLazyTvDist_one`.
* `pseudoLazyOddProb`, `pseudoLazyScale`, `abs_pseudoLazyTvDist_sub_half_pow_le`,
  `tendsto_pseudoLazyTvDist_floor_scale`, `not_hasCutoff_pseudoLazyTvDist`.

## Source correspondence

`main.tex` (`arXiv:2509.23069`):
* Section 4.2 (`main.tex:831-843`, uniform walk on $\mathfrak{A}_n \cup \mathcal{C}_2^{(n)}$):
  `evenPermFinset`, `transpositionFinset`, `pseudoLazySupport`, `card_evenPermFinset`,
  `card_transpositionFinset`, `pseudoLazyDist`, `pseudoLazyDist_conj`, `pseudoLazyMatrix`,
  `pseudoLazyTvDist`, `pseudoLazyTvDist_zero`, `tendsto_pseudoLazyTvDist_zero`,
  `pseudoLazyTvDist_one`, `tendsto_pseudoLazyTvDist_one`, `pseudoLazyOddProb`, `pseudoLazyScale`,
  `abs_pseudoLazyTvDist_sub_half_pow_le`, `tendsto_pseudoLazyTvDist_floor_scale`,
  `not_hasCutoff_pseudoLazyTvDist`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2509_23069

open Filter Finset Set ProbabilityTheory
open scoped BigOperators Matrix Topology

/-! ### 1. Alternating group, transposition class, and support cardinalities -/

section Support

/-- Finset $\mathfrak{A}_n \subseteq \mathfrak{S}_n$ of even permutations on `Fin n`. -/
def evenPermFinset (n : ℕ) : Finset (Equiv.Perm (Fin n)) :=
  univ.filter fun σ ↦ Equiv.Perm.sign σ = 1

lemma evenPermFinset_def (n : ℕ) :
    evenPermFinset n = univ.filter fun σ ↦ Equiv.Perm.sign σ = 1 := rfl

@[simp, grind =]
lemma mem_evenPermFinset_iff {n : ℕ} {σ : Equiv.Perm (Fin n)} :
    σ ∈ evenPermFinset n ↔ Equiv.Perm.sign σ = 1 := by
  simp [evenPermFinset_def]

/-- Finset $\mathcal{C}_2^{(n)} \subseteq \mathfrak{S}_n$ of transpositions on `Fin n`. -/
noncomputable def transpositionFinset (n : ℕ) : Finset (Equiv.Perm (Fin n)) := by
  classical
  exact univ.filter Equiv.Perm.IsSwap

lemma transpositionFinset_def (n : ℕ) :
    transpositionFinset n = by classical exact univ.filter Equiv.Perm.IsSwap := rfl

@[simp, grind =]
lemma mem_transpositionFinset_iff {n : ℕ} {σ : Equiv.Perm (Fin n)} :
    σ ∈ transpositionFinset n ↔ σ.IsSwap := by
  classical
  simp [transpositionFinset_def]

/-- Increment support $\mathfrak{A}_n \cup \mathcal{C}_2^{(n)}$ of the pseudo-lazy random walk. -/
noncomputable def pseudoLazySupport (n : ℕ) : Finset (Equiv.Perm (Fin n)) := by
  classical
  exact evenPermFinset n ∪ transpositionFinset n

lemma pseudoLazySupport_def (n : ℕ) :
    pseudoLazySupport n = by classical exact evenPermFinset n ∪ transpositionFinset n := rfl

@[simp, grind =]
lemma mem_pseudoLazySupport_iff {n : ℕ} {σ : Equiv.Perm (Fin n)} :
    σ ∈ pseudoLazySupport n ↔ Equiv.Perm.sign σ = 1 ∨ σ.IsSwap := by
  classical
  simp [pseudoLazySupport_def]

private lemma isSwap_ne_one {α : Type*} [DecidableEq α] {σ : Equiv.Perm α} (h : σ.IsSwap) :
    σ ≠ 1 := by
  obtain ⟨x, y, hxy, rfl⟩ := h
  intro h1
  have hx := Equiv.congr_fun h1 x
  rw [Equiv.swap_apply_left, Equiv.Perm.one_apply] at hx
  exact hxy hx.symm

/-- $\mathfrak{A}_n$ and $\mathcal{C}_2^{(n)}$ are disjoint since every transposition has sign
$-1$. -/
theorem disjoint_evenPermFinset_transpositionFinset (n : ℕ) :
    Disjoint (evenPermFinset n) (transpositionFinset n) := by
  rw [Finset.disjoint_left]
  intro σ h1 h2
  have hs1 := mem_evenPermFinset_iff.mp h1
  have hs2 := (mem_transpositionFinset_iff.mp h2).sign_eq
  rw [hs1] at hs2
  exact absurd hs2 (by decide)

/-- For $n \ge 2$, $|\mathfrak{A}_n| = n! / 2$. -/
theorem card_evenPermFinset {n : ℕ} (hn : 2 ≤ n) :
    (evenPermFinset n).card = n.factorial / 2 := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  have heq : (evenPermFinset n).card = Fintype.card (alternatingGroup (Fin n)) := by
    rw [Fintype.card_of_subtype (evenPermFinset n)]
    intro σ
    rw [mem_evenPermFinset_iff, Equiv.Perm.mem_alternatingGroup]
  rw [heq, card_alternatingGroup, Fintype.card_fin]

/-- For every $n \in \mathbb{N}$, $|\mathcal{C}_2^{(n)}| = \binom{n}{2}$. -/
theorem card_transpositionFinset (n : ℕ) :
    (transpositionFinset n).card = n.choose 2 := by
  classical
  rcases eq_or_ne n 0 with rfl | hn0
  · have hemp : transpositionFinset 0 = ∅ := by
      ext σ
      rw [mem_transpositionFinset_iff]
      exact ⟨fun h ↦ by obtain ⟨x, -, -⟩ := h; exact Fin.elim0 x,
        fun h ↦ absurd h (Finset.notMem_empty σ)⟩
    rw [hemp]; rfl
  · have : NeZero n := ⟨hn0⟩
    have hsum := (TauCeti.isProbDist_randomTranspositionDist n).sum_eq_one
    have hsplit : ∑ σ : Equiv.Perm (Fin n), TauCeti.randomTranspositionDist n σ =
        1 / (n : ℝ) + ((transpositionFinset n).card : ℝ) * (2 / (n : ℝ) ^ 2) := by
      rw [← add_sum_erase univ _ (mem_univ (1 : Equiv.Perm (Fin n))),
        TauCeti.randomTranspositionDist_one]
      congr 1
      have hsub : transpositionFinset n ⊆ univ.erase 1 := fun σ hσ ↦
        mem_erase.mpr ⟨isSwap_ne_one (mem_transpositionFinset_iff.mp hσ), mem_univ σ⟩
      rw [← sum_subset hsub]
      · rw [sum_congr rfl fun σ hσ ↦
          TauCeti.randomTranspositionDist_of_isSwap (mem_transpositionFinset_iff.mp hσ),
          sum_const, nsmul_eq_mul]
      · intro σ hσ hnot
        exact TauCeti.randomTranspositionDist_eq_zero (mem_erase.mp hσ).1
          (mt mem_transpositionFinset_iff.mpr hnot)
    rw [hsplit] at hsum
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
    have hcard_real : ((transpositionFinset n).card : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
      field_simp [hn_ne] at hsum ⊢
      linarith
    have hchoose_real : ((n.choose 2 : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
      have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
      rw [Nat.choose_two_right, Nat.cast_div (Nat.even_mul_pred_self n).two_dvd (by norm_num)]
      push_cast [hn1]; ring
    exact_mod_cast hcard_real.trans hchoose_real.symm

/-- For $n \ge 2$, $|\mathfrak{A}_n \cup \mathcal{C}_2^{(n)}| = n! / 2 + \binom{n}{2}$. -/
theorem card_pseudoLazySupport {n : ℕ} (hn : 2 ≤ n) :
    (pseudoLazySupport n).card = n.factorial / 2 + n.choose 2 := by
  classical
  rw [pseudoLazySupport_def, card_union_of_disjoint (disjoint_evenPermFinset_transpositionFinset n),
    card_evenPermFinset hn, card_transpositionFinset]

lemma one_mem_pseudoLazySupport (n : ℕ) : (1 : Equiv.Perm (Fin n)) ∈ pseudoLazySupport n := by
  simp

end Support

/-! ### 2. Increment law, conjugacy invariance, and Markov transition matrix -/

section Chain

/-- Uniform probability distribution on $\mathfrak{A}_n \cup \mathcal{C}_2^{(n)}$. -/
noncomputable def pseudoLazyDist (n : ℕ) (σ : Equiv.Perm (Fin n)) : ℝ := by
  classical
  exact if σ ∈ pseudoLazySupport n then ((pseudoLazySupport n).card : ℝ)⁻¹ else 0

lemma pseudoLazyDist_def (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    pseudoLazyDist n σ = by
      classical
      exact if σ ∈ pseudoLazySupport n then ((pseudoLazySupport n).card : ℝ)⁻¹ else 0 := rfl

private lemma isSwap_inv {α : Type*} [DecidableEq α] {σ : Equiv.Perm α} :
    σ⁻¹.IsSwap ↔ σ.IsSwap := by
  refine ⟨fun ⟨x, y, hxy, h⟩ ↦ ⟨x, y, hxy, ?_⟩, fun ⟨x, y, hxy, h⟩ ↦ ⟨x, y, hxy, ?_⟩⟩
  · rw [← inv_inv σ, h, Equiv.swap_inv]
  · rw [h, Equiv.swap_inv]

private lemma conj_swap_eq {α : Type*} [DecidableEq α] (τ : Equiv.Perm α) (x y : α) :
    τ * Equiv.swap x y * τ⁻¹ = Equiv.swap (τ x) (τ y) := by
  have hinv1 : ∀ u : α, (τ⁻¹ : Equiv.Perm α) (τ u) = u := fun u ↦ by
    change (τ⁻¹ * τ) u = u; simp
  have hinv2 : ∀ u : α, τ ((τ⁻¹ : Equiv.Perm α) u) = u := fun u ↦ by
    change (τ * τ⁻¹) u = u; simp
  ext z
  change τ (Equiv.swap x y ((τ⁻¹ : Equiv.Perm α) z)) = Equiv.swap (τ x) (τ y) z
  by_cases hzx : z = τ x
  · rw [hzx, hinv1 x, Equiv.swap_apply_left, Equiv.swap_apply_left]
  · by_cases hzy : z = τ y
    · rw [hzy, hinv1 y, Equiv.swap_apply_right, Equiv.swap_apply_right]
    · have h1 : (τ⁻¹ : Equiv.Perm α) z ≠ x := fun h ↦ hzx (by rw [← h, hinv2])
      have h2 : (τ⁻¹ : Equiv.Perm α) z ≠ y := fun h ↦ hzy (by rw [← h, hinv2])
      rw [Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne hzx hzy, hinv2]

private lemma isSwap_conj {α : Type*} [DecidableEq α] (τ σ : Equiv.Perm α) :
    (τ * σ * τ⁻¹).IsSwap ↔ σ.IsSwap := by
  refine ⟨fun ⟨x, y, hxy, heq⟩ ↦ ?_, fun ⟨x, y, hxy, h⟩ ↦ ⟨τ x, τ y, τ.injective.ne hxy, ?_⟩⟩
  · refine ⟨τ⁻¹ x, τ⁻¹ y, τ⁻¹.injective.ne hxy, ?_⟩
    calc σ = τ⁻¹ * (τ * σ * τ⁻¹) * (τ⁻¹)⁻¹ := by group
      _ = τ⁻¹ * Equiv.swap x y * (τ⁻¹)⁻¹ := by rw [heq]
      _ = Equiv.swap (τ⁻¹ x) (τ⁻¹ y) := conj_swap_eq τ⁻¹ x y
  · rw [h, conj_swap_eq]

/-- `pseudoLazyDist n` is symmetric under inversion. -/
theorem pseudoLazyDist_inv (n : ℕ) (σ : Equiv.Perm (Fin n)) :
    pseudoLazyDist n σ⁻¹ = pseudoLazyDist n σ := by
  classical
  have hiff : σ⁻¹ ∈ pseudoLazySupport n ↔ σ ∈ pseudoLazySupport n := by
    rw [mem_pseudoLazySupport_iff, mem_pseudoLazySupport_iff, map_inv, inv_eq_one, isSwap_inv]
  simp only [pseudoLazyDist_def, hiff]

/-- `pseudoLazyDist n` is conjugacy-invariant on $\mathfrak{S}_n$. -/
theorem pseudoLazyDist_conj (n : ℕ) (τ σ : Equiv.Perm (Fin n)) :
    pseudoLazyDist n (τ * σ * τ⁻¹) = pseudoLazyDist n σ := by
  classical
  have hsign : Equiv.Perm.sign (τ * σ * τ⁻¹) = Equiv.Perm.sign σ := by
    rw [map_mul, map_mul, map_inv, mul_right_comm, mul_inv_cancel, one_mul]
  have hiff : τ * σ * τ⁻¹ ∈ pseudoLazySupport n ↔ σ ∈ pseudoLazySupport n := by
    rw [mem_pseudoLazySupport_iff, mem_pseudoLazySupport_iff, hsign, isSwap_conj]
  simp only [pseudoLazyDist_def, hiff]

/-- `pseudoLazyDist n` is a probability distribution on $\mathfrak{S}_n$. -/
theorem isProbDist_pseudoLazyDist (n : ℕ) : IsProbDist (pseudoLazyDist n) := by
  classical
  refine ⟨fun σ ↦ by rw [pseudoLazyDist_def]; split_ifs <;> positivity, ?_⟩
  have hcard_pos : 0 < (pseudoLazySupport n).card :=
    Finset.card_pos.mpr ⟨1, one_mem_pseudoLazySupport n⟩
  simp only [pseudoLazyDist_def]
  rw [sum_ite, sum_const, sum_const_zero, add_zero, filter_mem_eq_inter, Finset.univ_inter,
    nsmul_eq_mul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hcard_pos.ne')]

/-- Transition matrix $P_n(\sigma, \tau) = \mu_n(\sigma^{-1}\tau)$ of the uniform Cayley-graph walk
on $\mathfrak{A}_n \cup \mathcal{C}_2^{(n)}$. -/
noncomputable def pseudoLazyMatrix (n : ℕ) :
    Matrix (Equiv.Perm (Fin n)) (Equiv.Perm (Fin n)) ℝ :=
  Matrix.of fun σ τ ↦ pseudoLazyDist n (σ⁻¹ * τ)

lemma pseudoLazyMatrix_def (n : ℕ) :
    pseudoLazyMatrix n = Matrix.of fun σ τ ↦ pseudoLazyDist n (σ⁻¹ * τ) := rfl

@[simp, grind =]
lemma pseudoLazyMatrix_apply (n : ℕ) (σ τ : Equiv.Perm (Fin n)) :
    pseudoLazyMatrix n σ τ = pseudoLazyDist n (σ⁻¹ * τ) := rfl

/-- `pseudoLazyMatrix n` is symmetric. -/
theorem isSymm_pseudoLazyMatrix (n : ℕ) : (pseudoLazyMatrix n).IsSymm := by
  ext σ τ
  simp only [Matrix.transpose_apply, pseudoLazyMatrix_apply]
  rw [← pseudoLazyDist_inv, mul_inv_rev, inv_inv]

/-- `pseudoLazyMatrix n` is row-stochastic. -/
theorem isStochasticMatrix_pseudoLazyMatrix (n : ℕ) :
    IsStochasticMatrix (pseudoLazyMatrix n) := by
  refine ⟨fun σ τ ↦ (isProbDist_pseudoLazyDist n).nonneg _, fun σ ↦ ?_⟩
  simp only [pseudoLazyMatrix_apply]
  exact (Equiv.sum_comp (Equiv.mulLeft σ⁻¹) (pseudoLazyDist n)).trans
    (isProbDist_pseudoLazyDist n).sum_eq_one

/-- `uniformDist (Equiv.Perm (Fin n))` is stationary for `pseudoLazyMatrix n`. -/
theorem isStationaryMeasure_pseudoLazyMatrix_uniformDist (n : ℕ) :
    IsStationaryMeasure (pseudoLazyMatrix n) (uniformDist (Equiv.Perm (Fin n))) := by
  ext τ
  have hcol : ∑ σ : Equiv.Perm (Fin n), pseudoLazyDist n (σ⁻¹ * τ) = 1 := by
    calc ∑ σ : Equiv.Perm (Fin n), pseudoLazyDist n (σ⁻¹ * τ)
        = ∑ σ : Equiv.Perm (Fin n), pseudoLazyDist n (τ⁻¹ * σ) :=
          sum_congr rfl fun σ _ ↦ by
            rw [← pseudoLazyDist_inv n (σ⁻¹ * τ), mul_inv_rev, inv_inv]
      _ = 1 := (Equiv.sum_comp (Equiv.mulLeft τ⁻¹) (pseudoLazyDist n)).trans
          (isProbDist_pseudoLazyDist n).sum_eq_one
  change ∑ σ : Equiv.Perm (Fin n),
      uniformDist (Equiv.Perm (Fin n)) σ * pseudoLazyMatrix n σ τ =
    uniformDist (Equiv.Perm (Fin n)) τ
  simp_rw [uniformDist_apply, pseudoLazyMatrix_apply, ← mul_sum]
  rw [hcol, mul_one]

/-- Worst-case total-variation distance $d^{(n)}(t)$ of `pseudoLazyMatrix n` to stationarity. -/
noncomputable def pseudoLazyTvDist (n t : ℕ) : ℝ :=
  (pseudoLazyMatrix n).maxTvDist (uniformDist (Equiv.Perm (Fin n))) t

lemma pseudoLazyTvDist_def (n t : ℕ) :
    pseudoLazyTvDist n t =
      (pseudoLazyMatrix n).maxTvDist (uniformDist (Equiv.Perm (Fin n))) t := rfl

private lemma pseudoLazyMatrix_pow_mul_left (n : ℕ) :
    ∀ (t : ℕ) (γ σ τ : Equiv.Perm (Fin n)),
      (pseudoLazyMatrix n ^ t) (γ * σ) (γ * τ) = (pseudoLazyMatrix n ^ t) σ τ
  | 0, γ, σ, τ => by simp only [pow_zero, Matrix.one_apply, mul_left_cancel_iff]
  | t + 1, γ, σ, τ => by
      let e : Equiv.Perm (Fin n) ≃ Equiv.Perm (Fin n) :=
        ⟨fun x ↦ γ * x, fun x ↦ γ⁻¹ * x,
          fun x ↦ inv_mul_cancel_left γ x, fun x ↦ mul_inv_cancel_left γ x⟩
      change (pseudoLazyMatrix n ^ t * pseudoLazyMatrix n) (γ * σ) (γ * τ) =
        (pseudoLazyMatrix n ^ t * pseudoLazyMatrix n) σ τ
      rw [Matrix.mul_apply, Matrix.mul_apply, ← Equiv.sum_comp e]
      refine sum_congr rfl fun ρ _ ↦ ?_
      change (pseudoLazyMatrix n ^ t) (γ * σ) (γ * ρ) *
          pseudoLazyMatrix n (γ * ρ) (γ * τ) =
        (pseudoLazyMatrix n ^ t) σ ρ * pseudoLazyMatrix n ρ τ
      rw [pseudoLazyMatrix_pow_mul_left n t γ σ ρ, pseudoLazyMatrix_apply, pseudoLazyMatrix_apply,
        mul_inv_rev, mul_assoc, inv_mul_cancel_left]

/-- By left-translation invariance, `pseudoLazyTvDist n t` equals the total-variation distance from
the identity row `(pseudoLazyMatrix n ^ t) 1` to `uniformDist`. -/
theorem pseudoLazyTvDist_eq_tvDistVec_one (n t : ℕ) :
    pseudoLazyTvDist n t =
      tvDistVec ((pseudoLazyMatrix n ^ t) 1) (uniformDist (Equiv.Perm (Fin n))) := by
  have hrow (σ : Equiv.Perm (Fin n)) :
      tvDistVec ((pseudoLazyMatrix n ^ t) σ) (uniformDist (Equiv.Perm (Fin n))) =
        tvDistVec ((pseudoLazyMatrix n ^ t) 1) (uniformDist (Equiv.Perm (Fin n))) := by
    simp only [tvDistVec_apply, uniformDist_apply]
    congr 1
    rw [← Equiv.sum_comp (Equiv.mulLeft σ)]
    refine sum_congr rfl fun τ _ ↦ ?_
    dsimp [Equiv.mulLeft]
    simpa using congrArg (fun x ↦ |x - (Fintype.card (Equiv.Perm (Fin n)) : ℝ)⁻¹|)
      (pseudoLazyMatrix_pow_mul_left n t σ 1 τ)
  rw [pseudoLazyTvDist_def, Matrix.maxTvDist_eq_sup']
  refine le_antisymm (sup'_le _ _ fun σ _ ↦ (hrow σ).le) ?_
  exact le_sup'
    (fun σ ↦ tvDistVec ((pseudoLazyMatrix n ^ t) σ) (uniformDist (Equiv.Perm (Fin n))))
    (mem_univ 1)

end Chain

/-! ### 3. Step-$0$, step-$1$, parity-projection algebra, and slow exponential decay -/

section MixingBehavior

/-- Exact step-$0$ total-variation distance: $d^{(n)}(0) = 1 - 1 / n!$. -/
theorem pseudoLazyTvDist_zero (n : ℕ) :
    pseudoLazyTvDist n 0 = 1 - 1 / (n.factorial : ℝ) := by
  rw [pseudoLazyTvDist_eq_tvDistVec_one]
  let G := Equiv.Perm (Fin n)
  have hπ := isProbDist_uniformDist G
  have hle1 : uniformDist G 1 ≤ 1 := by
    rw [uniformDist_apply, Fintype.card_perm, Fintype.card_fin]
    exact inv_le_one_of_one_le₀ (by exact_mod_cast Nat.factorial_pos n)
  have herase : ∑ σ ∈ (univ : Finset G).erase 1, uniformDist G σ = 1 - uniformDist G 1 := by
    have := add_sum_erase (univ : Finset G) (uniformDist G) (mem_univ 1)
    linarith [hπ.sum_eq_one]
  have hrest : ∑ σ ∈ (univ : Finset G).erase 1,
      |((pseudoLazyMatrix n ^ 0) 1 σ) - uniformDist G σ| = 1 - uniformDist G 1 := by
    calc ∑ σ ∈ (univ : Finset G).erase 1, |((pseudoLazyMatrix n ^ 0) 1 σ) - uniformDist G σ|
        = ∑ σ ∈ (univ : Finset G).erase 1, uniformDist G σ := sum_congr rfl fun σ hσ ↦ by
            rw [pow_zero, Matrix.one_apply_ne (mem_erase.mp hσ).1.symm, zero_sub, abs_neg,
              abs_of_nonneg (hπ.nonneg σ)]
      _ = 1 - uniformDist G 1 := herase
  rw [tvDistVec_apply, ← add_sum_erase (univ : Finset G) _ (mem_univ (1 : G)), hrest]
  have h1 : |(pseudoLazyMatrix n ^ 0) 1 1 - uniformDist G 1| = 1 - uniformDist G 1 := by
    rw [pow_zero, Matrix.one_apply_eq, abs_of_nonneg (sub_nonneg.mpr hle1)]
  rw [h1, uniformDist_apply, Fintype.card_perm, Fintype.card_fin, one_div]
  ring

/-- As $n \to \infty$, $d^{(n)}(0) \to 1$. -/
theorem tendsto_pseudoLazyTvDist_zero :
    Tendsto (fun n : ℕ ↦ pseudoLazyTvDist n 0) atTop (𝓝 1) := by
  simp_rw [pseudoLazyTvDist_zero, one_div]
  have hfac : Tendsto (fun n : ℕ ↦ (n.factorial : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono Nat.self_le_factorial tendsto_id)
  simpa using tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp hfac)

private lemma choose_two_le_half_factorial {n : ℕ} (hn : 4 ≤ n) :
    n.choose 2 ≤ n.factorial / 2 := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
      have hfac : (m + 1).factorial / 2 = (m + 1) * (m.factorial / 2) := by
        have hdvd : 2 ∣ m.factorial := Nat.dvd_factorial (by omega) (by omega)
        exact Nat.mul_div_assoc (m + 1) hdvd
      have hch : (m + 1).choose 2 = m.choose 2 + m := by
        rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
      have hm_le : 6 ≤ m.choose 2 := by
        calc 6 = (4 : ℕ).choose 2 := by decide
          _ ≤ m.choose 2 := Nat.choose_mono 2 hm
      rw [hfac, hch]
      nlinarith

/-- Exact step-$1$ total-variation distance for $n \ge 4$:
$d^{(n)}(1) = \frac{1}{2} - \binom{n}{2} / n!$. -/
theorem pseudoLazyTvDist_one {n : ℕ} (hn : 4 ≤ n) :
    pseudoLazyTvDist n 1 = 1 / 2 - (n.choose 2 : ℝ) / (n.factorial : ℝ) := by
  classical
  have hn2 : 2 ≤ n := by omega
  rw [pseudoLazyTvDist_eq_tvDistVec_one, pow_one]
  set S := pseudoLazySupport n
  have hS_card : S.card = n.factorial / 2 + n.choose 2 := card_pseudoLazySupport hn2
  have h2fac : 2 * (n.factorial / 2) = n.factorial :=
    Nat.mul_div_cancel' (Nat.dvd_factorial (by omega) hn2)
  have hS_le : S.card ≤ n.factorial := by
    have := choose_two_le_half_factorial hn
    omega
  have hS_pos : 0 < (S.card : ℝ) := by
    have : 0 < S.card := Finset.card_pos.mpr ⟨1, one_mem_pseudoLazySupport n⟩
    exact_mod_cast this
  have hfac_pos : 0 < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have hinv_ge : (n.factorial : ℝ)⁻¹ ≤ (S.card : ℝ)⁻¹ :=
    (inv_le_inv₀ hfac_pos hS_pos).mpr (by exact_mod_cast hS_le)
  have hrow (τ : Equiv.Perm (Fin n)) : pseudoLazyMatrix n 1 τ =
      if τ ∈ S then (S.card : ℝ)⁻¹ else 0 := by
    simp [pseudoLazyMatrix_apply, pseudoLazyDist_def, S]
  rw [tvDistVec_apply]
  have hsum_split : ∑ τ : Equiv.Perm (Fin n),
      |pseudoLazyMatrix n 1 τ - uniformDist (Equiv.Perm (Fin n)) τ| =
      ∑ τ ∈ S, ((S.card : ℝ)⁻¹ - (n.factorial : ℝ)⁻¹) +
        ∑ τ ∈ univ \ S, (n.factorial : ℝ)⁻¹ := by
    rw [← sum_sdiff (subset_univ S), add_comm]
    congr 1
    · refine sum_congr rfl fun τ hτ ↦ ?_
      rw [hrow τ, ite_eq_left hτ, uniformDist_apply, Fintype.card_perm, Fintype.card_fin,
        abs_of_nonneg (sub_nonneg.mpr hinv_ge)]
    · refine sum_congr rfl fun τ hτ ↦ ?_
      have hnot : τ ∉ S := (mem_sdiff.mp hτ).2
      rw [hrow τ, ite_eq_right hnot, uniformDist_apply, Fintype.card_perm, Fintype.card_fin,
        zero_sub, abs_neg, abs_of_nonneg (by positivity)]
  rw [hsum_split, sum_const, sum_const, Finset.card_sdiff_of_subset (subset_univ S), card_univ,
    Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul]
  have hcast_sub : ((n.factorial - S.card : ℕ) : ℝ) = (n.factorial : ℝ) - (S.card : ℝ) :=
    Nat.cast_sub hS_le
  have hS_real : (S.card : ℝ) = (n.factorial : ℝ) / 2 + (n.choose 2 : ℝ) := by
    have hhalf : ((n.factorial / 2 : ℕ) : ℝ) = (n.factorial : ℝ) / 2 := by
      have : (2 : ℝ) * ((n.factorial / 2 : ℕ) : ℝ) = (n.factorial : ℝ) := by exact_mod_cast h2fac
      linarith
    rw [hS_card, Nat.cast_add, hhalf]
  rw [hcast_sub]
  field_simp [hS_pos.ne', hfac_pos.ne']
  rw [hS_real]
  ring

private lemma prod_three_le_factorial (m : ℕ) :
    (m + 4) * (m + 3) * (m + 2) ≤ (m + 4).factorial := by
  have h1 : (m + 4).factorial = (m + 4) * (m + 3) * (m + 2) * (m + 1).factorial := by
    rw [show m + 4 = (m + 3) + 1 by omega, Nat.factorial_succ,
      show m + 3 = (m + 2) + 1 by omega, Nat.factorial_succ,
      show m + 2 = (m + 1) + 1 by omega, Nat.factorial_succ]
    ring
  rw [h1]
  exact Nat.le_mul_of_pos_right _ (Nat.factorial_pos (m + 1))

private lemma two_mul_choose_two_le (k : ℕ) : 2 * k.choose 2 ≤ k * (k - 1) := by
  rw [Nat.choose_two_right, mul_comm]
  exact Nat.div_mul_le_self _ 2

/-- As $n \to \infty$, $d^{(n)}(1) \to 1 / 2$ (abrupt drop from $1$ to $1 / 2$ in a single step). -/
theorem tendsto_pseudoLazyTvDist_one :
    Tendsto (fun n : ℕ ↦ pseudoLazyTvDist n 1) atTop (𝓝 (1 / 2)) := by
  have hrat : Tendsto (fun n : ℕ ↦ (n.choose 2 : ℝ) / (n.factorial : ℝ)) atTop (𝓝 0) := by
    have hmaj : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) - 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hmaj
      (Eventually.of_forall fun _ ↦ by positivity) ?_
    filter_upwards [eventually_ge_atTop 4] with n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have hfac_ge := prod_three_le_factorial m
    have hch_le : 2 * (m + 4).choose 2 ≤ (m + 4) * (m + 3) := two_mul_choose_two_le (m + 4)
    have hden_pos : (0 : ℝ) < ((m + 4 : ℕ) : ℝ) - 2 := by push_cast; linarith
    have hfac_pos : (0 : ℝ) < ((m + 4).factorial : ℝ) := by positivity
    rw [div_le_div_iff₀ hfac_pos hden_pos]
    have h1 : (2 : ℝ) * (((m + 4).choose 2 : ℕ) : ℝ) ≤ (((m + 4) * (m + 3) : ℕ) : ℝ) :=
      by exact_mod_cast hch_le
    have h2 : (((m + 4) * (m + 3) * (m + 2) : ℕ) : ℝ) ≤ ((m + 4).factorial : ℝ) :=
      by exact_mod_cast hfac_ge
    push_cast at h1 h2 ⊢
    nlinarith
  have hsub : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) - (n.choose 2 : ℝ) / (n.factorial : ℝ))
      atTop (𝓝 (1 / 2)) := by
    simpa using tendsto_const_nhds.sub hrat
  refine hsub.congr' ?_
  filter_upwards [eventually_ge_atTop 4] with n hn
  exact (pseudoLazyTvDist_one hn).symm

/-- Transposition-selection probability
$p_n = |\mathcal{C}_2^{(n)}| / |\mathfrak{A}_n \cup \mathcal{C}_2^{(n)}|$. -/
noncomputable def pseudoLazyOddProb (n : ℕ) : ℝ :=
  (n.choose 2 : ℝ) / ((pseudoLazySupport n).card : ℝ)

lemma pseudoLazyOddProb_def (n : ℕ) :
    pseudoLazyOddProb n = (n.choose 2 : ℝ) / ((pseudoLazySupport n).card : ℝ) := rfl

/-- Slow exponential mixing time scale
$s_n = |\mathfrak{A}_n| / |\mathcal{C}_2^{(n)}| = (n! / 2) / \binom{n}{2}$. -/
noncomputable def pseudoLazyScale (n : ℕ) : ℝ :=
  ((n.factorial / 2 : ℕ) : ℝ) / (n.choose 2 : ℝ)

lemma pseudoLazyScale_def (n : ℕ) :
    pseudoLazyScale n = ((n.factorial / 2 : ℕ) : ℝ) / (n.choose 2 : ℝ) := rfl

private noncomputable def unifPermMat (n : ℕ) :
    Matrix (Equiv.Perm (Fin n)) (Equiv.Perm (Fin n)) ℝ :=
  Matrix.of fun _ _ ↦ (n.factorial : ℝ)⁻¹

private noncomputable def parityPermMat (n : ℕ) :
    Matrix (Equiv.Perm (Fin n)) (Equiv.Perm (Fin n)) ℝ :=
  Matrix.of fun σ τ ↦
    if Equiv.Perm.sign (σ⁻¹ * τ) = 1 then (n.factorial : ℝ)⁻¹ else -(n.factorial : ℝ)⁻¹

private noncomputable def pureSwapMat (n : ℕ) :
    Matrix (Equiv.Perm (Fin n)) (Equiv.Perm (Fin n)) ℝ := by
  classical
  exact Matrix.of fun σ τ ↦
    if σ⁻¹ * τ ∈ transpositionFinset n then (n.choose 2 : ℝ)⁻¹ else 0

private lemma pureSwapMat_stoch {n : ℕ} (hn : 2 ≤ n) :
    IsStochasticMatrix (pureSwapMat n) := by
  classical
  have hch_pos : 0 < n.choose 2 := Nat.choose_pos hn
  refine ⟨fun σ τ ↦ by simp only [pureSwapMat, Matrix.of_apply]; split_ifs <;> positivity,
    fun σ ↦ ?_⟩
  simp only [pureSwapMat, Matrix.of_apply]
  refine (Equiv.sum_comp (Equiv.mulLeft σ⁻¹)
    (fun ρ ↦ if ρ ∈ transpositionFinset n then (n.choose 2 : ℝ)⁻¹ else 0)).trans ?_
  rw [sum_ite, sum_const, sum_const_zero, add_zero, filter_mem_eq_inter, Finset.univ_inter,
    card_transpositionFinset, nsmul_eq_mul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hch_pos.ne')]

private lemma sum_sign_indicator_eq_zero {n : ℕ} (hn : 2 ≤ n) (σ : Equiv.Perm (Fin n)) :
    ∑ ρ : Equiv.Perm (Fin n),
      (if Equiv.Perm.sign (σ⁻¹ * ρ) = 1 then (1 : ℝ) else -1) = 0 := by
  refine (Equiv.sum_comp (Equiv.mulLeft σ⁻¹)
    (fun ρ : Equiv.Perm (Fin n) ↦ if Equiv.Perm.sign ρ = 1 then (1 : ℝ) else -1)).trans ?_
  rw [sum_ite, sum_const, sum_const]
  have hev : (univ.filter fun ρ : Equiv.Perm (Fin n) ↦ Equiv.Perm.sign ρ = 1).card =
      n.factorial / 2 := card_evenPermFinset hn
  have h2fac : 2 * (n.factorial / 2) = n.factorial :=
    Nat.mul_div_cancel' (Nat.dvd_factorial (by omega) hn)
  have hodd : (univ.filter fun ρ : Equiv.Perm (Fin n) ↦ ¬ Equiv.Perm.sign ρ = 1).card =
      n.factorial / 2 := by
    have htot := card_filter_add_card_filter_not
      (p := fun ρ : Equiv.Perm (Fin n) ↦ Equiv.Perm.sign ρ = 1) (s := univ)
    rw [card_univ, Fintype.card_perm, Fintype.card_fin, hev] at htot
    omega
  rw [hev, hodd]; simp

private lemma sign_inv_eq {n : ℕ} (x : Equiv.Perm (Fin n)) :
    Equiv.Perm.sign x⁻¹ = Equiv.Perm.sign x := by
  rw [map_inv]
  rcases Int.units_eq_one_or (Equiv.Perm.sign x) with h | h <;> simp [h]

private lemma sign_ind_mul {n : ℕ} (a b : Equiv.Perm (Fin n)) :
    (if Equiv.Perm.sign a = 1 then (1 : ℝ) else -1) *
      (if Equiv.Perm.sign b = 1 then (1 : ℝ) else -1) =
    (if Equiv.Perm.sign (a * b) = 1 then (1 : ℝ) else -1) := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign a) with ha | ha <;>
    rcases Int.units_eq_one_or (Equiv.Perm.sign b) with hb | hb <;>
    simp [map_mul, ha, hb]

private lemma pureSwapMat_symm (n : ℕ) (σ τ : Equiv.Perm (Fin n)) :
    pureSwapMat n σ τ = pureSwapMat n τ σ := by
  classical
  simp only [pureSwapMat, Matrix.of_apply, mem_transpositionFinset_iff]
  have heq : (σ⁻¹ * τ).IsSwap ↔ (τ⁻¹ * σ).IsSwap := by
    simpa [mul_inv_rev, inv_inv] using (isSwap_inv (σ := σ⁻¹ * τ)).symm
  simp only [heq]

private lemma mul_unifPermMat_of_stoch {n : ℕ}
    {M : Matrix (Equiv.Perm (Fin n)) (Equiv.Perm (Fin n)) ℝ} (hM : IsStochasticMatrix M) :
    M * unifPermMat n = unifPermMat n := by
  ext σ τ
  simp only [Matrix.mul_apply, unifPermMat, Matrix.of_apply, ← sum_mul, hM.row_sum σ, one_mul]

private lemma unifPermMat_mul_unifPermMat (n : ℕ) :
    unifPermMat n * unifPermMat n = unifPermMat n := by
  ext σ τ
  have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos n).ne'
  simp [Matrix.mul_apply, unifPermMat, Fintype.card_perm, hfac]

private lemma unifPermMat_mul_parityPermMat {n : ℕ} (hn : 2 ≤ n) :
    unifPermMat n * parityPermMat n = 0 := by
  ext σ τ
  simp only [Matrix.mul_apply, unifPermMat, parityPermMat, Matrix.of_apply, Matrix.zero_apply]
  have hsum : ∑ ρ : Equiv.Perm (Fin n),
      (if Equiv.Perm.sign (ρ⁻¹ * τ) = 1 then (1 : ℝ) else -1) = 0 := by
    calc ∑ ρ : Equiv.Perm (Fin n), (if Equiv.Perm.sign (ρ⁻¹ * τ) = 1 then (1 : ℝ) else -1)
        = ∑ ρ : Equiv.Perm (Fin n), (if Equiv.Perm.sign (τ⁻¹ * ρ) = 1 then (1 : ℝ) else -1) :=
          sum_congr rfl fun ρ _ ↦ by
            have h1 : Equiv.Perm.sign (ρ⁻¹ * τ) = Equiv.Perm.sign (τ⁻¹ * ρ) := by
              rw [← sign_inv_eq (ρ⁻¹ * τ), mul_inv_rev, inv_inv]
            simp only [h1]
      _ = 0 := sum_sign_indicator_eq_zero hn τ
  have hrew : ∀ ρ : Equiv.Perm (Fin n),
      (n.factorial : ℝ)⁻¹ *
        (if Equiv.Perm.sign (ρ⁻¹ * τ) = 1 then (n.factorial : ℝ)⁻¹ else -(n.factorial : ℝ)⁻¹) =
      ((n.factorial : ℝ)⁻¹ * (n.factorial : ℝ)⁻¹) *
        (if Equiv.Perm.sign (ρ⁻¹ * τ) = 1 then (1 : ℝ) else -1) := fun ρ ↦ by
    split_ifs <;> ring
  simp_rw [hrew, ← mul_sum, hsum, mul_zero]

private lemma parityPermMat_mul_unifPermMat {n : ℕ} (hn : 2 ≤ n) :
    parityPermMat n * unifPermMat n = 0 := by
  ext σ τ
  simp only [Matrix.mul_apply, unifPermMat, parityPermMat, Matrix.of_apply, Matrix.zero_apply]
  have hrew : ∀ ρ : Equiv.Perm (Fin n),
      (if Equiv.Perm.sign (σ⁻¹ * ρ) = 1 then (n.factorial : ℝ)⁻¹ else -(n.factorial : ℝ)⁻¹) *
        (n.factorial : ℝ)⁻¹ =
      ((n.factorial : ℝ)⁻¹ * (n.factorial : ℝ)⁻¹) *
        (if Equiv.Perm.sign (σ⁻¹ * ρ) = 1 then (1 : ℝ) else -1) := fun ρ ↦ by
    split_ifs <;> ring
  simp_rw [hrew, ← mul_sum, sum_sign_indicator_eq_zero hn σ, mul_zero]

private lemma parityPermMat_mul_parityPermMat (n : ℕ) :
    parityPermMat n * parityPermMat n = parityPermMat n := by
  ext σ τ
  simp only [Matrix.mul_apply, parityPermMat, Matrix.of_apply]
  have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos n).ne'
  have hterm (ρ : Equiv.Perm (Fin n)) :
      (if Equiv.Perm.sign (σ⁻¹ * ρ) = 1 then (n.factorial : ℝ)⁻¹ else -(n.factorial : ℝ)⁻¹) *
        (if Equiv.Perm.sign (ρ⁻¹ * τ) = 1 then (n.factorial : ℝ)⁻¹ else -(n.factorial : ℝ)⁻¹) =
      (n.factorial : ℝ)⁻¹ *
        (if Equiv.Perm.sign (σ⁻¹ * τ) = 1 then (n.factorial : ℝ)⁻¹ else -(n.factorial : ℝ)⁻¹) := by
    have hmul : (σ⁻¹ * ρ) * (ρ⁻¹ * τ) = σ⁻¹ * τ := by group
    have hs := sign_ind_mul (σ⁻¹ * ρ) (ρ⁻¹ * τ)
    rw [hmul] at hs
    rcases Int.units_eq_one_or (Equiv.Perm.sign (σ⁻¹ * ρ)) with h1 | h1 <;>
      rcases Int.units_eq_one_or (Equiv.Perm.sign (ρ⁻¹ * τ)) with h2 | h2
    all_goals simp only [h1, h2] at hs ⊢; split_ifs at hs ⊢ <;> norm_num at hs <;> ring
  simp_rw [hterm]
  rw [sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
    mul_inv_cancel₀ hfac, one_mul]

private lemma unifPermMat_mul_pureSwapMat {n : ℕ} (hn : 2 ≤ n) :
    unifPermMat n * pureSwapMat n = unifPermMat n := by
  ext σ τ
  simp only [Matrix.mul_apply, unifPermMat, Matrix.of_apply]
  simp_rw [pureSwapMat_symm n _ τ, ← mul_sum, (pureSwapMat_stoch hn).row_sum τ, mul_one]

private lemma parityPermMat_mul_pureSwapMat {n : ℕ} (hn : 2 ≤ n) :
    parityPermMat n * pureSwapMat n = -parityPermMat n := by
  ext σ τ
  simp only [Matrix.mul_apply, Matrix.neg_apply, parityPermMat, Matrix.of_apply]
  have hterm (ρ : Equiv.Perm (Fin n)) :
      (if Equiv.Perm.sign (σ⁻¹ * ρ) = 1 then (n.factorial : ℝ)⁻¹ else -(n.factorial : ℝ)⁻¹) *
        pureSwapMat n ρ τ =
      (-(if Equiv.Perm.sign (σ⁻¹ * τ) = 1 then (n.factorial : ℝ)⁻¹ else -(n.factorial : ℝ)⁻¹)) *
        pureSwapMat n τ ρ := by
    rw [pureSwapMat_symm n ρ τ]
    by_cases h0 : pureSwapMat n τ ρ = 0
    · rw [h0, mul_zero, mul_zero]
    · classical
      have hsw : (τ⁻¹ * ρ).IsSwap := by
        simp only [pureSwapMat, Matrix.of_apply, mem_transpositionFinset_iff] at h0
        by_contra hns; exact h0 (ite_eq_right hns)
      have hs_sw : Equiv.Perm.sign (τ⁻¹ * ρ) = -1 := hsw.sign_eq
      have hrel : Equiv.Perm.sign (σ⁻¹ * ρ) = Equiv.Perm.sign (σ⁻¹ * τ) * (-1) := by
        rw [show σ⁻¹ * ρ = (σ⁻¹ * τ) * (τ⁻¹ * ρ) by group, map_mul, hs_sw]
      rcases Int.units_eq_one_or (Equiv.Perm.sign (σ⁻¹ * τ)) with hst | hst <;>
        simp [hrel, hst]
  simp_rw [hterm, ← mul_sum, (pureSwapMat_stoch hn).row_sum τ, mul_one]

private lemma pureSwapMat_mul_parityPermMat {n : ℕ} (hn : 2 ≤ n) :
    pureSwapMat n * parityPermMat n = -parityPermMat n := by
  ext σ τ
  simp only [Matrix.mul_apply, Matrix.neg_apply, parityPermMat, Matrix.of_apply]
  have hterm (ρ : Equiv.Perm (Fin n)) :
      pureSwapMat n σ ρ *
        (if Equiv.Perm.sign (ρ⁻¹ * τ) = 1 then (n.factorial : ℝ)⁻¹ else -(n.factorial : ℝ)⁻¹) =
      pureSwapMat n σ ρ *
        (-(if Equiv.Perm.sign (σ⁻¹ * τ) = 1 then
            (n.factorial : ℝ)⁻¹ else -(n.factorial : ℝ)⁻¹)) := by
    by_cases h0 : pureSwapMat n σ ρ = 0
    · rw [h0, zero_mul, zero_mul]
    · classical
      have hsw : (σ⁻¹ * ρ).IsSwap := by
        simp only [pureSwapMat, Matrix.of_apply, mem_transpositionFinset_iff] at h0
        by_contra hns; exact h0 (ite_eq_right hns)
      have hs_sw : Equiv.Perm.sign (σ⁻¹ * ρ) = -1 := hsw.sign_eq
      have hrel : Equiv.Perm.sign (ρ⁻¹ * τ) = (-1)⁻¹ * Equiv.Perm.sign (σ⁻¹ * τ) := by
        rw [show ρ⁻¹ * τ = (σ⁻¹ * ρ)⁻¹ * (σ⁻¹ * τ) by group, map_mul, map_inv, hs_sw]
      rcases Int.units_eq_one_or (Equiv.Perm.sign (σ⁻¹ * τ)) with hst | hst <;>
        simp [hrel, hst]
  simp_rw [hterm, ← sum_mul, (pureSwapMat_stoch hn).row_sum σ, one_mul]

private lemma pureSwapMat_pow_mul_parityPermMat {n : ℕ} (hn : 2 ≤ n) :
    ∀ t : ℕ, pureSwapMat n ^ t * parityPermMat n = (-1 : ℝ) ^ t • parityPermMat n
  | 0 => by simp
  | t + 1 => by
      rw [pow_succ, Matrix.mul_assoc, pureSwapMat_mul_parityPermMat hn, Matrix.mul_neg,
        pureSwapMat_pow_mul_parityPermMat hn t, pow_succ]
      ext σ τ; simp

private lemma pseudoLazyMatrix_decomp {n : ℕ} (hn : 2 ≤ n) :
    pseudoLazyMatrix n =
      (1 - pseudoLazyOddProb n) • (unifPermMat n + parityPermMat n) +
        pseudoLazyOddProb n • pureSwapMat n := by
  classical
  ext σ τ
  set S := pseudoLazySupport n
  have hS_card := card_pseudoLazySupport hn
  have hch_pos : (0 : ℝ) < (n.choose 2 : ℝ) := by exact_mod_cast Nat.choose_pos hn
  have hS_pos : (0 : ℝ) < (S.card : ℝ) := by
    have : 0 < S.card := Finset.card_pos.mpr ⟨1, one_mem_pseudoLazySupport n⟩
    exact_mod_cast this
  have h2fac : 2 * (n.factorial / 2) = n.factorial :=
    Nat.mul_div_cancel' (Nat.dvd_factorial (by omega) hn)
  have hS_real : (S.card : ℝ) = (n.factorial : ℝ) / 2 + (n.choose 2 : ℝ) := by
    have hhalf : ((n.factorial / 2 : ℕ) : ℝ) = (n.factorial : ℝ) / 2 := by
      have : (2 : ℝ) * ((n.factorial / 2 : ℕ) : ℝ) = (n.factorial : ℝ) := by exact_mod_cast h2fac
      linarith
    rw [hS_card, Nat.cast_add, hhalf]
  have h1mp : 1 - pseudoLazyOddProb n = ((n.factorial : ℝ) / 2) / (S.card : ℝ) := by
    rw [pseudoLazyOddProb_def]
    change 1 - (n.choose 2 : ℝ) / (S.card : ℝ) = ((n.factorial : ℝ) / 2) / (S.card : ℝ)
    field_simp [hS_pos.ne']
    linarith [hS_real]
  have hfac_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos n).ne'
  rw [Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.add_apply,
    smul_eq_mul, smul_eq_mul, h1mp, pseudoLazyOddProb_def]
  simp only [pseudoLazyMatrix_apply, pseudoLazyDist_def, unifPermMat, parityPermMat, pureSwapMat,
    Matrix.of_apply, mem_pseudoLazySupport_iff, mem_transpositionFinset_iff]
  change (if Equiv.Perm.sign (σ⁻¹ * τ) = 1 ∨ (σ⁻¹ * τ).IsSwap then (S.card : ℝ)⁻¹ else 0) =
    (n.factorial : ℝ) / 2 / (S.card : ℝ) *
      ((n.factorial : ℝ)⁻¹ +
        if Equiv.Perm.sign (σ⁻¹ * τ) = 1 then (n.factorial : ℝ)⁻¹ else -(n.factorial : ℝ)⁻¹) +
    (n.choose 2 : ℝ) / (S.card : ℝ) * if (σ⁻¹ * τ).IsSwap then (n.choose 2 : ℝ)⁻¹ else 0
  by_cases hsign : Equiv.Perm.sign (σ⁻¹ * τ) = 1
  · have hnsw : ¬ (σ⁻¹ * τ).IsSwap := fun h ↦ by
      have := h.sign_eq; rw [hsign] at this; exact absurd this (by decide)
    simp only [hsign, hnsw, or_false, ↓reduceIte, mul_zero, add_zero]
    field_simp [hS_pos.ne', hfac_ne]; ring
  · simp only [hsign, false_or, ↓reduceIte, add_neg_cancel, mul_zero, zero_add]
    split_ifs with hsw
    · field_simp [hS_pos.ne', hch_pos.ne']
    · ring

private lemma pseudoLazyMatrix_pow_eq {n : ℕ} (hn : 2 ≤ n) :
    ∀ {t : ℕ}, 1 ≤ t →
      pseudoLazyMatrix n ^ t =
        (1 - pseudoLazyOddProb n ^ t) • unifPermMat n +
          ((1 - 2 * pseudoLazyOddProb n) ^ t - (-pseudoLazyOddProb n) ^ t) • parityPermMat n +
          (pseudoLazyOddProb n ^ t) • (pureSwapMat n ^ t)
  | 1, _ => by
      simp only [pow_one, pseudoLazyMatrix_decomp hn]
      ext σ τ
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      ring
  | t + 2, _ => by
      set p := pseudoLazyOddProb n
      set U := unifPermMat n
      set D := parityPermMat n
      set R := pureSwapMat n
      have ih := pseudoLazyMatrix_pow_eq hn (Nat.succ_pos t)
      have hUP : U * pseudoLazyMatrix n = U := by
        rw [pseudoLazyMatrix_decomp hn, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul,
          Matrix.mul_add, unifPermMat_mul_unifPermMat, unifPermMat_mul_parityPermMat hn,
          add_zero, unifPermMat_mul_pureSwapMat hn]
        ext σ τ; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
      have hDP : D * pseudoLazyMatrix n = (1 - 2 * p) • D := by
        rw [pseudoLazyMatrix_decomp hn, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul,
          Matrix.mul_add, parityPermMat_mul_unifPermMat hn, parityPermMat_mul_parityPermMat,
          zero_add, parityPermMat_mul_pureSwapMat hn]
        ext σ τ; simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul]
        ring
      have hRP : (R ^ (t + 1)) * pseudoLazyMatrix n =
          (1 - p) • U + ((1 - p) * (-1 : ℝ) ^ (t + 1)) • D + p • (R ^ (t + 2)) := by
        rw [pseudoLazyMatrix_decomp hn, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul,
          Matrix.mul_add, mul_unifPermMat_of_stoch ((pureSwapMat_stoch hn).pow (t + 1)),
          pureSwapMat_pow_mul_parityPermMat hn (t + 1), ← pow_succ]
        ext σ τ; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
      rw [pow_succ (pseudoLazyMatrix n) (t + 1), ih, Matrix.add_mul, Matrix.add_mul,
        Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul, hUP, hDP, hRP]
      ext σ τ
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, pow_succ]
      have hpneg : (-p) ^ t = (-1 : ℝ) ^ t * p ^ t := by rw [neg_eq_neg_one_mul, mul_pow]
      rw [hpneg]
      ring

/-- **Parity-projection total-variation bound**: for all $n \ge 4$ and $t \ge 1$,
$|d^{(n)}(t) - \frac{1}{2} (1 - 2 p_n)^t| \le \frac{3}{2} p_n^t$. -/
theorem abs_pseudoLazyTvDist_sub_half_pow_le {n : ℕ} (hn : 4 ≤ n) {t : ℕ} (ht : 1 ≤ t) :
    |pseudoLazyTvDist n t - (1 / 2 : ℝ) * (1 - 2 * pseudoLazyOddProb n) ^ t| ≤
      (3 / 2 : ℝ) * pseudoLazyOddProb n ^ t := by
  have hn2 : 2 ≤ n := by omega
  set p := pseudoLazyOddProb n
  have hp_nonneg : 0 ≤ p := by dsimp [p]; rw [pseudoLazyOddProb_def]; positivity
  have hp_le_half : p ≤ 1 / 2 := by
    dsimp [p]
    rw [pseudoLazyOddProb_def, card_pseudoLazySupport hn2]
    have hch_le := choose_two_le_half_factorial hn
    have hpos : (0 : ℝ) < ((n.factorial / 2 + n.choose 2 : ℕ) : ℝ) := by
      have : 0 < n.choose 2 := Nat.choose_pos hn2
      exact_mod_cast (show 0 < n.factorial / 2 + n.choose 2 by omega)
    rw [div_le_div_iff₀ hpos (by norm_num)]
    have hch_real : (n.choose 2 : ℝ) ≤ ((n.factorial / 2 : ℕ) : ℝ) := by exact_mod_cast hch_le
    push_cast; linarith
  have h1m2p_nn : 0 ≤ 1 - 2 * p := by linarith
  let a : ℝ := (1 - 2 * p) ^ t
  let b : ℝ := (-p) ^ t
  have ha_nn : 0 ≤ a := pow_nonneg h1m2p_nn t
  have hb_abs : |b| = p ^ t := by simp [b, abs_pow, abs_of_nonneg hp_nonneg]
  have hrow_diff (τ : Equiv.Perm (Fin n)) :
      (pseudoLazyMatrix n ^ t) 1 τ - uniformDist (Equiv.Perm (Fin n)) τ =
        a * parityPermMat n 1 τ +
          (-b * parityPermMat n 1 τ + p ^ t * ((pureSwapMat n ^ t) 1 τ - unifPermMat n 1 τ)) := by
    have hp_eq := congr_fun (congr_fun (pseudoLazyMatrix_pow_eq hn2 ht) 1) τ
    have hunif : uniformDist (Equiv.Perm (Fin n)) τ = unifPermMat n 1 τ := by
      simp [uniformDist_apply, unifPermMat, Fintype.card_perm]
    rw [hp_eq, hunif]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, a, b]
    ring
  have hD_sum : ∑ τ : Equiv.Perm (Fin n), |parityPermMat n 1 τ| = 1 := by
    have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos n).ne'
    have hterm (τ : Equiv.Perm (Fin n)) : |parityPermMat n 1 τ| = (n.factorial : ℝ)⁻¹ := by
      simp only [parityPermMat, Matrix.of_apply]
      split_ifs <;> simp [abs_of_pos (inv_pos.mpr (by positivity : (0 : ℝ) < n.factorial))]
    simp_rw [hterm]
    rw [sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
      mul_inv_cancel₀ hfac]
  have hmain_sum : (1 / 2 : ℝ) * ∑ τ : Equiv.Perm (Fin n), |a * parityPermMat n 1 τ| =
      (1 / 2 : ℝ) * a := by
    simp_rw [abs_mul, abs_of_nonneg ha_nn, ← mul_sum, hD_sum, mul_one]
  have herr_sum : (1 / 2 : ℝ) * ∑ τ : Equiv.Perm (Fin n),
      |-b * parityPermMat n 1 τ + p ^ t * ((pureSwapMat n ^ t) 1 τ - unifPermMat n 1 τ)| ≤
      (3 / 2 : ℝ) * p ^ t := by
    have htri : ∑ τ : Equiv.Perm (Fin n),
        |-b * parityPermMat n 1 τ + p ^ t * ((pureSwapMat n ^ t) 1 τ - unifPermMat n 1 τ)| ≤
        ∑ τ : Equiv.Perm (Fin n), |-b * parityPermMat n 1 τ| +
          ∑ τ : Equiv.Perm (Fin n), |p ^ t * ((pureSwapMat n ^ t) 1 τ - unifPermMat n 1 τ)| := by
      rw [← sum_add_distrib]
      exact sum_le_sum fun τ _ ↦ abs_add_le _ _
    have hs1 : ∑ τ : Equiv.Perm (Fin n), |-b * parityPermMat n 1 τ| = p ^ t := by
      simp_rw [abs_mul, abs_neg, hb_abs, ← mul_sum, hD_sum, mul_one]
    have hs2 : ∑ τ : Equiv.Perm (Fin n),
        |p ^ t * ((pureSwapMat n ^ t) 1 τ - unifPermMat n 1 τ)| ≤ 2 * p ^ t := by
      simp_rw [abs_mul, abs_of_nonneg (pow_nonneg hp_nonneg t), ← mul_sum]
      rw [mul_comm (2 : ℝ) (p ^ t)]
      refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hp_nonneg t)
      have hR_prob : IsProbDist ((pureSwapMat n ^ t) 1) :=
        ⟨fun τ ↦ ((pureSwapMat_stoch hn2).pow t).nonneg 1 τ,
          ((pureSwapMat_stoch hn2).pow t).row_sum 1⟩
      have hU_eq : unifPermMat n 1 = uniformDist (Equiv.Perm (Fin n)) := by
        ext τ; simp [unifPermMat, uniformDist_apply, Fintype.card_perm]
      have htv := tvDistVec_le_one hR_prob (isProbDist_uniformDist (Equiv.Perm (Fin n)))
      rw [hU_eq]; rw [tvDistVec_apply] at htv; linarith
    linarith
  rw [pseudoLazyTvDist_eq_tvDistVec_one, tvDistVec_apply, abs_sub_le_iff]
  constructor
  · have hup : ∑ τ, |(pseudoLazyMatrix n ^ t) 1 τ - uniformDist _ τ| ≤
        ∑ τ, |a * parityPermMat n 1 τ| +
          ∑ τ, |-b * parityPermMat n 1 τ +
            p ^ t * ((pureSwapMat n ^ t) 1 τ - unifPermMat n 1 τ)| := by
      rw [← sum_add_distrib]
      exact sum_le_sum fun τ _ ↦ by rw [hrow_diff τ]; exact abs_add_le _ _
    linarith
  · have hlo : ∑ τ, |a * parityPermMat n 1 τ| ≤
        ∑ τ, |(pseudoLazyMatrix n ^ t) 1 τ - uniformDist _ τ| +
          ∑ τ, |-b * parityPermMat n 1 τ +
            p ^ t * ((pureSwapMat n ^ t) 1 τ - unifPermMat n 1 τ)| := by
      rw [← sum_add_distrib]
      refine sum_le_sum fun τ _ ↦ ?_
      have heq : a * parityPermMat n 1 τ =
          ((pseudoLazyMatrix n ^ t) 1 τ - uniformDist _ τ) -
            (-b * parityPermMat n 1 τ + p ^ t * ((pureSwapMat n ^ t) 1 τ - unifPermMat n 1 τ)) := by
        rw [hrow_diff τ]; ring
      conv_lhs => rw [heq]
      exact abs_sub _ _
    linarith

private lemma tendsto_pseudoLazyScale_atTop :
    Tendsto pseudoLazyScale atTop atTop := by
  have hmaj : Tendsto (fun n : ℕ ↦ ((n : ℝ) - 2) / 2) atTop atTop :=
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_mul_const (by norm_num)
  refine tendsto_atTop_mono' atTop ?_ hmaj
  filter_upwards [eventually_ge_atTop 4] with n hn
  have hn2 : 2 ≤ n := by omega
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [pseudoLazyScale_def]
  have h2fac : 2 * ((m + 4).factorial / 2) = (m + 4).factorial :=
    Nat.mul_div_cancel' (Nat.dvd_factorial (by omega) hn2)
  have hfac_ge := prod_three_le_factorial m
  have hch_le : 2 * (m + 4).choose 2 ≤ (m + 4) * (m + 3) := two_mul_choose_two_le (m + 4)
  have hch_pos : (0 : ℝ) < (((m + 4).choose 2 : ℕ) : ℝ) :=
    by exact_mod_cast Nat.choose_pos hn2
  rw [show (((m + 4 : ℕ) : ℝ) - 2) / 2 = (((m + 4 : ℕ) : ℝ) - 2) * (1 / 2) by ring,
    le_div_iff₀ hch_pos]
  have hhalf_real : (2 : ℝ) * ((((m + 4).factorial / 2 : ℕ) : ℝ)) =
      ((m + 4).factorial : ℝ) := by exact_mod_cast h2fac
  have h1 : (2 : ℝ) * (((m + 4).choose 2 : ℕ) : ℝ) ≤ (((m + 4) * (m + 3) : ℕ) : ℝ) :=
    by exact_mod_cast hch_le
  have h2 : (((m + 4) * (m + 3) * (m + 2) : ℕ) : ℝ) ≤ ((m + 4).factorial : ℝ) :=
    by exact_mod_cast hfac_ge
  push_cast at h1 h2 ⊢
  nlinarith

/-- **Slow exponential mixing on $\mathfrak{A}_n \cup \mathcal{C}_2^{(n)}$**: at time scale
$s_n = |\mathfrak{A}_n| / |\mathcal{C}_2^{(n)}| = (n! / 2) / \binom{n}{2}$, for every $c > 0$,
$d^{(n)}(\lfloor c s_n \rfloor) \to \frac{1}{2} e^{-2c}$ as $n \to \infty$. -/
theorem tendsto_pseudoLazyTvDist_floor_scale {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ ↦ pseudoLazyTvDist n ⌊c * pseudoLazyScale n⌋₊)
      atTop (𝓝 ((1 / 2 : ℝ) * Real.exp (-2 * c))) := by
  have hs_top := tendsto_pseudoLazyScale_atTop
  have hcs_top : Tendsto (fun n : ℕ ↦ c * pseudoLazyScale n) atTop atTop :=
    hs_top.const_mul_atTop hc
  set kn : ℕ → ℕ := fun n ↦ ⌊c * pseudoLazyScale n⌋₊
  have hp_eq : ∀ {n : ℕ}, 2 ≤ n → pseudoLazyOddProb n = 1 / (pseudoLazyScale n + 1) := by
    intro n hn2
    have hch_pos : (0 : ℝ) < (n.choose 2 : ℝ) := by exact_mod_cast Nat.choose_pos hn2
    rw [pseudoLazyOddProb_def, pseudoLazyScale_def, card_pseudoLazySupport hn2, Nat.cast_add]
    field_simp [hch_pos.ne']
  have hs_add_top : Tendsto (fun n : ℕ ↦ pseudoLazyScale n + 1) atTop atTop :=
    hs_top.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))
  have hp_zero : Tendsto pseudoLazyOddProb atTop (𝓝 0) := by
    have hinv : Tendsto (fun n : ℕ ↦ 1 / (pseudoLazyScale n + 1)) atTop (𝓝 0) :=
      (tendsto_const_nhds (x := (1 : ℝ))).div_atTop hs_add_top
    refine hinv.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn2
    exact (hp_eq hn2).symm
  have hpow_lim : Tendsto (fun n : ℕ ↦ (1 - 2 * pseudoLazyOddProb n) ^ kn n)
      atTop (𝓝 (Real.exp (-2 * c))) := by
    have hlog_prod : Tendsto
        (fun n : ℕ ↦ (kn n : ℝ) * Real.log (1 - 2 * pseudoLazyOddProb n))
        atTop (𝓝 (-2 * c)) := by
      have hx_zero : Tendsto (fun n : ℕ ↦ -2 * pseudoLazyOddProb n) atTop (𝓝 0) := by
        simpa using hp_zero.const_mul (-2)
      have hslope : Tendsto (fun x : ℝ ↦ Real.log (1 + x) / x) (𝓝[≠] 0) (𝓝 1) := by
        have hraw := ((Real.hasDerivAt_log (by norm_num : (1 : ℝ) + 0 ≠ 0)).comp (0 : ℝ)
          ((hasDerivAt_id (0 : ℝ)).const_add 1)).tendsto_slope_zero
        simp only [zero_add, add_zero, mul_one, inv_one] at hraw
        exact hraw.congr fun x ↦ by simp [smul_eq_mul, div_eq_inv_mul]
      have hx_nhds : Tendsto (fun n : ℕ ↦ -2 * pseudoLazyOddProb n) atTop (𝓝[≠] 0) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨hx_zero, ?_⟩
        filter_upwards [eventually_ge_atTop 2] with n hn2
        rw [Set.mem_compl_singleton_iff, hp_eq hn2]
        have hs_nn : 0 ≤ pseudoLazyScale n := by rw [pseudoLazyScale_def]; positivity
        positivity
      have hrat1 : Tendsto
          (fun n : ℕ ↦ Real.log (1 - 2 * pseudoLazyOddProb n) / (-2 * pseudoLazyOddProb n))
          atTop (𝓝 1) :=
        (hslope.comp hx_nhds).congr fun n ↦ by simp [sub_eq_add_neg]
      have hkp_lim : Tendsto (fun n : ℕ ↦ (kn n : ℝ) * pseudoLazyOddProb n) atTop (𝓝 c) := by
        have hinv_lim : Tendsto (fun n : ℕ ↦ 1 / (pseudoLazyScale n + 1)) atTop (𝓝 0) :=
          (tendsto_const_nhds (x := (1 : ℝ))).div_atTop hs_add_top
        have hhi_lim : Tendsto (fun n : ℕ ↦ (c * pseudoLazyScale n) / (pseudoLazyScale n + 1))
            atTop (𝓝 c) := by
          have hq : Tendsto (fun n : ℕ ↦ pseudoLazyScale n / (pseudoLazyScale n + 1))
              atTop (𝓝 1) := by
            have h1 : Tendsto (fun n : ℕ ↦ 1 - 1 / (pseudoLazyScale n + 1)) atTop (𝓝 (1 - 0)) :=
              (tendsto_const_nhds (x := (1 : ℝ))).sub hinv_lim
            rw [sub_zero] at h1
            refine h1.congr' ?_
            filter_upwards [eventually_ge_atTop 2] with n _
            have hs_nn : 0 ≤ pseudoLazyScale n := by rw [pseudoLazyScale_def]; positivity
            have hden : pseudoLazyScale n + 1 ≠ 0 := by linarith
            field_simp [hden]; ring
          have hqc := hq.const_mul c
          rw [mul_one] at hqc
          exact hqc.congr fun n ↦ (mul_div_assoc c _ _).symm
        have hlo_lim : Tendsto
            (fun n : ℕ ↦ (c * pseudoLazyScale n - 1) / (pseudoLazyScale n + 1))
            atTop (𝓝 c) := by
          have hsub := hhi_lim.sub hinv_lim
          rw [sub_zero] at hsub
          exact hsub.congr fun n ↦ (sub_div _ _ _).symm
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim hhi_lim ?_ ?_
        · filter_upwards [eventually_ge_atTop 2] with n hn2
          rw [hp_eq hn2, mul_one_div]
          have hs_nn : 0 ≤ pseudoLazyScale n := by rw [pseudoLazyScale_def]; positivity
          have hfl : c * pseudoLazyScale n - 1 ≤ (kn n : ℝ) := by
            linarith [Nat.lt_floor_add_one (c * pseudoLazyScale n)]
          exact div_le_div_of_nonneg_right hfl (by linarith)
        · filter_upwards [eventually_ge_atTop 2,
            hcs_top.eventually (eventually_ge_atTop 0)] with n hn2 hcs0
          rw [hp_eq hn2, mul_one_div]
          have hs_nn : 0 ≤ pseudoLazyScale n := by rw [pseudoLazyScale_def]; positivity
          exact div_le_div_of_nonneg_right (Nat.floor_le hcs0) (by linarith)
      have hrat2 : Tendsto (fun n : ℕ ↦ (kn n : ℝ) * (-2 * pseudoLazyOddProb n))
          atTop (𝓝 (-2 * c)) :=
        (hkp_lim.const_mul (-2)).congr fun n ↦ by ring
      have hmul := hrat2.mul hrat1
      rw [mul_one] at hmul
      refine hmul.congr' ?_
      filter_upwards [eventually_ge_atTop 2] with n hn2
      have hp_pos : 0 < pseudoLazyOddProb n := by
        rw [hp_eq hn2]
        have hs_nn : 0 ≤ pseudoLazyScale n := by rw [pseudoLazyScale_def]; positivity
        positivity
      have hne : -2 * pseudoLazyOddProb n ≠ 0 := by linarith
      field_simp [hne]
    have hexp := (Real.continuous_exp.tendsto (-2 * c)).comp hlog_prod
    refine hexp.congr' ?_
    filter_upwards [eventually_ge_atTop 4,
      hp_zero.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))] with n _ hp_lt
    dsimp only [Function.comp_apply]
    have hpos : 0 < 1 - 2 * pseudoLazyOddProb n := by linarith
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos hpos, mul_comm]
  have herr_lim : Tendsto (fun n : ℕ ↦ (3 / 2 : ℝ) * pseudoLazyOddProb n ^ kn n)
      atTop (𝓝 0) := by
    have hmaj : Tendsto (fun n : ℕ ↦ (3 / 2 : ℝ) * pseudoLazyOddProb n) atTop (𝓝 0) := by
      simpa using hp_zero.const_mul (3 / 2)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hmaj
      (Eventually.of_forall fun n ↦ by rw [pseudoLazyOddProb_def]; positivity) ?_
    filter_upwards [eventually_ge_atTop 4,
      hcs_top.eventually (eventually_ge_atTop (1 : ℝ)),
      hp_zero.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))] with n _ hcs1 hp1
    have hk1 : 1 ≤ kn n := Nat.le_floor (by exact_mod_cast hcs1)
    have hp0 : 0 ≤ pseudoLazyOddProb n := by rw [pseudoLazyOddProb_def]; positivity
    have hpow_le : pseudoLazyOddProb n ^ kn n ≤ pseudoLazyOddProb n ^ 1 :=
      pow_le_pow_of_le_one hp0 hp1.le hk1
    rw [pow_one] at hpow_le
    linarith
  have hmain : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) * (1 - 2 * pseudoLazyOddProb n) ^ kn n)
      atTop (𝓝 ((1 / 2 : ℝ) * Real.exp (-2 * c))) := hpow_lim.const_mul (1 / 2)
  have hdiff : Tendsto (fun n : ℕ ↦
      pseudoLazyTvDist n (kn n) - (1 / 2 : ℝ) * (1 - 2 * pseudoLazyOddProb n) ^ kn n)
      atTop (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds herr_lim
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    filter_upwards [eventually_ge_atTop 4,
      hcs_top.eventually (eventually_ge_atTop (1 : ℝ))] with n hn4 hcs1
    rw [sub_zero, Real.norm_eq_abs]
    exact abs_pseudoLazyTvDist_sub_half_pow_le hn4 (Nat.le_floor (by exact_mod_cast hcs1))
  have hsum := hdiff.add hmain
  rw [zero_add] at hsum
  exact hsum.congr fun n ↦ sub_add_cancel _ _

/-- The pseudo-lazy walk on $\mathfrak{A}_n \cup \mathcal{C}_2^{(n)}$ exhibits no total-variation
cutoff at *any* time scale $(t_n)_{n \in \mathbb{N}}$, because $d^{(n)}(1) \to 1 / 2 < 1$ prevents
pre-cutoff concentration near $1$ once $(1 - \varepsilon) t_n \ge 1$. -/
theorem not_hasCutoff_pseudoLazyTvDist (t : ℕ → ℝ) :
    ¬ HasCutoff pseudoLazyTvDist t := by
  rw [hasCutoff_iff]
  rintro ⟨ht_top, -, hlo⟩
  have hlim1 := hlo (1 / 2) (by norm_num) (by norm_num)
  have hanti (n : ℕ) : Antitone (pseudoLazyTvDist n) :=
    Matrix.maxTvDist_antitone (isStochasticMatrix_pseudoLazyMatrix n)
      (isStationaryMeasure_pseudoLazyMatrix_uniformDist n)
  have hle_ev : ∀ᶠ n in atTop,
      pseudoLazyTvDist n ⌊(1 - (1 / 2 : ℝ)) * t n⌋₊ ≤ pseudoLazyTvDist n 1 := by
    filter_upwards [ht_top.eventually (eventually_ge_atTop (2 : ℝ))] with n hn
    exact hanti n (Nat.le_floor (by exact_mod_cast (by linarith : (1 : ℝ) ≤ (1 - 1 / 2) * t n)))
  have h1_le_half : (1 : ℝ) ≤ 1 / 2 :=
    le_of_tendsto_of_tendsto hlim1 tendsto_pseudoLazyTvDist_one hle_ev
  norm_num at h1_le_half

end MixingBehavior

end Papers.arxiv_2509_23069
