module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bruce Fang, Ava Irons, Ella Lippelman,
   Steven J. Miller, "Benford Behavior in Stick Fragmentation Problems", arXiv:2508.17360,
   https://arxiv.org/abs/2508.17360v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Distributions.Benford.Basic
public import PaperLib.Probability.CentralLimitTheorem.MultinomialLocal
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import TauCeti.Probability.Distributions.Multinomial.Sampling

/-!
# Core Definitions for Fixed Multi-Proportion Stick Fragmentation

Core definitions and basic API for the fixed multi-proportion 1-dimensional stick fragmentation
model of `arXiv:2508.17360` (*Benford Behavior in Stick Fragmentation Problems*,
Fang–Irons–Lippelman–Miller), built on `TauCeti.Probability.uniformSimplex`,
`TauCeti.Probability.categoricalMeasure`, `MeasureTheory.Measure.pi`, and
`MeasureTheory.Measure.infinitePi` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2508_17360.cutCounts`: category count vector of an $N$-stage path.
* `Papers.arxiv_2508_17360.adjLeft`, `Papers.arxiv_2508_17360.adjRight`,
  `Papers.arxiv_2508_17360.cutProportion`: adjacent piece indices and induced $m$-tuple of
  proportions.
* `Papers.arxiv_2508_17360.stageMeasure`, `Papers.arxiv_2508_17360.fragMeasure`,
  `Papers.arxiv_2508_17360.prefixPath`: uniform categorical laws on finite paths and infinite
  trajectories.
* `Papers.arxiv_2508_17360.pathStickLength`,
  `Papers.arxiv_2508_17360.multinomialStickLength`, `Papers.arxiv_2508_17360.fragStickLength`:
  stage-$N$ stick fragment lengths as path products, multinomial monomials, and random variables.
-/

public section

namespace Papers.arxiv_2508_17360

open Convexity MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped NNReal

/-! ### Cut count vectors, adjacent indices, and cut proportions -/

/-- Count vector of an $N$-stage path $\sigma : \mathrm{Fin}\, N \to \mathrm{Fin}\, m$ at piece
$j$. -/
@[expose] def cutCounts {m N : ℕ} (σ : Fin N → Fin m) (j : Fin m) : ℕ :=
  (Finset.univ.filter fun t ↦ σ t = j).card

/-- Definitional formula for `cutCounts`. -/
theorem cutCounts_def {m N : ℕ} (σ : Fin N → Fin m) (j : Fin m) :
    cutCounts σ j = (Finset.univ.filter fun t ↦ σ t = j).card := rfl

/-- Total sum of cut counts across all $m$ pieces equals the number of stages $N$. -/
@[simp] theorem sum_cutCounts {m N : ℕ} (σ : Fin N → Fin m) : ∑ j : Fin m, cutCounts σ j = N := by
  simp only [cutCounts_def]
  have hpart := Finset.sum_card_fiberwise_eq_card_filter (Finset.univ : Finset (Fin N))
    (Finset.univ : Finset (Fin m)) σ
  have hfilt :
      (Finset.univ : Finset (Fin N)).filter (fun t ↦ σ t ∈ (Finset.univ : Finset (Fin m))) =
        Finset.univ := Finset.filter_eq_self.mpr fun _ _ ↦ Finset.mem_univ _
  simpa only [Finset.card_univ, Fintype.card_fin, hfilt] using hpart

/-- Left piece index $i \in \mathrm{Fin}\, m$ for the adjacent ratio $p_i / p_{i+1}$. -/
@[expose] def adjLeft {m : ℕ} (i : Fin (m - 1)) : Fin m :=
  ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le m 1)⟩

/-- Right piece index $i + 1 \in \mathrm{Fin}\, m$ for the adjacent ratio $p_i / p_{i+1}$. -/
@[expose] def adjRight {m : ℕ} (i : Fin (m - 1)) : Fin m :=
  ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.2⟩

/-- Definitional formula for `adjLeft`. -/
theorem adjLeft_def {m : ℕ} (i : Fin (m - 1)) :
    adjLeft i = ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le m 1)⟩ := rfl

/-- Definitional formula for `adjRight`. -/
theorem adjRight_def {m : ℕ} (i : Fin (m - 1)) :
    adjRight i = ⟨i.1 + 1, Nat.add_lt_of_lt_sub i.2⟩ := rfl

/-- Underlying natural index of `adjLeft i`. -/
@[simp, grind =] theorem val_adjLeft {m : ℕ} (i : Fin (m - 1)) : (adjLeft i).1 = i.1 := rfl

/-- Underlying natural index of `adjRight i`. -/
@[simp, grind =] theorem val_adjRight {m : ℕ} (i : Fin (m - 1)) : (adjRight i).1 = i.1 + 1 := rfl

/-- Adjacent indices `adjLeft i` and `adjRight i` are always distinct. -/
theorem adjLeft_ne_adjRight {m : ℕ} (i : Fin (m - 1)) : adjLeft i ≠ adjRight i := by
  intro h; have hval := congrArg Fin.val h; simp only [val_adjLeft, val_adjRight] at hval; omega

/-- Full $m$-tuple of fragmentation proportions $(p_1, \dots, p_{m-1}, p_m)$ with
$p_m := 1 - \sum_{i=1}^{m-1} p_i$. -/
@[expose] noncomputable def cutProportion {m : ℕ} (p : Fin (m - 1) → ℝ) (j : Fin m) : ℝ :=
  if h : j.1 < m - 1 then p ⟨j.1, h⟩ else 1 - ∑ i : Fin (m - 1), p i

/-- Definitional formula for `cutProportion`. -/
theorem cutProportion_def {m : ℕ} (p : Fin (m - 1) → ℝ) (j : Fin m) :
    cutProportion p j = if h : j.1 < m - 1 then p ⟨j.1, h⟩ else 1 - ∑ i : Fin (m - 1), p i :=
  rfl

/-- Evaluation of `cutProportion p` at `adjLeft i`. -/
@[simp, grind =] theorem cutProportion_adjLeft {m : ℕ} (p : Fin (m - 1) → ℝ) (i : Fin (m - 1)) :
    cutProportion p (adjLeft i) = p i := by
  rw [cutProportion_def]; split_ifs with h
  · rfl
  · exact False.elim (h i.2)

/-- Evaluation of `cutProportion p` at the last index $m - 1$ (when $m > 0$). -/
@[simp] theorem cutProportion_last {m : ℕ} (hm : 0 < m) (p : Fin (m - 1) → ℝ) :
    cutProportion p ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ = 1 - ∑ i : Fin (m - 1), p i := by
  rw [cutProportion_def]; split_ifs with h
  · exact False.elim ((lt_irrefl (m - 1)) h)
  · rfl

/-- For $m > 0$, the $m$ proportions `cutProportion p` sum to $1$. -/
theorem sum_cutProportion {m : ℕ} (hm : 0 < m) (p : Fin (m - 1) → ℝ) :
    ∑ j : Fin m, cutProportion p j = 1 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  rw [Fin.sum_univ_castSucc]
  have hcast : ∀ i : Fin n, cutProportion p i.castSucc = p i := fun i ↦ by
    rw [cutProportion_def]; split_ifs with h
    · rfl
    · exact False.elim (h i.2)
  simp only [Nat.succ_sub_one, hcast, cutProportion_def]
  have hlast : ¬ (Fin.last n : Fin (n + 1)).1 < n := by simp
  split_ifs with h
  · exact False.elim (hlast h)
  · ring

/-- Positivity of `cutProportion p j` when $p_i > 0$ and $\sum_i p_i < 1$. -/
theorem cutProportion_pos {m : ℕ} {p : Fin (m - 1) → ℝ} (hp : ∀ i, 0 < p i)
    (hsum : ∑ i : Fin (m - 1), p i < 1) (j : Fin m) : 0 < cutProportion p j := by
  rw [cutProportion_def]; split_ifs with h
  · exact hp ⟨j.1, h⟩
  · exact sub_pos.mpr hsum

/-! ### Uniform categorical and infinite product probability measures -/

/-- Stage-$N$ uniform probability measure on fragmentation paths `Fin N → Fin m`. -/
@[expose] noncomputable def stageMeasure (m N : ℕ) [NeZero m] : Measure (Fin N → Fin m) :=
  Measure.pi fun _ ↦ categoricalMeasure (uniformSimplex (Fin m))

/-- Definitional formula for `stageMeasure`. -/
theorem stageMeasure_def (m N : ℕ) [NeZero m] :
    stageMeasure m N = Measure.pi fun _ ↦ categoricalMeasure (uniformSimplex (Fin m)) := rfl

/-- `stageMeasure m N` is a probability measure. -/
instance isProbabilityMeasure_stageMeasure (m N : ℕ) [NeZero m] :
    IsProbabilityMeasure (stageMeasure m N) := by rw [stageMeasure_def]; infer_instance

/-- Canonical infinite product probability measure on $\mathbb{N} \to \mathrm{Fin}\, m$. -/
@[expose] noncomputable def fragMeasure (m : ℕ) [NeZero m] : Measure (ℕ → Fin m) :=
  Measure.infinitePi fun _ ↦ categoricalMeasure (uniformSimplex (Fin m))

/-- Definitional formula for `fragMeasure`. -/
theorem fragMeasure_def (m : ℕ) [NeZero m] :
    fragMeasure m = Measure.infinitePi fun _ ↦ categoricalMeasure (uniformSimplex (Fin m)) := rfl

/-- `fragMeasure m` is a probability measure. -/
instance isProbabilityMeasure_fragMeasure (m : ℕ) [NeZero m] :
    IsProbabilityMeasure (fragMeasure m) := by rw [fragMeasure_def]; infer_instance

/-- Prefix projection from $\omega : \mathbb{N} \to \mathrm{Fin}\, m$ to the first $N$ stages. -/
@[expose] def prefixPath {m : ℕ} (N : ℕ) (ω : ℕ → Fin m) : Fin N → Fin m := fun t ↦ ω t.1

/-- Definitional formula for `prefixPath`. -/
theorem prefixPath_def {m : ℕ} (N : ℕ) (ω : ℕ → Fin m) : prefixPath N ω = fun t ↦ ω t.1 := rfl

/-- Componentwise evaluation of `prefixPath`. -/
@[simp, grind =] theorem prefixPath_apply {m : ℕ} (N : ℕ) (ω : ℕ → Fin m) (t : Fin N) :
    prefixPath N ω t = ω t.1 := rfl

/-- Measurability of the finite prefix projection `prefixPath N`. -/
@[fun_prop] theorem measurable_prefixPath {m : ℕ} (N : ℕ) : Measurable (prefixPath (m := m) N) :=
  measurable_pi_iff.mpr fun t ↦ measurable_pi_apply t.1

/-- The pushforward of `fragMeasure m` under `prefixPath N` equals `stageMeasure m N`. -/
theorem map_prefixPath_fragMeasure (m N : ℕ) [NeZero m] :
    (fragMeasure m).map (prefixPath N) = stageMeasure m N := by
  have hpf : (prefixPath (m := m) N) = fun ω t ↦ ω t.1 := rfl
  rw [fragMeasure_def, stageMeasure_def, hpf,
    Measure.map_infinitePi_infinitePi_of_inj Fin.val_injective, Measure.infinitePi_eq_pi]

/-! ### Stick fragment lengths -/

/-- Stage-$N$ stick fragment length $L \cdot \prod_{t} w_{\sigma(t)}$ along path $\sigma$. -/
@[expose] def pathStickLength {m N : ℕ} (L : ℝ) (w : Fin m → ℝ) (σ : Fin N → Fin m) : ℝ :=
  L * ∏ t : Fin N, w (σ t)

/-- Definitional formula for `pathStickLength`. -/
theorem pathStickLength_def {m N : ℕ} (L : ℝ) (w : Fin m → ℝ) (σ : Fin N → Fin m) :
    pathStickLength L w σ = L * ∏ t : Fin N, w (σ t) := rfl

/-- Stick fragment length $L \cdot \prod_{j} w_j^{k_j}$ indexed by exponent tuple $k$. -/
@[expose] def multinomialStickLength {m : ℕ} (L : ℝ) (w : Fin m → ℝ) (k : Fin m → ℕ) : ℝ :=
  L * ∏ j : Fin m, w j ^ k j

/-- Definitional formula for `multinomialStickLength`. -/
theorem multinomialStickLength_def {m : ℕ} (L : ℝ) (w : Fin m → ℝ) (k : Fin m → ℕ) :
    multinomialStickLength L w k = L * ∏ j : Fin m, w j ^ k j := rfl

/-- Stage-$N$ stick fragment length on trajectory space $\mathbb{N} \to \mathrm{Fin}\, m$. -/
@[expose] def fragStickLength {m : ℕ} (L : ℝ) (w : Fin m → ℝ) (N : ℕ) (ω : ℕ → Fin m) : ℝ :=
  pathStickLength L w (prefixPath N ω)

/-- Definitional formula for `fragStickLength`. -/
theorem fragStickLength_def {m : ℕ} (L : ℝ) (w : Fin m → ℝ) (N : ℕ) (ω : ℕ → Fin m) :
    fragStickLength L w N ω = pathStickLength L w (prefixPath N ω) := rfl

/-- Measurability of `fragStickLength L w N` on $\mathbb{N} \to \mathrm{Fin}\, m$. -/
@[fun_prop] theorem measurable_fragStickLength {m : ℕ} (L : ℝ) (w : Fin m → ℝ) (N : ℕ) :
    Measurable (fragStickLength L w N) :=
  (measurable_of_finite (pathStickLength L w)).comp (measurable_prefixPath N)

/-- Positivity of `pathStickLength L w σ` when $L > 0$ and $w_j > 0$ for all $j$. -/
theorem pathStickLength_pos {m N : ℕ} {L : ℝ} (hL : 0 < L) {w : Fin m → ℝ} (hw : ∀ j, 0 < w j)
    (σ : Fin N → Fin m) : 0 < pathStickLength L w σ :=
  mul_pos hL (Finset.prod_pos fun t _ ↦ hw (σ t))

/-- Positivity of `fragStickLength L w N ω` when $L > 0$ and $w_j > 0$ for all $j$. -/
theorem fragStickLength_pos {m : ℕ} {L : ℝ} (hL : 0 < L) {w : Fin m → ℝ} (hw : ∀ j, 0 < w j)
    (N : ℕ) (ω : ℕ → Fin m) : 0 < fragStickLength L w N ω :=
  pathStickLength_pos hL hw (prefixPath N ω)

end Papers.arxiv_2508_17360
