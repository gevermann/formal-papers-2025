module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cristian Mitrea, Alef E. Sterk, "Singular
   functions obtained via random function iteration", arXiv:2508.16327 (v1),
   https://arxiv.org/abs/2508.16327v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_16327.RandomIteration
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Mathlib.Topology.MetricSpace.Contracting

/-!
# Escape Probability $F_p$, Functional Equation, Plateaus, and Continuity

This module formalizes Section 2.3 of Mitrea and Sterk (`arXiv:2508.16327v1`): the escape
probability function
$$F_p(x) = \mathbb{P}_p\Big(\Big\{\omega \in \Omega : \bigcomp_{i=1}^n f_{\omega_i}(x) \to
\infty\Big\}\Big),$$
its self-similarity functional equation and symmetry properties (Theorem 2.1), its constant
plateaus $C_n$, the contraction mapping $T$ on bounded functions, exponential convergence of the
iterates $F_{p,k} = T^k F_{p,0}$, and continuity of $F_p$.

## Main definitions

* `Papers.arxiv_2508_16327.escapeProb`: escape probability function $F_p : \mathbb{R} \to
  \mathbb{R}$.
* `Papers.arxiv_2508_16327.plateauSet`: recursively defined constancy sets $C_n$ (Equation (5)).
* `Papers.arxiv_2508_16327.rfiBellmanFun`, `Papers.arxiv_2508_16327.rfiBellmanOp`: Bellman
  averaging operator $(TF)(x) = p F(f_0(x)) + (1 - p) F(f_1(x))$.
* `Papers.arxiv_2508_16327.normalizedBoundedContinuous`: closed subspace $\mathcal{V}$ of
  bounded continuous functions equal to $0$ on $(-\infty, 0]$ and $1$ on $[1, \infty)$.
* `Papers.arxiv_2508_16327.escapeApproxInit`: piecewise linear initial function $F_{p,0}(x) =
  \max(0, \min(1, x))$.

## Main results

* `Papers.arxiv_2508_16327.IsRfiPair.escapeProb_of_nonpos`,
  `Papers.arxiv_2508_16327.IsRfiPair.escapeProb_of_one_le`,
  `Papers.arxiv_2508_16327.IsRfiPair.monotone_escapeProb`,
  `Papers.arxiv_2508_16327.IsRfiPair.escapeProb_functional_eq`,
  `Papers.arxiv_2508_16327.IsRfiPair.escapeProb_eq_on_Icc`,
  `Papers.arxiv_2508_16327.IsRfiPair.escapeProb_one_sub`: Theorem 2.1
  (`theorem:cantor_properties`, items (i)–(v)).
* `Papers.arxiv_2508_16327.IsRfiPair.escapeProb_eq_mul_of_map_zero`,
  `Papers.arxiv_2508_16327.IsRfiPair.escapeProb_eq_add_mul_of_map_one`: Equation (4)
  (`eq:Fp-constant`).
* `Papers.arxiv_2508_16327.IsRfiPair.contractingWith_rfiBellmanOp`: contraction property of $T$
  on $\mathcal{V}$.
* `Papers.arxiv_2508_16327.IsRfiPair.abs_escapeProb_sub_iterate_le`,
  `Papers.arxiv_2508_16327.IsRfiPair.continuous_escapeProb`: exponential convergence of $T^k
  F_{p,0}$ to $F_p$ and continuity of $F_p$.

## Source correspondence

* Section 2.3, Theorem 2.1 (`theorem:cantor_properties`), Equations (4)–(5) (`eq:Fp-constant`,
  `eq:Cn-recursion`), unnumbered contraction lemma, and approximation scheme $F_{p,k} = T^k
  F_{p,0}$ of `singular-functions-arXiv-v1.tex` (`arXiv:2508.16327v1`).

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology BoundedContinuousFunction
open scoped NNReal

namespace Papers.arxiv_2508_16327

/-- The escape probability function $F_p(x) = \mathbb{P}_p(\{\omega \in \Omega : x_n(x,\omega) \to
+\infty\})$. -/
noncomputable def escapeProb (f₀ f₁ : ℝ → ℝ) (p : ℝ) (x : ℝ) : ℝ :=
  (bernoulliPathMeasure p).real
    {ω : BinarySeq | Tendsto (rfiSeq f₀ f₁ x ω) atTop atTop}

lemma escapeProb_def (f₀ f₁ : ℝ → ℝ) (p : ℝ) (x : ℝ) :
    escapeProb f₀ f₁ p x =
      (bernoulliPathMeasure p).real
        {ω : BinarySeq | Tendsto (rfiSeq f₀ f₁ x ω) atTop atTop} := by
  unfold escapeProb
  rfl

lemma escapeProb_nonneg (f₀ f₁ : ℝ → ℝ) (p : ℝ) (x : ℝ) :
    0 ≤ escapeProb f₀ f₁ p x := by
  rw [escapeProb_def]
  exact measureReal_nonneg

lemma escapeProb_le_one (f₀ f₁ : ℝ → ℝ) (p : ℝ) (x : ℝ) :
    escapeProb f₀ f₁ p x ≤ 1 := by
  rw [escapeProb_def, Measure.real]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)

/-- Theorem 2.1(i) (`theorem:cantor_properties`) of Mitrea–Sterk: $F_p(x) = 0$ for $x \le 0$. -/
theorem IsRfiPair.escapeProb_of_nonpos {f₀ f₁ : ℝ → ℝ} (h : IsRfiPair f₀ f₁)
    (p : ℝ) {x : ℝ} (hx : x ≤ 0) :
    escapeProb f₀ f₁ p x = 0 := by
  rw [escapeProb_def]
  exact h.prob_rfiSeq_tendsto_atTop_of_nonpos p hx

/-- Theorem 2.1(i) (`theorem:cantor_properties`) of Mitrea–Sterk: $F_p(x) = 1$ for $x \ge 1$ when
$0 < p < 1$. -/
theorem IsRfiPair.escapeProb_of_one_le {f₀ f₁ : ℝ → ℝ} (h : IsRfiPair f₀ f₁)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {x : ℝ} (hx : 1 ≤ x) :
    escapeProb f₀ f₁ p x = 1 := by
  rw [escapeProb_def]
  exact h.prob_rfiSeq_tendsto_atTop_of_one_le hp0 hp1 hx

/-- Theorem 2.1(ii) (`theorem:cantor_properties`) of Mitrea–Sterk: $F_p$ is non-decreasing on
$\mathbb{R}$. -/
theorem IsRfiPair.monotone_escapeProb {f₀ f₁ : ℝ → ℝ} (h : IsRfiPair f₀ f₁) (p : ℝ) :
    Monotone (escapeProb f₀ f₁ p) := by
  intro x y hxy
  rw [escapeProb_def, escapeProb_def]
  refine measureReal_mono (fun ω htop ↦ ?_) (measure_ne_top _ _)
  exact tendsto_atTop_mono (fun n ↦ h.rfiSeq_mono_init hxy ω n) htop

/-- Theorem 2.1(iii) (`theorem:cantor_properties`) of Mitrea–Sterk: $F_p$ satisfies the functional
equation $F_p(x) = p F_p(f_0(x)) + (1 - p) F_p(f_1(x))$ for all $x \in \mathbb{R}$. -/
theorem IsRfiPair.escapeProb_functional_eq {f₀ f₁ : ℝ → ℝ} (h : IsRfiPair f₀ f₁)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (x : ℝ) :
    escapeProb f₀ f₁ p x =
      p * escapeProb f₀ f₁ p (f₀ x) + (1 - p) * escapeProb f₀ f₁ p (f₁ x) := by
  let A := {ω : BinarySeq | Tendsto (rfiSeq f₀ f₁ x ω) atTop atTop}
  let B₀ := {ω : BinarySeq | Tendsto (rfiSeq f₀ f₁ (f₀ x) ω) atTop atTop}
  let B₁ := {ω : BinarySeq | Tendsto (rfiSeq f₀ f₁ (f₁ x) ω) atTop atTop}
  have hA0 : A ∩ coordZeroSet = (TauCeti.Probability.shift Bool ⁻¹' B₀) ∩ coordZeroSet := by
    ext ω
    simp only [mem_inter_iff, mem_ofPred_eq, mem_coordZeroSet, mem_preimage, A, B₀]
    refine and_congr_left fun hω0 ↦ ?_
    rw [← tendsto_add_atTop_iff_nat 1]
    have hseq : (fun n ↦ rfiSeq f₀ f₁ x ω (n + 1)) =
        rfiSeq f₀ f₁ (f₀ x) (TauCeti.Probability.shift Bool ω) := by
      funext n
      rw [rfiSeq_succ_shift, hω0]
      simp
    rw [hseq]
  have hA1 : A ∩ coordOneSet = (TauCeti.Probability.shift Bool ⁻¹' B₁) ∩ coordOneSet := by
    ext ω
    simp only [mem_inter_iff, mem_ofPred_eq, mem_coordOneSet, mem_preimage, A, B₁]
    refine and_congr_left fun hω0 ↦ ?_
    rw [← tendsto_add_atTop_iff_nat 1]
    have hseq : (fun n ↦ rfiSeq f₀ f₁ x ω (n + 1)) =
        rfiSeq f₀ f₁ (f₁ x) (TauCeti.Probability.shift Bool ω) := by
      funext n
      rw [rfiSeq_succ_shift, hω0]
      simp
    rw [hseq]
  have hsplit : A = (A ∩ coordZeroSet) ∪ (A ∩ coordOneSet) := by
    rw [← inter_union_distrib_left, coordZeroSet_union_coordOneSet, inter_univ]
  have hdisj : Disjoint (A ∩ coordZeroSet) (A ∩ coordOneSet) :=
    disjoint_coordZeroSet_coordOneSet.mono inter_subset_right inter_subset_right
  have hm0 : MeasurableSet (A ∩ coordZeroSet) :=
    (h.measurableSet_rfiSeq_tendsto_atTop x).inter measurableSet_coordZeroSet
  have hm1 : MeasurableSet (A ∩ coordOneSet) :=
    (h.measurableSet_rfiSeq_tendsto_atTop x).inter measurableSet_coordOneSet
  rw [escapeProb_def, escapeProb_def, escapeProb_def]
  change (bernoulliPathMeasure p).real A =
    p * (bernoulliPathMeasure p).real B₀ + (1 - p) * (bernoulliPathMeasure p).real B₁
  rw [hsplit, measureReal_union hdisj hm1, hA0, hA1,
    bernoulliPathMeasure_preimage_shift_inter_zero hp0 hp1
      (h.measurableSet_rfiSeq_tendsto_atTop (f₀ x)),
    bernoulliPathMeasure_preimage_shift_inter_one hp0 hp1
      (h.measurableSet_rfiSeq_tendsto_atTop (f₁ x))]

/-- Theorem 2.1(iv) (`theorem:cantor_properties`) of Mitrea–Sterk: $F_p(x) = p$ for all
$x \in [a, b]$. -/
theorem IsRfiPair.escapeProb_eq_on_Icc {f₀ f₁ : ℝ → ℝ} (h : IsRfiPair f₀ f₁)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {a b s : ℝ}
    (hp : 0 < a ∧ a ≤ b ∧ b < 1 ∧ 1 < s ∧
      f₀ 0 = 0 ∧ f₀ a = 1 ∧ f₁ b = 0 ∧ f₁ 1 = 1 ∧
      (∀ x ≤ 0, f₀ x ≤ s * x) ∧
      (∀ x ≥ a, f₀ x ≥ 1 + s * (x - a)) ∧
      (∀ x ≤ b, f₁ x ≤ s * (x - b)) ∧
      (∀ x ≥ 1, f₁ x ≥ 1 + s * (x - 1)))
    {x : ℝ} (hx : x ∈ Icc a b) :
    escapeProb f₀ f₁ p x = p := by
  rcases hp with ⟨_, hab, _, _, _, hf0a, hf1b, _⟩
  have hf1a : f₁ a ≤ 0 := by
    calc f₁ a ≤ f₁ b := h.strictMono_one.monotone hab
      _ = 0 := hf1b
  have hf0b : 1 ≤ f₀ b := by
    calc (1 : ℝ) = f₀ a := hf0a.symm
      _ ≤ f₀ b := h.strictMono_zero.monotone hab
  have hFa : escapeProb f₀ f₁ p a = p := by
    rw [h.escapeProb_functional_eq hp0.le hp1.le a, hf0a,
      h.escapeProb_of_one_le hp0 hp1 (le_refl 1),
      h.escapeProb_of_nonpos p hf1a]
    ring
  have hFb : escapeProb f₀ f₁ p b = p := by
    rw [h.escapeProb_functional_eq hp0.le hp1.le b, hf1b,
      h.escapeProb_of_one_le hp0 hp1 hf0b,
      h.escapeProb_of_nonpos p (le_refl 0)]
    ring
  have hle1 : escapeProb f₀ f₁ p a ≤ escapeProb f₀ f₁ p x :=
    h.monotone_escapeProb p hx.1
  have hle2 : escapeProb f₀ f₁ p x ≤ escapeProb f₀ f₁ p b :=
    h.monotone_escapeProb p hx.2
  linarith

/-- Theorem 2.1(v) (`theorem:cantor_properties`) of Mitrea–Sterk: under symmetry condition `(A4)`,
$F_p(1 - x) = 1 - F_{1 - p}(x)$ for all $x \in \mathbb{R}$. -/
theorem IsRfiPair.escapeProb_one_sub {f₀ f₁ : ℝ → ℝ} (h : IsRfiPair f₀ f₁)
    (hsym : IsSymmetricRfiPair f₀ f₁) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (x : ℝ) :
    escapeProb f₀ f₁ p (1 - x) = 1 - escapeProb f₀ f₁ (1 - p) x := by
  have hset : {ω : BinarySeq | Tendsto (rfiSeq f₀ f₁ (1 - x) ω) atTop atTop} =
      flipSet {ω : BinarySeq | Tendsto (rfiSeq f₀ f₁ x ω) atTop atBot} := by
    ext ω
    simp only [mem_ofPred_eq, mem_flipSet]
    have hff := tendsto_atTop_one_sub_flipSeq_iff hsym x (flipSeq ω)
    rwa [flipSeq_flipSeq] at hff
  rw [escapeProb_def, hset,
    bernoulliPathMeasure_flipSet hp0.le hp1.le (h.measurableSet_rfiSeq_tendsto_atBot x),
    h.prob_rfiSeq_tendsto_atBot (sub_pos.mpr hp1) (sub_lt_self 1 hp0) x,
    escapeProb_def]

/-- Equation (4) (`eq:Fp-constant`, first identity) of Mitrea–Sterk: if $y \in [0, a]$ satisfies
$f_0(y) = x \in [0, 1]$, then $F_p(y) = p F_p(x)$. -/
theorem IsRfiPair.escapeProb_eq_mul_of_map_zero {f₀ f₁ : ℝ → ℝ} (h : IsRfiPair f₀ f₁)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {a b s : ℝ}
    (hp : 0 < a ∧ a ≤ b ∧ b < 1 ∧ 1 < s ∧
      f₀ 0 = 0 ∧ f₀ a = 1 ∧ f₁ b = 0 ∧ f₁ 1 = 1 ∧
      (∀ x ≤ 0, f₀ x ≤ s * x) ∧
      (∀ x ≥ a, f₀ x ≥ 1 + s * (x - a)) ∧
      (∀ x ≤ b, f₁ x ≤ s * (x - b)) ∧
      (∀ x ≥ 1, f₁ x ≥ 1 + s * (x - 1)))
    {x y : ℝ} (hy : y ∈ Icc 0 a) (hfy : f₀ y = x) :
    escapeProb f₀ f₁ p y = p * escapeProb f₀ f₁ p x := by
  rcases hp with ⟨_, hab, _, _, _, _, hf1b, _⟩
  have hf1y : f₁ y ≤ 0 := by
    calc f₁ y ≤ f₁ a := h.strictMono_one.monotone hy.2
      _ ≤ f₁ b := h.strictMono_one.monotone hab
      _ = 0 := hf1b
  rw [h.escapeProb_functional_eq hp0 hp1 y, hfy, h.escapeProb_of_nonpos p hf1y]
  ring

/-- Equation (4) (`eq:Fp-constant`, second identity) of Mitrea–Sterk: if $y \in [b, 1]$ satisfies
$f_1(y) = x \in [0, 1]$, then $F_p(y) = p + (1 - p) F_p(x)$. -/
theorem IsRfiPair.escapeProb_eq_add_mul_of_map_one {f₀ f₁ : ℝ → ℝ} (h : IsRfiPair f₀ f₁)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {a b s : ℝ}
    (hp : 0 < a ∧ a ≤ b ∧ b < 1 ∧ 1 < s ∧
      f₀ 0 = 0 ∧ f₀ a = 1 ∧ f₁ b = 0 ∧ f₁ 1 = 1 ∧
      (∀ x ≤ 0, f₀ x ≤ s * x) ∧
      (∀ x ≥ a, f₀ x ≥ 1 + s * (x - a)) ∧
      (∀ x ≤ b, f₁ x ≤ s * (x - b)) ∧
      (∀ x ≥ 1, f₁ x ≥ 1 + s * (x - 1)))
    {x y : ℝ} (hy : y ∈ Icc b 1) (hfy : f₁ y = x) :
    escapeProb f₀ f₁ p y = p + (1 - p) * escapeProb f₀ f₁ p x := by
  rcases hp with ⟨_, hab, _, _, _, hf0a, _, _⟩
  have hf0y : 1 ≤ f₀ y := by
    calc (1 : ℝ) = f₀ a := hf0a.symm
      _ ≤ f₀ b := h.strictMono_zero.monotone hab
      _ ≤ f₀ y := h.strictMono_zero.monotone hy.1
  rw [h.escapeProb_functional_eq hp0.le hp1.le y, hfy, h.escapeProb_of_one_le hp0 hp1 hf0y]
  ring

/-- Recursively defined constancy sets $C_0 = [a, b]$ and $C_{n+1} = f_0^{-1}(C_n) \cup
f_1^{-1}(C_n)$ (Equation (5) of Mitrea–Sterk). -/
def plateauSet (f₀ f₁ : ℝ → ℝ) (a b : ℝ) : ℕ → Set ℝ
  | 0 => Icc a b
  | n + 1 => (f₀ ⁻¹' plateauSet f₀ f₁ a b n) ∪ (f₁ ⁻¹' plateauSet f₀ f₁ a b n)

@[simp]
lemma plateauSet_zero (f₀ f₁ : ℝ → ℝ) (a b : ℝ) :
    plateauSet f₀ f₁ a b 0 = Icc a b := by
  unfold plateauSet
  rfl

@[simp]
lemma plateauSet_succ (f₀ f₁ : ℝ → ℝ) (a b : ℝ) (n : ℕ) :
    plateauSet f₀ f₁ a b (n + 1) =
      (f₀ ⁻¹' plateauSet f₀ f₁ a b n) ∪ (f₁ ⁻¹' plateauSet f₀ f₁ a b n) := by
  rw [plateauSet]

/-- Individual connected branch $C_{n,\alpha}$ of $C_n$ indexed by a binary word
$\alpha : \mathrm{Fin}\ n \to \mathrm{Bool}$. -/
def plateauBranch (f₀ f₁ : ℝ → ℝ) (a b : ℝ) : {n : ℕ} → (Fin n → Bool) → Set ℝ
  | 0, _ => Icc a b
  | _ + 1, α =>
    (if α 0 then f₁ else f₀) ⁻¹' plateauBranch f₀ f₁ a b (Fin.tail α)

lemma plateauSet_eq_iUnion_plateauBranch (f₀ f₁ : ℝ → ℝ) (a b : ℝ) (n : ℕ) :
    plateauSet f₀ f₁ a b n = ⋃ α : Fin n → Bool, plateauBranch f₀ f₁ a b α := by
  induction n with
  | zero =>
    ext x
    simp [plateauBranch]
  | succ m ih =>
    ext x
    simp only [plateauSet_succ, ih, mem_union, mem_preimage, mem_iUnion]
    constructor
    · rintro (⟨α, hα⟩ | ⟨α, hα⟩)
      · refine ⟨Fin.cons false α, ?_⟩
        unfold plateauBranch
        simpa using hα
      · refine ⟨Fin.cons true α, ?_⟩
        unfold plateauBranch
        simpa using hα
    · rintro ⟨α, hα⟩
      unfold plateauBranch at hα
      cases h0 : α 0
      · left
        refine ⟨Fin.tail α, ?_⟩
        simpa [h0] using hα
      · right
        refine ⟨Fin.tail α, ?_⟩
        simpa [h0] using hα

/-- Every plateau branch lies inside $[0, 1]$, and $F_p$ is constant on each branch
$C_{n,\alpha}$. -/
theorem IsRfiPair.plateauBranch_subset_and_const {f₀ f₁ : ℝ → ℝ} (h : IsRfiPair f₀ f₁)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {a b s : ℝ}
    (hp : 0 < a ∧ a ≤ b ∧ b < 1 ∧ 1 < s ∧
      f₀ 0 = 0 ∧ f₀ a = 1 ∧ f₁ b = 0 ∧ f₁ 1 = 1 ∧
      (∀ x ≤ 0, f₀ x ≤ s * x) ∧
      (∀ x ≥ a, f₀ x ≥ 1 + s * (x - a)) ∧
      (∀ x ≤ b, f₁ x ≤ s * (x - b)) ∧
      (∀ x ≥ 1, f₁ x ≥ 1 + s * (x - 1)))
    (n : ℕ) (α : Fin n → Bool) :
    plateauBranch f₀ f₁ a b α ⊆ Icc (0 : ℝ) 1 ∧
      ∃ c : ℝ, ∀ x ∈ plateauBranch f₀ f₁ a b α, escapeProb f₀ f₁ p x = c := by
  rcases hp with ⟨ha0, hab, hb1, hs, hf00, hf0a, hf1b, hf11, hf0_le, hf0_ge, hf1_le, hf1_ge⟩
  have hp_full : 0 < a ∧ a ≤ b ∧ b < 1 ∧ 1 < s ∧
      f₀ 0 = 0 ∧ f₀ a = 1 ∧ f₁ b = 0 ∧ f₁ 1 = 1 ∧
      (∀ x ≤ 0, f₀ x ≤ s * x) ∧
      (∀ x ≥ a, f₀ x ≥ 1 + s * (x - a)) ∧
      (∀ x ≤ b, f₁ x ≤ s * (x - b)) ∧
      (∀ x ≥ 1, f₁ x ≥ 1 + s * (x - 1)) :=
    ⟨ha0, hab, hb1, hs, hf00, hf0a, hf1b, hf11, hf0_le, hf0_ge, hf1_le, hf1_ge⟩
  induction n with
  | zero =>
    unfold plateauBranch
    refine ⟨fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩, p, fun x hx ↦ ?_⟩
    exact h.escapeProb_eq_on_Icc hp0 hp1 hp_full hx
  | succ m ih =>
    obtain ⟨hsub, c, hc⟩ := ih (Fin.tail α)
    unfold plateauBranch
    cases h0 : α 0
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hpre_sub : f₀ ⁻¹' plateauBranch f₀ f₁ a b (Fin.tail α) ⊆ Icc 0 a := by
        intro x hx
        have hfx := hsub hx
        refine ⟨?_, ?_⟩
        · by_contra hlt
          push Not at hlt
          have hlt0 : f₀ x < 0 := by
            calc f₀ x < f₀ 0 := h.strictMono_zero hlt
              _ = 0 := hf00
          linarith [hfx.1]
        · by_contra hgt
          push Not at hgt
          have hgt1 : 1 < f₀ x := by
            calc (1 : ℝ) = f₀ a := hf0a.symm
              _ < f₀ x := h.strictMono_zero hgt
          linarith [hfx.2]
      refine ⟨hpre_sub.trans (fun x hx ↦ ⟨hx.1, by linarith [hx.2]⟩), p * c, fun x hx ↦ ?_⟩
      rw [h.escapeProb_eq_mul_of_map_zero hp0.le hp1.le hp_full (hpre_sub hx) rfl, hc _ hx]
    · simp only [↓reduceIte]
      have hpre_sub : f₁ ⁻¹' plateauBranch f₀ f₁ a b (Fin.tail α) ⊆ Icc b 1 := by
        intro x hx
        have hfx := hsub hx
        refine ⟨?_, ?_⟩
        · by_contra hlt
          push Not at hlt
          have hlt0 : f₁ x < 0 := by
            calc f₁ x < f₁ b := h.strictMono_one hlt
              _ = 0 := hf1b
          linarith [hfx.1]
        · by_contra hgt
          push Not at hgt
          have hgt1 : 1 < f₁ x := by
            calc (1 : ℝ) = f₁ 1 := hf11.symm
              _ < f₁ x := h.strictMono_one hgt
          linarith [hfx.2]
      refine ⟨hpre_sub.trans (fun x hx ↦ ⟨by linarith [hx.1], hx.2⟩),
        p + (1 - p) * c, fun x hx ↦ ?_⟩
      rw [h.escapeProb_eq_add_mul_of_map_one hp0 hp1 hp_full (hpre_sub hx) rfl, hc _ hx]

/-- Pointwise Bellman averaging operator $(TF)(x) = p F(f_0(x)) + (1 - p) F(f_1(x))$. -/
def rfiBellmanFun (f₀ f₁ : ℝ → ℝ) (p : ℝ) (F : ℝ → ℝ) (x : ℝ) : ℝ :=
  p * F (f₀ x) + (1 - p) * F (f₁ x)

lemma rfiBellmanFun_def (f₀ f₁ : ℝ → ℝ) (p : ℝ) (F : ℝ → ℝ) (x : ℝ) :
    rfiBellmanFun f₀ f₁ p F x = p * F (f₀ x) + (1 - p) * F (f₁ x) := by
  unfold rfiBellmanFun
  rfl

/-- Contraction bound on general bounded functions in $\mathcal{V}$ (unnumbered lemma in
Section 2.3 of Mitrea–Sterk). -/
theorem IsRfiPair.abs_rfiBellmanFun_sub_le {f₀ f₁ : ℝ → ℝ} (h : IsRfiPair f₀ f₁)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {F G : ℝ → ℝ}
    (hF0 : ∀ x ≤ 0, F x = 0) (hF1 : ∀ x ≥ 1, F x = 1)
    (hG0 : ∀ x ≤ 0, G x = 0) (hG1 : ∀ x ≥ 1, G x = 1)
    {M : ℝ} (hM : ∀ x : ℝ, |F x - G x| ≤ M) (x : ℝ) :
    |rfiBellmanFun f₀ f₁ p F x - rfiBellmanFun f₀ f₁ p G x| ≤ max p (1 - p) * M := by
  obtain ⟨a, b, s, hp⟩ := h.exists_params
  rcases hp with ⟨ha0, hab, hb1, _, hf00, hf0a, hf1b, hf11, _⟩
  rw [rfiBellmanFun_def, rfiBellmanFun_def]
  by_cases hx0 : x ≤ 0
  · have hf0x : f₀ x ≤ 0 := hf00 ▸ h.strictMono_zero.monotone hx0
    have hf1x : f₁ x ≤ 0 := by
      calc f₁ x ≤ f₁ b := h.strictMono_one.monotone (by linarith)
        _ = 0 := hf1b
    rw [hF0 _ hf0x, hF0 _ hf1x, hG0 _ hf0x, hG0 _ hf1x]
    simp only [mul_zero, add_zero, sub_self, abs_zero]
    exact mul_nonneg (le_trans hp0 (le_max_left p (1 - p)))
      (le_trans (abs_nonneg _) (hM 0))
  · push Not at hx0
    by_cases hx1 : 1 ≤ x
    · have hf0x : 1 ≤ f₀ x := by
        calc (1 : ℝ) = f₀ a := hf0a.symm
          _ ≤ f₀ x := h.strictMono_zero.monotone (by linarith)
      have hf1x : 1 ≤ f₁ x := hf11 ▸ h.strictMono_one.monotone hx1
      rw [hF1 _ hf0x, hF1 _ hf1x, hG1 _ hf0x, hG1 _ hf1x]
      simp only [mul_one, sub_self, abs_zero]
      exact mul_nonneg (le_trans hp0 (le_max_left p (1 - p)))
        (le_trans (abs_nonneg _) (hM 0))
    · push Not at hx1
      by_cases hxa : x ≤ a
      · have hf1x : f₁ x ≤ 0 := by
          calc f₁ x ≤ f₁ a := h.strictMono_one.monotone hxa
            _ ≤ f₁ b := h.strictMono_one.monotone hab
            _ = 0 := hf1b
        rw [hF0 _ hf1x, hG0 _ hf1x]
        have hdiff : |p * F (f₀ x) + (1 - p) * 0 - (p * G (f₀ x) + (1 - p) * 0)| =
            p * |F (f₀ x) - G (f₀ x)| := by
          have h1 : p * F (f₀ x) + (1 - p) * 0 - (p * G (f₀ x) + (1 - p) * 0) =
              p * (F (f₀ x) - G (f₀ x)) := by ring
          rw [h1, abs_mul, abs_of_nonneg hp0]
        rw [hdiff]
        exact mul_le_mul (le_max_left p (1 - p)) (hM (f₀ x)) (abs_nonneg _)
          (le_trans hp0 (le_max_left p (1 - p)))
      · push Not at hxa
        have hf0x : 1 ≤ f₀ x := by
          calc (1 : ℝ) = f₀ a := hf0a.symm
            _ ≤ f₀ x := h.strictMono_zero.monotone hxa.le
        rw [hF1 _ hf0x, hG1 _ hf0x]
        by_cases hxb : b ≤ x
        · have hdiff : |p * 1 + (1 - p) * F (f₁ x) - (p * 1 + (1 - p) * G (f₁ x))| =
              (1 - p) * |F (f₁ x) - G (f₁ x)| := by
            have h1 : p * 1 + (1 - p) * F (f₁ x) - (p * 1 + (1 - p) * G (f₁ x)) =
                (1 - p) * (F (f₁ x) - G (f₁ x)) := by ring
            rw [h1, abs_mul, abs_of_nonneg (sub_nonneg.mpr hp1)]
          rw [hdiff]
          exact mul_le_mul (le_max_right p (1 - p)) (hM (f₁ x)) (abs_nonneg _)
            (le_trans hp0 (le_max_left p (1 - p)))
        · push Not at hxb
          have hf1x : f₁ x ≤ 0 := by
            calc f₁ x ≤ f₁ b := h.strictMono_one.monotone hxb.le
              _ = 0 := hf1b
          rw [hF0 _ hf1x, hG0 _ hf1x]
          simp only [mul_one, mul_zero, add_zero, sub_self, abs_zero]
          exact mul_nonneg (le_trans hp0 (le_max_left p (1 - p)))
            (le_trans (abs_nonneg _) (hM 0))

/-- Bellman averaging operator $T : (\mathbb{R} \to_b \mathbb{R}) \to (\mathbb{R} \to_b
\mathbb{R})$ on bounded continuous functions. -/
noncomputable def rfiBellmanOp (f₀ f₁ : ℝ → ℝ) (hf₀ : Continuous f₀) (hf₁ : Continuous f₁)
    (p : ℝ) (F : ℝ →ᵇ ℝ) : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨rfiBellmanFun f₀ f₁ p F,
      (continuous_const.mul (F.continuous.comp hf₀)).add
        (continuous_const.mul (F.continuous.comp hf₁))⟩
    (2 * (|p| * ‖F‖ + |1 - p| * ‖F‖))
    (fun x y ↦ by
      have hbound : ∀ z : ℝ, |rfiBellmanFun f₀ f₁ p F z| ≤ |p| * ‖F‖ + |1 - p| * ‖F‖ := by
        intro z
        rw [rfiBellmanFun_def]
        calc |p * F (f₀ z) + (1 - p) * F (f₁ z)|
            ≤ |p * F (f₀ z)| + |(1 - p) * F (f₁ z)| := abs_add_le _ _
          _ = |p| * |F (f₀ z)| + |1 - p| * |F (f₁ z)| := by rw [abs_mul, abs_mul]
          _ ≤ |p| * ‖F‖ + |1 - p| * ‖F‖ := by
              gcongr
              · exact Real.norm_eq_abs (F (f₀ z)) ▸ F.norm_coe_le_norm (f₀ z)
              · exact Real.norm_eq_abs (F (f₁ z)) ▸ F.norm_coe_le_norm (f₁ z)
      rw [Real.dist_eq]
      calc |rfiBellmanFun f₀ f₁ p F x - rfiBellmanFun f₀ f₁ p F y|
          ≤ |rfiBellmanFun f₀ f₁ p F x| + |rfiBellmanFun f₀ f₁ p F y| := abs_sub _ _
        _ ≤ (|p| * ‖F‖ + |1 - p| * ‖F‖) + (|p| * ‖F‖ + |1 - p| * ‖F‖) :=
            add_le_add (hbound x) (hbound y)
        _ = 2 * (|p| * ‖F‖ + |1 - p| * ‖F‖) := by ring)

@[simp]
lemma rfiBellmanOp_apply (f₀ f₁ : ℝ → ℝ) (hf₀ : Continuous f₀) (hf₁ : Continuous f₁)
    (p : ℝ) (F : ℝ →ᵇ ℝ) (x : ℝ) :
    rfiBellmanOp f₀ f₁ hf₀ hf₁ p F x = p * F (f₀ x) + (1 - p) * F (f₁ x) := by
  unfold rfiBellmanOp rfiBellmanFun
  rfl

/-- Closed subspace $\mathcal{V} = \{F \in \mathcal{B} : F|_{(-\infty,0]} \equiv 0 \text{ and }
F|_{[1,\infty)} \equiv 1\}$ of bounded continuous functions. -/
def normalizedBoundedContinuous : Set (ℝ →ᵇ ℝ) :=
  {F | (∀ x ≤ 0, F x = 0) ∧ (∀ x ≥ 1, F x = 1)}

lemma isClosed_normalizedBoundedContinuous : IsClosed normalizedBoundedContinuous := by
  have heq : normalizedBoundedContinuous =
      (⋂ x ∈ Iic (0 : ℝ), {F : ℝ →ᵇ ℝ | F x = 0}) ∩
        (⋂ x ∈ Ici (1 : ℝ), {F : ℝ →ᵇ ℝ | F x = 1}) := by
    ext F
    simp [normalizedBoundedContinuous]
  rw [heq]
  refine IsClosed.inter ?_ ?_
  · refine isClosed_biInter fun x _ ↦ ?_
    exact isClosed_eq (continuous_eval_const x) continuous_const
  · refine isClosed_biInter fun x _ ↦ ?_
    exact isClosed_eq (continuous_eval_const x) continuous_const

/-- Invariance of $\mathcal{V}$ under the Bellman operator $T$ (Lemma in Section 2.3(i)). -/
theorem IsRfiPair.mapsTo_rfiBellmanOp {f₀ f₁ : ℝ → ℝ} (h : IsRfiPair f₀ f₁) (p : ℝ) :
    MapsTo (rfiBellmanOp f₀ f₁ h.continuous_zero h.continuous_one p)
      normalizedBoundedContinuous normalizedBoundedContinuous := by
  obtain ⟨a, b, s, hp⟩ := h.exists_params
  rcases hp with ⟨ha0, hab, hb1, _, hf00, hf0a, hf1b, hf11, _⟩
  intro F hF
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have hf0x : f₀ x ≤ 0 := hf00 ▸ h.strictMono_zero.monotone hx
    have hf1x : f₁ x ≤ 0 := by
      calc f₁ x ≤ f₁ b := h.strictMono_one.monotone (by linarith)
        _ = 0 := hf1b
    rw [rfiBellmanOp_apply, hF.1 _ hf0x, hF.1 _ hf1x]
    ring
  · have hf0x : 1 ≤ f₀ x := by
      calc (1 : ℝ) = f₀ a := hf0a.symm
        _ ≤ f₀ x := h.strictMono_zero.monotone (by linarith)
    have hf1x : 1 ≤ f₁ x := hf11 ▸ h.strictMono_one.monotone hx
    rw [rfiBellmanOp_apply, hF.2 _ hf0x, hF.2 _ hf1x]
    ring

/-- Contraction property of $T$ on $\mathcal{V}$ with factor $\max\{p, 1 - p\} < 1$ (Lemma in
Section 2.3(ii)). -/
theorem IsRfiPair.contractingWith_rfiBellmanOp {f₀ f₁ : ℝ → ℝ} (h : IsRfiPair f₀ f₁)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ContractingWith ⟨max p (1 - p), le_trans hp0.le (le_max_left p (1 - p))⟩
      ((h.mapsTo_rfiBellmanOp p).restrict
        (rfiBellmanOp f₀ f₁ h.continuous_zero h.continuous_one p)
        normalizedBoundedContinuous normalizedBoundedContinuous) := by
  refine ⟨show (⟨max p (1 - p), le_trans hp0.le (le_max_left p (1 - p))⟩ : ℝ≥0) < 1 from
    max_lt hp1 (by linarith), ?_⟩
  refine LipschitzWith.of_dist_le_mul fun ⟨F, hF⟩ ⟨G, hG⟩ ↦ ?_
  change dist (rfiBellmanOp f₀ f₁ h.continuous_zero h.continuous_one p F)
      (rfiBellmanOp f₀ f₁ h.continuous_zero h.continuous_one p G) ≤
    max p (1 - p) * dist F G
  rw [BoundedContinuousFunction.dist_le (mul_nonneg
    (le_trans hp0.le (le_max_left p (1 - p))) dist_nonneg)]
  intro x
  rw [Real.dist_eq]
  exact h.abs_rfiBellmanFun_sub_le hp0.le hp1.le hF.1 hF.2 hG.1 hG.2
    (fun z ↦ Real.dist_eq (F z) (G z) ▸ BoundedContinuousFunction.dist_coe_le_dist z) x

/-- Piecewise linear initial approximation $F_{p,0}(x) = \max(0, \min(1, x))$. -/
noncomputable def escapeApproxInit : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun x : ℝ ↦ max 0 (min 1 x),
      continuous_const.max (continuous_const.min continuous_id)⟩
    1
    (fun x y ↦ by
      rw [Real.dist_eq]
      dsimp only [ContinuousMap.coe_mk]
      have hx0 : 0 ≤ max (0 : ℝ) (min 1 x) := le_max_left 0 _
      have hx1 : max (0 : ℝ) (min 1 x) ≤ 1 := max_le zero_le_one (min_le_left 1 x)
      have hy0 : 0 ≤ max (0 : ℝ) (min 1 y) := le_max_left 0 _
      have hy1 : max (0 : ℝ) (min 1 y) ≤ 1 := max_le zero_le_one (min_le_left 1 y)
      rw [abs_le]
      constructor <;> linarith)

@[simp]
lemma escapeApproxInit_apply (x : ℝ) :
    escapeApproxInit x = max 0 (min 1 x) := by
  unfold escapeApproxInit
  rfl

lemma escapeApproxInit_mem_normalized :
    escapeApproxInit ∈ normalizedBoundedContinuous := by
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · simp [min_eq_right (le_trans hx zero_le_one), max_eq_left hx]
  · simp [min_eq_left hx]

/-- Exponential error bound $d(F_p, F_{p,k}) \le \max\{p, 1 - p\}^k$ for the successive
approximations $F_{p,k} = T^k F_{p,0}$. -/
theorem IsRfiPair.abs_escapeProb_sub_iterate_le {f₀ f₁ : ℝ → ℝ} (h : IsRfiPair f₀ f₁)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (k : ℕ) (x : ℝ) :
    |escapeProb f₀ f₁ p x -
      ((rfiBellmanOp f₀ f₁ h.continuous_zero h.continuous_one p)^[k] escapeApproxInit) x| ≤
      max p (1 - p) ^ k := by
  let T := rfiBellmanOp f₀ f₁ h.continuous_zero h.continuous_one p
  have hmem : ∀ m : ℕ, T^[m] escapeApproxInit ∈ normalizedBoundedContinuous := by
    intro m
    induction m with
    | zero => exact escapeApproxInit_mem_normalized
    | succ d ih =>
      rw [Function.iterate_succ_apply']
      exact h.mapsTo_rfiBellmanOp p ih
  have hstep : ∀ m : ℕ, ∀ z : ℝ,
      |escapeProb f₀ f₁ p z - (T^[m] escapeApproxInit) z| ≤ max p (1 - p) ^ m := by
    intro m
    induction m with
    | zero =>
      intro z
      simp only [Function.iterate_zero_apply, pow_zero]
      have h1 : 0 ≤ escapeProb f₀ f₁ p z := escapeProb_nonneg f₀ f₁ p z
      have h2 : escapeProb f₀ f₁ p z ≤ 1 := escapeProb_le_one f₀ f₁ p z
      have h3 : 0 ≤ escapeApproxInit z := by
        rw [escapeApproxInit_apply]
        exact le_max_left 0 _
      have h4 : escapeApproxInit z ≤ 1 := by
        rw [escapeApproxInit_apply]
        exact max_le zero_le_one (min_le_left 1 z)
      rw [abs_le]
      constructor <;> linarith
    | succ d ih =>
      intro z
      rw [Function.iterate_succ_apply', h.escapeProb_functional_eq hp0.le hp1.le z]
      have heq : p * escapeProb f₀ f₁ p (f₀ z) + (1 - p) * escapeProb f₀ f₁ p (f₁ z) -
          (T (T^[d] escapeApproxInit)) z =
          rfiBellmanFun f₀ f₁ p (escapeProb f₀ f₁ p) z -
            rfiBellmanFun f₀ f₁ p (T^[d] escapeApproxInit) z := rfl
      rw [heq, pow_succ']
      exact h.abs_rfiBellmanFun_sub_le hp0.le hp1.le
        (fun w hw ↦ h.escapeProb_of_nonpos p hw)
        (fun w hw ↦ h.escapeProb_of_one_le hp0 hp1 hw)
        (hmem d).1 (hmem d).2 ih z
  exact hstep k x

/-- Uniform convergence $F_{p,k} \to F_p$ and continuity of $F_p$ (Section 2.3 of
Mitrea–Sterk). -/
theorem IsRfiPair.tendstoUniformly_escapeApprox {f₀ f₁ : ℝ → ℝ} (h : IsRfiPair f₀ f₁)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    TendstoUniformly
      (fun k : ℕ ↦
        ⇑((rfiBellmanOp f₀ f₁ h.continuous_zero h.continuous_one p)^[k] escapeApproxInit))
      (escapeProb f₀ f₁ p) atTop := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  let μ := max p (1 - p)
  have hμ0 : 0 ≤ μ := le_trans hp0.le (le_max_left p (1 - p))
  have hμ1 : μ < 1 := max_lt hp1 (by linarith)
  have htend : Tendsto (fun k : ℕ ↦ μ ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hμ0 hμ1
  filter_upwards [(tendsto_order.mp htend).2 ε hε] with k hk x
  dsimp only [μ] at hk
  have hsub := h.abs_escapeProb_sub_iterate_le hp0 hp1 k x
  rw [Real.dist_eq]
  exact lt_of_le_of_lt hsub hk

/-- Continuity of the escape probability function $F_p : \mathbb{R} \to \mathbb{R}$ for every
$0 < p < 1$. -/
@[fun_prop]
theorem IsRfiPair.continuous_escapeProb {f₀ f₁ : ℝ → ℝ} (h : IsRfiPair f₀ f₁)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    Continuous (escapeProb f₀ f₁ p) := by
  refine (h.tendstoUniformly_escapeApprox hp0 hp1).continuous ?_
  exact Filter.Frequently.of_forall fun k ↦
    ((rfiBellmanOp f₀ f₁ h.continuous_zero h.continuous_one p)^[k] escapeApproxInit).continuous

/-- Uniqueness of bounded fixed points of $T$ in $\mathcal{V}$: any bounded function $G$
satisfying $G|_{(-\infty,0]} \equiv 0$, $G|_{[1,\infty)} \equiv 1$, and $TG = G$ equals $F_p$. -/
theorem IsRfiPair.eq_escapeProb_of_fixedPt {f₀ f₁ : ℝ → ℝ} (h : IsRfiPair f₀ f₁)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {G : ℝ → ℝ}
    (hbdd : ∃ C : ℝ, ∀ x : ℝ, |G x| ≤ C)
    (hG0 : ∀ x ≤ 0, G x = 0) (hG1 : ∀ x ≥ 1, G x = 1)
    (hfix : ∀ x : ℝ, rfiBellmanFun f₀ f₁ p G x = G x) :
    G = escapeProb f₀ f₁ p := by
  obtain ⟨C, hC⟩ := hbdd
  let μ := max p (1 - p)
  have hμ0 : 0 ≤ μ := le_trans hp0.le (le_max_left p (1 - p))
  have hμ1 : μ < 1 := max_lt hp1 (by linarith)
  have hstep : ∀ n : ℕ, ∀ x : ℝ, |G x - escapeProb f₀ f₁ p x| ≤ μ ^ n * (|C| + 1) := by
    intro n
    induction n with
    | zero =>
      intro x
      simp only [pow_zero, one_mul]
      calc |G x - escapeProb f₀ f₁ p x|
          ≤ |G x| + |escapeProb f₀ f₁ p x| := abs_sub _ _
        _ ≤ C + 1 := add_le_add (hC x)
            (by rw [abs_of_nonneg (escapeProb_nonneg f₀ f₁ p x)]
                exact escapeProb_le_one f₀ f₁ p x)
        _ ≤ |C| + 1 := by linarith [le_abs_self C]
    | succ k ih =>
      intro x
      rw [← hfix x, h.escapeProb_functional_eq hp0.le hp1.le x]
      have heq : rfiBellmanFun f₀ f₁ p G x -
          (p * escapeProb f₀ f₁ p (f₀ x) + (1 - p) * escapeProb f₀ f₁ p (f₁ x)) =
          rfiBellmanFun f₀ f₁ p G x - rfiBellmanFun f₀ f₁ p (escapeProb f₀ f₁ p) x := rfl
      rw [heq, pow_succ', mul_assoc]
      exact h.abs_rfiBellmanFun_sub_le hp0.le hp1.le hG0 hG1
        (fun w hw ↦ h.escapeProb_of_nonpos p hw)
        (fun w hw ↦ h.escapeProb_of_one_le hp0 hp1 hw) ih x
  funext x
  have hzero : |G x - escapeProb f₀ f₁ p x| = 0 := by
    refine le_antisymm ?_ (abs_nonneg _)
    have htend : Tendsto (fun n : ℕ ↦ μ ^ n * (|C| + 1)) atTop (𝓝 (0 * (|C| + 1))) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one hμ0 hμ1).mul_const _
    rw [zero_mul] at htend
    exact ge_of_tendsto' htend (fun n ↦ hstep n x)
  exact sub_eq_zero.mp (abs_eq_zero.mp hzero)

end Papers.arxiv_2508_16327
