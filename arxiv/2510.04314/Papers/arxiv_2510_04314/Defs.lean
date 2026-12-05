module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Dukhovny, "Relative Divergence
   and Maximum Relative Divergence Principle for Grading Functions on Partially Ordered Sets",
   arXiv:2510.04314 (v1), https://arxiv.org/abs/2510.04314. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.RelIso.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.InformationTheory.KullbackLeibler.KLFun

/-!
# Basic Definitions and Properties of Relative Divergence for Grading Functions

Core definitions and foundational properties from Section 2 of Dukhovny
(`arXiv:2510.04314v1`): order-comonotonic grading functions on preorders and
chains, increments along finite and $\mathbb{Z}$-indexed chains, Relative Divergence
(RD), General Entropy, linearity and scaling laws, Gibbs' inequality, and
Lemma One (maximum of Shannon entropy on the simplex).

## Main declarations

- `IsGradingFunction`: strict order-preservation (`StrictMono`) of a real-valued
  function on a preorder, equivalent to `w < v ↔ F w < F v` on linear orders.
- `chainIncrement`: step difference `F (c k.succ) - F (c k.castSucc)` along a
  finite chain `c : Fin (n + 1) ↪o W`.
- `chainRelDiv`: Relative Divergence $\mathcal{D}(F \Vert G)\vert_c$ along a
  finite chain.
- `chainGeneralEntropy`: General Entropy $\mathcal{H}(F)\vert_c$ for unit null
  increments.
- `intChainRelDiv`: Relative Divergence along a countable $\mathbb{Z}$-indexed
  chain.
- `chainRelDiv_add_const`, `chainRelDiv_const_mul`,
  `chainGeneralEntropy_const_mul`, `chainGeneralEntropy_normalized`: shift,
  scaling, and normalization laws.
- `shannonEntropy_le_log`, `shannonEntropy_eq_log_iff`: Lemma One (maximum
  value $\ln n$ of Shannon entropy, attained uniquely at $p_i = 1/n$).

## Source correspondence

- Section 2 (`\label{Basics}`), Equations `(1)` (`\label{RDcountable}`) and
  `(2)` (`\label{RD-Shannon}`), linearity properties 1--3, and Lemma One
  in `MRDP_for_GFs_on_Posets.tex` (lines 53--116).
-/

namespace Papers.arxiv_2510_04314

open Finset Real

@[expose] public section

/-! ### Grading functions on preorders and chains -/

/-- A real-valued function `F` on a preorder `W` is a grading function (GF) if it
is strictly order-preserving (`StrictMono F`). On a linear order this is equivalent
to order-comonotonicity `w < v ↔ F w < F v`. -/
def IsGradingFunction {W : Type*} [Preorder W] (F : W → ℝ) : Prop :=
  StrictMono F

theorem isGradingFunction_def {W : Type*} [Preorder W] (F : W → ℝ) :
    IsGradingFunction F ↔ StrictMono F :=
  Iff.rfl

/-- On a linear order, `IsGradingFunction F` is equivalent to `w < v ↔ F w < F v`. -/
theorem isGradingFunction_iff_lt_iff_lt {W : Type*} [LinearOrder W] (F : W → ℝ) :
    IsGradingFunction F ↔ ∀ w v : W, w < v ↔ F w < F v := by
  refine ⟨fun h w v ↦ ⟨fun hwv ↦ h hwv, h.lt_iff_lt.mp⟩, fun h w v hwv ↦ (h w v).mp hwv⟩

/-- Strict inequality preservation for grading functions. -/
theorem IsGradingFunction.lt_of_lt {W : Type*} [Preorder W] {F : W → ℝ}
    (hF : IsGradingFunction F) {w v : W} (hwv : w < v) : F w < F v :=
  hF hwv

/-- Adding a constant preserves the grading-function property. -/
theorem IsGradingFunction.add_const {W : Type*} [Preorder W] {F : W → ℝ}
    (hF : IsGradingFunction F) (c : ℝ) : IsGradingFunction (fun w ↦ c + F w) :=
  fun _ _ hwv ↦ add_lt_add_right (hF hwv) c

/-- Positive scalar multiplication preserves the grading-function property. -/
theorem IsGradingFunction.const_mul {W : Type*} [Preorder W] {F : W → ℝ}
    (hF : IsGradingFunction F) {c : ℝ} (hc : 0 < c) : IsGradingFunction (fun w ↦ c * F w) :=
  fun _ _ hwv ↦ mul_lt_mul_of_pos_left (hF hwv) hc

/-- Precomposing a grading function with an order embedding yields a grading function. -/
theorem IsGradingFunction.comp_orderEmbedding {W₁ W₂ : Type*} [Preorder W₁] [Preorder W₂]
    {F : W₂ → ℝ} (hF : IsGradingFunction F) (e : W₁ ↪o W₂) :
    IsGradingFunction (F ∘ e) :=
  hF.comp e.strictMono

/-- The canonical indexing grading function `k ↦ (k : ℝ)` on `Fin (n + 1)`. -/
def natChainGF (n : ℕ) (k : Fin (n + 1)) : ℝ :=
  (k : ℝ)

@[simp]
theorem natChainGF_apply (n : ℕ) (k : Fin (n + 1)) :
    natChainGF n k = (k : ℝ) :=
  rfl

/-- The indexing function `natChainGF n` is a grading function on `Fin (n + 1)`. -/
theorem isGradingFunction_natChainGF (n : ℕ) :
    IsGradingFunction (natChainGF n) := by
  intro i j hij
  exact Nat.cast_lt.mpr hij

/-! ### Increments and Relative Divergence on finite and countable chains -/

/-- The `k`-th step increment `F (c k.succ) - F (c k.castSucc)` of `F` along a
finite chain `c : Fin (n + 1) ↪o W`. -/
def chainIncrement {W : Type*} [Preorder W] {n : ℕ}
    (F : W → ℝ) (c : Fin (n + 1) ↪o W) (k : Fin n) : ℝ :=
  F (c k.succ) - F (c k.castSucc)

@[simp]
theorem chainIncrement_apply {W : Type*} [Preorder W] {n : ℕ}
    (F : W → ℝ) (c : Fin (n + 1) ↪o W) (k : Fin n) :
    chainIncrement F c k = F (c k.succ) - F (c k.castSucc) :=
  rfl

/-- Every step increment of a grading function along a chain is strictly positive. -/
theorem chainIncrement_pos {W : Type*} [Preorder W] {n : ℕ} {F : W → ℝ}
    (hF : IsGradingFunction F) (c : Fin (n + 1) ↪o W) (k : Fin n) :
    0 < chainIncrement F c k := by
  rw [chainIncrement_apply, sub_pos]
  exact hF (c.strictMono Fin.castSucc_lt_succ)

/-- Along the identity chain on `Fin (n + 1)`, every increment of `natChainGF n` is `1`. -/
theorem chainIncrement_natChainGF_refl (n : ℕ) (k : Fin n) :
    chainIncrement (natChainGF n) (RelEmbedding.refl (· ≤ ·)) k = 1 := by
  simp [chainIncrement, natChainGF]

/-- Telescoping sum of increments on `Fin (n + 1)`. -/
theorem sum_fin_sub (n : ℕ) (g : Fin (n + 1) → ℝ) :
    ∑ k : Fin n, (g k.succ - g k.castSucc) = g (Fin.last n) - g 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    have h0 : (0 : Fin (n + 2)) = (0 : Fin (n + 1)).castSucc := rfl
    have hlast : (Fin.last n).succ = Fin.last (n + 1) := rfl
    have h : ∑ k : Fin n, (g k.castSucc.succ - g k.castSucc.castSucc) =
        g (Fin.last n).castSucc - g (0 : Fin (n + 1)).castSucc :=
      ih (fun i ↦ g i.castSucc)
    rw [h, h0, hlast]
    ring

/-- The increments of `F` along a chain telescope to `F (c (Fin.last n)) - F (c 0)`. -/
theorem sum_chainIncrement {W : Type*} [Preorder W] {n : ℕ}
    (F : W → ℝ) (c : Fin (n + 1) ↪o W) :
    ∑ k : Fin n, chainIncrement F c k = F (c (Fin.last n)) - F (c 0) :=
  sum_fin_sub n (fun i ↦ F (c i))

/-- Relative Divergence $\mathcal{D}(F \Vert G)\vert_c$ of `F` from `G` along a
finite chain `c : Fin (n + 1) ↪o W`. -/
noncomputable def chainRelDiv {W : Type*} [Preorder W] {n : ℕ}
    (F G : W → ℝ) (c : Fin (n + 1) ↪o W) : ℝ :=
  - ∑ k : Fin n, chainIncrement F c k *
      Real.log (chainIncrement F c k / chainIncrement G c k)

theorem chainRelDiv_def {W : Type*} [Preorder W] {n : ℕ}
    (F G : W → ℝ) (c : Fin (n + 1) ↪o W) :
    chainRelDiv F G c =
      - ∑ k : Fin n, chainIncrement F c k *
          Real.log (chainIncrement F c k / chainIncrement G c k) :=
  rfl

/-- General Entropy $\mathcal{H}(F)\vert_c$ along a finite chain `c`, corresponding
to unit null increments $g(e) = 1$ on every chain edge. -/
noncomputable def chainGeneralEntropy {W : Type*} [Preorder W] {n : ℕ}
    (F : W → ℝ) (c : Fin (n + 1) ↪o W) : ℝ :=
  - ∑ k : Fin n, chainIncrement F c k * Real.log (chainIncrement F c k)

theorem chainGeneralEntropy_def {W : Type*} [Preorder W] {n : ℕ}
    (F : W → ℝ) (c : Fin (n + 1) ↪o W) :
    chainGeneralEntropy F c =
      - ∑ k : Fin n, chainIncrement F c k * Real.log (chainIncrement F c k) :=
  rfl

/-- Relative Divergence from the natural indexing function `natChainGF n` equals
`chainGeneralEntropy`. -/
theorem chainRelDiv_natChainGF_refl {n : ℕ} (F : Fin (n + 1) → ℝ) :
    chainRelDiv F (natChainGF n) (RelEmbedding.refl (· ≤ ·)) =
      chainGeneralEntropy F (RelEmbedding.refl (· ≤ ·)) := by
  simp [chainRelDiv_def, chainGeneralEntropy_def]

/-- Relative Divergence along a countable $\mathbb{Z}$-indexed chain
`w : ℤ ↪o W` (Equation `(1)` of the source). -/
noncomputable def intChainRelDiv {W : Type*} [Preorder W]
    (F G : W → ℝ) (w : ℤ ↪o W) : ℝ :=
  - ∑' k : ℤ, (F (w k) - F (w (k - 1))) *
      Real.log ((F (w k) - F (w (k - 1))) / (G (w k) - G (w (k - 1))))

theorem intChainRelDiv_def {W : Type*} [Preorder W]
    (F G : W → ℝ) (w : ℤ ↪o W) :
    intChainRelDiv F G w =
      - ∑' k : ℤ, (F (w k) - F (w (k - 1))) *
          Real.log ((F (w k) - F (w (k - 1))) / (G (w k) - G (w (k - 1)))) :=
  rfl

/-! ### Linearity, scaling, and normalization laws -/

/-- Property 1 (finite chain): adding constants to `F` and `G` leaves Relative
Divergence unchanged. -/
theorem chainRelDiv_add_const {W : Type*} [Preorder W] {n : ℕ}
    (F G : W → ℝ) (c₀ : Fin (n + 1) ↪o W) (c d : ℝ) :
    chainRelDiv (fun w ↦ c + F w) (fun w ↦ d + G w) c₀ = chainRelDiv F G c₀ := by
  simp [chainRelDiv_def, chainIncrement_apply]

/-- Property 1 ($\mathbb{Z}$-indexed chain): adding constants to `F` and `G` leaves
Relative Divergence unchanged. -/
theorem intChainRelDiv_add_const {W : Type*} [Preorder W]
    (F G : W → ℝ) (w : ℤ ↪o W) (c d : ℝ) :
    intChainRelDiv (fun x ↦ c + F x) (fun x ↦ d + G x) w = intChainRelDiv F G w := by
  simp [intChainRelDiv_def]

/-- Property 2 (finite chain): simultaneous nonzero scaling of `F` and `G` scales
Relative Divergence by `c`. -/
theorem chainRelDiv_const_mul {W : Type*} [Preorder W] {n : ℕ}
    (F G : W → ℝ) (c₀ : Fin (n + 1) ↪o W) {c : ℝ} (hc : c ≠ 0) :
    chainRelDiv (fun w ↦ c * F w) (fun w ↦ c * G w) c₀ = c * chainRelDiv F G c₀ := by
  simp only [chainRelDiv_def, chainIncrement_apply, ← mul_sub]
  have hdiv : ∀ k : Fin n,
      (c * (F (c₀ k.succ) - F (c₀ k.castSucc))) / (c * (G (c₀ k.succ) - G (c₀ k.castSucc))) =
        (F (c₀ k.succ) - F (c₀ k.castSucc)) / (G (c₀ k.succ) - G (c₀ k.castSucc)) :=
    fun k ↦ mul_div_mul_left _ _ hc
  simp only [hdiv, mul_assoc, ← Finset.mul_sum, mul_neg]

/-- Property 2 ($\mathbb{Z}$-indexed chain): simultaneous nonzero scaling of `F` and `G`
scales Relative Divergence by `c`. -/
theorem intChainRelDiv_const_mul {W : Type*} [Preorder W]
    (F G : W → ℝ) (w : ℤ ↪o W) {c : ℝ} (hc : c ≠ 0) :
    intChainRelDiv (fun x ↦ c * F x) (fun x ↦ c * G x) w = c * intChainRelDiv F G w := by
  simp only [intChainRelDiv_def, ← mul_sub]
  have hdiv : ∀ k : ℤ,
      (c * (F (w k) - F (w (k - 1)))) / (c * (G (w k) - G (w (k - 1)))) =
        (F (w k) - F (w (k - 1))) / (G (w k) - G (w (k - 1))) :=
    fun k ↦ mul_div_mul_left _ _ hc
  simp only [hdiv, mul_assoc, tsum_mul_left, mul_neg]

/-- Property 3 (finite chain): scaling `F` by `c > 0` while keeping unit null increments
satisfies $\mathcal{H}(cF) = c\mathcal{H}(F) - (M - m)c\ln c$. -/
theorem chainGeneralEntropy_const_mul {W : Type*} [Preorder W] {n : ℕ} {F : W → ℝ}
    (hF : IsGradingFunction F) (c₀ : Fin (n + 1) ↪o W) {c : ℝ} (hc : 0 < c) :
    chainGeneralEntropy (fun w ↦ c * F w) c₀ =
      c * chainGeneralEntropy F c₀ -
        (F (c₀ (Fin.last n)) - F (c₀ 0)) * c * Real.log c := by
  have hterm : ∀ k : Fin n,
      chainIncrement (fun w ↦ c * F w) c₀ k * Real.log (chainIncrement (fun w ↦ c * F w) c₀ k) =
        c * (chainIncrement F c₀ k * Real.log (chainIncrement F c₀ k)) +
          chainIncrement F c₀ k * c * Real.log c := by
    intro k
    have hk : 0 < chainIncrement F c₀ k := chainIncrement_pos hF c₀ k
    have hinc : chainIncrement (fun w ↦ c * F w) c₀ k = c * chainIncrement F c₀ k := by
      simp [chainIncrement_apply, mul_sub]
    rw [hinc, Real.log_mul hc.ne' hk.ne']
    ring
  simp only [chainGeneralEntropy_def, hterm, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul, sum_chainIncrement]
  ring

/-- Normalized grading function $\hat{F}(w) = (F(w) - m) / (M - m)$ on `[m, M]`. -/
noncomputable def normalizedGF {W : Type*} (m M : ℝ) (F : W → ℝ) (w : W) : ℝ :=
  (F w - m) / (M - m)

@[simp]
theorem normalizedGF_apply {W : Type*} (m M : ℝ) (F : W → ℝ) (w : W) :
    normalizedGF m M F w = (F w - m) / (M - m) :=
  rfl

/-- Exact General Entropy relation between `F` and its normalized version `normalizedGF m M F`
where $m = F(c_0(0))$ and $M = F(c_0(\mathrm{last}\; n))$. -/
theorem chainGeneralEntropy_normalized {W : Type*} [Preorder W] {n : ℕ} {F : W → ℝ}
    (hF : IsGradingFunction F) (c₀ : Fin (n + 1) ↪o W) (hn : 0 < n) :
    let m := F (c₀ 0)
    let M := F (c₀ (Fin.last n))
    chainGeneralEntropy F c₀ =
      (M - m) * chainGeneralEntropy (normalizedGF m M F) c₀ -
        (M - m) * Real.log (M - m) := by
  intro m M
  have hmM : m < M := by
    apply hF
    apply c₀.strictMono
    exact Fin.pos_iff_ne_zero.mpr (by simpa [Fin.ext_iff] using hn.ne')
  have hMm_pos : 0 < M - m := sub_pos.mpr hmM
  have hF_eq : F = fun w ↦ m + (M - m) * normalizedGF m M F w := by
    ext w
    simp only [normalizedGF_apply]
    field_simp [hMm_pos.ne']
    ring
  have hFhat_gf : IsGradingFunction (normalizedGF m M F) := by
    intro w v hwv
    simp only [normalizedGF_apply]
    exact div_lt_div_of_pos_right (sub_lt_sub_right (hF hwv) m) hMm_pos
  have hshift : chainGeneralEntropy (fun w ↦ m + (M - m) * normalizedGF m M F w) c₀ =
      chainGeneralEntropy (fun w ↦ (M - m) * normalizedGF m M F w) c₀ := by
    simp [chainGeneralEntropy_def, chainIncrement_apply]
  have hrange : normalizedGF m M F (c₀ (Fin.last n)) - normalizedGF m M F (c₀ 0) = 1 := by
    simp only [normalizedGF_apply, m, M, sub_self, zero_div, sub_zero]
    exact div_self hMm_pos.ne'
  calc
    chainGeneralEntropy F c₀
        = chainGeneralEntropy (fun w ↦ m + (M - m) * normalizedGF m M F w) c₀ := by
          conv_lhs => rw [hF_eq]
    _ = chainGeneralEntropy (fun w ↦ (M - m) * normalizedGF m M F w) c₀ := hshift
    _ = (M - m) * chainGeneralEntropy (normalizedGF m M F) c₀ -
          (normalizedGF m M F (c₀ (Fin.last n)) - normalizedGF m M F (c₀ 0)) *
            (M - m) * Real.log (M - m) :=
          chainGeneralEntropy_const_mul hFhat_gf c₀ hMm_pos
    _ = (M - m) * chainGeneralEntropy (normalizedGF m M F) c₀ -
          (M - m) * Real.log (M - m) := by
          rw [hrange, one_mul]

/-! ### Gibbs' inequality and Lemma One -/

private lemma neg_mul_log_div_eq_klFun {x a : ℝ} (ha : 0 < a) :
    - (x * Real.log (x / a)) = a - x - a * InformationTheory.klFun (x / a) := by
  rw [InformationTheory.klFun_apply]
  have h1 : a * (x / a) = x := mul_div_cancel₀ x ha.ne'
  calc
    - (x * Real.log (x / a))
        = - (a * (x / a) * Real.log (x / a)) := by rw [h1]
    _ = a - a * (x / a) - a * ((x / a) * Real.log (x / a) + 1 - x / a) := by ring
    _ = a - x - a * ((x / a) * Real.log (x / a) + 1 - x / a) := by rw [h1]

/-- Gibbs' inequality in unnormalized form: for `f i ≥ 0` and `a i > 0`,
$-\sum_{i \in s} f_i \ln(f_i / a_i) \le \sum_{i \in s} a_i - \sum_{i \in s} f_i$. -/
theorem sum_neg_mul_log_div_le {ι : Type*} (s : Finset ι) {f a : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (ha : ∀ i ∈ s, 0 < a i) :
    - ∑ i ∈ s, f i * Real.log (f i / a i) ≤ ∑ i ∈ s, a i - ∑ i ∈ s, f i := by
  rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  have hai := ha i hi
  rw [neg_mul_log_div_eq_klFun hai]
  have hkl : 0 ≤ InformationTheory.klFun (f i / a i) :=
    InformationTheory.klFun_nonneg (div_nonneg (hf i hi) hai.le)
  nlinarith

/-- Equality case of Gibbs' inequality: equality holds iff `f i = a i` for all `i ∈ s`. -/
theorem sum_neg_mul_log_div_eq_iff {ι : Type*} (s : Finset ι) {f a : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (ha : ∀ i ∈ s, 0 < a i) :
    (- ∑ i ∈ s, f i * Real.log (f i / a i) = ∑ i ∈ s, a i - ∑ i ∈ s, f i) ↔
      ∀ i ∈ s, f i = a i := by
  constructor
  · intro heq i hi
    have hdiff : ∑ j ∈ s, a j * InformationTheory.klFun (f j / a j) = 0 := by
      have hsum :
          ∑ j ∈ s, (a j - f j) - ∑ j ∈ s, (- (f j * Real.log (f j / a j))) = 0 := by
        rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib]
        linarith
      have hterm : ∀ j ∈ s,
          (a j - f j) - (- (f j * Real.log (f j / a j))) =
            a j * InformationTheory.klFun (f j / a j) := by
        intro j hj
        rw [neg_mul_log_div_eq_klFun (ha j hj)]
        ring
      rwa [← Finset.sum_sub_distrib, Finset.sum_congr rfl hterm] at hsum
    have hnonneg : ∀ j ∈ s, 0 ≤ a j * InformationTheory.klFun (f j / a j) := fun j hj ↦
      mul_nonneg (ha j hj).le (InformationTheory.klFun_nonneg (div_nonneg (hf j hj) (ha j hj).le))
    have hi_zero : a i * InformationTheory.klFun (f i / a i) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hdiff i hi
    have hkl_zero : InformationTheory.klFun (f i / a i) = 0 :=
      (mul_eq_zero.mp hi_zero).resolve_left (ha i hi).ne'
    have hdiv_one : f i / a i = 1 :=
      (InformationTheory.klFun_eq_zero_iff (div_nonneg (hf i hi) (ha i hi).le)).mp hkl_zero
    exact (div_eq_one_iff_eq (ha i hi).ne').mp hdiv_one
  · intro heq
    rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [heq i hi, div_self (ha i hi).ne', Real.log_one]
    ring

/-- **Lemma One** (upper bound): for any probability vector `p : Fin n → ℝ` (`n ≥ 1`),
Shannon entropy satisfies $-\sum_{i=1}^n p_i \ln p_i \le \ln n$. -/
theorem shannonEntropy_le_log {n : ℕ} (hn : 0 < n) {p : Fin n → ℝ}
    (hp_nonneg : ∀ i : Fin n, 0 ≤ p i) (hp_sum : ∑ i : Fin n, p i = 1) :
    - ∑ i : Fin n, p i * Real.log (p i) ≤ Real.log n := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let a : Fin n → ℝ := fun _ ↦ 1 / (n : ℝ)
  have ha : ∀ i ∈ (Finset.univ : Finset (Fin n)), 0 < a i := fun _ _ ↦ one_div_pos.mpr hn_pos
  have hg := sum_neg_mul_log_div_le Finset.univ (fun i _ ↦ hp_nonneg i) ha
  have hsum_a : ∑ i : Fin n, a i = 1 := by
    simp [a, mul_inv_cancel₀ hn_pos.ne']
  have hlog' : ∀ i : Fin n,
      p i * Real.log (p i / a i) = p i * Real.log (p i) + p i * Real.log n := by
    intro i
    by_cases hpi : p i = 0
    · simp [hpi]
    · simp only [a, one_div, div_inv_eq_mul, Real.log_mul hpi hn_pos.ne']
      ring
  simp only [hlog', Finset.sum_add_distrib, ← Finset.sum_mul, hp_sum, one_mul, hsum_a,
    sub_self] at hg
  linarith

/-- **Lemma One** (equality characterization): Shannon entropy of a probability
vector `p : Fin n → ℝ` (`n ≥ 1`) equals `\ln n` if and only if `p i = 1 / n`
for all `i`. -/
theorem shannonEntropy_eq_log_iff {n : ℕ} (hn : 0 < n) {p : Fin n → ℝ}
    (hp_nonneg : ∀ i : Fin n, 0 ≤ p i) (hp_sum : ∑ i : Fin n, p i = 1) :
    (- ∑ i : Fin n, p i * Real.log (p i) = Real.log n) ↔
      ∀ i : Fin n, p i = 1 / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let a : Fin n → ℝ := fun _ ↦ 1 / (n : ℝ)
  have ha : ∀ i ∈ (Finset.univ : Finset (Fin n)), 0 < a i := fun _ _ ↦ one_div_pos.mpr hn_pos
  have hsum_a : ∑ i : Fin n, a i = 1 := by
    simp [a, mul_inv_cancel₀ hn_pos.ne']
  have hlog' : ∀ i : Fin n,
      p i * Real.log (p i / a i) = p i * Real.log (p i) + p i * Real.log n := by
    intro i
    by_cases hpi : p i = 0
    · simp [hpi]
    · simp only [a, one_div, div_inv_eq_mul, Real.log_mul hpi hn_pos.ne']
      ring
  have heq_iff := sum_neg_mul_log_div_eq_iff Finset.univ (fun i _ ↦ hp_nonneg i) ha
  simp only [hlog', Finset.sum_add_distrib, ← Finset.sum_mul, hp_sum, one_mul, hsum_a,
    sub_self] at heq_iff
  constructor
  · intro h i
    have hneg : - (∑ i : Fin n, p i * Real.log (p i) + Real.log n) = 0 := by linarith
    exact (heq_iff.mp hneg) i (Finset.mem_univ i)
  · intro hunif
    have hneg : - (∑ i : Fin n, p i * Real.log (p i) + Real.log n) = 0 :=
      heq_iff.mpr fun i _ ↦ hunif i
    linarith

end

end Papers.arxiv_2510_04314
