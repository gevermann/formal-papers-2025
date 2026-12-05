module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lai Jiang, "Assouad dimension of the Takagi
   function", arXiv:2502.01140, https://arxiv.org/abs/2502.01140. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.TakagiFunction
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.EReal.Basic
public import Mathlib.Order.LiminfLimsup

import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.Monoid


/-!
# Takagi Class Functions, Partial Sums, and Lemmas 2.1–2.3

This module formalizes the Takagi class $f_{\mathbf{c}, b}$, the two-parameter and classical
Takagi functions $T_{a,b}$, $T_b$, $T$, the signed Takagi functions $f_{\mathbf{r}}$, their
partial sums $H_n$ and block sums $H_{n,m}$, the growth condition
$\limsup_{k \to \infty} b^k |c_k| < \infty$, the strip sets $S_n$, and Lemmas 2.1–2.3 of
Lai Jiang's *Assouad dimension of the Takagi function* (`arXiv:2502.01140`), proved in Lean with
standard axioms.

## Main declarations

* `takagiClass`, `takagiTwoParam`, `takagiGen`, `takagiClassical`, `signedTakagi`: the Takagi
  class $f_{\mathbf{c}, b}$ and its standard specializations.
* `partialSum`, `blockSum`: finite partial sums $H_n$ and block sums $H_{n, m}$, with
  decomposition `partialSum_add_blockSum` and continuity.
* `HasGrowthBound`, `hasGrowthBound_iff_exists_bdd`: the limsup growth condition
  $\limsup_{k \to \infty} b^k |c_k| < \infty$ and its equivalence with global boundedness of
  $k \mapsto b^k |c_k|$.
* `etaLimsup`, `etaSup`: the source constant $\max\{1, \limsup_{k \to \infty} b^k |c_k|\}$ and
  the global supremum constant $\max\{1, \sup_{k \in \mathbb{N}} b^k |c_k|\}$.
* `summable_abs_of_hasGrowthBound`, `summable_takagiClass_of_hasGrowthBound`,
  `continuous_takagiClass_of_hasGrowthBound`, `takagiClass_bound_of_hasGrowthBound`: summability,
  continuity, and uniform bounds for $f_{\mathbf{c}, b}$, plus specializations to $T_{a,b}$ and
  $f_{\mathbf{r}}$.
* `stripSet`, `abs_takagiClass_sub_partialSum_le`, `takagiClass_graph_subset_stripSet`,
  `abs_blockSum_le`: strip approximations and repaired covering estimates using `etaSup`.
* `partialSum_affine_on_halfGrid`: affine linearity of $H_n$ on every half-grid interval of
  length $(2 b^n)^{-1}$.
* `partialSum_lipschitz`, `blockSum_lipschitz`: repaired Lipschitz bounds for $H_n$ and
  $H_{n,m}$ using `etaSup`.
* `counterexample_lem_cover_etaLimsup`, `counterexample_lem_lips_etaLimsup`: concrete
  counterexamples showing that the literal statements with `etaLimsup` fail when an early term has
  $b^k |c_k| > \eta_{\limsup}$.

## Source correspondence

Read against `Takagi-Assouad-0314.tex`:
* Section 1.1 and Eqs. (1.1)–(1.2) (`eq:takagi-class`): `takagiClassical`, `takagiGen`,
  `takagiTwoParam`, `takagiClass`, `signedTakagi` (also Section 2 Example).
* Section 2 definitions: `HasGrowthBound`, `etaLimsup`, `partialSum`, `blockSum`, `stripSet`.
* `lem:cover` (Lemma 2.1, repaired with `etaSup`): `abs_takagiClass_sub_partialSum_le`,
  `takagiClass_graph_subset_stripSet`, `abs_blockSum_le`.
* `lem:linear` (Lemma 2.2, generalized to all `n : ℕ`, `i : ℤ`): `partialSum_affine_on_halfGrid`.
* `lem:lips` (Lemma 2.3, repaired with `etaSup`): `partialSum_lipschitz`, `blockSum_lipschitz`.

## Formalization Notes

* In `Takagi-Assouad-0314.tex` (`arXiv:2502.01140`), Section 2 sets
  $\eta = \max\{1, \limsup_{k \to \infty} b^k |c_k|\}$ (`etaLimsup`). The proofs of `lem:cover`
  and `lem:lips` use the inequality $b^k |c_k| \le \eta$ for all $k \ge n$ and $k \ge 0$,
  respectively, which does not hold when an early coefficient satisfies $b^k |c_k| > \eta$.
  Formal counterexamples with $b = 2$ and $c_1 = 10$ ($c_k = 0$ for $k \neq 1$) are proved in
  `counterexample_lem_cover_etaLimsup` and `counterexample_lem_lips_etaLimsup`. Replacing $\eta$
  with $\max\{1, \sup_{k \in \mathbb{N}} b^k |c_k|\}$ (`etaSup`) yields valid statements for all
  sequences satisfying `HasGrowthBound`.
* In `lem:linear`, the index upper bound is written $1 \le i \le 2 r^n$ instead of $1 \le i \le
  2 b^n$; `partialSum_affine_on_halfGrid` establishes half-grid affinity for all $n \in \mathbb{N}$
  and $i \in \mathbb{Z}$.
-/

public section

namespace Papers.arxiv_2502_01140

noncomputable section

open Filter Set

/-! ### Takagi class functions and partial sums -/

/-- The generalized Takagi-class function
`f_{c, b}(x) = ∑' n : ℕ, c n * distToInt ((b : ℝ) ^ n * x)`. -/
def takagiClass (c : ℕ → ℝ) (b : ℕ) (x : ℝ) : ℝ :=
  ∑' n : ℕ, c n * Real.distToInt ((b : ℝ) ^ n * x)

/-- Definitional unfolding lemma for `takagiClass`. -/
theorem takagiClass_def (c : ℕ → ℝ) (b : ℕ) (x : ℝ) :
    takagiClass c b x = ∑' n : ℕ, c n * Real.distToInt ((b : ℝ) ^ n * x) := by rfl

/-- The two-parameter Takagi function `T_{a, b}(x) = ∑' n : ℕ, a ^ n * distToInt (b ^ n * x)`. -/
def takagiTwoParam (a : ℝ) (b : ℕ) (x : ℝ) : ℝ :=
  takagiClass (fun n ↦ a ^ n) b x

/-- Definitional unfolding lemma for `takagiTwoParam`. -/
theorem takagiTwoParam_def (a : ℝ) (b : ℕ) (x : ℝ) :
    takagiTwoParam a b x = takagiClass (fun n ↦ a ^ n) b x := by rfl

/-- The one-parameter generalized Takagi-van der Waerden function
`T_b(x) = ∑' n : ℕ, (b : ℝ)⁻¹ ^ n * distToInt (b ^ n * x)`. -/
def takagiGen (b : ℕ) (x : ℝ) : ℝ :=
  takagiTwoParam ((b : ℝ)⁻¹) b x

/-- Definitional unfolding lemma for `takagiGen`. -/
theorem takagiGen_def (b : ℕ) (x : ℝ) :
    takagiGen b x = takagiTwoParam ((b : ℝ)⁻¹) b x := by rfl

/-- The classical Takagi blancmange function `T(x) = ∑' n : ℕ, 2⁻¹ ^ n * distToInt (2 ^ n * x)`. -/
def takagiClassical (x : ℝ) : ℝ :=
  takagiGen 2 x

/-- Definitional unfolding lemma for `takagiClassical`. -/
theorem takagiClassical_def (x : ℝ) :
    takagiClassical x = takagiGen 2 x := by rfl

/-- The signed Takagi function `f_r(x) = ∑' n : ℕ, (r n / 2 ^ n) * distToInt (2 ^ n * x)`. -/
def signedTakagi (r : ℕ → ℝ) (x : ℝ) : ℝ :=
  takagiClass (fun n ↦ r n / (2 : ℝ) ^ n) 2 x

/-- Definitional unfolding lemma for `signedTakagi`. -/
theorem signedTakagi_def (r : ℕ → ℝ) (x : ℝ) :
    signedTakagi r x = takagiClass (fun n ↦ r n / (2 : ℝ) ^ n) 2 x := by rfl

/-- The `n`-th partial sum `H_n(x) = ∑ k ∈ range n, c k * distToInt (b ^ k * x)`. -/
def partialSum (c : ℕ → ℝ) (b n : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range n, c k * Real.distToInt ((b : ℝ) ^ k * x)

/-- Definitional unfolding lemma for `partialSum`. -/
theorem partialSum_def (c : ℕ → ℝ) (b n : ℕ) (x : ℝ) :
    partialSum c b n x = ∑ k ∈ Finset.range n, c k * Real.distToInt ((b : ℝ) ^ k * x) := by rfl

/-- The block sum `H_{n, m}(x) = ∑ k ∈ Ico n (n + m), c k * distToInt (b ^ k * x)`. -/
def blockSum (c : ℕ → ℝ) (b n m : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.Ico n (n + m), c k * Real.distToInt ((b : ℝ) ^ k * x)

/-- Definitional unfolding lemma for `blockSum`. -/
theorem blockSum_def (c : ℕ → ℝ) (b n m : ℕ) (x : ℝ) :
    blockSum c b n m x =
      ∑ k ∈ Finset.Ico n (n + m), c k * Real.distToInt ((b : ℝ) ^ k * x) := by rfl

@[simp]
theorem partialSum_zero (c : ℕ → ℝ) (b : ℕ) (x : ℝ) :
    partialSum c b 0 x = 0 := by
  simp [partialSum_def]

@[simp]
theorem blockSum_zero_right (c : ℕ → ℝ) (b n : ℕ) (x : ℝ) :
    blockSum c b n 0 x = 0 := by
  simp [blockSum_def]

@[simp]
theorem blockSum_zero_left (c : ℕ → ℝ) (b m : ℕ) (x : ℝ) :
    blockSum c b 0 m x = partialSum c b m x := by
  simp [blockSum_def, partialSum_def, Nat.Ico_zero_eq_range]

/-- Recurrence splitting `partialSum c b (n + 1) x` into `partialSum c b n x` and the `n`-th
term. -/
theorem partialSum_succ (c : ℕ → ℝ) (b n : ℕ) (x : ℝ) :
    partialSum c b (n + 1) x =
      partialSum c b n x + c n * Real.distToInt ((b : ℝ) ^ n * x) := by
  simp [partialSum_def, Finset.sum_range_succ]

/-- Decomposition of `partialSum c b (n + m) x` as `partialSum c b n x + blockSum c b n m x`. -/
theorem partialSum_add_blockSum (c : ℕ → ℝ) (b n m : ℕ) (x : ℝ) :
    partialSum c b n x + blockSum c b n m x = partialSum c b (n + m) x := by
  simpa [partialSum_def, blockSum_def] using
    Finset.sum_range_add_sum_Ico (fun k ↦ c k * Real.distToInt ((b : ℝ) ^ k * x))
      (Nat.le_add_right n m)

/-- Every partial sum `partialSum c b n` is continuous on `ℝ`. -/
theorem continuous_partialSum (c : ℕ → ℝ) (b n : ℕ) :
    Continuous (partialSum c b n) := by
  rw [show partialSum c b n = fun x ↦ ∑ k ∈ Finset.range n,
      c k * Real.distToInt ((b : ℝ) ^ k * x) from funext (partialSum_def c b n)]
  refine continuous_finsetSum _ fun k _ ↦ ?_
  exact continuous_const.mul (Real.continuous_distToInt.comp (continuous_const.mul continuous_id))

/-- Every block sum `blockSum c b n m` is continuous on `ℝ`. -/
theorem continuous_blockSum (c : ℕ → ℝ) (b n m : ℕ) :
    Continuous (blockSum c b n m) := by
  rw [show blockSum c b n m = fun x ↦ ∑ k ∈ Finset.Ico n (n + m),
      c k * Real.distToInt ((b : ℝ) ^ k * x) from funext (blockSum_def c b n m)]
  refine continuous_finsetSum _ fun k _ ↦ ?_
  exact continuous_const.mul (Real.continuous_distToInt.comp (continuous_const.mul continuous_id))

/-- The Takagi-class function `takagiClass c b` is `1`-periodic on `ℝ`. -/
theorem takagiClass_periodic (c : ℕ → ℝ) (b : ℕ) :
    Function.Periodic (takagiClass c b) 1 := fun x ↦ by
  simp only [takagiClass_def]
  refine tsum_congr fun n ↦ ?_
  have harg : (b : ℝ) ^ n * (x + 1) = (b : ℝ) ^ n * x + (((b ^ n : ℕ) : ℤ) : ℝ) := by
    push_cast
    ring
  rw [harg, Real.distToInt_add_intCast]

/-- Every partial sum `partialSum c b n` is `1`-periodic on `ℝ`. -/
theorem partialSum_periodic (c : ℕ → ℝ) (b n : ℕ) :
    Function.Periodic (partialSum c b n) 1 := fun x ↦ by
  simp only [partialSum_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have harg : (b : ℝ) ^ k * (x + 1) = (b : ℝ) ^ k * x + (((b ^ k : ℕ) : ℤ) : ℝ) := by
    push_cast
    ring
  rw [harg, Real.distToInt_add_intCast]

/-- Every block sum `blockSum c b n m` is `1`-periodic on `ℝ`. -/
theorem blockSum_periodic (c : ℕ → ℝ) (b n m : ℕ) :
    Function.Periodic (blockSum c b n m) 1 := fun x ↦ by
  simp only [blockSum_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have harg : (b : ℝ) ^ k * (x + 1) = (b : ℝ) ^ k * x + (((b ^ k : ℕ) : ℤ) : ℝ) := by
    push_cast
    ring
  rw [harg, Real.distToInt_add_intCast]

/-! ### Growth condition, `etaLimsup` vs `etaSup`, summability, and continuity -/

private lemma coe_pow_ereal (x : ℝ) (k : ℕ) : (x : EReal) ^ k = ((x ^ k : ℝ) : EReal) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, pow_succ, ih, ← EReal.coe_mul]

private lemma coe_mul_abs_ereal (c : ℕ → ℝ) (b k : ℕ) :
    ((b : ℝ) : EReal) ^ k * ((|c k| : ℝ) : EReal) = (((b : ℝ) ^ k * |c k| : ℝ) : EReal) := by
  rw [coe_pow_ereal, ← EReal.coe_mul]

/-- The growth condition `limsup_{k → ∞} b^k |c_k| < ∞` in `EReal`. -/
def HasGrowthBound (c : ℕ → ℝ) (b : ℕ) : Prop :=
  Filter.limsup (fun k : ℕ ↦ ((b : ℝ) ^ k * |c k| : EReal)) Filter.atTop < ⊤

/-- Definitional unfolding lemma for `HasGrowthBound`. -/
theorem hasGrowthBound_def (c : ℕ → ℝ) (b : ℕ) :
    HasGrowthBound c b ↔
      Filter.limsup (fun k : ℕ ↦ ((b : ℝ) ^ k * |c k| : EReal)) Filter.atTop < ⊤ := by rfl

/-- Equivalence between the limsup growth condition `HasGrowthBound` and global boundedness of
`k ↦ b ^ k * |c k|` for `b ≥ 2`. -/
theorem hasGrowthBound_iff_exists_bdd {c : ℕ → ℝ} {b : ℕ} (hb : 2 ≤ b) :
    HasGrowthBound c b ↔ ∃ M : ℝ, 0 ≤ M ∧ ∀ k : ℕ, (b : ℝ) ^ k * |c k| ≤ M := by
  have hb_nonneg : (0 : ℝ) ≤ (b : ℝ) := by
    have : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
    linarith
  constructor
  · intro hc
    rw [hasGrowthBound_def] at hc
    obtain ⟨R, hR, _⟩ := EReal.exists_between_coe_real hc
    have hev : ∀ᶠ k : ℕ in Filter.atTop, ((b : ℝ) ^ k * |c k| : EReal) < (R : EReal) :=
      Filter.eventually_lt_of_limsup_lt hR (by isBoundedDefault)
    rw [Filter.eventually_atTop] at hev
    obtain ⟨N, hN⟩ := hev
    let M : ℝ := max (max R 0) (∑ k ∈ Finset.range N, (b : ℝ) ^ k * |c k|)
    refine ⟨M, le_trans (le_max_right R 0) (le_max_left _ _), fun k ↦ ?_⟩
    by_cases hk : k < N
    · refine le_trans ?_ (le_max_right _ _)
      exact Finset.single_le_sum (f := fun j ↦ (b : ℝ) ^ j * |c j|)
        (fun j _ ↦ mul_nonneg (pow_nonneg hb_nonneg j) (abs_nonneg _)) (Finset.mem_range.mpr hk)
    · have hk' : N ≤ k := Nat.le_of_not_lt hk
      have hNk := hN k hk'
      rw [coe_mul_abs_ereal] at hNk
      have hlt : (b : ℝ) ^ k * |c k| < R := EReal.coe_lt_coe_iff.mp hNk
      exact le_trans hlt.le (le_trans (le_max_left R 0) (le_max_left _ _))
  · rintro ⟨M, _, hM⟩
    rw [hasGrowthBound_def]
    have hle :
        Filter.limsup (fun k : ℕ ↦ ((b : ℝ) ^ k * |c k| : EReal)) Filter.atTop ≤ (M : EReal) :=
      Filter.limsup_le_of_le (by isBoundedDefault) (Filter.Eventually.of_forall fun k ↦ by
        rw [coe_mul_abs_ereal]
        exact EReal.coe_le_coe (hM k))
    exact lt_of_le_of_lt hle (EReal.coe_lt_top M)

/-- The literal paper constant `η = max 1 (limsup_{k → ∞} b^k |c_k|)`. -/
def etaLimsup (c : ℕ → ℝ) (b : ℕ) : ℝ :=
  max 1 (Filter.limsup (fun k : ℕ ↦ ((b : ℝ) ^ k * |c k| : EReal)) Filter.atTop).toReal

/-- Definitional unfolding lemma for `etaLimsup`. -/
theorem etaLimsup_def (c : ℕ → ℝ) (b : ℕ) :
    etaLimsup c b =
      max 1 (Filter.limsup (fun k : ℕ ↦ ((b : ℝ) ^ k * |c k| : EReal)) Filter.atTop).toReal := by
  rfl

/-- The global supremum constant `η_sup = max 1 (sSup (range (fun k ↦ b^k |c_k|)))`. -/
def etaSup (c : ℕ → ℝ) (b : ℕ) : ℝ :=
  max 1 (sSup (Set.range fun k : ℕ ↦ (b : ℝ) ^ k * |c k|))

/-- Definitional unfolding lemma for `etaSup`. -/
theorem etaSup_def (c : ℕ → ℝ) (b : ℕ) :
    etaSup c b = max 1 (sSup (Set.range fun k : ℕ ↦ (b : ℝ) ^ k * |c k|)) := by rfl

/-- The limsup constant `etaLimsup c b` is always at least `1`. -/
theorem one_le_etaLimsup (c : ℕ → ℝ) (b : ℕ) : 1 ≤ etaLimsup c b :=
  le_max_left _ _

/-- The global supremum constant `etaSup c b` is always at least `1`. -/
theorem one_le_etaSup (c : ℕ → ℝ) (b : ℕ) : 1 ≤ etaSup c b :=
  le_max_left _ _

/-- Under `HasGrowthBound c b` with `b ≥ 2`, the set `{b^k |c_k| : k ∈ ℕ}` is bounded above. -/
theorem bddAbove_range_mul_abs {c : ℕ → ℝ} {b : ℕ} (hb : 2 ≤ b) (hc : HasGrowthBound c b) :
    BddAbove (Set.range fun k : ℕ ↦ (b : ℝ) ^ k * |c k|) := by
  obtain ⟨M, _, hM⟩ := (hasGrowthBound_iff_exists_bdd hb).mp hc
  refine ⟨M, ?_⟩
  rintro _ ⟨k, rfl⟩
  exact hM k

/-- Under `HasGrowthBound c b` with `b ≥ 2`, `b^k |c_k| ≤ etaSup c b` for every `k : ℕ`. -/
theorem mul_abs_le_etaSup {c : ℕ → ℝ} {b : ℕ} (hb : 2 ≤ b) (hc : HasGrowthBound c b) (k : ℕ) :
    (b : ℝ) ^ k * |c k| ≤ etaSup c b := by
  rw [etaSup_def]
  exact le_trans (le_csSup (bddAbove_range_mul_abs hb hc) ⟨k, rfl⟩) (le_max_right _ _)

/-- Under `HasGrowthBound c b` with `b ≥ 2`, `|c_k| ≤ etaSup c b / b^k` for every `k : ℕ`. -/
theorem abs_le_etaSup_div {c : ℕ → ℝ} {b : ℕ} (hb : 2 ≤ b) (hc : HasGrowthBound c b) (k : ℕ) :
    |c k| ≤ etaSup c b / (b : ℝ) ^ k := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast lt_of_lt_of_le (by norm_num) hb
  exact (le_div_iff₀' (pow_pos hb_pos k)).mpr (mul_abs_le_etaSup hb hc k)

/-- Under `HasGrowthBound c b` with `b ≥ 2`, `etaLimsup c b ≤ etaSup c b`. -/
theorem etaLimsup_le_etaSup {c : ℕ → ℝ} {b : ℕ} (hb : 2 ≤ b) (hc : HasGrowthBound c b) :
    etaLimsup c b ≤ etaSup c b := by
  rw [etaLimsup_def]
  refine max_le (one_le_etaSup c b) ?_
  let S : ℝ := sSup (Set.range fun k : ℕ ↦ (b : ℝ) ^ k * |c k|)
  have hS : Filter.limsup (fun k : ℕ ↦ ((b : ℝ) ^ k * |c k| : EReal)) Filter.atTop ≤ (S : EReal) :=
    Filter.limsup_le_of_le (by isBoundedDefault) (Filter.Eventually.of_forall fun k ↦ by
      rw [coe_mul_abs_ereal]
      exact EReal.coe_le_coe (le_csSup (bddAbove_range_mul_abs hb hc) ⟨k, rfl⟩))
  have hnonneg : (0 : EReal) ≤
      Filter.limsup (fun k : ℕ ↦ ((b : ℝ) ^ k * |c k| : EReal)) Filter.atTop :=
    Filter.le_limsup_of_frequently_le (Filter.Frequently.of_forall fun k ↦ by
      rw [coe_mul_abs_ereal]
      exact EReal.coe_nonneg.mpr (by positivity)) (by isBoundedDefault)
  have hbot : Filter.limsup (fun k : ℕ ↦ ((b : ℝ) ^ k * |c k| : EReal)) Filter.atTop ≠ ⊥ :=
    ne_bot_of_le_ne_bot EReal.zero_ne_bot hnonneg
  have htoReal :
      (Filter.limsup (fun k : ℕ ↦ ((b : ℝ) ^ k * |c k| : EReal)) Filter.atTop).toReal ≤ S := by
    simpa only [EReal.toReal_coe] using EReal.toReal_le_toReal hS hbot (EReal.coe_ne_top S)
  exact le_trans htoReal (le_max_right _ _)

private lemma base_inv_lt_one {b : ℕ} (hb : 2 ≤ b) : (b : ℝ)⁻¹ < 1 := by
  have hb1 : (1 : ℝ) < (b : ℝ) := by exact_mod_cast lt_of_lt_of_le (by norm_num) hb
  exact inv_lt_one_of_one_lt₀ hb1

private lemma summable_base_inv_pow {b : ℕ} (hb : 2 ≤ b) :
    Summable fun k : ℕ ↦ ((b : ℝ)⁻¹) ^ k :=
  summable_geometric_of_lt_one (by positivity) (base_inv_lt_one hb)

/-- Absolute summability of the coefficient sequence under `HasGrowthBound` for `b ≥ 2`. -/
theorem summable_abs_of_hasGrowthBound {c : ℕ → ℝ} {b : ℕ} (hb : 2 ≤ b)
    (hc : HasGrowthBound c b) : Summable fun k : ℕ ↦ |c k| := by
  refine Summable.of_nonneg_of_le (fun k ↦ abs_nonneg (c k)) (fun k ↦ ?_)
    ((summable_base_inv_pow hb).mul_left (etaSup c b))
  simpa only [div_eq_mul_inv, inv_pow] using abs_le_etaSup_div hb hc k

private lemma abs_term_le_etaSup_div_two {c : ℕ → ℝ} {b : ℕ} (hb : 2 ≤ b)
    (hc : HasGrowthBound c b) (k : ℕ) (x : ℝ) :
    |c k * Real.distToInt ((b : ℝ) ^ k * x)| ≤ (etaSup c b / 2) * ((b : ℝ)⁻¹) ^ k := by
  rw [abs_mul, abs_of_nonneg (Real.distToInt_nonneg _)]
  have h1 : |c k| * Real.distToInt ((b : ℝ) ^ k * x) ≤ (etaSup c b / (b : ℝ) ^ k) * (1 / 2) :=
    mul_le_mul (abs_le_etaSup_div hb hc k) (Real.distToInt_le_half _)
      (Real.distToInt_nonneg _)
      (div_nonneg (le_trans zero_le_one (one_le_etaSup c b)) (by positivity))
  refine h1.trans_eq ?_
  rw [inv_pow]
  ring

/-- Termwise summability of the Takagi class series under `HasGrowthBound` for `b ≥ 2`. -/
theorem summable_takagiClass_of_hasGrowthBound {c : ℕ → ℝ} {b : ℕ} (hb : 2 ≤ b)
    (hc : HasGrowthBound c b) (x : ℝ) :
    Summable fun k : ℕ ↦ c k * Real.distToInt ((b : ℝ) ^ k * x) := by
  refine Summable.of_norm_bounded ((summable_base_inv_pow hb).mul_left (etaSup c b / 2)) ?_
  intro k
  rw [Real.norm_eq_abs]
  exact abs_term_le_etaSup_div_two hb hc k x

/-- Continuity of `takagiClass c b` on `ℝ` via the Weierstrass M-test. -/
theorem continuous_takagiClass_of_hasGrowthBound {c : ℕ → ℝ} {b : ℕ} (hb : 2 ≤ b)
    (hc : HasGrowthBound c b) : Continuous (takagiClass c b) := by
  rw [show takagiClass c b = fun x ↦ ∑' k : ℕ, c k * Real.distToInt ((b : ℝ) ^ k * x) from
    funext (takagiClass_def c b)]
  refine continuous_tsum (u := fun k : ℕ ↦ (etaSup c b / 2) * ((b : ℝ)⁻¹) ^ k) ?_
    ((summable_base_inv_pow hb).mul_left (etaSup c b / 2)) ?_
  · intro k
    exact continuous_const.mul (Real.continuous_distToInt.comp (continuous_const.mul continuous_id))
  · intro k x
    rw [Real.norm_eq_abs]
    exact abs_term_le_etaSup_div_two hb hc k x

/-- The two-parameter Takagi function `T_{a, b}` satisfies `HasGrowthBound` whenever `b ≥ 2` and
`|a| ≤ b⁻¹`. -/
theorem hasGrowthBound_takagiTwoParam {a : ℝ} {b : ℕ} (hb : 2 ≤ b) (ha : |a| ≤ (b : ℝ)⁻¹) :
    HasGrowthBound (fun n ↦ a ^ n) b := by
  rw [hasGrowthBound_iff_exists_bdd hb]
  refine ⟨1, zero_le_one, fun k ↦ ?_⟩
  have hb_nonneg : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg b
  have hba : (b : ℝ) * |a| ≤ 1 := by
    have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast lt_of_lt_of_le (by norm_num) hb
    calc (b : ℝ) * |a| ≤ (b : ℝ) * (b : ℝ)⁻¹ := mul_le_mul_of_nonneg_left ha hb_nonneg
      _ = 1 := mul_inv_cancel₀ hb_pos.ne'
  calc (b : ℝ) ^ k * |a ^ k| = ((b : ℝ) * |a|) ^ k := by rw [abs_pow, mul_pow]
    _ ≤ 1 ^ k := pow_le_pow_left₀ (by positivity) hba k
    _ = 1 := one_pow k

/-- For `b ≥ 2` and `|a| ≤ b⁻¹`, the global supremum constant `etaSup` for `T_{a, b}` equals
`1`. -/
theorem etaSup_takagiTwoParam_eq_one {a : ℝ} {b : ℕ} (hb : 2 ≤ b) (ha : |a| ≤ (b : ℝ)⁻¹) :
    etaSup (fun n ↦ a ^ n) b = 1 := by
  rw [etaSup_def]
  apply max_eq_left
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨k, rfl⟩
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast lt_of_lt_of_le (by norm_num) hb
  have hba : (b : ℝ) * |a| ≤ 1 := by
    calc (b : ℝ) * |a| ≤ (b : ℝ) * (b : ℝ)⁻¹ := mul_le_mul_of_nonneg_left ha hb_pos.le
      _ = 1 := mul_inv_cancel₀ hb_pos.ne'
  calc (b : ℝ) ^ k * |a ^ k| = ((b : ℝ) * |a|) ^ k := by rw [abs_pow, mul_pow]
    _ ≤ 1 ^ k := pow_le_pow_left₀ (by positivity) hba k
    _ = 1 := one_pow k

/-- The generalized Takagi-van der Waerden coefficients `n ↦ (b : ℝ)⁻¹ ^ n` satisfy
`HasGrowthBound` for `b ≥ 2`. -/
theorem hasGrowthBound_takagiGen {b : ℕ} (hb : 2 ≤ b) :
    HasGrowthBound (fun n ↦ ((b : ℝ)⁻¹) ^ n) b :=
  hasGrowthBound_takagiTwoParam hb (by rw [abs_of_nonneg (by positivity)])

/-- The classical Takagi coefficients `n ↦ (2 : ℝ)⁻¹ ^ n` satisfy `HasGrowthBound` at base
`2`. -/
theorem hasGrowthBound_takagiClassical :
    HasGrowthBound (fun n ↦ ((2 : ℝ)⁻¹) ^ n) 2 :=
  hasGrowthBound_takagiGen (by norm_num)

/-- Any signed Takagi sequence `n ↦ r n / 2^n` with `r n ∈ {1, -1}` satisfies `HasGrowthBound`
at base `2`, with `etaSup = 1` and `etaLimsup = 1`. -/
theorem hasGrowthBound_signedTakagi {r : ℕ → ℝ} (hr : ∀ n : ℕ, r n = 1 ∨ r n = -1) :
    HasGrowthBound (fun n ↦ r n / (2 : ℝ) ^ n) 2 := by
  rw [hasGrowthBound_iff_exists_bdd (by norm_num)]
  refine ⟨1, zero_le_one, fun k ↦ ?_⟩
  have hrk : |r k| = 1 := by
    rcases hr k with h | h <;> simp [h]
  rw [abs_div, hrk, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ k)]
  field_simp
  exact le_rfl

/-- For any sign sequence `r : ℕ → {1, -1}`, the global supremum constant `etaSup` of the
signed Takagi coefficients at base `2` equals `1`. -/
theorem etaSup_signedTakagi_eq_one {r : ℕ → ℝ} (hr : ∀ n : ℕ, r n = 1 ∨ r n = -1) :
    etaSup (fun n ↦ r n / (2 : ℝ) ^ n) 2 = 1 := by
  rw [etaSup_def]
  have hterm : (fun k : ℕ ↦ (2 : ℝ) ^ k * |r k / (2 : ℝ) ^ k|) = fun _ ↦ (1 : ℝ) := by
    funext k
    have hrk : |r k| = 1 := by
      rcases hr k with h | h <;> simp [h]
    rw [abs_div, hrk, abs_of_pos (by positivity)]
    field_simp
  simp [hterm]

/-- For any sign sequence `r : ℕ → {1, -1}`, the limsup constant `etaLimsup` of the signed
Takagi coefficients at base `2` equals `1`. -/
theorem etaLimsup_signedTakagi_eq_one {r : ℕ → ℝ} (hr : ∀ n : ℕ, r n = 1 ∨ r n = -1) :
    etaLimsup (fun n ↦ r n / (2 : ℝ) ^ n) 2 = 1 := by
  rw [etaLimsup_def]
  have hterm :
      (fun k : ℕ ↦ ((2 : ℝ) ^ k * |r k / (2 : ℝ) ^ k| : EReal)) = fun _ ↦ (1 : EReal) := by
    funext k
    have hrk : |r k| = 1 := by
      rcases hr k with h | h <;> simp [h]
    rw [coe_pow_ereal, ← EReal.coe_mul, abs_div, hrk, abs_of_pos (by positivity)]
    have h1 : (2 : ℝ) ^ k * (1 / (2 : ℝ) ^ k) = 1 := by field_simp
    rw [h1, EReal.coe_one]
  simp [hterm]

/-- For `b ≥ 2` and `|a| ≤ b⁻¹`, `takagiTwoParam a b` is continuous on `ℝ`. -/
theorem continuous_takagiTwoParam {a : ℝ} {b : ℕ} (hb : 2 ≤ b) (ha : |a| ≤ (b : ℝ)⁻¹) :
    Continuous (takagiTwoParam a b) := by
  rw [show takagiTwoParam a b = takagiClass (fun n ↦ a ^ n) b from funext (takagiTwoParam_def a b)]
  exact continuous_takagiClass_of_hasGrowthBound hb (hasGrowthBound_takagiTwoParam hb ha)

/-- For `b ≥ 2`, `takagiGen b` is continuous on `ℝ`. -/
theorem continuous_takagiGen {b : ℕ} (hb : 2 ≤ b) :
    Continuous (takagiGen b) := by
  rw [show takagiGen b = takagiTwoParam ((b : ℝ)⁻¹) b from funext (takagiGen_def b)]
  exact continuous_takagiTwoParam hb (by rw [abs_of_nonneg (by positivity)])

/-- The classical Takagi function `takagiClassical` is continuous on `ℝ`. -/
theorem continuous_takagiClassical : Continuous takagiClassical := by
  rw [show takagiClassical = takagiGen 2 from funext takagiClassical_def]
  exact continuous_takagiGen (by norm_num)

/-- For any sign sequence `r : ℕ → {1, -1}`, `signedTakagi r` is continuous on `ℝ`. -/
theorem continuous_signedTakagi {r : ℕ → ℝ} (hr : ∀ n : ℕ, r n = 1 ∨ r n = -1) :
    Continuous (signedTakagi r) := by
  rw [show signedTakagi r = takagiClass (fun n ↦ r n / (2 : ℝ) ^ n) 2 from
    funext (signedTakagi_def r)]
  exact continuous_takagiClass_of_hasGrowthBound (by norm_num) (hasGrowthBound_signedTakagi hr)

/-! ### Strip sets, tail and block bounds, and counterexamples for `etaLimsup` -/

/-- The strip set `S_n` around the graph of the `n`-th partial sum `H_n` with vertical half-width
`η * b^(-n)`. -/
def stripSet (c : ℕ → ℝ) (b : ℕ) (η : ℝ) (n : ℕ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | p 0 ∈ Set.Icc (0 : ℝ) 1 ∧ |partialSum c b n (p 0) - p 1| ≤ η * (b : ℝ) ^ (-(n : ℤ))}

/-- Definitional unfolding lemma for `stripSet`. -/
theorem stripSet_def (c : ℕ → ℝ) (b : ℕ) (η : ℝ) (n : ℕ) :
    stripSet c b η n =
      {p | p 0 ∈ Set.Icc (0 : ℝ) 1 ∧
        |partialSum c b n (p 0) - p 1| ≤ η * (b : ℝ) ^ (-(n : ℤ))} := by rfl

@[simp]
theorem mem_stripSet_iff (c : ℕ → ℝ) (b : ℕ) (η : ℝ) (n : ℕ) (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ stripSet c b η n ↔
      p 0 ∈ Set.Icc (0 : ℝ) 1 ∧ |partialSum c b n (p 0) - p 1| ≤ η * (b : ℝ) ^ (-(n : ℤ)) :=
  Iff.rfl

private lemma base_div_two_mul_sub_one_le_one {b : ℕ} (hb : 2 ≤ b) :
    (b : ℝ) / (2 * ((b : ℝ) - 1)) ≤ 1 := by
  have hb_real : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  rw [div_le_one (by linarith)]
  linarith

/-- Repaired tail approximation estimate: for `b ≥ 2` and `HasGrowthBound c b`,
`|f_{c, b}(x) - H_n(x)| ≤ etaSup c b * b^(-n)` for every `n : ℕ` and `x : ℝ`. -/
theorem abs_takagiClass_sub_partialSum_le {c : ℕ → ℝ} {b : ℕ} (hb : 2 ≤ b)
    (hc : HasGrowthBound c b) (n : ℕ) (x : ℝ) :
    |takagiClass c b x - partialSum c b n x| ≤ etaSup c b * (b : ℝ) ^ (-(n : ℤ)) := by
  let f : ℕ → ℝ := fun k ↦ c k * Real.distToInt ((b : ℝ) ^ k * x)
  have hsum : Summable f := summable_takagiClass_of_hasGrowthBound hb hc x
  have hsplit := hsum.sum_add_tsum_nat_add n
  have hdiff : takagiClass c b x - partialSum c b n x = ∑' k : ℕ, f (k + n) := by
    rw [takagiClass_def, partialSum_def, ← hsplit]
    ring
  have hsum_abs : Summable fun k : ℕ ↦ |f (k + n)| := by
    have hnorm : Summable fun k : ℕ ↦ |f k| := by
      refine Summable.of_nonneg_of_le (fun k ↦ abs_nonneg _) (fun k ↦ ?_)
        ((summable_base_inv_pow hb).mul_left (etaSup c b / 2))
      exact abs_term_le_etaSup_div_two hb hc k x
    exact (summable_nat_add_iff n).mpr hnorm
  have hbound : ∀ k : ℕ, |f (k + n)| ≤ (etaSup c b / (2 * (b : ℝ) ^ n)) * ((b : ℝ)⁻¹) ^ k := by
    intro k
    have h1 := abs_term_le_etaSup_div_two hb hc (k + n) x
    refine h1.trans_eq ?_
    rw [pow_add]
    ring
  have hsum_major : Summable fun k : ℕ ↦ (etaSup c b / (2 * (b : ℝ) ^ n)) * ((b : ℝ)⁻¹) ^ k :=
    (summable_base_inv_pow hb).mul_left _
  have htsum_geom : (∑' k : ℕ, (etaSup c b / (2 * (b : ℝ) ^ n)) * ((b : ℝ)⁻¹) ^ k) =
      (etaSup c b * (b : ℝ) ^ (-(n : ℤ))) * ((b : ℝ) / (2 * ((b : ℝ) - 1))) := by
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) (base_inv_lt_one hb)]
    have hb_real : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
    have hb_ne : (b : ℝ) ≠ 0 := by linarith
    have hsub_ne : (b : ℝ) - 1 ≠ 0 := by linarith
    rw [zpow_neg, zpow_natCast]
    field_simp [hb_ne, hsub_ne]
  have hnorm_le : |∑' k : ℕ, f (k + n)| ≤ ∑' k : ℕ, |f (k + n)| := by
    simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm
      (f := fun k ↦ f (k + n)) (by simpa only [Real.norm_eq_abs] using hsum_abs)
  rw [hdiff]
  calc |∑' k : ℕ, f (k + n)| ≤ ∑' k : ℕ, |f (k + n)| := hnorm_le
    _ ≤ ∑' k : ℕ, (etaSup c b / (2 * (b : ℝ) ^ n)) * ((b : ℝ)⁻¹) ^ k :=
      hsum_abs.tsum_le_tsum hbound hsum_major
    _ = (etaSup c b * (b : ℝ) ^ (-(n : ℤ))) * ((b : ℝ) / (2 * ((b : ℝ) - 1))) := htsum_geom
    _ ≤ etaSup c b * (b : ℝ) ^ (-(n : ℤ)) :=
      mul_le_of_le_one_right (mul_nonneg (le_trans zero_le_one (one_le_etaSup c b)) (by positivity))
        (base_div_two_mul_sub_one_le_one hb)

/-- Uniform bound `|f_{c, b}(x)| ≤ etaSup c b` under `HasGrowthBound c b` for `b ≥ 2`. -/
theorem takagiClass_bound_of_hasGrowthBound {c : ℕ → ℝ} {b : ℕ} (hb : 2 ≤ b)
    (hc : HasGrowthBound c b) (x : ℝ) : |takagiClass c b x| ≤ etaSup c b := by
  simpa only [partialSum_zero, sub_zero, Nat.cast_zero, neg_zero, zpow_zero, mul_one] using
    abs_takagiClass_sub_partialSum_le hb hc 0 x

/-- Repaired covering property for the graph of `f_{c, b}`: every point `(x, f_{c, b}(x))` with
`x ∈ [0, 1]` lies in `stripSet c b (etaSup c b) n`. -/
theorem takagiClass_graph_subset_stripSet {c : ℕ → ℝ} {b : ℕ} (hb : 2 ≤ b)
    (hc : HasGrowthBound c b) (n : ℕ) :
    {p : EuclideanSpace ℝ (Fin 2) | p 0 ∈ Set.Icc (0 : ℝ) 1 ∧ p 1 = takagiClass c b (p 0)} ⊆
      stripSet c b (etaSup c b) n := by
  rintro p ⟨hp0, hp1⟩
  refine ⟨hp0, ?_⟩
  rw [hp1, abs_sub_comm]
  exact abs_takagiClass_sub_partialSum_le hb hc n (p 0)

/-- Sharp block-sum bound using the difference of powers `b^(-n) - b^(-(n + m))`. -/
theorem abs_blockSum_le_sub {c : ℕ → ℝ} {b : ℕ} (hb : 2 ≤ b) (hc : HasGrowthBound c b)
    (n m : ℕ) (x : ℝ) :
    |blockSum c b n m x| ≤
      etaSup c b * ((b : ℝ) ^ (-(n : ℤ)) - (b : ℝ) ^ (-((n + m : ℕ) : ℤ))) := by
  rw [blockSum_def]
  have h1 : |∑ k ∈ Finset.Ico n (n + m), c k * Real.distToInt ((b : ℝ) ^ k * x)| ≤
      ∑ k ∈ Finset.Ico n (n + m), |c k * Real.distToInt ((b : ℝ) ^ k * x)| :=
    Finset.abs_sum_le_sum_abs _ _
  have h2 : ∑ k ∈ Finset.Ico n (n + m), |c k * Real.distToInt ((b : ℝ) ^ k * x)| ≤
      ∑ k ∈ Finset.Ico n (n + m), (etaSup c b / 2) * ((b : ℝ)⁻¹) ^ k :=
    Finset.sum_le_sum fun k _ ↦ abs_term_le_etaSup_div_two hb hc k x
  have hgeom : ∑ k ∈ Finset.Ico n (n + m), (etaSup c b / 2) * ((b : ℝ)⁻¹) ^ k =
      etaSup c b * ((b : ℝ) ^ (-(n : ℤ)) - (b : ℝ) ^ (-((n + m : ℕ) : ℤ))) *
        ((b : ℝ) / (2 * ((b : ℝ) - 1))) := by
    rw [← Finset.mul_sum, geom_sum_Ico' (base_inv_lt_one hb).ne (Nat.le_add_right n m)]
    have hb_real : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
    have hb_ne : (b : ℝ) ≠ 0 := by linarith
    have hsub_ne : (b : ℝ) - 1 ≠ 0 := by linarith
    rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, inv_pow, inv_pow]
    field_simp [hb_ne, hsub_ne]
  have hdiff_nonneg : 0 ≤ (b : ℝ) ^ (-(n : ℤ)) - (b : ℝ) ^ (-((n + m : ℕ) : ℤ)) := by
    rw [sub_nonneg, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, ← inv_pow, ← inv_pow]
    exact pow_le_pow_of_le_one (by positivity) (base_inv_lt_one hb).le (Nat.le_add_right n m)
  refine h1.trans (h2.trans ?_)
  rw [hgeom]
  exact mul_le_of_le_one_right
    (mul_nonneg (le_trans zero_le_one (one_le_etaSup c b)) hdiff_nonneg)
    (base_div_two_mul_sub_one_le_one hb)

/-- Repaired block-sum bound `|H_{n, m}(x)| ≤ etaSup c b * b^(-n)`. -/
theorem abs_blockSum_le {c : ℕ → ℝ} {b : ℕ} (hb : 2 ≤ b) (hc : HasGrowthBound c b)
    (n m : ℕ) (x : ℝ) :
    |blockSum c b n m x| ≤ etaSup c b * (b : ℝ) ^ (-(n : ℤ)) := by
  refine (abs_blockSum_le_sub hb hc n m x).trans ?_
  exact mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity))
    (le_trans zero_le_one (one_le_etaSup c b))

/-- The counterexample coefficient sequence `c 1 = 10` and `c k = 0` for `k ≠ 1`. -/
def counterexampleSeq (k : ℕ) : ℝ :=
  if k = 1 then 10 else 0

/-- Definitional unfolding lemma for `counterexampleSeq`. -/
theorem counterexampleSeq_def (k : ℕ) :
    counterexampleSeq k = if k = 1 then 10 else 0 := by rfl

/-- The counterexample sequence `counterexampleSeq` satisfies `HasGrowthBound` at base `2`. -/
theorem hasGrowthBound_counterexampleSeq : HasGrowthBound counterexampleSeq 2 := by
  rw [hasGrowthBound_iff_exists_bdd (by norm_num)]
  refine ⟨20, by norm_num, fun k ↦ ?_⟩
  rw [counterexampleSeq_def]
  split_ifs with hk
  · subst hk; norm_num
  · simp

/-- The limsup constant `etaLimsup counterexampleSeq 2` equals `1`. -/
theorem etaLimsup_counterexampleSeq : etaLimsup counterexampleSeq 2 = 1 := by
  rw [etaLimsup_def]
  have hev : ∀ᶠ k : ℕ in Filter.atTop,
      (((2 : ℕ) : ℝ) : EReal) ^ k * ((|counterexampleSeq k| : ℝ) : EReal) = (0 : EReal) := by
    rw [Filter.eventually_atTop]
    refine ⟨2, fun k hk ↦ ?_⟩
    have hne : k ≠ 1 := by omega
    rw [coe_mul_abs_ereal counterexampleSeq 2 k]
    simp [counterexampleSeq_def, hne]
  have hlim : Filter.limsup
      (fun k : ℕ ↦ (((2 : ℕ) : ℝ) : EReal) ^ k * ((|counterexampleSeq k| : ℝ) : EReal))
      Filter.atTop = 0 := by
    rw [Filter.limsup_congr hev, Filter.limsup_const]
  rw [hlim, EReal.toReal_zero]
  norm_num

private lemma takagiClass_counterexampleSeq (x : ℝ) :
    takagiClass counterexampleSeq 2 x = 10 * Real.distToInt (2 * x) := by
  rw [takagiClass_def, tsum_eq_single 1]
  · simp [counterexampleSeq_def]
  · intro k hk
    simp [counterexampleSeq_def, hk]

/-- Concrete witness showing that the literal covering lemma with `etaLimsup` fails at `b = 2`,
`n = 1`, `c_1 = 10`, and `x = 1 / 4`. -/
theorem counterexample_lem_cover_etaLimsup_witness :
    let c := counterexampleSeq
    let p : EuclideanSpace ℝ (Fin 2) :=
      (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1 / 4, takagiClass c 2 (1 / 4)]
    2 ≤ (2 : ℕ) ∧ 1 ≤ (1 : ℕ) ∧ HasGrowthBound c 2 ∧ etaLimsup c 2 = 1 ∧
      p 0 ∈ Set.Icc (0 : ℝ) 1 ∧ p 1 = takagiClass c 2 (p 0) ∧
      p ∉ stripSet c 2 (etaLimsup c 2) 1 := by
  let c := counterexampleSeq
  let p : EuclideanSpace ℝ (Fin 2) :=
    (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1 / 4, takagiClass c 2 (1 / 4)]
  have hp0 : p 0 = 1 / 4 := by rfl
  have hp1 : p 1 = takagiClass c 2 (1 / 4) := by rfl
  refine ⟨by norm_num, le_rfl, hasGrowthBound_counterexampleSeq,
    etaLimsup_counterexampleSeq, ?_, ?_, ?_⟩
  · rw [hp0]
    exact ⟨by norm_num, by norm_num⟩
  · rw [hp0, hp1]
  · rw [mem_stripSet_iff]
    rintro ⟨_, hle⟩
    have hps : partialSum c 2 1 (p 0) = 0 := by
      simp [partialSum_def, c, counterexampleSeq_def]
    have htc : p 1 = 5 := by
      rw [hp1, takagiClass_counterexampleSeq]
      norm_num [Real.distToInt_half]
    rw [hps, htc, etaLimsup_counterexampleSeq] at hle
    norm_num at hle

/-- Counterexample showing that the literal covering lemma with `etaLimsup` fails. -/
theorem counterexample_lem_cover_etaLimsup :
    ∃ (c : ℕ → ℝ) (b n : ℕ) (p : EuclideanSpace ℝ (Fin 2)),
      2 ≤ b ∧ 1 ≤ n ∧ HasGrowthBound c b ∧ etaLimsup c b = 1 ∧
      p 0 ∈ Set.Icc (0 : ℝ) 1 ∧ p 1 = takagiClass c b (p 0) ∧
      p ∉ stripSet c b (etaLimsup c b) n := by
  refine ⟨counterexampleSeq, 2, 1,
    (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1 / 4, takagiClass counterexampleSeq 2 (1 / 4)], ?_⟩
  exact counterexample_lem_cover_etaLimsup_witness

/-! ### Piecewise affine structure of `H_n` and Lipschitz bounds for `H_n` and `H_{n, m}` -/

private lemma distToInt_affine_on_halfUnit (m : ℤ) :
    ∃ α β : ℝ, ∀ y ∈ Set.Icc ((m : ℝ) / 2) (((m : ℝ) + 1) / 2),
      Real.distToInt y = α * y + β := by
  have hm : m % 2 = 0 ∨ m % 2 = 1 := Int.emod_two_eq_zero_or_one m
  rcases hm with h0 | h1
  · let q : ℤ := m / 2
    have hmq : m = 2 * q := by
      have hdiv := Int.emod_add_mul_ediv m 2
      omega
    refine ⟨1, -(q : ℝ), fun y hy ↦ ?_⟩
    have hq_real : (m : ℝ) = 2 * (q : ℝ) := by exact_mod_cast hmq
    have hy0 : 0 ≤ y - (q : ℝ) := by
      have := hy.1
      rw [hq_real] at this
      linarith
    have hy1 : y - (q : ℝ) ≤ 1 / 2 := by
      have := hy.2
      rw [hq_real] at this
      linarith
    have hper : Real.distToInt y = Real.distToInt (y - (q : ℝ)) := by
      conv_lhs => rw [show y = (y - (q : ℝ)) + (q : ℤ) by ring]
      rw [Real.distToInt_add_intCast]
    rw [hper, Real.distToInt_eq_of_mem_Icc_zero_half ⟨hy0, hy1⟩]
    ring
  · let q : ℤ := m / 2
    have hmq : m = 2 * q + 1 := by
      have hdiv := Int.emod_add_mul_ediv m 2
      omega
    refine ⟨-1, (q : ℝ) + 1, fun y hy ↦ ?_⟩
    have hq_real : (m : ℝ) = 2 * (q : ℝ) + 1 := by exact_mod_cast hmq
    have hy0 : (1 : ℝ) / 2 ≤ y - (q : ℝ) := by
      have := hy.1
      rw [hq_real] at this
      linarith
    have hy1 : y - (q : ℝ) ≤ 1 := by
      have := hy.2
      rw [hq_real] at this
      linarith
    have hper : Real.distToInt y = Real.distToInt (y - (q : ℝ)) := by
      conv_lhs => rw [show y = (y - (q : ℝ)) + (q : ℤ) by ring]
      rw [Real.distToInt_add_intCast]
    rw [hper, Real.distToInt_eq_of_mem_Icc_half_one ⟨hy0, hy1⟩]
    ring

private lemma partialSum_affine_finset (s : Finset ℕ) (c : ℕ → ℝ) {b : ℕ} (hb : 2 ≤ b)
    (n : ℕ) (i : ℤ) (hs : ∀ k ∈ s, k ≤ n) :
    ∃ α β : ℝ,
      ∀ x ∈ Set.Icc (((i : ℝ) - 1) / (2 * (b : ℝ) ^ n)) ((i : ℝ) / (2 * (b : ℝ) ^ n)),
        (∑ k ∈ s, c k * Real.distToInt ((b : ℝ) ^ k * x)) = α * x + β := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨0, 0, fun x _ ↦ ?_⟩
    simp
  | @insert k s hks ih =>
    have hk_le : k ≤ n := hs k (Finset.mem_insert_self k s)
    obtain ⟨α_s, β_s, ihs⟩ := ih fun j hj ↦ hs j (Finset.mem_insert_of_mem hj)
    let D : ℤ := (b : ℤ) ^ (n - k)
    have hD_pos : (0 : ℤ) < D := by
      have hb_pos : (0 : ℤ) < (b : ℤ) := by exact_mod_cast lt_of_lt_of_le (by norm_num) hb
      exact pow_pos hb_pos (n - k)
    let m : ℤ := (i - 1) / D
    have hm_left : m * D ≤ i - 1 := by
      have hdiv := Int.emod_add_mul_ediv (i - 1) D
      have hmod := Int.emod_nonneg (i - 1) hD_pos.ne'
      nlinarith
    have hm_right : i ≤ (m + 1) * D := by
      have hdiv := Int.emod_add_mul_ediv (i - 1) D
      have hmod := Int.emod_lt_of_pos (i - 1) hD_pos
      nlinarith
    obtain ⟨α_k, β_k, hk_aff⟩ := distToInt_affine_on_halfUnit m
    refine ⟨c k * α_k * (b : ℝ) ^ k + α_s, c k * β_k + β_s, fun x hx ↦ ?_⟩
    have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast lt_of_lt_of_le (by norm_num) hb
    have hD_real : (D : ℝ) = (b : ℝ) ^ (n - k) := by
      simp [D]
    have hpow_split : (b : ℝ) ^ n = (b : ℝ) ^ k * (b : ℝ) ^ (n - k) := by
      rw [← pow_add, Nat.add_sub_of_le hk_le]
    have hy_left : (m : ℝ) / 2 ≤ (b : ℝ) ^ k * x := by
      have hx1 : ((i : ℝ) - 1) / (2 * (b : ℝ) ^ n) ≤ x := hx.1
      have hmul : (b : ℝ) ^ k * (((i : ℝ) - 1) / (2 * (b : ℝ) ^ n)) ≤ (b : ℝ) ^ k * x :=
        mul_le_mul_of_nonneg_left hx1 (by positivity)
      have hleft_int : (m : ℝ) * (D : ℝ) ≤ (i : ℝ) - 1 := by exact_mod_cast hm_left
      have hfrac : (m : ℝ) / 2 ≤ (b : ℝ) ^ k * (((i : ℝ) - 1) / (2 * (b : ℝ) ^ n)) := by
        rw [hpow_split, ← hD_real]
        have hD0 : (D : ℝ) ≠ 0 := by exact_mod_cast hD_pos.ne'
        have hbk0 : (b : ℝ) ^ k ≠ 0 := by positivity
        have h2 : (b : ℝ) ^ k * (((i : ℝ) - 1) / (2 * ((b : ℝ) ^ k * (D : ℝ)))) =
            ((i : ℝ) - 1) / (2 * (D : ℝ)) := by
          field_simp [hD0, hbk0]
        rw [h2, div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2)
          (by exact_mod_cast (by positivity : (0 : ℤ) < 2 * D))]
        nlinarith [hleft_int]
      exact hfrac.trans hmul
    have hy_right : (b : ℝ) ^ k * x ≤ ((m : ℝ) + 1) / 2 := by
      have hx2 : x ≤ (i : ℝ) / (2 * (b : ℝ) ^ n) := hx.2
      have hmul : (b : ℝ) ^ k * x ≤ (b : ℝ) ^ k * ((i : ℝ) / (2 * (b : ℝ) ^ n)) :=
        mul_le_mul_of_nonneg_left hx2 (by positivity)
      have hright_int : (i : ℝ) ≤ ((m : ℝ) + 1) * (D : ℝ) := by exact_mod_cast hm_right
      have hfrac : (b : ℝ) ^ k * ((i : ℝ) / (2 * (b : ℝ) ^ n)) ≤ ((m : ℝ) + 1) / 2 := by
        rw [hpow_split, ← hD_real]
        have hD0 : (D : ℝ) ≠ 0 := by exact_mod_cast hD_pos.ne'
        have hbk0 : (b : ℝ) ^ k ≠ 0 := by positivity
        have h2 : (b : ℝ) ^ k * ((i : ℝ) / (2 * ((b : ℝ) ^ k * (D : ℝ)))) =
            (i : ℝ) / (2 * (D : ℝ)) := by
          field_simp [hD0, hbk0]
        rw [h2, div_le_div_iff₀ (by exact_mod_cast (by positivity : (0 : ℤ) < 2 * D)) (by norm_num)]
        nlinarith [hright_int]
      exact hmul.trans hfrac
    rw [Finset.sum_insert hks, hk_aff ((b : ℝ) ^ k * x) ⟨hy_left, hy_right⟩, ihs x hx]
    ring

/-- On every half-grid interval `[(i - 1) / (2 b^n), i / (2 b^n)]`, `partialSum c b n` is
affine. -/
theorem partialSum_affine_on_halfGrid (c : ℕ → ℝ) {b : ℕ} (hb : 2 ≤ b) (n : ℕ) (i : ℤ) :
    ∃ α β : ℝ,
      ∀ x ∈ Set.Icc (((i : ℝ) - 1) / (2 * (b : ℝ) ^ n)) ((i : ℝ) / (2 * (b : ℝ) ^ n)),
        partialSum c b n x = α * x + β := by
  simpa only [partialSum_def] using
    partialSum_affine_finset (Finset.range n) c hb n i fun k hk ↦
      (Finset.mem_range.mp hk).le

private lemma abs_term_sub_le_etaSup {c : ℕ → ℝ} {b : ℕ} (hb : 2 ≤ b) (hc : HasGrowthBound c b)
    (k : ℕ) (x₁ x₂ : ℝ) :
    |c k * Real.distToInt ((b : ℝ) ^ k * x₁) - c k * Real.distToInt ((b : ℝ) ^ k * x₂)| ≤
      etaSup c b * |x₁ - x₂| := by
  rw [← mul_sub, abs_mul]
  have hlip : |Real.distToInt ((b : ℝ) ^ k * x₁) - Real.distToInt ((b : ℝ) ^ k * x₂)| ≤
      (b : ℝ) ^ k * |x₁ - x₂| := by
    have h := Real.lipschitzWith_distToInt.dist_le_mul ((b : ℝ) ^ k * x₁) ((b : ℝ) ^ k * x₂)
    have hpow : |(b : ℝ) ^ k| = (b : ℝ) ^ k := abs_of_nonneg (pow_nonneg (Nat.cast_nonneg b) k)
    rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul, hpow] at h
    simpa only [NNReal.coe_one, one_mul] using h
  calc |c k| * |Real.distToInt ((b : ℝ) ^ k * x₁) - Real.distToInt ((b : ℝ) ^ k * x₂)|
      ≤ |c k| * ((b : ℝ) ^ k * |x₁ - x₂|) := mul_le_mul_of_nonneg_left hlip (abs_nonneg _)
    _ = ((b : ℝ) ^ k * |c k|) * |x₁ - x₂| := by ring
    _ ≤ etaSup c b * |x₁ - x₂| :=
      mul_le_mul_of_nonneg_right (mul_abs_le_etaSup hb hc k) (abs_nonneg _)

/-- Repaired Lipschitz estimate for `partialSum`:
`|H_n(x₁) - H_n(x₂)| ≤ n * etaSup c b * |x₁ - x₂|`. -/
theorem partialSum_lipschitz {c : ℕ → ℝ} {b : ℕ} (hb : 2 ≤ b) (hc : HasGrowthBound c b)
    (n : ℕ) (x₁ x₂ : ℝ) :
    |partialSum c b n x₁ - partialSum c b n x₂| ≤ (n : ℝ) * etaSup c b * |x₁ - x₂| := by
  simp only [partialSum_def, ← Finset.sum_sub_distrib]
  calc |∑ k ∈ Finset.range n,
        (c k * Real.distToInt ((b : ℝ) ^ k * x₁) - c k * Real.distToInt ((b : ℝ) ^ k * x₂))|
      ≤ ∑ k ∈ Finset.range n,
          |c k * Real.distToInt ((b : ℝ) ^ k * x₁) - c k * Real.distToInt ((b : ℝ) ^ k * x₂)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k ∈ Finset.range n, etaSup c b * |x₁ - x₂| :=
        Finset.sum_le_sum fun k _ ↦ abs_term_sub_le_etaSup hb hc k x₁ x₂
    _ = (n : ℝ) * etaSup c b * |x₁ - x₂| := by
        simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]

/-- Repaired Lipschitz estimate for `blockSum`:
`|H_{n, m}(x₁) - H_{n, m}(x₂)| ≤ m * etaSup c b * |x₁ - x₂|`. -/
theorem blockSum_lipschitz {c : ℕ → ℝ} {b : ℕ} (hb : 2 ≤ b) (hc : HasGrowthBound c b)
    (n m : ℕ) (x₁ x₂ : ℝ) :
    |blockSum c b n m x₁ - blockSum c b n m x₂| ≤ (m : ℝ) * etaSup c b * |x₁ - x₂| := by
  simp only [blockSum_def, ← Finset.sum_sub_distrib]
  calc |∑ k ∈ Finset.Ico n (n + m),
        (c k * Real.distToInt ((b : ℝ) ^ k * x₁) - c k * Real.distToInt ((b : ℝ) ^ k * x₂))|
      ≤ ∑ k ∈ Finset.Ico n (n + m),
          |c k * Real.distToInt ((b : ℝ) ^ k * x₁) - c k * Real.distToInt ((b : ℝ) ^ k * x₂)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k ∈ Finset.Ico n (n + m), etaSup c b * |x₁ - x₂| :=
        Finset.sum_le_sum fun k _ ↦ abs_term_sub_le_etaSup hb hc k x₁ x₂
    _ = (m : ℝ) * etaSup c b * |x₁ - x₂| := by
        simp [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_assoc]

/-- Concrete witness showing that the literal Lipschitz lemma with `etaLimsup` fails at `b = 2`,
`c_1 = 10`, `x₁ = 0`, `x₂ = 1 / 4`, `n = 2` for `partialSum`, and `(n, m) = (1, 1)` for
`blockSum`. -/
theorem counterexample_lem_lips_etaLimsup_witness :
    let c := counterexampleSeq
    HasGrowthBound c 2 ∧ etaLimsup c 2 = 1 ∧
      (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 ∧ (1 / 4 : ℝ) ∈ Set.Icc (0 : ℝ) 1 ∧
      2 * etaLimsup c 2 * |(0 : ℝ) - 1 / 4| < |partialSum c 2 2 0 - partialSum c 2 2 (1 / 4)| ∧
      1 * etaLimsup c 2 * |(0 : ℝ) - 1 / 4| < |blockSum c 2 1 1 0 - blockSum c 2 1 1 (1 / 4)| := by
  let c := counterexampleSeq
  have hps0 : partialSum c 2 2 0 = 0 := by
    simp [partialSum_def, c, counterexampleSeq_def]
  have hps1 : partialSum c 2 2 (1 / 4) = 5 := by
    simp only [partialSum_def, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      zero_add, c, counterexampleSeq_def]
    norm_num [Real.distToInt_half]
  have hbs0 : blockSum c 2 1 1 0 = 0 := by
    simp [blockSum_def, c, counterexampleSeq_def]
  have hbs1 : blockSum c 2 1 1 (1 / 4) = 5 := by
    simp only [blockSum_def, Nat.Ico_succ_singleton, Finset.sum_singleton, c, counterexampleSeq_def]
    norm_num [Real.distToInt_half]
  refine ⟨hasGrowthBound_counterexampleSeq, etaLimsup_counterexampleSeq,
    ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ?_, ?_⟩
  · rw [etaLimsup_counterexampleSeq, hps0, hps1]
    norm_num
  · rw [etaLimsup_counterexampleSeq, hbs0, hbs1]
    norm_num

/-- Counterexample showing that the literal Lipschitz bounds with `etaLimsup` fail. -/
theorem counterexample_lem_lips_etaLimsup :
    ∃ (c : ℕ → ℝ) (b n n' m : ℕ) (x₁ x₂ : ℝ),
      2 ≤ b ∧ 1 ≤ n ∧ 1 ≤ n' ∧ 1 ≤ m ∧ HasGrowthBound c b ∧ etaLimsup c b = 1 ∧
      x₁ ∈ Set.Icc (0 : ℝ) 1 ∧ x₂ ∈ Set.Icc (0 : ℝ) 1 ∧
      (n : ℝ) * etaLimsup c b * |x₁ - x₂| < |partialSum c b n x₁ - partialSum c b n x₂| ∧
      (m : ℝ) * etaLimsup c b * |x₁ - x₂| < |blockSum c b n' m x₁ - blockSum c b n' m x₂| := by
  obtain ⟨hc, heta, hx1, hx2, hps, hbs⟩ := counterexample_lem_lips_etaLimsup_witness
  refine ⟨counterexampleSeq, 2, 2, 1, 1, 0, 1 / 4, by norm_num, by norm_num, le_rfl, le_rfl,
    hc, heta, hx1, hx2, ?_, ?_⟩
  · simpa using hps
  · simpa using hbs

end

end Papers.arxiv_2502_01140
