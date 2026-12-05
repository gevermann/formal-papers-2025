module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kahori Komaki, Ryohei Miyadera, Aoi
   Murakami, "A Variant of Wythoff's Game Defined by Hofstadter's G-Sequence", arXiv:2510.11767
   (v3), https://arxiv.org/abs/2510.11767. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Beatty.HofstadterG
public import Papers.arxiv_2510_11767.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Relation Between the Variant Sequence and Hofstadter's G-Sequence (`arXiv:2510.11767v3`, §4)

This module formalizes Section 4 of Kahori Komaki, Ryohei Miyadera, and Aoi Murakami,
*A Variant of Wythoff's Game Defined by Hofstadter's G-Sequence* (`arXiv:2510.11767v3`),
redefining the binary indicator sequence `variantG` via Hofstadter's G-sequence
(`Beatty.hofstadterG`), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2510.11767».hofstadterH`, `Papers.«arxiv-2510.11767».hofstadterH_eq_floor`:
  paper alias $h(n) = G(n)$ for Hofstadter's G-sequence, its paper-aligned recurrence for
  $n \ge 1$, and Theorem `\ref{theoremsust}` ($h(n) = \lfloor (n + 1) / \varphi \rfloor_+$).
* `Papers.«arxiv-2510.11767».floor_div_eq_of_upper_bounds`: Lemma `\ref{lemmaforgs}`, proving
  $m = \lfloor n / \varphi \rfloor_+$ whenever
  $\lfloor n\varphi \rfloor - 2 \le \lfloor m(\varphi + 1) \rfloor \le$
  $\lfloor n\varphi \rfloor - 1$.
* `Papers.«arxiv-2510.11767».hofstadterAuxF`,
  `Papers.«arxiv-2510.11767».existsUnique_hofstadterAuxF`,
  `Papers.«arxiv-2510.11767».hofstadterAuxF_no_witness_zero`: the auxiliary function $f(n)$
  for $n \ge 1$, its counterexample at $n = 0$, and its closed form $f(n) = h(n - 1)$.
* `Papers.«arxiv-2510.11767».hofstadterAuxF_gt_pred_iff`,
  `Papers.«arxiv-2510.11767».forntherem_counterexample_one`: repaired Lemma `\ref{forntherem}`
  for $n \ge 2$ together with its $n = 1$ counterexample.
* `Papers.«arxiv-2510.11767».variantG_eq_of_hofstadterG`,
  `Papers.«arxiv-2510.11767».variantGFromH`,
  `Papers.«arxiv-2510.11767».variantG_values_both_defs`: Corollary `\ref{relationhof}`, the
  computable Hofstadter redefinition of $g(n)$, and concrete evaluation for $n = 0, \dots, 8$
  via both definitions.

## Source correspondence

* `variant_of_Wythoff.tex` (`arXiv:2510.11767v3`, Section 4):
  * Unlabelled definition of $h$ and Theorem `\ref{theoremsust}` (lines 905–917):
    `hofstadterH`, `hofstadterH_zero`, `hofstadterH_of_one_le`, `hofstadterH_eq_floor`,
    `hofstadterH_pred_eq_floor`.
  * Lemma `\ref{lemmaforgs}` (lines 920–927): `a₁_eq_floor_div_add`,
    `floor_div_eq_of_upper_bounds`, `floor_div_eq_of_upper_bounds_nat`.
  * Definition `\ref{definitionoffuncf}` of $f$ (lines 960–965): `hofstadterAuxF_no_witness_zero`,
    `existsUnique_hofstadterAuxF`, `hofstadterAuxF`, `hofstadterAuxF_zero`,
    `hofstadterAuxF_spec`, `hofstadterAuxF_eq_of_bounds`, `hofstadterAuxF_eq_floor_div`,
    `hofstadterAuxF_eq_hofstadterG`, `hofstadterAuxF_add_self_eq_a₁`.
  * Lemma `\ref{forntherem}` (lines 975–977): `forntherem_counterexample_one`,
    `hofstadterAuxF_gt_pred_iff`.
  * Corollary `\ref{relationhof}` and redefinition of $g$ (lines 1004–1021):
    `variantG_eq_of_hofstadterG`, `variantGFromH`, `variantGFromH_zero`, `variantGFromH_one`,
    `variantGFromH_add_two`, `variantGFromH_eq_variantG`, `variantG_values_of_wythoff`,
    `variantGFromH_values`, `variantG_values_both_defs`.
-/

public section

namespace Papers.arxiv_2510_11767

/-! ### Hofstadter's G-sequence and Theorem `\ref{theoremsust}` -/

/-- Hofstadter's G-sequence $h(n) = G(n)$ (`Beatty.hofstadterG`). -/
abbrev hofstadterH : ℕ → ℕ :=
  Beatty.hofstadterG

/-- Base value $h(0) = 0$ of Hofstadter's G-sequence. -/
theorem hofstadterH_zero : hofstadterH 0 = 0 :=
  Beatty.hofstadterG_zero

/-- Paper-aligned recurrence $h(n) = n - h(h(n - 1))$ for $1 \le n$. -/
theorem hofstadterH_of_one_le {n : ℕ} (hn : 1 ≤ n) :
    hofstadterH n = n - hofstadterH (hofstadterH (n - 1)) := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 1 := ⟨n - 1, by omega⟩
  simpa only [Nat.add_sub_cancel] using Beatty.hofstadterG_succ k

/-- Theorem `\ref{theoremsust}`: closed-form formula
$h(n) = \lfloor (n + 1) / \varphi \rfloor_+$ for all $n \in \mathbb{N}$. -/
theorem hofstadterH_eq_floor (n : ℕ) :
    hofstadterH n = ⌊((n : ℝ) + 1) / Real.goldenRatio⌋₊ :=
  Beatty.hofstadterG_eq_floor n

/-- Shifted floor identity $h(n - 1) = \lfloor n / \varphi \rfloor_+$ for $1 \le n$. -/
theorem hofstadterH_pred_eq_floor {n : ℕ} (hn : 1 ≤ n) :
    hofstadterH (n - 1) = ⌊(n : ℝ) / Real.goldenRatio⌋₊ := by
  rw [hofstadterH_eq_floor, Nat.cast_sub hn]
  push_cast
  ring_nf

/-! ### Lemma `\ref{lemmaforgs}` -/

/-- Wythoff–Beatty identity $a_1(n) = \lfloor n / \varphi \rfloor_+ + n$, following from
$n \varphi = n / \varphi + n$. -/
theorem a₁_eq_floor_div_add (n : ℕ) :
    a₁ n = ⌊(n : ℝ) / Real.goldenRatio⌋₊ + n := by
  have hφ_pos : 0 < Real.goldenRatio := zero_lt_one.trans Real.one_lt_goldenRatio
  have hφ_sq : Real.goldenRatio ^ 2 = Real.goldenRatio + 1 := Real.goldenRatio_sq
  have hdiv : (n : ℝ) / Real.goldenRatio = (n : ℝ) * Real.goldenRatio - (n : ℝ) := by
    rw [div_eq_iff hφ_pos.ne']
    have hsq : (n : ℝ) * (Real.goldenRatio ^ 2 - Real.goldenRatio) = (n : ℝ) := by
      rw [hφ_sq]; ring
    linarith
  have ha₁_def : a₁ n = ⌊(n : ℝ) * Real.goldenRatio⌋₊ := Digraph.wythoffLower_def n
  rw [ha₁_def, show (n : ℝ) * Real.goldenRatio = (n : ℝ) / Real.goldenRatio + (n : ℝ) by linarith]
  exact Nat.floor_add_natCast (div_nonneg n.cast_nonneg hφ_pos.le) n

/-- Lemma `\ref{lemmaforgs}`: if $\lfloor n\varphi \rfloor - 2 \le \lfloor m(\varphi + 1) \rfloor
\le \lfloor n\varphi \rfloor - 1$ over $\mathbb{Z}$, then $m = \lfloor n / \varphi \rfloor_+$. -/
theorem floor_div_eq_of_upper_bounds {n m : ℕ}
    (hlo : (a₁ n : ℤ) - 2 ≤ (a₂ m : ℤ))
    (hhi : (a₂ m : ℤ) ≤ (a₁ n : ℤ) - 1) :
    m = ⌊(n : ℝ) / Real.goldenRatio⌋₊ := by
  have hφ_gt : 1 < Real.goldenRatio := Real.one_lt_goldenRatio
  have hφ_pos : 0 < Real.goldenRatio := zero_lt_one.trans hφ_gt
  have hφ_sq : Real.goldenRatio ^ 2 = Real.goldenRatio + 1 := Real.goldenRatio_sq
  set k : ℕ := ⌊(n : ℝ) / Real.goldenRatio⌋₊
  have ha₁_eq : a₁ n = k + n := a₁_eq_floor_div_add n
  have ha₁_def : a₁ n = ⌊(n : ℝ) * Real.goldenRatio⌋₊ := Digraph.wythoffLower_def n
  have ha₂_def : a₂ m = ⌊(m : ℝ) * (Real.goldenRatio + 1)⌋₊ := Digraph.wythoffUpper_def m
  have ha₁_le_nφ : (a₁ n : ℝ) ≤ (n : ℝ) * Real.goldenRatio := by
    rw [ha₁_def]; exact Nat.floor_le (mul_nonneg n.cast_nonneg hφ_pos.le)
  rcases lt_trichotomy m k with hlt | rfl | hgt
  · exfalso
    have hm1 : (m : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast (hlt : m + 1 ≤ k)
    have hcast : (a₁ n : ℝ) = (k : ℝ) + (n : ℝ) := by exact_mod_cast ha₁_eq
    have hmul_le : (m : ℝ) * (Real.goldenRatio + 1) ≤
        ((a₁ n : ℝ) - (n : ℝ) - 1) * (Real.goldenRatio + 1) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have hid : ((a₁ n : ℝ) - (n : ℝ) - 1) * (Real.goldenRatio + 1) =
        (a₁ n : ℝ) - (Real.goldenRatio + 1) +
          ((a₁ n : ℝ) - (n : ℝ) * Real.goldenRatio) * Real.goldenRatio := by
      calc ((a₁ n : ℝ) - (n : ℝ) - 1) * (Real.goldenRatio + 1)
          = (a₁ n : ℝ) - (Real.goldenRatio + 1) +
              ((a₁ n : ℝ) * Real.goldenRatio - (n : ℝ) * Real.goldenRatio ^ 2) := by
            rw [hφ_sq]; ring
        _ = _ := by ring
    have hprod_le : ((a₁ n : ℝ) - n * Real.goldenRatio) * Real.goldenRatio ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) hφ_pos.le
    have ha₂_le : (a₂ m : ℝ) ≤ (m : ℝ) * (Real.goldenRatio + 1) := by
      rw [ha₂_def]; exact Nat.floor_le (mul_nonneg m.cast_nonneg (by linarith))
    have hnat_lo : (a₁ n : ℝ) ≤ (a₂ m : ℝ) + 2 := by exact_mod_cast (by omega : a₁ n ≤ a₂ m + 2)
    linarith
  · rfl
  · exfalso
    have hk1_le : (k : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast (hgt : k + 1 ≤ m)
    have hn_lt_mφ : (n : ℝ) < (m : ℝ) * Real.goldenRatio :=
      (div_lt_iff₀ hφ_pos).mp ((Nat.lt_floor_add_one _).trans_le hk1_le)
    have hnφ_lt_mφ1 : (n : ℝ) * Real.goldenRatio < (m : ℝ) * (Real.goldenRatio + 1) := by
      calc (n : ℝ) * Real.goldenRatio
          < ((m : ℝ) * Real.goldenRatio) * Real.goldenRatio :=
            mul_lt_mul_of_pos_right hn_lt_mφ hφ_pos
        _ = (m : ℝ) * Real.goldenRatio ^ 2 := by ring
        _ = (m : ℝ) * (Real.goldenRatio + 1) := by rw [hφ_sq]
    have hmφ1_lt_a₂ : (m : ℝ) * (Real.goldenRatio + 1) < (a₂ m : ℝ) + 1 := by
      rw [ha₂_def]; exact Nat.lt_floor_add_one _
    have hnat_hi : (a₂ m : ℝ) + 1 ≤ (a₁ n : ℝ) := by exact_mod_cast (by omega : a₂ m + 1 ≤ a₁ n)
    linarith

/-- Natural-number form of Lemma `\ref{lemmaforgs}`: if $a_1(n) \le a_2(m) + 2$ and
$a_2(m) + 1 \le a_1(n)$, then $m = \lfloor n / \varphi \rfloor_+$. -/
theorem floor_div_eq_of_upper_bounds_nat {n m : ℕ}
    (hlo : a₁ n ≤ a₂ m + 2) (hhi : a₂ m + 1 ≤ a₁ n) :
    m = ⌊(n : ℝ) / Real.goldenRatio⌋₊ :=
  floor_div_eq_of_upper_bounds (by omega) (by omega)

/-! ### Unlabelled definition of $f$ and boundary erratum at $n = 0$ -/

/-- Counterexample at $n = 0$ to the unlabelled definition of $f(n)$: no $m \in \mathbb{N}$
satisfies $\lfloor 0 \cdot \varphi \rfloor - 2 \le \lfloor m(\varphi + 1) \rfloor
\le \lfloor 0 \cdot \varphi \rfloor - 1$. -/
theorem hofstadterAuxF_no_witness_zero :
    ¬ ∃ m : ℕ, (a₁ 0 : ℤ) - 2 ≤ (a₂ m : ℤ) ∧ (a₂ m : ℤ) ≤ (a₁ 0 : ℤ) - 1 := by
  rintro ⟨m, _, hm⟩
  have ha0 : a₁ 0 = 0 := Digraph.wythoffLower_zero
  rw [ha0] at hm; omega

/-- Existence and uniqueness of the witness $m \in \mathbb{N}$ satisfying
$\lfloor n\varphi \rfloor - 2 \le \lfloor m(\varphi + 1) \rfloor \le \lfloor n\varphi \rfloor - 1$
for all $1 \le n$. -/
theorem existsUnique_hofstadterAuxF {n : ℕ} (hn : 1 ≤ n) :
    ∃! m : ℕ, (a₁ n : ℤ) - 2 ≤ (a₂ m : ℤ) ∧ (a₂ m : ℤ) ≤ (a₁ n : ℤ) - 1 := by
  have hex : ∃ m : ℕ, (a₁ n : ℤ) - 2 ≤ (a₂ m : ℤ) ∧ (a₂ m : ℤ) ≤ (a₁ n : ℤ) - 1 := by
    rcases eq_or_lt_of_le hn with rfl | hn2
    · have ha1 : a₁ 1 = 1 := Digraph.wythoffLower_values.2.1
      have hu0 : a₂ 0 = 0 := Digraph.wythoffUpper_zero
      exact ⟨0, by omega, by omega⟩
    · rcases two_cases hn2 with ⟨m, _, _, hm2⟩ | ⟨m, _, _, hm2⟩ <;> exact ⟨m, by omega⟩
  obtain ⟨m, hm1, hm2⟩ := hex
  refine ⟨m, ⟨hm1, hm2⟩, fun m' ⟨hm'1, hm'2⟩ ↦ ?_⟩
  rw [floor_div_eq_of_upper_bounds hm'1 hm'2, floor_div_eq_of_upper_bounds hm1 hm2]

/-- The auxiliary function $f(n)$ of Section 4 (`variant_of_Wythoff.tex:960-965`), defined for
$1 \le n$ as the unique $m \in \mathbb{N}$ with
$\lfloor n\varphi \rfloor - 2 \le \lfloor m(\varphi + 1) \rfloor \le \lfloor n\varphi \rfloor - 1$
and totalized by $f(0) = 0$. -/
noncomputable def hofstadterAuxF (n : ℕ) : ℕ :=
  if hn : 1 ≤ n then (existsUnique_hofstadterAuxF hn).choose else 0

/-- Totalized value $f(0) = 0$ of `hofstadterAuxF`. -/
@[simp]
theorem hofstadterAuxF_zero : hofstadterAuxF 0 = 0 := by
  unfold hofstadterAuxF
  exact dite_eq_right_of_eq_false (eq_false (by omega : ¬ (1 : ℕ) ≤ 0))

/-- Defining inequality satisfied by `hofstadterAuxF n` for $1 \le n$. -/
theorem hofstadterAuxF_spec {n : ℕ} (hn : 1 ≤ n) :
    (a₁ n : ℤ) - 2 ≤ (a₂ (hofstadterAuxF n) : ℤ) ∧
      (a₂ (hofstadterAuxF n) : ℤ) ≤ (a₁ n : ℤ) - 1 := by
  have heq : hofstadterAuxF n = (existsUnique_hofstadterAuxF hn).choose := by
    unfold hofstadterAuxF; exact dite_eq_left_of_eq_true (eq_true hn)
  rw [heq]; exact (existsUnique_hofstadterAuxF hn).choose_spec.1

/-- Uniqueness characterization of `hofstadterAuxF n` for $1 \le n$. -/
theorem hofstadterAuxF_eq_of_bounds {n m : ℕ} (hn : 1 ≤ n)
    (hlo : (a₁ n : ℤ) - 2 ≤ (a₂ m : ℤ)) (hhi : (a₂ m : ℤ) ≤ (a₁ n : ℤ) - 1) :
    hofstadterAuxF n = m := by
  have heq : hofstadterAuxF n = (existsUnique_hofstadterAuxF hn).choose := by
    unfold hofstadterAuxF; exact dite_eq_left_of_eq_true (eq_true hn)
  rw [heq]; exact ((existsUnique_hofstadterAuxF hn).choose_spec.2 m ⟨hlo, hhi⟩).symm

/-- Closed-form Beatty representation $f(n) = \lfloor n / \varphi \rfloor_+$ for $1 \le n$. -/
theorem hofstadterAuxF_eq_floor_div {n : ℕ} (hn : 1 ≤ n) :
    hofstadterAuxF n = ⌊(n : ℝ) / Real.goldenRatio⌋₊ :=
  floor_div_eq_of_upper_bounds (hofstadterAuxF_spec hn).1 (hofstadterAuxF_spec hn).2

/-- Identification $f(n) = G(n - 1)$ with Hofstadter's G-sequence for $1 \le n$. -/
theorem hofstadterAuxF_eq_hofstadterG {n : ℕ} (hn : 1 ≤ n) :
    hofstadterAuxF n = Beatty.hofstadterG (n - 1) := by
  have hpred : Beatty.hofstadterG (n - 1) = ⌊(n : ℝ) / Real.goldenRatio⌋₊ :=
    hofstadterH_pred_eq_floor hn
  rw [hofstadterAuxF_eq_floor_div hn, hpred]

/-- Exact sum identity $f(n) + n = a_1(n)$ for $1 \le n$. -/
theorem hofstadterAuxF_add_self_eq_a₁ {n : ℕ} (hn : 1 ≤ n) :
    hofstadterAuxF n + n = a₁ n := by
  rw [hofstadterAuxF_eq_floor_div hn, a₁_eq_floor_div_add]

/-! ### Repaired Lemma `\ref{forntherem}` -/

/-- Counterexample at $n = 1$ to the unrestricted statement of Lemma `\ref{forntherem}`:
$a_1(1) = 1 = a_2(0) + 1$, whereas $f(1) = 0$ fails $f(1) > f_0$ for any $f_0 \in \mathbb{N}$. -/
theorem forntherem_counterexample_one :
    (∃ m : ℕ, a₁ 1 = a₂ m + 1) ∧ ∀ f₀ : ℕ, ¬ hofstadterAuxF 1 > f₀ := by
  have ha1 : a₁ 1 = 1 := Digraph.wythoffLower_values.2.1
  have hu0 : a₂ 0 = 0 := Digraph.wythoffUpper_zero
  have hf1 : hofstadterAuxF 1 = 0 := by
    rw [hofstadterAuxF_eq_hofstadterG le_rfl, Beatty.hofstadterG_zero]
  refine ⟨⟨0, by omega⟩, fun f₀ ↦ ?_⟩
  rw [hf1]; omega

/-- Repaired Lemma `\ref{forntherem}`: for all $n \ge 2$,
$f(n - 1) < f(n) \iff \exists m \in \mathbb{N},\; a_1(n) = a_2(m) + 1$, and
$f(n) = G(n - 1)$. -/
theorem hofstadterAuxF_gt_pred_iff {n : ℕ} (hn : 2 ≤ n) :
    (hofstadterAuxF (n - 1) < hofstadterAuxF n ↔ ∃ m : ℕ, a₁ n = a₂ m + 1) ∧
      hofstadterAuxF n = Beatty.hofstadterG (n - 1) := by
  have hn1 : 1 ≤ n := by omega
  have hpred1 : 1 ≤ n - 1 := by omega
  refine ⟨?_, hofstadterAuxF_eq_hofstadterG hn1⟩
  have hfn : hofstadterAuxF n + n = a₁ n := hofstadterAuxF_add_self_eq_a₁ hn1
  have hfpred : hofstadterAuxF (n - 1) + (n - 1) = a₁ (n - 1) :=
    hofstadterAuxF_add_self_eq_a₁ hpred1
  rcases two_cases hn with ⟨m, _, hm1, hm2⟩ | ⟨m, _, _, hm2⟩
  · have hno : ¬ ∃ m' : ℕ, a₁ n = a₂ m' + 1 := by
      rintro ⟨m', hm'⟩
      have hm_lt : m < m' :=
        Digraph.wythoffUpper_strictMono.lt_iff_lt.mp (by omega : a₂ m < a₂ m')
      have hm1_le : a₂ (m + 1) ≤ a₂ m' := Digraph.wythoffUpper_strictMono.monotone hm_lt
      have hsub := a₂_succ_sub m
      omega
    exact ⟨fun _ ↦ by omega, fun hex ↦ (hno hex).elim⟩
  · exact ⟨fun _ ↦ ⟨m, hm2⟩, fun _ ↦ by omega⟩

/-! ### Corollary `\ref{relationhof}` and concrete evaluations -/

/-- Corollary `\ref{relationhof}`: for all $n \ge 2$,
`variantG n = if G(n - 2) < G(n - 1) then 1 - variantG (G(n - 1)) else 1`. -/
theorem variantG_eq_of_hofstadterG {n : ℕ} (hn : 2 ≤ n) :
    variantG n =
      if Beatty.hofstadterG (n - 2) < Beatty.hofstadterG (n - 1) then
        1 - variantG (Beatty.hofstadterG (n - 1))
      else 1 := by
  have hn1 : 1 ≤ n := by omega
  have hpred1 : 1 ≤ n - 1 := by omega
  have hf_n : hofstadterAuxF n = Beatty.hofstadterG (n - 1) :=
    hofstadterAuxF_eq_hofstadterG hn1
  have hf_pred : hofstadterAuxF (n - 1) = Beatty.hofstadterG (n - 2) := by
    rw [hofstadterAuxF_eq_hofstadterG hpred1, show n - 1 - 1 = n - 2 by omega]
  have hiff := (hofstadterAuxF_gt_pred_iff hn).1
  rw [hf_n, hf_pred] at hiff
  split_ifs with hlt
  · obtain ⟨m, hm⟩ := hiff.mp hlt
    have hm_eq : m = Beatty.hofstadterG (n - 1) := by
      rw [← hf_n]
      exact (hofstadterAuxF_eq_of_bounds hn1 (by omega) (by omega)).symm
    rw [variantG_of_eq_add_one hm, hm_eq]
  · exact variantG_of_forall_ne fun m hm ↦ hlt (hiff.mpr ⟨m, hm⟩)

/-- Computable redefinition of `variantG` in terms of Hofstadter's G-sequence
(`variant_of_Wythoff.tex:1020-1021`). -/
def variantGFromH : ℕ → ℕ
  | 0 => 1
  | 1 => 0
  | n + 2 =>
    if Beatty.hofstadterG n < Beatty.hofstadterG (n + 1) then
      1 - variantGFromH (Beatty.hofstadterG (n + 1))
    else 1
termination_by n => n
decreasing_by
  exact Nat.lt_succ_of_le (Beatty.hofstadterG_le (n + 1))

/-- Base value `variantGFromH 0 = 1`. -/
@[simp]
theorem variantGFromH_zero : variantGFromH 0 = 1 := by unfold variantGFromH; rfl

/-- Base value `variantGFromH 1 = 0`. -/
@[simp]
theorem variantGFromH_one : variantGFromH 1 = 0 := by unfold variantGFromH; rfl

/-- Recursive step of `variantGFromH` at `n + 2`. -/
theorem variantGFromH_add_two (n : ℕ) :
    variantGFromH (n + 2) =
      if Beatty.hofstadterG n < Beatty.hofstadterG (n + 1) then
        1 - variantGFromH (Beatty.hofstadterG (n + 1))
      else 1 := by
  conv_lhs => unfold variantGFromH

/-- Equivalence of the Hofstadter-G redefinition `variantGFromH` with `variantG` on all of
$\mathbb{N}$. -/
theorem variantGFromH_eq_variantG (n : ℕ) : variantGFromH n = variantG n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | k
    · rw [variantGFromH_zero, variantG_zero]
    · rw [variantGFromH_one, variantG_one]
    · rw [variantGFromH_add_two, variantG_eq_of_hofstadterG (by omega)]
      rw [show k + 2 - 1 = k + 1 from rfl, show k + 2 - 2 = k from rfl]
      split_ifs
      · rw [ih _ (Nat.lt_succ_of_le (Beatty.hofstadterG_le (k + 1)))]
      · rfl

private lemma goldenRatio_hundredths_bounds :
    (1.61 : ℝ) < Real.goldenRatio ∧ Real.goldenRatio < (1.62 : ℝ) := by
  have hφ1 : 1 < Real.goldenRatio := Real.one_lt_goldenRatio
  have hφ2 : Real.goldenRatio ^ 2 = Real.goldenRatio + 1 := Real.goldenRatio_sq
  constructor <;> · by_contra hle; push Not at hle; nlinarith

private lemma a₁_values_six_to_eight : a₁ 6 = 9 ∧ a₁ 7 = 11 ∧ a₁ 8 = 12 := by
  obtain ⟨hlo, hhi⟩ := goldenRatio_hundredths_bounds
  have hfloor : ∀ m v : ℕ, (v : ℝ) ≤ (m : ℝ) * Real.goldenRatio →
      (m : ℝ) * Real.goldenRatio < (v : ℝ) + 1 → a₁ m = v := by
    intro m v h1 h2
    have ha₁_def : a₁ m = ⌊(m : ℝ) * Real.goldenRatio⌋₊ := Digraph.wythoffLower_def m
    rw [ha₁_def, Nat.floor_eq_iff (mul_nonneg m.cast_nonneg (by linarith))]
    exact ⟨h1, h2⟩
  refine ⟨hfloor 6 9 ?_ ?_, hfloor 7 11 ?_ ?_, hfloor 8 12 ?_ ?_⟩ <;> (push_cast; linarith)

private lemma forall_a₁_ne_a₂_add_one_of_between {n k k' : ℕ} (hk' : k + 1 = k')
    (hk : a₂ k + 1 < a₁ n) (hk1 : a₁ n < a₂ k' + 1) :
    ∀ m : ℕ, a₁ n ≠ a₂ m + 1 := by
  subst hk'; intro m hm
  rcases le_or_gt m k with hmk | hkm
  · have hle : a₂ m ≤ a₂ k := Digraph.wythoffUpper_strictMono.monotone hmk; omega
  · have hle : a₂ (k + 1) ≤ a₂ m := Digraph.wythoffUpper_strictMono.monotone hkm; omega

/-- Concrete evaluation of `variantG n` for $n = 0, \dots, 8$ directly from Definition
`\ref{newfunction}` via $a_1$ and $a_2$. -/
theorem variantG_values_of_wythoff :
    variantG 0 = 1 ∧ variantG 1 = 0 ∧ variantG 2 = 1 ∧ variantG 3 = 1 ∧
      variantG 4 = 0 ∧ variantG 5 = 0 ∧ variantG 6 = 1 ∧ variantG 7 = 1 ∧
      variantG 8 = 1 := by
  have ha₁_vals : a₁ 0 = 0 ∧ a₁ 1 = 1 ∧ a₁ 2 = 3 ∧ a₁ 3 = 4 ∧ a₁ 4 = 6 ∧ a₁ 5 = 8 :=
    Digraph.wythoffLower_values
  obtain ⟨_, _, _, ha3, ha4, ha5⟩ := ha₁_vals
  obtain ⟨ha6, ha7, ha8⟩ := a₁_values_six_to_eight
  have ha₂_vals : a₂ 0 = 0 ∧ a₂ 1 = 2 ∧ a₂ 2 = 5 ∧ a₂ 3 = 7 ∧ a₂ 4 = 10 ∧ a₂ 5 = 13 :=
    Digraph.wythoffUpper_values
  obtain ⟨_, hu1, hu2, hu3, hu4, hu5⟩ := ha₂_vals
  have hg3 : variantG 3 = 1 := variantG_of_forall_ne
    (forall_a₁_ne_a₂_add_one_of_between (k := 1) (k' := 2) rfl (by omega) (by omega))
  have hg4 : variantG 4 = 0 := by rw [variantG_of_eq_add_one (m := 2) (by omega), variantG_two]
  have hg5 : variantG 5 = 0 := by rw [variantG_of_eq_add_one (m := 3) (by omega), hg3]
  have hg6 : variantG 6 = 1 := variantG_of_forall_ne
    (forall_a₁_ne_a₂_add_one_of_between (k := 3) (k' := 4) rfl (by omega) (by omega))
  have hg7 : variantG 7 = 1 := by rw [variantG_of_eq_add_one (m := 4) (by omega), hg4]
  have hg8 : variantG 8 = 1 := variantG_of_forall_ne
    (forall_a₁_ne_a₂_add_one_of_between (k := 4) (k' := 5) rfl (by omega) (by omega))
  exact ⟨variantG_zero, variantG_one, variantG_two, hg3, hg4, hg5, hg6, hg7, hg8⟩

/-- Concrete evaluation of `variantGFromH n` for $n = 0, \dots, 8$ via Hofstadter's G-sequence
and `Beatty.hofstadterG_values`. -/
theorem variantGFromH_values :
    variantGFromH 0 = 1 ∧ variantGFromH 1 = 0 ∧ variantGFromH 2 = 1 ∧
      variantGFromH 3 = 1 ∧ variantGFromH 4 = 0 ∧ variantGFromH 5 = 0 ∧
      variantGFromH 6 = 1 ∧ variantGFromH 7 = 1 ∧ variantGFromH 8 = 1 := by
  obtain ⟨hh0, hh1, hh2, hh3, hh4, hh5, hh6, hh7, _⟩ := Beatty.hofstadterG_values
  have h2 : variantGFromH 2 = 1 := by rw [variantGFromH_add_two, hh0, hh1]; simp
  have h3 : variantGFromH 3 = 1 := by rw [variantGFromH_add_two, hh1, hh2]; simp
  have h4 : variantGFromH 4 = 0 := by rw [variantGFromH_add_two, hh2, hh3]; simp [h2]
  have h5 : variantGFromH 5 = 0 := by rw [variantGFromH_add_two, hh3, hh4]; simp [h3]
  have h6 : variantGFromH 6 = 1 := by rw [variantGFromH_add_two, hh4, hh5]; simp
  have h7 : variantGFromH 7 = 1 := by rw [variantGFromH_add_two, hh5, hh6]; simp [h4]
  have h8 : variantGFromH 8 = 1 := by rw [variantGFromH_add_two, hh6, hh7]; simp
  exact ⟨variantGFromH_zero, variantGFromH_one, h2, h3, h4, h5, h6, h7, h8⟩

/-- Joint concrete evaluation for $n = 0, \dots, 8$ confirming that `variantG` and the
Hofstadter-G redefinition `variantGFromH` produce the exact same values
$1, 0, 1, 1, 0, 0, 1, 1, 1$. -/
theorem variantG_values_both_defs :
    (variantG 0 = 1 ∧ variantGFromH 0 = 1) ∧ (variantG 1 = 0 ∧ variantGFromH 1 = 0) ∧
      (variantG 2 = 1 ∧ variantGFromH 2 = 1) ∧ (variantG 3 = 1 ∧ variantGFromH 3 = 1) ∧
      (variantG 4 = 0 ∧ variantGFromH 4 = 0) ∧ (variantG 5 = 0 ∧ variantGFromH 5 = 0) ∧
      (variantG 6 = 1 ∧ variantGFromH 6 = 1) ∧ (variantG 7 = 1 ∧ variantGFromH 7 = 1) ∧
      (variantG 8 = 1 ∧ variantGFromH 8 = 1) := by
  obtain ⟨g0, g1, g2, g3, g4, g5, g6, g7, g8⟩ := variantG_values_of_wythoff
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩ := variantGFromH_values
  exact ⟨⟨g0, h0⟩, ⟨g1, h1⟩, ⟨g2, h2⟩, ⟨g3, h3⟩, ⟨g4, h4⟩, ⟨g5, h5⟩, ⟨g6, h6⟩, ⟨g7, h7⟩,
    ⟨g8, h8⟩⟩

end Papers.arxiv_2510_11767
