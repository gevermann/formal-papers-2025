module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiaqi Liao, Hong Liu, Guiying Yan,
   "Isodiametric inequality for vector spaces", arXiv:2503.19239,
   https://arxiv.org/abs/2503.19239. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2503_19239.Intersecting
public import Papers.arxiv_2503_19239.MetricSpace
public import Papers.arxiv_2503_19239.Preliminaries

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Isodiametric Inequality for Vector Spaces: The Large-Diameter Case (`d ≥ 4`, `n > 2d`)

Formalization of Subsection 3.3 of Jiaqi Liao, Hong Liu, and Guiying Yan,
*Isodiametric inequality for vector spaces* (`main.tex`),
establishing the $d \ge 4$, $n > 2d$ case of the main isodiametric inequality (`\label{main_thm}`)
under standard Lean axioms.

## Main declarations

- **Tail-sum bounds (`\label{eq:last}`, `\label{eq:last2}`, `namespace Submodule`)**:
  - `Submodule.sum_natCard_dimSlice_tail_lt`: general exponential tail-sum bound
    $\sum_{k = a}^b |\mathcal{F}(k)| < \frac{2}{q^t - 1} \binom{n}{t}_q$ for $t = \lfloor d / 2
    \rfloor \ge 2$, $2d < n$, $2m \le n - d$, $t + 1 \le a$, and $b \le m + d$.
  - `Submodule.sum_natCard_dimSlice_tail_le_of_card_two_div_two`: sharper five-term tail bound
    $\sum_{k = 3}^b |\mathcal{F}(k)| \le \frac{41}{64} \binom{n}{2}_q$ when $q = 2$, $t = 2$, and
    $m \le 2$.
- **Middle-slice intersection bounds (`namespace Submodule`)**:
  - `Submodule.natCard_dimSlice_add_disjoint_le_qBinom`: complementary count bound
    $|\mathcal{F}(t)| + q^{M t} \binom{n - M}{t}_q \le \binom{n}{t}_q$ when $\mathcal{F}(M)$ is
    nonempty and $d < t + M$.
  - `Submodule.natCard_dimSlice_le_eleven_div_thirtytwo_qBinom`:
    $|\mathcal{F}(2)| \le \frac{11}{32} \binom{n}{2}_q$ for $t = 2$ and $M + 2 < n$.
  - `Submodule.natCard_dimSlice_le_half_qBinom`:
    $|\mathcal{F}(t)| \le \frac{1}{2} \binom{n}{t}_q$ for $t \ge 2$ and $M + t < n$.
- **Main large-diameter theorems (`\label{main_thm}`, `namespace Submodule`)**:
  - `Submodule.card_le_of_finrank_gt_two_mul_ge_four_even`: even-diameter bound ($d = 2t$,
    $t \ge 2$, $4t < \dim_F V$) $|\mathcal{F}| \le \sum_{i = 0}^t \binom{\dim_F V}{i}_q$.
  - `Submodule.card_le_of_finrank_gt_two_mul_ge_four_odd`: odd-diameter bound ($d = 2t + 1$,
    $t \ge 2$, $4t + 2 < \dim_F V$)
    $|\mathcal{F}| \le \sum_{i = 0}^t \binom{\dim_F V}{i}_q + \binom{\dim_F V - 1}{t}_q$.

## Source correspondence

- `main.tex`:
  - Subsection 3.3, Eqs. `\label{eq:last}` and `\label{eq:last2}` (lines 459–474):
    `Submodule.sum_natCard_dimSlice_tail_lt`.
  - Subsection 3.3, five-term $q = t = 2$ tail bound (line 503):
    `Submodule.sum_natCard_dimSlice_tail_le_of_card_two_div_two`.
  - Subsection 3.3, middle-slice bound (lines 484–500):
    `Submodule.natCard_dimSlice_add_disjoint_le_qBinom`,
    `Submodule.natCard_dimSlice_le_eleven_div_thirtytwo_qBinom`,
    `Submodule.natCard_dimSlice_le_half_qBinom`.
  - Subsection 3.3 and Theorem `\label{main_thm}` (lines 457–522):
    `Submodule.card_le_of_finrank_gt_two_mul_ge_four_even`,
    `Submodule.card_le_of_finrank_gt_two_mul_ge_four_odd`.

-/

@[expose] public section

namespace Papers.arxiv_2503_19239

namespace Submodule

open _root_.Submodule

section BasicHelpers

private lemma qBinom_nat_cast_real (q n k : ℕ) :
    ((qBinom q n k : ℕ) : ℝ) = qBinom (q : ℝ) n k :=
  RingHom.map_qBinom (Nat.castRingHom ℝ) q n k

private lemma qBinom_pos_real {q n k : ℕ} (hk : k ≤ n) : (0 : ℝ) < (qBinom q n k : ℝ) := by
  rw [← qBinom_nat_cast_real]
  exact Nat.cast_pos.mpr (Nat.qBinom_pos q hk)

private lemma two_le_natCard_field {F : Type*} [Field F] [Finite F] : 2 ≤ Nat.card F := by
  cases nonempty_fintype F
  rw [Nat.card_eq_fintype_card]
  exact Nat.succ_le_of_lt Fintype.one_lt_card

private lemma dimSlice_ratio_lt_of_le_qBinom_sub {F V : Type*} [Field F] [Finite F]
    [AddCommGroup V] [Module F V] {ℱ : Set (Submodule F V)} {k t r : ℕ}
    (ht : 1 ≤ t) (htn : t ≤ Module.finrank F V) (hr : 1 ≤ r)
    (hslice : Nat.card (dimSlice ℱ k) ≤ qBinom (Nat.card F) (Module.finrank F V - r) t) :
    (Nat.card (dimSlice ℱ k) : ℝ) / (qBinom (Nat.card F) (Module.finrank F V) t : ℝ) <
      ((Nat.card F : ℝ)⁻¹ ^ t) ^ r := by
  have hden_pos : (0 : ℝ) < (qBinom (Nat.card F) (Module.finrank F V) t : ℝ) :=
    qBinom_pos_real htn
  have hcast : (Nat.card (dimSlice ℱ k) : ℝ) ≤
      (qBinom (Nat.card F) (Module.finrank F V - r) t : ℝ) := by
    rw [← qBinom_nat_cast_real]
    exact_mod_cast hslice
  exact (div_le_div_of_nonneg_right hcast hden_pos.le).trans_lt
    (qBinom_sub_div_qBinom_lt_inv_pow (two_le_natCard_field (F := F)) ht htn hr)

end BasicHelpers

variable {F V : Type*} [Field F] [Finite F] [AddCommGroup V] [Module F V]
  [FiniteDimensional F V]

/-! ### 1. Tail-sum bounds -/

section TailBounds

private lemma dimSlice_ratio_lt_left {ℱ : Set (Submodule F V)} {d k : ℕ}
    (hd : 2 ≤ d) (hn : 2 * d < Module.finrank F V) (hdiam : subspaceDiam ℱ ≤ d)
    (hk_lo : d / 2 + 1 ≤ k) (hk_hi : k ≤ Module.finrank F V / 2) :
    (Nat.card (dimSlice ℱ k) : ℝ) /
        (qBinom (Nat.card F) (Module.finrank F V) (d / 2) : ℝ) <
      ((Nat.card F : ℝ)⁻¹ ^ (d / 2)) ^ (k - d / 2) := by
  have hslice :=
    natCard_dimSlice_le_max_qBinom (F := F) (V := V) (k := k) hdiam (by omega) (by omega)
  rw [max_eq_left (qBinom_mono_left (Nat.card F) (by omega)),
    show Module.finrank F V - k + d / 2 = Module.finrank F V - (k - d / 2) by omega] at hslice
  exact dimSlice_ratio_lt_of_le_qBinom_sub (by omega) (by omega) (by omega) hslice

private lemma dimSlice_ratio_lt_right {ℱ : Set (Submodule F V)} {d k : ℕ}
    (hd : 2 ≤ d) (hn : 2 * d < Module.finrank F V) (hdiam : subspaceDiam ℱ ≤ d)
    (hk_lo : Module.finrank F V / 2 < k) (hk_hi : k + d / 2 < Module.finrank F V) :
    (Nat.card (dimSlice ℱ k) : ℝ) /
        (qBinom (Nat.card F) (Module.finrank F V) (d / 2) : ℝ) <
      ((Nat.card F : ℝ)⁻¹ ^ (d / 2)) ^ (Module.finrank F V - k - d / 2) := by
  have hslice :=
    natCard_dimSlice_le_max_qBinom (F := F) (V := V) (k := k) hdiam (by omega) (by omega)
  rw [max_eq_right (qBinom_mono_left (Nat.card F) (by omega)),
    show k + d / 2 = Module.finrank F V - (Module.finrank F V - k - d / 2) by omega] at hslice
  exact dimSlice_ratio_lt_of_le_qBinom_sub (by omega) (by omega) (by omega) hslice

private lemma sum_natCard_dimSlice_div_le_image_sums {ℱ : Set (Submodule F V)} {d m a b : ℕ}
    (hd : 2 ≤ d) (hn : 2 * d < Module.finrank F V) (hdiam : subspaceDiam ℱ ≤ d)
    (hm : 2 * m ≤ Module.finrank F V - d) (ha : d / 2 + 1 ≤ a) (hb : b ≤ m + d) :
    let S₁ := (Finset.Icc a b).filter (· ≤ Module.finrank F V / 2)
    let S₂ := (Finset.Icc a b).filter (Module.finrank F V / 2 < ·)
    let s₁ := S₁.image (fun k ↦ k - d / 2)
    let s₂ := S₂.image (fun k ↦ Module.finrank F V - k - d / 2)
    (∀ r ∈ s₁, 1 ≤ r) ∧ (∀ r ∈ s₂, 1 ≤ r) ∧
      s₁.card + s₂.card = (Finset.Icc a b).card ∧
      (∑ k ∈ Finset.Icc a b, (Nat.card (dimSlice ℱ k) : ℝ)) /
          (qBinom (Nat.card F) (Module.finrank F V) (d / 2) : ℝ) ≤
        (∑ r ∈ s₁, ((Nat.card F : ℝ)⁻¹ ^ (d / 2)) ^ r) +
          (∑ r ∈ s₂, ((Nat.card F : ℝ)⁻¹ ^ (d / 2)) ^ r) := by
  set n := Module.finrank F V
  set q := Nat.card F
  set t := d / 2
  set S₁ := (Finset.Icc a b).filter (· ≤ n / 2)
  set S₂ := (Finset.Icc a b).filter (n / 2 < ·)
  set s₁ := S₁.image (fun k ↦ k - t)
  set s₂ := S₂.image (fun k ↦ n - k - t)
  have hkt : ∀ k ∈ Finset.Icc a b, k + t < n := fun k hk ↦ by
    have ⟨_, hkb⟩ := Finset.mem_Icc.mp hk
    omega
  have hinj1 : Set.InjOn (fun k ↦ k - t) (S₁ : Set ℕ) := by
    intro k₁ hk₁ k₂ hk₂ heq
    dsimp only at heq
    have h1 := Finset.mem_Icc.mp (Finset.mem_filter.mp hk₁).1
    have h2 := Finset.mem_Icc.mp (Finset.mem_filter.mp hk₂).1
    omega
  have hinj2 : Set.InjOn (fun k ↦ n - k - t) (S₂ : Set ℕ) := by
    intro k₁ hk₁ k₂ hk₂ heq
    dsimp only at heq
    have h1 := hkt k₁ (Finset.mem_filter.mp hk₁).1
    have h2 := hkt k₂ (Finset.mem_filter.mp hk₂).1
    omega
  have hs1_pos : ∀ r ∈ s₁, 1 ≤ r := by
    intro r hr
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hr
    have hka := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).1
    omega
  have hs2_pos : ∀ r ∈ s₂, 1 ≤ r := by
    intro r hr
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hr
    have hlt := hkt k (Finset.mem_filter.mp hk).1
    omega
  have hS_split : S₂ = (Finset.Icc a b).filter (fun k ↦ ¬ k ≤ n / 2) := by
    ext k
    simp only [S₂, Finset.mem_filter, not_le]
  have hcard : s₁.card + s₂.card = (Finset.Icc a b).card := by
    rw [Finset.card_image_of_injOn hinj1, Finset.card_image_of_injOn hinj2, hS_split]
    have hsum1 :
        ∑ _k ∈ S₁, (1 : ℕ) + ∑ _k ∈ (Finset.Icc a b).filter (fun k ↦ ¬ k ≤ n / 2), (1 : ℕ) =
          ∑ _k ∈ Finset.Icc a b, (1 : ℕ) :=
      Finset.sum_filter_add_sum_filter_not (Finset.Icc a b) (· ≤ n / 2) (fun _ ↦ (1 : ℕ))
    simpa only [Finset.sum_const, smul_eq_mul, mul_one] using hsum1
  have hsum_split :
      ∑ k ∈ Finset.Icc a b,
          (Nat.card (dimSlice ℱ k) : ℝ) / (qBinom q n t : ℝ) =
        (∑ k ∈ S₁, (Nat.card (dimSlice ℱ k) : ℝ) / (qBinom q n t : ℝ)) +
          (∑ k ∈ S₂, (Nat.card (dimSlice ℱ k) : ℝ) / (qBinom q n t : ℝ)) := by
    rw [hS_split, Finset.sum_filter_add_sum_filter_not]
  have hsum1 :
      ∑ k ∈ S₁, (Nat.card (dimSlice ℱ k) : ℝ) / (qBinom q n t : ℝ) ≤
        ∑ r ∈ s₁, ((q : ℝ)⁻¹ ^ t) ^ r := by
    rw [Finset.sum_image hinj1]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have ⟨hkIcc, hkle⟩ := Finset.mem_filter.mp hk
    have hka := (Finset.mem_Icc.mp hkIcc).1
    exact (dimSlice_ratio_lt_left hd hn hdiam (by omega) hkle).le
  have hsum2 :
      ∑ k ∈ S₂, (Nat.card (dimSlice ℱ k) : ℝ) / (qBinom q n t : ℝ) ≤
        ∑ r ∈ s₂, ((q : ℝ)⁻¹ ^ t) ^ r := by
    rw [Finset.sum_image hinj2]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have ⟨hkIcc, hkgt⟩ := Finset.mem_filter.mp hk
    exact (dimSlice_ratio_lt_right hd hn hdiam hkgt (hkt k hkIcc)).le
  refine ⟨hs1_pos, hs2_pos, hcard, ?_⟩
  rw [Finset.sum_div, hsum_split]
  exact add_le_add hsum1 hsum2

/-- General exponential tail-sum bound: if `4 ≤ d`,
`2 * d < Module.finrank F V`, `subspaceDiam ℱ ≤ d`, `2 * m ≤ Module.finrank F V - d`,
`d / 2 + 1 ≤ a`, and `b ≤ m + d`, then
`∑ k ∈ Finset.Icc a b, |ℱ(k)| < (2 / (q ^ (d / 2) - 1)) * qBinom q n (d / 2)`. -/
theorem sum_natCard_dimSlice_tail_lt {ℱ : Set (Submodule F V)} {d m a b : ℕ}
    (hd : 4 ≤ d) (hn : 2 * d < Module.finrank F V) (hdiam : subspaceDiam ℱ ≤ d)
    (hm : 2 * m ≤ Module.finrank F V - d) (ha : d / 2 + 1 ≤ a) (hb : b ≤ m + d) :
    (∑ k ∈ Finset.Icc a b, (Nat.card (dimSlice ℱ k) : ℝ)) <
      (2 / ((Nat.card F : ℝ) ^ (d / 2) - 1)) *
        (qBinom (Nat.card F) (Module.finrank F V) (d / 2) : ℝ) := by
  set n := Module.finrank F V
  set q := Nat.card F
  set t := d / 2
  have hq : 2 ≤ q := two_le_natCard_field (F := F)
  have ht : 1 ≤ t := by omega
  have htn : t ≤ n := by omega
  have hden_pos : (0 : ℝ) < (qBinom q n t : ℝ) := by
    rw [← qBinom_nat_cast_real]
    exact Nat.cast_pos.mpr (Nat.qBinom_pos q htn)
  have ⟨hs1, hs2, _, hle⟩ :=
    sum_natCard_dimSlice_div_le_image_sums (F := F) (V := V) (ℱ := ℱ) (by omega) hn hdiam hm ha hb
  have h1 := sum_inv_pow_lt_inv_sub_one hq ht hs1
  have h2 := sum_inv_pow_lt_inv_sub_one hq ht hs2
  have hdiv_lt : (∑ k ∈ Finset.Icc a b, (Nat.card (dimSlice ℱ k) : ℝ)) / (qBinom q n t : ℝ) <
      2 / ((q : ℝ) ^ t - 1) := by
    calc (∑ k ∈ Finset.Icc a b, (Nat.card (dimSlice ℱ k) : ℝ)) / (qBinom q n t : ℝ)
        ≤ _ := hle
      _ < 1 / ((q : ℝ) ^ t - 1) + 1 / ((q : ℝ) ^ t - 1) := add_lt_add h1 h2
      _ = 2 / ((q : ℝ) ^ t - 1) := by ring
  exact (div_lt_iff₀ hden_pos).mp hdiv_lt

/-- Sharper five-term tail-sum bound when `q = 2` and `d / 2 = 2`: if `Nat.card F = 2`,
`d / 2 = 2`, `2 * d < Module.finrank F V`, `subspaceDiam ℱ ≤ d`,
`2 * m ≤ Module.finrank F V - d`, `m ≤ 2`, and `b ≤ m + d`, then
`∑ k ∈ Finset.Icc 3 b, |ℱ(k)| ≤ (41 / 64) * qBinom q n 2`. -/
theorem sum_natCard_dimSlice_tail_le_of_card_two_div_two {ℱ : Set (Submodule F V)} {d m b : ℕ}
    (hq : Nat.card F = 2) (ht : d / 2 = 2) (hn : 2 * d < Module.finrank F V)
    (hdiam : subspaceDiam ℱ ≤ d) (hm : 2 * m ≤ Module.finrank F V - d) (hm2 : m ≤ 2)
    (hb : b ≤ m + d) :
    (∑ k ∈ Finset.Icc 3 b, (Nat.card (dimSlice ℱ k) : ℝ)) ≤
      (41 / 64 : ℝ) * (qBinom (Nat.card F) (Module.finrank F V) 2 : ℝ) := by
  set n := Module.finrank F V
  have hden_pos : (0 : ℝ) < (qBinom (Nat.card F) n 2 : ℝ) := by
    rw [← qBinom_nat_cast_real]
    exact Nat.cast_pos.mpr (Nat.qBinom_pos (Nat.card F) (by omega))
  have ⟨hs1, hs2, hcard, hle⟩ :=
    sum_natCard_dimSlice_div_le_image_sums (F := F) (V := V) (ℱ := ℱ)
      (d := d) (m := m) (a := 3) (b := b) (by omega) hn hdiam hm (by omega) hb
  have hIcc_card : (Finset.Icc 3 b).card ≤ 5 := by
    rw [Nat.card_Icc]
    omega
  have hpair := sum_inv_four_pow_pair_le hs1 hs2 (hcard.trans_le hIcc_card)
  have hpow4 : (Nat.card F : ℝ)⁻¹ ^ 2 = (4 : ℝ)⁻¹ := by
    rw [hq]
    norm_num
  rw [ht] at hpair
  rw [ht, hpow4] at hle
  have hle' : (∑ k ∈ Finset.Icc 3 b, (Nat.card (dimSlice ℱ k) : ℝ)) /
      (qBinom (Nat.card F) n 2 : ℝ) ≤ 41 / 64 := hle.trans hpair
  exact (div_le_iff₀ hden_pos).mp hle'

end TailBounds

/-! ### 2. Middle-slice intersection bounds -/

section MiddleSliceBounds

/-- Complementary count bound for the middle slice: if `subspaceDiam ℱ ≤ d`, `M ∈ dimSupp ℱ`, and
`d < t + M`, then every subspace in `dimSlice ℱ t` meets a fixed `Y ∈ dimSlice ℱ M` nontrivially,
yielding `|ℱ(t)| + q ^ (M * t) * qBinom q (n - M) t ≤ qBinom q n t`. -/
theorem natCard_dimSlice_add_disjoint_le_qBinom {ℱ : Set (Submodule F V)} {d t M : ℕ}
    (hdiam : subspaceDiam ℱ ≤ d) (hM : M ∈ dimSupp ℱ) (hdM : d < t + M) :
    Nat.card (dimSlice ℱ t) +
        Nat.card F ^ (M * t) * qBinom (Nat.card F) (Module.finrank F V - M) t ≤
      qBinom (Nat.card F) (Module.finrank F V) t := by
  have : Finite V := Module.finite_of_finite F
  cases nonempty_fintype V
  classical
  obtain ⟨Y, hY, hYdim⟩ := mem_dimSupp_iff.mp hM
  have hYslice : Y ∈ dimSlice ℱ M := ⟨hY, hYdim⟩
  have hcross := isCrossIntersecting_dimSlice_of_subspaceDiam_le (i := t) (j := M) hdiam
  let S_all : Finset (Submodule F V) := Finset.univ.filter fun X ↦ Module.finrank F X = t
  let S_F : Finset (Submodule F V) := Finset.univ.filter fun X ↦ X ∈ dimSlice ℱ t
  let S_disj : Finset (Submodule F V) :=
    Finset.univ.filter fun X ↦ Module.finrank F X = t ∧ Module.finrank F ↥(Y ⊓ X) = 0
  have hsub : S_F ∪ S_disj ⊆ S_all := by
    intro X hX
    rcases Finset.mem_union.mp hX with hXF | hXd
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hXF).2.2⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hXd).2.1⟩
  have hdisj : Disjoint S_F S_disj := by
    rw [Finset.disjoint_left]
    intro X hXF hXd
    have hXslice : X ∈ dimSlice ℱ t := (Finset.mem_filter.mp hXF).2
    have hinf0 : Module.finrank F ↥(Y ⊓ X) = 0 := (Finset.mem_filter.mp hXd).2.2
    have hpos : (t + M - d + 1) / 2 ≤ Module.finrank F ↥(X ⊓ Y) := hcross X hXslice Y hYslice
    rw [inf_comm, hinf0] at hpos
    omega
  have hcard_le : S_F.card + S_disj.card ≤ S_all.card := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_card hsub
  have hcard_F : Nat.card (dimSlice ℱ t) = S_F.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hcard_all : S_all.card = qBinom (Nat.card F) (Module.finrank F V) t := by
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card,
      Submodule.natCard_finrank_eq (F := F) (V := V) t]
  have hcard_disj : S_disj.card =
      Nat.card F ^ (M * t) * qBinom (Nat.card F) (Module.finrank F V - M) t := by
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card,
      natCard_finrank_eq_and_finrank_inf_eq_paper hYdim (Nat.zero_le t)]
    simp
  omega

/-- Middle-slice upper bound for `t = 2`: if `subspaceDiam ℱ ≤ d`, `M ∈ dimSupp ℱ`, `d < 2 + M`,
and `M + 2 < Module.finrank F V`, then
`Nat.card (dimSlice ℱ 2) ≤ (11 / 32) * qBinom (Nat.card F) (Module.finrank F V) 2`. -/
theorem natCard_dimSlice_le_eleven_div_thirtytwo_qBinom {ℱ : Set (Submodule F V)} {d M : ℕ}
    (hdiam : subspaceDiam ℱ ≤ d) (hM : M ∈ dimSupp ℱ) (hdM : d < 2 + M)
    (hMn : M + 2 < Module.finrank F V) :
    (Nat.card (dimSlice ℱ 2) : ℝ) ≤
      (11 / 32 : ℝ) * (qBinom (Nat.card F) (Module.finrank F V) 2 : ℝ) := by
  set n := Module.finrank F V
  set q := Nat.card F
  have hq : 2 ≤ q := two_le_natCard_field (F := F)
  have hadd := natCard_dimSlice_add_disjoint_le_qBinom hdiam hM hdM
  have hadd_real : (Nat.card (dimSlice ℱ 2) : ℝ) +
      (q : ℝ) ^ (M * 2) * (qBinom q (n - M) 2 : ℝ) ≤ (qBinom q n 2 : ℝ) := by
    rw [← qBinom_nat_cast_real, ← qBinom_nat_cast_real]
    exact_mod_cast hadd
  have hden_pos : (0 : ℝ) < (qBinom q n 2 : ℝ) := by
    rw [← qBinom_nat_cast_real]
    exact Nat.cast_pos.mpr (Nat.qBinom_pos q (by omega))
  have hratio := pow_mul_qBinom_sub_div_qBinom_ge_two hq hMn
  have hmul : (21 / 32 : ℝ) * (qBinom q n 2 : ℝ) ≤
      (q : ℝ) ^ (M * 2) * (qBinom q (n - M) 2 : ℝ) :=
    (le_div_iff₀ hden_pos).mp hratio
  linarith

/-- Middle-slice upper bound for `t ≥ 2`: if `2 ≤ t`, `subspaceDiam ℱ ≤ d`, `M ∈ dimSupp ℱ`,
`d < t + M`, and `M + t < Module.finrank F V`, then
`Nat.card (dimSlice ℱ t) ≤ (1 / 2) * qBinom (Nat.card F) (Module.finrank F V) t`. -/
theorem natCard_dimSlice_le_half_qBinom {ℱ : Set (Submodule F V)} {d t M : ℕ}
    (ht : 2 ≤ t) (hdiam : subspaceDiam ℱ ≤ d) (hM : M ∈ dimSupp ℱ) (hdM : d < t + M)
    (hMn : M + t < Module.finrank F V) :
    (Nat.card (dimSlice ℱ t) : ℝ) ≤
      (1 / 2 : ℝ) * (qBinom (Nat.card F) (Module.finrank F V) t : ℝ) := by
  set n := Module.finrank F V
  set q := Nat.card F
  have hq : 2 ≤ q := two_le_natCard_field (F := F)
  have hden_pos : (0 : ℝ) < (qBinom q n t : ℝ) := by
    rw [← qBinom_nat_cast_real]
    exact Nat.cast_pos.mpr (Nat.qBinom_pos q (by omega))
  rcases eq_or_lt_of_le ht with rfl | ht3
  · have h2 := natCard_dimSlice_le_eleven_div_thirtytwo_qBinom hdiam hM hdM hMn
    linarith
  · have hadd := natCard_dimSlice_add_disjoint_le_qBinom hdiam hM hdM
    have hadd_real : (Nat.card (dimSlice ℱ t) : ℝ) +
        (q : ℝ) ^ (M * t) * (qBinom q (n - M) t : ℝ) ≤ (qBinom q n t : ℝ) := by
      rw [← qBinom_nat_cast_real, ← qBinom_nat_cast_real]
      exact_mod_cast hadd
    have hratio := pow_mul_qBinom_sub_div_qBinom_ge_three hq ht3 hMn
    have hmul : (1 / 2 : ℝ) * (qBinom q n t : ℝ) ≤
        (q : ℝ) ^ (M * t) * (qBinom q (n - M) t : ℝ) :=
      (le_div_iff₀ hden_pos).mp hratio
    linarith

end MiddleSliceBounds

/-! ### 3. Main `d ≥ 4, n > 2d` isodiametric theorems -/

section LargeDiamTheorems

private lemma natCard_eq_sum_Icc_of_dimSupp_subset {ℱ : Set (Submodule F V)} {a b : ℕ}
    (hsupp : dimSupp ℱ ⊆ Set.Icc a b) (hb : b ≤ Module.finrank F V) :
    Nat.card ℱ = ∑ k ∈ Finset.Icc a b, Nat.card (dimSlice ℱ k) := by
  rw [natCard_eq_sum_dimSlice]
  symm
  refine Finset.sum_subset ?_ ?_
  · intro k hk
    rw [Finset.mem_Icc] at hk
    rw [Finset.mem_range]
    omega
  · intro k _ hk_not
    have hnot : k ∉ dimSupp ℱ := fun hmem ↦ hk_not (Finset.mem_Icc.mpr (hsupp hmem))
    have hemp : dimSlice ℱ k = ∅ := Set.not_nonempty_iff_eq_empty.mp hnot
    simp [hemp]

private lemma natCard_eq_sum_range_of_dimSupp_subset_Iic {ℱ : Set (Submodule F V)} {c : ℕ}
    (hsupp : dimSupp ℱ ⊆ Set.Iic c) (hc : c ≤ Module.finrank F V) :
    Nat.card ℱ = ∑ k ∈ Finset.range (c + 1), Nat.card (dimSlice ℱ k) := by
  rw [natCard_eq_sum_dimSlice]
  symm
  refine Finset.sum_subset ?_ ?_
  · intro k hk
    rw [Finset.mem_range] at hk ⊢
    omega
  · intro k _ hk_not
    have hnot : k ∉ dimSupp ℱ := fun hmem ↦ by
      have hkc : k ≤ c := hsupp hmem
      exact hk_not (Finset.mem_range.mpr (by omega))
    have hemp : dimSlice ℱ k = ∅ := Set.not_nonempty_iff_eq_empty.mp hnot
    simp [hemp]

private lemma card_le_ball_of_high_shift {ℱ : Set (Submodule F V)} {d m : ℕ}
    (hd : 4 ≤ d) (hn : 2 * d < Module.finrank F V) (hdiam : subspaceDiam ℱ ≤ d)
    (hm : 2 * m ≤ Module.finrank F V - d) (hsupp : dimSupp ℱ ⊆ Set.Icc m (m + d))
    (hm_hi : d / 2 + 1 ≤ m) :
    Nat.card ℱ ≤ ∑ i ∈ Finset.range (d / 2 + 1),
      qBinom (Nat.card F) (Module.finrank F V) i := by
  set n := Module.finrank F V
  set q := Nat.card F
  set t := d / 2
  have hq : 2 ≤ q := two_le_natCard_field (F := F)
  have ht2 : 2 ≤ t := by omega
  have htn : t ≤ n := by omega
  have hmd_le : m + d ≤ n := by omega
  have hqt_pos : (0 : ℝ) < (qBinom q n t : ℝ) := by
    rw [← qBinom_nat_cast_real]
    exact Nat.cast_pos.mpr (Nat.qBinom_pos q htn)
  have hcard : Nat.card ℱ = ∑ k ∈ Finset.Icc m (m + d), Nat.card (dimSlice ℱ k) :=
    natCard_eq_sum_Icc_of_dimSupp_subset hsupp hmd_le
  have htail := sum_natCard_dimSlice_tail_lt (F := F) (V := V) (ℱ := ℱ)
    hd hn hdiam hm hm_hi le_rfl
  have hqt_ge4 : (4 : ℝ) ≤ (q : ℝ) ^ t := by
    have hnat : 4 ≤ q ^ t := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ q ^ 2 := Nat.pow_le_pow_left hq 2
        _ ≤ q ^ t := Nat.pow_le_pow_right (by omega) ht2
    exact_mod_cast hnat
  have hfrac_le : (2 : ℝ) / ((q : ℝ) ^ t - 1) ≤ 1 := by
    rw [div_le_one (by linarith)]
    linarith
  have hcard_lt : (Nat.card ℱ : ℝ) < (qBinom q n t : ℝ) := by
    have hcast : (Nat.card ℱ : ℝ) =
        ∑ k ∈ Finset.Icc m (m + d), (Nat.card (dimSlice ℱ k) : ℝ) := by
      rw [hcard, Nat.cast_sum]
    rw [hcast]
    calc ∑ k ∈ Finset.Icc m (m + d), (Nat.card (dimSlice ℱ k) : ℝ)
        < (2 / ((q : ℝ) ^ t - 1)) * (qBinom q n t : ℝ) := htail
      _ ≤ 1 * (qBinom q n t : ℝ) := by nlinarith
      _ = (qBinom q n t : ℝ) := one_mul _
  have hcard_nat : Nat.card ℱ ≤ qBinom q n t := by
    have hlt_nat : Nat.card ℱ < qBinom q n t := by
      rw [← qBinom_nat_cast_real] at hcard_lt
      exact_mod_cast hcard_lt
    exact hlt_nat.le
  exact hcard_nat.trans (Finset.single_le_sum (f := fun i ↦ qBinom q n i)
    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (by omega)))

private lemma card_le_ball_of_exists_high_dim {ℱ : Set (Submodule F V)} {d m M : ℕ}
    (hd : 4 ≤ d) (hn : 2 * d < Module.finrank F V) (hdiam : subspaceDiam ℱ ≤ d)
    (hm : 2 * m ≤ Module.finrank F V - d) (hsupp : dimSupp ℱ ⊆ Set.Icc m (m + d))
    (hM : M ∈ dimSupp ℱ) (hdM : d < d / 2 + M) :
    Nat.card ℱ ≤ ∑ i ∈ Finset.range (d / 2 + 1),
      qBinom (Nat.card F) (Module.finrank F V) i := by
  set n := Module.finrank F V
  set q := Nat.card F
  set t := d / 2
  rcases le_or_gt (t + 1) m with hm_hi | hm_lo
  · exact card_le_ball_of_high_shift hd hn hdiam hm hsupp hm_hi
  · have hq : 2 ≤ q := two_le_natCard_field (F := F)
    have ht2 : 2 ≤ t := by omega
    have htn : t ≤ n := by omega
    have hmd_le : m + d ≤ n := by omega
    have hmt : m ≤ t := by omega
    have hM_le : M ≤ m + d := (hsupp hM).2
    have hMn : M + t < n := by omega
    have hqt_pos : (0 : ℝ) < (qBinom q n t : ℝ) := by
      rw [← qBinom_nat_cast_real]
      exact Nat.cast_pos.mpr (Nat.qBinom_pos q htn)
    have hsupp_Iic : dimSupp ℱ ⊆ Set.Iic (m + d) := fun i hi ↦ (hsupp hi).2
    have hsplit :
        Nat.card ℱ =
          (∑ i ∈ Finset.range t, Nat.card (dimSlice ℱ i)) +
            Nat.card (dimSlice ℱ t) +
            ∑ k ∈ Finset.Icc (t + 1) (m + d), Nat.card (dimSlice ℱ k) := by
      rw [natCard_eq_sum_range_of_dimSupp_subset_Iic hsupp_Iic hmd_le]
      have hr : Finset.range (m + d + 1) =
          Finset.range (t + 1) ∪ Finset.Icc (t + 1) (m + d) := by
        ext k
        simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]
        omega
      have hdisj : Disjoint (Finset.range (t + 1)) (Finset.Icc (t + 1) (m + d)) := by
        rw [Finset.disjoint_left]
        intro k hk1 hk2
        rw [Finset.mem_range] at hk1
        rw [Finset.mem_Icc] at hk2
        omega
      rw [hr, Finset.sum_union hdisj, Finset.sum_range_succ]
    have hlow : ∑ i ∈ Finset.range t, Nat.card (dimSlice ℱ i) ≤
        ∑ i ∈ Finset.range t, qBinom q n i :=
      Finset.sum_le_sum fun i _ ↦ natCard_dimSlice_le_qBinom ℱ i
    have hmid_tail :
        (Nat.card (dimSlice ℱ t) : ℝ) +
            ∑ k ∈ Finset.Icc (t + 1) (m + d), (Nat.card (dimSlice ℱ k) : ℝ) <
          (qBinom q n t : ℝ) := by
      by_cases hq2t2 : q = 2 ∧ t = 2
      · obtain ⟨hq2, ht2_eq⟩ := hq2t2
        have hmid := natCard_dimSlice_le_eleven_div_thirtytwo_qBinom hdiam hM
          (by omega) (by omega)
        have htail := sum_natCard_dimSlice_tail_le_of_card_two_div_two
          (F := F) (V := V) (ℱ := ℱ) hq2 ht2_eq hn hdiam hm (by omega) le_rfl
        have hpos2 : (0 : ℝ) < (qBinom q n 2 : ℝ) := ht2_eq ▸ hqt_pos
        rw [ht2_eq, show (2 + 1 : ℕ) = 3 from rfl]
        change (Nat.card (dimSlice ℱ 2) : ℝ) +
            ∑ k ∈ Finset.Icc 3 (m + d), (Nat.card (dimSlice ℱ k) : ℝ) <
          (qBinom q n 2 : ℝ)
        linarith
      · have hqt_ge8 : (8 : ℝ) ≤ (q : ℝ) ^ t := by
          have hnat : 8 ≤ q ^ t := by
            by_cases hq3 : 3 ≤ q
            · calc 8 ≤ 3 ^ 2 := by norm_num
                _ ≤ q ^ 2 := Nat.pow_le_pow_left hq3 2
                _ ≤ q ^ t := Nat.pow_le_pow_right (by omega) ht2
            · have ht3 : 3 ≤ t := by omega
              calc 8 = 2 ^ 3 := by norm_num
                _ ≤ q ^ 3 := Nat.pow_le_pow_left hq 3
                _ ≤ q ^ t := Nat.pow_le_pow_right (by omega) ht3
          exact_mod_cast hnat
        have hmid := natCard_dimSlice_le_half_qBinom ht2 hdiam hM hdM hMn
        have htail := sum_natCard_dimSlice_tail_lt (F := F) (V := V) (ℱ := ℱ)
          hd hn hdiam hm le_rfl le_rfl
        have hfrac : (2 : ℝ) / ((q : ℝ) ^ t - 1) ≤ 2 / 7 := by
          rw [div_le_div_iff₀ (by linarith) (by norm_num)]
          linarith
        have htail_le :
            (2 / ((q : ℝ) ^ t - 1)) * (qBinom q n t : ℝ) ≤
              (2 / 7 : ℝ) * (qBinom q n t : ℝ) := by
          nlinarith
        linarith
    have hmid_tail_nat :
        Nat.card (dimSlice ℱ t) + ∑ k ∈ Finset.Icc (t + 1) (m + d), Nat.card (dimSlice ℱ k) ≤
          qBinom q n t := by
      have hlt_nat :
          Nat.card (dimSlice ℱ t) +
              ∑ k ∈ Finset.Icc (t + 1) (m + d), Nat.card (dimSlice ℱ k) <
            qBinom q n t := by
        rw [← qBinom_nat_cast_real] at hmid_tail
        exact_mod_cast hmid_tail
      exact hlt_nat.le
    rw [hsplit, Finset.sum_range_succ]
    omega

private lemma card_le_of_finrank_gt_two_mul_ge_four_even_of_supp_subset
    {t m : ℕ} (ht : 2 ≤ t) (hn : 4 * t < Module.finrank F V) {ℱ : Set (Submodule F V)}
    (hdiam : subspaceDiam ℱ ≤ 2 * t) (hm : 2 * m ≤ Module.finrank F V - 2 * t)
    (hsupp : dimSupp ℱ ⊆ Set.Icc m (m + 2 * t)) :
    Nat.card ℱ ≤ ∑ i ∈ Finset.range (t + 1), qBinom (Nat.card F) (Module.finrank F V) i := by
  by_cases hM : ∃ M ∈ dimSupp ℱ, t < M
  · obtain ⟨M, hM_mem, hMt⟩ := hM
    have h := card_le_ball_of_exists_high_dim
      (d := 2 * t) (by omega) (by omega) hdiam hm hsupp hM_mem (by omega)
    simpa [show 2 * t / 2 = t by omega] using h
  · push Not at hM
    have hsupp_Iic : dimSupp ℱ ⊆ Set.Iic t := fun i hi ↦ hM i hi
    rw [natCard_eq_sum_range_of_dimSupp_subset_Iic hsupp_Iic (by omega)]
    exact Finset.sum_le_sum fun i _ ↦ natCard_dimSlice_le_qBinom ℱ i

private lemma card_le_of_finrank_gt_two_mul_ge_four_odd_of_supp_subset
    {t m : ℕ} (ht : 2 ≤ t) (hn : 4 * t + 2 < Module.finrank F V) {ℱ : Set (Submodule F V)}
    (hdiam : subspaceDiam ℱ ≤ 2 * t + 1) (hm : 2 * m ≤ Module.finrank F V - (2 * t + 1))
    (hsupp : dimSupp ℱ ⊆ Set.Icc m (m + (2 * t + 1))) :
    Nat.card ℱ ≤
      (∑ i ∈ Finset.range (t + 1), qBinom (Nat.card F) (Module.finrank F V) i) +
        qBinom (Nat.card F) (Module.finrank F V - 1) t := by
  by_cases hM : ∃ M ∈ dimSupp ℱ, t + 1 < M
  · obtain ⟨M, hM_mem, hMt⟩ := hM
    have h := card_le_ball_of_exists_high_dim
      (d := 2 * t + 1) (by omega) (by omega) hdiam hm hsupp hM_mem (by omega)
    rw [show (2 * t + 1) / 2 = t by omega] at h
    exact h.trans (Nat.le_add_right _ _)
  · push Not at hM
    have hsupp_Iic : dimSupp ℱ ⊆ Set.Iic (t + 1) := fun i hi ↦ hM i hi
    rw [natCard_eq_sum_range_of_dimSupp_subset_Iic hsupp_Iic (by omega), Finset.sum_range_succ]
    have hball : ∑ i ∈ Finset.range (t + 1), Nat.card (dimSlice ℱ i) ≤
        ∑ i ∈ Finset.range (t + 1), qBinom (Nat.card F) (Module.finrank F V) i :=
      Finset.sum_le_sum fun i _ ↦ natCard_dimSlice_le_qBinom ℱ i
    have htop :
        Nat.card (dimSlice ℱ (t + 1)) ≤ qBinom (Nat.card F) (Module.finrank F V - 1) t := by
      have hInt : IsSIntersecting 1 (dimSlice ℱ (t + 1)) := by
        have h := isSIntersecting_dimSlice_of_subspaceDiam_le (k := t + 1) hdiam
        rwa [show t + 1 - (2 * t + 1) / 2 = 1 by omega] at h
      have hbound := ekr_vector_spaces (ℱ := dimSlice ℱ (t + 1)) (k := t + 1) (s := 1)
        (by omega) (fun _ hA ↦ hA.2) hInt
      have hmax :
          max (qBinom (Nat.card F) (Module.finrank F V - 1) (t + 1 - 1))
            (qBinom (Nat.card F) (2 * (t + 1) - 1) (t + 1 - 1)) =
          qBinom (Nat.card F) (Module.finrank F V - 1) t := by
        rw [show t + 1 - 1 = t by omega]
        exact max_eq_left (qBinom_mono_left (Nat.card F) (by omega))
      rwa [hmax] at hbound
    exact Nat.add_le_add hball htop

/-- Isodiametric inequality for vector spaces in the large even-diameter regime ($d = 2t$,
$t \ge 2$, $n > 2d$): if `2 ≤ t`, `4 * t < Module.finrank F V`, and `subspaceDiam ℱ ≤ 2 * t`,
then `Nat.card ℱ ≤ ∑ i ∈ Finset.range (t + 1), qBinom (Nat.card F) (Module.finrank F V) i`. -/
theorem card_le_of_finrank_gt_two_mul_ge_four_even {t : ℕ} (ht : 2 ≤ t)
    (hn : 4 * t < Module.finrank F V) {ℱ : Set (Submodule F V)}
    (hdiam : subspaceDiam ℱ ≤ 2 * t) :
    Nat.card ℱ ≤ ∑ i ∈ Finset.range (t + 1), qBinom (Nat.card F) (Module.finrank F V) i := by
  obtain ⟨m, hm, hsupp | hsupp_dual⟩ := exists_dual_supp_subset_Icc hdiam (by omega)
  · exact card_le_of_finrank_gt_two_mul_ge_four_even_of_supp_subset ht hn hdiam hm hsupp
  · have hfinrank : Module.finrank F (Module.Dual F V) = Module.finrank F V :=
      Subspace.dual_finrank_eq
    have hcard : Nat.card (dualAnnihilator '' ℱ) = Nat.card ℱ :=
      Nat.card_image_of_injective dualAnnihilator_injective ℱ
    have hdiam' : subspaceDiam (dualAnnihilator '' ℱ) ≤ 2 * t := by
      rwa [subspaceDiam_dualAnnihilator_image]
    have hbound := card_le_of_finrank_gt_two_mul_ge_four_even_of_supp_subset
      (F := F) (V := Module.Dual F V) ht (by omega) hdiam' (by omega) hsupp_dual
    rwa [hcard, hfinrank] at hbound

/-- Isodiametric inequality for vector spaces in the large odd-diameter regime ($d = 2t + 1$,
$t \ge 2$, $n > 2d$): if `2 ≤ t`, `4 * t + 2 < Module.finrank F V`, and
`subspaceDiam ℱ ≤ 2 * t + 1`, then
`Nat.card ℱ ≤ (∑ i ∈ Finset.range (t + 1), qBinom (Nat.card F) (Module.finrank F V) i) +
qBinom (Nat.card F) (Module.finrank F V - 1) t`. -/
theorem card_le_of_finrank_gt_two_mul_ge_four_odd {t : ℕ} (ht : 2 ≤ t)
    (hn : 4 * t + 2 < Module.finrank F V) {ℱ : Set (Submodule F V)}
    (hdiam : subspaceDiam ℱ ≤ 2 * t + 1) :
    Nat.card ℱ ≤
      (∑ i ∈ Finset.range (t + 1), qBinom (Nat.card F) (Module.finrank F V) i) +
        qBinom (Nat.card F) (Module.finrank F V - 1) t := by
  obtain ⟨m, hm, hsupp | hsupp_dual⟩ := exists_dual_supp_subset_Icc hdiam (by omega)
  · exact card_le_of_finrank_gt_two_mul_ge_four_odd_of_supp_subset ht hn hdiam hm hsupp
  · have hfinrank : Module.finrank F (Module.Dual F V) = Module.finrank F V :=
      Subspace.dual_finrank_eq
    have hcard : Nat.card (dualAnnihilator '' ℱ) = Nat.card ℱ :=
      Nat.card_image_of_injective dualAnnihilator_injective ℱ
    have hdiam' : subspaceDiam (dualAnnihilator '' ℱ) ≤ 2 * t + 1 := by
      rwa [subspaceDiam_dualAnnihilator_image]
    have hbound := card_le_of_finrank_gt_two_mul_ge_four_odd_of_supp_subset
      (F := F) (V := Module.Dual F V) ht (by omega) hdiam' (by omega) hsupp_dual
    rwa [hcard, hfinrank] at hbound

end LargeDiamTheorems

end Submodule

end Papers.arxiv_2503_19239
