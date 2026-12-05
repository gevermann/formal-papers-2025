module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mengya He, Yaping Mao, "On the set-coloring
   Ramsey numbers of graphs", arXiv:2505.20652 (v1), https://arxiv.org/abs/2505.20652v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Combinatorics.LovaszLocalLemma
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Papers.arxiv_2505_20652.Defs

import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Probability.Independence.InfinitePi

/-!
# Probabilistic and Lovász Local Lemma Lower Bounds for Set-Coloring Ramsey Numbers

This module formalizes under standard Lean axioms the probabilistic and Lovász Local Lemma lower
bounds for set-coloring Ramsey numbers from Sections 1 and 3 of Mengya He and Yaping Mao,
*On the set-coloring Ramsey numbers of graphs* (`arXiv:2505.20652v1`):

1. **Clique set-coloring Ramsey lower bound**: the first-moment bound
   $\lfloor \frac{k}{e} r^{-1/k} (r / s)^{(k - 1) / 2} \rfloor < \mathrm{R}_{r, s}(k)$ for
   $1 \le s < r$ and $k \ge 3$ in both `ℕ`-floor and `ℤ`-floor forms.
2. **Undirected dependency graphs and the Lovász Local Lemma**: `IsDependencyGraph`, its exact
   bridge to `ProbabilityTheory.IsEventDependencyDigraph`, the asymmetric Lovász Local Lemma
   `lovasz_local_lemma`, and its logarithmic corollary `lovasz_local_lemma_log`.
3. **Diagonal set-coloring Ramsey lower bound via the Local Lemma**: a concrete counterexample
   `exists_counterexample_lll_unconditional_bound` on $K_{14}$ demonstrating the necessity of the
   proof's large-$N$ threshold, the finite Local Lemma bound `lt_diagSetRamseyNumber_of_lll` using
   biased product measures on `(r, s)`-colorings, the asymptotic threshold lemma
   `exists_threshold_lll`, the explicit threshold bound `diagSetRamseyNumber_ge_of_lll_threshold`,
   and a joint non-vacuity witness `exists_witness_lll_threshold` on $K_{200}$.
4. **General multicolor set-coloring Ramsey lower bound**: the uniform-coloring union bound
   `le_setRamseyNumber_general_lower_bound` for $\mathrm{R}_{r, s}(G_1, \ldots, G_r)$.

## Main declarations

- `Papers.arxiv_2505_20652.floor_lt_cliqueSetRamseyNumber`,
  `Papers.arxiv_2505_20652.intFloor_lt_cliqueSetRamseyNumber`: clique Ramsey lower bound.
- `Papers.arxiv_2505_20652.IsDependencyGraph`,
  `Papers.arxiv_2505_20652.isDependencyGraph_iff_isEventDependencyDigraph`,
  `Papers.arxiv_2505_20652.lovasz_local_lemma`,
  `Papers.arxiv_2505_20652.lovasz_local_lemma_log`: undirected dependency graphs and the Lovász
  Local Lemma.
- `Papers.arxiv_2505_20652.exists_counterexample_lll_unconditional_bound`,
  `Papers.arxiv_2505_20652.lt_diagSetRamseyNumber_of_lll`,
  `Papers.arxiv_2505_20652.exists_threshold_lll`,
  `Papers.arxiv_2505_20652.diagSetRamseyNumber_ge_of_lll_threshold`,
  `Papers.arxiv_2505_20652.exists_witness_lll_threshold`: diagonal Local Lemma Ramsey bounds,
  threshold counterexample, and joint witness.
- `Papers.arxiv_2505_20652.le_setRamseyNumber_general_lower_bound`: multicolor lower bound.

## Source correspondence

Source file: `main.tex` (`arXiv:2505.20652v1`):
- Section 1, Theorem (`\cite{Le22}`, lines 118–123): `floor_lt_cliqueSetRamseyNumber`,
  `intFloor_lt_cliqueSetRamseyNumber`.
- Section 3, Lovász Local Lemma and Corollary (lines 512–535): `IsDependencyGraph`,
  `isDependencyGraph_def`, `isDependencyGraph_iff`,
  `isDependencyGraph_iff_isEventDependencyDigraph`, `lovasz_local_lemma`, `lovasz_local_lemma_log`.
- Section 3, Theorem 3.5 (`\label{L1}`, lines 541–613):
  `exists_counterexample_lll_unconditional_bound`, `lt_diagSetRamseyNumber_of_lll`,
  `exists_threshold_lll`, `diagSetRamseyNumber_ge_of_lll_threshold`, `exists_witness_lll_threshold`.
- Section 3, Theorem 3.6 (`\label{L2}`, lines 615–658): `le_setRamseyNumber_general_lower_bound`.

## Formalization Notes

In `main.tex` (`arXiv:2505.20652v1`), the proof of `\label{L1}`
(line 602) invokes a sufficiently large threshold $N > N_1$ to deduce $(N e n)^n \le N^{3 n}$ and
$s N^{c_3 - c_1 c_2 + 3 n} < c_3 \ln N$, whereas this threshold condition is omitted from the
theorem statement (lines 541–547). For any fixed graph $G$, letting $c_2$ approach $m - 1$ from
below while maintaining $c_3 - c_1 c_2 + 3 n < 0$ makes the right-hand side arbitrarily large;
`exists_counterexample_lll_unconditional_bound` exhibits an explicit choice on $G = K_{14}$
(`r = 2`, `s = 1`). The finite Local Lemma step (`lt_diagSetRamseyNumber_of_lll`), asymptotic
threshold lemma (`exists_threshold_lll`), explicit threshold bound
(`diagSetRamseyNumber_ge_of_lll_threshold`), and joint witness on $K_{200}$
(`exists_witness_lll_threshold`) formalize the intended bound with its threshold made explicit.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal SimpleGraph

namespace Papers.arxiv_2505_20652

/-! ### Private Combinatorial, Analytic, and Product-Measure Infrastructure -/

private lemma cast_choose_two_eq (n : ℕ) :
    (n.choose 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
  rcases n with _ | n; · simp
  rw [Nat.choose_two_right, Nat.add_sub_cancel]
  obtain ⟨k, hk⟩ := Nat.even_mul_pred_self (n + 1)
  rw [Nat.add_sub_cancel] at hk
  have hk' : (n + 1) * n = 2 * k := by rw [hk, ← two_mul]
  rw [hk', Nat.mul_div_cancel_left k two_pos]
  have hreal : ((n + 1 : ℕ) : ℝ) * (n : ℝ) = 2 * (k : ℝ) := by exact_mod_cast hk'
  push_cast at hreal ⊢; linarith
private lemma choose_two_sub_one_add {a : ℕ} (ha : 2 ≤ a) :
    (a - 1).choose 2 + (a - 1) = a.choose 2 := by
  rcases a with _ | _ | k; · omega
  · omega
  · simpa [Nat.choose_succ_succ, add_comm] using (Nat.choose_succ_succ (k + 1) 1).symm
private lemma cast_choose_mul_factorial_le_pow (A B : ℕ) :
    (A.choose B : ℝ) * (B.factorial : ℝ) ≤ (A : ℝ) ^ B := by
  have hnat : A.choose B * B.factorial ≤ A ^ B := by
    rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]; exact Nat.descFactorial_le_pow A B
  exact_mod_cast hnat
private lemma pow_div_factorial_le_exp (B : ℕ) :
    (B : ℝ) ^ B / (B.factorial : ℝ) ≤ Real.exp (B : ℝ) :=
  (Finset.single_le_sum (f := fun i : ℕ ↦ (B : ℝ) ^ i / (i.factorial : ℝ)) (fun _ _ ↦ by positivity)
    (Finset.mem_range.mpr (Nat.lt_succ_self B))).trans
    (Real.sum_le_exp_of_nonneg (Nat.cast_nonneg B) (B + 1))
private lemma pow_div_factorial_lt_exp {k : ℕ} (hk : 1 ≤ k) :
    (k : ℝ) ^ k / (k.factorial : ℝ) < Real.exp (k : ℝ) := by
  have hsum := Real.sum_le_exp_of_nonneg (Nat.cast_pos.mpr hk).le (k + 2)
  have hsub : ({k, k + 1} : Finset ℕ) ⊆ Finset.range (k + 2) := fun x hx ↦ by
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact Finset.mem_range.mpr (by omega)
    · rw [Finset.mem_singleton.mp hx']; exact Finset.mem_range.mpr (by omega)
  have hpair_le : ∑ i ∈ ({k, k + 1} : Finset ℕ), (k : ℝ) ^ i / (i.factorial : ℝ) ≤
      ∑ i ∈ Finset.range (k + 2), (k : ℝ) ^ i / (i.factorial : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
  rw [Finset.sum_pair (by omega : k ≠ k + 1)] at hpair_le
  have : 0 < (k : ℝ) ^ (k + 1) / ((k + 1).factorial : ℝ) := by positivity
  linarith
private lemma cast_choose_le_mul_exp_div_pow (A B : ℕ) (hB : 1 ≤ B) :
    (A.choose B : ℝ) ≤ ((A : ℝ) * Real.exp 1 / (B : ℝ)) ^ B := by
  have hB_pos : (0 : ℝ) < B := Nat.cast_pos.mpr hB
  have hfac_pos : (0 : ℝ) < B.factorial := Nat.cast_pos.mpr (Nat.factorial_pos B)
  have h1 := pow_div_factorial_le_exp B
  rw [← Real.exp_one_rpow, Real.rpow_natCast] at h1
  have h2 : ((B : ℝ) / Real.exp 1) ^ B ≤ (B.factorial : ℝ) := by
    rw [div_pow, div_le_iff₀ (by positivity)]; rwa [div_le_iff₀ hfac_pos, mul_comm] at h1
  have h3 : (A.choose B : ℝ) * ((B : ℝ) / Real.exp 1) ^ B ≤ (A : ℝ) ^ B :=
    (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)).trans (cast_choose_mul_factorial_le_pow A B)
  rw [← le_div_iff₀ (by positivity), ← div_pow] at h3
  rwa [show (A : ℝ) / ((B : ℝ) / Real.exp 1) = (A : ℝ) * Real.exp 1 / (B : ℝ) by field_simp] at h3
private lemma choose_le_pow (A B : ℕ) : A.choose B ≤ A ^ B := by
  have h1 := Nat.mul_le_mul_left (A.choose B) (Nat.factorial_pos B)
  have h2 : A.choose B * B.factorial ≤ A ^ B := by
    rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]; exact Nat.descFactorial_le_pow A B
  omega
private lemma exp_one_lt_three : Real.exp 1 < 3 := by
  have h1 : (5 / 6 : ℝ) ≤ Real.exp (-(1 / 6 : ℝ)) := by
    linarith [Real.add_one_le_exp (-(1 / 6 : ℝ))]
  have h2 : (15625 / 46656 : ℝ) ≤ (Real.exp (-(1 / 6 : ℝ))) ^ 6 :=
    (by norm_num : (15625 / 46656 : ℝ) = (5 / 6 : ℝ) ^ 6).trans_le
      (pow_le_pow_left₀ (by norm_num) h1 6)
  rw [← Real.exp_nat_mul, show (6 : ℕ) * -(1 / 6 : ℝ) = -1 by norm_num, Real.exp_neg] at h2
  have hm := mul_le_mul_of_nonneg_right h2 (Real.exp_pos 1).le
  rw [inv_mul_cancel₀ (Real.exp_pos 1).ne'] at hm
  have h3 : Real.exp 1 ≤ 46656 / 15625 := by
    have hmul := mul_le_mul_of_nonneg_left hm (by norm_num : (0 : ℝ) ≤ 46656 / 15625)
    rwa [← mul_assoc, show (46656 / 15625 : ℝ) * (15625 / 46656) = 1 by norm_num,
      one_mul, mul_one] at hmul
  have h4 : (46656 / 15625 : ℝ) < 3 := by norm_num
  exact h3.trans_lt h4
private local instance instMeasurableSpaceColorPalette (r s : ℕ) :
    MeasurableSpace (ColorPalette r s) := ⊤
private local instance instDiscreteMeasurableSpaceColorPalette (r s : ℕ) :
    DiscreteMeasurableSpace (ColorPalette r s) := ⟨fun _ ↦ trivial⟩
private abbrev EdgeColorFn (N r s : ℕ) : Type :=
  (⊤ : SimpleGraph (Fin N)).edgeSet → ColorPalette r s
private def lastColor {r : ℕ} (hr : 1 ≤ r) : Fin r := ⟨r - 1, by omega⟩
private lemma card_palette_mem {r s : ℕ} (hs : 1 ≤ s) (i₀ : Fin r) :
    (Finset.univ.filter (fun C : ColorPalette r s ↦ i₀ ∈ C.1)).card = (r - 1).choose (s - 1) := by
  rw [← Fintype.card_coe]
  let P := (Finset.univ.erase i₀).powersetCard (s - 1)
  have hcardP : Fintype.card P = (r - 1).choose (s - 1) := by
    rw [Fintype.card_coe, Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ i₀),
      Finset.card_univ, Fintype.card_fin]
  rw [← hcardP]
  refine Fintype.card_congr
    { toFun := fun C ↦ ⟨C.1.1.erase i₀, Finset.mem_powersetCard.mpr ⟨fun x hx ↦
        Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx).1, Finset.mem_univ x⟩, by
          rw [Finset.card_erase_of_mem (Finset.mem_filter.mp C.2).2, C.1.2]⟩⟩
      invFun := fun T ↦
        have hT := Finset.mem_powersetCard.mp T.2
        have hi₀ : i₀ ∉ T.1 := fun hm ↦ (Finset.mem_erase.mp (hT.1 hm)).1 rfl
        ⟨⟨insert i₀ T.1, by rw [Finset.card_insert_of_notMem hi₀, hT.2]; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self i₀ T.1⟩⟩
      left_inv := fun C ↦ Subtype.ext (ColorPalette.ext
        (Finset.insert_erase (Finset.mem_filter.mp C.2).2))
      right_inv := fun T ↦ Subtype.ext (Finset.erase_insert
        (fun hm ↦ (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp T.2).1 hm)).1 rfl)) }
private lemma card_palette_notMem {r s : ℕ} (i₀ : Fin r) :
    (Finset.univ.filter (fun C : ColorPalette r s ↦ i₀ ∉ C.1)).card = (r - 1).choose s := by
  rw [← Fintype.card_coe]
  let P := (Finset.univ.erase i₀).powersetCard s
  have hcardP : Fintype.card P = (r - 1).choose s := by
    rw [Fintype.card_coe, Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ i₀),
      Finset.card_univ, Fintype.card_fin]
  rw [← hcardP]
  refine Fintype.card_congr
    { toFun := fun C ↦ ⟨C.1.1, Finset.mem_powersetCard.mpr ⟨fun x hx ↦
        Finset.mem_erase.mpr ⟨fun hxi ↦ (Finset.mem_filter.mp C.2).2 (hxi ▸ hx),
          Finset.mem_univ x⟩, C.1.2⟩⟩
      invFun := fun T ↦
        have hT := Finset.mem_powersetCard.mp T.2
        ⟨⟨T.1, hT.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          fun hm ↦ (Finset.mem_erase.mp (hT.1 hm)).1 rfl⟩⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
private noncomputable def paletteWeight (r s : ℕ) (hr : 1 ≤ r) (p : ℝ) (C : ColorPalette r s) : ℝ :=
  if lastColor hr ∈ C.1 then (1 - p) / ((r - 1).choose (s - 1) : ℝ)
  else p / ((r - 1).choose s : ℝ)
private lemma paletteWeight_of_mem {r s : ℕ} (hr : 1 ≤ r) (p : ℝ) {C : ColorPalette r s}
    (h : lastColor hr ∈ C.1) :
    paletteWeight r s hr p C = (1 - p) / ((r - 1).choose (s - 1) : ℝ) := by
  rw [paletteWeight]; split_ifs; rfl
private lemma paletteWeight_of_notMem {r s : ℕ} (hr : 1 ≤ r) (p : ℝ) {C : ColorPalette r s}
    (h : lastColor hr ∉ C.1) :
    paletteWeight r s hr p C = p / ((r - 1).choose s : ℝ) := by
  rw [paletteWeight]; split_ifs; rfl
private lemma paletteWeight_nonneg {r s : ℕ} (hr : 1 ≤ r) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (C : ColorPalette r s) : 0 ≤ paletteWeight r s hr p C := by
  rw [paletteWeight]; split_ifs
  exacts [div_nonneg (sub_nonneg.mpr hp1) (Nat.cast_nonneg _), div_nonneg hp0 (Nat.cast_nonneg _)]
private lemma sum_paletteWeight_mem {r s : ℕ} (hs : 1 ≤ s) (hrs : s < r) (hr : 1 ≤ r) (p : ℝ) :
    ∑ C ∈ Finset.univ.filter (fun C : ColorPalette r s ↦ lastColor hr ∈ C.1),
      paletteWeight r s hr p C = 1 - p := by
  rw [Finset.sum_congr rfl fun C hC ↦ paletteWeight_of_mem hr p (Finset.mem_filter.mp hC).2,
    Finset.sum_const, card_palette_mem hs, nsmul_eq_mul]
  exact mul_div_cancel₀ _ (Nat.cast_pos.mpr (Nat.choose_pos (by omega))).ne'
private lemma sum_paletteWeight_notMem {r s : ℕ} (hrs : s < r) (hr : 1 ≤ r) (p : ℝ) :
    ∑ C ∈ Finset.univ.filter (fun C : ColorPalette r s ↦ lastColor hr ∉ C.1),
      paletteWeight r s hr p C = p := by
  rw [Finset.sum_congr rfl fun C hC ↦ paletteWeight_of_notMem hr p (Finset.mem_filter.mp hC).2,
    Finset.sum_const, card_palette_notMem, nsmul_eq_mul]
  exact mul_div_cancel₀ _ (Nat.cast_pos.mpr (Nat.choose_pos (by omega))).ne'
private lemma sum_paletteWeight {r s : ℕ} (hs : 1 ≤ s) (hrs : s < r) (hr : 1 ≤ r) (p : ℝ) :
    ∑ C : ColorPalette r s, paletteWeight r s hr p C = 1 := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun C : ColorPalette r s ↦
    lastColor hr ∈ C.1), sum_paletteWeight_mem hs hrs hr p, sum_paletteWeight_notMem hrs hr p]
  ring
private lemma finset_sum_measure_apply {α ι : Type*} [MeasurableSpace α] (t : Finset ι)
    (μ : ι → Measure α) (B : Set α) : (∑ i ∈ t, μ i) B = ∑ i ∈ t, μ i B := by
  classical
  induction t using Finset.induction with
  | empty => simp
  | insert a u ha ih => rw [Finset.sum_insert ha, add_apply, ih, Finset.sum_insert ha]
private noncomputable def paletteMeasure (r s : ℕ) (hr : 1 ≤ r) (p : ℝ) :
    Measure (ColorPalette r s) :=
  ∑ C : ColorPalette r s, ENNReal.ofReal (paletteWeight r s hr p C) • Measure.dirac C
private lemma paletteMeasure_apply_pred {r s : ℕ} (hr : 1 ≤ r) (p : ℝ)
    (Q : ColorPalette r s → Prop) [DecidablePred Q] :
    paletteMeasure r s hr p {C | Q C} =
      ∑ C ∈ Finset.univ.filter Q, ENNReal.ofReal (paletteWeight r s hr p C) := by
  rw [paletteMeasure, finset_sum_measure_apply]
  have hterm : ∀ C : ColorPalette r s,
      (ENNReal.ofReal (paletteWeight r s hr p C) • Measure.dirac C) {D | Q D} =
        if Q C then ENNReal.ofReal (paletteWeight r s hr p C) else 0 := fun C ↦ by
    rw [smul_apply, smul_eq_mul,
      Measure.dirac_apply' C (DiscreteMeasurableSpace.forall_measurableSet _)]
    by_cases hQ : Q C <;> simp [hQ]
  rw [Finset.sum_congr rfl fun C _ ↦ hterm C, ← Finset.sum_filter]
private lemma isProbabilityMeasure_paletteMeasure {r s : ℕ} (hs : 1 ≤ s) (hrs : s < r)
    (hr : 1 ≤ r) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsProbabilityMeasure (paletteMeasure r s hr p) := by
  refine ⟨?_⟩; change paletteMeasure r s hr p {C | True} = 1
  rw [paletteMeasure_apply_pred hr p (fun _ ↦ True),
    show Finset.univ.filter (fun _ : ColorPalette r s ↦ True) = Finset.univ by ext; simp,
    ← ENNReal.ofReal_sum_of_nonneg (fun C _ ↦ paletteWeight_nonneg hr hp0 hp1 C),
    sum_paletteWeight hs hrs hr p, ENNReal.ofReal_one]
private lemma paletteMeasure_real_apply_pred {r s : ℕ} (hr : 1 ≤ r) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (Q : ColorPalette r s → Prop) [DecidablePred Q] :
    (paletteMeasure r s hr p).real {C | Q C} =
      ∑ C ∈ Finset.univ.filter Q, paletteWeight r s hr p C := by
  rw [measureReal_def, paletteMeasure_apply_pred hr p Q,
    ← ENNReal.ofReal_sum_of_nonneg (fun C _ ↦ paletteWeight_nonneg hr hp0 hp1 C),
    ENNReal.toReal_ofReal (Finset.sum_nonneg fun C _ ↦ paletteWeight_nonneg hr hp0 hp1 C)]
private lemma paletteMeasure_real_mem_last {r s : ℕ} (hs : 1 ≤ s) (hrs : s < r) (hr : 1 ≤ r)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (paletteMeasure r s hr p).real {C | lastColor hr ∈ C.1} = 1 - p := by
  rw [paletteMeasure_real_apply_pred hr hp0 hp1]; exact sum_paletteWeight_mem hs hrs hr p
private def swapPalette {r s : ℕ} (i j : Fin r) : ColorPalette r s ≃ ColorPalette r s where
  toFun C := ⟨C.1.map (Equiv.swap i j).toEmbedding, by rw [Finset.card_map, C.2]⟩
  invFun C := ⟨C.1.map (Equiv.swap i j).toEmbedding, by rw [Finset.card_map, C.2]⟩
  left_inv C := by apply ColorPalette.ext; ext x; simp
  right_inv C := by apply ColorPalette.ext; ext x; simp
private lemma paletteMeasure_real_mem_of_ne_last {r s : ℕ} (hs : 1 ≤ s) (hrs : s < r) (hr : 1 ≤ r)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {i : Fin r} (hi : i ≠ lastColor hr) :
    (paletteMeasure r s hr p).real {C | i ∈ C.1} = ((s : ℝ) - 1 + p) / ((r : ℝ) - 1) := by
  let c₀ := lastColor hr
  have hsymm : ∀ j ∈ Finset.univ.erase c₀,
      (paletteMeasure r s hr p).real {C | j ∈ C.1} =
        (paletteMeasure r s hr p).real {C | i ∈ C.1} := fun j hj ↦ by
    have hj_ne : j ≠ c₀ := (Finset.mem_erase.mp hj).1
    rw [paletteMeasure_real_apply_pred hr hp0 hp1, paletteMeasure_real_apply_pred hr hp0 hp1]
    refine Finset.sum_bij (fun C _ ↦ swapPalette i j C) (fun C hC ↦ ?_) (fun _ _ _ _ h ↦
      (swapPalette i j).injective h) (fun C hC ↦ ?_) (fun C _ ↦ ?_)
    · rw [Finset.mem_filter] at hC ⊢
      exact ⟨Finset.mem_univ _, Finset.mem_map.mpr ⟨j, hC.2, Equiv.swap_apply_right i j⟩⟩
    · refine ⟨swapPalette i j C, ?_, (swapPalette i j).apply_symm_apply C⟩
      rw [Finset.mem_filter] at hC ⊢
      exact ⟨Finset.mem_univ _, Finset.mem_map.mpr ⟨i, hC.2, Equiv.swap_apply_left i j⟩⟩
    · have hmem_iff : c₀ ∈ (swapPalette i j C).1 ↔ c₀ ∈ C.1 := by
        change c₀ ∈ C.1.map (Equiv.swap i j).toEmbedding ↔ c₀ ∈ C.1; rw [Finset.mem_map]
        refine ⟨fun ⟨x, hx, hxc⟩ ↦ ?_, fun hc ↦ ⟨c₀, hc,
          Equiv.swap_apply_of_ne_of_ne hi.symm hj_ne.symm⟩⟩
        have hxc' : Equiv.swap i j x = c₀ := hxc
        have hx_eq : x = Equiv.swap i j c₀ := by rw [← hxc', Equiv.swap_apply_self]
        rw [Equiv.swap_apply_of_ne_of_ne hi.symm hj_ne.symm] at hx_eq
        change lastColor hr ∈ C.1; rw [← hx_eq]; exact hx
      by_cases hc : c₀ ∈ C.1
      · rw [paletteWeight_of_mem hr p hc, paletteWeight_of_mem hr p (hmem_iff.mpr hc)]
      · rw [paletteWeight_of_notMem hr p hc,
          paletteWeight_of_notMem hr p (fun h ↦ hc (hmem_iff.mp h))]
  have hsum_lhs : ∑ j ∈ Finset.univ.erase c₀, (paletteMeasure r s hr p).real {C | j ∈ C.1} =
      ((r : ℝ) - 1) * (paletteMeasure r s hr p).real {C | i ∈ C.1} := by
    rw [Finset.sum_congr rfl hsymm, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ c₀), Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_sub hr, Nat.cast_one]
  have hsum_rhs : ∑ j ∈ Finset.univ.erase c₀, (paletteMeasure r s hr p).real {C | j ∈ C.1} =
      (s : ℝ) - 1 + p := by
    rw [Finset.sum_congr rfl fun j _ ↦ by
      rw [paletteMeasure_real_apply_pred hr hp0 hp1, Finset.sum_filter], Finset.sum_comm]
    have hinner : ∀ C : ColorPalette r s,
        (∑ j ∈ Finset.univ.erase c₀, if j ∈ C.1 then paletteWeight r s hr p C else 0) =
          ((C.1.erase c₀).card : ℝ) * paletteWeight r s hr p C := fun C ↦ by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hfeq : (Finset.univ.erase c₀).filter (fun j ↦ j ∈ C.1) = C.1.erase c₀ := by
        ext j; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, ne_eq, true_and,
          and_comm]
      rw [hfeq]
    rw [Finset.sum_congr rfl fun C _ ↦ hinner C,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun C : ColorPalette r s ↦ c₀ ∈ C.1)]
    have hmem_part : ∑ C ∈ Finset.univ.filter (fun C : ColorPalette r s ↦ c₀ ∈ C.1),
        ((C.1.erase c₀).card : ℝ) * paletteWeight r s hr p C = ((s : ℝ) - 1) * (1 - p) := by
      rw [Finset.sum_congr rfl fun C hC ↦ by
        rw [Finset.card_erase_of_mem (Finset.mem_filter.mp hC).2, C.2, Nat.cast_sub hs,
          Nat.cast_one], ← Finset.mul_sum, sum_paletteWeight_mem hs hrs hr p]
    have hnot_part : ∑ C ∈ Finset.univ.filter (fun C : ColorPalette r s ↦ c₀ ∉ C.1),
        ((C.1.erase c₀).card : ℝ) * paletteWeight r s hr p C = (s : ℝ) * p := by
      rw [Finset.sum_congr rfl fun C hC ↦ by
        rw [Finset.erase_eq_of_notMem (Finset.mem_filter.mp hC).2, C.2],
        ← Finset.mul_sum, sum_paletteWeight_notMem hrs hr p]
    rw [hmem_part, hnot_part]; ring
  have hr1_pos : (0 : ℝ) < (r : ℝ) - 1 := by
    have : (2 : ℝ) ≤ r := by exact_mod_cast (show 2 ≤ r by omega)
    linarith
  rw [eq_div_iff hr1_pos.ne', mul_comm, ← hsum_lhs, hsum_rhs]

private lemma paletteMeasure_real_mem_uniform {r s : ℕ} (hs : 1 ≤ s) (hrs : s < r) (hr : 1 ≤ r)
    (i : Fin r) :
    (paletteMeasure r s hr (((r : ℝ) - (s : ℝ)) / (r : ℝ))).real {C | i ∈ C.1} =
      (s : ℝ) / (r : ℝ) := by
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  have hsr_lt : (s : ℝ) < r := Nat.cast_lt.mpr hrs
  have hr_pos : (0 : ℝ) < r := hs_pos.trans hsr_lt
  have hp0 : 0 ≤ ((r : ℝ) - (s : ℝ)) / (r : ℝ) := div_nonneg (by linarith) hr_pos.le
  have hp1 : ((r : ℝ) - (s : ℝ)) / (r : ℝ) ≤ 1 := (div_le_one hr_pos).mpr (by linarith)
  by_cases hi : i = lastColor hr
  · subst hi; rw [paletteMeasure_real_mem_last hs hrs hr hp0 hp1]; field_simp; ring
  · rw [paletteMeasure_real_mem_of_ne_last hs hrs hr hp0 hp1 hi]
    have : (r : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ r := by exact_mod_cast (show 2 ≤ r by omega)
      linarith
    field_simp; ring
private noncomputable def randomColoringMeasure (N r s : ℕ) (hr : 1 ≤ r) (p : ℝ) :
    Measure (EdgeColorFn N r s) :=
  Measure.infinitePi (fun _ : (⊤ : SimpleGraph (Fin N)).edgeSet ↦ paletteMeasure r s hr p)
private lemma isProbabilityMeasure_randomColoringMeasure (N : ℕ) {r s : ℕ} (hs : 1 ≤ s)
    (hrs : s < r) (hr : 1 ≤ r) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsProbabilityMeasure (randomColoringMeasure N r s hr p) := by
  have _ := isProbabilityMeasure_paletteMeasure hs hrs hr hp0 hp1
  rw [randomColoringMeasure]; infer_instance
private lemma iIndepFun_eval_randomColoringMeasure (N : ℕ) {r s : ℕ} (hs : 1 ≤ s) (hrs : s < r)
    (hr : 1 ≤ r) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    iIndepFun (fun (e : (⊤ : SimpleGraph (Fin N)).edgeSet) (χ : EdgeColorFn N r s) ↦ χ e)
      (randomColoringMeasure N r s hr p) := by
  have _ := isProbabilityMeasure_paletteMeasure hs hrs hr hp0 hp1
  exact TauCeti.Probability.iIndepFun_eval_infinitePi _
private lemma finset_measurableSet_biUnion {α β : Type*} (m : MeasurableSpace α) (t : Finset β)
    (f : β → Set α) (hf : ∀ b ∈ t, MeasurableSet[m] (f b)) : MeasurableSet[m] (⋃ b ∈ t, f b) := by
  classical
  induction t using Finset.induction with
  | empty => simp
  | insert a u ha ih =>
    rw [Finset.set_biUnion_insert]
    exact @MeasurableSet.union _ m _ _ (hf a (Finset.mem_insert_self a u))
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))
private def monoEdgesEvent {N r s : ℕ} (F : Finset (⊤ : SimpleGraph (Fin N)).edgeSet)
    (i : Fin r) : Set (EdgeColorFn N r s) := {χ | ∀ e ∈ F, i ∈ (χ e).1}
private lemma measurableSet_blockSigma_monoEdgesEvent {N r s : ℕ}
    {E : Set (⊤ : SimpleGraph (Fin N)).edgeSet}
    {F : Finset (⊤ : SimpleGraph (Fin N)).edgeSet} (hFE : (F : Set _) ⊆ E) (i : Fin r) :
    MeasurableSet[TauCeti.Probability.blockSigma
      (fun (e : (⊤ : SimpleGraph (Fin N)).edgeSet) (χ : EdgeColorFn N r s) ↦ χ e) E]
      (monoEdgesEvent F i) := by
  let Z : (⊤ : SimpleGraph (Fin N)).edgeSet → EdgeColorFn N r s → ColorPalette r s := fun e χ ↦ χ e
  have heq : monoEdgesEvent (s := s) F i = ⋂ e ∈ F, Z e ⁻¹' {C : ColorPalette r s | i ∈ C.1} := by
    ext χ; simp only [monoEdgesEvent, Set.mem_iInter, Set.mem_preimage, Set.mem_ofPred_eq]; rfl
  rw [heq]
  exact @MeasurableSet.biInter _ _ (TauCeti.Probability.blockSigma Z E) _ _ F.countable_toSet
    fun e he ↦ MeasurableSet.preimage (DiscreteMeasurableSpace.forall_measurableSet _)
      (TauCeti.Probability.measurable_blockSigma_of_mem (Z := Z) (hFE (Finset.mem_coe.mpr he)))
private lemma randomColoringMeasure_real_monoEdgesEvent {N r s : ℕ} (hs : 1 ≤ s) (hrs : s < r)
    (hr : 1 ≤ r) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (F : Finset (⊤ : SimpleGraph (Fin N)).edgeSet) (i : Fin r) :
    (randomColoringMeasure N r s hr p).real (monoEdgesEvent F i) =
      ((paletteMeasure r s hr p).real {C | i ∈ C.1}) ^ F.card := by
  have _ := isProbabilityMeasure_paletteMeasure hs hrs hr hp0 hp1
  let Z : (⊤ : SimpleGraph (Fin N)).edgeSet → EdgeColorFn N r s → ColorPalette r s := fun e χ ↦ χ e
  have hind := iIndepFun_eval_randomColoringMeasure N hs hrs hr hp0 hp1
  have heq : monoEdgesEvent (s := s) F i = ⋂ e ∈ F, Z e ⁻¹' {C : ColorPalette r s | i ∈ C.1} := by
    ext χ; simp only [monoEdgesEvent, Set.mem_iInter, Set.mem_preimage, Set.mem_ofPred_eq]; rfl
  have heval : ∀ e : (⊤ : SimpleGraph (Fin N)).edgeSet,
      randomColoringMeasure N r s hr p (Z e ⁻¹' {C : ColorPalette r s | i ∈ C.1}) =
        paletteMeasure r s hr p {C | i ∈ C.1} := fun e ↦ by
    rw [randomColoringMeasure,
      ← Measure.map_apply (measurable_pi_apply e) (DiscreteMeasurableSpace.forall_measurableSet _),
      Measure.infinitePi_map_eval]
  rw [measureReal_def, heq,
    hind.measure_inter_preimage_eq_mul F (fun _ _ ↦ DiscreteMeasurableSpace.forall_measurableSet _),
    ENNReal.toReal_prod, Finset.prod_congr rfl fun e _ ↦ by rw [heval e, ← measureReal_def],
    Finset.prod_const]
private def edgesInSubset {N : ℕ} (U : Finset (Fin N)) :
    Finset (⊤ : SimpleGraph (Fin N)).edgeSet := Finset.univ.filter (fun e ↦ ∀ v ∈ e.1, v ∈ U)
private lemma card_edgesInSubset {N : ℕ} (U : Finset (Fin N)) :
    (edgesInSubset U).card = U.card.choose 2 := by
  rw [← Fintype.card_coe, ← Fintype.card_coe U,
    ← SimpleGraph.card_edgeFinset_top_eq_card_choose_two, SimpleGraph.edgeFinset_card]
  refine Fintype.card_congr
    { toFun := fun ⟨⟨e, he⟩, hU⟩ ↦
        ⟨Sym2.pmap (fun x hx ↦ (⟨x, hx⟩ : U)) e (Finset.mem_filter.mp hU).2, by
          induction e using Sym2.inductionOn with | hf x y => exact Subtype.coe_ne_coe.mp he⟩
      invFun := fun ⟨e, he⟩ ↦
        ⟨⟨e.map Subtype.val, by
            induction e using Sym2.inductionOn with | hf x y => exact Subtype.coe_injective.ne he⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            induction e using Sym2.inductionOn with
            | hf x y => intro z hz; rcases Sym2.mem_iff.mp hz with rfl | rfl; exacts [x.2, y.2]⟩⟩
      left_inv := fun ⟨⟨e, _⟩, _⟩ ↦ by induction e using Sym2.inductionOn with | hf x y => rfl
      right_inv := fun ⟨e, _⟩ ↦ by induction e using Sym2.inductionOn with | hf x y => rfl }
private lemma exists_powersetCard_monoEdgesEvent_of_isContained {N r s : ℕ}
    {V : Type*} [Fintype V] {H : SimpleGraph V} [DecidableRel H.Adj]
    {χ : EdgeColorFn N r s} {i : Fin r}
    (h : H ⊑ colorGraph (G := (⊤ : SimpleGraph (Fin N))) χ i) :
    ∃ U ∈ (Finset.univ : Finset (Fin N)).powersetCard (Fintype.card V),
      ∃ F ∈ (edgesInSubset U).powersetCard H.edgeFinset.card, χ ∈ monoEdgesEvent F i := by
  obtain ⟨f, hf⟩ := (isContained_colorGraph_iff (G := (⊤ : SimpleGraph (Fin N))) χ i).mp h
  let U : Finset (Fin N) := Finset.univ.map f.toEmbedding
  have hU : U ∈ (Finset.univ : Finset (Fin N)).powersetCard (Fintype.card V) :=
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by simp [U]⟩
  have hmap_inj : Function.Injective (fun e : {e // e ∈ H.edgeFinset} ↦
      f.mapEdgeSet ⟨e.1, H.mem_edgeFinset.mp e.2⟩) := by
    intro ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ heq; apply Subtype.ext; have hval := congrArg Subtype.val heq
    induction e₁ using Sym2.inductionOn with
    | hf u₁ v₁ =>
      induction e₂ using Sym2.inductionOn with
      | hf u₂ v₂ => exact Sym2.map.injective f.injective hval
  let emb : {e // e ∈ H.edgeFinset} ↪ (⊤ : SimpleGraph (Fin N)).edgeSet :=
    ⟨fun e ↦ f.mapEdgeSet ⟨e.1, H.mem_edgeFinset.mp e.2⟩, hmap_inj⟩
  let F : Finset (⊤ : SimpleGraph (Fin N)).edgeSet := H.edgeFinset.attach.map emb
  have hF_sub : F ⊆ edgesInSubset U := fun e' he' ↦ by
    obtain ⟨⟨e, he⟩, -, rfl⟩ := Finset.mem_map.mp he'
    rw [edgesInSubset, Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
    induction e using Sym2.inductionOn with
    | hf u v =>
      intro z hz; change z ∈ s(f u, f v) at hz
      rcases Sym2.mem_iff.mp hz with rfl | rfl <;>
        exact Finset.mem_map.mpr ⟨_, Finset.mem_univ _, rfl⟩
  refine ⟨U, hU, F, Finset.mem_powersetCard.mpr ⟨hF_sub, by simp [F]⟩, fun e' he' ↦ ?_⟩
  obtain ⟨⟨e, he⟩, -, rfl⟩ := Finset.mem_map.mp he'; exact hf ⟨e, H.mem_edgeFinset.mp he⟩

private lemma one_le_sum_of_isSetEdgeRamsey {N r s : ℕ} (hs : 1 ≤ s) (hrs : s < r)
    {W : Fin r → Type*} [∀ i, Fintype (W i)] (G : ∀ i, SimpleGraph (W i))
    [∀ i, DecidableRel (G i).Adj] (hR : IsSetEdgeRamsey (⊤ : SimpleGraph (Fin N)) r s G) :
    (1 : ℝ) ≤ ∑ i : Fin r, (N.choose (Fintype.card (W i)) : ℝ) *
      (((Fintype.card (W i)).choose 2).choose (G i).edgeFinset.card : ℝ) *
      ((s : ℝ) / (r : ℝ)) ^ (G i).edgeFinset.card := by
  have hr : 1 ≤ r := by omega
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hsr_lt : (s : ℝ) < r := Nat.cast_lt.mpr hrs
  let p : ℝ := ((r : ℝ) - (s : ℝ)) / (r : ℝ)
  have hp0 : 0 ≤ p := div_nonneg (by linarith) hr_pos.le
  have hp1 : p ≤ 1 := (div_le_one hr_pos).mpr (by linarith)
  let P := randomColoringMeasure N r s hr p
  have _ : IsProbabilityMeasure P := isProbabilityMeasure_randomColoringMeasure N hs hrs hr hp0 hp1
  let badColor (i : Fin r) : Set (EdgeColorFn N r s) :=
    ⋃ U ∈ (Finset.univ : Finset (Fin N)).powersetCard (Fintype.card (W i)),
      ⋃ F ∈ (edgesInSubset U).powersetCard (G i).edgeFinset.card, monoEdgesEvent F i
  have hcover : (Set.univ : Set (EdgeColorFn N r s)) ⊆
      ⋃ i ∈ (Finset.univ : Finset (Fin r)), badColor i := fun χ _ ↦ by
    obtain ⟨i, hi⟩ := isSetEdgeRamsey_iff.mp hR χ
    obtain ⟨U, hU, F, hF, hχF⟩ := exists_powersetCard_monoEdgesEvent_of_isContained hi
    exact Set.mem_biUnion (Finset.mem_univ i) (Set.mem_biUnion hU (Set.mem_biUnion hF hχF))
  have hone_le : (1 : ℝ) ≤ P.real (⋃ i ∈ (Finset.univ : Finset (Fin r)), badColor i) := by
    rw [← (probReal_univ : P.real Set.univ = 1)]
    exact measureReal_mono hcover (measure_ne_top P _)
  refine hone_le.trans ((measureReal_biUnion_finset_le Finset.univ badColor).trans
    (Finset.sum_le_sum fun i _ ↦ (measureReal_biUnion_finset_le _ _).trans ?_))
  have hU_bound : ∀ U ∈ (Finset.univ : Finset (Fin N)).powersetCard (Fintype.card (W i)),
      P.real (⋃ F ∈ (edgesInSubset U).powersetCard (G i).edgeFinset.card, monoEdgesEvent F i) ≤
      (((Fintype.card (W i)).choose 2).choose (G i).edgeFinset.card : ℝ) *
        ((s : ℝ) / (r : ℝ)) ^ (G i).edgeFinset.card := fun U hU ↦ by
    refine (measureReal_biUnion_finset_le _ _).trans ?_
    have hF_eq : ∀ F ∈ (edgesInSubset U).powersetCard (G i).edgeFinset.card,
        P.real (monoEdgesEvent F i) = ((s : ℝ) / (r : ℝ)) ^ (G i).edgeFinset.card := fun F hF ↦ by
      rw [randomColoringMeasure_real_monoEdgesEvent hs hrs hr hp0 hp1,
        paletteMeasure_real_mem_uniform hs hrs hr i, (Finset.mem_powersetCard.mp hF).2]
    rw [Finset.sum_congr rfl hF_eq, Finset.sum_const, Finset.card_powersetCard,
      card_edgesInSubset, (Finset.mem_powersetCard.mp hU).2, nsmul_eq_mul]
  refine (Finset.sum_le_sum hU_bound).trans ?_
  rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_assoc]

/-! ### 1. Clique Set-Coloring Ramsey Lower Bound -/

/-- Probabilistic first-moment lower bound for clique set-coloring Ramsey numbers: for all integers
`r, s, k` with `1 ≤ s`, `s < r`, and `3 ≤ k`,
`⌊(k / e) * r ^ (-1 / k) * (r / s) ^ ((k - 1) / 2)⌋₊ < cliqueSetRamseyNumber r s k`. -/
theorem floor_lt_cliqueSetRamseyNumber {r s k : ℕ} (hs : 1 ≤ s) (hrs : s < r) (hk : 3 ≤ k) :
    ⌊(k : ℝ) / Real.exp 1 * (r : ℝ) ^ (-(1 : ℝ) / (k : ℝ)) *
      ((r : ℝ) / (s : ℝ)) ^ (((k : ℝ) - 1) / 2)⌋₊ < cliqueSetRamseyNumber r s k := by
  let X : ℝ := (k : ℝ) / Real.exp 1 * (r : ℝ) ^ (-(1 : ℝ) / (k : ℝ)) *
    ((r : ℝ) / (s : ℝ)) ^ (((k : ℝ) - 1) / 2)
  let N : ℕ := ⌊X⌋₊; change N < cliqueSetRamseyNumber r s k
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr (by omega)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hX_pos : 0 < X := by positivity
  have hNX : (N : ℝ) ≤ X := Nat.floor_le hX_pos.le
  rw [lt_cliqueSetRamseyNumber_iff hs]; intro hR
  have hone_le := one_le_sum_of_isSetEdgeRamsey hs hrs (fun _ : Fin r ↦ (⊤ : SimpleGraph (Fin k)))
    hR
  simp only [Fintype.card_fin, SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Nat.choose_self,
    Nat.cast_one, mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc] at hone_le
  have hNk_pow : (N : ℝ) ^ k ≤ ((k : ℝ) ^ k / Real.exp (k : ℝ)) * (r : ℝ)⁻¹ *
      ((r : ℝ) / (s : ℝ)) ^ (k.choose 2) := by
    refine (pow_le_pow_left₀ (Nat.cast_nonneg N) hNX k).trans_eq ?_
    simp only [X]
    rw [mul_pow, mul_pow, div_pow, ← Real.exp_nat_mul, mul_one,
      ← Real.rpow_natCast ((r : ℝ) ^ _), ← Real.rpow_mul hr_pos.le,
      neg_div, neg_mul, div_mul_cancel₀ _ hk_pos.ne', Real.rpow_neg_one,
      ← Real.rpow_natCast (((r : ℝ) / (s : ℝ)) ^ _), ← Real.rpow_mul (by positivity),
      show ((k : ℝ) - 1) / 2 * (k : ℝ) = (k.choose 2 : ℝ) by rw [cast_choose_two_eq]; ring,
      Real.rpow_natCast]
  have hfac_pos : (0 : ℝ) < k.factorial := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hch_le : (N.choose k : ℝ) ≤ (N : ℝ) ^ k / (k.factorial : ℝ) :=
    (le_div_iff₀ hfac_pos).mpr (cast_choose_mul_factorial_le_pow N k)
  have hprod_le : (r : ℝ) * (N.choose k : ℝ) * ((s : ℝ) / (r : ℝ)) ^ (k.choose 2) ≤
      ((k : ℝ) ^ k / (k.factorial : ℝ)) / Real.exp (k : ℝ) := by
    calc (r : ℝ) * (N.choose k : ℝ) * ((s : ℝ) / (r : ℝ)) ^ (k.choose 2)
        ≤ (r : ℝ) * ((N : ℝ) ^ k / (k.factorial : ℝ)) *
            ((s : ℝ) / (r : ℝ)) ^ (k.choose 2) := by gcongr
      _ ≤ (r : ℝ) * ((((k : ℝ) ^ k / Real.exp (k : ℝ)) * (r : ℝ)⁻¹ *
            ((r : ℝ) / (s : ℝ)) ^ (k.choose 2)) / (k.factorial : ℝ)) *
            ((s : ℝ) / (r : ℝ)) ^ (k.choose 2) := by gcongr
      _ = (((k : ℝ) ^ k / (k.factorial : ℝ)) / Real.exp (k : ℝ)) * ((r : ℝ) * (r : ℝ)⁻¹) *
            (((r : ℝ) / (s : ℝ)) ^ (k.choose 2) * ((s : ℝ) / (r : ℝ)) ^ (k.choose 2)) := by ring
      _ = ((k : ℝ) ^ k / (k.factorial : ℝ)) / Real.exp (k : ℝ) := by
          rw [← mul_pow]
          have hrs_inv : (r : ℝ) / (s : ℝ) * ((s : ℝ) / (r : ℝ)) = 1 := by field_simp
          rw [mul_inv_cancel₀ hr_pos.ne', hrs_inv, one_pow, mul_one, mul_one]
  have hlt_one : (r : ℝ) * (N.choose k : ℝ) * ((s : ℝ) / (r : ℝ)) ^ (k.choose 2) < 1 :=
    hprod_le.trans_lt ((div_lt_one (Real.exp_pos _)).mpr (pow_div_factorial_lt_exp (by omega)))
  linarith

/-- Integer-floor form of the clique set-coloring Ramsey lower bound: for `1 ≤ s`, `s < r`, and
`3 ≤ k`, `⌊(k / e) * r ^ (-1 / k) * (r / s) ^ ((k - 1) / 2)⌋ < cliqueSetRamseyNumber r s k`. -/
theorem intFloor_lt_cliqueSetRamseyNumber {r s k : ℕ} (hs : 1 ≤ s) (hrs : s < r) (hk : 3 ≤ k) :
    ⌊(k : ℝ) / Real.exp 1 * (r : ℝ) ^ (-(1 : ℝ) / (k : ℝ)) *
      ((r : ℝ) / (s : ℝ)) ^ (((k : ℝ) - 1) / 2)⌋ < (cliqueSetRamseyNumber r s k : ℤ) := by
  let X : ℝ := (k : ℝ) / Real.exp 1 * (r : ℝ) ^ (-(1 : ℝ) / (k : ℝ)) *
    ((r : ℝ) / (s : ℝ)) ^ (((k : ℝ) - 1) / 2)
  change ⌊X⌋ < (cliqueSetRamseyNumber r s k : ℤ)
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr (by omega)
  have hX_nonneg : 0 ≤ X := by positivity
  rw [Int.floor_eq_iff.mpr
    ⟨by exact_mod_cast Nat.floor_le hX_nonneg, by exact_mod_cast Nat.lt_floor_add_one X⟩]
  exact Int.ofNat_lt.mpr (floor_lt_cliqueSetRamseyNumber hs hrs hk)

/-! ### 2. Undirected Dependency Graphs and the Lovász Local Lemma -/

/-- An undirected simple graph `Γ` on `Fin n` is a dependency graph for an event family
`A : Fin n → Set Ω` under `P` if every `A i` is measurable and, for each `i : Fin n`,
`σ({A i})` is independent under `P` of `σ({A j | j ≠ i ∧ ¬ Γ.Adj i j})`. -/
def IsDependencyGraph {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (Γ : SimpleGraph (Fin n)) (A : Fin n → Set Ω) (P : Measure Ω) : Prop :=
  (∀ i, MeasurableSet (A i)) ∧
    ∀ i : Fin n, Indep (MeasurableSpace.generateFrom {A i})
      (MeasurableSpace.generateFrom (A '' { j : Fin n | j ≠ i ∧ ¬ Γ.Adj i j })) P

/-- Definitional unfolding of `IsDependencyGraph`. -/
lemma isDependencyGraph_def {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (Γ : SimpleGraph (Fin n)) (A : Fin n → Set Ω) (P : Measure Ω) :
    IsDependencyGraph Γ A P =
      ((∀ i, MeasurableSet (A i)) ∧
        ∀ i : Fin n, Indep (MeasurableSpace.generateFrom {A i})
          (MeasurableSpace.generateFrom (A '' { j : Fin n | j ≠ i ∧ ¬ Γ.Adj i j })) P) := rfl

/-- Characterization of `IsDependencyGraph` via measurability and independence from non-neighbor
events. -/
@[simp, grind =]
theorem isDependencyGraph_iff {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {Γ : SimpleGraph (Fin n)} {A : Fin n → Set Ω} {P : Measure Ω} :
    IsDependencyGraph Γ A P ↔
      (∀ i, MeasurableSet (A i)) ∧
        ∀ i : Fin n, Indep (MeasurableSpace.generateFrom {A i})
          (MeasurableSpace.generateFrom (A '' { j : Fin n | j ≠ i ∧ ¬ Γ.Adj i j })) P := Iff.rfl

/-- Exact equivalence between `IsDependencyGraph Γ A P` and
`ProbabilityTheory.IsEventDependencyDigraph Γ.toDigraph A P`. -/
theorem isDependencyGraph_iff_isEventDependencyDigraph {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {Γ : SimpleGraph (Fin n)} {A : Fin n → Set Ω} {P : Measure Ω} :
    IsDependencyGraph Γ A P ↔ IsEventDependencyDigraph Γ.toDigraph A P := by
  simp only [isDependencyGraph_iff, isEventDependencyDigraph_iff, SimpleGraph.toDigraph_adj]

/-- Asymmetric Lovász Local Lemma on undirected dependency graphs: if `Γ` is a dependency graph for
`A : Fin n → Set Ω` on a probability space `(Ω, P)` and `x : Fin n → ℝ` satisfies
`0 < x i ∧ x i ≤ 1` and `P.real (A i) ≤ (1 - x i) * ∏ j ∈ Γ.neighborFinset i, x j` for all `i`,
then `0 < P.real (⋂ i : Fin n, (A i)ᶜ)`. -/
theorem lovasz_local_lemma {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {Γ : SimpleGraph (Fin n)} [DecidableRel Γ.Adj]
    {A : Fin n → Set Ω} (hΓ : IsDependencyGraph Γ A P) {x : Fin n → ℝ}
    (hx : ∀ i, 0 < x i ∧ x i ≤ 1)
    (hprob : ∀ i, P.real (A i) ≤ (1 - x i) * ∏ j ∈ Γ.neighborFinset i, x j) :
    0 < P.real (⋂ i : Fin n, (A i)ᶜ) := by
  have hD : IsEventDependencyDigraph Γ.toDigraph A P :=
    isDependencyGraph_iff_isEventDependencyDigraph.mp hΓ
  have hpos := asymmetric_lovasz_local_lemma_pos hD (J := Finset.univ) (x := fun i ↦ 1 - x i)
    (fun i _ ↦ ⟨sub_nonneg.mpr (hx i).2, sub_lt_self 1 (hx i).1⟩) (fun i _ ↦ ?_)
  · simpa using hpos
  · have hnbhd : Γ.toDigraph.outNeighborFinsetIn Finset.univ i = Γ.neighborFinset i := by
      ext j; simp only [Digraph.mem_outNeighborFinsetIn, Finset.mem_univ, SimpleGraph.toDigraph_adj,
        SimpleGraph.mem_neighborFinset, true_and]
      exact ⟨fun h ↦ h.2, fun hadj ↦ ⟨(Γ.ne_of_adj hadj).symm, hadj⟩⟩
    rw [hnbhd]; simpa only [sub_sub_cancel] using hprob i

/-- Logarithmic corollary of the Lovász Local Lemma on undirected dependency graphs: if `Γ` is a
dependency graph for `A : Fin n → Set Ω` on `(Ω, P)` and positive weights `y : Fin n → ℝ` satisfy
`(∑ j ∈ Γ.neighborFinset i, y j * P.real (A j)) + y i * P.real (A i) < Real.log (y i)` for all
`i : Fin n`, then `0 < P.real (⋂ i : Fin n, (A i)ᶜ)`. -/
theorem lovasz_local_lemma_log {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {Γ : SimpleGraph (Fin n)} [DecidableRel Γ.Adj]
    {A : Fin n → Set Ω} (hΓ : IsDependencyGraph Γ A P) {y : Fin n → ℝ} (hy : ∀ i, 0 < y i)
    (hlog : ∀ i, (∑ j ∈ Γ.neighborFinset i, y j * P.real (A j)) + y i * P.real (A i) <
      Real.log (y i)) :
    0 < P.real (⋂ i : Fin n, (A i)ᶜ) := by
  let x : Fin n → ℝ := fun i ↦ 1 / (1 + y i * P.real (A i))
  have hprod_nonneg : ∀ i, 0 ≤ y i * P.real (A i) := fun i ↦
    mul_nonneg (hy i).le (measureReal_nonneg (μ := P) (s := A i))
  have hden_pos : ∀ i, 0 < 1 + y i * P.real (A i) := fun i ↦ by linarith [hprod_nonneg i]
  have hx : ∀ i, 0 < x i ∧ x i ≤ 1 := fun i ↦
    ⟨div_pos one_pos (hden_pos i), (div_le_one (hden_pos i)).mpr (by linarith [hprod_nonneg i])⟩
  refine lovasz_local_lemma hΓ hx fun i ↦ ?_
  have hexp_le : ∀ j, Real.exp (-(y j * P.real (A j))) ≤ x j := fun j ↦ by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (hden_pos j)
      (by linarith [Real.add_one_le_exp (y j * P.real (A j))])
  have hprod_le : ∏ j ∈ Γ.neighborFinset i, Real.exp (-(y j * P.real (A j))) ≤
      ∏ j ∈ Γ.neighborFinset i, x j := by gcongr with j; exact hexp_le j
  have h1mx : 1 - x i = P.real (A i) * (y i * x i) := by
    simp only [x]; have := (hden_pos i).ne'; field_simp; ring
  have hfactor_ge_one : 1 ≤ y i * x i * ∏ j ∈ Γ.neighborFinset i, x j := by
    calc (1 : ℝ) ≤ Real.exp (Real.log (y i) -
            ((∑ j ∈ Γ.neighborFinset i, y j * P.real (A j)) + y i * P.real (A i))) :=
          Real.one_le_exp (sub_nonneg.mpr (hlog i).le)
      _ = Real.exp (Real.log (y i)) * Real.exp (-(y i * P.real (A i))) *
            Real.exp (- ∑ j ∈ Γ.neighborFinset i, y j * P.real (A j)) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      _ = (y i * Real.exp (-(y i * P.real (A i)))) *
            ∏ j ∈ Γ.neighborFinset i, Real.exp (-(y j * P.real (A j))) := by
          rw [Real.exp_log (hy i), ← Finset.sum_neg_distrib, Real.exp_sum]
      _ ≤ (y i * x i) * ∏ j ∈ Γ.neighborFinset i, x j :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hexp_le i) (hy i).le) hprod_le
            (Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le) (mul_nonneg (hy i).le (hx i).1.le)
  rw [h1mx, mul_assoc]
  exact le_mul_of_one_le_right (measureReal_nonneg (μ := P) (s := A i)) hfactor_ge_one

/-! ### 3. Diagonal Set-Coloring Ramsey Lower Bound via the Local Lemma -/

/-- Counterexample on `K_14` (`r = 2`, `s = 1`) demonstrating that the diagonal Local Lemma lower
bound requires the proof's large-`N` threshold hypothesis: `K_14` is connected with `14 ≥ 4`
vertices and `91` edges (`78 ≤ 91 ≤ 91`), yet there exist positive constants `c₁, c₂, c₃` with
`c₁ ≤ (2 - 1) / 2` and `c₃ - c₁ * c₂ + 3 * 14 < 0` for which the unthresholded formula strictly
exceeds `diagSetRamseyNumber 2 1 (⊤ : SimpleGraph (Fin 14))`. -/
theorem exists_counterexample_lll_unconditional_bound :
    let G : SimpleGraph (Fin 14) := ⊤
    G.Connected ∧ 4 ≤ Fintype.card (Fin 14) ∧
      ((Fintype.card (Fin 14) - 1).choose 2 ≤ G.edgeFinset.card ∧
        G.edgeFinset.card ≤ (Fintype.card (Fin 14)).choose 2) ∧
      ∃ c₁ c₂ c₃ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ 0 < c₃ ∧
        c₁ ≤ ((2 : ℝ) - (1 : ℝ)) / (2 : ℝ) ∧
        c₃ - c₁ * c₂ + 3 * (Fintype.card (Fin 14) : ℝ) < 0 ∧
        (diagSetRamseyNumber 2 1 G : ℝ) <
          (((G.edgeFinset.card : ℝ) - 1) /
            (c₂ * (1 : ℝ) * (2 : ℝ) *
              Real.log (((G.edgeFinset.card : ℝ) - 1) / c₂))) ^ ((1 : ℝ) * (2 : ℝ)) := by
  let G : SimpleGraph (Fin 14) := ⊤
  have hconn : G.Connected := SimpleGraph.connected_top
  have hcard : Fintype.card (Fin 14) = 14 := Fintype.card_fin 14
  have hedges : G.edgeFinset.card = 91 := by
    rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two, hcard]; decide
  refine ⟨hconn, by rw [hcard]; decide, ⟨by rw [hcard, hedges]; decide,
    by rw [hcard, hedges]; decide⟩, ?_⟩
  let R : ℝ := (diagSetRamseyNumber 2 1 G : ℝ)
  have hR_nonneg : 0 ≤ R := Nat.cast_nonneg _
  let δ : ℝ := min (1 / 100) (1 / (400 * (R + 1)))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ_le1 : δ ≤ 1 / 100 := min_le_left _ _
  have hδ_le2 : δ ≤ 1 / (400 * (R + 1)) := min_le_right _ _
  let c₁ : ℝ := 1 / 2; let c₂ : ℝ := 90 * Real.exp (-δ); let c₃ : ℝ := 1
  refine ⟨c₁, c₂, c₃, by norm_num, by positivity, by norm_num, by norm_num, ?_, ?_⟩
  · have hexp_ge : (99 / 100 : ℝ) ≤ Real.exp (-δ) := by linarith [Real.add_one_le_exp (-δ)]
    have hc₂_ge : (891 / 10 : ℝ) ≤ c₂ := by dsimp [c₂]; linarith
    rw [hcard]; push_cast; dsimp [c₁, c₃]; linarith
  · rw [hedges]; push_cast
    have hdiv_c₂ : ((91 : ℝ) - 1) / c₂ = Real.exp δ := by
      dsimp [c₂]; rw [Real.exp_neg]; have := (Real.exp_pos δ).ne'; field_simp; norm_num
    rw [hdiv_c₂, Real.log_exp]
    have hc₂_lt : c₂ < 100 := by
      have : Real.exp (-δ) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hδ_pos)
      dsimp [c₂]; linarith
    have hden_pos : 0 < c₂ * 1 * 2 * δ := by positivity
    have hden_lt : c₂ * 1 * 2 * δ < 200 * δ := by nlinarith
    have h200δ_le : 200 * δ ≤ 1 / (2 * (R + 1)) := by
      calc 200 * δ ≤ 200 * (1 / (400 * (R + 1))) := by gcongr
        _ = 1 / (2 * (R + 1)) := by field_simp; ring
    have hbase_gt : R + 1 < ((91 : ℝ) - 1) / (c₂ * 1 * 2 * δ) := by
      have h1 : R + 1 ≤ 90 / (200 * δ) := by
        rw [le_div_iff₀ (by positivity)]
        have hm := mul_le_mul_of_nonneg_right h200δ_le (show 0 ≤ R + 1 by positivity)
        have hsimp : 1 / (2 * (R + 1)) * (R + 1) = 1 / 2 := by
          have : R + 1 ≠ 0 := by positivity
          field_simp
        rw [hsimp] at hm; linarith
      exact h1.trans_lt (by
        rw [show (91 : ℝ) - 1 = 90 by norm_num]
        exact div_lt_div_of_pos_left (by norm_num) hden_pos hden_lt)
    rw [show (1 : ℝ) * (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; nlinarith

/-- Finite Lovász Local Lemma lower bound for diagonal set-coloring Ramsey numbers: for any finite
graph `G` with `m = G.edgeFinset.card ≥ 1` on `n = Fintype.card V` vertices, integers `1 ≤ s < r`
and `N`, and real parameters `0 ≤ p ≤ (r - s) / r` and `0 < y`, if
`y * s * (1 - p) ^ (m - 1) * ((n.choose 2).choose m) * (N.choose n) < Real.log y`, then
`N < diagSetRamseyNumber r s G`. -/
theorem lt_diagSetRamseyNumber_of_lll {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {r s N : ℕ} {p y : ℝ} (hm : 1 ≤ G.edgeFinset.card)
    (hs : 1 ≤ s) (hrs : s < r) (hp0 : 0 ≤ p) (hp : p ≤ ((r : ℝ) - (s : ℝ)) / (r : ℝ))
    (hy : 0 < y)
    (hlll : y * (s : ℝ) * (1 - p) ^ (G.edgeFinset.card - 1) *
      (((Fintype.card V).choose 2).choose G.edgeFinset.card : ℝ) *
      (N.choose (Fintype.card V) : ℝ) < Real.log y) :
    N < diagSetRamseyNumber r s G := by
  classical
  let n := Fintype.card V; let m := G.edgeFinset.card
  have hr : 1 ≤ r := by omega
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  have hsr_lt : (s : ℝ) < r := Nat.cast_lt.mpr hrs
  have hp1 : p ≤ 1 := hp.trans ((div_le_one hr_pos).mpr (by linarith))
  rw [lt_diagSetRamseyNumber_iff hs]; intro hR
  let P := randomColoringMeasure N r s hr p
  have _ : IsProbabilityMeasure P := isProbabilityMeasure_randomColoringMeasure N hs hrs hr hp0 hp1
  let SubsetsN := { U : Finset (Fin N) // U.card = n }
  have hcard_sub : Fintype.card SubsetsN = N.choose n := by
    have heq : Fintype.card SubsetsN = ((Finset.univ : Finset (Fin N)).powersetCard n).card := by
      rw [← Fintype.card_coe]
      exact Fintype.card_congr
        { toFun := fun U ↦ ⟨U.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, U.2⟩⟩
          invFun := fun U ↦ ⟨U.1, (Finset.mem_powersetCard.mp U.2).2⟩
          left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    rw [heq, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  let κ := N.choose n
  let equivSub : Fin κ ≃ SubsetsN := (Fintype.equivFinOfCardEq hcard_sub).symm
  let S : Fin κ → Finset (Fin N) := fun a ↦ (equivSub a).1
  let E : Fin κ → Finset (⊤ : SimpleGraph (Fin N)).edgeSet := fun a ↦ edgesInSubset (S a)
  let A : Fin κ → Set (EdgeColorFn N r s) := fun a ↦
    ⋃ i ∈ (Finset.univ : Finset (Fin r)), ⋃ F ∈ (E a).powersetCard m, monoEdgesEvent F i
  let Γ : SimpleGraph (Fin κ) :=
    { Adj := fun a b ↦ a ≠ b ∧ ¬ Disjoint (E a) (E b)
      symm := ⟨fun _ _ ⟨hne, hnd⟩ ↦ ⟨hne.symm, fun hd ↦ hnd hd.symm⟩⟩
      loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩ }
  have hΓ : IsDependencyGraph Γ A P := by
    rw [isDependencyGraph_iff_isEventDependencyDigraph]
    let Ξ : (⊤ : SimpleGraph (Fin N)).edgeSet → EdgeColorFn N r s → ColorPalette r s :=
      fun e χ ↦ χ e
    refine isEventDependencyDigraph_of_blockSigma (Ξ := Ξ) (fun e ↦ measurable_pi_apply e)
      (iIndepFun_eval_randomColoringMeasure N hs hrs hr hp0 hp1) (fun a ↦ (E a : Set _))
      (fun a ↦ ?_) (fun a b hba hnd ↦ ⟨hba.symm, Finset.disjoint_coe.not.mp hnd⟩)
    let ms := TauCeti.Probability.blockSigma Ξ (E a : Set _)
    exact finset_measurableSet_biUnion ms Finset.univ _ fun i _ ↦
      finset_measurableSet_biUnion ms ((E a).powersetCard m) _ fun F hF ↦
        measurableSet_blockSigma_monoEdgesEvent
          (Finset.coe_subset.mpr (Finset.mem_powersetCard.mp hF).1) i
  have hprob_A : ∀ a : Fin κ,
      P.real (A a) ≤ (s : ℝ) * (1 - p) ^ (m - 1) * ((n.choose 2).choose m : ℝ) := fun a ↦ by
    have hE_card : (E a).card = n.choose 2 := by rw [card_edgesInSubset, (equivSub a).2]
    have h1 : P.real (A a) ≤ ∑ i : Fin r,
        ∑ F ∈ (E a).powersetCard m, P.real (monoEdgesEvent F i) :=
      (measureReal_biUnion_finset_le Finset.univ _).trans
        (Finset.sum_le_sum fun i _ ↦ measureReal_biUnion_finset_le ((E a).powersetCard m) _)
    have hinner : ∀ i : Fin r, ∑ F ∈ (E a).powersetCard m, P.real (monoEdgesEvent F i) =
        ((n.choose 2).choose m : ℝ) *
          ((paletteMeasure r s hr p).real {C | i ∈ C.1}) ^ m := fun i ↦ by
      rw [Finset.sum_congr rfl fun F hF ↦ by
        rw [randomColoringMeasure_real_monoEdgesEvent hs hrs hr hp0 hp1,
          (Finset.mem_powersetCard.mp hF).2],
        Finset.sum_const, Finset.card_powersetCard, hE_card, nsmul_eq_mul]
    rw [Finset.sum_congr rfl fun i _ ↦ hinner i, ← Finset.mul_sum] at h1
    let c₀ := lastColor hr
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ c₀),
      paletteMeasure_real_mem_last hs hrs hr hp0 hp1] at h1
    have herase : ∑ i ∈ Finset.univ.erase c₀,
        ((paletteMeasure r s hr p).real {C | i ∈ C.1}) ^ m =
        ((r : ℝ) - 1) * (((s : ℝ) - 1 + p) / ((r : ℝ) - 1)) ^ m := by
      rw [Finset.sum_congr rfl fun i hi ↦ by
        rw [paletteMeasure_real_mem_of_ne_last hs hrs hr hp0 hp1 (Finset.mem_erase.mp hi).1],
        Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ c₀), Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hr, Nat.cast_one]
    rw [herase] at h1
    have hr1_pos : (0 : ℝ) < (r : ℝ) - 1 := by
      have : (2 : ℝ) ≤ r := by exact_mod_cast (show 2 ≤ r by omega)
      linarith
    have hfrac_le : ((s : ℝ) - 1 + p) / ((r : ℝ) - 1) ≤ 1 - p := by
      rw [div_le_iff₀ hr1_pos]; have := (le_div_iff₀ hr_pos).mp hp; linarith
    have hs1p_nonneg : 0 ≤ (s : ℝ) - 1 + p := by
      have : (1 : ℝ) ≤ s := Nat.one_le_cast.mpr hs; linarith
    have hsum_col : (1 - p) ^ m + ((r : ℝ) - 1) * (((s : ℝ) - 1 + p) / ((r : ℝ) - 1)) ^ m ≤
        (s : ℝ) * (1 - p) ^ (m - 1) := by
      have hm_split : m = (m - 1) + 1 := (Nat.sub_add_cancel hm).symm
      rw [hm_split, pow_succ, pow_succ]
      have hcancel : ((r : ℝ) - 1) *
          ((((s : ℝ) - 1 + p) / ((r : ℝ) - 1)) ^ (m - 1) *
            (((s : ℝ) - 1 + p) / ((r : ℝ) - 1))) =
          ((s : ℝ) - 1 + p) * (((s : ℝ) - 1 + p) / ((r : ℝ) - 1)) ^ (m - 1) := by field_simp
      rw [hcancel]
      have hpow_le := pow_le_pow_left₀ (div_nonneg hs1p_nonneg hr1_pos.le) hfrac_le (m - 1)
      calc (1 - p) ^ (m - 1) * (1 - p) +
              ((s : ℝ) - 1 + p) * (((s : ℝ) - 1 + p) / ((r : ℝ) - 1)) ^ (m - 1)
          ≤ (1 - p) ^ (m - 1) * (1 - p) + ((s : ℝ) - 1 + p) * (1 - p) ^ (m - 1) := by gcongr
        _ = (s : ℝ) * (1 - p) ^ (m - 1) := by ring
    exact h1.trans
      ((mul_le_mul_of_nonneg_left hsum_col (Nat.cast_nonneg _)).trans_eq (mul_comm _ _))
  have havoid_pos : 0 < P.real (⋂ a : Fin κ, (A a)ᶜ) := by
    refine lovasz_local_lemma_log hΓ (y := fun _ ↦ y) (fun _ ↦ hy) fun a ↦ ?_
    let B : ℝ := (s : ℝ) * (1 - p) ^ (m - 1) * ((n.choose 2).choose m : ℝ)
    have hB_nonneg : 0 ≤ B := by have : 0 ≤ 1 - p := sub_nonneg.mpr hp1; positivity
    have hdeg_le : (Γ.neighborFinset a).card + 1 ≤ κ := by
      rw [← Finset.card_insert_of_notMem (SimpleGraph.notMem_neighborFinset_self Γ a)]
      exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin κ)
    calc (∑ b ∈ Γ.neighborFinset a, y * P.real (A b)) + y * P.real (A a)
        ≤ (∑ _b ∈ Γ.neighborFinset a, y * B) + y * B := by
          gcongr with b; exacts [hprob_A b, hprob_A a]
      _ = (((Γ.neighborFinset a).card + 1 : ℕ) : ℝ) * (y * B) := by
          rw [Finset.sum_const, nsmul_eq_mul]; push_cast; ring
      _ ≤ (κ : ℝ) * (y * B) := by gcongr
      _ = y * (s : ℝ) * (1 - p) ^ (m - 1) * ((n.choose 2).choose m : ℝ) * (κ : ℝ) := by
          dsimp [B]; ring
      _ < Real.log y := hlll
  have hne : (⋂ a : Fin κ, (A a)ᶜ).Nonempty := by
    by_contra hempty
    have h0 : P.real (⋂ a : Fin κ, (A a)ᶜ) = 0 := by
      rw [Set.not_nonempty_iff_eq_empty.mp hempty, measureReal_empty]
    linarith
  obtain ⟨χ, hχ⟩ := hne
  obtain ⟨i, hi⟩ := isSetEdgeRamsey_iff.mp hR χ
  obtain ⟨U, hU_mem, F, hF_mem, hχF⟩ := exists_powersetCard_monoEdgesEvent_of_isContained hi
  let uSub : SubsetsN := ⟨U, (Finset.mem_powersetCard.mp hU_mem).2⟩
  let a : Fin κ := equivSub.symm uSub
  have hSa : S a = U := congrArg Subtype.val (equivSub.apply_symm_apply uSub)
  exact Set.mem_iInter.mp hχ a
    (Set.mem_biUnion (Finset.mem_univ i) (Set.mem_biUnion (by simpa [E, hSa] using hF_mem) hχF))

/-- Existence of an explicit threshold `N₁ : ℕ` above which all large-`N` inequalities in the
diagonal Local Lemma proof hold whenever `1 ≤ s`, `0 < c₃`, and `c₃ - c₁ * c₂ + 3 * n < 0`. -/
theorem exists_threshold_lll {s n : ℕ} {c₁ c₂ c₃ : ℝ} (hs : 1 ≤ s) (hc₃ : 0 < c₃)
    (hc_neg : c₃ - c₁ * c₂ + 3 * (n : ℝ) < 0) :
    ∃ N₁ : ℕ, ∀ N : ℕ, N₁ ≤ N →
      Real.exp 1 ≤ (N : ℝ) ∧
      Real.exp 1 * (n : ℝ) ≤ (N : ℝ) ^ 2 ∧
      (s : ℝ) * (N : ℝ) ^ (c₃ - c₁ * c₂ + 3 * (n : ℝ)) < c₃ * Real.log (N : ℝ) := by
  let B : ℝ := max (Real.exp 1) (max (Real.exp ((s : ℝ) / c₃)) (Real.exp 1 * (n : ℝ)))
  refine ⟨⌈B⌉₊, fun N hN ↦ ?_⟩
  have hBN : B ≤ (N : ℝ) := (Nat.le_ceil B).trans (Nat.cast_le.mpr hN)
  have hexp_le : Real.exp 1 ≤ (N : ℝ) := (le_max_left _ _).trans hBN
  have hs_exp_le : Real.exp ((s : ℝ) / c₃) ≤ (N : ℝ) :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hBN
  have hn_le : Real.exp 1 * (n : ℝ) ≤ (N : ℝ) :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hBN
  have hN_gt_one : 1 < (N : ℝ) := by linarith [Real.add_one_le_exp 1]
  refine ⟨hexp_le, by nlinarith, ?_⟩
  have hrpow_lt := Real.rpow_lt_one_of_one_lt_of_neg hN_gt_one hc_neg
  have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  have hlog_ge : (s : ℝ) / c₃ ≤ Real.log (N : ℝ) := by
    rw [← Real.log_exp ((s : ℝ) / c₃)]; exact Real.log_le_log (Real.exp_pos _) hs_exp_le
  have hs_le_log : (s : ℝ) ≤ c₃ * Real.log (N : ℝ) := by rwa [div_le_iff₀ hc₃, mul_comm] at hlog_ge
  calc (s : ℝ) * (N : ℝ) ^ (c₃ - c₁ * c₂ + 3 * (n : ℝ))
      < (s : ℝ) * 1 := by gcongr
    _ ≤ c₃ * Real.log (N : ℝ) := by linarith

/-- Diagonal set-coloring Ramsey lower bound via the Lovász Local Lemma with the proof's large-`N`
threshold made explicit: if `G` is a connected graph on `n ≥ 4` vertices with `m ≥ (n - 1).choose 2`
edges, `1 ≤ s < r`, `0 < c₁ ≤ (r - s) / r`, `0 < c₂`, and `N₀ : ℝ` satisfies
`c₂ * N₀ ^ (1 / (s * r)) * Real.log N₀ = m - 1` with `N := ⌊N₀⌋₊` meeting `Real.exp 1 ≤ N`,
`Real.exp 1 * n ≤ N ^ 2`, and `s * N ^ (c₃ - c₁ * c₂ + 3 * n) < c₃ * Real.log N`, then
`((m - 1) / (c₂ * s * r * Real.log ((m - 1) / c₂))) ^ (s * r) ≤ diagSetRamseyNumber r s G`. -/
theorem diagSetRamseyNumber_ge_of_lll_threshold {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hconn : G.Connected) (hn : 4 ≤ Fintype.card V)
    (hm : (Fintype.card V - 1).choose 2 ≤ G.edgeFinset.card) {r s : ℕ} (hs : 1 ≤ s) (hrs : s < r)
    {c₁ c₂ c₃ N₀ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hc₁_le : c₁ ≤ ((r : ℝ) - (s : ℝ)) / (r : ℝ))
    (hN_eq : c₂ * N₀ ^ (1 / ((s : ℝ) * (r : ℝ))) * Real.log N₀ = (G.edgeFinset.card : ℝ) - 1)
    (hN_exp : Real.exp 1 ≤ (⌊N₀⌋₊ : ℝ))
    (hN_sq : Real.exp 1 * (Fintype.card V : ℝ) ≤ (⌊N₀⌋₊ : ℝ) ^ 2)
    (hN_lll : (s : ℝ) * (⌊N₀⌋₊ : ℝ) ^ (c₃ - c₁ * c₂ + 3 * (Fintype.card V : ℝ)) <
      c₃ * Real.log (⌊N₀⌋₊ : ℝ)) :
    (((G.edgeFinset.card : ℝ) - 1) /
      (c₂ * (s : ℝ) * (r : ℝ) * Real.log (((G.edgeFinset.card : ℝ) - 1) / c₂))) ^
        ((s : ℝ) * (r : ℝ)) ≤ (diagSetRamseyNumber r s G : ℝ) := by
  let n := Fintype.card V; let m := G.edgeFinset.card; let N := ⌊N₀⌋₊
  change 4 ≤ n at hn; change (n - 1).choose 2 ≤ m at hm
  have hm_pos : 1 ≤ m := by
    have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨u, v, huv⟩ := exists_pair_ne V
    obtain ⟨w⟩ := hconn.preconnected u v
    cases w with
    | nil => exact (huv rfl).elim
    | @cons _ u' _ hadj _ => exact Finset.card_pos.mpr ⟨s(u, u'), G.mem_edgeFinset.mpr hadj⟩
  have hN_gt_one : 1 < (N : ℝ) := by linarith [Real.add_one_le_exp 1]
  have hN_pos : 0 < (N : ℝ) := by linarith
  have hNstar_nonneg : 0 ≤ N₀ := by
    by_contra hneg; push Not at hneg
    have hfl0 : N = 0 := Nat.floor_of_nonpos hneg.le
    rw [hfl0, Nat.cast_zero] at hN_pos; exact lt_irrefl 0 hN_pos
  have hN_le_star : (N : ℝ) ≤ N₀ := Nat.floor_le hNstar_nonneg
  have hNstar_pos : 0 < N₀ := hN_pos.trans_le hN_le_star
  have hs_rpos : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  have hr_rpos : (0 : ℝ) < r := Nat.cast_pos.mpr (by omega)
  have hsr_pos : 0 < (s : ℝ) * (r : ℝ) := by positivity
  let p : ℝ := c₁ * (N : ℝ) ^ (-(1 / ((s : ℝ) * (r : ℝ)))); let y : ℝ := (N : ℝ) ^ c₃
  have hp0 : 0 ≤ p := by positivity
  have hp_le : p ≤ ((r : ℝ) - (s : ℝ)) / (r : ℝ) := by
    have hrpow_le_one := Real.rpow_le_one_of_one_le_of_nonpos hN_gt_one.le
      (neg_nonpos.mpr (by positivity : 0 ≤ 1 / ((s : ℝ) * (r : ℝ))))
    calc p ≤ c₁ * 1 := by dsimp [p]; gcongr
      _ ≤ ((r : ℝ) - (s : ℝ)) / (r : ℝ) := by linarith
  have hy_pos : 0 < y := Real.rpow_pos_of_pos hN_pos c₃
  have hlogN_ge_one : 1 ≤ Real.log (N : ℝ) := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hN_exp
  have hlog_star_ge : Real.log (N : ℝ) ≤ Real.log N₀ := Real.log_le_log hN_pos hN_le_star
  have hpm_ge : c₁ * c₂ * Real.log (N : ℝ) ≤ p * ((m - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub hm_pos, Nat.cast_one, ← hN_eq]; dsimp [p]
    have hrpow_mono := Real.rpow_le_rpow hN_pos.le hN_le_star
      (by positivity : 0 ≤ 1 / ((s : ℝ) * (r : ℝ)))
    have hprod_ge_one : 1 ≤ (N : ℝ) ^ (-(1 / ((s : ℝ) * (r : ℝ)))) *
        N₀ ^ (1 / ((s : ℝ) * (r : ℝ))) := by
      calc (1 : ℝ) = (N : ℝ) ^ (-(1 / ((s : ℝ) * (r : ℝ)))) *
              (N : ℝ) ^ (1 / ((s : ℝ) * (r : ℝ))) := by
            rw [← Real.rpow_add hN_pos, neg_add_cancel, Real.rpow_zero]
        _ ≤ (N : ℝ) ^ (-(1 / ((s : ℝ) * (r : ℝ)))) * N₀ ^ (1 / ((s : ℝ) * (r : ℝ))) := by gcongr
    calc c₁ * c₂ * Real.log (N : ℝ) = (c₁ * c₂) * 1 * Real.log (N : ℝ) := by ring
      _ ≤ (c₁ * c₂) * ((N : ℝ) ^ (-(1 / ((s : ℝ) * (r : ℝ)))) *
            N₀ ^ (1 / ((s : ℝ) * (r : ℝ)))) * Real.log N₀ := by gcongr
      _ = c₁ * (N : ℝ) ^ (-(1 / ((s : ℝ) * (r : ℝ)))) *
            (c₂ * N₀ ^ (1 / ((s : ℝ) * (r : ℝ))) * Real.log N₀) := by ring
  have h1mp_pow : (1 - p) ^ (m - 1) ≤ (N : ℝ) ^ (-(c₁ * c₂)) := by
    have h1mp_nonneg : 0 ≤ 1 - p := by
      have : ((r : ℝ) - (s : ℝ)) / (r : ℝ) ≤ 1 := (div_le_one hr_rpos).mpr (by linarith)
      linarith
    calc (1 - p) ^ (m - 1) ≤ (Real.exp (-p)) ^ (m - 1) :=
          pow_le_pow_left₀ h1mp_nonneg (by linarith [Real.add_one_le_exp (-p)]) (m - 1)
      _ = Real.exp (-(p * ((m - 1 : ℕ) : ℝ))) := by rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ Real.exp (-(c₁ * c₂ * Real.log (N : ℝ))) := Real.exp_le_exp.mpr (neg_le_neg hpm_ge)
      _ = (N : ℝ) ^ (-(c₁ * c₂)) := by rw [Real.rpow_def_of_pos hN_pos]; congr 1; ring
  have hm_le_choose : m ≤ n.choose 2 := SimpleGraph.card_edgeFinset_le_card_choose_two
  have hchoose_m_le : ((n.choose 2).choose m : ℝ) ≤ (n : ℝ) ^ (2 * n - 2) := by
    have hpascal := choose_two_sub_one_add (show 2 ≤ n by omega)
    have hsub_le : n.choose 2 - m ≤ n - 1 := by omega
    have hn2_pos : 1 ≤ n.choose 2 := by
      have h4 := Nat.choose_le_choose 2 hn; have hc4 : (4 : ℕ).choose 2 = 6 := by decide
      omega
    have hn2_le_sq : n.choose 2 ≤ n ^ 2 := by
      rw [Nat.choose_two_right, sq]
      exact (Nat.div_le_self _ 2).trans (Nat.mul_le_mul_left n (Nat.sub_le n 1))
    have hnat : (n.choose 2).choose m ≤ n ^ (2 * n - 2) := calc
      (n.choose 2).choose m = (n.choose 2).choose (n.choose 2 - m) :=
        (Nat.choose_symm hm_le_choose).symm
      _ ≤ (n.choose 2) ^ (n.choose 2 - m) := choose_le_pow _ _
      _ ≤ (n.choose 2) ^ (n - 1) := Nat.pow_le_pow_right hn2_pos hsub_le
      _ ≤ (n ^ 2) ^ (n - 1) := Nat.pow_le_pow_left hn2_le_sq (n - 1)
      _ = n ^ (2 * n - 2) := by rw [← pow_mul]; congr 1; omega
    exact_mod_cast hnat
  have hcomb_le : (((n.choose 2).choose m : ℝ)) * (N.choose n : ℝ) ≤ (N : ℝ) ^ (3 * (n : ℝ)) := by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hn_ge_one : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr (by omega)
    have hNch := cast_choose_le_mul_exp_div_pow N n (by omega)
    calc (((n.choose 2).choose m : ℝ)) * (N.choose n : ℝ)
        ≤ (n : ℝ) ^ (2 * n - 2) * ((N : ℝ) * Real.exp 1 / (n : ℝ)) ^ n := by gcongr
      _ = ((N : ℝ) * Real.exp 1) ^ n * ((n : ℝ) ^ (n - 2) * (n : ℝ) ^ n / (n : ℝ) ^ n) := by
          rw [div_pow, show 2 * n - 2 = (n - 2) + n by omega, pow_add]; ring
      _ = ((N : ℝ) * Real.exp 1) ^ n * (n : ℝ) ^ (n - 2) := by
          rw [mul_div_cancel_right₀ _ (by positivity)]
      _ ≤ ((N : ℝ) * Real.exp 1) ^ n * (n : ℝ) ^ n :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hn_ge_one (by omega)) (by positivity)
      _ = ((N : ℝ) * Real.exp 1 * (n : ℝ)) ^ n := by rw [← mul_pow]
      _ ≤ ((N : ℝ) ^ 3) ^ n := by
          gcongr; calc (N : ℝ) * Real.exp 1 * (n : ℝ) = (N : ℝ) * (Real.exp 1 * (n : ℝ)) := by ring
            _ ≤ (N : ℝ) * (N : ℝ) ^ 2 := by gcongr
            _ = (N : ℝ) ^ 3 := by ring
      _ = (N : ℝ) ^ (3 * (n : ℝ)) := by
          rw [← pow_mul, ← Real.rpow_natCast, Nat.cast_mul, Nat.cast_ofNat]
  have hN_lt_R : N < diagSetRamseyNumber r s G := by
    refine lt_diagSetRamseyNumber_of_lll G hm_pos hs hrs hp0 hp_le hy_pos ?_
    have hprod : y * (s : ℝ) * (1 - p) ^ (m - 1) *
        (((n.choose 2).choose m : ℝ)) * (N.choose n : ℝ) ≤
        (s : ℝ) * (N : ℝ) ^ (c₃ - c₁ * c₂ + 3 * (n : ℝ)) := by
      calc y * (s : ℝ) * (1 - p) ^ (m - 1) * (((n.choose 2).choose m : ℝ)) * (N.choose n : ℝ)
          = (s : ℝ) * y * (1 - p) ^ (m - 1) *
              ((((n.choose 2).choose m : ℝ)) * (N.choose n : ℝ)) := by ring
        _ ≤ (s : ℝ) * y * (N : ℝ) ^ (-(c₁ * c₂)) * (N : ℝ) ^ (3 * (n : ℝ)) := by gcongr
        _ = (s : ℝ) * ((N : ℝ) ^ c₃ * (N : ℝ) ^ (-(c₁ * c₂)) * (N : ℝ) ^ (3 * (n : ℝ))) := by
            dsimp [y]; ring
        _ = (s : ℝ) * (N : ℝ) ^ (c₃ - c₁ * c₂ + 3 * (n : ℝ)) := by
            rw [← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos, ← sub_eq_add_neg]
    rw [Real.log_rpow hN_pos c₃]; exact hprod.trans_lt hN_lll
  have hNstar_le_R : N₀ ≤ (diagSetRamseyNumber r s G : ℝ) :=
    (Nat.lt_floor_add_one N₀).le.trans (by exact_mod_cast hN_lt_R)
  have hdiv_ge : N₀ ^ (1 / ((s : ℝ) * (r : ℝ))) ≤ ((m : ℝ) - 1) / c₂ := by
    change _ ≤ ((G.edgeFinset.card : ℝ) - 1) / c₂
    rw [← hN_eq, mul_assoc, mul_div_cancel_left₀ _ hc₂.ne']
    exact le_mul_of_one_le_right (by positivity) (hlogN_ge_one.trans hlog_star_ge)
  have hlog_div_ge : 1 / ((s : ℝ) * (r : ℝ)) * Real.log N₀ ≤ Real.log (((m : ℝ) - 1) / c₂) := by
    rw [← Real.log_rpow hNstar_pos]; exact Real.log_le_log (by positivity) hdiv_ge
  have hlog_bound : Real.log N₀ ≤ (s : ℝ) * (r : ℝ) * Real.log (((m : ℝ) - 1) / c₂) := by
    have hm1 := mul_le_mul_of_nonneg_left hlog_div_ge hsr_pos.le
    rwa [← mul_assoc, mul_one_div_cancel hsr_pos.ne', one_mul] at hm1
  have hlog_div_pos : 0 < Real.log (((m : ℝ) - 1) / c₂) :=
    (by have := hlogN_ge_one.trans hlog_star_ge; positivity :
      0 < 1 / ((s : ℝ) * (r : ℝ)) * Real.log N₀).trans_le hlog_div_ge
  have hden_pos : 0 < c₂ * (s : ℝ) * (r : ℝ) * Real.log (((m : ℝ) - 1) / c₂) := by positivity
  have hbase_le : ((m : ℝ) - 1) / (c₂ * (s : ℝ) * (r : ℝ) * Real.log (((m : ℝ) - 1) / c₂)) ≤
      N₀ ^ (1 / ((s : ℝ) * (r : ℝ))) := by
    rw [div_le_iff₀ hden_pos]
    calc (m : ℝ) - 1 = c₂ * N₀ ^ (1 / ((s : ℝ) * (r : ℝ))) * Real.log N₀ := hN_eq.symm
      _ ≤ c₂ * N₀ ^ (1 / ((s : ℝ) * (r : ℝ))) *
            ((s : ℝ) * (r : ℝ) * Real.log (((m : ℝ) - 1) / c₂)) := by gcongr
      _ = N₀ ^ (1 / ((s : ℝ) * (r : ℝ))) *
            (c₂ * (s : ℝ) * (r : ℝ) * Real.log (((m : ℝ) - 1) / c₂)) := by ring
  have hbase_nonneg : 0 ≤ ((m : ℝ) - 1) /
      (c₂ * (s : ℝ) * (r : ℝ) * Real.log (((m : ℝ) - 1) / c₂)) := by
    have hm1_nonneg : 0 ≤ (m : ℝ) - 1 := by
      have : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm_pos; linarith
    positivity
  calc (((m : ℝ) - 1) /
          (c₂ * (s : ℝ) * (r : ℝ) * Real.log (((m : ℝ) - 1) / c₂))) ^ ((s : ℝ) * (r : ℝ))
      ≤ (N₀ ^ (1 / ((s : ℝ) * (r : ℝ)))) ^ ((s : ℝ) * (r : ℝ)) :=
        Real.rpow_le_rpow hbase_nonneg hbase_le hsr_pos.le
    _ = N₀ := by rw [← Real.rpow_mul hNstar_pos.le, one_div_mul_cancel hsr_pos.ne', Real.rpow_one]
    _ ≤ (diagSetRamseyNumber r s G : ℝ) := hNstar_le_R

/-- Joint non-vacuity witness on `G = (⊤ : SimpleGraph (Fin 200))` (`r = 2`, `s = 1`,
`c₁ = 1 / 2`, `c₂ = 1210`, `c₃ = 1`) confirming that all hypotheses of
`diagSetRamseyNumber_ge_of_lll_threshold` are simultaneously inhabited on a connected graph. -/
theorem exists_witness_lll_threshold :
    let G : SimpleGraph (Fin 200) := ⊤
    G.Connected ∧ 4 ≤ Fintype.card (Fin 200) ∧
      (Fintype.card (Fin 200) - 1).choose 2 ≤ G.edgeFinset.card ∧
      ∃ N₀ : ℝ, ⌊N₀⌋₊ = 25 ∧
        (1210 : ℝ) * N₀ ^ (1 / ((1 : ℝ) * (2 : ℝ))) * Real.log N₀ = (G.edgeFinset.card : ℝ) - 1 ∧
        Real.exp 1 ≤ (⌊N₀⌋₊ : ℝ) ∧
        Real.exp 1 * (Fintype.card (Fin 200) : ℝ) ≤ (⌊N₀⌋₊ : ℝ) ^ 2 ∧
        (1 : ℝ) * (⌊N₀⌋₊ : ℝ) ^ ((1 : ℝ) - (1 / 2 : ℝ) * 1210 +
          3 * (Fintype.card (Fin 200) : ℝ)) < (1 : ℝ) * Real.log (⌊N₀⌋₊ : ℝ) := by
  let G : SimpleGraph (Fin 200) := ⊤
  have hconn : G.Connected := SimpleGraph.connected_top
  have hcard : Fintype.card (Fin 200) = 200 := Fintype.card_fin 200
  have hedges : G.edgeFinset.card = 19900 := by
    rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two, hcard]; norm_num [Nat.choose_two_right]
  refine ⟨hconn, by rw [hcard]; norm_num,
    by rw [hcard, hedges]; norm_num [Nat.choose_two_right], ?_⟩
  let f : ℝ → ℝ := fun x ↦ 1210 * x ^ (1 / ((1 : ℝ) * (2 : ℝ))) * Real.log x
  have hf_cont : ContinuousOn f (Set.Icc 25 26) :=
    ContinuousOn.mul (ContinuousOn.mul continuousOn_const
      (ContinuousOn.rpow_const continuousOn_id fun x hx ↦ Or.inl (by linarith [hx.1])))
      (Real.continuousOn_log.mono fun x hx ↦ ne_of_gt (by linarith [hx.1]))
  have hf25_lt : f 25 < 19899 := by
    have h25_rpow : (25 : ℝ) ^ (1 / ((1 : ℝ) * (2 : ℝ))) = 5 := by
      rw [show (25 : ℝ) = (5 : ℝ) ^ 2 by norm_num, ← Real.rpow_natCast (5 : ℝ),
        ← Real.rpow_mul (by norm_num)]; norm_num
    have hlog25_lt : Real.log 25 < 82 / 25 := by
      have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 41 / 25) 5
      have hgt5 : (5 : ℝ) < ∑ i ∈ Finset.range 5, (41 / 25 : ℝ) ^ i / (i.factorial : ℝ) := by
        norm_num [Finset.sum_range_succ, Nat.factorial]
      have hexp25 : (25 : ℝ) < Real.exp (82 / 25) := by
        calc (25 : ℝ) = (5 : ℝ) ^ 2 := by norm_num
          _ < (Real.exp (41 / 25)) ^ 2 :=
            pow_lt_pow_left₀ (hgt5.trans_le hsum) (by norm_num) (by decide)
          _ = Real.exp (82 / 25) := by
            rw [← Real.exp_nat_mul, show (2 : ℕ) * (41 / 25 : ℝ) = 82 / 25 by norm_num]
      rw [← Real.log_exp (82 / 25)]; exact Real.log_lt_log (by norm_num) hexp25
    dsimp [f]; rw [h25_rpow]; linarith
  have hf26_gt : 19899 < f 26 := by
    have h26_rpow : (5099 / 1000 : ℝ) < (26 : ℝ) ^ (1 / ((1 : ℝ) * (2 : ℝ))) := by
      rw [show (5099 / 1000 : ℝ) = ((5099 / 1000 : ℝ) ^ 2) ^ (1 / ((1 : ℝ) * (2 : ℝ))) by
        rw [← Real.rpow_natCast (_ / _), ← Real.rpow_mul (by norm_num)]; norm_num]
      exact Real.rpow_lt_rpow (by norm_num) (by norm_num) (by norm_num)
    have hlog26_gt : (42 / 13 : ℝ) < Real.log 26 := by
      have h1 : (64 / 65 : ℝ) ≤ Real.exp (-(1 / 65 : ℝ)) := by
        linarith [Real.add_one_le_exp (-(1 / 65 : ℝ))]
      have h2 := pow_le_pow_left₀ (by norm_num) h1 210
      rw [← Real.exp_nat_mul, show (210 : ℕ) * -(1 / 65 : ℝ) = -(42 / 13) by norm_num,
        Real.exp_neg] at h2
      have hpow210 : (65 / 64 : ℝ) ^ 210 < 26 := by
        have hp35 : (65 / 64 : ℝ) ^ 35 < 1721 / 1000 := by norm_num
        calc (65 / 64 : ℝ) ^ 210 = ((65 / 64 : ℝ) ^ 35) ^ 6 := by rw [← pow_mul]
          _ < (1721 / 1000 : ℝ) ^ 6 := pow_lt_pow_left₀ hp35 (by norm_num) (by decide)
          _ < 26 := by norm_num
      have hinv_lt : (26 : ℝ)⁻¹ < (64 / 65 : ℝ) ^ 210 := by
        rw [show (64 / 65 : ℝ) ^ 210 = ((65 / 64 : ℝ) ^ 210)⁻¹ by rw [← inv_pow]; norm_num]
        exact inv_strictAnti₀ (by positivity) hpow210
      rw [← Real.log_exp (42 / 13)]
      exact Real.log_lt_log (Real.exp_pos _)
        ((inv_lt_inv₀ (by norm_num) (Real.exp_pos _)).mp (hinv_lt.trans_le h2))
    dsimp [f]
    have : (0 : ℝ) < (26 : ℝ) ^ (1 / ((1 : ℝ) * (2 : ℝ))) := by positivity
    nlinarith
  obtain ⟨N₀, hN_Icc, hN_eq⟩ := intermediate_value_Icc (by norm_num : (25 : ℝ) ≤ 26) hf_cont
    ⟨hf25_lt.le, hf26_gt.le⟩
  have hN_lt_26 : N₀ < 26 := lt_of_le_of_ne hN_Icc.2 fun heq ↦ by rw [heq] at hN_eq; linarith
  have hfloor : ⌊N₀⌋₊ = 25 := (Nat.floor_eq_iff (by linarith [hN_Icc.1])).mpr
    ⟨by norm_num; exact hN_Icc.1, by norm_num; exact hN_lt_26⟩
  have hexp_lt3 := exp_one_lt_three
  refine ⟨N₀, hfloor, ?_, by rw [hfloor]; push_cast; linarith,
    by rw [hcard, hfloor]; push_cast; linarith, ?_⟩
  · rw [hedges]; push_cast
    have hf_eq : (1210 : ℝ) * N₀ ^ (1 / ((1 : ℝ) * (2 : ℝ))) * Real.log N₀ = 19899 := hN_eq
    linarith
  · rw [hcard, hfloor]; push_cast; rw [show (1 : ℝ) - 1 / 2 * 1210 + 3 * 200 = -4 by norm_num]
    have hrpow_lt_one : (25 : ℝ) ^ (-4 : ℝ) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
    have hlog25_gt_one : 1 < Real.log 25 := by
      rw [← Real.log_exp 1]; exact Real.log_lt_log (Real.exp_pos 1) (by linarith)
    linarith

/-! ### 4. General Multicolor Set-Coloring Ramsey Lower Bound -/

/-- General multicolor set-coloring Ramsey lower bound: for `1 ≤ s < r` and any family
`G : ∀ i : Fin r, SimpleGraph (W i)` on finite nonempty vertex types `W i`, with
`m = min_i |E(G_i)|`, `n = min_i |V(G_i)|`, and `n' = max_i |V(G_i)|`,
`(n ^ (n / n') / e) * ((r / s) ^ m * ((2 m) ^ m / ∑ i, (e * n_i ^ 2) ^ m_i)) ^ (1 / n') ≤
setRamseyNumber r s G`. -/
theorem le_setRamseyNumber_general_lower_bound {r s : ℕ} (hs : 1 ≤ s) (hrs : s < r)
    {W : Fin r → Type*} [∀ i, Fintype (W i)] [∀ i, Nonempty (W i)]
    (G : ∀ i, SimpleGraph (W i)) [∀ i, DecidableRel (G i).Adj] :
    let h0 : (Finset.univ : Finset (Fin r)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    let m := Finset.univ.inf' h0 (fun i ↦ (G i).edgeFinset.card)
    let n := Finset.univ.inf' h0 (fun i ↦ Fintype.card (W i))
    let n' := Finset.univ.sup' h0 (fun i ↦ Fintype.card (W i))
    (n : ℝ) ^ ((n : ℝ) / (n' : ℝ)) / Real.exp 1 *
      (((r : ℝ) / (s : ℝ)) ^ m *
        ((2 * (m : ℝ)) ^ m /
          ∑ i : Fin r, (Real.exp 1 * (Fintype.card (W i) : ℝ) ^ 2) ^ (G i).edgeFinset.card)) ^
        ((1 : ℝ) / (n' : ℝ)) ≤ (setRamseyNumber r s G : ℝ) := by
  intro h0 m n n'; let N := setRamseyNumber r s G
  have hcard_pos : ∀ i : Fin r, 1 ≤ Fintype.card (W i) := fun _ ↦ Fintype.card_pos
  have hn_pos : 1 ≤ n := (Finset.le_inf'_iff h0 _).mpr fun i _ ↦ hcard_pos i
  have hn_le_card : ∀ i : Fin r, n ≤ Fintype.card (W i) := fun i ↦
    Finset.inf'_le _ (Finset.mem_univ i)
  have hcard_le_n' : ∀ i : Fin r, Fintype.card (W i) ≤ n' := fun i ↦
    Finset.le_sup' (fun j ↦ Fintype.card (W j)) (Finset.mem_univ i)
  have hn_le_n' : n ≤ n' := (hn_le_card ⟨0, by omega⟩).trans (hcard_le_n' ⟨0, by omega⟩)
  have hn'_pos : 1 ≤ n' := hn_pos.trans hn_le_n'
  have hn_le_N : n ≤ N := by
    have hlt := lt_setRamseyNumber_of_card_lt (N := n - 1) hs hrs.le G fun i ↦ by
      have := hn_le_card i; omega
    omega
  have hN_pos : 1 ≤ N := hn_pos.trans hn_le_N
  let Ssum : ℝ := ∑ i : Fin r, (Real.exp 1 * (Fintype.card (W i) : ℝ) ^ 2) ^ (G i).edgeFinset.card
  have hSsum_pos : 0 < Ssum := Finset.sum_pos (fun i _ ↦ by
    have : (0 : ℝ) < Fintype.card (W i) := Nat.cast_pos.mpr (hcard_pos i); positivity) h0
  by_contra hlt; push Not at hlt
  rcases Nat.eq_zero_or_pos m with hm0 | hm_pos
  · obtain ⟨i₀, -, hi₀⟩ := Finset.exists_mem_eq_inf' h0 (fun i ↦ (G i).edgeFinset.card)
    have hSsum_ge_one : 1 ≤ Ssum := by
      have hle := Finset.single_le_sum
        (f := fun i : Fin r ↦ (Real.exp 1 * (Fintype.card (W i) : ℝ) ^ 2) ^ (G i).edgeFinset.card)
        (fun i _ ↦ by positivity) (Finset.mem_univ i₀)
      rwa [show (G i₀).edgeFinset.card = 0 by omega, pow_zero] at hle
    have hrpow_le_one : (((r : ℝ) / (s : ℝ)) ^ m * ((2 * (m : ℝ)) ^ m / Ssum)) ^
        ((1 : ℝ) / (n' : ℝ)) ≤ 1 := by
      rw [hm0, pow_zero, pow_zero, one_mul]
      exact Real.rpow_le_one (by positivity) ((div_le_one hSsum_pos).mpr hSsum_ge_one)
        (by positivity)
    have hnn'_le : (n : ℝ) ^ ((n : ℝ) / (n' : ℝ)) ≤ (n : ℝ) := by
      have hn'_rpos : (0 : ℝ) < n' := Nat.cast_pos.mpr hn'_pos
      exact (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hn_pos)
        ((div_le_one hn'_rpos).mpr (Nat.cast_le.mpr hn_le_n'))).trans_eq (Real.rpow_one _)
    have hdiv_lt_n : (n : ℝ) ^ ((n : ℝ) / (n' : ℝ)) / Real.exp 1 < (n : ℝ) := by
      have hn_rpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
      have hexp_gt_one : 1 < Real.exp 1 := by linarith [Real.add_one_le_exp 1]
      calc (n : ℝ) ^ ((n : ℝ) / (n' : ℝ)) / Real.exp 1 ≤ (n : ℝ) / Real.exp 1 := by gcongr
        _ < (n : ℝ) / 1 := div_lt_div_of_pos_left hn_rpos one_pos hexp_gt_one
        _ = (n : ℝ) := div_one _
    have hRHS_lt_n : (n : ℝ) ^ ((n : ℝ) / (n' : ℝ)) / Real.exp 1 *
        (((r : ℝ) / (s : ℝ)) ^ m * ((2 * (m : ℝ)) ^ m / Ssum)) ^ ((1 : ℝ) / (n' : ℝ)) < (n : ℝ) :=
      (mul_le_mul_of_nonneg_left hrpow_le_one (by positivity)).trans_lt (by linarith)
    have hn_le_Nr : (n : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hn_le_N
    linarith
  · have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hs
    have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr (by omega)
    have hsr_lt : (s : ℝ) < r := Nat.cast_lt.mpr hrs
    have hone_le_sum := one_le_sum_of_isSetEdgeRamsey hs hrs G
      (isSetEdgeRamsey_top_setRamseyNumber hs G)
    have hterm_bound : ∀ i : Fin r,
        (N.choose (Fintype.card (W i)) : ℝ) *
          (((Fintype.card (W i)).choose 2).choose (G i).edgeFinset.card : ℝ) *
          ((s : ℝ) / (r : ℝ)) ^ (G i).edgeFinset.card ≤
        ((s : ℝ) / (r : ℝ)) ^ m * (((N : ℝ) * Real.exp 1) ^ n' / (n : ℝ) ^ n) *
          ((Real.exp 1 * (Fintype.card (W i) : ℝ) ^ 2) ^ (G i).edgeFinset.card /
            (2 * (m : ℝ)) ^ m) := fun i ↦ by
      let ni := Fintype.card (W i); let mi := (G i).edgeFinset.card
      have hm_le_mi : m ≤ mi := Finset.inf'_le _ (Finset.mem_univ i)
      have hmi_pos : 1 ≤ mi := hm_pos.trans_le hm_le_mi
      have hNe_ge_one : 1 ≤ (N : ℝ) * Real.exp 1 := by
        have h1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN_pos
        have h2 : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
        nlinarith
      have h1 : (N.choose ni : ℝ) ≤ ((N : ℝ) * Real.exp 1) ^ n' / (n : ℝ) ^ n := by
        calc (N.choose ni : ℝ) ≤ ((N : ℝ) * Real.exp 1 / (ni : ℝ)) ^ ni :=
              cast_choose_le_mul_exp_div_pow N ni (hcard_pos i)
          _ = ((N : ℝ) * Real.exp 1) ^ ni / (ni : ℝ) ^ ni := div_pow _ _ _
          _ ≤ ((N : ℝ) * Real.exp 1) ^ n' / (n : ℝ) ^ n :=
              div_le_div₀ (by positivity) (pow_le_pow_right₀ hNe_ge_one (hcard_le_n' i))
                (by have : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos; positivity)
                ((pow_le_pow_right₀ (Nat.one_le_cast.mpr hn_pos) (hn_le_card i)).trans
                  (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (hn_le_card i)) ni))
      have h2 : ((ni.choose 2).choose mi : ℝ) ≤
          (Real.exp 1 * (ni : ℝ) ^ 2) ^ mi / (2 * (m : ℝ)) ^ m := by
        have hni2_le : (ni.choose 2 : ℝ) ≤ (ni : ℝ) ^ 2 / 2 := by
          rw [cast_choose_two_eq]; have : (0 : ℝ) ≤ ni := Nat.cast_nonneg ni; linarith
        have h2m_ge : 1 ≤ 2 * (m : ℝ) := by
          have : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm_pos; linarith
        calc ((ni.choose 2).choose mi : ℝ)
            ≤ ((ni.choose 2 : ℝ) * Real.exp 1 / (mi : ℝ)) ^ mi :=
              cast_choose_le_mul_exp_div_pow _ mi hmi_pos
          _ ≤ (((ni : ℝ) ^ 2 / 2) * Real.exp 1 / (mi : ℝ)) ^ mi := by gcongr
          _ = (Real.exp 1 * (ni : ℝ) ^ 2) ^ mi / (2 * (mi : ℝ)) ^ mi := by
              rw [← div_pow]; congr 1; ring
          _ ≤ (Real.exp 1 * (ni : ℝ) ^ 2) ^ mi / (2 * (m : ℝ)) ^ m :=
              div_le_div_of_nonneg_left (by positivity)
                (by have : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos; positivity)
                ((pow_le_pow_right₀ h2m_ge hm_le_mi).trans (by gcongr))
      have h3 := pow_le_pow_of_le_one (by positivity : 0 ≤ (s : ℝ) / (r : ℝ))
        ((div_le_one hr_pos).mpr hsr_lt.le) hm_le_mi
      calc (N.choose ni : ℝ) * ((ni.choose 2).choose mi : ℝ) * ((s : ℝ) / (r : ℝ)) ^ mi
          ≤ (((N : ℝ) * Real.exp 1) ^ n' / (n : ℝ) ^ n) *
              ((Real.exp 1 * (ni : ℝ) ^ 2) ^ mi / (2 * (m : ℝ)) ^ m) *
              ((s : ℝ) / (r : ℝ)) ^ m := by gcongr
        _ = ((s : ℝ) / (r : ℝ)) ^ m * (((N : ℝ) * Real.exp 1) ^ n' / (n : ℝ) ^ n) *
              ((Real.exp 1 * (ni : ℝ) ^ 2) ^ mi / (2 * (m : ℝ)) ^ m) := by ring
    have hone_le_formula : (1 : ℝ) ≤
        ((s : ℝ) / (r : ℝ)) ^ m * (((N : ℝ) * Real.exp 1) ^ n' / (n : ℝ) ^ n) *
          (Ssum / (2 * (m : ℝ)) ^ m) := by
      have hsum := hone_le_sum.trans (Finset.sum_le_sum fun i _ ↦ hterm_bound i)
      rwa [← Finset.mul_sum, ← Finset.sum_div] at hsum
    let A : ℝ := ((r : ℝ) / (s : ℝ)) ^ m * ((2 * (m : ℝ)) ^ m / Ssum)
    have hm_rpos : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
    have hn_rpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
    have hn'_rpos : (0 : ℝ) < n' := Nat.cast_pos.mpr hn'_pos
    have hA_pos : 0 < A := by positivity
    have hNe_lt : (N : ℝ) * Real.exp 1 < (n : ℝ) ^ ((n : ℝ) / (n' : ℝ)) *
        A ^ ((1 : ℝ) / (n' : ℝ)) := by
      have hm1 := mul_lt_mul_of_pos_right hlt (Real.exp_pos 1)
      rwa [show (n : ℝ) ^ ((n : ℝ) / (n' : ℝ)) / Real.exp 1 * A ^ ((1 : ℝ) / (n' : ℝ)) *
        Real.exp 1 = (n : ℝ) ^ ((n : ℝ) / (n' : ℝ)) * A ^ ((1 : ℝ) / (n' : ℝ)) by
          have := (Real.exp_pos 1).ne'; field_simp] at hm1
    have hpow_lt : ((N : ℝ) * Real.exp 1) ^ n' < (n : ℝ) ^ n * A := by
      refine (pow_lt_pow_left₀ hNe_lt (by positivity) (Nat.pos_iff_ne_zero.mp hn'_pos)).trans_eq ?_
      rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ _), ← Real.rpow_mul hn_rpos.le,
        div_mul_cancel₀ _ hn'_rpos.ne', Real.rpow_natCast, ← Real.rpow_natCast (A ^ _),
        ← Real.rpow_mul hA_pos.le, one_div_mul_cancel hn'_rpos.ne', Real.rpow_one]
    have hformula_lt_one : ((s : ℝ) / (r : ℝ)) ^ m * (((N : ℝ) * Real.exp 1) ^ n' / (n : ℝ) ^ n) *
        (Ssum / (2 * (m : ℝ)) ^ m) < 1 := by
      have hdiv : ((N : ℝ) * Real.exp 1) ^ n' / ((n : ℝ) ^ n * A) < 1 :=
        (div_lt_one (by positivity)).mpr hpow_lt
      have heq : ((s : ℝ) / (r : ℝ)) ^ m * (((N : ℝ) * Real.exp 1) ^ n' / (n : ℝ) ^ n) *
          (Ssum / (2 * (m : ℝ)) ^ m) = ((N : ℝ) * Real.exp 1) ^ n' / ((n : ℝ) ^ n * A) := by
        dsimp [A]
        have hs_ne := hs_pos.ne'; have hr_ne := hr_pos.ne'
        have hm_ne : (2 * (m : ℝ)) ^ m ≠ 0 := by positivity
        have hS_ne := hSsum_pos.ne'; have hn_ne : (n : ℝ) ^ n ≠ 0 := by positivity
        field_simp; rw [← mul_pow]; field_simp; exact one_pow m
      rwa [heq]
    linarith

end Papers.arxiv_2505_20652
