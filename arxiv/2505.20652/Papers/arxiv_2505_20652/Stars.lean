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

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Star
public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2505_20652.Defs

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Papers.arxiv_2505_20652.Factorization

/-!
# Set-Coloring Ramsey Numbers of Stars

This module formalizes under standard Lean axioms the general upper and lower bounds, equitable
palette-family constructions, sharpness witnesses, and exact multicolor evaluations for set-coloring
Ramsey numbers of star graphs $K_{1, m}$ (`SimpleGraph.starGraph (0 : Fin (m + 1))`) from
Section 2.2 of Mengya He and Yaping Mao, *On the set-coloring Ramsey numbers of graphs*
(`arXiv:2505.20652v1`):

1. **General star upper bound**: degree double-counting at a single vertex yields
   $$\mathrm{R}_{r, s}(K_{1, n_1}, \ldots, K_{1, n_r}) \leq
     \left\lceil \frac{\sum_{i = 1}^r n_i - r + 1}{s} \right\rceil + 1$$
   for all $1 \leq s$ and $n_i \geq 1$.
2. **Equitable $s$-subset palette families and general star lower bound**: both the column-wise
   cyclic family of $M = \lfloor (r n_1 - r) / s \rfloor$ $s$-subsets of `Fin r` and, when
   $M \leq \binom{r}{s}$, an injective family of $M$ pairwise distinct $s$-subsets with exact
   element multiplicities $n_1 - 1$ (on the first $r - p$ colors) and $n_1 - 2$ (on the remaining
   $p = r n_1 - r - s M$ colors); coloring an edge-partition of $K_M$ into $M$ matchings yields
   $$\left\lfloor \frac{r n_1 - r}{s} \right\rfloor + 1 \leq
     \mathrm{R}_{r, s}(K_{1, n_1}, \ldots, K_{1, n_r}).$$
3. **Sharpness of the upper bound and exact $(3, 2)$-evaluations**: $\mathrm{R}_{3, 2}(K_{1, 3},
   K_{1, 3}, K_{1, 3}) = 5$ (attaining the upper bound under all hypotheses of the two-sided star
   theorem via the $1$-factorization of $K_4$) and $\mathrm{R}_{3, 2}(K_{1, 2}, K_{1, n},
   K_{1, n}) = n + 1$ for all $n \geq 2$.

## Main declarations

- `Papers.arxiv_2505_20652.setRamseyNumber_starGraph_le`: general upper bound on
  $\mathrm{R}_{r, s}(K_{1, n_1}, \ldots, K_{1, n_r})$ for $1 \leq s$ and $n_i \geq 1$.
- `Papers.arxiv_2505_20652.exists_balanced_colorPalette_family`,
  `Papers.arxiv_2505_20652.exists_injective_balanced_colorPalette_family`: existence of an
  $M$-element family (and, when $M \leq \binom{r}{s}$, a family of $M$ pairwise distinct subsets)
  in `ColorPalette r s` with exact color multiplicities $n_0 - 1$ and $n_0 - 2$.
- `Papers.arxiv_2505_20652.le_setRamseyNumber_starGraph`: general matching-decomposition lower
  bound $\lfloor (r n_1 - r) / s \rfloor + 1 \leq
  \mathrm{R}_{r, s}(K_{1, n_1}, \ldots, K_{1, n_r})$.
- `Papers.arxiv_2505_20652.setRamseyNumber_starGraph_bounds`: combined two-sided bounds for stars
  under $1 \leq s < r$, $3 \leq n_1 \leq \cdots \leq n_r$, and
  $\lfloor (r n_1 - r) / s \rfloor \leq \binom{r}{s}$.
- `Papers.arxiv_2505_20652.setRamseyNumber_starGraph_three_two_three`,
  `Papers.arxiv_2505_20652.exists_sharp_setRamseyNumber_starGraph_upper_bound`: exact evaluation
  $\mathrm{R}_{3, 2}(K_{1, 3}, K_{1, 3}, K_{1, 3}) = 5$ witnessing sharpness of the upper bound.
- `Papers.arxiv_2505_20652.setRamseyNumber_starGraph_two_n_n`,
  `Papers.arxiv_2505_20652.setRamseyNumber_starGraph_two_n_n_eq_upper_bound`: exact formula
  $\mathrm{R}_{3, 2}(K_{1, 2}, K_{1, n}, K_{1, n}) = n + 1$ for $n \geq 2$.

## Source correspondence

Source file: `main.tex` (`arXiv:2505.20652v1`):

- Section 2.2, Theorem 2.9 (`\label{S1}`, lines 358–420) and Fact 2 (lines 377–414):
  `setRamseyNumber_starGraph_le`, `exists_balanced_colorPalette_family`,
  `exists_injective_balanced_colorPalette_family`, `le_setRamseyNumber_starGraph`,
  `setRamseyNumber_starGraph_bounds`, `setRamseyNumber_starGraph_three_two_three`,
  `exists_sharp_setRamseyNumber_starGraph_upper_bound`.
- Section 2.2, Proposition 2.1 (`\label{S2}`, lines 441–450):
  `setRamseyNumber_starGraph_two_n_n`, `setRamseyNumber_starGraph_two_n_n_eq_upper_bound`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators SimpleGraph

namespace Papers.arxiv_2505_20652

/-! ### 1. Star Containment Characterization and General Upper Bound -/

private lemma starGraph_isContained_iff_exists_degree_ge {V : Type*} [Fintype V]
    {H : SimpleGraph V} [DecidableRel H.Adj] (m : ℕ) :
    SimpleGraph.starGraph (0 : Fin (m + 1)) ⊑ H ↔ ∃ v : V, m ≤ H.degree v := by
  classical
  constructor
  · rintro ⟨f⟩
    refine ⟨f 0, ?_⟩
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    calc
      m = (Finset.univ : Finset (Fin m)).card := (Finset.card_fin m).symm
      _ ≤ (H.neighborFinset (f 0)).card := by
        refine Finset.card_le_card_of_injOn (fun k : Fin m ↦ f k.succ) (fun k _ ↦ ?_)
          (fun _ _ _ _ h ↦ Fin.succ_injective m (f.injective h))
        rw [Finset.mem_coe, H.mem_neighborFinset]
        exact f.toHom.map_adj (SimpleGraph.starGraph_center_adj (Fin.succ_ne_zero k).symm)
  · rintro ⟨v, hv⟩
    obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq
      (show m ≤ (H.neighborFinset v).card by rwa [SimpleGraph.card_neighborFinset_eq_degree])
    let eS : Fin m ≃ S := (Fintype.equivFinOfCardEq (by simp [hScard])).symm
    let g : Fin (m + 1) → V := fun x ↦
      if hx : x.val = 0 then v else (eS ⟨x.val - 1, by omega⟩).1
    have hg_inj : Function.Injective g := fun a b hab ↦ by
      dsimp only [g] at hab
      split_ifs at hab with ha hb hb
      · exact Fin.ext (ha.trans hb.symm)
      · exact (H.loopless.irrefl v ((H.mem_neighborFinset v _).mp (hab ▸ hSsub (eS _).2))).elim
      · exact (H.loopless.irrefl v
          ((H.mem_neighborFinset v _).mp (hab.symm ▸ hSsub (eS _).2))).elim
      · have hval : a.val - 1 = b.val - 1 := congrArg Fin.val (eS.injective (Subtype.ext hab))
        exact Fin.ext (by omega)
    refine ⟨⟨⟨g, fun {a b} hab ↦ ?_⟩, hg_inj⟩⟩
    rcases SimpleGraph.starGraph_adj.mp hab with ⟨hne, rfl | rfl⟩
    · have hb0 : b.val ≠ 0 := fun h ↦ hne (Fin.ext h.symm)
      simp only [g, Fin.val_zero, ↓reduceDIte, hb0]
      exact (H.mem_neighborFinset v _).mp (hSsub (eS _).2)
    · have ha0 : a.val ≠ 0 := fun h ↦ hne (Fin.ext h)
      simp only [g, Fin.val_zero, ↓reduceDIte, ha0]
      exact ((H.mem_neighborFinset v _).mp (hSsub (eS _).2)).symm

/-- Degree double-counting upper bound for set-coloring Ramsey numbers of stars: for `1 ≤ s`
and `n : Fin r → ℕ` with `1 ≤ n i` for every `i`, the Ramsey number
$\mathrm{R}_{r, s}(K_{1, n_1}, \ldots, K_{1, n_r})$ is at most
`⌈((∑ i, (n i : ℝ)) - r + 1) / s⌉₊ + 1`. -/
theorem setRamseyNumber_starGraph_le {r s : ℕ} (hs : 1 ≤ s)
    (n : Fin r → ℕ) (hn : ∀ i, 1 ≤ n i) :
    setRamseyNumber r s (fun i ↦ SimpleGraph.starGraph (0 : Fin (n i + 1))) ≤
      ⌈((∑ i : Fin r, (n i : ℝ)) - (r : ℝ) + 1) / (s : ℝ)⌉₊ + 1 := by
  set K := ⌈((∑ i : Fin r, (n i : ℝ)) - (r : ℝ) + 1) / (s : ℝ)⌉₊
  rw [setRamseyNumber_le_iff hs, isSetEdgeRamsey_iff]
  intro χ
  by_contra hnone
  rw [not_exists] at hnone
  let v : Fin (K + 1) := 0
  have hdeg_le : ∀ i : Fin r, (colorGraph χ i).degree v ≤ n i - 1 := fun i ↦ by
    have hnot : ¬ ∃ w : Fin (K + 1), n i ≤ (colorGraph χ i).degree w :=
      (starGraph_isContained_iff_exists_degree_ge (n i)).not.mp (hnone i)
    push Not at hnot
    have hv := hnot v
    omega
  have hsum_le : ∑ i : Fin r, (colorGraph χ i).degree v ≤ ∑ i : Fin r, (n i - 1) :=
    Finset.sum_le_sum fun i _ ↦ hdeg_le i
  have htop_deg : (⊤ : SimpleGraph (Fin (K + 1))).degree v = K := by simp
  rw [sum_degree_colorGraph χ v, htop_deg] at hsum_le
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
  have hceil : ((∑ i : Fin r, (n i : ℝ)) - (r : ℝ) + 1) / (s : ℝ) ≤ (K : ℝ) :=
    Nat.le_ceil _
  have hmul : (∑ i : Fin r, (n i : ℝ)) - (r : ℝ) + 1 ≤ (K : ℝ) * (s : ℝ) :=
    (div_le_iff₀ hs_pos).mp hceil
  have hcast_le : ((s * K : ℕ) : ℝ) ≤ ((∑ i : Fin r, (n i - 1) : ℕ) : ℝ) := by
    exact_mod_cast hsum_le
  have hrhs : ((∑ i : Fin r, (n i - 1) : ℕ) : ℝ) = (∑ i : Fin r, (n i : ℝ)) - (r : ℝ) := by
    rw [Nat.cast_sum]
    calc
      ∑ i : Fin r, ((n i - 1 : ℕ) : ℝ) = ∑ i : Fin r, ((n i : ℝ) - 1) :=
        Finset.sum_congr rfl fun i _ ↦ (Nat.cast_sub (hn i)).trans (by rw [Nat.cast_one])
      _ = (∑ i : Fin r, (n i : ℝ)) - (r : ℝ) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_one]
  rw [Nat.cast_mul, hrhs] at hcast_le
  linarith

/-! ### 2. Balanced Palette Families and Matching-Partition Lower Bounds -/

private lemma add_mod_eq_inj {r s a t₁ t₂ : ℕ} (hrs : s ≤ r) (ht₁ : t₁ < s) (ht₂ : t₂ < s)
    (heq : (a + t₁) % r = (a + t₂) % r) : t₁ = t₂ := by
  have hd₁ := Nat.div_add_mod (a + t₁) r
  have hd₂ := Nat.div_add_mod (a + t₂) r
  set q₁ := (a + t₁) / r
  set q₂ := (a + t₂) / r
  have hq : q₁ = q₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hm : r * (q₁ + 1) ≤ r * q₂ := Nat.mul_le_mul_left r hlt
      rw [Nat.mul_add, mul_one] at hm
      omega
    · have hm : r * (q₂ + 1) ≤ r * q₁ := Nat.mul_le_mul_left r hgt
      rw [Nat.mul_add, mul_one] at hm
      omega
  rw [hq, heq] at hd₁
  have hsum : a + t₁ = a + t₂ := hd₁.symm.trans hd₂
  omega

private def cyclicColorPalette {r s : ℕ} (hs : 1 ≤ s) (hrs : s ≤ r) (M : ℕ) (j : Fin M) :
    ColorPalette r s :=
  let hr_pos : 0 < r := Nat.lt_of_lt_of_le hs hrs
  let f : Fin s → Fin r := fun t ↦ ⟨(j.val * s + t.val) % r, Nat.mod_lt _ hr_pos⟩
  have hf_inj : Function.Injective f := fun t₁ t₂ h ↦
    Fin.ext (add_mod_eq_inj hrs t₁.isLt t₂.isLt (congrArg Fin.val h))
  ⟨Finset.univ.image f, by rw [Finset.card_image_of_injective _ hf_inj, Finset.card_fin]⟩

private lemma mem_cyclicColorPalette_iff {r s : ℕ} (hs : 1 ≤ s) (hrs : s ≤ r) {M : ℕ}
    (j : Fin M) (i : Fin r) :
    i ∈ (cyclicColorPalette hs hrs M j).1 ↔ ∃ t : Fin s, (j.val * s + t.val) % r = i.val := by
  simp only [cyclicColorPalette, Finset.mem_image, Finset.mem_univ, true_and, Fin.ext_iff]

private lemma card_filter_mem_cyclicColorPalette_eq_mod {r s : ℕ} (hs : 1 ≤ s) (hrs : s ≤ r)
    (M : ℕ) (i : Fin r) :
    (Finset.univ.filter fun j : Fin M ↦ i ∈ (cyclicColorPalette hs hrs M j).1).card =
      ((Finset.univ : Finset (Fin (M * s))).filter fun k ↦ k.val % r = i.val).card := by
  symm
  refine Finset.card_bij
    (fun k _ ↦ ⟨k.val / s, Nat.div_lt_of_lt_mul (k.isLt.trans_eq (mul_comm M s))⟩)
    (fun k hk ↦ ?_) (fun k₁ hk₁ k₂ hk₂ hdiv ↦ ?_) (fun j hj ↦ ?_)
  · have hk_mod : k.val % r = i.val := (Finset.mem_filter.mp hk).2
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, (mem_cyclicColorPalette_iff hs hrs _ i).mpr ?_⟩
    refine ⟨⟨k.val % s, Nat.mod_lt _ hs⟩, ?_⟩
    dsimp only
    rw [Nat.div_add_mod' k.val s, hk_mod]
  · have hq : k₁.val / s = k₂.val / s := congrArg Fin.val hdiv
    have hm₁ : k₁.val % r = i.val := (Finset.mem_filter.mp hk₁).2
    have hm₂ : k₂.val % r = i.val := (Finset.mem_filter.mp hk₂).2
    have hd₁ : (k₁.val / s) * s + k₁.val % s = k₁.val := Nat.div_add_mod' k₁.val s
    have hd₂ : (k₂.val / s) * s + k₂.val % s = k₂.val := Nat.div_add_mod' k₂.val s
    have hrem : ((k₁.val / s) * s + k₁.val % s) % r = ((k₁.val / s) * s + k₂.val % s) % r := by
      rw [hd₁, hq, hd₂, hm₁, hm₂]
    have hmod_eq : k₁.val % s = k₂.val % s :=
      add_mod_eq_inj hrs (Nat.mod_lt _ hs) (Nat.mod_lt _ hs) hrem
    apply Fin.ext
    rw [← hd₁, ← hd₂, hq, hmod_eq]
  · obtain ⟨t, ht⟩ := (mem_cyclicColorPalette_iff hs hrs j i).mp (Finset.mem_filter.mp hj).2
    have hk_lt : j.val * s + t.val < M * s := by
      have hj_le : j.val + 1 ≤ M := j.isLt
      have hm : (j.val + 1) * s ≤ M * s := Nat.mul_le_mul_right s hj_le
      have ht_lt : t.val < s := t.isLt
      linarith
    refine ⟨⟨j.val * s + t.val, hk_lt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩, ?_⟩
    apply Fin.ext
    dsimp only
    rw [mul_comm j.val s, Nat.mul_add_div hs, Nat.div_eq_of_lt t.isLt, add_zero]

private lemma card_filter_mod_eq {L r a b : ℕ} (hL : L = r * a + b) (hb : b ≤ r) (i : Fin r) :
    ((Finset.univ : Finset (Fin L)).filter fun k ↦ k.val % r = i.val).card =
      if i.val < b then a + 1 else a := by
  have hr_pos : 0 < r := Nat.zero_lt_of_lt i.isLt
  set c := if i.val < b then a + 1 else a
  have hlt_iff : ∀ q : ℕ, r * q + i.val < L ↔ q < c := fun q ↦ by
    have hi : i.val < r := i.isLt
    dsimp only [c]
    split_ifs with hib
    · constructor
      · intro hlt
        by_contra hge
        have hm : r * (a + 1) ≤ r * q := Nat.mul_le_mul_left r (by omega)
        rw [Nat.mul_add, mul_one] at hm
        omega
      · intro hq
        have hm : r * q ≤ r * a := Nat.mul_le_mul_left r (by omega)
        omega
    · constructor
      · intro hlt
        by_contra hge
        have hm : r * a ≤ r * q := Nat.mul_le_mul_left r (by omega)
        omega
      · intro hq
        have hm : r * (q + 1) ≤ r * a := Nat.mul_le_mul_left r (by omega)
        rw [Nat.mul_add, mul_one] at hm
        omega
  calc
    ((Finset.univ : Finset (Fin L)).filter fun k ↦ k.val % r = i.val).card =
        (Finset.univ : Finset (Fin c)).card := by
      symm
      refine Finset.card_bij
        (fun (q : Fin c) _ ↦ (⟨r * q.val + i.val, (hlt_iff q.val).mpr q.isLt⟩ : Fin L))
        (fun q _ ↦ ?_) (fun q₁ _ q₂ _ heq ↦ ?_) (fun k hk ↦ ?_)
      · rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        dsimp only
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt i.isLt]
      · have hval : r * q₁.val + i.val = r * q₂.val + i.val := congrArg Fin.val heq
        exact Fin.ext (Nat.mul_left_cancel hr_pos (Nat.add_right_cancel hval))
      · have hk_mod : k.val % r = i.val := (Finset.mem_filter.mp hk).2
        have hdiv : r * (k.val / r) + i.val = k.val := by
          rw [← hk_mod]
          exact Nat.div_add_mod k.val r
        have hq_lt : k.val / r < c := (hlt_iff (k.val / r)).mp (hdiv.symm ▸ k.isLt)
        exact ⟨⟨k.val / r, hq_lt⟩, Finset.mem_univ _, Fin.ext hdiv⟩
    _ = c := Finset.card_fin c

private lemma card_filter_mem_cyclicColorPalette_le {r s k : ℕ} (hs : 1 ≤ s) (hrs : s ≤ r)
    {M : ℕ} (hM : M * s ≤ r * k) (i : Fin r) :
    (Finset.univ.filter fun j : Fin M ↦ i ∈ (cyclicColorPalette hs hrs M j).1).card ≤ k := by
  have hr_pos : 0 < r := Nat.lt_of_lt_of_le hs hrs
  rw [card_filter_mem_cyclicColorPalette_eq_mod hs hrs M i]
  have hdiv : M * s = r * ((M * s) / r) + (M * s) % r := (Nat.div_add_mod (M * s) r).symm
  rw [card_filter_mod_eq hdiv (Nat.mod_lt _ hr_pos).le i]
  split_ifs with hlt
  · have hlt_rk : r * ((M * s) / r) + (M * s) % r ≤ r * k := hdiv ▸ hM
    have hmod_pos : 0 < (M * s) % r := Nat.zero_lt_of_lt hlt
    by_contra hge
    have hm : r * k ≤ r * ((M * s) / r) := Nat.mul_le_mul_left r (by omega)
    omega
  · have hle_rk : ((M * s) / r) * r ≤ k * r :=
      (Nat.div_mul_le_self (M * s) r).trans (hM.trans_eq (mul_comm r k))
    exact Nat.le_of_mul_le_mul_right hle_rk hr_pos

/-- Column-wise cyclic construction of a balanced `M`-element family `C : Fin M → ColorPalette r s`
with `M = (r * n₀ - r) / s` and remainder `p = r * n₀ - r - s * M` (`1 ≤ s < r`, `2 ≤ n₀`): each
color `i` with `i.val < r - p` appears in `n₀ - 1` palettes `C j`, and each color `i` with
`r - p ≤ i.val` appears in `n₀ - 2` palettes `C j`. -/
theorem exists_balanced_colorPalette_family {r s n₀ : ℕ} (hs : 1 ≤ s) (hrs : s < r)
    (hn₀ : 2 ≤ n₀) :
    ∃ C : Fin ((r * n₀ - r) / s) → ColorPalette r s,
      (∀ i : Fin r, i.val < r - (r * n₀ - r - s * ((r * n₀ - r) / s)) →
        (Finset.univ.filter fun j ↦ i ∈ (C j).1).card = n₀ - 1) ∧
      (∀ i : Fin r, r - (r * n₀ - r - s * ((r * n₀ - r) / s)) ≤ i.val →
        (Finset.univ.filter fun j ↦ i ∈ (C j).1).card = n₀ - 2) := by
  set M := (r * n₀ - r) / s
  set p := r * n₀ - r - s * M
  have hsub : r * n₀ - r = r * (n₀ - 1) := by
    calc
      r * n₀ - r = r * n₀ - r * 1 := by rw [mul_one]
      _ = r * (n₀ - 1) := (Nat.mul_sub_left_distrib r n₀ 1).symm
  have hdiv_mod : s * M + (r * n₀ - r) % s = r * n₀ - r := Nat.div_add_mod (r * n₀ - r) s
  have hp_mod : p = (r * n₀ - r) % s := by
    dsimp only [p]
    omega
  have hp_lt_r : p < r := (hp_mod ▸ Nat.mod_lt _ hs).trans hrs
  have hL : M * s = r * (n₀ - 2) + (r - p) := by
    have hsplit : r * (n₀ - 1) = r * (n₀ - 2) + r := by
      have hn_eq : n₀ - 1 = (n₀ - 2) + 1 := by omega
      rw [hn_eq, Nat.mul_add, mul_one]
    have hMs : s * M + p = r * (n₀ - 1) := by
      dsimp only [p]
      omega
    rw [mul_comm M s]
    omega
  refine ⟨cyclicColorPalette hs hrs.le M, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · rw [card_filter_mem_cyclicColorPalette_eq_mod hs hrs.le M i,
      card_filter_mod_eq hL (Nat.sub_le r p) i, ite_eq_left_iff.mpr fun h ↦ (h hi).elim]
    omega
  · have hnot : ¬ i.val < r - p := not_lt.mpr hi
    rw [card_filter_mem_cyclicColorPalette_eq_mod hs hrs.le M i,
      card_filter_mod_eq hL (Nat.sub_le r p) i, ite_eq_right_iff.mpr fun h ↦ (hnot h).elim]

private def palettePerm {r s : ℕ} (σ : Fin r ≃ Fin r) :
    ColorPalette r s ≃ ColorPalette r s where
  toFun c := ⟨c.1.map σ.toEmbedding, (Finset.card_map _).trans c.2⟩
  invFun c := ⟨c.1.map σ.symm.toEmbedding, (Finset.card_map _).trans c.2⟩
  left_inv c := by
    ext x
    simp
  right_inv c := by
    ext x
    simp

private lemma mem_palettePerm_iff {r s : ℕ} (σ : Fin r ≃ Fin r) (c : ColorPalette r s)
    (x : Fin r) : x ∈ (palettePerm σ c).1 ↔ σ.symm x ∈ c.1 := by
  change x ∈ c.1.map σ.toEmbedding ↔ σ.symm x ∈ c.1
  rw [Finset.mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa using hy
  · intro hx
    exact ⟨σ.symm x, hx, σ.apply_symm_apply x⟩

private def paletteFamilyDeg {r s : ℕ} (𝓕 : Finset (ColorPalette r s)) (x : Fin r) : ℕ :=
  (𝓕.filter fun c ↦ x ∈ c.1).card

private lemma sum_paletteFamilyDeg {r s : ℕ} (𝓕 : Finset (ColorPalette r s)) :
    ∑ x : Fin r, paletteFamilyDeg 𝓕 x = 𝓕.card * s := by
  simp_rw [paletteFamilyDeg, Finset.card_filter]
  rw [Finset.sum_comm]
  have hinner : ∀ c : ColorPalette r s, (∑ x : Fin r, if x ∈ c.1 then 1 else 0) = s := fun c ↦ by
    rw [← Finset.card_filter]
    have hfilt : (Finset.univ.filter fun x : Fin r ↦ x ∈ c.1) = c.1 := by
      ext x
      simp
    rw [hfilt]
    exact c.2
  simp_rw [hinner, Finset.sum_const, smul_eq_mul]

private lemma exists_equitable_finset_colorPalette {r s M : ℕ} (hM : M ≤ r.choose s) :
    ∃ 𝓕 : Finset (ColorPalette r s),
      𝓕.card = M ∧ ∀ u v : Fin r, paletteFamilyDeg 𝓕 u ≤ paletteFamilyDeg 𝓕 v + 1 := by
  classical
  let Ω : Finset (Finset (ColorPalette r s)) :=
    (Finset.univ : Finset (ColorPalette r s)).powersetCard M
  have hΩ_ne : Ω.Nonempty := by
    refine Finset.powersetCard_nonempty.mpr ?_
    rw [Finset.card_univ, card_colorPalette]
    exact hM
  let Φ : Finset (ColorPalette r s) → ℕ :=
    fun 𝓕 ↦ ∑ x : Fin r, paletteFamilyDeg 𝓕 x * paletteFamilyDeg 𝓕 x
  obtain ⟨𝓕, h𝓕_mem, h𝓕_min⟩ := Ω.exists_min_image Φ hΩ_ne
  have h𝓕_card : 𝓕.card = M := (Finset.mem_powersetCard.mp h𝓕_mem).2
  refine ⟨𝓕, h𝓕_card, fun u v ↦ ?_⟩
  by_contra hbad
  have huv_gap : paletteFamilyDeg 𝓕 v + 2 ≤ paletteFamilyDeg 𝓕 u := by omega
  have huv_ne : u ≠ v := fun h ↦ by subst h; omega
  let τ : ColorPalette r s ≃ ColorPalette r s := palettePerm (Equiv.swap u v)
  have hmem_τ : ∀ (c : ColorPalette r s) (x : Fin r),
      x ∈ (τ c).1 ↔ Equiv.swap u v x ∈ c.1 := fun c x ↦ by
    simpa [τ, Equiv.symm_swap] using mem_palettePerm_iff (Equiv.swap u v) c x
  let 𝒜 := 𝓕.filter fun c ↦ u ∈ c.1 ∧ v ∉ c.1
  let ℬ := 𝓕.filter fun c ↦ v ∈ c.1 ∧ u ∉ c.1
  let 𝒟 := 𝓕.filter fun c ↦ u ∈ c.1 ∧ v ∈ c.1
  have hdu : paletteFamilyDeg 𝓕 u = 𝒜.card + 𝒟.card := by
    have hunion : (𝓕.filter fun c ↦ u ∈ c.1) = 𝒜 ∪ 𝒟 := by
      ext c
      simp only [𝒜, 𝒟, Finset.mem_union, Finset.mem_filter]
      tauto
    have hdisj : Disjoint 𝒜 𝒟 := Finset.disjoint_left.mpr fun c hcA hcD ↦
      (Finset.mem_filter.mp hcA).2.2 (Finset.mem_filter.mp hcD).2.2
    rw [paletteFamilyDeg, hunion, Finset.card_union_of_disjoint hdisj]
  have hdv : paletteFamilyDeg 𝓕 v = ℬ.card + 𝒟.card := by
    have hunion : (𝓕.filter fun c ↦ v ∈ c.1) = ℬ ∪ 𝒟 := by
      ext c
      simp only [ℬ, 𝒟, Finset.mem_union, Finset.mem_filter]
      tauto
    have hdisj : Disjoint ℬ 𝒟 := Finset.disjoint_left.mpr fun c hcB hcD ↦
      (Finset.mem_filter.mp hcB).2.2 (Finset.mem_filter.mp hcD).2.1
    rw [paletteFamilyDeg, hunion, Finset.card_union_of_disjoint hdisj]
  have hcard_lt : ℬ.card < 𝒜.card := by omega
  have hex : ∃ c₀ ∈ 𝒜, τ c₀ ∉ 𝓕 := by
    by_contra hall
    push Not at hall
    have hmaps : ∀ c ∈ 𝒜, τ c ∈ ℬ := fun c hc ↦ by
      obtain ⟨_, hu_in, hv_out⟩ := Finset.mem_filter.mp hc
      refine Finset.mem_filter.mpr ⟨hall c hc, ?_, ?_⟩
      · rw [hmem_τ, Equiv.swap_apply_right]
        exact hu_in
      · rw [hmem_τ, Equiv.swap_apply_left]
        exact hv_out
    have hle : 𝒜.card ≤ ℬ.card :=
      Finset.card_le_card_of_injOn τ hmaps (fun _ _ _ _ h ↦ τ.injective h)
    omega
  obtain ⟨c₀, hc₀A, hc₀_out⟩ := hex
  obtain ⟨hc₀F, hu_c₀, hv_c₀⟩ := Finset.mem_filter.mp hc₀A
  let 𝓕' : Finset (ColorPalette r s) := insert (τ c₀) (𝓕.erase c₀)
  have hc₀_not_erase : τ c₀ ∉ 𝓕.erase c₀ := fun h ↦ hc₀_out (Finset.mem_of_mem_erase h)
  have h𝓕'_mem : 𝓕' ∈ Ω := by
    rw [Finset.mem_powersetCard]
    refine ⟨Finset.subset_univ _, ?_⟩
    rw [Finset.card_insert_of_notMem hc₀_not_erase, Finset.card_erase_of_mem hc₀F]
    have hpos : 1 ≤ 𝓕.card := Finset.card_pos.mpr ⟨c₀, hc₀F⟩
    omega
  have hdeg_erase : ∀ x : Fin r,
      paletteFamilyDeg 𝓕 x =
        paletteFamilyDeg (𝓕.erase c₀) x + (if x ∈ c₀.1 then 1 else 0) := fun x ↦ by
    have hins : insert c₀ (𝓕.erase c₀) = 𝓕 := Finset.insert_erase hc₀F
    conv_lhs => rw [← hins]
    simp only [paletteFamilyDeg, Finset.filter_insert]
    split_ifs with hx
    · rw [Finset.card_insert_of_notMem]
      intro hmem
      exact (Finset.mem_erase.mp (Finset.mem_filter.mp hmem).1).1 rfl
    · omega
  have hdeg_insert : ∀ x : Fin r,
      paletteFamilyDeg 𝓕' x =
        paletteFamilyDeg (𝓕.erase c₀) x + (if x ∈ (τ c₀).1 then 1 else 0) := fun x ↦ by
    simp only [𝓕', paletteFamilyDeg, Finset.filter_insert]
    split_ifs with hx
    · rw [Finset.card_insert_of_notMem]
      intro hmem
      exact hc₀_not_erase (Finset.mem_filter.mp hmem).1
    · omega
  have hτ_u : u ∉ (τ c₀).1 := by
    rw [hmem_τ, Equiv.swap_apply_left]
    exact hv_c₀
  have hτ_v : v ∈ (τ c₀).1 := by
    rw [hmem_τ, Equiv.swap_apply_right]
    exact hu_c₀
  have hdu' : paletteFamilyDeg 𝓕 u = paletteFamilyDeg 𝓕' u + 1 := by
    rw [hdeg_erase u, hdeg_insert u]
    simp only [hu_c₀, hτ_u, ↓reduceIte, add_zero]
  have hdv' : paletteFamilyDeg 𝓕' v = paletteFamilyDeg 𝓕 v + 1 := by
    rw [hdeg_erase v, hdeg_insert v]
    simp only [hv_c₀, hτ_v, ↓reduceIte, add_zero]
  have hd_other : ∀ x : Fin r, x ≠ u → x ≠ v →
      paletteFamilyDeg 𝓕' x = paletteFamilyDeg 𝓕 x := fun x hxu hxv ↦ by
    have hiff : x ∈ (τ c₀).1 ↔ x ∈ c₀.1 := by
      rw [hmem_τ, Equiv.swap_apply_of_ne_of_ne hxu hxv]
    simp only [hdeg_erase x, hdeg_insert x, hiff]
  have hv_mem : v ∈ (Finset.univ : Finset (Fin r)).erase u :=
    Finset.mem_erase.mpr ⟨huv_ne.symm, Finset.mem_univ v⟩
  have hsplit_sum : ∀ g : Fin r → ℕ,
      ∑ x : Fin r, g x =
        g u + g v + ∑ x ∈ ((Finset.univ : Finset (Fin r)).erase u).erase v, g x := fun g ↦ by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u),
      ← Finset.add_sum_erase _ _ hv_mem, add_assoc]
  have hrest :
      ∑ x ∈ ((Finset.univ : Finset (Fin r)).erase u).erase v,
        paletteFamilyDeg 𝓕' x * paletteFamilyDeg 𝓕' x =
      ∑ x ∈ ((Finset.univ : Finset (Fin r)).erase u).erase v,
        paletteFamilyDeg 𝓕 x * paletteFamilyDeg 𝓕 x := by
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hxv : x ≠ v := (Finset.mem_erase.mp hx).1
    have hxu : x ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
    rw [hd_other x hxu hxv]
  have hmin_le : Φ 𝓕 ≤ Φ 𝓕' := h𝓕_min 𝓕' h𝓕'_mem
  dsimp only [Φ] at hmin_le
  rw [hsplit_sum (fun x ↦ paletteFamilyDeg 𝓕 x * paletteFamilyDeg 𝓕 x),
    hsplit_sum (fun x ↦ paletteFamilyDeg 𝓕' x * paletteFamilyDeg 𝓕' x), hrest,
    hdu', hdv'] at hmin_le
  have hab : paletteFamilyDeg 𝓕 v + 1 ≤ paletteFamilyDeg 𝓕' u := by omega
  nlinarith

/-- Strengthened equitable palette-family theorem with pairwise distinct subsets: when
`1 ≤ s < r`, `2 ≤ n₀`, and `M = (r * n₀ - r) / s ≤ r.choose s`, there exists an injective family
`C : Fin M → ColorPalette r s` of `M` pairwise distinct `s`-subsets of `Fin r` such that each color
`i` with `i.val < r - p` (`p = r * n₀ - r - s * M`) appears in `n₀ - 1` subsets `C j` and each
color `i` with `r - p ≤ i.val` appears in `n₀ - 2` subsets `C j`. -/
theorem exists_injective_balanced_colorPalette_family {r s n₀ : ℕ} (hs : 1 ≤ s) (hrs : s < r)
    (hn₀ : 2 ≤ n₀) (hpal : (r * n₀ - r) / s ≤ r.choose s) :
    ∃ C : Fin ((r * n₀ - r) / s) → ColorPalette r s,
      Function.Injective C ∧
      (∀ i : Fin r, i.val < r - (r * n₀ - r - s * ((r * n₀ - r) / s)) →
        (Finset.univ.filter fun j ↦ i ∈ (C j).1).card = n₀ - 1) ∧
      (∀ i : Fin r, r - (r * n₀ - r - s * ((r * n₀ - r) / s)) ≤ i.val →
        (Finset.univ.filter fun j ↦ i ∈ (C j).1).card = n₀ - 2) := by
  classical
  set M := (r * n₀ - r) / s
  set p := r * n₀ - r - s * M
  have hdiv_mod : s * M + (r * n₀ - r) % s = r * n₀ - r := Nat.div_add_mod (r * n₀ - r) s
  have hp_lt_r : p < r := by
    have hp_mod : p = (r * n₀ - r) % s := by
      dsimp only [p]
      omega
    exact (hp_mod ▸ Nat.mod_lt _ hs).trans hrs
  have hMs_eq : M * s = r * (n₀ - 2) + (r - p) := by
    have hsub : r * n₀ - r = r * (n₀ - 2) + r := by
      have hr1 : r * n₀ - r = r * (n₀ - 1) := by
        calc
          r * n₀ - r = r * n₀ - r * 1 := by rw [mul_one]
          _ = r * (n₀ - 1) := (Nat.mul_sub_left_distrib r n₀ 1).symm
      have hn_eq : n₀ - 1 = (n₀ - 2) + 1 := by omega
      rw [hr1, hn_eq, Nat.mul_add, mul_one]
    have hMs : s * M + p = r * n₀ - r := by
      dsimp only [p]
      omega
    rw [mul_comm M s]
    omega
  obtain ⟨𝓕, h𝓕_card, h𝓕_eq⟩ := exists_equitable_finset_colorPalette hpal
  have hsum : ∑ x : Fin r, paletteFamilyDeg 𝓕 x = r * (n₀ - 2) + (r - p) := by
    rw [sum_paletteFamilyDeg, h𝓕_card, hMs_eq]
  have hdeg_upper : ∀ u : Fin r, paletteFamilyDeg 𝓕 u ≤ n₀ - 1 := fun u ↦ by
    by_contra hgt
    have hall : ∀ x : Fin r, n₀ - 1 ≤ paletteFamilyDeg 𝓕 x := fun x ↦ by
      have h := h𝓕_eq u x
      omega
    have hsplit := Finset.add_sum_erase (Finset.univ : Finset (Fin r))
      (paletteFamilyDeg 𝓕) (Finset.mem_univ u)
    have herase_ge : (r - 1) * (n₀ - 1) ≤
        ∑ x ∈ (Finset.univ : Finset (Fin r)).erase u, paletteFamilyDeg 𝓕 x := by
      calc
        (r - 1) * (n₀ - 1) =
            ∑ _x ∈ (Finset.univ : Finset (Fin r)).erase u, (n₀ - 1) := by
          rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ u),
            Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        _ ≤ ∑ x ∈ (Finset.univ : Finset (Fin r)).erase u, paletteFamilyDeg 𝓕 x :=
          Finset.sum_le_sum fun x _ ↦ hall x
    have hr_mul : r * (n₀ - 1) = (n₀ - 1) + (r - 1) * (n₀ - 1) := by
      have hr_eq : r = 1 + (r - 1) := by omega
      conv_lhs => rw [hr_eq]
      rw [Nat.add_mul, one_mul]
    have hsum_max : r * (n₀ - 2) + (r - p) ≤ r * (n₀ - 1) := by
      have hn_eq : n₀ - 1 = (n₀ - 2) + 1 := by omega
      rw [hn_eq, Nat.mul_add, mul_one]
      omega
    omega
  have hdeg_lower : ∀ v : Fin r, n₀ - 2 ≤ paletteFamilyDeg 𝓕 v := fun v ↦ by
    by_contra hlt
    have hall : ∀ x : Fin r, paletteFamilyDeg 𝓕 x ≤ n₀ - 2 := fun x ↦ by
      have h := h𝓕_eq x v
      omega
    have hsum_le : ∑ x : Fin r, paletteFamilyDeg 𝓕 x ≤ r * (n₀ - 2) := by
      calc
        ∑ x : Fin r, paletteFamilyDeg 𝓕 x ≤ ∑ _x : Fin r, (n₀ - 2) :=
          Finset.sum_le_sum fun x _ ↦ hall x
        _ = r * (n₀ - 2) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    omega
  let H := (Finset.univ : Finset (Fin r)).filter fun x ↦ paletteFamilyDeg 𝓕 x = n₀ - 1
  let L := (Finset.univ : Finset (Fin r)).filter fun x ↦ paletteFamilyDeg 𝓕 x ≠ n₀ - 1
  have hHL_union : H ∪ L = Finset.univ := by
    ext x
    simp only [H, L, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  have hHL_disj : Disjoint H L := Finset.disjoint_left.mpr fun _ hxH hxL ↦
    (Finset.mem_filter.mp hxL).2 (Finset.mem_filter.mp hxH).2
  have hHL_card : H.card + L.card = r := by
    rw [← Finset.card_union_of_disjoint hHL_disj, hHL_union, Finset.card_univ, Fintype.card_fin]
  have hH_card : H.card = r - p := by
    have hsum_split : ∑ x : Fin r, paletteFamilyDeg 𝓕 x =
        H.card * (n₀ - 1) + L.card * (n₀ - 2) := by
      rw [← hHL_union, Finset.sum_union hHL_disj]
      have hH_sum : ∑ x ∈ H, paletteFamilyDeg 𝓕 x = H.card * (n₀ - 1) := by
        calc
          ∑ x ∈ H, paletteFamilyDeg 𝓕 x = ∑ _x ∈ H, (n₀ - 1) :=
            Finset.sum_congr rfl fun x hx ↦ (Finset.mem_filter.mp hx).2
          _ = H.card * (n₀ - 1) := by rw [Finset.sum_const, smul_eq_mul]
      have hL_sum : ∑ x ∈ L, paletteFamilyDeg 𝓕 x = L.card * (n₀ - 2) := by
        calc
          ∑ x ∈ L, paletteFamilyDeg 𝓕 x = ∑ _x ∈ L, (n₀ - 2) := by
            refine Finset.sum_congr rfl fun x hx ↦ ?_
            have hne := (Finset.mem_filter.mp hx).2
            have h1 := hdeg_upper x
            have h2 := hdeg_lower x
            omega
          _ = L.card * (n₀ - 2) := by rw [Finset.sum_const, smul_eq_mul]
      rw [hH_sum, hL_sum]
    have hexpand : H.card * (n₀ - 1) + L.card * (n₀ - 2) = r * (n₀ - 2) + H.card := by
      calc
        H.card * (n₀ - 1) + L.card * (n₀ - 2) = (H.card + L.card) * (n₀ - 2) + H.card := by
          have hn_eq : n₀ - 1 = (n₀ - 2) + 1 := by omega
          rw [hn_eq]
          ring
        _ = r * (n₀ - 2) + H.card := by rw [hHL_card]
    omega
  have hL_card : L.card = p := by omega
  let eH : Fin (r - p) ≃ H := (Fintype.equivFinOfCardEq (by simp [hH_card])).symm
  let eL : Fin p ≃ L := (Fintype.equivFinOfCardEq (by simp [hL_card])).symm
  let g : Fin r → Fin r := fun i ↦
    if hi : i.val < r - p then (eH ⟨i.val, hi⟩).1 else (eL ⟨i.val - (r - p), by omega⟩).1
  have hg_inj : Function.Injective g := fun i₁ i₂ heq ↦ by
    dsimp only [g] at heq
    split_ifs at heq with h₁ h₂ h₂
    · have hfin := eH.injective (Subtype.ext heq)
      exact Fin.ext (congrArg (Fin.val : Fin (r - p) → ℕ) hfin)
    · exfalso
      exact Finset.disjoint_left.mp hHL_disj (eH ⟨i₁.val, h₁⟩).2 (heq ▸ (eL _).2)
    · exfalso
      exact Finset.disjoint_left.mp hHL_disj (heq ▸ (eH ⟨i₂.val, h₂⟩).2) (eL _).2
    · have hsub : i₁.val - (r - p) = i₂.val - (r - p) :=
        congrArg Fin.val (eL.injective (Subtype.ext heq))
      exact Fin.ext (by omega)
  let σ : Fin r ≃ Fin r := (Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg_inj)).symm
  have hσ_symm : ∀ i : Fin r, σ.symm i = g i := fun _ ↦ rfl
  let 𝓕₁ : Finset (ColorPalette r s) := 𝓕.map (palettePerm σ).toEmbedding
  have h𝓕₁_card : 𝓕₁.card = M := (Finset.card_map _).trans h𝓕_card
  let eM : Fin M ≃ 𝓕₁ := (Fintype.equivFinOfCardEq (by simp [h𝓕₁_card])).symm
  let C : Fin M → ColorPalette r s := fun j ↦ (eM j).1
  have hC_inj : Function.Injective C := fun j₁ j₂ h ↦ eM.injective (Subtype.ext h)
  have hC_deg : ∀ i : Fin r,
      (Finset.univ.filter fun j : Fin M ↦ i ∈ (C j).1).card = paletteFamilyDeg 𝓕 (g i) := by
    intro i
    calc
      (Finset.univ.filter fun j : Fin M ↦ i ∈ (C j).1).card =
          (𝓕₁.filter fun c ↦ i ∈ c.1).card := by
        refine Finset.card_bij (fun j _ ↦ C j)
          (fun j hj ↦ Finset.mem_filter.mpr ⟨(eM j).2, (Finset.mem_filter.mp hj).2⟩)
          (fun _ _ _ _ h ↦ hC_inj h) (fun c hc ↦ ?_)
        obtain ⟨hc₁, hi_c⟩ := Finset.mem_filter.mp hc
        refine ⟨eM.symm ⟨c, hc₁⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · simpa [C] using hi_c
        · simp [C]
      _ = paletteFamilyDeg 𝓕 (g i) := by
        symm
        refine Finset.card_bij (fun c _ ↦ palettePerm σ c)
          (fun c hc ↦ ?_) (fun _ _ _ _ h ↦ (palettePerm σ).injective h) (fun c' hc' ↦ ?_)
        · obtain ⟨hcF, hgi⟩ := Finset.mem_filter.mp hc
          refine Finset.mem_filter.mpr ⟨Finset.mem_map.mpr ⟨c, hcF, rfl⟩, ?_⟩
          rw [mem_palettePerm_iff, hσ_symm]
          exact hgi
        · obtain ⟨hc'₁, hi_c'⟩ := Finset.mem_filter.mp hc'
          obtain ⟨c, hcF, rfl⟩ := Finset.mem_map.mp hc'₁
          rw [Equiv.toEmbedding_apply, mem_palettePerm_iff, hσ_symm] at hi_c'
          exact ⟨c, Finset.mem_filter.mpr ⟨hcF, hi_c'⟩, rfl⟩
  refine ⟨C, hC_inj, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · rw [hC_deg i]
    have hmem : g i ∈ H := by
      simp only [g, hi, ↓reduceDIte]
      exact (eH ⟨i.val, hi⟩).2
    exact (Finset.mem_filter.mp hmem).2
  · rw [hC_deg i]
    have hnot : ¬ i.val < r - p := not_lt.mpr hi
    have hmem : g i ∈ L := by
      simp only [g, hnot, ↓reduceDIte]
      exact (eL _).2
    have hne := (Finset.mem_filter.mp hmem).2
    have h1 := hdeg_upper (g i)
    have h2 := hdeg_lower (g i)
    omega

private lemma lt_setRamseyNumber_starGraph_of_matching_partition {r s M k : ℕ} (hs : 1 ≤ s)
    {n : Fin r → ℕ} {𝓜 : Fin k → (⊤ : SimpleGraph (Fin M)).Subgraph}
    (h𝓜_match : ∀ j, (𝓜 j).IsMatching)
    (h𝓜_cov : (⋃ j, (𝓜 j).edgeSet) = (⊤ : SimpleGraph (Fin M)).edgeSet)
    (C : Fin k → ColorPalette r s)
    (hC : ∀ i : Fin r, (Finset.univ.filter fun j : Fin k ↦ i ∈ (C j).1).card < n i) :
    M < setRamseyNumber r s (fun i ↦ SimpleGraph.starGraph (0 : Fin (n i + 1))) := by
  classical
  rw [lt_setRamseyNumber_iff hs, isSetEdgeRamsey_iff, not_forall]
  have hex_idx : ∀ e : (⊤ : SimpleGraph (Fin M)).edgeSet, ∃ j : Fin k, e.1 ∈ (𝓜 j).edgeSet :=
    fun e ↦ Set.mem_iUnion.mp (h𝓜_cov.symm ▸ e.2)
  let idx : (⊤ : SimpleGraph (Fin M)).edgeSet → Fin k := fun e ↦ Classical.choose (hex_idx e)
  have hidx_mem : ∀ e : (⊤ : SimpleGraph (Fin M)).edgeSet, e.1 ∈ (𝓜 (idx e)).edgeSet :=
    fun e ↦ Classical.choose_spec (hex_idx e)
  let χ : SetEdgeColoring (⊤ : SimpleGraph (Fin M)) r s := fun e ↦ C (idx e)
  refine ⟨χ, fun ⟨i, hi⟩ ↦ ?_⟩
  obtain ⟨v, hv⟩ := (starGraph_isContained_iff_exists_degree_ge (n i)).mp hi
  have hdeg_le : (colorGraph χ i).degree v ≤
      (Finset.univ.filter fun j : Fin k ↦ i ∈ (C j).1).card := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Finset.card_attach]
    let f : { w // w ∈ (colorGraph χ i).neighborFinset v } → Fin k := fun w ↦
      idx ⟨s(v, w.1), ((colorGraph_adj χ i v w.1).mp
        (((colorGraph χ i).mem_neighborFinset v w.1).mp w.2)).1⟩
    refine Finset.card_le_card_of_injOn f (fun w _ ↦ ?_) (fun w₁ _ w₂ _ heq ↦ ?_)
    · obtain ⟨hvw, hi_mem⟩ := (colorGraph_adj χ i v w.1).mp
        (((colorGraph χ i).mem_neighborFinset v w.1).mp w.2)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi_mem⟩
    · obtain ⟨hvw₁, _⟩ := (colorGraph_adj χ i v w₁.1).mp
        (((colorGraph χ i).mem_neighborFinset v w₁.1).mp w₁.2)
      obtain ⟨hvw₂, _⟩ := (colorGraph_adj χ i v w₂.1).mp
        (((colorGraph χ i).mem_neighborFinset v w₂.1).mp w₂.2)
      have hadj₁ : (𝓜 (f w₁)).Adj v w₁.1 :=
        SimpleGraph.Subgraph.mem_edgeSet.mp (hidx_mem ⟨s(v, w₁.1), hvw₁⟩)
      have hadj₂ : (𝓜 (f w₁)).Adj v w₂.1 :=
        heq ▸ SimpleGraph.Subgraph.mem_edgeSet.mp (hidx_mem ⟨s(v, w₂.1), hvw₂⟩)
      exact Subtype.ext ((h𝓜_match (f w₁)).eq_of_adj_left hadj₁ hadj₂)
  exact (hdeg_le.trans_lt (hC i)).not_ge hv

/-- General matching-decomposition lower bound for set-coloring Ramsey numbers of stars: for
`1 ≤ s < r` and `n : Fin r → ℕ` with `1 ≤ n i` and `n 0 ≤ n i` for all `i`,
`(r * n 0 - r) / s + 1 ≤ setRamseyNumber r s (fun i ↦ SimpleGraph.starGraph (0 : Fin (n i + 1)))`.
-/
theorem le_setRamseyNumber_starGraph {r s : ℕ} (hs : 1 ≤ s) (hrs : s < r)
    (n : Fin r → ℕ) (hn1 : ∀ i, 1 ≤ n i) (hmin : ∀ i, n ⟨0, by omega⟩ ≤ n i) :
    (r * n ⟨0, by omega⟩ - r) / s + 1 ≤
      setRamseyNumber r s (fun i ↦ SimpleGraph.starGraph (0 : Fin (n i + 1))) := by
  set n₀ := n ⟨0, by omega⟩
  set M := (r * n₀ - r) / s
  obtain ⟨𝓜, h𝓜_match, -, h𝓜_cov, -⟩ := exists_matching_edge_partition_top M
  have hMs : M * s ≤ r * (n₀ - 1) := by
    have hsub : r * n₀ - r = r * (n₀ - 1) := by
      calc
        r * n₀ - r = r * n₀ - r * 1 := by rw [mul_one]
        _ = r * (n₀ - 1) := (Nat.mul_sub_left_distrib r n₀ 1).symm
    rw [← hsub]
    exact Nat.div_mul_le_self (r * n₀ - r) s
  refine lt_setRamseyNumber_starGraph_of_matching_partition hs h𝓜_match h𝓜_cov
    (cyclicColorPalette hs hrs.le M) (fun i ↦ ?_)
  have hle := card_filter_mem_cyclicColorPalette_le hs hrs.le hMs i
  have hn₀_pos : 1 ≤ n₀ := hn1 ⟨0, by omega⟩
  have hmin_i : n₀ ≤ n i := hmin i
  omega

/-! ### 3. Combined Two-Sided Bounds and Sharpness -/

/-- Two-sided bounds for multicolor set-coloring Ramsey numbers of stars: for `1 ≤ s < r` and
nondecreasing star sizes `3 ≤ n 0 ≤ ⋯ ≤ n (r - 1)` satisfying `(r * n 0 - r) / s ≤ r.choose s`,
$$\left\lfloor \frac{r n_1 - r}{s} \right\rfloor + 1 \leq
  \mathrm{R}_{r, s}(K_{1, n_1}, \ldots, K_{1, n_r}) \leq
  \left\lceil \frac{\sum_{i = 1}^r n_i - r + 1}{s} \right\rceil + 1.$$ -/
theorem setRamseyNumber_starGraph_bounds {r s : ℕ} (hs : 1 ≤ s) (hrs : s < r)
    (n : Fin r → ℕ) (hn : ∀ i, 3 ≤ n i) (hmono : Monotone n)
    (hpal : (r * n ⟨0, by omega⟩ - r) / s ≤ r.choose s) :
    (r * n ⟨0, by omega⟩ - r) / s + 1 ≤
      setRamseyNumber r s (fun i ↦ SimpleGraph.starGraph (0 : Fin (n i + 1))) ∧
    setRamseyNumber r s (fun i ↦ SimpleGraph.starGraph (0 : Fin (n i + 1))) ≤
      ⌈((∑ i : Fin r, (n i : ℝ)) - (r : ℝ) + 1) / (s : ℝ)⌉₊ + 1 := by
  set n₀ := n ⟨0, by omega⟩
  set M := (r * n₀ - r) / s
  have hn₀ : 3 ≤ n₀ := hn ⟨0, by omega⟩
  obtain ⟨C, _, hC_hi, hC_lo⟩ :=
    exists_injective_balanced_colorPalette_family hs hrs (by omega) hpal
  obtain ⟨𝓜, h𝓜_match, -, h𝓜_cov, -⟩ := exists_matching_edge_partition_top M
  refine ⟨lt_setRamseyNumber_starGraph_of_matching_partition hs h𝓜_match h𝓜_cov C (fun i ↦ ?_),
    setRamseyNumber_starGraph_le hs n (fun i ↦ by have := hn i; omega)⟩
  have hmin_i : n₀ ≤ n i := hmono (Fin.mk_le_mk.mpr (Nat.zero_le i.val))
  by_cases hi : i.val < r - (r * n₀ - r - s * M)
  · rw [hC_hi i hi]
    omega
  · rw [hC_lo i (not_lt.mp hi)]
    omega

/-- Exact evaluation $\mathrm{R}_{3, 2}(K_{1, 3}, K_{1, 3}, K_{1, 3}) = 5$, matching the general
star upper bound `⌈((∑ _ : Fin 3, (3 : ℝ)) - 3 + 1) / 2⌉₊ + 1` under all hypotheses of
`setRamseyNumber_starGraph_bounds`. -/
theorem setRamseyNumber_starGraph_three_two_three :
    setRamseyNumber 3 2 (fun _ : Fin 3 ↦ SimpleGraph.starGraph (0 : Fin 4)) = 5 ∧
      setRamseyNumber 3 2 (fun _ : Fin 3 ↦ SimpleGraph.starGraph (0 : Fin 4)) =
        ⌈((∑ _ : Fin 3, (3 : ℝ)) - (3 : ℝ) + 1) / (2 : ℝ)⌉₊ + 1 := by
  have hceil : ⌈((∑ _ : Fin 3, (3 : ℝ)) - (3 : ℝ) + 1) / (2 : ℝ)⌉₊ + 1 = 5 := by
    have hval : ((∑ _ : Fin 3, (3 : ℝ)) - (3 : ℝ) + 1) / (2 : ℝ) = (7 : ℝ) / 2 := by norm_num
    rw [hval]
    have hle : ⌈(7 : ℝ) / 2⌉₊ ≤ 4 := Nat.ceil_le.mpr (by norm_num)
    have hgt : 3 < ⌈(7 : ℝ) / 2⌉₊ := Nat.lt_ceil.mpr (by norm_num)
    omega
  have hub : setRamseyNumber 3 2 (fun _ : Fin 3 ↦ SimpleGraph.starGraph (0 : Fin 4)) ≤ 5 := by
    have h := (setRamseyNumber_starGraph_bounds (r := 3) (s := 2) (by omega) (by omega)
      (fun _ ↦ 3) (fun _ ↦ le_rfl) monotone_const (by norm_num)).2
    have hceil' :
        ⌈((∑ _ : Fin 3, ((3 : ℕ) : ℝ)) - ((3 : ℕ) : ℝ) + 1) / ((2 : ℕ) : ℝ)⌉₊ + 1 = 5 := by
      simpa using hceil
    exact h.trans_eq hceil'
  have hlb : 5 ≤ setRamseyNumber 3 2 (fun _ : Fin 3 ↦ SimpleGraph.starGraph (0 : Fin 4)) := by
    obtain ⟨𝓜, h𝓜_perf, -, h𝓜_cov, -⟩ :=
      exists_perfectMatching_decomposition_even (n := 2) (by omega)
    let C : Fin 3 → ColorPalette 3 2 := fun j ↦
      ⟨Finset.univ.erase j, by simp⟩
    refine lt_setRamseyNumber_starGraph_of_matching_partition (hs := by omega)
      (n := fun _ : Fin 3 ↦ 3) (fun j ↦ (h𝓜_perf j).1) h𝓜_cov C (fun i ↦ ?_)
    have hfilt : (Finset.univ.filter fun j : Fin 3 ↦ i ∈ (C j).1) = Finset.univ.erase i := by
      ext j
      simp [C, eq_comm]
    rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]
    omega
  have heq : setRamseyNumber 3 2 (fun _ : Fin 3 ↦ SimpleGraph.starGraph (0 : Fin 4)) = 5 :=
    le_antisymm hub hlb
  exact ⟨heq, heq.trans hceil.symm⟩

/-- Sharpness witness for the upper bound in `setRamseyNumber_starGraph_bounds`: there exist
parameters `(r, s, n)` satisfying all hypotheses `1 ≤ s < r`, `∀ i, 3 ≤ n i`, `Monotone n`, and
`(r * n 0 - r) / s ≤ r.choose s` for which equality holds in the upper bound. -/
theorem exists_sharp_setRamseyNumber_starGraph_upper_bound :
    ∃ (r s : ℕ) (hrs : s < r) (n : Fin r → ℕ),
      1 ≤ s ∧ (∀ i, 3 ≤ n i) ∧ Monotone n ∧
        (r * n ⟨0, by omega⟩ - r) / s ≤ r.choose s ∧
        setRamseyNumber r s (fun i ↦ SimpleGraph.starGraph (0 : Fin (n i + 1))) =
          ⌈((∑ i : Fin r, (n i : ℝ)) - (r : ℝ) + 1) / (s : ℝ)⌉₊ + 1 :=
  ⟨3, 2, by omega, fun _ ↦ 3, by omega, fun _ ↦ le_rfl, monotone_const, by norm_num,
    by simpa using setRamseyNumber_starGraph_three_two_three.2⟩

/-! ### 4. Exact `(3, 2)`-Coloring Ramsey Numbers for `(K_{1, 2}, K_{1, n}, K_{1, n})` -/

/-- Exact `(3, 2)`-coloring Ramsey number of `(K_{1, 2}, K_{1, n}, K_{1, n})` for `2 ≤ n`:
$\mathrm{R}_{3, 2}(K_{1, 2}, K_{1, n}, K_{1, n}) = n + 1$. -/
theorem setRamseyNumber_starGraph_two_n_n {n : ℕ} (hn : 2 ≤ n) :
    setRamseyNumber 3 2
      (fun i : Fin 3 ↦ SimpleGraph.starGraph (0 : Fin (![2, n, n] i + 1))) = n + 1 := by
  have hceil :
      ⌈((∑ i : Fin 3, (![2, n, n] i : ℝ)) - ((3 : ℕ) : ℝ) + 1) / ((2 : ℕ) : ℝ)⌉₊ = n := by
    have hsum : ((∑ i : Fin 3, (![2, n, n] i : ℝ)) - ((3 : ℕ) : ℝ) + 1) / ((2 : ℕ) : ℝ) =
        (n : ℝ) := by
      rw [Fin.sum_univ_three]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons, Nat.cast_ofNat]
      ring
    rw [hsum, Nat.ceil_natCast]
  refine le_antisymm ?_ ?_
  · have hub := setRamseyNumber_starGraph_le (r := 3) (s := 2) (by omega) ![2, n, n]
      (fun i ↦ by fin_cases i <;> simp <;> omega)
    rwa [hceil] at hub
  · change n < setRamseyNumber 3 2
      (fun i : Fin 3 ↦ SimpleGraph.starGraph (0 : Fin (![2, n, n] i + 1)))
    rw [lt_setRamseyNumber_iff (by omega), isSetEdgeRamsey_iff]
    intro hR
    have hS : ({1, 2} : Finset (Fin 3)).card = 2 := by decide
    obtain ⟨i, hi⟩ := hR (constSetEdgeColoring (⊤ : SimpleGraph (Fin n)) hS)
    fin_cases i
    · dsimp only at hi
      have h0 : (0 : Fin 3) ∉ ({1, 2} : Finset (Fin 3)) := by decide
      rw [Fin.zero_eta, colorGraph_constSetEdgeColoring_of_notMem _ hS h0] at hi
      obtain ⟨f⟩ := hi
      have hadj : (SimpleGraph.starGraph (0 : Fin 3)).Adj 0 1 := by decide
      exact f.toHom.map_adj hadj
    · obtain ⟨f⟩ := hi
      have hcard := Fintype.card_le_of_embedding f.toEmbedding
      rw [Fintype.card_fin, Fintype.card_fin] at hcard
      change n + 1 ≤ n at hcard
      omega
    · obtain ⟨f⟩ := hi
      have hcard := Fintype.card_le_of_embedding f.toEmbedding
      rw [Fintype.card_fin, Fintype.card_fin] at hcard
      change n + 1 ≤ n at hcard
      omega

/-- For `2 ≤ n`, $\mathrm{R}_{3, 2}(K_{1, 2}, K_{1, n}, K_{1, n})$ attains the general degree
double-counting upper bound `⌈((∑ i, (![2, n, n] i : ℝ)) - 3 + 1) / 2⌉₊ + 1`. -/
theorem setRamseyNumber_starGraph_two_n_n_eq_upper_bound {n : ℕ} (hn : 2 ≤ n) :
    setRamseyNumber 3 2
      (fun i : Fin 3 ↦ SimpleGraph.starGraph (0 : Fin (![2, n, n] i + 1))) =
      ⌈((∑ i : Fin 3, (![2, n, n] i : ℝ)) - (3 : ℝ) + 1) / (2 : ℝ)⌉₊ + 1 := by
  have hsum : ((∑ i : Fin 3, (![2, n, n] i : ℝ)) - (3 : ℝ) + 1) / (2 : ℝ) = (n : ℝ) := by
    rw [Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, Nat.cast_ofNat]
    ring
  rw [setRamseyNumber_starGraph_two_n_n hn, hsum, Nat.ceil_natCast]

end Papers.arxiv_2505_20652
