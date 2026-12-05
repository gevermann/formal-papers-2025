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

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Papers.arxiv_2505_20652.Defs
public import Papers.arxiv_2505_20652.Factorization
public import Papers.arxiv_2505_20652.Paths
public import Papers.arxiv_2505_20652.PathTuran

import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Path Set-Coloring Ramsey Bounds and Source Discrepancy Counterexamples

This module formalizes under standard Lean axioms the matching-decomposition lower bound,
source discrepancy counterexamples, sharp repaired upper bounds, and even-path sandwich from
Section 2.1 of Mengya He and Yaping Mao, *On the set-coloring Ramsey numbers of graphs*
(`arXiv:2505.20652v1`):

1. **Matching-decomposition lower bound for paths**: using the edge-partition of $K_q$ into
   $q$ matchings (`exists_matching_edge_partition_top`) and partitioned color blocks
   (`colorBlockPalette`, `disjoint_colorBlockPalette`),
   $\mathrm{R}_{r,s}(P_{n_1}, \ldots, P_{n_r}) \ge
   \lfloor (n_1 - 1)/2 \rfloor \lfloor r/s \rfloor + 1$ for $1 \le s < r$ and
   $2 \le n_1 \le \cdots \le n_r$.
2. **Counterexamples and sharp repaired bounds for `\label{cor-PS}` and `\label{cor:A-Pn-Pn}`**:
   - Concrete counterexample `not_cor_ps_literal` showing
     $\mathrm{R}_{3,2}(P_3, P_4, P_4) = 4 > 7/4 = \sum_{i=1}^3 (n_i - 2)/(2s) + 1/2$, together
     with the sharp repaired upper bound $\mathrm{R}_{r,s}(P_{n_1}, \ldots, P_{n_r}) \le
     \lfloor \sum_{i=1}^r (n_i - 2)/s \rfloor + 2$ (`setRamseyNumber_pathGraph_le_repaired`,
     `setRamseyNumber_pathGraph_le_repaired_real`) and tightness witnesses
     (`diagSetRamseyNumber_pathGraph_two`, `setRamseyNumber_pathGraph_two_all`,
     `diagSetRamseyNumber_pathGraph_three_three_two`).
   - Concrete counterexample `not_cor_pn_even_literal` showing
     $\mathrm{R}_{4,2}(P_4) \ne 4(4 - 2)/(2 \cdot 2) = 2$, together with the two-sided sandwich
     $r(n - 2)/(2s) + 1 \le \mathrm{R}_{r,s}(P_n) \le r(n - 2)/s + 2$
     (`diagSetRamseyNumber_pathGraph_even_bounds`).

## Main declarations

- `Papers.arxiv_2505_20652.colorBlockPalette`,
  `Papers.arxiv_2505_20652.disjoint_colorBlockPalette`,
  `Papers.arxiv_2505_20652.inter_colorBlockPalette_eq_empty`: contiguous $s$-element color blocks
  and their pairwise disjointness.
- `Papers.arxiv_2505_20652.le_setRamseyNumber_pathGraph`: matching-decomposition lower bound for
  $\mathrm{R}_{r,s}(P_{n_1}, \ldots, P_{n_r})$.
- `Papers.arxiv_2505_20652.not_cor_ps_literal`: counterexample to the literal upper bound in
  `\label{cor-PS}` at $(r, s) = (3, 2)$ and $(n_1, n_2, n_3) = (3, 4, 4)$.
- `Papers.arxiv_2505_20652.setRamseyNumber_pathGraph_le_repaired`,
  `Papers.arxiv_2505_20652.setRamseyNumber_pathGraph_le_repaired_real`: sharp repaired upper
  bound $\mathrm{R}_{r,s}(P_{n_1}, \ldots, P_{n_r}) \le
  \lfloor \sum_{i=1}^r (n_i - 2)/s \rfloor + 2$.
- `Papers.arxiv_2505_20652.diagSetRamseyNumber_pathGraph_two`,
  `Papers.arxiv_2505_20652.setRamseyNumber_pathGraph_two_all`,
  `Papers.arxiv_2505_20652.diagSetRamseyNumber_pathGraph_three_three_two`: sharpness witnesses.
- `Papers.arxiv_2505_20652.not_cor_pn_even_literal`: counterexample to the literal equality in
  `\label{cor:A-Pn-Pn}` at $(r, s, n) = (4, 2, 4)$.
- `Papers.arxiv_2505_20652.diagSetRamseyNumber_pathGraph_even_bounds`: two-sided sandwich for
  even diagonal path set-coloring Ramsey numbers.

## Source correspondence

Source file: `main.tex` (`arXiv:2505.20652v1`):

- Section 2.1, `\label{th-PL}` (lines 291–339): `le_setRamseyNumber_pathGraph`.
- Section 2.1, Fact 1 (`\label{fact1}`, lines 299–301): `colorBlockPalette`,
  `colorBlockPalette_def`, `mem_colorBlockPalette_iff`, `disjoint_colorBlockPalette`,
  `inter_colorBlockPalette_eq_empty`.
- Section 2.1, `\label{cor-PS}` (lines 272–289): `not_cor_ps_literal`,
  `setRamseyNumber_pathGraph_le_repaired`, `setRamseyNumber_pathGraph_le_repaired_real`,
  `diagSetRamseyNumber_pathGraph_two`, `setRamseyNumber_pathGraph_two_all`,
  `diagSetRamseyNumber_pathGraph_three_three_two`.
- Section 2.1, `\label{cor:A-Pn-Pn}` (lines 342–350): `not_cor_pn_even_literal`,
  `diagSetRamseyNumber_pathGraph_even_bounds`.

## Formalization Notes

1. **Section 2.1, `\label{cor-PS}` (lines 272–289)**: states the upper bound
   $\mathrm{R}_{r,s}(P_{n_1}, \ldots, P_{n_r}) \le \sum_{i=1}^r (n_i - 2)/(2s) + 1/2$, which
   misses a factor of $2$ (from $\mathrm{ex}(N, P_k) \le (k - 2)N/2$ vs. $\binom{N}{2} = N(N-1)/2$)
   and the additive $+2$ shift required when $n_i = 2$. Formalized as `not_cor_ps_literal` and
   repaired in `setRamseyNumber_pathGraph_le_repaired` /
   `setRamseyNumber_pathGraph_le_repaired_real`.
2. **Section 2.1, `\label{cor:A-Pn-Pn}` (lines 342–350)**: states the exact equality
   $\mathrm{R}_{r,s}(P_n) = r(n - 2)/(2s)$ for even $n$ when $s \mid r$, inherited from the
   factor-of-$2$ slip in `\label{cor-PS}`. Formalized as `not_cor_pn_even_literal` and repaired as
   the sandwich `diagSetRamseyNumber_pathGraph_even_bounds`.
-/

public section

open scoped BigOperators SimpleGraph

namespace Papers.arxiv_2505_20652

/-! ### 1. Matching-Decomposition Lower Bound for Path Set-Coloring Ramsey Numbers -/

private lemma card_colorBlock {r s c : ℕ} (hcs : (c + 1) * s ≤ r) :
    (Finset.univ.filter (fun i : Fin r ↦ c * s ≤ i.val ∧ i.val < (c + 1) * s)).card = s := by
  have hcs_eq : c * s + s = (c + 1) * s := by ring
  let f : Fin s → Fin r := fun j ↦ ⟨c * s + j.val, by have := j.isLt; omega⟩
  have hf_inj : Function.Injective f := fun j₁ j₂ h ↦ by
    have hv : c * s + j₁.val = c * s + j₂.val := congrArg Fin.val h
    exact Fin.ext (by omega)
  have himg : Finset.univ.filter (fun i : Fin r ↦ c * s ≤ i.val ∧ i.val < (c + 1) * s) =
      (Finset.univ : Finset (Fin s)).image f := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨⟨i.val - c * s, by omega⟩, Fin.ext (show c * s + (i.val - c * s) = i.val by omega)⟩
    · rintro ⟨j, rfl⟩
      have := j.isLt; change c * s ≤ c * s + j.val ∧ c * s + j.val < (c + 1) * s; omega
  rw [himg, Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]

/-- The `c`-th contiguous `s`-element color block
`{i : Fin r | c * s ≤ i.val ∧ i.val < (c + 1) * s}` in `ColorPalette r s`, for `(c + 1) * s ≤ r`
(encoding $C_{c + 1} = \{c s + 1, \ldots, (c + 1) s\}$ in 0-indexed colors). -/
def colorBlockPalette {r s : ℕ} (c : ℕ) (hcs : (c + 1) * s ≤ r) : ColorPalette r s :=
  ⟨Finset.univ.filter (fun i : Fin r ↦ c * s ≤ i.val ∧ i.val < (c + 1) * s), card_colorBlock hcs⟩

/-- Underlying color finset of `colorBlockPalette`. -/
lemma colorBlockPalette_def {r s : ℕ} (c : ℕ) (hcs : (c + 1) * s ≤ r) :
    (colorBlockPalette c hcs).1 =
      Finset.univ.filter (fun i : Fin r ↦ c * s ≤ i.val ∧ i.val < (c + 1) * s) := by
  rfl

@[simp]
lemma mem_colorBlockPalette_iff {r s c : ℕ} (hcs : (c + 1) * s ≤ r) (i : Fin r) :
    i ∈ (colorBlockPalette c hcs).1 ↔ c * s ≤ i.val ∧ i.val < (c + 1) * s := by
  simp [colorBlockPalette]

/-- **Pairwise disjointness of contiguous color blocks**: distinct color blocks
`colorBlockPalette c₁ hc₁` and `colorBlockPalette c₂ hc₂` have disjoint underlying color sets. -/
theorem disjoint_colorBlockPalette {r s c₁ c₂ : ℕ} (hc₁ : (c₁ + 1) * s ≤ r)
    (hc₂ : (c₂ + 1) * s ≤ r) (hne : c₁ ≠ c₂) :
    Disjoint (colorBlockPalette c₁ hc₁).1 (colorBlockPalette c₂ hc₂).1 := by
  rw [Finset.disjoint_left]
  intro i hi₁ hi₂
  rw [mem_colorBlockPalette_iff] at hi₁ hi₂
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have : (c₁ + 1) * s ≤ c₂ * s := Nat.mul_le_mul_right s hlt
    omega
  · have : (c₂ + 1) * s ≤ c₁ * s := Nat.mul_le_mul_right s hgt
    omega

/-- Distinct contiguous color blocks `colorBlockPalette c₁ hc₁` and `colorBlockPalette c₂ hc₂`
have empty intersection ($C_i \cap C_j = \emptyset$ for $i \ne j$). -/
theorem inter_colorBlockPalette_eq_empty {r s c₁ c₂ : ℕ} (hc₁ : (c₁ + 1) * s ≤ r)
    (hc₂ : (c₂ + 1) * s ≤ r) (hne : c₁ ≠ c₂) :
    (colorBlockPalette c₁ hc₁).1 ∩ (colorBlockPalette c₂ hc₂).1 = ∅ :=
  Finset.disjoint_iff_inter_eq_empty.mp (disjoint_colorBlockPalette hc₁ hc₂ hne)

private lemma copy_pathGraph_cluster_bound {q t k : ℕ} (hk : 1 ≤ k)
    {H : SimpleGraph (Fin q × Fin t)} (g : SimpleGraph.Copy (SimpleGraph.pathGraph k) H)
    {S : Finset (Fin q)} (h0 : (g ⟨0, hk⟩).1 ∈ S)
    (hclosed : ∀ {x y : Fin q × Fin t}, H.Adj x y → x.1 ∈ S → y.1 ∈ S) :
    k ≤ S.card * t := by
  have hall : ∀ a : ℕ, (ha : a < k) → (g ⟨a, ha⟩).1 ∈ S := by
    intro a
    induction a with
    | zero => intro _; exact h0
    | succ a ih =>
      intro ha
      have hadj : (SimpleGraph.pathGraph k).Adj ⟨a, by omega⟩ ⟨a + 1, ha⟩ :=
        SimpleGraph.pathGraph_adj.mpr (Or.inl rfl)
      exact hclosed (g.toHom.map_adj hadj) (ih (by omega))
  have hsub : (Finset.univ : Finset (Fin k)).map ⟨g, g.injective⟩ ⊆
      S ×ˢ (Finset.univ : Finset (Fin t)) := by
    intro z hz
    obtain ⟨idx, -, rfl⟩ := Finset.mem_map.mp hz
    exact Finset.mem_product.mpr ⟨hall idx.val idx.isLt, Finset.mem_univ _⟩
  have hc := Finset.card_le_card hsub
  rwa [Finset.card_map, Finset.card_univ, Fintype.card_fin, Finset.card_product,
    Finset.card_univ, Fintype.card_fin] at hc

/-- **Matching-decomposition lower bound for path set-coloring Ramsey numbers**: for `1 ≤ s < r`
and any monotone family `n : Fin r → ℕ` with `2 ≤ n i` for all `i`,
$\mathrm{R}_{r,s}(P_{n_1}, \ldots, P_{n_r}) \ge
\lfloor (n_1 - 1)/2 \rfloor \lfloor r/s \rfloor + 1$. -/
theorem le_setRamseyNumber_pathGraph {r s : ℕ} (hs : 1 ≤ s) (hrs : s < r) (n : Fin r → ℕ)
    (hn2 : ∀ i, 2 ≤ n i) (hmono : Monotone n) :
    ((n ⟨0, by omega⟩ - 1) / 2) * (r / s) + 1 ≤
      setRamseyNumber r s (fun i ↦ SimpleGraph.pathGraph (n i)) := by
  classical
  set i₀ : Fin r := ⟨0, by omega⟩
  set t := (n i₀ - 1) / 2
  set q := r / s
  have hn_ge : ∀ i : Fin r, 2 * t + 1 ≤ n i := fun i ↦ by
    have hle : n i₀ ≤ n i := hmono (Fin.mk_le_mk.mpr (Nat.zero_le _))
    have h2 := hn2 i₀; omega
  have hqs : q * s ≤ r := Nat.div_mul_le_self r s
  have hq1 : 1 ≤ q := Nat.div_pos hrs.le hs
  suffices hlt : t * q < setRamseyNumber r s (fun i ↦ SimpleGraph.pathGraph (n i)) by omega
  rw [lt_setRamseyNumber_iff hs]
  rcases Nat.eq_zero_or_pos t with ht0 | ht_pos
  · rw [ht0, zero_mul]
    rintro hR
    obtain ⟨S₀⟩ := nonempty_colorPalette_iff.mpr hrs.le
    obtain ⟨i, ⟨g⟩⟩ := hR (constSetEdgeColoring ⊤ S₀.2)
    have hle := Fintype.card_le_of_injective g g.injective
    rw [Fintype.card_fin, Fintype.card_fin] at hle; have := hn2 i; omega
  have eIso : (⊤ : SimpleGraph (Fin (t * q))) ≃g (⊤ : SimpleGraph (Fin q × Fin t)) :=
    SimpleGraph.Iso.completeGraph ((finCongr (mul_comm t q)).trans finProdFinEquiv.symm)
  rw [isSetEdgeRamsey_congr_host eIso]
  rintro hR
  obtain ⟨M, hM, hdisj, hcov, -⟩ := exists_matching_edge_partition_top q
  obtain ⟨_, huniq_nb⟩ := existsUnique_mem_matching_partition_of_ne hM hdisj hcov
  have block_le : ∀ c : Fin q, (c.val + 1) * s ≤ r := fun c ↦
    (Nat.mul_le_mul_right s c.isLt).trans hqs
  have hex_edge : ∀ e' : Sym2 (Fin q), ¬ e'.IsDiag → ∃ c : Fin q, e' ∈ (M c).edgeSet :=
    fun e' hd ↦ by
      have htop : e' ∈ (⊤ : SimpleGraph (Fin q)).edgeSet := by
        simpa [SimpleGraph.edgeSet_top] using hd
      rwa [← hcov, Set.mem_iUnion] at htop
  let χ₀ : SetEdgeColoring (⊤ : SimpleGraph (Fin q × Fin t)) r s := fun e ↦
    if hd : (e.1.map Prod.fst).IsDiag then colorBlockPalette 0 (block_le ⟨0, hq1⟩)
    else colorBlockPalette (hex_edge _ hd).choose.val (block_le _)
  have hχ₀_get : ∀ (x y : Fin q × Fin t) (hxy : x ≠ y),
      χ₀.get x y hxy =
        if hd : (s(x.1, y.1) : Sym2 (Fin q)).IsDiag then colorBlockPalette 0 (block_le ⟨0, hq1⟩)
        else colorBlockPalette (hex_edge _ hd).choose.val (block_le _) :=
    fun _ _ _ ↦ rfl
  obtain ⟨i, ⟨g⟩⟩ := hR χ₀
  have hni_pos : 1 ≤ n i := by have := hn2 i; omega
  by_cases hi_big : q * s ≤ i.val
  · have hadj := g.toHom.map_adj (SimpleGraph.pathGraph_adj.mpr (Or.inl rfl) :
      (SimpleGraph.pathGraph (n i)).Adj ⟨0, by omega⟩ ⟨1, hn2 i⟩)
    obtain ⟨hxy, hmem⟩ := (colorGraph_adj χ₀ i _ _).mp hadj
    rw [hχ₀_get] at hmem
    split_ifs at hmem with hd
    · have hm := (mem_colorBlockPalette_iff _ i).mp hmem
      have : 1 * s ≤ q * s := Nat.mul_le_mul_right s hq1; omega
    · have hm := (mem_colorBlockPalette_iff _ i).mp hmem
      have hc_lt := (hex_edge _ hd).choose.isLt
      have : ((hex_edge _ hd).choose.val + 1) * s ≤ q * s := Nat.mul_le_mul_right s hc_lt; omega
  · let c₀ : ℕ := i.val / s
    have hc₀_lt : c₀ < q := Nat.div_lt_of_lt_mul (by rw [mul_comm]; omega)
    let cFin : Fin q := ⟨c₀, hc₀_lt⟩
    have hi_c₀ : c₀ * s ≤ i.val ∧ i.val < (c₀ + 1) * s := by
      have h1 : s * c₀ ≤ i.val := Nat.mul_div_le i.val s
      have h2 : i.val < s * (c₀ + 1) := Nat.lt_mul_div_succ i.val hs
      have e1 : c₀ * s = s * c₀ := mul_comm c₀ s
      have e2 : (c₀ + 1) * s = s * (c₀ + 1) := mul_comm (c₀ + 1) s
      omega
    have hi_mem_c₀ : i ∈ (colorBlockPalette c₀ (block_le cFin)).1 :=
      (mem_colorBlockPalette_iff (block_le cFin) i).mpr hi_c₀
    have block_eq : ∀ b : ℕ, (hb : (b + 1) * s ≤ r) →
        i ∈ (colorBlockPalette b hb).1 → b = c₀ := fun b hb hmem ↦ by
      by_contra hne_b
      exact Finset.disjoint_left.mp
        (disjoint_colorBlockPalette hb (block_le cFin) hne_b) hmem hi_mem_c₀
    let u₀ : Fin q := (g ⟨0, hni_pos⟩).1
    let S : Finset (Fin q) := insert u₀ (Finset.univ.filter fun v ↦ (M cFin).Adj u₀ v)
    have hfilt_le : (Finset.univ.filter fun v ↦ (M cFin).Adj u₀ v).card ≤ 1 := by
      rw [Finset.card_le_one_iff]
      intro v₁ v₂ hv₁ hv₂
      exact huniq_nb cFin (Finset.mem_filter.mp hv₁).2 (Finset.mem_filter.mp hv₂).2
    have hScard : S.card ≤ 2 := (Finset.card_insert_le _ _).trans (by omega)
    have hle := copy_pathGraph_cluster_bound hni_pos g (S := S) (Finset.mem_insert_self _ _)
      fun {x y} hadj hx ↦ by
        obtain ⟨hxy, hmem⟩ := (colorGraph_adj χ₀ i x y).mp hadj
        rw [hχ₀_get] at hmem
        split_ifs at hmem with hd
        · exact (Sym2.mk_isDiag_iff.mp hd) ▸ hx
        · have hc_eq : (hex_edge _ hd).choose = cFin := Fin.ext (block_eq _ _ hmem)
          have hadj_M : (M cFin).Adj x.1 y.1 :=
            SimpleGraph.Subgraph.mem_edgeSet.mp (hc_eq ▸ (hex_edge _ hd).choose_spec)
          rcases Finset.mem_insert.mp hx with hx_eq | hx_f
          · exact Finset.mem_insert_of_mem
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx_eq ▸ hadj_M⟩)
          · have hux : (M cFin).Adj x.1 u₀ := (Finset.mem_filter.mp hx_f).2.symm
            exact (huniq_nb cFin hadj_M hux) ▸ Finset.mem_insert_self _ _
    have := Nat.mul_le_mul_right t hScard
    have := hn_ge i; omega

/-! ### 2. Counterexamples, Sharp Repaired Upper Bounds, and Even-Path Sandwich -/

private lemma two_mul_extremalNumber_pathGraph_le_linear (N k : ℕ) (hk : 2 ≤ k) :
    2 * SimpleGraph.extremalNumber N (SimpleGraph.pathGraph k) ≤ (k - 2) * N := by
  suffices h : SimpleGraph.extremalNumber N (SimpleGraph.pathGraph k) ≤ ((k - 2) * N) / 2 by omega
  rw [← Fintype.card_fin N, SimpleGraph.extremalNumber_le_iff]
  intro G _ hfree
  have hpf : G.IsPathGraphFree (k - 1) := isPathGraphFree_of_free_pathGraph hk hfree
  have hle := hpf.two_mul_card_edgeFinset_le (by omega)
  rw [Fintype.card_fin] at hle ⊢
  have hsub : k - 1 - 1 = k - 2 := by omega
  rw [hsub] at hle
  omega

/-- **Counterexample to the unscaled path set-coloring Ramsey upper bound**: at `r = 3`, `s = 2`,
and `(n_1, n_2, n_3) = (3, 4, 4)`, all standing hypotheses hold (`1 ≤ s < r` and `2 ≤ n_i`), while
$\mathrm{R}_{3,2}(P_3, P_4, P_4) = 4 > 7/4 = \sum_{i=1}^3 (n_i - 2)/(2s) + 1/2$. -/
theorem not_cor_ps_literal :
    1 ≤ 2 ∧ 2 < 3 ∧ (∀ i : Fin 3, 2 ≤ ![3, 4, 4] i) ∧
      (∑ i : Fin 3, ((![3, 4, 4] i : ℝ) - 2) / (2 * 2)) + 1 / 2 <
        (setRamseyNumber 3 2 (fun i : Fin 3 ↦ SimpleGraph.pathGraph (![3, 4, 4] i)) : ℝ) := by
  refine ⟨by decide, by decide, fun i ↦ by fin_cases i <;> decide, ?_⟩
  rw [setRamseyNumber_path_three_path_path (by decide), Fin.sum_univ_three]
  norm_num

/-- **Sharp repaired upper bound for path set-coloring Ramsey numbers** (integer form): for
`1 ≤ s < r` and `2 ≤ n i` (`i : Fin r`),
$\mathrm{R}_{r,s}(P_{n_1}, \ldots, P_{n_r}) \le \lfloor \sum_{i=1}^r (n_i - 2)/s \rfloor + 2$. -/
theorem setRamseyNumber_pathGraph_le_repaired {r s : ℕ} (hs : 1 ≤ s) (hrs : s < r)
    (n : Fin r → ℕ) (hn2 : ∀ i, 2 ≤ n i) :
    setRamseyNumber r s (fun i ↦ SimpleGraph.pathGraph (n i)) ≤
      ⌊∑ i : Fin r, ((n i : ℝ) - 2) / (s : ℝ)⌋₊ + 2 := by
  have : Nonempty (ColorPalette r s) := nonempty_colorPalette_iff.mpr hrs.le
  set M := ⌊∑ i : Fin r, ((n i : ℝ) - 2) / (s : ℝ)⌋₊
  set N := M + 2
  refine setRamseyNumber_le_of_sum_extremalNumber_lt hs _ ?_
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
  have hlt_floor : ∑ i : Fin r, ((n i : ℝ) - 2) / (s : ℝ) < (M : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have hsum_real : (∑ i : Fin r, ((n i - 2 : ℕ) : ℝ)) < (s : ℝ) * ((M + 1 : ℕ) : ℝ) := by
    have hmul : (∑ i : Fin r, ((n i : ℝ) - 2) / (s : ℝ)) * (s : ℝ) =
        ∑ i : Fin r, ((n i - 2 : ℕ) : ℝ) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [div_mul_cancel₀ _ hs_pos.ne', Nat.cast_sub (hn2 i), Nat.cast_ofNat]
    have hm := mul_lt_mul_of_pos_right hlt_floor hs_pos
    rw [hmul] at hm
    simpa [mul_comm, Nat.cast_add, Nat.cast_one] using hm
  have hsum_nat : ∑ i : Fin r, (n i - 2) < s * (N - 1) := by
    have h1 : ((∑ i : Fin r, (n i - 2) : ℕ) : ℝ) < ((s * (M + 1) : ℕ) : ℝ) := by
      simpa [Nat.cast_sum, Nat.cast_mul] using hsum_real
    have h2 : ∑ i : Fin r, (n i - 2) < s * (M + 1) := Nat.cast_lt.mp h1
    simpa [N] using h2
  have h2sum : 2 * ∑ i : Fin r, SimpleGraph.extremalNumber N (SimpleGraph.pathGraph (n i)) ≤
      (∑ i : Fin r, (n i - 2)) * N := by
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ ↦ two_mul_extremalNumber_pathGraph_le_linear N (n i) (hn2 i)
  have hN_pos : 0 < N := by omega
  have hstrict : (∑ i : Fin r, (n i - 2)) * N < s * (N - 1) * N :=
    Nat.mul_lt_mul_of_pos_right hsum_nat hN_pos
  have hchoose : 2 * N.choose 2 = N * (N - 1) := by
    obtain ⟨c, hc⟩ := Nat.even_mul_pred_self N
    rw [Nat.choose_two_right, hc]; omega
  have hgoal2 : 2 * ∑ i : Fin r, SimpleGraph.extremalNumber N (SimpleGraph.pathGraph (n i)) <
      2 * (s * N.choose 2) := by
    calc 2 * ∑ i : Fin r, SimpleGraph.extremalNumber N (SimpleGraph.pathGraph (n i))
        ≤ (∑ i : Fin r, (n i - 2)) * N := h2sum
      _ < s * (N - 1) * N := hstrict
      _ = s * (N * (N - 1)) := by ring
      _ = 2 * (s * N.choose 2) := by rw [← hchoose]; ring
  omega

/-- **Sharp repaired upper bound for path set-coloring Ramsey numbers** (real form): for
`1 ≤ s < r` and `2 ≤ n i` (`i : Fin r`),
$\mathrm{R}_{r,s}(P_{n_1}, \ldots, P_{n_r}) \le \sum_{i=1}^r (n_i - 2)/s + 2$. -/
theorem setRamseyNumber_pathGraph_le_repaired_real {r s : ℕ} (hs : 1 ≤ s) (hrs : s < r)
    (n : Fin r → ℕ) (hn2 : ∀ i, 2 ≤ n i) :
    (setRamseyNumber r s (fun i ↦ SimpleGraph.pathGraph (n i)) : ℝ) ≤
      (∑ i : Fin r, ((n i : ℝ) - 2) / (s : ℝ)) + 2 := by
  have hle : (setRamseyNumber r s (fun i ↦ SimpleGraph.pathGraph (n i)) : ℝ) ≤
      ((⌊∑ i : Fin r, ((n i : ℝ) - 2) / (s : ℝ)⌋₊ + 2 : ℕ) : ℝ) := by
    exact_mod_cast setRamseyNumber_pathGraph_le_repaired hs hrs n hn2
  have hnn : 0 ≤ ∑ i : Fin r, ((n i : ℝ) - 2) / (s : ℝ) :=
    Finset.sum_nonneg fun i _ ↦ div_nonneg
      (by
        have h2 : (2 : ℝ) ≤ (n i : ℝ) := by exact_mod_cast hn2 i
        linarith)
      (by positivity)
  have hfl : (⌊∑ i : Fin r, ((n i : ℝ) - 2) / (s : ℝ)⌋₊ : ℝ) ≤
      ∑ i : Fin r, ((n i : ℝ) - 2) / (s : ℝ) := Nat.floor_le hnn
  push_cast at hle
  linarith

/-- For every `1 ≤ s < r`, the diagonal set-coloring Ramsey number of `P_2` equals `2`, witnessing
sharpness of the `+ 2` additive term in `setRamseyNumber_pathGraph_le_repaired`. -/
theorem diagSetRamseyNumber_pathGraph_two {r s : ℕ} (hs : 1 ≤ s) (hrs : s < r) :
    diagSetRamseyNumber r s (SimpleGraph.pathGraph 2) = 2 := by
  apply le_antisymm
  · have h := setRamseyNumber_pathGraph_le_repaired hs hrs (fun _ ↦ 2) (fun _ ↦ le_rfl)
    have hz : (∑ _i : Fin r, (((2 : ℕ) : ℝ) - 2) / (s : ℝ)) = 0 := by norm_num
    rw [hz, Nat.floor_zero, zero_add] at h
    exact h
  · have hne1 : ¬ IsSetEdgeRamsey (⊤ : SimpleGraph (Fin 1)) r s
        (fun _ ↦ SimpleGraph.pathGraph 2) := by
      rintro hR
      obtain ⟨S₀⟩ := nonempty_colorPalette_iff.mpr hrs.le
      obtain ⟨_, ⟨g⟩⟩ := hR (constSetEdgeColoring ⊤ S₀.2)
      have hle := Fintype.card_le_of_injective g g.injective
      rw [Fintype.card_fin, Fintype.card_fin] at hle; omega
    have hlt1 : 1 < diagSetRamseyNumber r s (SimpleGraph.pathGraph 2) :=
      (lt_setRamseyNumber_iff hs).mpr hne1
    omega

/-- Sharpness witness `(r, s) = (3, 2)` and `n = (2, 2, 2)` for
`setRamseyNumber_pathGraph_le_repaired`: both sides equal `2`. -/
theorem setRamseyNumber_pathGraph_two_all :
    setRamseyNumber 3 2 (fun _ : Fin 3 ↦ SimpleGraph.pathGraph 2) = 2 :=
  diagSetRamseyNumber_pathGraph_two (by decide) (by decide)

/-- Sharpness witness `(r, s, n) = (3, 2, 3)` for `setRamseyNumber_pathGraph_le_repaired`:
$\mathrm{R}_{3,2}(P_3, P_3, P_3) = 3 = \lfloor 3/2 \rfloor + 2$. -/
theorem diagSetRamseyNumber_pathGraph_three_three_two :
    diagSetRamseyNumber 3 2 (SimpleGraph.pathGraph 3) = 3 := by
  rw [diagSetRamseyNumber_def]
  refine (setRamseyNumber_congr fun i ↦ ?_).trans
    (setRamseyNumber_path_three_path_path (n := 3) (by decide))
  rcases i with ⟨_ | _ | _ | i, hi⟩
  · exact .refl
  · exact .refl
  · exact .refl
  · omega

/-- **Counterexample to the literal equality in `\label{cor:A-Pn-Pn}`**: at `r = 4`, `s = 2`, and
`n = 4`, all standing hypotheses hold (`1 ≤ s < r`, `s ∣ r`, `2 ≤ n`, `Even n`), while
$\mathrm{R}_{4,2}(P_4) \ne 4(4 - 2)/(2 \cdot 2) = 2$. -/
theorem not_cor_pn_even_literal :
    1 ≤ 2 ∧ 2 < 4 ∧ 2 ∣ 4 ∧ 2 ≤ 4 ∧ Even 4 ∧
      (diagSetRamseyNumber 4 2 (SimpleGraph.pathGraph 4) : ℝ) ≠
        (4 * ((4 : ℝ) - 2)) / (2 * 2) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, ?_⟩
  have hge := le_setRamseyNumber_pathGraph (r := 4) (s := 2) (by decide) (by decide)
    (fun _ ↦ 4) (fun _ ↦ by decide) monotone_const
  rw [← diagSetRamseyNumber_def] at hge
  have hge3 : 3 ≤ diagSetRamseyNumber 4 2 (SimpleGraph.pathGraph 4) := by omega
  have hge_real : (3 : ℝ) ≤ (diagSetRamseyNumber 4 2 (SimpleGraph.pathGraph 4) : ℝ) := by
    exact_mod_cast hge3
  norm_num; linarith

/-- **Two-sided sandwich for even diagonal path set-coloring Ramsey numbers**: if `1 ≤ s < r`,
`s ∣ r`, `2 ≤ n`, and `Even n`, then
$r(n - 2)/(2s) + 1 \le \mathrm{R}_{r,s}(P_n) \le r(n - 2)/s + 2$. -/
theorem diagSetRamseyNumber_pathGraph_even_bounds {r s n : ℕ} (hs : 1 ≤ s) (hrs : s < r)
    (hdvd : s ∣ r) (hn2 : 2 ≤ n) (heven : Even n) :
    r * (n - 2) / (2 * s) + 1 ≤ diagSetRamseyNumber r s (SimpleGraph.pathGraph n) ∧
      diagSetRamseyNumber r s (SimpleGraph.pathGraph n) ≤ r * (n - 2) / s + 2 := by
  obtain ⟨q, rfl⟩ := hdvd
  obtain ⟨k, rfl⟩ := heven
  have hk1 : 1 ≤ k := by omega
  have hq1 : 1 ≤ q := by
    by_contra hq0
    have : q = 0 := by omega
    subst this; omega
  constructor
  · have hlow := le_setRamseyNumber_pathGraph hs hrs (fun _ ↦ k + k) (fun _ ↦ hn2) monotone_const
    rw [← diagSetRamseyNumber_def] at hlow
    have hdiv1 : (k + k - 1) / 2 = k - 1 := by omega
    have hdiv2 : (s * q) / s = q := Nat.mul_div_right q hs
    have hdiv3 : s * q * (k + k - 2) / (2 * s) = (k - 1) * q := by
      have heq : s * q * (k + k - 2) = (2 * s) * ((k - 1) * q) := by
        have : k + k - 2 = 2 * (k - 1) := by omega
        rw [this]; ring
      rw [heq, Nat.mul_div_right _ (by omega)]
    rw [hdiv1, hdiv2] at hlow
    rw [hdiv3]
    exact hlow
  · have hup := setRamseyNumber_pathGraph_le_repaired hs hrs (fun _ ↦ k + k) (fun _ ↦ hn2)
    rw [← diagSetRamseyNumber_def] at hup
    have hsum_eq : (∑ _i : Fin (s * q), (((k + k : ℕ) : ℝ) - 2) / (s : ℝ)) =
        ((q * (k + k - 2) : ℕ) : ℝ) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hs_ne : (s : ℝ) ≠ 0 := by positivity
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hn2, Nat.cast_ofNat]
      field_simp [hs_ne]
    have hfl : ⌊∑ _i : Fin (s * q), (((k + k : ℕ) : ℝ) - 2) / (s : ℝ)⌋₊ = q * (k + k - 2) := by
      rw [hsum_eq, Nat.floor_natCast]
    have hdiv4 : s * q * (k + k - 2) / s = q * (k + k - 2) := by
      rw [mul_assoc, Nat.mul_div_right _ hs]
    rw [hfl] at hup
    rw [hdiv4]
    exact hup

end Papers.arxiv_2505_20652
