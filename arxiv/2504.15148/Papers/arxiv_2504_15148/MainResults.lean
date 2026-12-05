module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jehyun Lee, Melissa Keranen, "Uniformly
   resolvable decompositions of $K_v$ into $1$-factors and odd $n$-star factors",
   arXiv:2504.15148, https://arxiv.org/abs/2504.15148v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_15148.Defs

import PaperLib.Combinatorics.SimpleGraph.CycleDecomposition
import Mathlib.Tactic.Ring
import Papers.arxiv_2504_15148.ComplementFilling
import Papers.arxiv_2504_15148.NecessaryConditions
import Papers.arxiv_2504_15148.StarEdgeFactors
import Papers.arxiv_2504_15148.WeightedCycleOneFactors

/-!
# Uniformly Resolvable Decompositions of $K_v$ into $1$-Factors and Odd $n$-Star Factors

Weighted Hamiltonian cycle decompositions of $K_{m(t)}$ and $K_v$, almost uniformly resolvable
decompositions of edge-disjoint unions of weighted $m$-cycles, the main existence theorems for
$(K_2, K_{1, n})\text{-}\mathrm{URD}(K_v; r, s)$ on $v = m(n + 1)$ vertices for odd $m \ge 3$ and
even $m \ge 4$, necessary-and-sufficient characterizations in the regimes $r \ge m + n - 1$ (odd
$m$) and $r \ge m + 2n - 1$ (even $m$), and concrete existence and obstruction witnesses, proved
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2504_15148.exists_spanning_cycle_decomposition_of_odd`,
  `Papers.arxiv_2504_15148.exists_weightedCycle_decomposition_of_odd`,
  `Papers.arxiv_2504_15148.exists_spanning_cycle_decomposition_of_even`,
  `Papers.arxiv_2504_15148.exists_weightedCycle_decomposition_of_even`: decompositions of $K_m$,
  $K_{m(t)}$, and $K_v$ into spanning $m$-cycles, weighted $m$-cycles, fiber cliques, and (for
  even $m$) a weighted $1$-factor.
- `Papers.arxiv_2504_15148.weightedCyclesUnion_aurd`: existence of
  $(K_2, K_{1, n})\text{-}\mathrm{AURD}\bigl(\bigcup_{i = 1}^k C_{m(n + 1)}^i; 2n\ell,
  (n + 1)(k - \ell)\bigr)$ for $0 \le \ell \le k$.
- `Papers.arxiv_2504_15148.oddAdmissiblePairs`,
  `Papers.arxiv_2504_15148.evenAdmissiblePairs`,
  `Papers.arxiv_2504_15148.le_fst_of_mem_oddAdmissiblePairs`,
  `Papers.arxiv_2504_15148.le_fst_of_mem_evenAdmissiblePairs`: the admissible parameter sets
  $\mathcal{J}$ and their minimum $1$-factor counts.
- `Papers.arxiv_2504_15148.oddResult_of_le`, `Papers.arxiv_2504_15148.oddResult`,
  `Papers.arxiv_2504_15148.evenResult_of_le`, `Papers.arxiv_2504_15148.evenResult`: main
  existence theorems for $(K_2, K_{1, n})\text{-}\mathrm{URD}(K_{m(n + 1)}; r, s)$.
- `Papers.arxiv_2504_15148.hasCompleteURD_odd_iff_of_ge`,
  `Papers.arxiv_2504_15148.hasCompleteURD_even_iff_of_ge`: necessary-and-sufficient
  characterizations when $r \ge m + n - 1$ (odd $m \ge 3$) and $r \ge m + 2n - 1$ (even
  $m \ge 4$).
- `Papers.arxiv_2504_15148.hasCompleteURD_twenty_thirteen_four`,
  `Papers.arxiv_2504_15148.hasCompleteURD_eighteen_seven_six`,
  `Papers.arxiv_2504_15148.hasCompleteURD_twenty_four_seventeen_four`,
  `Papers.arxiv_2504_15148.not_hasCompleteURD_twelve_three_three`: concrete existence and
  obstruction witnesses.

## Source correspondence

- Section 3, Equation (2) (lines 189--210), Section 4 (lines 442--458), and Section 5,
  Theorem 5.1 (`\label{oddResult}`, lines 518--533), Theorem 5.2 (`\label{evenResult}`,
  lines 538--554), and concluding regime analysis (lines 560--568) of
  `main.tex` (`arXiv:2504.15148v1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2504_15148

open SimpleGraph

/-! ### Weighted Hamiltonian Cycle Decompositions of $K_{m(t)}$ and $K_v$ -/

/-- Every finite complete graph on `V` of odd cardinality `m ≥ 3` decomposes into `(m - 1) / 2`
pairwise edge-disjoint spanning subgraphs each isomorphic to `SimpleGraph.cycleGraph m`. -/
theorem exists_spanning_cycle_decomposition_of_odd {V : Type*} [Fintype V] {m : ℕ}
    (hcard : Fintype.card V = m) (hm_odd : Odd m) (hm3 : 3 ≤ m) :
    ∃ B : Fin ((m - 1) / 2) → SimpleGraph V,
      (∀ k, Nonempty (B k ≃g cycleGraph m)) ∧
      Pairwise (fun k₁ k₂ ↦ Disjoint (B k₁) (B k₂)) ∧
      (⨆ k, B k) = completeGraph V := by
  subst hcard
  obtain ⟨S, hS⟩ :=
    hasExactHDecomposition_iff.mp (walecki_odd_cycle_decomposition hm_odd hm3)
  exact ⟨fun k ↦ (S k).spanningCoe,
    fun k ↦ (hS.exists_spanning_iso (Fintype.card_fin _).symm k).2,
    hS.pairwise_disjoint, hS.iSup_eq⟩

/-- For any finite type `V` of odd cardinality `m ≥ 3` and any weight `t`, `completeGraph V`
decomposes into `(m - 1) / 2` pairwise edge-disjoint spanning `m`-cycles `B k` whose weighted
graphs `weightedGraph (B k) t` decompose `weightedGraph (completeGraph V) t` and, together with
`innerCliquesUnion V t`, cover `completeGraph (V × ZMod t)`. -/
theorem exists_weightedCycle_decomposition_of_odd {V : Type*} [Fintype V] {m : ℕ}
    (hcard : Fintype.card V = m) (hm_odd : Odd m) (hm3 : 3 ≤ m) (t : ℕ) :
    ∃ B : Fin ((m - 1) / 2) → SimpleGraph V,
      (∀ k, Nonempty (B k ≃g cycleGraph m)) ∧
      Pairwise (fun k₁ k₂ ↦ Disjoint (B k₁) (B k₂)) ∧
      (⨆ k, B k) = completeGraph V ∧
      (⨆ k, weightedGraph (B k) t) = weightedGraph (completeGraph V) t ∧
      (⨆ k, weightedGraph (B k) t) ⊔ innerCliquesUnion V t = completeGraph (V × ZMod t) := by
  obtain ⟨B, hiso, hdisj, hsup⟩ :=
    exists_spanning_cycle_decomposition_of_odd hcard hm_odd hm3
  have hw : (⨆ k, weightedGraph (B k) t) = weightedGraph (completeGraph V) t := by
    rw [← weightedGraph_iSup, hsup]
  refine ⟨B, hiso, hdisj, hsup, hw, ?_⟩
  rw [hw, weightedGraph_sup_innerCliquesUnion]

/-- Every finite complete graph on `V` of even cardinality `m ≥ 4` decomposes into a $1$-factor
`I` and `(m - 2) / 2` pairwise edge-disjoint spanning subgraphs each isomorphic to
`SimpleGraph.cycleGraph m` and edge-disjoint from `I`. -/
theorem exists_spanning_cycle_decomposition_of_even {V : Type*} [Fintype V] {m : ℕ}
    (hcard : Fintype.card V = m) (hm_even : Even m) (hm4 : 4 ≤ m) :
    ∃ (I : SimpleGraph V) (B : Fin ((m - 2) / 2) → SimpleGraph V),
      (completeGraph V).IsKFactor I 1 ∧
      (∀ k, Nonempty (B k ≃g cycleGraph m)) ∧
      Pairwise (fun k₁ k₂ ↦ Disjoint (B k₁) (B k₂)) ∧
      (∀ k, Disjoint (B k) I) ∧
      (⨆ k, B k) ⊔ I = completeGraph V := by
  subst hcard
  obtain ⟨F, hF⟩ := exists_isKFactorization_top_of_even_card (V := V) hm_even
  let I : SimpleGraph V := F ⟨0, by omega⟩
  have hI : (completeGraph V).IsKFactor I 1 := hF.isKFactor ⟨0, by omega⟩
  obtain ⟨S, hS⟩ :=
    hasExactHDecomposition_iff.mp (walecki_even_cycle_decomposition hm_even hm4 hI)
  refine ⟨I, fun k ↦ (S k).spanningCoe, hI,
    fun k ↦ (hS.exists_spanning_iso (Fintype.card_fin _).symm k).2,
    hS.pairwise_disjoint, fun k ↦ ?_, ?_⟩
  · rw [SimpleGraph.disjoint_left]
    intro u v hk hIu
    exact ((sdiff_adj _ _ _ _).mp ((S k).spanningCoe_le hk)).2 hIu
  · rw [hS.iSup_eq]
    ext u v
    simp only [sup_adj, sdiff_adj]
    by_cases huv : I.Adj u v
    · simp [huv, hI.le huv]
    · simp [huv]

/-- For any finite type `V` of even cardinality `m ≥ 4` and any weight `t`, `completeGraph V`
decomposes into a $1$-factor `I` and `(m - 2) / 2` pairwise edge-disjoint spanning `m`-cycles
`B k` edge-disjoint from `I`, inducing corresponding weighted decompositions of
`weightedGraph (completeGraph V) t` and `completeGraph (V × ZMod t)`. -/
theorem exists_weightedCycle_decomposition_of_even {V : Type*} [Fintype V] {m : ℕ}
    (hcard : Fintype.card V = m) (hm_even : Even m) (hm4 : 4 ≤ m) (t : ℕ) :
    ∃ (I : SimpleGraph V) (B : Fin ((m - 2) / 2) → SimpleGraph V),
      (completeGraph V).IsKFactor I 1 ∧
      (∀ k, Nonempty (B k ≃g cycleGraph m)) ∧
      Pairwise (fun k₁ k₂ ↦ Disjoint (B k₁) (B k₂)) ∧
      (∀ k, Disjoint (B k) I) ∧
      (⨆ k, B k) ⊔ I = completeGraph V ∧
      (⨆ k, weightedGraph (B k) t) ⊔ weightedGraph I t = weightedGraph (completeGraph V) t ∧
      (⨆ k, weightedGraph (B k) t) ⊔ innerCliquesUnion V t ⊔ weightedGraph I t =
        completeGraph (V × ZMod t) := by
  obtain ⟨I, B, hI, hiso, hdisj, hBI, hsup⟩ :=
    exists_spanning_cycle_decomposition_of_even hcard hm_even hm4
  have hw :
      (⨆ k, weightedGraph (B k) t) ⊔ weightedGraph I t = weightedGraph (completeGraph V) t := by
    rw [← weightedGraph_iSup, ← weightedGraph_sup, hsup]
  refine ⟨I, B, hI, hiso, hdisj, hBI, hsup, hw, ?_⟩
  calc
    (⨆ k, weightedGraph (B k) t) ⊔ innerCliquesUnion V t ⊔ weightedGraph I t
        = ((⨆ k, weightedGraph (B k) t) ⊔ weightedGraph I t) ⊔ innerCliquesUnion V t := by
          rw [sup_assoc, sup_comm (innerCliquesUnion V t), ← sup_assoc]
    _ = weightedGraph (completeGraph V) t ⊔ innerCliquesUnion V t := by rw [hw]
    _ = completeGraph (V × ZMod t) := weightedGraph_sup_innerCliquesUnion

/-! ### Almost Uniformly Resolvable Decompositions of Unions of Weighted Cycles -/

private theorem sum_fin_ite_lt (k ℓ a b : ℕ) (hℓ : ℓ ≤ k) :
    (∑ i : Fin k, if i.val < ℓ then a else b) = a * ℓ + b * (k - ℓ) := by
  induction k with
  | zero =>
    have h0 : ℓ = 0 := by omega
    simp [h0]
  | succ k ih =>
    by_cases hlt : ℓ ≤ k
    · rw [Fin.sum_univ_castSucc]
      have hk : ¬ k < ℓ := by omega
      simp only [Fin.val_castSucc, Fin.val_last, hk, ↓reduceIte, ih hlt]
      have hsub : k + 1 - ℓ = (k - ℓ) + 1 := by omega
      rw [hsub]
      ring
    · have heq : ℓ = k + 1 := by omega
      subst heq
      simp only [Fin.is_lt, ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul, tsub_self, mul_zero, add_zero]
      ring

/-- For any family `B : Fin k → SimpleGraph V` of `k` pairwise edge-disjoint graphs each
isomorphic to `SimpleGraph.cycleGraph m` (`m ≥ 3`), odd `n`, and `ℓ ≤ k`, the union `⨆ i, B i`
admits a `(K₂, K_{1, n})`-almost uniformly resolvable decomposition of weight `n + 1` with
`2 * n * ℓ` `1`-factors and `(n + 1) * (k - ℓ)` `n`-star factors. -/
theorem weightedCyclesUnion_aurd {V : Type*} {m n k : ℕ} {B : Fin k → SimpleGraph V}
    (hiso : ∀ i, Nonempty (B i ≃g cycleGraph m))
    (hdisj : Pairwise (fun i j ↦ Disjoint (B i) (B j)))
    (hn_odd : Odd n) (hm3 : 3 ≤ m) {ℓ : ℕ} (hℓ : ℓ ≤ k) :
    HasAURD (⨆ i, B i) (n + 1) k2Graph (starK1n n) (2 * n * ℓ) ((n + 1) * (k - ℓ)) := by
  have hpiece : ∀ i : Fin k,
      HasAURD (B i) (n + 1) k2Graph (starK1n n)
        (if i.val < ℓ then 2 * n else 0) (if i.val < ℓ then 0 else n + 1) := by
    intro i
    by_cases hi : i.val < ℓ
    · simp only [hi, ↓reduceIte]
      exact weightedCycle_aurd_oneFactors_of_iso (hiso i) hn_odd hm3
    · simp only [hi, ↓reduceIte]
      exact weightedCycle_aurd_starFactors_of_iso (hiso i) hm3
  refine (HasAURD.iSup_fin hdisj hpiece).cast_counts ?_ ?_
  · rw [sum_fin_ite_lt k ℓ (2 * n) 0 hℓ]
    ring
  · rw [sum_fin_ite_lt k ℓ 0 (n + 1) hℓ]
    ring

/-! ### Admissible Factor-Count Sets -/

/-- The set $\mathcal{J}$ of admissible factor-count pairs `(r, s)` in the odd-`m` construction on
`v = m * (n + 1)` vertices: `r = 2 * n * ℓ + (m + n - 1)` and
`s = (n + 1) * ((m - 1) / 2 - ℓ)` for `0 ≤ ℓ ≤ (m - 1) / 2`. -/
def oddAdmissiblePairs (m n : ℕ) : Set (ℕ × ℕ) :=
  {p | ∃ ℓ ≤ (m - 1) / 2, p.1 = 2 * n * ℓ + (m + n - 1) ∧ p.2 = (n + 1) * ((m - 1) / 2 - ℓ)}

theorem oddAdmissiblePairs_def (m n : ℕ) :
    oddAdmissiblePairs m n =
      {p | ∃ ℓ ≤ (m - 1) / 2,
        p.1 = 2 * n * ℓ + (m + n - 1) ∧ p.2 = (n + 1) * ((m - 1) / 2 - ℓ)} := by rfl

@[simp, grind =]
theorem mem_oddAdmissiblePairs_iff {m n : ℕ} {p : ℕ × ℕ} :
    p ∈ oddAdmissiblePairs m n ↔
      ∃ ℓ ≤ (m - 1) / 2,
        p.1 = 2 * n * ℓ + (m + n - 1) ∧ p.2 = (n + 1) * ((m - 1) / 2 - ℓ) := by rfl

/-- Every admissible pair `(r, s) ∈ oddAdmissiblePairs m n` uses at least `m + n - 1`
`1`-factors. -/
theorem le_fst_of_mem_oddAdmissiblePairs {m n r s : ℕ}
    (h : (r, s) ∈ oddAdmissiblePairs m n) : m + n - 1 ≤ r := by
  obtain ⟨_, -, rfl, -⟩ := mem_oddAdmissiblePairs_iff.mp h
  omega

/-- The set $\mathcal{J}$ of admissible factor-count pairs `(r, s)` in the even-`m` construction
on `v = m * (n + 1)` vertices: `r = 2 * n * ℓ + (m + 2 * n - 1)` and
`s = (n + 1) * ((m - 2) / 2 - ℓ)` for `0 ≤ ℓ ≤ (m - 2) / 2`. -/
def evenAdmissiblePairs (m n : ℕ) : Set (ℕ × ℕ) :=
  {p | ∃ ℓ ≤ (m - 2) / 2,
    p.1 = 2 * n * ℓ + (m + 2 * n - 1) ∧ p.2 = (n + 1) * ((m - 2) / 2 - ℓ)}

theorem evenAdmissiblePairs_def (m n : ℕ) :
    evenAdmissiblePairs m n =
      {p | ∃ ℓ ≤ (m - 2) / 2,
        p.1 = 2 * n * ℓ + (m + 2 * n - 1) ∧ p.2 = (n + 1) * ((m - 2) / 2 - ℓ)} := by rfl

@[simp, grind =]
theorem mem_evenAdmissiblePairs_iff {m n : ℕ} {p : ℕ × ℕ} :
    p ∈ evenAdmissiblePairs m n ↔
      ∃ ℓ ≤ (m - 2) / 2,
        p.1 = 2 * n * ℓ + (m + 2 * n - 1) ∧ p.2 = (n + 1) * ((m - 2) / 2 - ℓ) := by rfl

/-- Every admissible pair `(r, s) ∈ evenAdmissiblePairs m n` uses at least `m + 2 * n - 1`
`1`-factors. -/
theorem le_fst_of_mem_evenAdmissiblePairs {m n r s : ℕ}
    (h : (r, s) ∈ evenAdmissiblePairs m n) : m + 2 * n - 1 ≤ r := by
  obtain ⟨_, -, rfl, -⟩ := mem_evenAdmissiblePairs_iff.mp h
  omega

/-! ### Main Existence Results for Odd and Even $m$ -/

/-- For odd `n`, odd `m ≥ 3`, and `ℓ ≤ (m - 1) / 2`, the complete graph of order `m * (n + 1)`
admits a `(K₂, K_{1, n})`-uniformly resolvable decomposition into `2 * n * ℓ + (m + n - 1)`
`1`-factors and `(n + 1) * ((m - 1) / 2 - ℓ)` `n`-star factors. -/
theorem oddResult_of_le {m n ℓ : ℕ} (hn_odd : Odd n) (hm_odd : Odd m) (hm3 : 3 ≤ m)
    (hℓ : ℓ ≤ (m - 1) / 2) :
    HasCompleteURD k2Graph (starK1n n) (m * (n + 1))
      (2 * n * ℓ + (m + n - 1)) ((n + 1) * ((m - 1) / 2 - ℓ)) := by
  have hcard : Fintype.card (Fin m × ZMod (n + 1)) = m * (n + 1) := by
    rw [Fintype.card_prod, Fintype.card_fin, ZMod.card]
  rw [hasCompleteURD_iff_of_card_eq hcard]
  obtain ⟨B, hiso, hdisj, hB_sup⟩ :=
    exists_spanning_cycle_decomposition_of_odd (Fintype.card_fin m) hm_odd hm3
  have hH_aurd : HasAURD (completeGraph (Fin m)) (n + 1) k2Graph (starK1n n)
      (2 * n * ℓ) ((n + 1) * ((m - 1) / 2 - ℓ)) := by
    rw [← hB_sup]
    exact weightedCyclesUnion_aurd hiso hdisj hn_odd hm3 hℓ
  have hfill : HasURD (complementHGraph (Fin m) (n + 1)) k2Graph (starK1n n)
      (m + (n - 1)) 0 := oddFilling_fin hm_odd hn_odd
  have hcomb := HasURD.sup_of_disjoint disjoint_nonzeroDiffGraph_complementHGraph
    (hasAURD_iff.mp hH_aurd) hfill
  rw [nonzeroDiffGraph_sup_complementHGraph] at hcomb
  exact hcomb.cast_counts (by obtain ⟨_, rfl⟩ := hn_odd; omega) (by omega)

/-- For odd `n`, odd `m ≥ 3`, and every pair `(r, s) ∈ oddAdmissiblePairs m n`, the complete graph
of order `m * (n + 1)` admits a `(K₂, K_{1, n})`-uniformly resolvable decomposition with `r`
`1`-factors and `s` `n`-star factors. -/
theorem oddResult {m n r s : ℕ} (hn_odd : Odd n) (hm_odd : Odd m) (hm3 : 3 ≤ m)
    (hrs : (r, s) ∈ oddAdmissiblePairs m n) :
    HasCompleteURD k2Graph (starK1n n) (m * (n + 1)) r s := by
  obtain ⟨ℓ, hℓ, rfl, rfl⟩ := mem_oddAdmissiblePairs_iff.mp hrs
  exact oddResult_of_le hn_odd hm_odd hm3 hℓ

/-- For odd `n`, even `m ≥ 4`, and `ℓ ≤ (m - 2) / 2`, the complete graph of order `m * (n + 1)`
admits a `(K₂, K_{1, n})`-uniformly resolvable decomposition into `2 * n * ℓ + (m + 2 * n - 1)`
`1`-factors and `(n + 1) * ((m - 2) / 2 - ℓ)` `n`-star factors. -/
theorem evenResult_of_le {m n ℓ : ℕ} (hn_odd : Odd n) (hm_even : Even m) (hm4 : 4 ≤ m)
    (hℓ : ℓ ≤ (m - 2) / 2) :
    HasCompleteURD k2Graph (starK1n n) (m * (n + 1))
      (2 * n * ℓ + (m + 2 * n - 1)) ((n + 1) * ((m - 2) / 2 - ℓ)) := by
  have hcard : Fintype.card (Fin m × ZMod (n + 1)) = m * (n + 1) := by
    rw [Fintype.card_prod, Fintype.card_fin, ZMod.card]
  rw [hasCompleteURD_iff_of_card_eq hcard]
  obtain ⟨I, B, hI, hiso, hdisj, hBI_disj, hBI_sup⟩ :=
    exists_spanning_cycle_decomposition_of_even (Fintype.card_fin m) hm_even hm4
  have hB_aurd : HasAURD (⨆ k, B k) (n + 1) k2Graph (starK1n n)
      (2 * n * ℓ) ((n + 1) * ((m - 2) / 2 - ℓ)) :=
    weightedCyclesUnion_aurd hiso hdisj hn_odd (by omega) hℓ
  have hI_aurd : HasAURD I (n + 1) k2Graph (starK1n n) n 0 :=
    weightedCompleteOneFactor_aurd_oneFactors n hI
  have hBI_union_disj : Disjoint (⨆ k, B k) I :=
    (disjoint_iSup_iff.mpr fun k ↦ (hBI_disj k).symm).symm
  have hH_aurd : HasAURD (completeGraph (Fin m)) (n + 1) k2Graph (starK1n n)
      (2 * n * ℓ + n) ((n + 1) * ((m - 2) / 2 - ℓ) + 0) := by
    rw [← hBI_sup]
    exact HasAURD.sup_of_disjoint hBI_union_disj hB_aurd hI_aurd
  have hfill : HasURD (complementHGraph (Fin m) (n + 1)) k2Graph (starK1n n)
      (m + n - 1) 0 := evenFilling_fin hm_even (by omega) hn_odd
  have hcomb := HasURD.sup_of_disjoint disjoint_nonzeroDiffGraph_complementHGraph
    (hasAURD_iff.mp hH_aurd) hfill
  rw [nonzeroDiffGraph_sup_complementHGraph] at hcomb
  exact hcomb.cast_counts (by omega) (by omega)

/-- For odd `n`, even `m ≥ 4`, and every pair `(r, s) ∈ evenAdmissiblePairs m n`, the complete
graph of order `m * (n + 1)` admits a `(K₂, K_{1, n})`-uniformly resolvable decomposition with `r`
`1`-factors and `s` `n`-star factors. -/
theorem evenResult {m n r s : ℕ} (hn_odd : Odd n) (hm_even : Even m) (hm4 : 4 ≤ m)
    (hrs : (r, s) ∈ evenAdmissiblePairs m n) :
    HasCompleteURD k2Graph (starK1n n) (m * (n + 1)) r s := by
  obtain ⟨ℓ, hℓ, rfl, rfl⟩ := mem_evenAdmissiblePairs_iff.mp hrs
  exact evenResult_of_le hn_odd hm_even hm4 hℓ

/-! ### Necessary and Sufficient Characterizations in the Solved Regimes -/

/-- For odd `n ≥ 3`, odd `m ≥ 3`, and `r ≥ m + n - 1`, a `(K₂, K_{1, n})`-uniformly resolvable
decomposition of `K_{m(n + 1)}` with parameters `(r, s)` exists if and only if
`(r, s) ∈ oddAdmissiblePairs m n`. -/
theorem hasCompleteURD_odd_iff_of_ge {m n r s : ℕ} (hn_odd : Odd n) (hn3 : 3 ≤ n)
    (hm_odd : Odd m) (hm3 : 3 ≤ m) (hr_ge : m + n - 1 ≤ r) :
    HasCompleteURD k2Graph (starK1n n) (m * (n + 1)) r s ↔ (r, s) ∈ oddAdmissiblePairs m n := by
  refine ⟨fun h ↦ ?_, oddResult hn_odd hm_odd hm3⟩
  have hv : 1 ≤ m * (n + 1) := Nat.mul_pos (by omega) (by omega)
  obtain ⟨⟨x, hx_le, hs_eq, hr_eq⟩, -, -⟩ := necessary_conditions_nat hn_odd hn3 hv h
  have h2nx_le : 2 * n * x ≤ m * (n + 1) - 1 := by
    have hmul := (Nat.le_div_iff_mul_le (by omega : 0 < 2 * n)).mp hx_le
    rwa [mul_comm] at hmul
  obtain ⟨t, rfl⟩ := hm_odd
  have ht1 : 1 ≤ t := by omega
  have htop_eq : (2 * t + 1) * (n + 1) - 1 = 2 * n * t + (2 * t + 1 + n - 1) := by
    have hexp : (2 * t + 1) * (n + 1) = 2 * n * t + 2 * t + n + 1 := by ring
    omega
  have hx_t : x ≤ t := by
    have hmul_le : 2 * n * x ≤ 2 * n * t := by omega
    exact Nat.le_of_mul_le_mul_left hmul_le (by omega)
  rw [mem_oddAdmissiblePairs_iff]
  have hdiv : (2 * t + 1 - 1) / 2 = t := by omega
  refine ⟨t - x, by omega, ?_, ?_⟩
  · have hsub_mul : 2 * n * (t - x) + 2 * n * x = 2 * n * t := by
      rw [← mul_add, Nat.sub_add_cancel hx_t]
    omega
  · rw [hdiv, Nat.sub_sub_self hx_t, hs_eq]

/-- For odd `n ≥ 3`, even `m ≥ 4`, and `r ≥ m + 2 * n - 1`, a `(K₂, K_{1, n})`-uniformly
resolvable decomposition of `K_{m(n + 1)}` with parameters `(r, s)` exists if and only if
`(r, s) ∈ evenAdmissiblePairs m n`. -/
theorem hasCompleteURD_even_iff_of_ge {m n r s : ℕ} (hn_odd : Odd n) (hn3 : 3 ≤ n)
    (hm_even : Even m) (hm4 : 4 ≤ m) (hr_ge : m + 2 * n - 1 ≤ r) :
    HasCompleteURD k2Graph (starK1n n) (m * (n + 1)) r s ↔ (r, s) ∈ evenAdmissiblePairs m n := by
  refine ⟨fun h ↦ ?_, evenResult hn_odd hm_even hm4⟩
  have hv : 1 ≤ m * (n + 1) := Nat.mul_pos (by omega) (by omega)
  obtain ⟨⟨x, hx_le, hs_eq, hr_eq⟩, -, -⟩ := necessary_conditions_nat hn_odd hn3 hv h
  have h2nx_le : 2 * n * x ≤ m * (n + 1) - 1 := by
    have hmul := (Nat.le_div_iff_mul_le (by omega : 0 < 2 * n)).mp hx_le
    rwa [mul_comm] at hmul
  obtain ⟨u, hu⟩ := hm_even
  let t : ℕ := u - 1
  have hm_eq : m = 2 * t + 2 := by omega
  have htop_eq : m * (n + 1) - 1 = 2 * n * t + (m + 2 * n - 1) := by
    rw [hm_eq]
    have hexp : (2 * t + 2) * (n + 1) = 2 * n * t + 2 * t + 2 * n + 2 := by ring
    omega
  have hx_t : x ≤ t := by
    have hmul_le : 2 * n * x ≤ 2 * n * t := by omega
    exact Nat.le_of_mul_le_mul_left hmul_le (by omega)
  rw [mem_evenAdmissiblePairs_iff]
  have hdiv : (m - 2) / 2 = t := by omega
  refine ⟨t - x, by omega, ?_, ?_⟩
  · have hsub_mul : 2 * n * (t - x) + 2 * n * x = 2 * n * t := by
      rw [← mul_add, Nat.sub_add_cancel hx_t]
    omega
  · rw [hdiv, Nat.sub_sub_self hx_t, hs_eq]

/-! ### Intended-Domain Existence and Obstruction Witnesses -/

/-- Concrete odd-`m` witness (`m = 5`, `n = 3`, `ℓ = 1`): `K_{20}` admits a
`(K₂, K_{1, 3})`-uniformly resolvable decomposition into `13` `1`-factors and `4` `3`-star
factors. -/
theorem hasCompleteURD_twenty_thirteen_four : HasCompleteURD k2Graph (starK1n 3) 20 13 4 :=
  oddResult_of_le (m := 5) (n := 3) (ℓ := 1) (by decide) (by decide) (by decide) (by decide)

/-- Concrete odd-`m` witness (`m = 3`, `n = 5`, `ℓ = 0`): `K_{18}` admits a
`(K₂, K_{1, 5})`-uniformly resolvable decomposition into `7` `1`-factors and `6` `5`-star
factors. -/
theorem hasCompleteURD_eighteen_seven_six : HasCompleteURD k2Graph (starK1n 5) 18 7 6 :=
  oddResult_of_le (m := 3) (n := 5) (ℓ := 0) (by decide) (by decide) (by decide) (by decide)

/-- Concrete even-`m` witness (`m = 6`, `n = 3`, `ℓ = 1`): `K_{24}` admits a
`(K₂, K_{1, 3})`-uniformly resolvable decomposition into `17` `1`-factors and `4` `3`-star
factors. -/
theorem hasCompleteURD_twenty_four_seventeen_four : HasCompleteURD k2Graph (starK1n 3) 24 17 4 :=
  evenResult_of_le (m := 6) (n := 3) (ℓ := 1) (by decide) (by decide) (by decide) (by decide)

/-- Concrete arithmetic obstruction witness: `K_{12}` does not admit a
`(K₂, K_{1, 3})`-uniformly resolvable decomposition with `r = 3` and `s = 3` because `3 + 1 = 4`
does not divide `s = 3`. -/
theorem not_hasCompleteURD_twelve_three_three : ¬ HasCompleteURD k2Graph (starK1n 3) 12 3 3 := by
  intro h
  obtain ⟨⟨x, -, hs, -⟩, -, -⟩ :=
    necessary_conditions_nat (by decide) (by decide) (by decide) h
  omega

end Papers.arxiv_2504_15148
