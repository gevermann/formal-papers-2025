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
public import Mathlib.Combinatorics.SimpleGraph.Extremal.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import PaperLib.Combinatorics.ExtremalGraphTheory.ErdosGallaiCliques
public import Papers.arxiv_2505_20652.Defs

import PaperLib.Combinatorics.SimpleGraph.Hamiltonian
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Subgraph
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Zify
import TauCeti.Combinatorics.SimpleGraph.Paths

/-!
# Extremal Path Turán Auxiliary Lemmas

This module proves under standard Lean axioms the structural graph-theoretic lemmas (Kopylov
extremal function, lower-bound construction, disconnected additivity, degree peeling, Chvátal/Pósa
Hamiltonian criteria, and Pósa's longest-path crossover bound) used in
`Papers.arxiv_2505_20652.PathTuran` to establish the Faudree–Schelp / Kopylov formula for
$\mathrm{ex}(n, P_k)$ in Section 2.1 of Mengya He and Yaping Mao, *On the set-coloring Ramsey
numbers of graphs* (`arXiv:2505.20652v1`).

## Main declarations

- `Papers.arxiv_2505_20652.pathTuranTwice`: twice the Faudree–Schelp / Kopylov path Turán number
  $(k - 2) n - p (k - 1 - p)$ where $p = n \bmod (k - 1)$.
- `Papers.arxiv_2505_20652.pathTuranTwice_le_two_mul_extremalNumber`: clique-union lower-bound
  construction showing $\mathrm{pathTuranTwice}(k, n) \le 2\,\mathrm{ex}(n, P_k)$ for $k \ge 2$.
- `Papers.arxiv_2505_20652.two_mul_edgeFinset_le_of_not_connected`: disconnected inductive step
  via superadditivity of `pathTuranTwice`.
- `Papers.arxiv_2505_20652.posa_crossover_degree_sum_le`: Pósa's longest-path endpoint degree-sum
  bound on connected graphs.
- `Papers.arxiv_2505_20652.isHamiltonian_of_card_degree_le_lt`: Chvátal's degree-sequence
  Hamiltonicity criterion on finite graphs.

## Source correspondence

Internal graph-theoretic helpers supporting
`Papers.arxiv_2505_20652.two_mul_extremalNumber_pathGraph` for Section 2.1,
`\label{Kopylov 1977}` (lines 265–268) of `main.tex`
(`arXiv:2505.20652v1`).

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators SimpleGraph

namespace Papers.arxiv_2505_20652

/-! ### 1. Faudree–Schelp / Kopylov Path Turán Number -/

private lemma two_mul_choose_two (m : ℕ) : 2 * m.choose 2 = m * (m - 1) := by
  obtain ⟨c, hc⟩ := Nat.even_mul_pred_self m
  rw [Nat.choose_two_right, hc]; omega

/-- Twice the Faudree–Schelp / Kopylov Turán extremal number of the `k`-vertex path `P_k` on `n`
vertices: `(k - 2) * n - (n % (k - 1)) * (k - 1 - n % (k - 1))`. -/
def pathTuranTwice (k n : ℕ) : ℕ :=
  (k - 2) * n - (n % (k - 1)) * (k - 1 - n % (k - 1))

/-- Definitional unfolding of `pathTuranTwice`. -/
lemma pathTuranTwice_def (k n : ℕ) :
    pathTuranTwice k n = (k - 2) * n - (n % (k - 1)) * (k - 1 - n % (k - 1)) := rfl

/-- Quotient-remainder decomposition of `pathTuranTwice k n` into `n / (k - 1)` cliques of size
`k - 1` and one remainder clique of size `n % (k - 1)`. -/
lemma pathTuranTwice_eq_div_mod {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    pathTuranTwice k n =
      ((k - 1) * (n / (k - 1))) * (k - 2) + (n % (k - 1)) * (n % (k - 1) - 1) := by
  set q := n / (k - 1)
  set p := n % (k - 1)
  have hn : (k - 1) * q + p = n := Nat.div_add_mod n (k - 1)
  have hp : p < k - 1 := Nat.mod_lt n (by omega)
  unfold pathTuranTwice
  have hle : p * (k - 1 - p) ≤ (k - 2) * n := by
    rcases eq_or_ne p 0 with hp0 | hp0
    · simp [hp0]
    · calc p * (k - 1 - p) ≤ p * (k - 2) := Nat.mul_le_mul_left p (by omega)
        _ ≤ n * (k - 2) := Nat.mul_le_mul_right _ (by omega)
        _ = (k - 2) * n := mul_comm _ _
  rcases eq_or_ne p 0 with hp0 | hp0
  · simp only [hp0, ← hn, add_zero, zero_mul, Nat.mul_mod_right, tsub_zero]; ring
  · have hp1 : 1 ≤ p := Nat.pos_of_ne_zero hp0
    rw [show n % (k - 1) = p from rfl]
    zify [hle, hp1, hp.le, hk, (show 1 ≤ k by omega)]
    have hzn : (n : ℤ) = ((k : ℤ) - 1) * q + p := by
      zify [show 1 ≤ k by omega] at hn; linarith
    rw [hzn]
    ring

/-- Lower-bound construction showing `pathTuranTwice k n ≤ 2 * ex(n, P_k)` via a disjoint union of
`n / (k - 1)` cliques `K_{k - 1}` and one clique `K_{n % (k - 1)}`. -/
lemma pathTuranTwice_le_two_mul_extremalNumber {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    pathTuranTwice k n ≤ 2 * SimpleGraph.extremalNumber n (SimpleGraph.pathGraph k) := by
  classical
  let G₀ : SimpleGraph (Fin n) :=
    { Adj u v := u ≠ v ∧ u.val / (k - 1) = v.val / (k - 1)
      symm := ⟨fun _ _ ⟨h1, h2⟩ ↦ ⟨h1.symm, h2.symm⟩⟩
      loopless := ⟨fun _ h ↦ h.1 rfl⟩ }
  have hfree : (SimpleGraph.pathGraph k).Free G₀ := by
    rintro ⟨g⟩
    have hblk : ∀ a : ℕ, (ha : a < k) →
        (g ⟨a, ha⟩).val / (k - 1) = (g ⟨0, by omega⟩).val / (k - 1) := by
      intro a; induction a with
      | zero => intro _; rfl
      | succ a ih =>
        intro ha
        have hadj := g.toHom.map_adj (SimpleGraph.pathGraph_adj.mpr (Or.inl rfl) :
          (SimpleGraph.pathGraph k).Adj ⟨a, by omega⟩ ⟨a + 1, ha⟩)
        exact hadj.2.symm.trans (ih (by omega))
    let f : Fin k → Fin (k - 1) := fun i ↦ ⟨(g i).val % (k - 1), Nat.mod_lt _ (by omega)⟩
    have hfinj : Function.Injective f := fun i₁ i₂ heq ↦ by
      have hm : (g i₁).val % (k - 1) = (g i₂).val % (k - 1) := congrArg Fin.val heq
      have hd : (g i₁).val / (k - 1) = (g i₂).val / (k - 1) :=
        (hblk i₁.val i₁.isLt).trans (hblk i₂.val i₂.isLt).symm
      have hv : (g i₁).val = (g i₂).val := by
        rw [← Nat.div_add_mod (g i₁).val (k - 1), ← Nat.div_add_mod (g i₂).val (k - 1), hd, hm]
      exact g.injective (Fin.ext hv)
    have hle := Fintype.card_le_of_injective f hfinj
    rw [Fintype.card_fin, Fintype.card_fin] at hle; omega
  have hle_ex : G₀.edgeFinset.card ≤ SimpleGraph.extremalNumber n (SimpleGraph.pathGraph k) := by
    simpa [Fintype.card_fin] using SimpleGraph.card_edgeFinset_le_extremalNumber hfree
  suffices h2 : ∑ x : Fin n, G₀.degree x = pathTuranTwice k n by
    have hsum := G₀.sum_degrees_eq_twice_card_edges
    omega
  rw [pathTuranTwice_eq_div_mod hk n]
  set q := n / (k - 1)
  set p := n % (k - 1)
  have hn_eq : (k - 1) * q + p = n := Nat.div_add_mod n (k - 1)
  have hp_lt : p < k - 1 := Nat.mod_lt n (by omega)
  let P₁ : Fin n → Prop := fun x ↦ x.val < (k - 1) * q
  rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := P₁)]
  have hcard_range : ∀ m : ℕ, m ≤ n →
      (Finset.univ.filter (fun x : Fin n ↦ x.val < m)).card = m := fun m hm ↦ by
    let f : Fin m → Fin n := fun j ↦ ⟨j.val, by omega⟩
    have hfinj : Function.Injective f := fun j₁ j₂ h ↦
      Fin.ext (congrArg (fun x : Fin n ↦ x.val) h)
    have himg : Finset.univ.filter (fun x : Fin n ↦ x.val < m) =
        (Finset.univ : Finset (Fin m)).image f := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, f]
      exact ⟨fun hx ↦ ⟨⟨x.val, hx⟩, Fin.ext rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.isLt⟩
    rw [himg, Finset.card_image_of_injective _ hfinj, Finset.card_univ, Fintype.card_fin]
  have hdeg₁ : ∀ x ∈ Finset.univ.filter P₁, G₀.degree x = k - 2 := fun x hx ↦ by
    have hx_lt : x.val < (k - 1) * q := (Finset.mem_filter.mp hx).2
    let b := x.val / (k - 1)
    have hb_lt : b < q := Nat.div_lt_of_lt_mul hx_lt
    have hb_top : (k - 1) * b + (k - 1) ≤ n := by
      have : (b + 1) * (k - 1) ≤ q * (k - 1) := Nat.mul_le_mul_right (k - 1) hb_lt
      have e1 : (b + 1) * (k - 1) = (k - 1) * b + (k - 1) := by ring
      have e2 : q * (k - 1) = (k - 1) * q := mul_comm _ _
      omega
    let f : Fin (k - 1) → Fin n := fun j ↦ ⟨(k - 1) * b + j.val, by have := j.isLt; omega⟩
    have hfinj : Function.Injective f := fun j₁ j₂ h ↦ by
      have hv : (k - 1) * b + j₁.val = (k - 1) * b + j₂.val := congrArg Fin.val h
      exact Fin.ext (by omega)
    let B : Finset (Fin n) := (Finset.univ : Finset (Fin (k - 1))).image f
    have hxB : x ∈ B := Finset.mem_image.mpr ⟨⟨x.val % (k - 1), Nat.mod_lt _ (by omega)⟩,
      Finset.mem_univ _, Fin.ext (Nat.div_add_mod x.val (k - 1))⟩
    have hnb : G₀.neighborFinset x = B.erase x := by
      ext y
      simp only [SimpleGraph.mem_neighborFinset, G₀, Finset.mem_erase, B, Finset.mem_image,
        Finset.mem_univ, true_and, f]
      constructor
      · rintro ⟨hne, hdiv⟩
        refine ⟨hne.symm, ⟨y.val % (k - 1), Nat.mod_lt _ (by omega)⟩, Fin.ext ?_⟩
        change (k - 1) * (x.val / (k - 1)) + y.val % (k - 1) = y.val
        rw [hdiv]
        exact Nat.div_add_mod y.val (k - 1)
      · rintro ⟨hne, j, rfl⟩
        refine ⟨hne.symm, ?_⟩
        have hj := j.isLt
        have hdiv_j : ((k - 1) * b + j.val) / (k - 1) = b := by
          rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hj, add_zero]
        exact hdiv_j.symm
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb, Finset.card_erase_of_mem hxB,
      Finset.card_image_of_injective _ hfinj, Finset.card_univ, Fintype.card_fin]
    omega
  have hF₂_card : (Finset.univ.filter (fun x : Fin n ↦ ¬ P₁ x)).card = p := by
    have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
      (p := P₁)
    rw [hcard_range ((k - 1) * q) (by omega), Finset.card_univ, Fintype.card_fin] at htot
    omega
  have hdeg₂ : ∀ x ∈ Finset.univ.filter (fun x : Fin n ↦ ¬ P₁ x), G₀.degree x = p - 1 :=
    fun x hx ↦ by
      have hx_ge : (k - 1) * q ≤ x.val := not_lt.mp (Finset.mem_filter.mp hx).2
      have hx_div : x.val / (k - 1) = q := by
        have h1 : x.val = (k - 1) * q + (x.val - (k - 1) * q) := by omega
        rw [h1, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), add_zero]
      have hnb : G₀.neighborFinset x = (Finset.univ.filter (fun y : Fin n ↦ ¬ P₁ y)).erase x := by
        ext y
        simp only [SimpleGraph.mem_neighborFinset, G₀, Finset.mem_erase, Finset.mem_filter,
          Finset.mem_univ, true_and, P₁, not_lt]
        constructor
        · rintro ⟨hne, hdiv⟩
          refine ⟨hne.symm, ?_⟩
          have hy_div : y.val / (k - 1) = q := hdiv.symm.trans hx_div
          have := Nat.div_add_mod y.val (k - 1); rw [hy_div] at this; omega
        · rintro ⟨hne, hy_ge⟩
          refine ⟨hne.symm, ?_⟩
          have hy_div : y.val / (k - 1) = q := by
            have h1 : y.val = (k - 1) * q + (y.val - (k - 1) * q) := by omega
            rw [h1, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), add_zero]
          exact hx_div.trans hy_div.symm
      rw [← SimpleGraph.card_neighborFinset_eq_degree, hnb, Finset.card_erase_of_mem hx, hF₂_card]
  rw [Finset.sum_congr rfl hdeg₁, Finset.sum_const, smul_eq_mul,
    hcard_range ((k - 1) * q) (by omega), Finset.sum_congr rfl hdeg₂, Finset.sum_const,
    smul_eq_mul, hF₂_card]

/-- When `n ≤ k - 1`, `pathTuranTwice k n` equals `n * (n - 1)` (twice the edge count of `K_n`). -/
lemma pathTuranTwice_of_le {k n : ℕ} (hk : 2 ≤ k) (hn : n ≤ k - 1) :
    pathTuranTwice k n = n * (n - 1) := by
  rw [pathTuranTwice_eq_div_mod hk n]
  rcases hn.eq_or_lt with rfl | hlt
  · simp [Nat.div_self (by omega : 0 < k - 1)]; omega
  · simp [Nat.div_eq_of_lt hlt, Nat.mod_eq_of_lt hlt]

private lemma pathTuranTwice_superadd {k : ℕ} (hk : 2 ≤ k) (a b : ℕ) :
    pathTuranTwice k a + pathTuranTwice k b ≤ pathTuranTwice k (a + b) := by
  rw [pathTuranTwice_eq_div_mod hk a, pathTuranTwice_eq_div_mod hk b,
    pathTuranTwice_eq_div_mod hk (a + b)]
  set qa := a / (k - 1); set pa := a % (k - 1)
  set qb := b / (k - 1); set pb := b % (k - 1)
  have ha : (k - 1) * qa + pa = a := Nat.div_add_mod a (k - 1)
  have hb : (k - 1) * qb + pb = b := Nat.div_add_mod b (k - 1)
  have hpa : pa < k - 1 := Nat.mod_lt a (by omega)
  have hpb : pb < k - 1 := Nat.mod_lt b (by omega)
  by_cases hsum : pa + pb < k - 1
  · have hab_eq : a + b = (k - 1) * (qa + qb) + (pa + pb) := by
      have : (k - 1) * (qa + qb) = (k - 1) * qa + (k - 1) * qb := by ring
      omega
    have hdiv : (a + b) / (k - 1) = qa + qb := by
      rw [hab_eq, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hsum, add_zero]
    have hmod : (a + b) % (k - 1) = pa + pb := by
      rw [hab_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt hsum]
    rw [hdiv, hmod]
    have h1 : pa * (pa - 1) + pb * (pb - 1) ≤ (pa + pb) * (pa + pb - 1) := by
      rcases eq_or_ne pa 0 with hpa0 | hpa0
      · simp [hpa0]
      · rcases eq_or_ne pb 0 with hpb0 | hpb0
        · simp [hpb0]
        · zify [Nat.pos_of_ne_zero hpa0, Nat.pos_of_ne_zero hpb0,
            (show 1 ≤ pa + pb by omega)]; nlinarith
    have hlin : (k - 1) * (qa + qb) * (k - 2) =
        (k - 1) * qa * (k - 2) + (k - 1) * qb * (k - 2) := by ring
    omega
  · have hge : k - 1 ≤ pa + pb := not_lt.mp hsum
    set r := pa + pb - (k - 1)
    have hr_lt : r < k - 1 := by omega
    have hab_eq : a + b = (k - 1) * (qa + qb + 1) + r := by
      have : (k - 1) * (qa + qb + 1) = (k - 1) * qa + (k - 1) * qb + (k - 1) := by ring
      omega
    have hdiv : (a + b) / (k - 1) = qa + qb + 1 := by
      rw [hab_eq, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hr_lt, add_zero]
    have hmod : (a + b) % (k - 1) = r := by
      rw [hab_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt hr_lt]
    rw [hdiv, hmod]
    have hpa1 : 1 ≤ pa := by omega
    have hpb1 : 1 ≤ pb := by omega
    have h1 : pa * (pa - 1) + pb * (pb - 1) ≤ (k - 1) * (k - 2) + r * (r - 1) := by
      rcases eq_or_ne r 0 with hr0 | hr0
      · have hsum_eq : pa + pb = k - 1 := by omega
        rw [hr0]; simp only [zero_mul, add_zero]
        zify [hpa1, hpb1, hk, (show 1 ≤ k by omega)]
        have hzs : (pa : ℤ) + pb = (k : ℤ) - 1 := by omega
        nlinarith [mul_nonneg (show (0 : ℤ) ≤ (k : ℤ) - 1 - pa by omega)
          (show (0 : ℤ) ≤ (k : ℤ) - 1 - pb by omega)]
      · have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr0
        zify [hpa1, hpb1, hr1, hk, (show 1 ≤ k by omega)]
        have hzr : (r : ℤ) = (pa : ℤ) + pb - ((k : ℤ) - 1) := by omega
        rw [hzr]
        nlinarith [mul_nonneg (show (0 : ℤ) ≤ (k : ℤ) - 1 - pa by omega)
          (show (0 : ℤ) ≤ (k : ℤ) - 1 - pb by omega)]
    have hlin : (k - 1) * (qa + qb + 1) * (k - 2) =
        (k - 1) * qa * (k - 2) + (k - 1) * qb * (k - 2) + (k - 1) * (k - 2) := by ring
    omega

private lemma two_mul_kopylov_le_pathTuranTwice {k n α : ℕ} (hk : 4 ≤ k) (hn : k ≤ n)
    (hα2 : 2 ≤ α) (hαt : α ≤ k / 2) :
    2 * ((k + 1 - α).choose 2 + α * (n + 1 - (k + 1 - α))) ≤ pathTuranTwice k n + 2 * n := by
  rw [Nat.mul_add, two_mul_choose_two, pathTuranTwice_eq_div_mod (by omega) n]
  set q := n / (k - 1)
  set p := n % (k - 1)
  set tH := k / 2
  have hn_eq : (k - 1) * q + p = n := Nat.div_add_mod n (k - 1)
  have hp_lt : p < k - 1 := Nat.mod_lt n (by omega)
  have hq1 : 1 ≤ q := Nat.div_pos (by omega) (by omega)
  have htH2 : 2 ≤ tH := by omega
  have h1 : α ≤ k + 1 := by omega
  have h2 : k + 1 - α ≤ n + 1 := by omega
  have hp_sq_ge : ∀ m : ℤ, 0 ≤ ((p : ℤ) - m) * ((p : ℤ) - (m + 1)) := fun m ↦ by
    by_cases hm : (p : ℤ) ≤ m
    · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    · exact mul_nonneg (by omega) (by omega)
  let p2 : ℕ := p * (p - 1)
  have hp2_eq : (p2 : ℤ) = (p : ℤ) * ((p : ℤ) - 1) := by
    rcases eq_or_ne p 0 with hp0 | hp0
    · simp [p2, hp0]
    · have hp1 : 1 ≤ p := Nat.pos_of_ne_zero hp0
      dsimp [p2]; zify [hp1]
  change (k + 1 - α) * (k + 1 - α - 1) + 2 * (α * (n + 1 - (k + 1 - α))) ≤
    (k - 1) * q * (k - 2) + p2 + 2 * n
  zify [h1, h2, hk, (show 1 ≤ k + 1 - α by omega), (show 2 ≤ k by omega), (show 1 ≤ k by omega)]
  rw [hp2_eq]
  have hzn : (n : ℤ) = ((k : ℤ) - 1) * q + p := by
    zify [show 1 ≤ k by omega] at hn_eq; linarith
  let g : ℤ → ℤ := fun x ↦ ((k : ℤ) + 1 - x) * ((k : ℤ) - x) + 2 * (x * ((n : ℤ) - k + x))
  have hg_conv : g (α : ℤ) ≤ g 2 ∨ g (α : ℤ) ≤ g (tH : ℤ) := by
    by_cases hslope : 0 ≤ 3 * (2 + (tH : ℤ)) + (2 * (n : ℤ) - 4 * (k : ℤ) - 1)
    · right
      have hdiff : g (α : ℤ) - g (tH : ℤ) =
          ((α : ℤ) - tH) * (3 * ((α : ℤ) + tH) + (2 * (n : ℤ) - 4 * (k : ℤ) - 1)) := by
        dsimp [g]; ring
      have hpos : 0 ≤ 3 * ((α : ℤ) + tH) + (2 * (n : ℤ) - 4 * (k : ℤ) - 1) := by omega
      have hneg : (α : ℤ) - tH ≤ 0 := by omega
      nlinarith [mul_nonpos_of_nonpos_of_nonneg hneg hpos]
    · left
      have hdiff : g (α : ℤ) - g 2 =
          ((α : ℤ) - 2) * (3 * ((α : ℤ) + 2) + (2 * (n : ℤ) - 4 * (k : ℤ) - 1)) := by
        dsimp [g]; ring
      have hneg : 3 * ((α : ℤ) + 2) + (2 * (n : ℤ) - 4 * (k : ℤ) - 1) ≤ 0 := by omega
      have hpos : 0 ≤ (α : ℤ) - 2 := by omega
      nlinarith [mul_nonpos_of_nonneg_of_nonpos hpos hneg]
  have hg2 : g 2 ≤ ((k : ℤ) - 1) * q * ((k : ℤ) - 2) + (p : ℤ) * ((p : ℤ) - 1) + 2 * n := by
    dsimp [g]; rw [hzn]
    have hq_term : 0 ≤ ((q : ℤ) - 1) * ((k : ℤ) - 1) * ((k : ℤ) - 4) :=
      mul_nonneg (mul_nonneg (by omega) (by omega)) (by omega)
    nlinarith [hp_sq_ge 1, hq_term]
  have hgtH : g (tH : ℤ) ≤
      ((k : ℤ) - 1) * q * ((k : ℤ) - 2) + (p : ℤ) * ((p : ℤ) - 1) + 2 * n := by
    dsimp [g]; rw [hzn]
    have hk_par : (k : ℤ) = 2 * (tH : ℤ) ∨ (k : ℤ) = 2 * (tH : ℤ) + 1 := by omega
    rcases hk_par with hke | hko
    · rw [hke]
      have hq_term : 0 ≤ ((q : ℤ) - 1) * (2 * (tH : ℤ) - 1) * (0 : ℤ) := by simp
      nlinarith [hp_sq_ge ((tH : ℤ) - 1), hq_term]
    · rw [hko]
      have hq_term : 0 ≤ ((q : ℤ) - 1) * (2 * (tH : ℤ)) :=
        mul_nonneg (by omega) (by omega)
      nlinarith [hp_sq_ge ((tH : ℤ) - 1), hq_term]
  have goal_eq : ((k : ℤ) + 1 - α) * ((k : ℤ) + 1 - α - 1) +
      2 * ((α : ℤ) * ((n : ℤ) + 1 - ((k : ℤ) + 1 - α))) = g (α : ℤ) := by dsimp [g]; ring
  rw [goal_eq]
  rcases hg_conv with h | h <;> linarith

/-- An injective vertex sequence `f : Fin m → V` with consecutive vertices adjacent embeds
`SimpleGraph.pathGraph m` into `G`. -/
lemma pathGraph_isContained_of_fin_adj {V : Type*} {G : SimpleGraph V} {m : ℕ}
    (f : Fin m → V) (hinj : Function.Injective f)
    (hadj : ∀ k : ℕ, (hk : k + 1 < m) → G.Adj (f ⟨k, by omega⟩) (f ⟨k + 1, hk⟩)) :
    SimpleGraph.pathGraph m ⊑ G := by
  refine ⟨⟨⟨f, fun {a b} hab ↦ ?_⟩, hinj⟩⟩
  rcases SimpleGraph.pathGraph_adj.mp hab with h1 | h2
  · have hb : b = ⟨a.val + 1, by omega⟩ := Fin.ext h1.symm
    rw [hb]; exact hadj a.val (by omega)
  · have ha : a = ⟨b.val + 1, by omega⟩ := Fin.ext h2.symm
    rw [ha]; exact (hadj b.val (by omega)).symm

/-- Every simple path `p` in `G` with `p.length + 1 = m` yields `SimpleGraph.pathGraph m ⊑ G`. -/
lemma isPath_pathGraph_isContained_eq {V : Type*} {G : SimpleGraph V} {u v : V}
    {p : G.Walk u v} (hp : p.IsPath) {m : ℕ} (hl : p.length + 1 = m) :
    SimpleGraph.pathGraph m ⊑ G :=
  pathGraph_isContained_of_fin_adj (fun k ↦ p.getVert k.val)
    (fun a b hab ↦ Fin.ext (hp.getVert_injOn (by simp; omega) (by simp; omega) hab))
    (fun k hk ↦ p.adj_getVert_succ (show k < p.length by omega))

/-- If `G` is `(SimpleGraph.pathGraph k).Free` (`2 ≤ k`), then `G.IsPathGraphFree (k - 1)`. -/
lemma isPathGraphFree_of_free_pathGraph {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (hk : 2 ≤ k) (hfree : (SimpleGraph.pathGraph k).Free G) :
    G.IsPathGraphFree (k - 1) := by
  rw [SimpleGraph.isPathGraphFree_iff_not_exists_isPath_length_eq]
  rintro ⟨u, v, p, hp, hlen⟩
  exact hfree (isPath_pathGraph_isContained_eq hp (by omega))

/-- Deleting a vertex `v ∈ S` from the induced subgraph `G.induce S` reduces its edge count by
`(S.filter (G.Adj v)).card`. -/
lemma card_edgeFinset_induce_erase {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (v : V) (hv : v ∈ S) :
    (G.induce (S : Set V)).edgeFinset.card =
      (G.induce ((S.erase v : Finset V) : Set V)).edgeFinset.card +
        (S.filter (G.Adj v)).card := by
  classical
  let H := G.induce (S : Set V)
  let x : (S : Set V) := ⟨v, hv⟩
  have h1 : H.edgeFinset.card =
      (H.induce {y : (S : Set V) | y ≠ x}).edgeFinset.card + H.degree x := by
    rw [← Finset.card_filter_add_card_filter_not (s := H.edgeFinset) (p := fun e ↦ x ∈ e), add_comm]
    congr 1
    · refine (Finset.card_bij (fun e _ ↦ e.map Subtype.val) ?_
        (fun _ _ _ _ h ↦ Sym2.map.injective Subtype.val_injective h) ?_).symm
      · intro e he
        rw [SimpleGraph.mem_edgeFinset] at he
        rw [Finset.mem_filter, SimpleGraph.mem_edgeFinset]
        rcases e with ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
        exact ⟨he, by simp only [Sym2.map_mk, Sym2.mem_iff, not_or]; exact ⟨ha.symm, hb.symm⟩⟩
      · intro e he
        rw [Finset.mem_filter, SimpleGraph.mem_edgeFinset] at he
        rcases e with ⟨a, b⟩
        exact ⟨s(⟨a, fun h ↦ he.2 (by simp [h])⟩, ⟨b, fun h ↦ he.2 (by simp [h])⟩),
          by simpa using he.1, rfl⟩
    · rw [← SimpleGraph.card_neighborFinset_eq_degree]
      refine (Finset.card_bij (fun y _ ↦ s(x, y))
        (fun y hy ↦ Finset.mem_filter.mpr
          ⟨by rw [SimpleGraph.mem_edgeFinset]; exact (SimpleGraph.mem_neighborFinset H x y).mp hy,
            by simp⟩)
        (fun y₁ _ y₂ _ heq ↦ by
          rw [Sym2.eq_iff] at heq
          rcases heq with ⟨_, h⟩ | ⟨h₁, h₂⟩
          · exact h
          · exact h₂.trans h₁) ?_).symm
      intro e he
      rw [Finset.mem_filter, SimpleGraph.mem_edgeFinset] at he
      rcases e with ⟨a, b⟩
      rcases Sym2.mem_iff.mp he.2 with rfl | rfl
      · exact ⟨b, (SimpleGraph.mem_neighborFinset H x b).mpr he.1, rfl⟩
      · exact ⟨a, (SimpleGraph.mem_neighborFinset H x a).mpr he.1.symm, Sym2.eq_swap⟩
  have hdeg : H.degree x = (S.filter (G.Adj v)).card := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun y _ ↦ y.1)
      (fun y hy ↦ Finset.mem_filter.mpr ⟨y.2, (SimpleGraph.mem_neighborFinset H x y).mp hy⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h) ?_
    intro w hw
    rw [Finset.mem_filter] at hw
    exact ⟨⟨w, hw.1⟩, (SimpleGraph.mem_neighborFinset H x _).mpr hw.2, rfl⟩
  have heq_sub : (H.induce {y : (S : Set V) | y ≠ x}).edgeFinset.card =
      (G.induce ((S.erase v : Finset V) : Set V)).edgeFinset.card := by
    let e : {y : (S : Set V) | y ≠ x} ≃ ((S.erase v : Finset V) : Set V) :=
      { toFun := fun y ↦ ⟨y.1.1, Finset.mem_erase.mpr ⟨fun h ↦ y.2 (Subtype.ext h), y.1.2⟩⟩
        invFun := fun y ↦ ⟨⟨y.1, (Finset.mem_erase.mp y.2).2⟩,
          fun h ↦ (Finset.mem_erase.mp y.2).1 (congrArg Subtype.val h)⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    let iso : (H.induce {y : (S : Set V) | y ≠ x}) ≃g (G.induce ((S.erase v : Finset V) : Set V)) :=
      { toEquiv := e, map_rel_iff' := Iff.rfl }
    exact iso.card_edgeFinset_eq
  rw [h1, hdeg, heq_sub]

/-- Iterative degree-peeling lemma: starting from `S₀` with `m_min ≤ S₀.card`, repeatedly deleting
vertices of induced degree at most `d` reaches a subset `S ⊆ S₀` with either `S.card = m_min` or
minimum induced degree at least `d + 1`, losing at most `d * (S₀.card - S.card)` edges. -/
lemma peel_below_degree {V : Type*}
    (G : SimpleGraph V) [DecidableRel G.Adj] (d m_min : ℕ) :
    ∀ (m : ℕ) (S₀ : Finset V), S₀.card = m → m_min ≤ m →
      ∃ S : Finset V, S ⊆ S₀ ∧ m_min ≤ S.card ∧
        (G.induce (S₀ : Set V)).edgeFinset.card ≤
          (G.induce (S : Set V)).edgeFinset.card + d * (S₀.card - S.card) ∧
        (S.card = m_min ∨ ∀ v ∈ S, d + 1 ≤ (S.filter (G.Adj v)).card) := by
  classical
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro S₀ hcard hm_min
    by_cases hstop : S₀.card = m_min
    · exact ⟨S₀, Finset.Subset.rfl, hcard ▸ hm_min, by simp, Or.inl hstop⟩
    by_cases hlow : ∃ v ∈ S₀, (S₀.filter (G.Adj v)).card ≤ d
    · obtain ⟨v, hv, hv_deg⟩ := hlow
      have herase_card : (S₀.erase v).card = m - 1 := by
        rw [Finset.card_erase_of_mem hv, hcard]
      obtain ⟨S, hS_sub, hS_min, hS_edges, hS_prop⟩ :=
        ih (m - 1) (by omega) (S₀.erase v) herase_card (by omega)
      have hedge := card_edgeFinset_induce_erase G S₀ v hv
      have hS_le : S.card ≤ m - 1 := herase_card ▸ Finset.card_le_card hS_sub
      refine ⟨S, hS_sub.trans (Finset.erase_subset _ _), hS_min, ?_, hS_prop⟩
      have hmul : d * (m - 1 - S.card) + d = d * (m - S.card) := by
        have : m - 1 - S.card + 1 = m - S.card := by omega
        calc d * (m - 1 - S.card) + d = d * (m - 1 - S.card + 1) := by ring
          _ = d * (m - S.card) := by rw [this]
      calc (G.induce (S₀ : Set V)).edgeFinset.card
          = (G.induce ((S₀.erase v : Finset V) : Set V)).edgeFinset.card +
              (S₀.filter (G.Adj v)).card := hedge
        _ ≤ (G.induce (S : Set V)).edgeFinset.card +
              d * ((S₀.erase v).card - S.card) + d := by omega
        _ = (G.induce (S : Set V)).edgeFinset.card + d * (S₀.card - S.card) := by
              rw [herase_card, hcard]; omega
    · push Not at hlow
      refine ⟨S₀, Finset.Subset.rfl, hcard ▸ hm_min, by simp, Or.inr fun v hv ↦ ?_⟩
      have := hlow v hv; omega

private lemma connected_induce_erase_of_card_filter_le_one {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {S : Finset V}
    (hconn : (G.induce (S : Set V)).Connected) (hcard : 2 ≤ S.card) {v : V} (hv : v ∈ S)
    (hdeg : (S.filter (G.Adj v)).card ≤ 1) :
    (G.induce ((S.erase v : Finset V) : Set V)).Connected := by
  let H := G.induce (S : Set V)
  let H' := G.induce ((S.erase v : Finset V) : Set V)
  have hne : Nonempty ((S.erase v : Finset V) : Set V) := by
    have : 0 < (S.erase v).card := by rw [Finset.card_erase_of_mem hv]; omega
    obtain ⟨w, hw⟩ := Finset.card_pos.mp this
    exact ⟨⟨w, hw⟩⟩
  refine { preconnected := fun a b ↦ ?_, nonempty := hne }
  let a₀ : (S : Set V) := ⟨a.1, (Finset.mem_erase.mp a.2).2⟩
  let b₀ : (S : Set V) := ⟨b.1, (Finset.mem_erase.mp b.2).2⟩
  obtain ⟨p, hp⟩ := (hconn.preconnected a₀ b₀).exists_isPath
  have hv_not : ⟨v, hv⟩ ∉ p.support := by
    intro hmem
    have ha_ne : (⟨v, hv⟩ : (S : Set V)) ≠ a₀ := fun h ↦
      (Finset.mem_erase.mp a.2).1 (congrArg Subtype.val h).symm
    have hb_ne : (⟨v, hv⟩ : (S : Set V)) ≠ b₀ := fun h ↦
      (Finset.mem_erase.mp b.2).1 (congrArg Subtype.val h).symm
    obtain ⟨k, hk_eq, hk_le⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hmem
    have hk0 : k ≠ 0 := by
      rintro rfl; rw [SimpleGraph.Walk.getVert_zero] at hk_eq; exact ha_ne hk_eq.symm
    have hkl : k ≠ p.length := by
      rintro rfl; rw [SimpleGraph.Walk.getVert_length] at hk_eq; exact hb_ne hk_eq.symm
    let u₁ : (S : Set V) := p.getVert (k - 1)
    let u₂ : (S : Set V) := p.getVert (k + 1)
    have hu₁_adj : G.Adj v u₁.1 := by
      have hstep := p.adj_getVert_succ (show k - 1 < p.length by omega)
      have heq : k - 1 + 1 = k := by omega
      rw [heq, hk_eq] at hstep; exact hstep.symm
    have hu₂_adj : G.Adj v u₂.1 := by
      have hstep := p.adj_getVert_succ (show k < p.length by omega)
      rw [hk_eq] at hstep; exact hstep
    have hu₁₂_ne : u₁.1 ≠ u₂.1 := fun heq ↦ by
      have := hp.getVert_injOn (Set.mem_Iic.mpr (by omega)) (Set.mem_Iic.mpr (by omega))
        (Subtype.ext heq)
      omega
    have hsub : ({u₁.1, u₂.1} : Finset V) ⊆ S.filter (G.Adj v) := by
      intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hw'
      · exact Finset.mem_filter.mpr ⟨u₁.2, hu₁_adj⟩
      · rw [Finset.mem_singleton.mp hw']
        exact Finset.mem_filter.mpr ⟨u₂.2, hu₂_adj⟩
    have h2 := Finset.card_le_card hsub
    rw [Finset.card_pair hu₁₂_ne] at h2; omega
  have hall : ∀ z ∈ p.support, z.1 ∈ S.erase v := fun z hz ↦
    Finset.mem_erase.mpr ⟨fun h ↦ hv_not ((Subtype.ext h : z = ⟨v, hv⟩) ▸ hz), z.2⟩
  let q₀ := p.induce {z : (S : Set V) | z.1 ∈ S.erase v} hall
  let f : (H.induce {z : (S : Set V) | z.1 ∈ S.erase v}) →g H' :=
    { toFun := fun z ↦ ⟨z.1.1, z.2⟩, map_rel' := id }
  exact (q₀.map f).reachable

/-- Disconnected inductive step for the path Turán bound: if a `P_k`-free graph `G` on `Fin n` is
disconnected and the bound holds for all `m < n`, then
`2 * G.edgeFinset.card ≤ pathTuranTwice k n`. -/
lemma two_mul_edgeFinset_le_of_not_connected {k n : ℕ} (hk : 2 ≤ k) (hn : 2 ≤ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hfree : (SimpleGraph.pathGraph k).Free G)
    (hnotconn : ¬ G.Connected)
    (ih : ∀ m < n, ∀ H : SimpleGraph (Fin m), ∀ [DecidableRel H.Adj],
      (SimpleGraph.pathGraph k).Free H → 2 * H.edgeFinset.card ≤ pathTuranTwice k m) :
    2 * G.edgeFinset.card ≤ pathTuranTwice k n := by
  classical
  have hne : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hnotpre : ¬ G.Preconnected := fun hp ↦ hnotconn ⟨hp⟩
  have hnot_all : ¬ ∀ u v : Fin n, G.Reachable u v := hnotpre
  push Not at hnot_all
  obtain ⟨x, y, hxy⟩ := hnot_all
  let A : Finset (Fin n) := Finset.univ.filter fun w ↦ G.Reachable x w
  let B : Finset (Fin n) := Finset.univ.filter fun w ↦ ¬ G.Reachable x w
  have hxA : x ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ x, .rfl⟩
  have hyB : y ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ y, hxy⟩
  have hAB_sum : A.card + B.card = n := by
    have h := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin n))) (p := fun w ↦ G.Reachable x w)
    rw [Finset.card_univ, Fintype.card_fin] at h
    exact h
  have hA_pos : 1 ≤ A.card := Finset.card_pos.mpr ⟨x, hxA⟩
  have hB_pos : 1 ≤ B.card := Finset.card_pos.mpr ⟨y, hyB⟩
  let eA : Fin A.card ≃ A := (Fintype.equivFinOfCardEq (by simp)).symm
  let eB : Fin B.card ≃ B := (Fintype.equivFinOfCardEq (by simp)).symm
  let GA : SimpleGraph (Fin A.card) := (G.induce (A : Set (Fin n))).comap eA
  let GB : SimpleGraph (Fin B.card) := (G.induce (B : Set (Fin n))).comap eB
  have hfreeA : (SimpleGraph.pathGraph k).Free GA := fun ⟨g⟩ ↦
    hfree ⟨⟨⟨fun a ↦ (eA (g a)).1, fun h ↦ g.toHom.map_rel h⟩,
      Subtype.val_injective.comp (eA.injective.comp g.injective)⟩⟩
  have hfreeB : (SimpleGraph.pathGraph k).Free GB := fun ⟨g⟩ ↦
    hfree ⟨⟨⟨fun b ↦ (eB (g b)).1, fun h ↦ g.toHom.map_rel h⟩,
      Subtype.val_injective.comp (eB.injective.comp g.injective)⟩⟩
  have hcard_eq : G.edgeFinset.card = GA.edgeFinset.card + GB.edgeFinset.card := by
    have hA_iso : GA ≃g G.induce (A : Set (Fin n)) :=
      { toEquiv := eA, map_rel_iff' := Iff.rfl }
    have hB_iso : GB ≃g G.induce (B : Set (Fin n)) :=
      { toEquiv := eB, map_rel_iff' := Iff.rfl }
    rw [hA_iso.card_edgeFinset_eq, hB_iso.card_edgeFinset_eq,
      ← Finset.card_filter_add_card_filter_not (s := G.edgeFinset)
        (p := fun e ↦ ∀ u ∈ e, G.Reachable x u)]
    congr 1
    · refine (Finset.card_bij (fun e _ ↦ e.map Subtype.val) ?_
        (fun _ _ _ _ h ↦ Sym2.map.injective Subtype.val_injective h) ?_).symm
      · intro e he
        rw [SimpleGraph.mem_edgeFinset] at he
        rw [Finset.mem_filter, SimpleGraph.mem_edgeFinset]
        rcases e with ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
        refine ⟨he, fun u hu ↦ ?_⟩
        rcases Sym2.mem_iff.mp hu with rfl | rfl
        · exact (Finset.mem_filter.mp ha).2
        · exact (Finset.mem_filter.mp hb).2
      · intro e he
        rw [Finset.mem_filter, SimpleGraph.mem_edgeFinset] at he
        rcases e with ⟨a, b⟩
        exact ⟨s(⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he.2 a (Sym2.mem_mk_left _ _)⟩⟩,
          ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he.2 b (Sym2.mem_mk_right _ _)⟩⟩),
          by simpa using he.1, rfl⟩
    · refine (Finset.card_bij (fun e _ ↦ e.map Subtype.val) ?_
        (fun _ _ _ _ h ↦ Sym2.map.injective Subtype.val_injective h) ?_).symm
      · intro e he
        rw [SimpleGraph.mem_edgeFinset] at he
        rw [Finset.mem_filter, SimpleGraph.mem_edgeFinset]
        rcases e with ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
        refine ⟨he, fun hall ↦ (Finset.mem_filter.mp ha).2 (hall a (Sym2.mem_mk_left _ _))⟩
      · intro e he
        rw [Finset.mem_filter, SimpleGraph.mem_edgeFinset] at he
        rcases e with ⟨a, b⟩
        have hnot_ab : ¬ G.Reachable x a ∧ ¬ G.Reachable x b := by
          have hadj : G.Adj a b := he.1
          constructor
          · intro ha; apply he.2; intro u hu
            rcases Sym2.mem_iff.mp hu with rfl | rfl
            · exact ha
            · exact ha.trans hadj.reachable
          · intro hb; apply he.2; intro u hu
            rcases Sym2.mem_iff.mp hu with rfl | rfl
            · exact hb.trans hadj.symm.reachable
            · exact hb
        exact ⟨s(⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot_ab.1⟩⟩,
          ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot_ab.2⟩⟩),
          by simpa using he.1, rfl⟩
  have h1 := ih A.card (by omega) GA hfreeA
  have h2 := ih B.card (by omega) GB hfreeB
  have h3 := pathTuranTwice_superadd hk A.card B.card
  rw [hAB_sum] at h3
  omega

private lemma walk_getVert_of_length_zero {V : Type*} {G : SimpleGraph V} {u v : V}
    (w : G.Walk u v) (hw : w.length = 0) (r : ℕ) : w.getVert r = u := by
  cases w with
  | nil => simp
  | cons _ _ => simp at hw

private lemma walk_mem_support_of_length_zero {V : Type*} {G : SimpleGraph V} {u v : V}
    (w : G.Walk u v) (hw : w.length = 0) {z : V} (hz : z ∈ w.support) : z = u := by
  cases w with
  | nil => simpa using hz
  | cons _ _ => simp at hw

private lemma getVert_take_of_le {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (n r : ℕ) (hr : r ≤ n) :
    (p.take n).getVert r = p.getVert r := by
  induction p generalizing n r with
  | nil => exact walk_getVert_of_length_zero _ (by rw [SimpleGraph.Walk.take_length]; simp) r
  | cons hadj p ih =>
    cases n with
    | zero =>
      have hr0 : r = 0 := by omega
      subst hr0
      exact SimpleGraph.Walk.getVert_zero _
    | succ n =>
      cases r with
      | zero => exact SimpleGraph.Walk.getVert_zero _
      | succ r =>
        simp only [SimpleGraph.Walk.take, SimpleGraph.Walk.getVert_cons_succ]
        exact ih n r (by omega)

private lemma getVert_drop_eq {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (n r : ℕ) :
    (p.drop n).getVert r = p.getVert (n + r) := by
  induction p generalizing n r with
  | nil => exact walk_getVert_of_length_zero _ (by rw [SimpleGraph.Walk.drop_length]; simp) r
  | cons hadj p ih =>
    cases n with
    | zero => simp
    | succ n =>
      simp only [SimpleGraph.Walk.drop, Nat.succ_add, SimpleGraph.Walk.getVert_cons_succ]
      exact ih n r

private lemma support_take_subset_support {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (n : ℕ) {z : V} (hz : z ∈ (p.take n).support) :
    z ∈ p.support := by
  induction p generalizing n with
  | nil =>
    have hzu := walk_mem_support_of_length_zero _ (by rw [SimpleGraph.Walk.take_length]; simp) hz
    subst hzu; simp
  | cons hadj p ih =>
    cases n with
    | zero =>
      have hzu := walk_mem_support_of_length_zero _ (by rw [SimpleGraph.Walk.take_length]; simp) hz
      subst hzu; simp
    | succ n =>
      simp only [SimpleGraph.Walk.take, SimpleGraph.Walk.support_cons, List.mem_cons] at hz ⊢
      rcases List.mem_cons.mp hz with rfl | hz'
      · exact Or.inl rfl
      · exact Or.inr (ih n hz')

private lemma support_drop_subset_support {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (n : ℕ) {z : V} (hz : z ∈ (p.drop n).support) :
    z ∈ p.support := by
  induction p generalizing n with
  | nil =>
    have hzu := walk_mem_support_of_length_zero _ (by rw [SimpleGraph.Walk.drop_length]; simp) hz
    subst hzu; simp
  | cons hadj p ih =>
    cases n with
    | zero => simpa using hz
    | succ n =>
      simp only [SimpleGraph.Walk.drop] at hz
      exact List.mem_cons_of_mem _ (ih n hz)

private lemma getVert_idxOf_eq {V : Type*} [DecidableEq V] {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) {w : V} (hw : w ∈ p.support) :
    p.getVert (p.support.idxOf w) = w := by
  induction p with
  | nil =>
    rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hw
    subst hw; simp
  | @cons a b c hadj p ih =>
    rw [SimpleGraph.Walk.support_cons] at hw ⊢
    by_cases hwa : w = a
    · subst hwa; simp
    · have hw' : w ∈ p.support := (List.mem_cons.mp hw).resolve_left hwa
      rw [List.idxOf_cons_ne _ (Ne.symm hwa), SimpleGraph.Walk.getVert_cons_succ]
      exact ih hw'

/-- Greedy path extension: in a finite graph `H` of minimum degree at least `d`, every vertex `x₀`
is the start of a simple path of length at least `d`. -/
lemma exists_isPath_of_min_degree {W : Type*} [Fintype W]
    (H : SimpleGraph W) [DecidableRel H.Adj] {d : ℕ} (hd : ∀ v : W, d ≤ H.degree v) (x₀ : W) :
    ∃ (z : W) (p : H.Walk x₀ z), p.IsPath ∧ d ≤ p.length := by
  classical
  suffices hstep : ∀ (r m : ℕ), d - m = r →
      (∃ (z : W) (p : H.Walk x₀ z), p.IsPath ∧ p.length = m) →
      ∃ (z : W) (p : H.Walk x₀ z), p.IsPath ∧ d ≤ p.length from
    hstep d 0 (by omega) ⟨x₀, .nil, SimpleGraph.Walk.IsPath.nil, rfl⟩
  intro r
  induction r with
  | zero =>
    intro m hdiff ⟨z, p, hp, hlen⟩
    exact ⟨z, p, hp, by omega⟩
  | succ r ih =>
    intro m hdiff ⟨z, p, hp, hlen⟩
    let A : Finset W := p.support.toFinset.erase z
    have hA_card : A.card < (H.neighborFinset z).card := by
      have hsupp_card : p.support.toFinset.card = m + 1 := by
        rw [List.toFinset_card_of_nodup hp.support_nodup, SimpleGraph.Walk.length_support, hlen]
      rw [Finset.card_erase_of_mem (List.mem_toFinset.mpr p.end_mem_support), hsupp_card,
        SimpleGraph.card_neighborFinset_eq_degree]
      have := hd z; omega
    obtain ⟨y, hy_nb, hy_notA⟩ := Finset.exists_mem_notMem_of_card_lt_card hA_card
    have hadj : H.Adj z y := (SimpleGraph.mem_neighborFinset H z y).mp hy_nb
    have hy_not_supp : y ∉ p.support := fun hmem ↦
      hy_notA (Finset.mem_erase.mpr ⟨hadj.ne.symm, List.mem_toFinset.mpr hmem⟩)
    have hy_not_rev : y ∉ p.reverse.support := by simpa using hy_not_supp
    let p' : H.Walk x₀ y := (p.reverse.cons hadj.symm).reverse
    have hp' : p'.IsPath := (hp.reverse.cons hy_not_rev).reverse
    refine ih (m + 1) (by omega) ⟨y, p', hp', ?_⟩
    simp [p', hlen]

/-- Every nonempty finite simple graph admits a simple path of maximum length. -/
lemma exists_longest_isPath {W : Type*} [Finite W] [Nonempty W]
    (H : SimpleGraph W) :
    ∃ (u v : W) (p : H.Walk u v), p.IsPath ∧
      ∀ (a b : W) (q : H.Walk a b), q.IsPath → q.length ≤ p.length := by
  classical
  have : Fintype W := Fintype.ofFinite W
  let P : ℕ → Prop := fun m ↦ ∀ (a b : W) (q : H.Walk a b), q.IsPath → q.length ≤ m
  have hex : ∃ m, P m := ⟨Fintype.card W, fun a b q hq ↦ by
    have hlen := hq.length_lt
    omega⟩
  let m₀ := Nat.find hex
  have hm₀ : P m₀ := Nat.find_spec hex
  rcases Nat.eq_zero_or_pos m₀ with hm_zero | hm_pos
  · obtain ⟨u⟩ := ‹Nonempty W›
    exact ⟨u, u, .nil, SimpleGraph.Walk.IsPath.nil, fun a b q hq ↦ by
      have := hm₀ a b q hq; omega⟩
  · have hnot : ¬ P (m₀ - 1) := Nat.find_min hex (by omega)
    unfold P at hnot
    push Not at hnot
    obtain ⟨u, v, p, hp, hgt⟩ := hnot
    exact ⟨u, v, p, hp, fun a b q hq ↦ by have := hm₀ a b q hq; omega⟩

/-- Pósa's longest-path crossover bound: if `p` is a longest simple path in a connected finite
graph `H` and does not span all vertices (`p.length + 1 < Fintype.card W`), then the endpoint
degree sum satisfies `H.degree u + H.degree v ≤ p.length`. -/
lemma posa_crossover_degree_sum_le {W : Type*} [Fintype W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (hconn : H.Connected)
    {u v : W} {p : H.Walk u v} (hp : p.IsPath)
    (hmax : ∀ (a b : W) (q : H.Walk a b), q.IsPath → q.length ≤ p.length)
    (hlt_card : p.length + 1 < Fintype.card W) :
    H.degree u + H.degree v ≤ p.length := by
  classical
  set m := p.length
  have hv_mem : ∀ w ∈ H.neighborFinset u, w ∈ p.support := fun w hw ↦ by
    by_contra hnot
    have hadj : H.Adj w u := ((SimpleGraph.mem_neighborFinset H u w).mp hw).symm
    have hle := hmax w v (p.cons hadj) (hp.cons hnot)
    simp [m] at hle
  have hw_mem : ∀ w ∈ H.neighborFinset v, w ∈ p.support := fun w hw ↦ by
    by_contra hnot
    have hadj : H.Adj v w := (SimpleGraph.mem_neighborFinset H v w).mp hw
    have hnot_rev : w ∉ p.reverse.support := by simpa using hnot
    have hle := hmax u w (p.reverse.cons hadj.symm).reverse (hp.reverse.cons hnot_rev).reverse
    simp [m] at hle
  have hm2 : 2 ≤ m := by
    by_contra hlt2
    let S_cyc : Finset W := p.support.toFinset
    have hS_cyc_card : S_cyc.card = m + 1 := by
      rw [List.toFinset_card_of_nodup hp.support_nodup, SimpleGraph.Walk.length_support]
    obtain ⟨z, hz_not⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (show S_cyc.card < (Finset.univ : Finset W).card by
        rw [Finset.card_univ, hS_cyc_card]; exact hlt_card)
    obtain ⟨R, hR⟩ := (hconn.preconnected z u).exists_isPath
    obtain ⟨y, R₁, _, hR₁_eq, hy_mem, _, _⟩ :=
      SimpleGraph.Walk.exists_eq_append_of_exists_mem_support S_cyc R
        ⟨u, R.end_mem_support, List.mem_toFinset.mpr p.start_mem_support⟩
    have hR₁ : R₁.IsPath := (hR₁_eq ▸ hR).of_append_left
    have hR₁_pos : 1 ≤ R₁.length := by
      cases R₁ with
      | nil => exact (hz_not.2 hy_mem).elim
      | cons _ _ => simp
    have hy_supp : y ∈ p.support := List.mem_toFinset.mp hy_mem
    have hlen_le : R₁.length ≤ m := hmax z y R₁ hR₁
    have hm_eq1 : m = 1 := by omega
    have hR₁_eq1 : R₁.length = 1 := by omega
    cases hR₁_cases : R₁ with
    | nil => simp [hR₁_cases] at hR₁_pos
    | cons hadj_zy R₁' =>
      cases R₁' with
      | cons _ _ =>
        have hlen_r := congrArg SimpleGraph.Walk.length hR₁_cases
        simp at hlen_r; omega
      | nil =>
        rcases List.mem_cons.mp (by rwa [← SimpleGraph.Walk.cons_tail_support p] at hy_supp) with
          hyu | hy_tail
        · subst hyu
          exact hz_not.2 (List.mem_toFinset.mpr
            (hv_mem z ((SimpleGraph.mem_neighborFinset H y z).mpr hadj_zy.symm)))
        · cases hp_eq : p with
          | nil => simp [m, hp_eq] at hm_eq1
          | @cons _ w₁ _ hadj_1 p' =>
            cases hp'_eq : p' with
            | cons _ _ =>
              have hlen_p := congrArg SimpleGraph.Walk.length hp_eq
              rw [hp'_eq] at hlen_p
              simp at hlen_p; omega
            | nil =>
              have hy_v : y = v := by
                rw [hp_eq, hp'_eq, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
                  List.tail_cons, List.mem_singleton] at hy_tail
                exact hy_tail
              subst hy_v
              exact hz_not.2 (List.mem_toFinset.mpr
                (hw_mem z ((SimpleGraph.mem_neighborFinset H y z).mpr hadj_zy.symm)))
  let A : Finset ℕ := (Finset.Icc 1 m).filter fun i ↦ H.Adj u (p.getVert i)
  let B : Finset ℕ := (Finset.Icc 1 m).filter fun i ↦ H.Adj v (p.getVert (i - 1))
  have hA_card : H.degree u ≤ A.card := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_le_card_of_injOn (fun w ↦ p.support.idxOf w) (fun w hw ↦ ?_)
      (fun w₁ hw₁ w₂ hw₂ heq ↦ ?_)
    · have hws := hv_mem w hw
      have hidx_lt : p.support.idxOf w < p.support.length := List.idxOf_lt_length_iff.mpr hws
      have hget := getVert_idxOf_eq p hws
      have hne0 : p.support.idxOf w ≠ 0 := fun h0 ↦ by
        have hwu : w = u := by rw [← hget, h0, SimpleGraph.Walk.getVert_zero]
        exact ((SimpleGraph.mem_neighborFinset H u w).mp hw).ne hwu.symm
      rw [SimpleGraph.Walk.length_support] at hidx_lt
      have hpos : 1 ≤ p.support.idxOf w := Nat.pos_of_ne_zero hne0
      have hle_m : p.support.idxOf w ≤ m := by omega
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpos, hle_m⟩,
        hget.symm ▸ (SimpleGraph.mem_neighborFinset H u w).mp hw⟩
    · have h1 := getVert_idxOf_eq p (hv_mem w₁ hw₁)
      have h2 := getVert_idxOf_eq p (hv_mem w₂ hw₂)
      dsimp at heq
      rw [← h1, ← h2, heq]
  have hB_card : H.degree v ≤ B.card := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_le_card_of_injOn (fun w ↦ p.support.idxOf w + 1) (fun w hw ↦ ?_)
      (fun w₁ hw₁ w₂ hw₂ heq ↦ ?_)
    · have hws := hw_mem w hw
      have hidx_lt : p.support.idxOf w < p.support.length := List.idxOf_lt_length_iff.mpr hws
      have hget := getVert_idxOf_eq p hws
      have hnem : p.support.idxOf w ≠ m := fun hm_eq ↦ by
        have hwv : w = v := by rw [← hget, hm_eq]; exact p.getVert_length
        exact ((SimpleGraph.mem_neighborFinset H v w).mp hw).ne hwv.symm
      rw [SimpleGraph.Walk.length_support] at hidx_lt
      have hpos : 1 ≤ p.support.idxOf w + 1 := Nat.succ_pos _
      have hsub : p.support.idxOf w + 1 - 1 = p.support.idxOf w := by omega
      have hle_m : p.support.idxOf w + 1 ≤ m := by omega
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpos, hle_m⟩,
        by rw [hsub, hget]; exact (SimpleGraph.mem_neighborFinset H v w).mp hw⟩
    · have h1 := getVert_idxOf_eq p (hw_mem w₁ hw₁)
      have h2 := getVert_idxOf_eq p (hw_mem w₂ hw₂)
      dsimp at heq
      have hidx_eq : p.support.idxOf w₁ = p.support.idxOf w₂ := by omega
      rw [← h1, ← h2, hidx_eq]
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro i hiA hiB
    obtain ⟨hi_icc, hadj_u⟩ := Finset.mem_filter.mp hiA
    obtain ⟨-, hadj_v⟩ := Finset.mem_filter.mp hiB
    obtain ⟨hi1, him⟩ := Finset.mem_Icc.mp hi_icc
    let p₁ := p.take (i - 1)
    let p₂ := p.drop i
    have hp₁ : p₁.IsPath := hp.take (i - 1)
    have hp₂ : p₂.IsPath := hp.drop i
    have hdisj_p₁₂ : p₁.support.Disjoint p₂.support := by
      rw [List.disjoint_left]
      intro w hw₁ hw₂
      obtain ⟨r₁, hr₁_eq, hr₁_le⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hw₁
      obtain ⟨r₂, hr₂_eq, hr₂_le⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hw₂
      rw [SimpleGraph.Walk.take_length, Nat.min_eq_left (by omega)] at hr₁_le
      rw [SimpleGraph.Walk.drop_length] at hr₂_le
      rw [getVert_take_of_le p (i - 1) r₁ hr₁_le] at hr₁_eq
      rw [getVert_drop_eq p i r₂] at hr₂_eq
      have := hp.getVert_injOn (Set.mem_Iic.mpr (by omega)) (Set.mem_Iic.mpr (by omega))
        (hr₁_eq.trans hr₂_eq.symm)
      omega
    have he_ne : s(u, p.getVert i) ≠ s(v, p.getVert (i - 1)) := by
      have hget_end : p.getVert p.length = v := p.getVert_length
      intro heq
      rcases Sym2.eq_iff.mp heq with ⟨huv, _⟩ | ⟨h1, h2⟩
      · have := hp.getVert_injOn (Set.mem_Iic.mpr (Nat.zero_le m)) (Set.mem_Iic.mpr le_rfl)
          (p.getVert_zero.trans (huv.trans hget_end.symm))
        omega
      · have h0_eq := hp.getVert_injOn (Set.mem_Iic.mpr (Nat.zero_le m))
          (Set.mem_Iic.mpr (by omega)) (p.getVert_zero.trans h1)
        have hm_eq := hp.getVert_injOn (Set.mem_Iic.mpr him)
          (Set.mem_Iic.mpr le_rfl) (h2.trans hget_end.symm)
        omega
    let c₀ : H.Walk u u := .cons hadj_u (p₂.append (.cons hadj_v p₁.reverse))
    have hc₀ : c₀.IsCycle :=
      hp₁.isCycle_cons_append_cons_reverse hp₂ hdisj_p₁₂ hadj_u hadj_v he_ne
    have hc₀_len : c₀.length = m + 1 := by
      simp only [c₀, p₁, p₂, SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_append,
        SimpleGraph.Walk.length_reverse, SimpleGraph.Walk.take_length, SimpleGraph.Walk.drop_length]
      omega
    have hc₀_supp : ∀ w ∈ p.support, w ∈ c₀.support := fun w hw ↦ by
      obtain ⟨r, hr_eq, hr_le⟩ := SimpleGraph.Walk.mem_support_iff_exists_getVert.mp hw
      rw [← hr_eq]
      by_cases hr_lt : r ≤ i - 1
      · have hmem1 : p.getVert r ∈ p₁.support := by
          rw [← getVert_take_of_le p (i - 1) r hr_lt]
          exact SimpleGraph.Walk.getVert_mem_support _ _
        simp only [c₀, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_append,
          List.tail_cons, List.mem_cons, List.mem_append, SimpleGraph.Walk.support_reverse,
          List.mem_reverse]
        exact Or.inr (Or.inr (by simpa using hmem1))
      · have hmem2 : p.getVert r ∈ p₂.support := by
          have heq_r : i + (r - i) = r := by omega
          rw [← heq_r, ← getVert_drop_eq]
          exact SimpleGraph.Walk.getVert_mem_support _ _
        simp only [c₀, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_append,
          List.mem_cons, List.mem_append]
        exact Or.inr (Or.inl hmem2)
    let S_cyc : Finset W := p.support.toFinset
    have hS_cyc_card : S_cyc.card = m + 1 := by
      rw [List.toFinset_card_of_nodup hp.support_nodup, SimpleGraph.Walk.length_support]
    obtain ⟨z, hz_not⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (show S_cyc.card < (Finset.univ : Finset W).card by
        rw [Finset.card_univ, hS_cyc_card]; exact hlt_card)
    obtain ⟨R, hR⟩ := (hconn.preconnected z u).exists_isPath
    obtain ⟨y, R₁, _, hR₁_eq, hy_mem, hR₁_disj, _⟩ :=
      SimpleGraph.Walk.exists_eq_append_of_exists_mem_support S_cyc R
        ⟨u, R.end_mem_support, List.mem_toFinset.mpr p.start_mem_support⟩
    have hR₁ : R₁.IsPath := (hR₁_eq ▸ hR).of_append_left
    have hR₁_pos : 1 ≤ R₁.length := by
      cases R₁ with
      | nil => exact (hz_not.2 hy_mem).elim
      | cons _ _ => simp
    have hy_c₀ : y ∈ c₀.support := hc₀_supp y (List.mem_toFinset.mp hy_mem)
    have hnd_c₀ : c₀.support.toFinset = S_cyc := by
      refine (Finset.eq_of_subset_of_card_le (fun a ha ↦
        List.mem_toFinset.mpr (hc₀_supp a (List.mem_toFinset.mp ha))) ?_).symm
      have htail_len : c₀.support.tail.length = m + 1 := by
        have hlen := SimpleGraph.Walk.length_support c₀
        rw [← SimpleGraph.Walk.cons_tail_support c₀, List.length_cons, hc₀_len] at hlen
        linarith
      have hu_tail : u ∈ c₀.support.tail := by
        simp [c₀]
      have hc₀_card : c₀.support.toFinset.card ≤ m + 1 := by
        rw [← SimpleGraph.Walk.cons_tail_support c₀, List.toFinset_cons,
          Finset.insert_eq_of_mem (List.mem_toFinset.mpr hu_tail),
          List.toFinset_card_of_nodup hc₀.support_nodup, htail_len]
      rwa [hS_cyc_card]
    obtain ⟨W₁, W₂, hW₁₂⟩ := SimpleGraph.Walk.mem_support_iff_exists_append.mp hy_c₀
    cases hW₂_eq : W₂ with
    | nil =>
      let P_rem : H.Walk (p.getVert i) u := p₂.append (.cons hadj_v p₁.reverse)
      have hP_rem : P_rem.IsPath := by
        simpa [c₀, P_rem] using hc₀.isPath_tail
      have hP_rem_len : P_rem.length = m := by
        have h1 := SimpleGraph.Walk.length_cons hadj_u P_rem
        change c₀.length = P_rem.length + 1 at h1; omega
      have hfull : (R₁.append P_rem.reverse).IsPath :=
        SimpleGraph.Walk.isPath_append .. |>.mpr
          ⟨hR₁, hP_rem.reverse.tail, fun w hwR hwP ↦ by
            have hwP' : w ∈ c₀.support := by
              change w ∈ (.cons hadj_u P_rem : H.Walk u u).support
              rw [SimpleGraph.Walk.support_cons]
              exact List.mem_cons_of_mem _ (by simpa using List.mem_of_mem_tail hwP)
            exact hP_rem.reverse.start_notMem_tail_support
              ((by_contra fun hwy ↦
                hR₁_disj w hwR hwy (hnd_c₀ ▸ List.mem_toFinset.mpr hwP')) ▸ hwP)⟩
      have hlt_max := hmax z (p.getVert i) (R₁.append P_rem.reverse) hfull
      simp only [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse,
        hP_rem_len] at hlt_max
      omega
    | @cons _ y' _ hadj_y P_rem =>
      have hc_decomp : c₀ = W₁.append ((SimpleGraph.Walk.cons hadj_y .nil).append P_rem) := by
        rw [hW₁₂, hW₂_eq]; simp
      have hPW₁ : (P_rem.append W₁).IsPath :=
        (hc_decomp ▸ hc₀).isPath_append_of_append_append SimpleGraph.Walk.not_nil_cons
      have hPW₁_len : (P_rem.append W₁).length = m := by
        have h1 := congrArg SimpleGraph.Walk.length hc_decomp
        simp only [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_cons,
          SimpleGraph.Walk.length_nil] at h1 ⊢
        omega
      have hfull : (R₁.append (P_rem.append W₁).reverse).IsPath :=
        SimpleGraph.Walk.isPath_append .. |>.mpr
          ⟨hR₁, hPW₁.reverse.tail, fun w hwR hwP ↦ by
            have hwP' : w ∈ c₀.support := by
              rw [hc_decomp]
              have hw_mem_pw : w ∈ (P_rem.append W₁).support := by
                have h1 := List.mem_of_mem_tail hwP
                rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at h1
                exact h1
              rcases (SimpleGraph.Walk.mem_support_append_iff P_rem W₁).mp hw_mem_pw with
                hw_rem | hw_1
              · exact SimpleGraph.Walk.support_subset_support_append_right _ _
                  (SimpleGraph.Walk.support_subset_support_append_right _ _ hw_rem)
              · exact SimpleGraph.Walk.support_subset_support_append_left _ _ hw_1
            exact hPW₁.reverse.start_notMem_tail_support
              ((by_contra fun hwy ↦
                hR₁_disj w hwR hwy (hnd_c₀ ▸ List.mem_toFinset.mpr hwP')) ▸ hwP)⟩
      have hlt_max := hmax z y' (R₁.append (P_rem.append W₁).reverse) hfull
      simp only [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse,
        hPW₁_len] at hlt_max
      omega
  have hunion : A ∪ B ⊆ Finset.Icc 1 m :=
    Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hc := (Finset.card_union_of_disjoint hdisj).symm.trans_le (Finset.card_le_card hunion)
  rw [Nat.card_Icc] at hc
  omega

private lemma card_le_of_min_degree_gt_half_connected {V : Type*}
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} (hk : 3 ≤ k) (hconn : G.Connected)
    (hG : G.IsPathGraphFree k) {S : Finset V} (hS_ge : (k - 1) / 2 + 2 ≤ S.card)
    (hmin : ∀ v ∈ S, (k - 1) / 2 + 1 ≤ (S.filter (G.Adj v)).card) :
    S.card ≤ k := by
  classical
  let t := (k - 1) / 2
  have h2t_le : 2 * t + 1 ≤ k := by dsimp [t]; omega
  let H := G.induce (S : Set V)
  have hdegH : ∀ v : (S : Set V), t + 1 ≤ H.degree v := fun v ↦ by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hbij : (H.neighborFinset v).card = (S.filter (G.Adj v.1)).card := by
      refine Finset.card_bij (fun w _ ↦ w.1)
        (fun w hw ↦ Finset.mem_filter.mpr ⟨w.2, (SimpleGraph.mem_neighborFinset H v w).mp hw⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h) ?_
      intro y hy; rw [Finset.mem_filter] at hy
      exact ⟨⟨y, hy.1⟩, (SimpleGraph.mem_neighborFinset H v _).mpr hy.2, rfl⟩
    rw [hbij]; exact hmin v.1 v.2
  have hdegC_of : ∀ (C : H.ConnectedComponent) (v : C.supp),
      t + 1 ≤ (H.induce C.supp).degree v := fun C v ↦ by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hbij : ((H.induce C.supp).neighborFinset v).card = (H.neighborFinset v.1).card := by
      refine Finset.card_bij (fun w _ ↦ w.1)
        (fun w hw ↦ (SimpleGraph.mem_neighborFinset H v.1 w.1).mpr
          ((SimpleGraph.mem_neighborFinset (H.induce C.supp) v w).mp hw))
        (fun _ _ _ _ h ↦ Subtype.ext h) ?_
      intro y hy
      have hadj : H.Adj v.1 y := (SimpleGraph.mem_neighborFinset H v.1 y).mp hy
      exact ⟨⟨y, C.mem_supp_of_adj_mem_supp v.2 hadj⟩,
        (SimpleGraph.mem_neighborFinset (H.induce C.supp) v _).mpr hadj, rfl⟩
    rw [hbij]; exact hdegH v.1
  have hcomp_bound : ∀ C : H.ConnectedComponent, Fintype.card C.supp ≤ k := by
    intro C
    let HC := H.induce C.supp
    have hCconn : HC.Connected := C.connected_toSimpleGraph
    have hdegC : ∀ v : C.supp, t + 1 ≤ HC.degree v := hdegC_of C
    have hC_card_ge : t + 2 ≤ Fintype.card C.supp := by
      obtain ⟨v₀⟩ := hCconn.nonempty
      have h1 := HC.degree_lt_card_verts v₀
      have h2 := hdegC v₀
      omega
    by_cases hC_le : Fintype.card C.supp ≤ 2 * t + 2
    · have hHam : HC.IsHamiltonian := SimpleGraph.isHamiltonian_of_dirac (by omega) fun v ↦ by
        have := hdegC v; omega
      obtain ⟨a₀, c, hc⟩ := hHam (by omega)
      have hclen : c.length = Fintype.card C.supp := hc.length_eq
      let emb : HC ↪g G := (SimpleGraph.Embedding.induce C.supp).trans
        (SimpleGraph.Embedding.induce (S : Set V))
      have hinj_emb : Function.Injective emb.toHom := emb.injective
      let p₀ := c.dropLast
      have hp₀ : p₀.IsPath :=
        (SimpleGraph.Walk.isCycle_iff_isPath_dropLast_and_le_length.mp hc.isCycle).1
      have hp₀_len : p₀.length = Fintype.card C.supp - 1 := by
        rw [SimpleGraph.Walk.length_dropLast, hclen]
      have hlt := hG (p₀.map emb.toHom) (hp₀.map hinj_emb)
      rw [SimpleGraph.Walk.length_map, hp₀_len] at hlt
      omega
    · have hC_gt : 2 * t + 2 < Fintype.card C.supp := not_le.mp hC_le
      let emb : HC ↪g G := (SimpleGraph.Embedding.induce C.supp).trans
        (SimpleGraph.Embedding.induce (S : Set V))
      have hinj_emb : Function.Injective emb.toHom := emb.injective
      by_cases hC_ore : Fintype.card C.supp ≤ 2 * t + 3
      · obtain ⟨u₀, v₀, p₀, hp₀⟩ := SimpleGraph.exists_isHamiltonian_walk_of_ore (G := HC)
          (by omega) fun u v _ _ ↦ by
            have hu : t + 1 ≤ HC.degree u := hdegC u
            have hv : t + 1 ≤ HC.degree v := hdegC v
            have hsum : 2 * t + 2 ≤ HC.degree u + HC.degree v := by linarith
            omega
        have hlt := hG (p₀.map emb.toHom) (hp₀.isPath.map hinj_emb)
        rw [SimpleGraph.Walk.length_map, hp₀.length_eq] at hlt
        omega
      · have hC_big : 2 * t + 4 ≤ Fintype.card C.supp := not_le.mp hC_ore
        have : Nonempty C.supp := hCconn.nonempty
        obtain ⟨u₀, v₀, p₀, hp₀, hmax₀⟩ := exists_longest_isPath HC
        have hlt := hG (p₀.map emb.toHom) (hp₀.map hinj_emb)
        rw [SimpleGraph.Walk.length_map] at hlt
        have hposa := posa_crossover_degree_sum_le HC hCconn hp₀ hmax₀ (by omega)
        have hu := hdegC u₀
        have hv := hdegC v₀
        omega
  have hsubsing : Subsingleton H.ConnectedComponent := by
    refine ⟨fun C₁ C₂ ↦ by_contra fun hneC ↦ ?_⟩
    obtain ⟨v₁⟩ := C₁.connected_toSimpleGraph.nonempty
    obtain ⟨v₂⟩ := C₂.connected_toSimpleGraph.nonempty
    let A : Finset V := S.filter fun z ↦ ∃ hz : z ∈ S, (⟨z, hz⟩ : (S : Set V)) ∈ C₁.supp
    let B : Finset V := S.filter fun z ↦ ∃ hz : z ∈ S, (⟨z, hz⟩ : (S : Set V)) ∈ C₂.supp
    have hv₁A : v₁.1.1 ∈ A := Finset.mem_filter.mpr ⟨v₁.1.2, v₁.1.2, v₁.2⟩
    have hv₂B : v₂.1.1 ∈ B := Finset.mem_filter.mpr ⟨v₂.1.2, v₂.1.2, v₂.2⟩
    have hAB : Disjoint A B := Finset.disjoint_left.mpr fun z hzA hzB ↦ by
      obtain ⟨_, _, hz₁⟩ := Finset.mem_filter.mp hzA
      obtain ⟨_, _, hz₂⟩ := Finset.mem_filter.mp hzB
      exact hneC (SimpleGraph.ConnectedComponent.eq_of_common_vertex hz₁ hz₂)
    obtain ⟨W, hW⟩ := (hconn.preconnected v₁.1.1 v₂.1.1).exists_isPath
    obtain ⟨y, W₁, _, hW₁_eq, hyB, hW₁B, _⟩ :=
      SimpleGraph.Walk.exists_eq_append_of_exists_mem_support B W
        ⟨v₂.1.1, W.end_mem_support, hv₂B⟩
    have hW₁ : W₁.IsPath := (hW₁_eq ▸ hW).of_append_left
    obtain ⟨x, R, _, hR_eq, hxA, hRA, _⟩ :=
      SimpleGraph.Walk.exists_eq_append_of_exists_mem_support A W₁.reverse
        ⟨v₁.1.1, by simp [W₁.start_mem_support], hv₁A⟩
    let Q : G.Walk x y := R.reverse
    have hxy : x ≠ y := fun h ↦ Finset.disjoint_left.mp hAB hxA (h ▸ hyB)
    have hQlen : 1 ≤ Q.length := by
      cases Q with
      | nil => exact (hxy rfl).elim
      | cons _ _ => simp
    have hQR_sub : ∀ z ∈ Q.support, z ∈ W₁.support := fun z hz ↦ by
      have hzrev : z ∈ W₁.reverse.support :=
        hR_eq ▸ SimpleGraph.Walk.support_subset_support_append_left _ _ (by simpa [Q] using hz)
      simpa using hzrev
    obtain ⟨hxS, _, hxC₁⟩ := Finset.mem_filter.mp hxA
    obtain ⟨hyS, _, hyC₂⟩ := Finset.mem_filter.mp hyB
    obtain ⟨z₁, q₁, hq₁, hq₁_len⟩ :=
      exists_isPath_of_min_degree (H.induce C₁.supp) (hdegC_of C₁) ⟨⟨x, hxS⟩, hxC₁⟩
    obtain ⟨z₂, q₂, hq₂, hq₂_len⟩ :=
      exists_isPath_of_min_degree (H.induce C₂.supp) (hdegC_of C₂) ⟨⟨y, hyS⟩, hyC₂⟩
    let emb₁ : (H.induce C₁.supp) ↪g G :=
      (SimpleGraph.Embedding.induce C₁.supp).trans (SimpleGraph.Embedding.induce (S : Set V))
    let emb₂ : (H.induce C₂.supp) ↪g G :=
      (SimpleGraph.Embedding.induce C₂.supp).trans (SimpleGraph.Embedding.induce (S : Set V))
    let Q₁ : G.Walk (emb₁ z₁) (emb₁ ⟨⟨x, hxS⟩, hxC₁⟩) := (q₁.map emb₁.toHom).reverse
    let Q₂ : G.Walk (emb₂ ⟨⟨y, hyS⟩, hyC₂⟩) (emb₂ z₂) := q₂.map emb₂.toHom
    have hQ₁ : Q₁.IsPath := (hq₁.map emb₁.injective).reverse
    have hQ₂ : Q₂.IsPath := hq₂.map emb₂.injective
    have hQ₁_supp : ∀ w ∈ Q₁.support, w ∈ A := fun w hw ↦ by
      dsimp [Q₁] at hw
      rw [SimpleGraph.Walk.support_reverse, List.mem_reverse,
        SimpleGraph.Walk.support_map, List.mem_map] at hw
      obtain ⟨u, _, rfl⟩ := hw
      exact Finset.mem_filter.mpr ⟨u.1.2, u.1.2, u.2⟩
    have hQ₂_supp : ∀ w ∈ Q₂.support, w ∈ B := fun w hw ↦ by
      dsimp [Q₂] at hw
      rw [SimpleGraph.Walk.support_map, List.mem_map] at hw
      obtain ⟨u, _, rfl⟩ := hw
      exact Finset.mem_filter.mpr ⟨u.1.2, u.1.2, u.2⟩
    have hQ_isPath : Q.IsPath := (hR_eq ▸ hW₁.reverse).of_append_left.reverse
    have hPQ : (Q₁.append Q).IsPath := SimpleGraph.Walk.isPath_append .. |>.mpr
      ⟨hQ₁, hQ_isPath.tail, fun w hw₁ hwQ ↦ by
        have hwA : w ∈ A := hQ₁_supp w hw₁
        have hwR : w ∈ R.support := by
          have h1 : w ∈ Q.support := List.mem_of_mem_tail hwQ
          dsimp [Q] at h1
          rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at h1
          exact h1
        exact hQ_isPath.start_notMem_tail_support
          ((by_contra fun hwx ↦ hRA w hwR hwx hwA) ▸ hwQ)⟩
    have hfull : ((Q₁.append Q).append Q₂).IsPath :=
      SimpleGraph.Walk.isPath_append .. |>.mpr
        ⟨hPQ, hQ₂.tail, fun w hw₁ hw₂ ↦ by
          have hwB : w ∈ B := hQ₂_supp w (List.mem_of_mem_tail hw₂)
          rcases (SimpleGraph.Walk.mem_support_append_iff ..).mp hw₁ with hwQ₁ | hwQ
          · exact Finset.disjoint_left.mp hAB (hQ₁_supp w hwQ₁) hwB
          · exact hQ₂.start_notMem_tail_support
              ((by_contra fun hwy ↦ hW₁B w (hQR_sub w hwQ) hwy hwB) ▸ hw₂)⟩
    have hlt := hG ((Q₁.append Q).append Q₂) hfull
    have hQ₁_len : Q₁.length = q₁.length := by simp [Q₁]
    have hQ₂_len : Q₂.length = q₂.length := by simp [Q₂]
    have hlt_len : Q₁.length + Q.length + Q₂.length < k := by
      have hlen12 : ((Q₁.append Q).append Q₂).length = Q₁.length + Q.length + Q₂.length :=
        (SimpleGraph.Walk.length_append (Q₁.append Q) Q₂).trans
          (by rw [SimpleGraph.Walk.length_append Q₁ Q]; rfl)
      linarith
    have hq_pos : 1 ≤ Q.length := hQlen
    have hq₁_ge : t + 1 ≤ q₁.length := hq₁_len
    have hq₂_ge : t + 1 ≤ q₂.length := hq₂_len
    omega
  have : Nonempty (S : Set V) := by
    obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    exact ⟨⟨v₀, hv₀⟩⟩
  obtain ⟨v₀⟩ := this
  let C₀ : H.ConnectedComponent := H.connectedComponentMk v₀
  have hcardS : Fintype.card (S : Set V) = Fintype.card C₀.supp := by
    refine Fintype.card_congr
      { toFun := fun x ↦ ⟨x, Subsingleton.elim (H.connectedComponentMk x) C₀⟩
        invFun := fun y ↦ y.1
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  exact ((Fintype.card_coe S).symm.trans hcardS) ▸ hcomp_bound C₀

/-- Degree-distribution Hamiltonicity criterion: if `3 ≤ Fintype.card W` and for every `1 ≤ i`
with `2 * i < Fintype.card W` strictly fewer than `i` vertices have degree at most `i`, then `H`
is Hamiltonian. -/
lemma isHamiltonian_of_card_degree_le_lt {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (hcard : 3 ≤ Fintype.card W)
    (hchv : ∀ i : ℕ, 1 ≤ i → 2 * i < Fintype.card W →
      (Finset.univ.filter fun u : W ↦ H.degree u ≤ i).card < i) :
    H.IsHamiltonian := by
  classical
  let m := Fintype.card W
  let v₀ : Fin m ≃ W := (Fintype.equivFinOfCardEq rfl).symm
  let v : Fin m ≃ W := (Tuple.sort fun i ↦ H.degree (v₀ i)).trans v₀
  have hmono : Monotone fun i ↦ H.degree (v i) := Tuple.monotone_sort fun i ↦ H.degree (v₀ i)
  refine SimpleGraph.isHamiltonian_of_posa v hcard hmono
    (fun k hk ↦ ?_) (fun k hk ↦ ?_)
  · by_contra hle; push Not at hle
    have hsub : (Finset.univ.filter fun j : Fin m ↦ j.val ≤ k.val).image v ⊆
        Finset.univ.filter fun u : W ↦ H.degree u ≤ k.val + 1 := by
      intro u hu
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hu
      have hj_le : j ≤ k := Fin.mk_le_mk.mpr (Finset.mem_filter.mp hj).2
      have hk_gt : H.degree (v k) ≤ k.val + 1 := by omega
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hmono hj_le).trans hk_gt⟩
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ v.injective] at h1
    have h2 : k.val + 1 ≤ (Finset.univ.filter fun j : Fin m ↦ j.val ≤ k.val).card := by
      let f : Fin (k.val + 1) → Fin m := fun a ↦ ⟨a.val, by have := a.isLt; have := k.isLt; omega⟩
      have hfinj : Function.Injective f := by
        intro a b hab
        have hval : (f a).val = (f b).val := congrArg Fin.val hab
        exact Fin.ext hval
      have himg : (Finset.univ : Finset (Fin (k.val + 1))).image f ⊆
          Finset.univ.filter fun j : Fin m ↦ j.val ≤ k.val := by
        intro j hj
        obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hj
        have := a.isLt; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [f]; omega⟩
      have hc := Finset.card_le_card himg
      rwa [Finset.card_image_of_injective _ hfinj, Finset.card_univ, Fintype.card_fin] at hc
    have h3 := hchv (k.val + 1) (by omega) (by dsimp [m] at hk ⊢; omega)
    omega
  · by_contra hle; push Not at hle
    let k' : Fin m := ⟨k.val + 1, SimpleGraph.val_add_one_lt_of_two_mul_eq_sub_one hk⟩
    have hsub : (Finset.univ.filter fun j : Fin m ↦ j.val ≤ k.val + 1).image v ⊆
        Finset.univ.filter fun u : W ↦ H.degree u ≤ k.val + 1 := by
      intro u hu
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hu
      have hj_le : j ≤ k' := Fin.mk_le_mk.mpr (Finset.mem_filter.mp hj).2
      have hk'_gt : H.degree (v k') ≤ k.val + 1 := by dsimp [k']; omega
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hmono hj_le).trans hk'_gt⟩
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ v.injective] at h1
    have h2 : k.val + 2 ≤ (Finset.univ.filter fun j : Fin m ↦ j.val ≤ k.val + 1).card := by
      let f : Fin (k.val + 2) → Fin m := fun a ↦ ⟨a.val, by have := a.isLt; have := k.isLt; omega⟩
      have hfinj : Function.Injective f := by
        intro a b hab
        have hval : (f a).val = (f b).val := congrArg Fin.val hab
        exact Fin.ext hval
      have himg : (Finset.univ : Finset (Fin (k.val + 2))).image f ⊆
          Finset.univ.filter fun j : Fin m ↦ j.val ≤ k.val + 1 := by
        intro j hj
        obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hj
        have := a.isLt; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp [f]; omega⟩
      have hc := Finset.card_le_card himg
      rwa [Finset.card_image_of_injective _ hfinj, Finset.card_univ, Fintype.card_fin] at hc
    have h3 := hchv (k.val + 1) (by omega) (by dsimp [m] at hk ⊢; omega)
    omega

end Papers.arxiv_2505_20652
