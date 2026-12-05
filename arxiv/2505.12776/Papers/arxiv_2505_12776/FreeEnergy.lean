module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kai Liang, "Independent Set Enumeration in
   King Graphs by Tensor Network Contractions", arXiv:2505.12776 (arXiv:2505.12776v2),
   https://arxiv.org/abs/2505.12776v2. Original paper copyright (c) 2025 Kai Liang, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_12776.KingTiling
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Average Free Energy and Two-Dimensional Submultiplicative Convergence

Formalization of Sections 2.2--2.3 of Kai Liang,
*Independent Set Enumeration in King Graphs by Tensor Network Contractions* (`arXiv:2505.12776v2`).

## Main declarations

- `Papers.arxiv_2505_12776.kappaRect`, `Papers.arxiv_2505_12776.kappa`:
  finite-rectangle average free energy `\kappa_{m \times n} = \ln N_{m \times n} / (m n)`
  and asymptotic average free energy `\kappa`.
- `Papers.arxiv_2505_12776.kingIndepCount_add_left`,
  `Papers.arxiv_2505_12776.kingIndepCount_add_right`,
  `Papers.arxiv_2505_12776.kingIndepCount_le_two_pow`:
  horizontal and vertical submultiplicativity and `2 ^ (m * n)` upper bound for `N_{m \times n}`.
- `Papers.arxiv_2505_12776.log_two_div_four_le_kappa`,
  `Papers.arxiv_2505_12776.kappa_pos`,
  `Papers.arxiv_2505_12776.kappa_le_log_two`,
  `Papers.arxiv_2505_12776.tendsto_kappaRect`:
  non-triviality bounds `(\ln 2) / 4 \le \kappa \le \ln 2` and two-dimensional Fekete convergence
  `\lim_{m, n \to \infty} \kappa_{m \times n} = \kappa`.

## Source correspondence

- Sections 2.2--2.3 (`O4_til.tex`): finite-board average free energy `\kappa_{m \times n}`,
  partition-based submultiplicativity across sub-rectangles, and existence of the thermodynamic
  limit `\kappa = \lim_{m, n \to \infty} \kappa_{m \times n}`.

## Formalization Notes

None in the definitions and convergence results formalized here.
-/

@[expose] public section

namespace Papers.arxiv_2505_12776

open Finset

/-! ### Chessboard Lattice Helpers -/

section Helpers

private lemma isIndepSet_kingGraph_iff {m n : ℕ}
    {S : Finset (Combinatorics.Chessboard.rectBoard m n)} :
    (Combinatorics.Chessboard.kingGraph
      (Combinatorics.Chessboard.rectBoard m n)).IsIndepSet (S : Set _) ↔
      ∀ u ∈ S, ∀ v ∈ S, u ≠ v →
        u.1.1 + 1 < v.1.1 ∨ v.1.1 + 1 < u.1.1 ∨ u.1.2 + 1 < v.1.2 ∨ v.1.2 + 1 < u.1.2 := by
  rw [SimpleGraph.isIndepSet_iff]
  refine ⟨fun h u hu v hv huv ↦ ?_, fun h u hu v hv huv ↦ ?_⟩
  · have hadj := h hu hv huv; dsimp only at hadj
    rw [Combinatorics.Chessboard.kingGraph_adj, Combinatorics.Chessboard.kingAdj_def] at hadj
    have hne : u.1 ≠ v.1 := Subtype.coe_ne_coe.mpr huv
    by_contra hnot; push Not at hnot
    exact hadj ⟨hne, abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩⟩
  · dsimp only; rw [Combinatorics.Chessboard.kingGraph_adj, Combinatorics.Chessboard.kingAdj_def]
    rintro ⟨_, h1, h2⟩
    rcases abs_le.mp h1 with ⟨_, _⟩; rcases abs_le.mp h2 with ⟨_, _⟩
    rcases h u hu v hv huv with hlt | hlt | hlt | hlt <;> linarith

private def oddGridEmbed (m n : ℕ) :
    Fin ((m + 1) / 2) × Fin ((n + 1) / 2) ↪ Combinatorics.Chessboard.rectBoard m n where
  toFun p := ⟨(2 * (p.1 : ℤ) + 1, 2 * (p.2 : ℤ) + 1), by
    rw [Combinatorics.Chessboard.mem_rectBoard_iff]; omega⟩
  inj' p q h := by
    have h1 := congrArg (fun z : Combinatorics.Chessboard.rectBoard m n ↦ z.1.1) h
    have h2 := congrArg (fun z : Combinatorics.Chessboard.rectBoard m n ↦ z.1.2) h
    dsimp at h1 h2; ext <;> omega

private lemma oddGridEmbed_apply (m n : ℕ) (p : Fin ((m + 1) / 2) × Fin ((n + 1) / 2)) :
    (oddGridEmbed m n p).1 = (2 * (p.1 : ℤ) + 1, 2 * (p.2 : ℤ) + 1) := rfl

private def oddGridSet (m n : ℕ) : Finset (Combinatorics.Chessboard.rectBoard m n) :=
  Finset.univ.map (oddGridEmbed m n)

private lemma card_oddGridSet (m n : ℕ) :
    (oddGridSet m n).card = ((m + 1) / 2) * ((n + 1) / 2) := by
  rw [oddGridSet, Finset.card_map, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin]

private lemma oddGridSet_isIndepSet (m n : ℕ) : oddGridSet m n ∈ kingIndepSets m n := by
  rw [mem_kingIndepSets_iff, isIndepSet_kingGraph_iff]
  intro u hu v hv huv
  rw [oddGridSet, Finset.mem_map] at hu hv
  obtain ⟨p, _, rfl⟩ := hu; obtain ⟨q, _, rfl⟩ := hv
  have hpq : p ≠ q := fun hEq ↦ huv (congrArg (oddGridEmbed m n) hEq)
  rw [oddGridEmbed_apply, oddGridEmbed_apply]
  by_cases h1 : p.1 = q.1
  · have h2 : (p.2 : ℕ) ≠ (q.2 : ℕ) := fun hEq ↦ hpq (Prod.ext h1 (Fin.ext hEq))
    omega
  · have h1' : (p.1 : ℕ) ≠ (q.1 : ℕ) := fun hEq ↦ h1 (Fin.ext hEq)
    omega

private lemma subset_mem_kingIndepSets {m n : ℕ}
    {S T : Finset (Combinatorics.Chessboard.rectBoard m n)}
    (hT : T ∈ kingIndepSets m n) (hST : S ⊆ T) : S ∈ kingIndepSets m n := by
  rw [mem_kingIndepSets_iff, isIndepSet_kingGraph_iff] at hT ⊢
  exact fun u hu v hv huv ↦ hT u (hST hu) v (hST hv) huv

end Helpers

/-! ### Average Free Energy and Two-Dimensional Fekete Convergence -/

section AverageFreeEnergy

/-- Finite-board average free energy `\kappa_{m \times n} = \ln N_{m \times n} / (m n)` per vertex
of the `m \times n` king graph. -/
noncomputable def kappaRect (m n : ℕ) : ℝ := Real.log (kingIndepCount m n) / ((m : ℝ) * n)

/-- Definitional unfolding of `Papers.arxiv_2505_12776.kappaRect`. -/
theorem kappaRect_def (m n : ℕ) :
    kappaRect m n = Real.log (kingIndepCount m n) / ((m : ℝ) * n) := rfl

private def leftRectEmbed (m₁ m₂ n : ℕ) :
    Combinatorics.Chessboard.rectBoard m₁ n ↪ Combinatorics.Chessboard.rectBoard (m₁ + m₂) n where
  toFun u := ⟨u.1, by
    have hu := Combinatorics.Chessboard.mem_rectBoard_iff.mp u.2
    rw [Combinatorics.Chessboard.mem_rectBoard_iff]; omega⟩
  inj' _ _ h := Subtype.ext
    (congrArg (fun z : Combinatorics.Chessboard.rectBoard (m₁ + m₂) n ↦ z.1) h)

private lemma leftRectEmbed_apply (m₁ m₂ n : ℕ) (u : Combinatorics.Chessboard.rectBoard m₁ n) :
    (leftRectEmbed m₁ m₂ n u).1 = u.1 := rfl

private def rightRectEmbed (m₁ m₂ n : ℕ) :
    Combinatorics.Chessboard.rectBoard m₂ n ↪ Combinatorics.Chessboard.rectBoard (m₁ + m₂) n where
  toFun u := ⟨(u.1.1 + m₁, u.1.2), by
    have hu := Combinatorics.Chessboard.mem_rectBoard_iff.mp u.2
    rw [Combinatorics.Chessboard.mem_rectBoard_iff]; omega⟩
  inj' _ _ h := by
    have h1 := congrArg (fun z : Combinatorics.Chessboard.rectBoard (m₁ + m₂) n ↦ z.1.1) h
    have h2 := congrArg (fun z : Combinatorics.Chessboard.rectBoard (m₁ + m₂) n ↦ z.1.2) h
    ext <;> dsimp at h1 h2 <;> omega

private lemma rightRectEmbed_apply (m₁ m₂ n : ℕ) (u : Combinatorics.Chessboard.rectBoard m₂ n) :
    (rightRectEmbed m₁ m₂ n u).1 = (u.1.1 + m₁, u.1.2) := rfl

private def splitLeft (m₁ m₂ n : ℕ)
    (S : Finset (Combinatorics.Chessboard.rectBoard (m₁ + m₂) n)) :
    Finset (Combinatorics.Chessboard.rectBoard m₁ n) :=
  Finset.univ.filter fun u ↦ leftRectEmbed m₁ m₂ n u ∈ S

private def splitRight (m₁ m₂ n : ℕ)
    (S : Finset (Combinatorics.Chessboard.rectBoard (m₁ + m₂) n)) :
    Finset (Combinatorics.Chessboard.rectBoard m₂ n) :=
  Finset.univ.filter fun u ↦ rightRectEmbed m₁ m₂ n u ∈ S

private lemma splitLeft_mem {m₁ m₂ n : ℕ}
    {S : Finset (Combinatorics.Chessboard.rectBoard (m₁ + m₂) n)}
    (hS : S ∈ kingIndepSets (m₁ + m₂) n) : splitLeft m₁ m₂ n S ∈ kingIndepSets m₁ n := by
  rw [mem_kingIndepSets_iff, isIndepSet_kingGraph_iff] at hS ⊢
  intro u hu v hv huv; rw [splitLeft, Finset.mem_filter] at hu hv
  have hsep := hS _ hu.2 _ hv.2 ((leftRectEmbed m₁ m₂ n).injective.ne huv)
  rwa [leftRectEmbed_apply, leftRectEmbed_apply] at hsep

private lemma splitRight_mem {m₁ m₂ n : ℕ}
    {S : Finset (Combinatorics.Chessboard.rectBoard (m₁ + m₂) n)}
    (hS : S ∈ kingIndepSets (m₁ + m₂) n) : splitRight m₁ m₂ n S ∈ kingIndepSets m₂ n := by
  rw [mem_kingIndepSets_iff, isIndepSet_kingGraph_iff] at hS ⊢
  intro u hu v hv huv; rw [splitRight, Finset.mem_filter] at hu hv
  have hsep := hS _ hu.2 _ hv.2 ((rightRectEmbed m₁ m₂ n).injective.ne huv)
  rw [rightRectEmbed_apply, rightRectEmbed_apply] at hsep; omega

private lemma split_inj (m₁ m₂ n : ℕ) :
    Function.Injective fun S : Finset (Combinatorics.Chessboard.rectBoard (m₁ + m₂) n) ↦
      (splitLeft m₁ m₂ n S, splitRight m₁ m₂ n S) := by
  intro S₁ S₂ hEq
  have hL : splitLeft m₁ m₂ n S₁ = splitLeft m₁ m₂ n S₂ := congrArg Prod.fst hEq
  have hR : splitRight m₁ m₂ n S₁ = splitRight m₁ m₂ n S₂ := congrArg Prod.snd hEq
  ext x; have hx := Combinatorics.Chessboard.mem_rectBoard_iff.mp x.2
  by_cases hle : x.1.1 ≤ m₁
  · let u : Combinatorics.Chessboard.rectBoard m₁ n :=
      ⟨x.1, Combinatorics.Chessboard.mem_rectBoard_iff.mpr ⟨hx.1, hle, hx.2.2.1, hx.2.2.2⟩⟩
    have huL : leftRectEmbed m₁ m₂ n u = x := Subtype.ext rfl
    simp only [splitLeft, Finset.ext_iff, Finset.mem_filter, Finset.mem_univ, true_and] at hL
    simpa [huL] using hL u
  · let u : Combinatorics.Chessboard.rectBoard m₂ n :=
      ⟨(x.1.1 - m₁, x.1.2), Combinatorics.Chessboard.mem_rectBoard_iff.mpr (by omega)⟩
    have huR : rightRectEmbed m₁ m₂ n u = x := by
      apply Subtype.ext; rw [rightRectEmbed_apply]; exact Prod.ext (by dsimp [u]; omega) rfl
    simp only [splitRight, Finset.ext_iff, Finset.mem_filter, Finset.mem_univ, true_and] at hR
    simpa [huR] using hR u

/-- Horizontal submultiplicativity of king-graph independent set counts:
`N_{(m₁ + m₂) × n} ≤ N_{m₁ × n} * N_{m₂ × n}`. -/
theorem kingIndepCount_add_left (m₁ m₂ n : ℕ) :
    kingIndepCount (m₁ + m₂) n ≤ kingIndepCount m₁ n * kingIndepCount m₂ n := by
  rw [kingIndepCount_def, kingIndepCount_def, kingIndepCount_def, ← Finset.card_product]
  refine Finset.card_le_card_of_injOn (fun S ↦ (splitLeft m₁ m₂ n S, splitRight m₁ m₂ n S))
    (fun S hS ↦ Finset.mem_product.mpr ⟨splitLeft_mem hS, splitRight_mem hS⟩) ?_
  intro S₁ _ S₂ _ hEq; exact split_inj m₁ m₂ n hEq

/-- Vertical submultiplicativity of king-graph independent set counts:
`N_{m × (n₁ + n₂)} ≤ N_{m × n₁} * N_{m × n₂}`. -/
theorem kingIndepCount_add_right (m n₁ n₂ : ℕ) :
    kingIndepCount m (n₁ + n₂) ≤ kingIndepCount m n₁ * kingIndepCount m n₂ := by
  rw [kingIndepCount_comm m (n₁ + n₂), kingIndepCount_comm m n₁, kingIndepCount_comm m n₂]
  exact kingIndepCount_add_left n₁ n₂ m

/-- Trivial upper bound `N_{m × n} ≤ 2 ^ (m * n)` from counting all subsets of vertices. -/
theorem kingIndepCount_le_two_pow (m n : ℕ) : kingIndepCount m n ≤ 2 ^ (m * n) := by
  rw [kingIndepCount_def]
  exact (Finset.card_le_univ _).trans_eq
    (Fintype.card_finset.trans (by rw [Combinatorics.Chessboard.card_rectBoard]))

/-- Asymptotic average free energy `\kappa = \inf_{m, n \ge 1} \kappa_{m \times n}` of the hard-core
king-graph lattice model. -/
noncomputable def kappa : ℝ := sInf {x : ℝ | ∃ m ≥ 1, ∃ n ≥ 1, x = kappaRect m n}

/-- Definitional unfolding of `Papers.arxiv_2505_12776.kappa`. -/
theorem kappa_def : kappa = sInf {x : ℝ | ∃ m ≥ 1, ∃ n ≥ 1, x = kappaRect m n} := rfl

private lemma kappaSet_bddBelow : BddBelow {x : ℝ | ∃ m ≥ 1, ∃ n ≥ 1, x = kappaRect m n} :=
  ⟨0, by
    rintro x ⟨m, _, n, _, rfl⟩; rw [kappaRect_def]
    exact div_nonneg (Real.log_nonneg (by exact_mod_cast kingIndepCount_pos m n)) (by positivity)⟩

private lemma kappaSet_nonempty : {x : ℝ | ∃ m ≥ 1, ∃ n ≥ 1, x = kappaRect m n}.Nonempty :=
  ⟨kappaRect 1 1, 1, le_rfl, 1, le_rfl, rfl⟩

/-- Every positive-sized finite rectangle bounds the asymptotic average free energy `\kappa` from
above: `\kappa \le \kappa_{m \times n}` for `m, n \ge 1`. -/
theorem kappa_le_kappaRect {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) : kappa ≤ kappaRect m n :=
  csInf_le kappaSet_bddBelow ⟨m, hm, n, hn, rfl⟩

private lemma two_pow_max_le_kingIndepCount (m n : ℕ) :
    2 ^ (((m + 1) / 2) * ((n + 1) / 2)) ≤ kingIndepCount m n := by
  rw [kingIndepCount_def, ← card_oddGridSet m n, ← Finset.card_powerset]
  exact Finset.card_le_card fun S hS ↦
    subset_mem_kingIndepSets (oddGridSet_isIndepSet m n) (Finset.mem_powerset.mp hS)

/-- Lower bound `\ln 2 / 4 \le \kappa` from the odd-coordinate subgrid of non-attacking kings. -/
theorem log_two_div_four_le_kappa : Real.log 2 / 4 ≤ kappa := by
  rw [kappa_def]
  refine le_csInf kappaSet_nonempty ?_
  rintro x ⟨m, hm, n, hn, rfl⟩; rw [kappaRect_def]
  have harea : (m : ℝ) * n ≤ 4 * ((((m + 1) / 2) * ((n + 1) / 2) : ℕ) : ℝ) := by
    exact_mod_cast (Nat.mul_le_mul (by omega : m ≤ 2 * ((m + 1) / 2))
      (by omega : n ≤ 2 * ((n + 1) / 2))).trans_eq (by ring)
  have hlog :
      ((((m + 1) / 2) * ((n + 1) / 2) : ℕ) : ℝ) * Real.log 2 ≤ Real.log (kingIndepCount m n) := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) (by exact_mod_cast two_pow_max_le_kingIndepCount m n)
  have hmul : (m : ℝ) * n * Real.log 2 ≤ 4 * Real.log (kingIndepCount m n) :=
    (mul_le_mul_of_nonneg_right harea (Real.log_nonneg (by norm_num))).trans (by linarith)
  have hmn : (0 : ℝ) < (m : ℝ) * n := by
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    positivity
  rw [div_le_div_iff₀ (by positivity) hmn]; linarith

/-- Strict positivity of the asymptotic average free energy `0 < \kappa`. -/
theorem kappa_pos : 0 < kappa :=
  lt_of_lt_of_le (div_pos (Real.log_pos (by norm_num)) (by norm_num))
    log_two_div_four_le_kappa

/-- Upper bound `\kappa \le \ln 2`. -/
theorem kappa_le_log_two : kappa ≤ Real.log 2 := by
  have h1 := kappa_le_kappaRect (m := 1) (n := 1) le_rfl le_rfl
  have hk11 : kingIndepCount 1 1 = 2 := by rw [kingIndepCount_one_left]; decide
  rw [kappaRect_def, hk11] at h1; simpa using h1

private lemma kingIndepCount_mul_left (k p n : ℕ) :
    kingIndepCount (k * p) n ≤ kingIndepCount p n ^ k := by
  induction k with
  | zero => rw [Nat.zero_mul, kingIndepCount_zero_left, pow_zero]
  | succ k ih =>
    rw [Nat.succ_mul, Nat.add_comm (k * p) p, pow_succ']
    exact (kingIndepCount_add_left p (k * p) n).trans (Nat.mul_le_mul_left _ ih)

private lemma kingIndepCount_mul_right (m l q : ℕ) :
    kingIndepCount m (l * q) ≤ kingIndepCount m q ^ l := by
  rw [kingIndepCount_comm m (l * q), kingIndepCount_comm m q]; exact kingIndepCount_mul_left l q m

private lemma log_kingIndepCount_le (a b : ℕ) :
    Real.log (kingIndepCount a b) ≤ (a : ℝ) * b * Real.log 2 := by
  have ha : (0 : ℝ) < kingIndepCount a b := by exact_mod_cast kingIndepCount_pos a b
  have hb : (kingIndepCount a b : ℝ) ≤ (2 : ℝ) ^ (a * b) := by
    exact_mod_cast kingIndepCount_le_two_pow a b
  exact (Real.log_le_log ha hb).trans_eq (by rw [Real.log_pow, Nat.cast_mul])

private lemma kappaRect_fekete_bound {p q m n : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hm : p ≤ m) (hn : q ≤ n) :
    kappaRect m n ≤ kappaRect p q +
      ((q : ℝ) / n + (p : ℝ) / m + (p : ℝ) * q / ((m : ℝ) * n)) * Real.log 2 := by
  let k := m / p; let r := m % p; let l := n / q; let s := n % q
  have hmp : k * p + r = m := by dsimp [k, r]; rw [Nat.mul_comm]; exact Nat.div_add_mod m p
  have hnq : l * q + s = n := by dsimp [l, s]; rw [Nat.mul_comm]; exact Nat.div_add_mod n q
  have hrp : r ≤ p := (Nat.mod_lt m (by omega)).le
  have hsq : s ≤ q := (Nat.mod_lt n (by omega)).le
  have hcount : kingIndepCount m n ≤ kingIndepCount p q ^ (k * l) * kingIndepCount p s ^ k *
      kingIndepCount r q ^ l * kingIndepCount r s := by
    have h1 := hmp ▸ (kingIndepCount_add_left (k * p) r n).trans
      (Nat.mul_le_mul_right _ (kingIndepCount_mul_left k p n))
    have h2 := hnq ▸ (kingIndepCount_add_right p (l * q) s).trans
      (Nat.mul_le_mul_right _ (kingIndepCount_mul_right p l q))
    have h3 := hnq ▸ (kingIndepCount_add_right r (l * q) s).trans
      (Nat.mul_le_mul_right _ (kingIndepCount_mul_right r l q))
    calc
      kingIndepCount m n ≤ (kingIndepCount p q ^ l * kingIndepCount p s) ^ k *
          (kingIndepCount r q ^ l * kingIndepCount r s) :=
        h1.trans (Nat.mul_le_mul (Nat.pow_le_pow_left h2 k) h3)
      _ = kingIndepCount p q ^ (k * l) * kingIndepCount p s ^ k *
          kingIndepCount r q ^ l * kingIndepCount r s := by
        rw [mul_pow, ← pow_mul, mul_comm l k]; ring
  have hc_pos : (0 : ℝ) < kingIndepCount m n := by exact_mod_cast kingIndepCount_pos m n
  have hne (a b : ℕ) : (kingIndepCount a b : ℝ) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt (kingIndepCount_pos a b)
  have hlog_le : Real.log (kingIndepCount m n) ≤
      (k * l : ℝ) * Real.log (kingIndepCount p q) + (k : ℝ) * Real.log (kingIndepCount p s) +
        (l : ℝ) * Real.log (kingIndepCount r q) + Real.log (kingIndepCount r s) := by
    have hcountR : (kingIndepCount m n : ℝ) ≤
        (kingIndepCount p q : ℝ) ^ (k * l) * (kingIndepCount p s : ℝ) ^ k *
          (kingIndepCount r q : ℝ) ^ l * (kingIndepCount r s : ℝ) := by exact_mod_cast hcount
    refine (Real.log_le_log hc_pos hcountR).trans_eq ?_
    rw [Real.log_mul (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (hne p q))
      (pow_ne_zero _ (hne p s))) (pow_ne_zero _ (hne r q))) (hne r s),
      Real.log_mul (mul_ne_zero (pow_ne_zero _ (hne p q)) (pow_ne_zero _ (hne p s)))
      (pow_ne_zero _ (hne r q)), Real.log_mul (pow_ne_zero _ (hne p q)) (pow_ne_zero _ (hne p s))]
    simp only [Real.log_pow, Nat.cast_mul]
  have hlog_pq : 0 ≤ Real.log (kingIndepCount p q) :=
    Real.log_nonneg (by exact_mod_cast kingIndepCount_pos p q)
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hkpR : (k : ℝ) * p ≤ m := by exact_mod_cast (by omega : k * p ≤ m)
  have hlqR : (l : ℝ) * q ≤ n := by exact_mod_cast (by omega : l * q ≤ n)
  have hrpR : (r : ℝ) ≤ p := by exact_mod_cast hrp
  have hsqR : (s : ℝ) ≤ q := by exact_mod_cast hsq
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast hq
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hp.trans hm
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hq.trans hn
  have ht1 : (k * l : ℝ) * Real.log (kingIndepCount p q) ≤ ((m : ℝ) * n) * kappaRect p q := by
    rw [kappaRect_def, show (k * l : ℝ) * Real.log (kingIndepCount p q) =
      ((k : ℝ) * p) * ((l : ℝ) * q) * (Real.log (kingIndepCount p q) / ((p : ℝ) * q)) by
      field_simp [hp_pos.ne', hq_pos.ne']]
    exact mul_le_mul_of_nonneg_right (mul_le_mul hkpR hlqR (by positivity) (by positivity))
      (div_nonneg hlog_pq (by positivity))
  have ht2 : (k : ℝ) * Real.log (kingIndepCount p s) ≤ (m : ℝ) * q * Real.log 2 :=
    (mul_le_mul_of_nonneg_left (log_kingIndepCount_le p s) (by positivity)).trans (by
      rw [show (k : ℝ) * ((p : ℝ) * s * Real.log 2) = ((k : ℝ) * p) * s * Real.log 2 by ring]
      exact mul_le_mul_of_nonneg_right (mul_le_mul hkpR hsqR (by positivity) (by positivity)) hlog2)
  have ht3 : (l : ℝ) * Real.log (kingIndepCount r q) ≤ (p : ℝ) * n * Real.log 2 :=
    (mul_le_mul_of_nonneg_left (log_kingIndepCount_le r q) (by positivity)).trans (by
      rw [show (l : ℝ) * ((r : ℝ) * q * Real.log 2) = r * ((l : ℝ) * q) * Real.log 2 by ring]
      exact mul_le_mul_of_nonneg_right (mul_le_mul hrpR hlqR (by positivity) (by positivity)) hlog2)
  have ht4 : Real.log (kingIndepCount r s) ≤ (p : ℝ) * q * Real.log 2 :=
    (log_kingIndepCount_le r s).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul hrpR hsqR (by positivity) (by positivity)) hlog2)
  rw [kappaRect_def, div_le_iff₀ (mul_pos hm_pos hn_pos)]
  calc Real.log (kingIndepCount m n)
        ≤ ((m : ℝ) * n) * kappaRect p q +
            ((m : ℝ) * q + (p : ℝ) * n + (p : ℝ) * q) * Real.log 2 := by linarith
    _ = (kappaRect p q + ((q : ℝ) / n + (p : ℝ) / m + (p : ℝ) * q / ((m : ℝ) * n)) *
          Real.log 2) * ((m : ℝ) * n) := by field_simp [hm_pos.ne', hn_pos.ne']

/-- Two-dimensional Fekete convergence of the finite-board average free energy:
`\lim_{m, n \to \infty} \kappa_{m \times n} = \kappa`. -/
theorem tendsto_kappaRect :
    Filter.Tendsto (fun p : ℕ × ℕ ↦ kappaRect p.1 p.2)
      (Filter.atTop ×ˢ Filter.atTop) (nhds kappa) := by
  rw [tendsto_order]; refine ⟨fun b hb ↦ ?_, fun b hb ↦ ?_⟩
  · filter_upwards [(Filter.eventually_ge_atTop 1).prod_mk (Filter.eventually_ge_atTop 1)] with z hz
    exact hb.trans_le (kappa_le_kappaRect hz.1 hz.2)
  · obtain ⟨_, ⟨p, hp, q, hq, rfl⟩, hpb⟩ := exists_lt_of_csInf_lt kappaSet_nonempty hb
    set δ : ℝ := b - kappaRect p q; have hδ : 0 < δ := sub_pos.mpr hpb
    let M : ℝ := max (3 * (q : ℝ) * Real.log 2 / δ)
      (max (3 * (p : ℝ) * Real.log 2 / δ) (3 * ((p : ℝ) * q) * Real.log 2 / δ))
    obtain ⟨N, hN⟩ := exists_nat_gt M; let K : ℕ := max (max p q) (max N 1)
    have hK_pos : (0 : ℝ) < K := by exact_mod_cast (le_max_right N 1).trans (le_max_right _ _)
    have hKp : p ≤ K := (le_max_left p q).trans (le_max_left _ _)
    have hKq : q ≤ K := (le_max_right p q).trans (le_max_left _ _)
    have hK1 : 1 ≤ K := (le_max_right N 1).trans (le_max_right _ _)
    have hMK : M < K := hN.trans_le (by exact_mod_cast (le_max_left N 1).trans (le_max_right _ _))
    have hdiv {x : ℝ} (hx : 3 * x * Real.log 2 / δ < K) : x * Real.log 2 / K < δ / 3 := by
      rw [div_lt_iff₀ hK_pos]; rw [div_lt_iff₀ hδ] at hx; linarith
    have hqK := hdiv ((le_max_left _ _).trans_lt hMK)
    have hpK := hdiv (((le_max_left _ _).trans (le_max_right _ _)).trans_lt hMK)
    have hpqK := hdiv (((le_max_right _ _).trans (le_max_right _ _)).trans_lt hMK)
    filter_upwards [(Filter.eventually_ge_atTop K).prod_mk (Filter.eventually_ge_atTop K)] with z hz
    have hmK : (K : ℝ) ≤ z.1 := by exact_mod_cast hz.1
    have hnK : (K : ℝ) ≤ z.2 := by exact_mod_cast hz.2
    have hKK : (K : ℝ) ≤ (z.1 : ℝ) * z.2 := by
      have hK_ge_one : (1 : ℝ) ≤ K := by exact_mod_cast hK1
      simpa using mul_le_mul hmK (hK_ge_one.trans hnK) (by positivity) (by positivity)
    have hbd := kappaRect_fekete_bound hp hq (hKp.trans hz.1) (hKq.trans hz.2)
    have ht1 : (q : ℝ) / z.2 * Real.log 2 ≤ (q : ℝ) * Real.log 2 / K := by
      rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_left (by positivity) hK_pos hnK
    have ht2 : (p : ℝ) / z.1 * Real.log 2 ≤ (p : ℝ) * Real.log 2 / K := by
      rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_left (by positivity) hK_pos hmK
    have ht3 : (p : ℝ) * q / ((z.1 : ℝ) * z.2) * Real.log 2 ≤ (p : ℝ) * q * Real.log 2 / K := by
      rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_left (by positivity) hK_pos hKK
    linarith [hbd, ht1, ht2, ht3, hqK, hpK, hpqK]

end AverageFreeEnergy

end Papers.arxiv_2505_12776
