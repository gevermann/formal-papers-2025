module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kord Eickmeyer, Georg Schindling, "Deciding
   Sparseness of Regular Languages of Finite Trees and Infinite Words", arXiv:2507.03465,
   https://arxiv.org/abs/2507.03465. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_03465.TreeDefs
public import Papers.arxiv_2507_03465.TreeMonkey

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.List.TFAE
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Sparseness Characterization of Regular Tree Languages

This module proves the main structural characterization of sparse regular tree languages from
Section 3 of Eickmeyer and Schindling, *Deciding Sparseness of Regular Languages of Finite Trees
and Infinite Words* (`arXiv:2507.03465`):

* **Lemma 3.2** (`lem:embed:prob`, `main.tex:635-643`): exact density scaling for `L T` and `T L`,
  together with the sharp repaired bounds for `L T⁻¹`, `T⁻¹ L`, and `L [T_k, ..., T_1]⁻¹` (with
  the missing factor `|Σ|` per quotient restored) and compiling counterexamples to the literal
  bounds in parts (2) and (3).
* **Lemma 3.3** (`lem:reachable`, `main.tex:679-684`): every reachable state of a tree automaton
  is witnessed by a tree of size at most `2^|Q| - 1`.
* **Lemma 3.4** (`lem:bound`, `main.tex:723-730`): uniform iterated-quotient witness bound for
  subtrees of a regular tree language.
* **Theorem 3.5** (`thm:koga:trees`, `main.tex:757-764`): every sparse regular tree language
  admits a forbidden subtree.
* **Theorem 3.7** (`thm:tree:condition`, `main.tex:810-823`) and **Remark 3.8**
  (`main.tex:851-858`): equivalence of sparseness (resp. density `1`), forbidden (resp. universal)
  subtrees, and nonempty rejecting (resp. accepting) sinks of a reduced complete deterministic
  tree automaton, together with compiling counterexamples showing that nonemptiness of the sink,
  determinism, and completeness are necessary.
-/

public section

namespace Papers.arxiv_2507_03465

open Filter Finset Set
open scoped Topology

/-! ### Asymptotic Ratio of Consecutive Catalan Numbers -/

private theorem catalan_succ_mul (n : ℕ) :
    (n + 2) * catalan (n + 1) = 2 * (2 * n + 1) * catalan n := by
  have h1 := succ_mul_catalan_eq_centralBinom (n + 1)
  have h2 := Nat.succ_mul_centralBinom_succ n
  have h3 := succ_mul_catalan_eq_centralBinom n
  have hmul : (n + 1) * ((n + 2) * catalan (n + 1)) =
      (n + 1) * (2 * (2 * n + 1) * catalan n) := by
    calc
      (n + 1) * ((n + 2) * catalan (n + 1))
        = (n + 1) * (n + 1).centralBinom := by rw [h1]
      _ = 2 * (2 * n + 1) * n.centralBinom := h2
      _ = 2 * (2 * n + 1) * ((n + 1) * catalan n) := by rw [h3]
      _ = (n + 1) * (2 * (2 * n + 1) * catalan n) := by ring
  exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos n) hmul

/-- `C_n / C_{n+1} → 1 / 4` as `n → ∞`. -/
theorem tendsto_catalan_div_succ :
    Tendsto (fun n : ℕ => (catalan n : ℝ) / (catalan (n + 1) : ℝ)) atTop (nhds (1 / 4 : ℝ)) := by
  have hratio : ∀ n : ℕ,
      (catalan n : ℝ) / (catalan (n + 1) : ℝ) =
        ((n : ℝ) + 2) / (2 * (2 * (n : ℝ) + 1)) := by
    intro n
    have h := catalan_succ_mul n
    have hR : ((n : ℝ) + 2) * (catalan (n + 1) : ℝ) =
        2 * (2 * (n : ℝ) + 1) * (catalan n : ℝ) := by
      exact_mod_cast h
    have hc : (catalan (n + 1) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (catalan_pos _).ne'
    have hd : 2 * (2 * (n : ℝ) + 1) ≠ 0 := by positivity
    rw [div_eq_div_iff hc hd]
    linarith
  simp_rw [hratio]
  have hinv : Tendsto (fun n : ℕ => (1 : ℝ) / (n : ℝ)) atTop (nhds 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have hrew : ∀ᶠ n : ℕ in atTop,
      ((n : ℝ) + 2) / (2 * (2 * (n : ℝ) + 1)) =
        (1 + 2 * ((1 : ℝ) / (n : ℝ))) / (4 + 2 * ((1 : ℝ) / (n : ℝ))) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hn0]
    ring
  refine Tendsto.congr' (hrew.mono fun _ h => h.symm) ?_
  have hnum : Tendsto (fun n : ℕ => 1 + 2 * ((1 : ℝ) / (n : ℝ))) atTop (nhds (1 + 2 * 0)) :=
    tendsto_const_nhds.add (hinv.const_mul 2)
  have hden : Tendsto (fun n : ℕ => 4 + 2 * ((1 : ℝ) / (n : ℝ))) atTop (nhds (4 + 2 * 0)) :=
    tendsto_const_nhds.add (hinv.const_mul 2)
  have hdiv := hnum.div hden (by norm_num)
  norm_num at hdiv
  exact hdiv.congr fun x => by simp [one_div]

/-- `C_{n - k} / C_n → (1 / 4)^k` as `n → ∞`. -/
theorem tendsto_catalan_sub_div (k : ℕ) :
    Tendsto (fun n : ℕ => (catalan (n - k) : ℝ) / (catalan n : ℝ)) atTop
      (nhds ((1 / 4 : ℝ) ^ k)) := by
  induction k with
  | zero =>
    have h1 : ∀ n : ℕ, (catalan n : ℝ) / (catalan n : ℝ) = 1 := fun n =>
      div_self (Nat.cast_ne_zero.mpr (catalan_pos n).ne')
    simp [h1]
  | succ k ih =>
    have hshift : Tendsto (fun n : ℕ => (catalan (n - (k + 1)) : ℝ) / (catalan (n - k) : ℝ))
        atTop (nhds (1 / 4 : ℝ)) := by
      have hcomp := tendsto_catalan_div_succ.comp (tendsto_sub_atTop_nat (k + 1))
      refine hcomp.congr' ?_
      filter_upwards [eventually_ge_atTop (k + 1)] with n hn
      have hsub : n - (k + 1) + 1 = n - k := by omega
      simp [Function.comp_apply, hsub]
    have hmul := ih.mul hshift
    rw [← pow_succ] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop (k + 1)] with n _
    have hck : (catalan (n - k) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (catalan_pos _).ne'
    field_simp [hck]

/-- `C_{n + k} / C_n → 4^k` as `n → ∞`. -/
theorem tendsto_catalan_add_div (k : ℕ) :
    Tendsto (fun n : ℕ => (catalan (n + k) : ℝ) / (catalan n : ℝ)) atTop
      (nhds ((4 : ℝ) ^ k)) := by
  have h1 := (tendsto_catalan_sub_div k).comp (tendsto_add_atTop_nat k)
  have h2 : Tendsto (fun n : ℕ => (catalan n : ℝ) / (catalan (n + k) : ℝ)) atTop
      (nhds ((1 / 4 : ℝ) ^ k)) :=
    h1.congr fun n => by simp [Function.comp_apply]
  have hinv := h2.inv₀ (by positivity : (1 / 4 : ℝ) ^ k ≠ 0)
  have hrhs : ((1 / 4 : ℝ) ^ k)⁻¹ = (4 : ℝ) ^ k := by
    rw [one_div, inv_pow, inv_inv]
  rw [hrhs] at hinv
  refine hinv.congr fun n => ?_
  rw [inv_div]

/-! ### Helper Lemmas for `limsup` Under Shifts and Convergent Multipliers -/

private theorem limsup_mul_of_tendsto_pos {u v : ℕ → ℝ} {c : ℝ}
    (hu_nonneg : ∀ n, 0 ≤ u n) (hu_bdd : IsBoundedUnder (· ≤ ·) atTop u)
    (hv_nonneg : ∀ n, 0 ≤ v n) (hv : Tendsto v atTop (nhds c)) :
    Filter.limsup (fun n => u n * v n) atTop = Filter.limsup u atTop * c := by
  have hv_bdd : IsBoundedUnder (· ≤ ·) atTop v := hv.isBoundedUnder_le
  have hfreq : ∃ᶠ n in atTop, 0 ≤ u n :=
    (Eventually.of_forall hu_nonneg).frequently
  have hv_ev : 0 ≤ᶠ[atTop] v := Eventually.of_forall hv_nonneg
  have hle : Filter.limsup (fun n => u n * v n) atTop ≤ Filter.limsup u atTop * c := by
    have h := limsup_mul_le hfreq hu_bdd hv_ev hv_bdd
    rw [hv.limsup_eq] at h
    exact h
  have hge : Filter.limsup u atTop * c ≤ Filter.limsup (fun n => u n * v n) atTop := by
    have h := le_limsup_mul hfreq hu_bdd hv_ev hv_bdd
    rw [hv.liminf_eq] at h
    exact h
  exact le_antisymm hle hge

private theorem limsup_comp_add (f : ℕ → ℝ) (k : ℕ) :
    Filter.limsup (fun n => f (n + k)) atTop = Filter.limsup f atTop := by
  simp only [Filter.limsup_eq]
  congr 1
  ext a
  simp only [Set.mem_ofPred_eq, Filter.eventually_atTop]
  constructor
  · rintro ⟨N, hN⟩
    exact ⟨N + k, fun m hm => by
      have h := hN (m - k) (by omega)
      rwa [show m - k + k = m by omega] at h⟩
  · rintro ⟨N, hN⟩
    exact ⟨N, fun n hn => hN (n + k) (by omega)⟩

private theorem limsup_comp_sub (f : ℕ → ℝ) (k : ℕ) :
    Filter.limsup (fun n => f (n - k)) atTop = Filter.limsup f atTop := by
  have h1 := limsup_comp_add (fun n => f (n - k)) k
  have h2 : (fun n : ℕ => f (n + k - k)) = f := by
    ext n; simp
  rw [h2] at h1
  exact h1.symm

/-! ### Lemma 3.2 (`lem:embed:prob`): Density Scaling Under Multiplication and Quotients -/

private theorem card_filter_rightMul {α : Type*} [Fintype α]
    (L : Set (BinaryTree α)) (T : BinaryTree α) (m : ℕ)
    [DecidablePred (· ∈ rightMul L T)] [DecidablePred (· ∈ L)] :
    ((labelledTreesOfSize α (m + T.numNodes + 1)).filter (· ∈ rightMul L T)).card =
      Fintype.card α * ((labelledTreesOfSize α m).filter (· ∈ L)).card := by
  let _ : DecidableEq α := Classical.decEq α
  let f : α × BinaryTree α ↪ BinaryTree α :=
    ⟨fun x => BinaryTree.node x.1 x.2 T, fun ⟨a₁, s₁⟩ ⟨a₂, s₂⟩ h => by
      simp only [BinaryTree.node.injEq] at h
      exact Prod.ext h.1 h.2.1⟩
  have hEq : (labelledTreesOfSize α (m + T.numNodes + 1)).filter (· ∈ rightMul L T) =
      ((Finset.univ : Finset α) ×ˢ ((labelledTreesOfSize α m).filter (· ∈ L))).map f := by
    ext t
    simp only [Finset.mem_filter, mem_labelledTreesOfSize, mem_rightMul, conc_eq_node,
      Finset.mem_map, Finset.mem_product, Finset.mem_univ, true_and, Prod.exists]
    constructor
    · rintro ⟨hsz, a, S, hSL, rfl⟩
      simp only [BinaryTree.numNodes] at hsz
      exact ⟨a, S, ⟨by omega, hSL⟩, rfl⟩
    · rintro ⟨a, S, ⟨hSsz, hSL⟩, rfl⟩
      refine ⟨?_, a, S, hSL, rfl⟩
      change (BinaryTree.node a S T).numNodes = m + T.numNodes + 1
      simp only [BinaryTree.numNodes, hSsz]
  rw [hEq, Finset.card_map, Finset.card_product, Finset.card_univ]

private theorem card_filter_leftMul {α : Type*} [Fintype α]
    (T : BinaryTree α) (L : Set (BinaryTree α)) (m : ℕ)
    [DecidablePred (· ∈ leftMul T L)] [DecidablePred (· ∈ L)] :
    ((labelledTreesOfSize α (m + T.numNodes + 1)).filter (· ∈ leftMul T L)).card =
      Fintype.card α * ((labelledTreesOfSize α m).filter (· ∈ L)).card := by
  let _ : DecidableEq α := Classical.decEq α
  let f : α × BinaryTree α ↪ BinaryTree α :=
    ⟨fun x => BinaryTree.node x.1 T x.2, fun ⟨a₁, s₁⟩ ⟨a₂, s₂⟩ h => by
      simp only [BinaryTree.node.injEq] at h
      exact Prod.ext h.1 h.2.2⟩
  have hEq : (labelledTreesOfSize α (m + T.numNodes + 1)).filter (· ∈ leftMul T L) =
      ((Finset.univ : Finset α) ×ˢ ((labelledTreesOfSize α m).filter (· ∈ L))).map f := by
    ext t
    simp only [Finset.mem_filter, mem_labelledTreesOfSize, mem_leftMul, conc_eq_node,
      Finset.mem_map, Finset.mem_product, Finset.mem_univ, true_and, Prod.exists]
    constructor
    · rintro ⟨hsz, a, S, hSL, rfl⟩
      simp only [BinaryTree.numNodes] at hsz
      exact ⟨a, S, ⟨by omega, hSL⟩, rfl⟩
    · rintro ⟨a, S, ⟨hSsz, hSL⟩, rfl⟩
      refine ⟨?_, a, S, hSL, rfl⟩
      change (BinaryTree.node a T S).numNodes = m + T.numNodes + 1
      simp only [BinaryTree.numNodes, hSsz]
      omega
  rw [hEq, Finset.card_map, Finset.card_product, Finset.card_univ]

/-- **Lemma 3.2(1)** (`lem:embed:prob`, `main.tex:639`):
`ℙ̄_lim(L T) = ℙ̄_lim(L) / (|Σ|^|T| · 4^(|T| + 1))`. -/
theorem lem_embed_prob_one {α : Type*} [Fintype α] [Nonempty α]
    (L : Set (BinaryTree α)) (T : BinaryTree α) :
    probLimSup (rightMul L T) =
      (1 / ((Fintype.card α : ℝ) ^ T.numNodes * (4 : ℝ) ^ (T.numNodes + 1))) * probLimSup L := by
  classical
  set k : ℕ := T.numNodes + 1
  have hev : ∀ᶠ n : ℕ in atTop,
      probTree n (rightMul L T) =
        probTree (n - k) L *
          ((1 / (Fintype.card α : ℝ) ^ T.numNodes) *
            ((catalan (n - k) : ℝ) / (catalan n : ℝ))) := by
    filter_upwards [eventually_ge_atTop k] with n hn
    have hnk : n = (n - k) + T.numNodes + 1 := by omega
    rw [probTree_eq_card_div, probTree_eq_card_div]
    have hcard :
        ((labelledTreesOfSize α n).filter (· ∈ rightMul L T)).card =
          Fintype.card α * ((labelledTreesOfSize α (n - k)).filter (· ∈ L)).card := by
      conv_lhs => rw [hnk]
      exact card_filter_rightMul L T (n - k)
    rw [hcard]
    push_cast
    have hσ_pos : (0 : ℝ) < (Fintype.card α : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hcn_pos : (0 : ℝ) < (catalan n : ℝ) := Nat.cast_pos.mpr (catalan_pos n)
    have hcnk_pos : (0 : ℝ) < (catalan (n - k) : ℝ) := Nat.cast_pos.mpr (catalan_pos (n - k))
    have hpow : (Fintype.card α : ℝ) ^ n =
        (Fintype.card α : ℝ) ^ (n - k) * (Fintype.card α : ℝ) ^ T.numNodes *
          (Fintype.card α : ℝ) := by
      conv_lhs => rw [hnk, pow_succ, pow_add]
    rw [hpow]
    rw [div_mul_div_comm, div_mul_div_comm, div_eq_div_iff (by positivity) (by positivity)]
    ring
  rw [probLimSup_eq_limsup, probLimSup_eq_limsup]
  rw [limsup_congr hev]
  have hv_tendsto :
      Tendsto (fun n : ℕ =>
        (1 / (Fintype.card α : ℝ) ^ T.numNodes) * ((catalan (n - k) : ℝ) / (catalan n : ℝ)))
        atTop (nhds ((1 / (Fintype.card α : ℝ) ^ T.numNodes) * (1 / 4 : ℝ) ^ k)) :=
    (tendsto_catalan_sub_div k).const_mul _
  have hu_bdd : IsBoundedUnder (· ≤ ·) atTop (fun n => probTree (n - k) L) :=
    ⟨1, eventually_map.mpr (Eventually.of_forall fun n => probTree_le_one (n - k) L)⟩
  rw [limsup_mul_of_tendsto_pos (fun n => probTree_nonneg (n - k) L) hu_bdd
    (fun n => by positivity) hv_tendsto]
  rw [limsup_comp_sub (fun n => probTree n L) k]
  rw [div_pow, one_pow]
  ring

/-- Left-symmetric version of Lemma 3.2(1):
`ℙ̄_lim(T L) = ℙ̄_lim(L) / (|Σ|^|T| · 4^(|T| + 1))`. -/
theorem lem_embed_prob_one_left {α : Type*} [Fintype α] [Nonempty α]
    (T : BinaryTree α) (L : Set (BinaryTree α)) :
    probLimSup (leftMul T L) =
      (1 / ((Fintype.card α : ℝ) ^ T.numNodes * (4 : ℝ) ^ (T.numNodes + 1))) * probLimSup L := by
  classical
  set k : ℕ := T.numNodes + 1
  have hev : ∀ᶠ n : ℕ in atTop,
      probTree n (leftMul T L) =
        probTree (n - k) L *
          ((1 / (Fintype.card α : ℝ) ^ T.numNodes) *
            ((catalan (n - k) : ℝ) / (catalan n : ℝ))) := by
    filter_upwards [eventually_ge_atTop k] with n hn
    have hnk : n = (n - k) + T.numNodes + 1 := by omega
    rw [probTree_eq_card_div, probTree_eq_card_div]
    have hcard :
        ((labelledTreesOfSize α n).filter (· ∈ leftMul T L)).card =
          Fintype.card α * ((labelledTreesOfSize α (n - k)).filter (· ∈ L)).card := by
      conv_lhs => rw [hnk]
      exact card_filter_leftMul T L (n - k)
    rw [hcard]
    push_cast
    have hσ_pos : (0 : ℝ) < (Fintype.card α : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hcn_pos : (0 : ℝ) < (catalan n : ℝ) := Nat.cast_pos.mpr (catalan_pos n)
    have hcnk_pos : (0 : ℝ) < (catalan (n - k) : ℝ) := Nat.cast_pos.mpr (catalan_pos (n - k))
    have hpow : (Fintype.card α : ℝ) ^ n =
        (Fintype.card α : ℝ) ^ (n - k) * (Fintype.card α : ℝ) ^ T.numNodes *
          (Fintype.card α : ℝ) := by
      conv_lhs => rw [hnk, pow_succ, pow_add]
    rw [hpow]
    rw [div_mul_div_comm, div_mul_div_comm, div_eq_div_iff (by positivity) (by positivity)]
    ring
  rw [probLimSup_eq_limsup, probLimSup_eq_limsup]
  rw [limsup_congr hev]
  have hv_tendsto :
      Tendsto (fun n : ℕ =>
        (1 / (Fintype.card α : ℝ) ^ T.numNodes) * ((catalan (n - k) : ℝ) / (catalan n : ℝ)))
        atTop (nhds ((1 / (Fintype.card α : ℝ) ^ T.numNodes) * (1 / 4 : ℝ) ^ k)) :=
    (tendsto_catalan_sub_div k).const_mul _
  have hu_bdd : IsBoundedUnder (· ≤ ·) atTop (fun n => probTree (n - k) L) :=
    ⟨1, eventually_map.mpr (Eventually.of_forall fun n => probTree_le_one (n - k) L)⟩
  rw [limsup_mul_of_tendsto_pos (fun n => probTree_nonneg (n - k) L) hu_bdd
    (fun n => by positivity) hv_tendsto]
  rw [limsup_comp_sub (fun n => probTree n L) k]
  rw [div_pow, one_pow]
  ring

/-- **Lemma 3.2(2) (sharp repair)** (`lem:embed:prob`, `main.tex:640`):
`ℙ̄_lim(L T⁻¹) ≤ |Σ|^(|T| + 1) · 4^(|T| + 1) · ℙ̄_lim(L)`.
See `counterexample_lem_embed_prob_two` for the counterexample to the literal `|Σ|^|T|` exponent. -/
theorem lem_embed_prob_two_right {α : Type*} [Fintype α] [Nonempty α]
    (L : Set (BinaryTree α)) (T : BinaryTree α) :
    probLimSup (rightQuot L T) ≤
      (Fintype.card α : ℝ) ^ (T.numNodes + 1) * (4 : ℝ) ^ (T.numNodes + 1) * probLimSup L := by
  classical
  set k : ℕ := T.numNodes + 1
  have hle : ∀ m : ℕ,
      probTree m (rightQuot L T) ≤
        probTree (m + k) L *
          ((Fintype.card α : ℝ) ^ k * ((catalan (m + k) : ℝ) / (catalan m : ℝ))) := by
    intro m
    rw [probTree_eq_card_div, probTree_eq_card_div]
    have hcard :
        ((labelledTreesOfSize α m).filter (· ∈ rightQuot L T)).card ≤
          ((labelledTreesOfSize α (m + k)).filter (· ∈ L)).card := by
      let g : BinaryTree α → BinaryTree α := fun S =>
        if h : S ∈ rightQuot L T then conc (Classical.choose (mem_rightQuot.mp h)) S T else .nil
      refine Finset.card_le_card_of_injOn g ?_ ?_
      · intro S hS
        simp only [Finset.mem_coe, Finset.mem_filter, mem_labelledTreesOfSize] at hS ⊢
        have hmem : S ∈ rightQuot L T := hS.2
        simp only [g, hmem, ↓reduceDIte]
        exact ⟨by simp [conc_eq_node, BinaryTree.numNodes, k, hS.1]; omega,
          Classical.choose_spec (mem_rightQuot.mp hmem)⟩
      · intro S₁ hS₁ S₂ hS₂ hEq
        simp only [Finset.mem_coe, Finset.mem_filter] at hS₁ hS₂
        simp only [g, hS₁.2, hS₂.2, ↓reduceDIte, conc_eq_node, BinaryTree.node.injEq] at hEq
        exact hEq.2.1
    have hcardR :
        (((labelledTreesOfSize α m).filter (· ∈ rightQuot L T)).card : ℝ) ≤
          (((labelledTreesOfSize α (m + k)).filter (· ∈ L)).card : ℝ) := by
      exact_mod_cast hcard
    have hσ_pos : (0 : ℝ) < (Fintype.card α : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hcm_pos : (0 : ℝ) < (catalan m : ℝ) := Nat.cast_pos.mpr (catalan_pos m)
    have hcmk_pos : (0 : ℝ) < (catalan (m + k) : ℝ) := Nat.cast_pos.mpr (catalan_pos (m + k))
    have hden_pos : (0 : ℝ) < (catalan m : ℝ) * (Fintype.card α : ℝ) ^ m := by positivity
    calc
      (((labelledTreesOfSize α m).filter (· ∈ rightQuot L T)).card : ℝ) /
          ((catalan m : ℝ) * (Fintype.card α : ℝ) ^ m)
        ≤ (((labelledTreesOfSize α (m + k)).filter (· ∈ L)).card : ℝ) /
            ((catalan m : ℝ) * (Fintype.card α : ℝ) ^ m) :=
          div_le_div_of_nonneg_right hcardR hden_pos.le
      _ = (((labelledTreesOfSize α (m + k)).filter (· ∈ L)).card : ℝ) /
            ((catalan (m + k) : ℝ) * (Fintype.card α : ℝ) ^ (m + k)) *
            ((Fintype.card α : ℝ) ^ k * ((catalan (m + k) : ℝ) / (catalan m : ℝ))) := by
          rw [pow_add]
          field_simp [hσ_pos.ne', hcm_pos.ne', hcmk_pos.ne']
  have hv_tendsto :
      Tendsto (fun m : ℕ =>
        (Fintype.card α : ℝ) ^ k * ((catalan (m + k) : ℝ) / (catalan m : ℝ)))
        atTop (nhds ((Fintype.card α : ℝ) ^ k * (4 : ℝ) ^ k)) :=
    (tendsto_catalan_add_div k).const_mul _
  have hu_bdd : IsBoundedUnder (· ≤ ·) atTop (fun m => probTree (m + k) L) :=
    ⟨1, eventually_map.mpr (Eventually.of_forall fun m => probTree_le_one (m + k) L)⟩
  have hprod_bdd :
      IsBoundedUnder (· ≤ ·) atTop
        (fun m => probTree (m + k) L *
          ((Fintype.card α : ℝ) ^ k * ((catalan (m + k) : ℝ) / (catalan m : ℝ)))) :=
    isBoundedUnder_le_mul_of_nonneg ((Eventually.of_forall fun m => probTree_nonneg _ _).frequently)
      hu_bdd (Eventually.of_forall fun _ => by positivity) hv_tendsto.isBoundedUnder_le
  rw [probLimSup_eq_limsup, probLimSup_eq_limsup]
  calc
    Filter.limsup (fun m => probTree m (rightQuot L T)) atTop
      ≤ Filter.limsup (fun m => probTree (m + k) L *
          ((Fintype.card α : ℝ) ^ k * ((catalan (m + k) : ℝ) / (catalan m : ℝ)))) atTop :=
        limsup_le_limsup (Eventually.of_forall hle) (isCoboundedUnder_probTree _) hprod_bdd
    _ = Filter.limsup (fun m => probTree (m + k) L) atTop *
          ((Fintype.card α : ℝ) ^ k * (4 : ℝ) ^ k) :=
        limsup_mul_of_tendsto_pos (fun m => probTree_nonneg _ _) hu_bdd
          (fun _ => by positivity) hv_tendsto
    _ = (Fintype.card α : ℝ) ^ k * (4 : ℝ) ^ k * Filter.limsup (fun m => probTree m L) atTop := by
        rw [limsup_comp_add (fun m => probTree m L) k, mul_comm]

/-- Left-quotient half of **Lemma 3.2(2) (sharp repair)** (`lem:embed:prob`, `main.tex:640`):
`ℙ̄_lim(T⁻¹ L) ≤ |Σ|^(|T| + 1) · 4^(|T| + 1) · ℙ̄_lim(L)`. -/
theorem lem_embed_prob_two_left {α : Type*} [Fintype α] [Nonempty α]
    (T : BinaryTree α) (L : Set (BinaryTree α)) :
    probLimSup (leftQuot T L) ≤
      (Fintype.card α : ℝ) ^ (T.numNodes + 1) * (4 : ℝ) ^ (T.numNodes + 1) * probLimSup L := by
  classical
  set k : ℕ := T.numNodes + 1
  have hle : ∀ m : ℕ,
      probTree m (leftQuot T L) ≤
        probTree (m + k) L *
          ((Fintype.card α : ℝ) ^ k * ((catalan (m + k) : ℝ) / (catalan m : ℝ))) := by
    intro m
    rw [probTree_eq_card_div, probTree_eq_card_div]
    have hcard :
        ((labelledTreesOfSize α m).filter (· ∈ leftQuot T L)).card ≤
          ((labelledTreesOfSize α (m + k)).filter (· ∈ L)).card := by
      let g : BinaryTree α → BinaryTree α := fun S =>
        if h : S ∈ leftQuot T L then conc (Classical.choose (mem_leftQuot.mp h)) T S else .nil
      refine Finset.card_le_card_of_injOn g ?_ ?_
      · intro S hS
        simp only [Finset.mem_coe, Finset.mem_filter, mem_labelledTreesOfSize] at hS ⊢
        have hmem : S ∈ leftQuot T L := hS.2
        simp only [g, hmem, ↓reduceDIte]
        exact ⟨by simp [conc_eq_node, BinaryTree.numNodes, k, hS.1]; omega,
          Classical.choose_spec (mem_leftQuot.mp hmem)⟩
      · intro S₁ hS₁ S₂ hS₂ hEq
        simp only [Finset.mem_coe, Finset.mem_filter] at hS₁ hS₂
        simp only [g, hS₁.2, hS₂.2, ↓reduceDIte, conc_eq_node, BinaryTree.node.injEq] at hEq
        exact hEq.2.2
    have hcardR :
        (((labelledTreesOfSize α m).filter (· ∈ leftQuot T L)).card : ℝ) ≤
          (((labelledTreesOfSize α (m + k)).filter (· ∈ L)).card : ℝ) := by
      exact_mod_cast hcard
    have hσ_pos : (0 : ℝ) < (Fintype.card α : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hcm_pos : (0 : ℝ) < (catalan m : ℝ) := Nat.cast_pos.mpr (catalan_pos m)
    have hcmk_pos : (0 : ℝ) < (catalan (m + k) : ℝ) := Nat.cast_pos.mpr (catalan_pos (m + k))
    have hden_pos : (0 : ℝ) < (catalan m : ℝ) * (Fintype.card α : ℝ) ^ m := by positivity
    calc
      (((labelledTreesOfSize α m).filter (· ∈ leftQuot T L)).card : ℝ) /
          ((catalan m : ℝ) * (Fintype.card α : ℝ) ^ m)
        ≤ (((labelledTreesOfSize α (m + k)).filter (· ∈ L)).card : ℝ) /
            ((catalan m : ℝ) * (Fintype.card α : ℝ) ^ m) :=
          div_le_div_of_nonneg_right hcardR hden_pos.le
      _ = (((labelledTreesOfSize α (m + k)).filter (· ∈ L)).card : ℝ) /
            ((catalan (m + k) : ℝ) * (Fintype.card α : ℝ) ^ (m + k)) *
            ((Fintype.card α : ℝ) ^ k * ((catalan (m + k) : ℝ) / (catalan m : ℝ))) := by
          rw [pow_add]
          field_simp [hσ_pos.ne', hcm_pos.ne', hcmk_pos.ne']
  have hv_tendsto :
      Tendsto (fun m : ℕ =>
        (Fintype.card α : ℝ) ^ k * ((catalan (m + k) : ℝ) / (catalan m : ℝ)))
        atTop (nhds ((Fintype.card α : ℝ) ^ k * (4 : ℝ) ^ k)) :=
    (tendsto_catalan_add_div k).const_mul _
  have hu_bdd : IsBoundedUnder (· ≤ ·) atTop (fun m => probTree (m + k) L) :=
    ⟨1, eventually_map.mpr (Eventually.of_forall fun m => probTree_le_one (m + k) L)⟩
  have hprod_bdd :
      IsBoundedUnder (· ≤ ·) atTop
        (fun m => probTree (m + k) L *
          ((Fintype.card α : ℝ) ^ k * ((catalan (m + k) : ℝ) / (catalan m : ℝ)))) :=
    isBoundedUnder_le_mul_of_nonneg ((Eventually.of_forall fun m => probTree_nonneg _ _).frequently)
      hu_bdd (Eventually.of_forall fun _ => by positivity) hv_tendsto.isBoundedUnder_le
  rw [probLimSup_eq_limsup, probLimSup_eq_limsup]
  calc
    Filter.limsup (fun m => probTree m (leftQuot T L)) atTop
      ≤ Filter.limsup (fun m => probTree (m + k) L *
          ((Fintype.card α : ℝ) ^ k * ((catalan (m + k) : ℝ) / (catalan m : ℝ)))) atTop :=
        limsup_le_limsup (Eventually.of_forall hle) (isCoboundedUnder_probTree _) hprod_bdd
    _ = Filter.limsup (fun m => probTree (m + k) L) atTop *
          ((Fintype.card α : ℝ) ^ k * (4 : ℝ) ^ k) :=
        limsup_mul_of_tendsto_pos (fun m => probTree_nonneg _ _) hu_bdd
          (fun _ => by positivity) hv_tendsto
    _ = (Fintype.card α : ℝ) ^ k * (4 : ℝ) ^ k * Filter.limsup (fun m => probTree m L) atTop := by
        rw [limsup_comp_add (fun m => probTree m L) k, mul_comm]

/-- **Lemma 3.2(3) (sharp repair)** (`lem:embed:prob`, `main.tex:641`):
`ℙ̄_lim(L [T_k, ..., T_1]⁻¹) ≤ 2^k · |Σ|^(∑|T_i| + k) · 4^(∑|T_i| + k) · ℙ̄_lim(L)`. -/
theorem lem_embed_prob_three {α : Type*} [Fintype α] [Nonempty α]
    (L : Set (BinaryTree α)) (ts : List (BinaryTree α)) :
    probLimSup (iterQuot L ts) ≤
      (2 : ℝ) ^ ts.length *
        (Fintype.card α : ℝ) ^ ((ts.map BinaryTree.numNodes).sum + ts.length) *
        (4 : ℝ) ^ ((ts.map BinaryTree.numNodes).sum + ts.length) * probLimSup L := by
  induction ts with
  | nil => simp
  | cons T ts ih =>
    have h1 := probLimSup_union_le (rightQuot (iterQuot L ts) T) (leftQuot T (iterQuot L ts))
    have h2 := lem_embed_prob_two_right (iterQuot L ts) T
    have h3 := lem_embed_prob_two_left T (iterQuot L ts)
    have hsum_le : probLimSup (iterQuot L (T :: ts)) ≤
        2 * ((Fintype.card α : ℝ) ^ (T.numNodes + 1) * (4 : ℝ) ^ (T.numNodes + 1)) *
          probLimSup (iterQuot L ts) := by
      rw [iterQuot_cons]
      linarith
    have hcoef_nonneg :
        0 ≤ 2 * ((Fintype.card α : ℝ) ^ (T.numNodes + 1) * (4 : ℝ) ^ (T.numNodes + 1)) := by
      positivity
    refine hsum_le.trans ?_
    calc
      2 * ((Fintype.card α : ℝ) ^ (T.numNodes + 1) * (4 : ℝ) ^ (T.numNodes + 1)) *
          probLimSup (iterQuot L ts)
        ≤ 2 * ((Fintype.card α : ℝ) ^ (T.numNodes + 1) * (4 : ℝ) ^ (T.numNodes + 1)) *
            ((2 : ℝ) ^ ts.length *
              (Fintype.card α : ℝ) ^ ((ts.map BinaryTree.numNodes).sum + ts.length) *
              (4 : ℝ) ^ ((ts.map BinaryTree.numNodes).sum + ts.length) * probLimSup L) :=
          mul_le_mul_of_nonneg_left ih hcoef_nonneg
      _ = (2 : ℝ) ^ (T :: ts).length *
            (Fintype.card α : ℝ) ^ (((T :: ts).map BinaryTree.numNodes).sum + (T :: ts).length) *
            (4 : ℝ) ^ (((T :: ts).map BinaryTree.numNodes).sum + (T :: ts).length) *
            probLimSup L := by
          simp only [List.length_cons, List.map_cons, List.sum_cons]
          have hexp : T.numNodes + (ts.map BinaryTree.numNodes).sum + (ts.length + 1) =
              (T.numNodes + 1) + ((ts.map BinaryTree.numNodes).sum + ts.length) := by omega
          rw [hexp, pow_add, pow_add, pow_succ]
          ring

/-- Counterexample to the literal inequality in Lemma 3.2(2) (`main.tex:640`): for `Σ = Fin 2`
(`|Σ| = 2 > 1`), `T = nil`, and `L = {conc 0 S nil | S ∈ ℬ^Σ}`, we have `ℙ̄_lim(L) = 1/8` and
`ℙ̄_lim(L T⁻¹) = 1`, violating `ℙ̄_lim(L T⁻¹) ≤ |Σ|^|T| · 4^(|T| + 1) · ℙ̄_lim(L) = 1/2`. -/
theorem counterexample_lem_embed_prob_two :
    ∃ (L : Set (BinaryTree (Fin 2))) (T : BinaryTree (Fin 2)),
      (Fintype.card (Fin 2) : ℝ) ^ T.numNodes * (4 : ℝ) ^ (T.numNodes + 1) * probLimSup L <
        probLimSup (rightQuot L T) := by
  let L : Set (BinaryTree (Fin 2)) := { t | ∃ S : BinaryTree (Fin 2), t = conc 0 S .nil }
  refine ⟨L, .nil, ?_⟩
  have hquot : rightQuot L .nil = Set.univ := by
    ext S
    simp only [mem_rightQuot, Set.mem_univ, iff_true]
    exact ⟨0, S, rfl⟩
  rw [hquot, probLimSup_univ]
  have hL_prob : ∀ n : ℕ, n ≥ 1 →
      probTree n L = (1 / 2 : ℝ) * ((catalan (n - 1) : ℝ) / (catalan n : ℝ)) := by
    intro n hn
    classical
    rw [probTree_eq_card_div]
    have hcard : ((labelledTreesOfSize (Fin 2) n).filter (· ∈ L)).card =
        (labelledTreesOfSize (Fin 2) (n - 1)).card := by
      let f : BinaryTree (Fin 2) ↪ BinaryTree (Fin 2) :=
        ⟨fun S => BinaryTree.node 0 S .nil, fun S₁ S₂ h => by
          simp only [BinaryTree.node.injEq] at h; exact h.2.1⟩
      have hEq : (labelledTreesOfSize (Fin 2) n).filter (· ∈ L) =
          (labelledTreesOfSize (Fin 2) (n - 1)).map f := by
        ext t
        rw [Finset.mem_filter, mem_labelledTreesOfSize, Finset.mem_map]
        constructor
        · rintro ⟨hsz, S, rfl⟩
          simp only [conc_eq_node, BinaryTree.numNodes] at hsz
          exact ⟨S, mem_labelledTreesOfSize.mpr (by omega), rfl⟩
        · rintro ⟨S, hS, rfl⟩
          have hSsz := mem_labelledTreesOfSize.mp hS
          refine ⟨?_, ⟨S, rfl⟩⟩
          change (BinaryTree.node 0 S .nil).numNodes = n
          simp [BinaryTree.numNodes, hSsz]
          omega
      rw [hEq, Finset.card_map]
    rw [hcard, card_labelledTreesOfSize]
    push_cast
    have hpow : (2 : ℝ) ^ n = (2 : ℝ) ^ (n - 1) * 2 := by
      conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ]
    simp only [Fintype.card_fin, Nat.cast_ofNat]
    rw [hpow]
    have h2 : (2 : ℝ) ^ (n - 1) ≠ 0 := by positivity
    have hcn : (catalan n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (catalan_pos n).ne'
    field_simp [h2, hcn]
  have htend : HasAsymptoticDensity L (1 / 8 : ℝ) := by
    rw [hasAsymptoticDensity_iff]
    have hlim : Tendsto (fun n : ℕ => (1 / 2 : ℝ) * ((catalan (n - 1) : ℝ) / (catalan n : ℝ)))
        atTop (nhds ((1 / 2 : ℝ) * (1 / 4 : ℝ) ^ 1)) :=
      (tendsto_catalan_sub_div 1).const_mul _
    norm_num at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact (hL_prob n hn).symm
  have hlimsup : probLimSup L = 1 / 8 := hasAsymptoticDensity_eq_probLimSup htend
  rw [hlimsup]
  norm_num

/-- Counterexample to the literal inequality in Lemma 3.2(3) (`main.tex:641`): for `Σ = Fin 3`
(`|Σ| = 3 > 1`), `ts = [nil]`, and `L = {conc 0 S nil | S ∈ ℬ^Σ}`, we have `ℙ̄_lim(L) = 1/12` and
`ℙ̄_lim(L [nil]⁻¹) = 1`, violating `2^1 · 3^0 · 4^1 · (1/12) = 2/3 < 1`. -/
theorem counterexample_lem_embed_prob_three :
    ∃ (L : Set (BinaryTree (Fin 3))) (ts : List (BinaryTree (Fin 3))),
      (2 : ℝ) ^ ts.length *
        (Fintype.card (Fin 3) : ℝ) ^ (ts.map BinaryTree.numNodes).sum *
        (4 : ℝ) ^ ((ts.map BinaryTree.numNodes).sum + ts.length) * probLimSup L <
        probLimSup (iterQuot L ts) := by
  let L : Set (BinaryTree (Fin 3)) := { t | ∃ S : BinaryTree (Fin 3), t = conc 0 S .nil }
  refine ⟨L, [.nil], ?_⟩
  have hquot : iterQuot L [.nil] = Set.univ := by
    ext S
    simp only [iterQuot_cons, iterQuot_nil, Set.mem_union, mem_rightQuot, mem_leftQuot,
      Set.mem_univ, iff_true]
    exact Or.inl ⟨0, S, rfl⟩
  rw [hquot, probLimSup_univ]
  have hL_prob : ∀ n : ℕ, n ≥ 1 →
      probTree n L = (1 / 3 : ℝ) * ((catalan (n - 1) : ℝ) / (catalan n : ℝ)) := by
    intro n hn
    classical
    rw [probTree_eq_card_div]
    have hcard : ((labelledTreesOfSize (Fin 3) n).filter (· ∈ L)).card =
        (labelledTreesOfSize (Fin 3) (n - 1)).card := by
      let f : BinaryTree (Fin 3) ↪ BinaryTree (Fin 3) :=
        ⟨fun S => BinaryTree.node 0 S .nil, fun S₁ S₂ h => by
          simp only [BinaryTree.node.injEq] at h; exact h.2.1⟩
      have hEq : (labelledTreesOfSize (Fin 3) n).filter (· ∈ L) =
          (labelledTreesOfSize (Fin 3) (n - 1)).map f := by
        ext t
        rw [Finset.mem_filter, mem_labelledTreesOfSize, Finset.mem_map]
        constructor
        · rintro ⟨hsz, S, rfl⟩
          simp only [conc_eq_node, BinaryTree.numNodes] at hsz
          exact ⟨S, mem_labelledTreesOfSize.mpr (by omega), rfl⟩
        · rintro ⟨S, hS, rfl⟩
          have hSsz := mem_labelledTreesOfSize.mp hS
          refine ⟨?_, ⟨S, rfl⟩⟩
          change (BinaryTree.node 0 S .nil).numNodes = n
          simp [BinaryTree.numNodes, hSsz]
          omega
      rw [hEq, Finset.card_map]
    rw [hcard, card_labelledTreesOfSize]
    push_cast
    have hpow : (3 : ℝ) ^ n = (3 : ℝ) ^ (n - 1) * 3 := by
      conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ]
    simp only [Fintype.card_fin, Nat.cast_ofNat]
    rw [hpow]
    have h3 : (3 : ℝ) ^ (n - 1) ≠ 0 := by positivity
    have hcn : (catalan n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (catalan_pos n).ne'
    field_simp [h3, hcn]
  have htend : HasAsymptoticDensity L (1 / 12 : ℝ) := by
    rw [hasAsymptoticDensity_iff]
    have hlim : Tendsto (fun n : ℕ => (1 / 3 : ℝ) * ((catalan (n - 1) : ℝ) / (catalan n : ℝ)))
        atTop (nhds ((1 / 3 : ℝ) * (1 / 4 : ℝ) ^ 1)) :=
      (tendsto_catalan_sub_div 1).const_mul _
    norm_num at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact (hL_prob n hn).symm
  have hlimsup : probLimSup L = 1 / 12 := hasAsymptoticDensity_eq_probLimSup htend
  rw [hlimsup]
  norm_num

/-! ### Lemma 3.3 (`lem:reachable`): Small Witness Trees for Reachable States -/

/-- Runs whose internal node states all lie in a restricted finite set `S ⊆ Q`. -/
private inductive HasRunIn {α Q : Type*} (A : TreeAutomaton α Q) (S : Finset Q) :
    BinaryTree α → Option Q → Prop
  | nil : HasRunIn A S .nil none
  | node {a l r ql qr q} :
      q ∈ S → HasRunIn A S l ql → HasRunIn A S r qr → A.trans ql qr a q →
      HasRunIn A S (.node a l r) (some q)

private theorem hasRunIn_to_hasRun {α Q : Type*} {A : TreeAutomaton α Q} {S : Finset Q}
    {t : BinaryTree α} {q : Option Q} (h : HasRunIn A S t q) : A.HasRun t q := by
  induction h with
  | nil => exact TreeAutomaton.HasRun.nil
  | node _ _ _ htr ihl ihr => exact TreeAutomaton.HasRun.node ihl ihr htr

private theorem hasRun_to_hasRunIn_univ {α Q : Type*} [Fintype Q] {A : TreeAutomaton α Q}
    {t : BinaryTree α} {q : Option Q} (h : A.HasRun t q) : HasRunIn A Finset.univ t q := by
  induction h with
  | nil => exact HasRunIn.nil
  | node _ _ htr ihl ihr => exact HasRunIn.node (Finset.mem_univ _) ihl ihr htr

private theorem hasRunIn_erase_of_no_small_hit {α Q : Type*} [DecidableEq Q]
    {A : TreeAutomaton α Q} {S : Finset Q} {q : Q} {t : BinaryTree α} {r : Option Q}
    (h : HasRunIn A S t r)
    (hno : ∀ t' : BinaryTree α, t'.numNodes ≤ t.numNodes → ¬ HasRunIn A S t' (some q)) :
    HasRunIn A (S.erase q) t r := by
  induction h with
  | nil => exact HasRunIn.nil
  | @node a l r ql qr q' hq' hl hr htr ihl ihr =>
    have hne : q' ≠ q := by
      rintro rfl
      exact hno (.node a l r) le_rfl (HasRunIn.node hq' hl hr htr)
    refine HasRunIn.node (Finset.mem_erase.mpr ⟨hne, hq'⟩) ?_ ?_ htr
    · exact ihl fun t' ht' => hno t' (by simp only [BinaryTree.numNodes]; omega)
    · exact ihr fun t' ht' => hno t' (by simp only [BinaryTree.numNodes]; omega)

private theorem exists_hasRunIn_height_le_card {α Q : Type*}
    (A : TreeAutomaton α Q) :
    ∀ (k : ℕ) (S : Finset Q), S.card = k →
      ∀ (q : Q), (∃ t : BinaryTree α, HasRunIn A S t (some q)) →
      ∃ t : BinaryTree α, t.height ≤ k ∧ HasRunIn A S t (some q) := by
  intro k
  induction k with
  | zero =>
    intro S hcard q ⟨t, ht⟩
    cases ht with
    | node hqS _ _ _ =>
      have : S = ∅ := Finset.card_eq_zero.mp hcard
      subst this
      simp at hqS
  | succ k ih =>
    intro S hcard q hex
    classical
    let P : ℕ → Prop := fun m => ∃ t : BinaryTree α, t.numNodes = m ∧ HasRunIn A S t (some q)
    have hP : ∃ m, P m := by
      obtain ⟨t, ht⟩ := hex
      exact ⟨t.numNodes, t, rfl, ht⟩
    let m₀ := Nat.find hP
    obtain ⟨t₀, ht₀_sz, ht₀_run⟩ := Nat.find_spec hP
    have hmin : ∀ t' : BinaryTree α, t'.numNodes < t₀.numNodes → ¬ HasRunIn A S t' (some q) := by
      intro t' hlt hrun
      exact Nat.find_min hP (ht₀_sz ▸ hlt) ⟨t', rfl, hrun⟩
    cases ht₀_run with
    | @node a l r ql qr _ hqS hl hr htr =>
      have hcard_erase : (S.erase q).card = k := by
        rw [Finset.card_erase_of_mem hqS, hcard]
        omega
      have hl' : HasRunIn A (S.erase q) l ql :=
        hasRunIn_erase_of_no_small_hit hl fun t' ht' =>
          hmin t' (by simp only [BinaryTree.numNodes]; omega)
      have hr' : HasRunIn A (S.erase q) r qr :=
        hasRunIn_erase_of_no_small_hit hr fun t' ht' =>
          hmin t' (by simp only [BinaryTree.numNodes]; omega)
      have hsub_l : ∃ l₁ : BinaryTree α, l₁.height ≤ k ∧ HasRunIn A (S.erase q) l₁ ql := by
        cases ql with
        | none =>
          cases hl'
          exact ⟨.nil, Nat.zero_le k, HasRunIn.nil⟩
        | some q₁ => exact ih (S.erase q) hcard_erase q₁ ⟨l, hl'⟩
      have hsub_r : ∃ r₁ : BinaryTree α, r₁.height ≤ k ∧ HasRunIn A (S.erase q) r₁ qr := by
        cases qr with
        | none =>
          cases hr'
          exact ⟨.nil, Nat.zero_le k, HasRunIn.nil⟩
        | some q₂ => exact ih (S.erase q) hcard_erase q₂ ⟨r, hr'⟩
      obtain ⟨l₁, hl₁_h, hl₁_run⟩ := hsub_l
      obtain ⟨r₁, hr₁_h, hr₁_run⟩ := hsub_r
      have hmono : ∀ {t : BinaryTree α} {u : Option Q},
          HasRunIn A (S.erase q) t u → HasRunIn A S t u := by
        intro t u h
        induction h with
        | nil => exact HasRunIn.nil
        | node hmem _ _ htr' ih1 ih2 =>
          exact HasRunIn.node (Finset.erase_subset q S hmem) ih1 ih2 htr'
      refine ⟨.node a l₁ r₁, ?_, HasRunIn.node hqS (hmono hl₁_run) (hmono hr₁_run) htr⟩
      simp only [BinaryTree.height]
      omega

/-- **Lemma 3.3** (`lem:reachable`, `main.tex:679-684`): every reachable state `q ∈ Q` of a finite
tree automaton `A` is reached by a tree `T` with `|T| ≤ 2^|Q| - 1`. -/
theorem lem_reachable {α Q : Type*} [Fintype Q] (A : TreeAutomaton α Q) {q : Q}
    (hq : A.IsReachable q) :
    ∃ T : BinaryTree α, T.numNodes ≤ 2 ^ Fintype.card Q - 1 ∧ A.HasRun T (some q) := by
  obtain ⟨t, ht⟩ := (A.isReachable_iff q).mp hq
  obtain ⟨T, hT_h, hT_run⟩ :=
    exists_hasRunIn_height_le_card A (Fintype.card Q) Finset.univ Finset.card_univ q
      ⟨t, hasRun_to_hasRunIn_univ ht⟩
  refine ⟨T, ?_, hasRunIn_to_hasRun hT_run⟩
  have h1 := numNodes_le_two_pow_height_sub_one T
  have h2 : 2 ^ T.height ≤ 2 ^ Fintype.card Q := Nat.pow_le_pow_right (by omega) hT_h
  omega

/-! ### Lemma 3.4 (`lem:bound`) and Theorem 3.5 (`thm:koga:trees`) -/

/-- One-step upward transition along a run using a reachable sibling state. -/
private def ReachableStep {α Q : Type*} (A : TreeAutomaton α Q) (q₁ q₂ : Option Q) : Prop :=
  ∃ (sib : Option Q) (a : α) (r : Q),
    q₂ = some r ∧
    (sib = none ∨ ∃ qs, sib = some qs ∧ A.IsReachable qs) ∧
    (A.trans q₁ sib a r ∨ A.trans sib q₁ a r)

/-- A finite path of `ReachableStep` edges recorded as a list of intermediate states. -/
private inductive ReachPath {α Q : Type*} (A : TreeAutomaton α Q) :
    Option Q → Option Q → List (Option Q) → Prop
  | refl (q : Option Q) : ReachPath A q q [q]
  | cons {q₁ q₂ q₃ : Option Q} {p : List (Option Q)} :
      ReachableStep A q₁ q₂ → ReachPath A q₂ q₃ p → ReachPath A q₁ q₃ (q₁ :: p)

private theorem reachPath_of_isSubtree {α Q : Type*} {A : TreeAutomaton α Q}
    {S T : BinaryTree α} {qT : Option Q} (hrun : A.HasRun T qT) (hsub : IsSubtree S T) :
    ∃ (qS : Option Q) (p : List (Option Q)), A.HasRun S qS ∧ ReachPath A qS qT p := by
  induction hsub generalizing qT with
  | refl => exact ⟨qT, [qT], hrun, ReachPath.refl qT⟩
  | @left a l r _ ih =>
    cases hrun with
    | @node _ _ _ ql qr q hl hr htr =>
      obtain ⟨qS, p, hS, hp⟩ := ih hl
      have hsib : qr = none ∨ ∃ qs, qr = some qs ∧ A.IsReachable qs := by
        cases qr with
        | none => exact Or.inl rfl
        | some qs => exact Or.inr ⟨qs, rfl, (A.isReachable_iff qs).mpr ⟨r, hr⟩⟩
      have hstep : ReachableStep A ql (some q) := ⟨qr, a, q, rfl, hsib, Or.inl htr⟩
      have happend : ∀ {u v w : Option Q} {p₁ : List (Option Q)},
          ReachPath A u v p₁ → ReachableStep A v w → ∃ p₂, ReachPath A u w p₂ := by
        intro u v w p₁ hp₁ hvw
        induction hp₁ with
        | refl => exact ⟨_, ReachPath.cons hvw (ReachPath.refl w)⟩
        | cons h1 _ ihp =>
          obtain ⟨p₂, hp₂⟩ := ihp hvw
          exact ⟨_, ReachPath.cons h1 hp₂⟩
      obtain ⟨p₂, hp₂⟩ := happend hp hstep
      exact ⟨qS, p₂, hS, hp₂⟩
  | @right a l r _ ih =>
    cases hrun with
    | @node _ _ _ ql qr q hl hr htr =>
      obtain ⟨qS, p, hS, hp⟩ := ih hr
      have hsib : ql = none ∨ ∃ qs, ql = some qs ∧ A.IsReachable qs := by
        cases ql with
        | none => exact Or.inl rfl
        | some qs => exact Or.inr ⟨qs, rfl, (A.isReachable_iff qs).mpr ⟨l, hl⟩⟩
      have hstep : ReachableStep A qr (some q) := ⟨ql, a, q, rfl, hsib, Or.inr htr⟩
      have happend : ∀ {u v w : Option Q} {p₁ : List (Option Q)},
          ReachPath A u v p₁ → ReachableStep A v w → ∃ p₂, ReachPath A u w p₂ := by
        intro u v w p₁ hp₁ hvw
        induction hp₁ with
        | refl => exact ⟨_, ReachPath.cons hvw (ReachPath.refl w)⟩
        | cons h1 _ ihp =>
          obtain ⟨p₂, hp₂⟩ := ihp hvw
          exact ⟨_, ReachPath.cons h1 hp₂⟩
      obtain ⟨p₂, hp₂⟩ := happend hp hstep
      exact ⟨qS, p₂, hS, hp₂⟩

private theorem reachPath_shorten_nodup {α Q : Type*} {A : TreeAutomaton α Q}
    {q₁ q₂ : Option Q} {p : List (Option Q)} (hp : ReachPath A q₁ q₂ p) :
    ∃ p' : List (Option Q), ReachPath A q₁ q₂ p' ∧ p'.Nodup := by
  classical
  have hmin : ∀ n, ∀ (p : List (Option Q)), p.length = n → ReachPath A q₁ q₂ p →
      ∃ p' : List (Option Q), ReachPath A q₁ q₂ p' ∧ p'.Nodup := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro p hlen hp
      by_cases hnd : p.Nodup
      · exact ⟨p, hp, hnd⟩
      · have hcut : ∀ {u v : Option Q} {l : List (Option Q)},
            ReachPath A u v l → ¬ l.Nodup →
            ∃ l' : List (Option Q), ReachPath A u v l' ∧ l'.length < l.length := by
          intro u v l hl
          induction hl with
          | refl q =>
            intro h
            exact absurd (List.nodup_singleton q) h
          | @cons u w v t hstep hrest ihrest =>
            intro hnot
            rw [List.nodup_cons] at hnot
            by_cases hu : u ∈ t
            · have hdrop : ∀ {x y : Option Q} {m : List (Option Q)},
                  ReachPath A x y m → u ∈ m →
                  ∃ m' : List (Option Q), ReachPath A u y m' ∧ m'.length ≤ m.length := by
                intro x y m hm hmem
                induction hm with
                | refl z =>
                  simp only [List.mem_singleton] at hmem
                  subst hmem
                  exact ⟨[u], ReachPath.refl u, le_rfl⟩
                | @cons x' w' y' t' hst' hr' ihr' =>
                  simp only [List.mem_cons] at hmem
                  rcases hmem with rfl | hmem'
                  · exact ⟨u :: t', ReachPath.cons hst' hr', le_rfl⟩
                  · obtain ⟨m', hm', hmlen⟩ := ihr' hmem'
                    exact ⟨m', hm', by simp only [List.length_cons]; omega⟩
              obtain ⟨m', hm', hmlen⟩ := hdrop hrest hu
              exact ⟨m', hm', by simp only [List.length_cons]; omega⟩
            · have htnot : ¬ t.Nodup := fun ht => hnot ⟨hu, ht⟩
              obtain ⟨t', ht', htlen⟩ := ihrest htnot
              exact ⟨u :: t', ReachPath.cons hstep ht', by simp only [List.length_cons]; omega⟩
        obtain ⟨p', hp', hlt⟩ := hcut hp hnd
        exact ih p'.length (hlen ▸ hlt) p' rfl hp'
  exact hmin p.length p rfl hp

private theorem reachPath_nodup_length_le {α Q : Type*} [Fintype Q] {A : TreeAutomaton α Q}
    {q₁ q₂ : Option Q} {p : List (Option Q)} (_hp : ReachPath A q₁ q₂ p) (hnd : p.Nodup) :
    p.length ≤ Fintype.card Q + 1 := by
  classical
  have h1 : p.length = p.toFinset.card := (List.toFinset_card_of_nodup hnd).symm
  have h2 : p.toFinset.card ≤ Fintype.card (Option Q) := Finset.card_le_univ _
  rw [Fintype.card_option] at h2
  omega

private theorem iterQuot_of_reachPath {α Q : Type*} [Fintype Q] (A : TreeAutomaton α Q)
    {S : BinaryTree α} {qS qEnd : Option Q} {qA : Q} {p : List (Option Q)}
    (hS : A.HasRun S qS) (hqA : qA ∈ A.accept) (hp : ReachPath A qS qEnd p)
    (hEnd : qEnd = some qA) :
    ∃ ts : List (BinaryTree α),
      ts.length + 1 = p.length ∧
      (∀ U ∈ ts, U.numNodes < 2 ^ Fintype.card Q) ∧
      S ∈ iterQuot A.language ts := by
  induction hp generalizing S with
  | refl =>
    subst hEnd
    exact ⟨[], rfl, by simp, by rw [iterQuot_nil, TreeAutomaton.mem_language]; exact ⟨qA, hqA, hS⟩⟩
  | @cons q₁ q₂ q₃ rest hstep hrest ih =>
    obtain ⟨sib, a, r, rfl, hsib, htr⟩ := hstep
    have hU : ∃ U : BinaryTree α, U.numNodes < 2 ^ Fintype.card Q ∧ A.HasRun U sib := by
      rcases hsib with rfl | ⟨qs, rfl, hreach⟩
      · exact ⟨.nil, Nat.one_le_two_pow, TreeAutomaton.HasRun.nil⟩
      · obtain ⟨U, hUsz, hUrun⟩ := lem_reachable A hreach
        have hpos : 1 ≤ 2 ^ Fintype.card Q := Nat.one_le_two_pow
        exact ⟨U, by omega, hUrun⟩
    obtain ⟨U, hUsz, hUrun⟩ := hU
    rcases htr with htrL | htrR
    · have hrun' : A.HasRun (conc a S U) (some r) := TreeAutomaton.HasRun.node hS hUrun htrL
      obtain ⟨ts, hts_len, hts_sz, hts_mem⟩ := ih hrun' hEnd
      refine ⟨U :: ts, by simp [hts_len], ?_, ?_⟩
      · intro V hV
        simp only [List.mem_cons] at hV
        rcases hV with rfl | hV'
        · exact hUsz
        · exact hts_sz V hV'
      · rw [iterQuot_cons]
        exact Or.inl (mem_rightQuot.mpr ⟨a, hts_mem⟩)
    · have hrun' : A.HasRun (conc a U S) (some r) := TreeAutomaton.HasRun.node hUrun hS htrR
      obtain ⟨ts, hts_len, hts_sz, hts_mem⟩ := ih hrun' hEnd
      refine ⟨U :: ts, by simp [hts_len], ?_, ?_⟩
      · intro V hV
        simp only [List.mem_cons] at hV
        rcases hV with rfl | hV'
        · exact hUsz
        · exact hts_sz V hV'
      · rw [iterQuot_cons]
        exact Or.inr (mem_leftQuot.mpr ⟨a, hts_mem⟩)

/-- **Lemma 3.4** (`lem:bound`, `main.tex:723-730`): for every regular tree language `L ⊆ ℬ^Σ`,
there exists `n ∈ ℕ` such that whenever `S ⪯ T ∈ L`, there are `k ≤ n` trees
`T_1, ..., T_k ∈ ℬ_{< 2^n}^Σ` with `S ∈ L [T_k, ..., T_1]⁻¹`. -/
theorem lem_bound {α : Type*} {L : Set (BinaryTree α)} (hL : IsRegularTreeLang L) :
    ∃ n : ℕ, ∀ (S T : BinaryTree α), T ∈ L → IsSubtree S T →
      ∃ ts : List (BinaryTree α),
        ts.length ≤ n ∧ (∀ U ∈ ts, U.numNodes < 2 ^ n) ∧ S ∈ iterQuot L ts := by
  classical
  obtain ⟨Q, hfin, A, rfl⟩ := isRegularTreeLang_iff.mp hL
  let _ : Fintype Q := Fintype.ofFinite Q
  refine ⟨Fintype.card Q, fun S T hT hsub => ?_⟩
  obtain ⟨qA, hqA, hrun⟩ := (A.mem_language).mp hT
  obtain ⟨qS, p, hSrun, hp⟩ := reachPath_of_isSubtree hrun hsub
  obtain ⟨p', hp', hnd⟩ := reachPath_shorten_nodup hp
  have hplen := reachPath_nodup_length_le hp' hnd
  obtain ⟨ts, hts_len, hts_sz, hts_mem⟩ := iterQuot_of_reachPath A hSrun hqA hp' rfl
  exact ⟨ts, by omega, hts_sz, hts_mem⟩

/-- **Theorem 3.5** (`thm:koga:trees`, `main.tex:757-764`): if `L ⊆ ℬ^Σ` is a regular tree
language with `ℙ_lim(L) = 0`, then `L` has a forbidden subtree `S ∈ ℬ^Σ`. -/
theorem thm_koga_trees {α : Type*} [Fintype α] [Nonempty α]
    {L : Set (BinaryTree α)} (hL : IsRegularTreeLang L) (hsparse : IsSparseTreeLang L) :
    ∃ S : BinaryTree α, { T : BinaryTree α | IsSubtree S T } ∩ L = ∅ := by
  classical
  by_contra hno
  push Not at hno
  obtain ⟨n, hbound⟩ := lem_bound hL
  let small := labelledTreesOfSizeLt α (2 ^ n)
  let I := Σ k : Fin (n + 1), Fin k.1 → small
  have hcover : (Set.univ : Set (BinaryTree α)) ⊆
      ⋃ i ∈ (Finset.univ : Finset I), iterQuot L (List.ofFn fun j : Fin i.1.1 => (i.2 j).1) := by
    intro S _
    obtain ⟨T, hsub, hTL⟩ := hno S
    obtain ⟨ts, hts_len, hts_sz, hts_mem⟩ := hbound S T hTL hsub
    refine Set.mem_iUnion₂.mpr ⟨⟨⟨ts.length, Nat.lt_succ_of_le hts_len⟩,
      fun j => ⟨ts.get j, mem_labelledTreesOfSizeLt.mpr (hts_sz _ (List.get_mem ts j))⟩⟩,
      Finset.mem_univ _, ?_⟩
    simpa [List.ofFn_get] using hts_mem
  have hlim0 : probLimSup L = 0 := (probLimSup_eq_zero_iff_isSparse L).mpr hsparse
  have h1 : (1 : ℝ) ≤ ∑ i ∈ (Finset.univ : Finset I),
      probLimSup (iterQuot L (List.ofFn fun j : Fin i.1.1 => (i.2 j).1)) := by
    calc
      (1 : ℝ) = probLimSup (Set.univ : Set (BinaryTree α)) := probLimSup_univ.symm
      _ ≤ probLimSup (⋃ i ∈ (Finset.univ : Finset I),
            iterQuot L (List.ofFn fun j : Fin i.1.1 => (i.2 j).1)) := probLimSup_mono hcover
      _ ≤ ∑ i ∈ (Finset.univ : Finset I),
            probLimSup (iterQuot L (List.ofFn fun j : Fin i.1.1 => (i.2 j).1)) :=
          probLimSup_biUnion_le _ _
  have hzero : ∀ i : I,
      probLimSup (iterQuot L (List.ofFn fun j : Fin i.1.1 => (i.2 j).1)) ≤ 0 := by
    intro i
    have hle := lem_embed_prob_three L (List.ofFn fun j : Fin i.1.1 => (i.2 j).1)
    rw [hlim0, mul_zero] at hle
    exact hle
  have hsum0 : ∑ i ∈ (Finset.univ : Finset I),
      probLimSup (iterQuot L (List.ofFn fun j : Fin i.1.1 => (i.2 j).1)) ≤ 0 :=
    Finset.sum_nonpos fun i _ => hzero i
  linarith

/-! ### Theorem 3.7 (`thm:tree:condition`) and Remark 3.8 (Duality) -/

private theorem eval_mem_sink_of_isSubtree {α Q : Type*} {A : DetTreeAutomaton α Q}
    {V : Set Q} (hV : A.IsSink V) {S T : BinaryTree α} {q : Q}
    (hS : A.eval S = some q) (hq : q ∈ V) (hsub : IsSubtree S T) :
    ∃ r ∈ V, A.eval T = some r := by
  induction hsub with
  | refl => exact ⟨q, hq, hS⟩
  | @left a l r _ ih =>
    obtain ⟨rl, hrlV, hrl⟩ := ih
    refine ⟨A.delta (some rl) (A.eval r) a, ?_, by simp [hrl]⟩
    exact ((A.isSink_iff V).mp hV rl hrlV (A.eval r) a).2
  | @right a l r _ ih =>
    obtain ⟨rr, hrrV, hrr⟩ := ih
    refine ⟨A.delta (A.eval l) (some rr) a, ?_, by simp [hrr]⟩
    exact ((A.isSink_iff V).mp hV rr hrrV (A.eval l) a).1

/-- **Theorem 3.7 (repaired)** (`thm:tree:condition`, `main.tex:810-823`):
for a reduced complete deterministic finite tree automaton `A` recognizing `L`, the following are
equivalent:
1. `ℙ_lim(L) = 0` (`IsSparseTreeLang A.language`),
2. there exists a forbidden subtree `S ∈ ℬ^Σ` (`{T | S ⪯ T} ⊆ Lᶜ`),
3. `A` has a nonempty sink `V ⊆ Q` disjoint from `A.accept`.

See `counterexample_tree_condition_empty_sink`, `counterexample_tree_condition_nondet`, and
`counterexample_tree_condition_incomplete` for why nonemptiness of `V`, determinism, and
completeness are necessary. -/
theorem thm_tree_condition {α Q : Type*} [Fintype α] [Nonempty α] [Finite Q]
    (A : DetTreeAutomaton α Q) (hred : A.IsReduced) :
    List.TFAE [
      IsSparseTreeLang A.language,
      ∃ S : BinaryTree α, { T : BinaryTree α | IsSubtree S T } ⊆ A.languageᶜ,
      ∃ V : Set Q, V.Nonempty ∧ A.IsSink V ∧ Disjoint V A.accept
    ] := by
  tfae_have 1 → 2 := by
    intro hsparse
    have hreg : IsRegularTreeLang A.language := DetTreeAutomaton.isRegularTreeLang_of_det A
    obtain ⟨S, hS⟩ := thm_koga_trees hreg hsparse
    refine ⟨S, fun T hsub hTL => ?_⟩
    have : T ∈ { T | IsSubtree S T } ∩ A.language := ⟨hsub, hTL⟩
    rw [hS] at this
    exact this
  tfae_have 2 → 3 := by
    classical
    rintro ⟨S, hS⟩
    obtain ⟨a₀⟩ := ‹Nonempty α›
    let S' : BinaryTree α := if S = .nil then conc a₀ .nil .nil else S
    have hS'_ne : S' ≠ .nil := by
      dsimp only [S']
      split_ifs with hnil
      · simp [conc_eq_node]
      · exact hnil
    have hS'_forb : ∀ T : BinaryTree α, IsSubtree S' T → T ∉ A.language := by
      intro T hsub
      have hSS' : IsSubtree S S' := by
        dsimp only [S']
        split_ifs with hnil
        · subst hnil; exact nil_isSubtree _
        · exact IsSubtree.refl S
      exact hS (isSubtree_trans hSS' hsub)
    obtain ⟨q₀, hq₀⟩ : ∃ q₀ : Q, A.eval S' = some q₀ := by
      cases h : A.eval S' with
      | none => exact absurd ((A.eval_eq_none_iff).mp h) hS'_ne
      | some q₀ => exact ⟨q₀, rfl⟩
    let V : Set Q := { q | ∃ T : BinaryTree α, IsSubtree S' T ∧ A.eval T = some q }
    refine ⟨V, ⟨q₀, S', IsSubtree.refl S', hq₀⟩, ?_, ?_⟩
    · rw [A.isSink_iff]
      rintro q ⟨T, hsubT, hTev⟩ q' a
      have hT' : ∃ T' : BinaryTree α, A.eval T' = q' := by
        cases q' with
        | none => exact ⟨.nil, A.eval_nil⟩
        | some r => exact (A.isReduced_iff.mp hred) r
      obtain ⟨T', hT'ev⟩ := hT'
      constructor
      · exact ⟨.node a T' T, IsSubtree.right hsubT, by simp [hT'ev, hTev]⟩
      · exact ⟨.node a T T', IsSubtree.left hsubT, by simp [hT'ev, hTev]⟩
    · rw [Set.disjoint_left]
      rintro q ⟨T, hsubT, hTev⟩ hqacc
      exact hS'_forb T hsubT ((A.mem_language_iff).mpr ⟨q, hqacc, hTev⟩)
  tfae_have 3 → 2 := by
    rintro ⟨V, ⟨q₀, hq₀V⟩, hVsink, hdisj⟩
    obtain ⟨S, hSev⟩ := A.isReduced_iff.mp hred q₀
    refine ⟨S, fun T hsub hTL => ?_⟩
    obtain ⟨r, hrV, hrev⟩ := eval_mem_sink_of_isSubtree hVsink hSev hq₀V hsub
    obtain ⟨q, hqacc, hqev⟩ := A.mem_language_iff.mp hTL
    rw [hrev, Option.some.injEq] at hqev
    subst hqev
    exact Set.disjoint_left.mp hdisj hrV hqacc
  tfae_have 2 → 1 := by
    classical
    rintro ⟨S, hS⟩
    obtain ⟨a₀⟩ := ‹Nonempty α›
    let S' : BinaryTree α := if S = .nil then conc a₀ .nil .nil else S
    have hS'_ne : S' ≠ .nil := by
      dsimp only [S']
      split_ifs with hnil
      · simp [conc_eq_node]
      · exact hnil
    have hsub_compl : A.language ⊆ { T : BinaryTree α | IsSubtree S' T }ᶜ := by
      intro T hTL hsub
      have hSS' : IsSubtree S S' := by
        dsimp only [S']
        split_ifs with hnil
        · subst hnil; exact nil_isSubtree _
        · exact IsSubtree.refl S
      exact hS (isSubtree_trans hSS' hsub) hTL
    have hmonkey : IsSparseTreeLang { T : BinaryTree α | IsSubtree S' T }ᶜ :=
      (hasAsymptoticDensity_one_iff_compl_sparse _).mp (thm_monkey_trees hS'_ne)
    rw [← probLimSup_eq_zero_iff_isSparse]
    refine le_antisymm ?_ (probLimSup_nonneg _)
    calc
      probLimSup A.language ≤ probLimSup { T : BinaryTree α | IsSubtree S' T }ᶜ :=
        probLimSup_mono hsub_compl
      _ = 0 := (probLimSup_eq_zero_iff_isSparse _).mpr hmonkey
  tfae_finish

/-- **Remark 3.8** (`main.tex:851-858`, duality): for a reduced complete deterministic finite
tree automaton `A`, asymptotic density `1` is equivalent to having a universal subtree `S`
(every tree containing `S` is accepted) and to having a nonempty accepting sink `V ⊆ A.accept`. -/
theorem remark_tree_density_one {α Q : Type*} [Fintype α] [Nonempty α] [Finite Q]
    (A : DetTreeAutomaton α Q) (hred : A.IsReduced) :
    List.TFAE [
      HasAsymptoticDensity A.language 1,
      ∃ S : BinaryTree α, { T : BinaryTree α | IsSubtree S T } ⊆ A.language,
      ∃ V : Set Q, V.Nonempty ∧ A.IsSink V ∧ V ⊆ A.accept
    ] := by
  have hcompl_red : A.compl.IsReduced := (A.isReduced_compl_iff).mpr hred
  have hcompl_tfae := thm_tree_condition A.compl hcompl_red
  have hprob_eq : ∀ n : ℕ, n ≥ 1 → probTree n A.compl.language = probTree n A.languageᶜ := by
    intro n hn
    classical
    rw [probTree_eq_card_div, probTree_eq_card_div]
    have hfilt : (labelledTreesOfSize α n).filter (· ∈ A.compl.language) =
        (labelledTreesOfSize α n).filter (· ∈ A.languageᶜ) := by
      refine Finset.filter_congr fun t ht => ?_
      have hne : t ≠ .nil := numNodes_pos_iff.mp (by rw [mem_labelledTreesOfSize.mp ht]; omega)
      simp [DetTreeAutomaton.language_compl, hne]
    rw [hfilt]
  have hsparse_iff : IsSparseTreeLang A.compl.language ↔ HasAsymptoticDensity A.language 1 := by
    rw [hasAsymptoticDensity_one_iff_compl_sparse, isSparseTreeLang_iff, isSparseTreeLang_iff,
      hasAsymptoticDensity_iff, hasAsymptoticDensity_iff]
    exact tendsto_congr' (by filter_upwards [eventually_ge_atTop 1] with n hn; exact hprob_eq n hn)
  have hsink_iff :
      (∃ V : Set Q, V.Nonempty ∧ A.compl.IsSink V ∧ Disjoint V A.compl.accept) ↔
        (∃ V : Set Q, V.Nonempty ∧ A.IsSink V ∧ V ⊆ A.accept) := by
    refine exists_congr fun V => and_congr_right fun _ => ?_
    have hs : A.compl.IsSink V ↔ A.IsSink V := by
      simp [DetTreeAutomaton.isSink_iff]
    have hd : Disjoint V A.compl.accept ↔ V ⊆ A.accept := by
      simp [Set.disjoint_compl_right_iff_subset]
    rw [hs, hd]
  tfae_have 1 ↔ 3 := by
    rw [← hsparse_iff, ← hsink_iff]
    exact hcompl_tfae.out 1 3
  tfae_have 3 → 2 := by
    rintro ⟨V, ⟨q₀, hq₀V⟩, hVsink, hVacc⟩
    obtain ⟨S, hSev⟩ := A.isReduced_iff.mp hred q₀
    refine ⟨S, fun T hsub => ?_⟩
    obtain ⟨r, hrV, hrev⟩ := eval_mem_sink_of_isSubtree hVsink hSev hq₀V hsub
    exact (A.mem_language_iff).mpr ⟨r, hVacc hrV, hrev⟩
  tfae_have 2 → 1 := by
    classical
    rintro ⟨S, hS⟩
    obtain ⟨a₀⟩ := ‹Nonempty α›
    let S' : BinaryTree α := if S = .nil then conc a₀ .nil .nil else S
    have hS'_ne : S' ≠ .nil := by
      dsimp only [S']
      split_ifs with hnil
      · simp [conc_eq_node]
      · exact hnil
    have hS'_sub : { T : BinaryTree α | IsSubtree S' T } ⊆ A.language := by
      intro T hsub
      have hSS' : IsSubtree S S' := by
        dsimp only [S']
        split_ifs with hnil
        · subst hnil; exact nil_isSubtree _
        · exact IsSubtree.refl S
      exact hS (isSubtree_trans hSS' hsub)
    rw [hasAsymptoticDensity_one_iff_compl_sparse, ← probLimSup_eq_zero_iff_isSparse]
    refine le_antisymm ?_ (probLimSup_nonneg _)
    have hmonkey : IsSparseTreeLang { T : BinaryTree α | IsSubtree S' T }ᶜ :=
      (hasAsymptoticDensity_one_iff_compl_sparse _).mp (thm_monkey_trees hS'_ne)
    calc
      probLimSup A.languageᶜ ≤ probLimSup { T : BinaryTree α | IsSubtree S' T }ᶜ :=
        probLimSup_mono (Set.compl_subset_compl.mpr hS'_sub)
      _ = 0 := (probLimSup_eq_zero_iff_isSparse _).mpr hmonkey
  tfae_finish

/-! ### Counterexamples Showing Necessity of Hypotheses in Theorem 3.7 -/

/-- Allowing an empty sink `V = ∅` breaks `(3) → (1)` in Theorem 3.7 (`main.tex:820-821`) on a
1-state reduced complete deterministic tree automaton accepting all nonempty trees. -/
theorem counterexample_tree_condition_empty_sink :
    ∃ (A : DetTreeAutomaton (Fin 2) Unit),
      A.IsReduced ∧
      (∃ V : Set Unit, A.IsSink V ∧ Disjoint V A.accept) ∧
      ¬ IsSparseTreeLang A.language := by
  let A : DetTreeAutomaton (Fin 2) Unit := ⟨fun _ _ _ => (), Set.univ⟩
  refine ⟨A, ?_, ⟨∅, ?_, Set.empty_disjoint _⟩, ?_⟩
  · rw [A.isReduced_iff]
    intro _
    exact ⟨.node 0 .nil .nil, by simp [A]⟩
  · rw [A.isSink_iff]
    intro q hq
    exact absurd hq (Set.notMem_empty q)
  · intro hsparse
    have h1 : HasAsymptoticDensity A.language 1 := by
      rw [hasAsymptoticDensity_iff]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have heq : probTree n A.language = probTree n (Set.univ : Set (BinaryTree (Fin 2))) := by
        classical
        rw [probTree_eq_card_div, probTree_eq_card_div]
        have hfilt : (labelledTreesOfSize (Fin 2) n).filter (· ∈ A.language) =
            (labelledTreesOfSize (Fin 2) n).filter (· ∈ (Set.univ : Set (BinaryTree (Fin 2)))) := by
          refine Finset.filter_congr fun t ht => ?_
          have hne : t ≠ .nil := numNodes_pos_iff.mp (by rw [mem_labelledTreesOfSize.mp ht]; omega)
          cases t with
          | nil => exact absurd rfl hne
          | node a l r => simp [DetTreeAutomaton.mem_language_iff, A]
        rw [hfilt]
      rw [heq, probTree_univ]
    have h01 : (0 : ℝ) = 1 :=
      tendsto_nhds_unique ((hasAsymptoticDensity_iff _ _).mp ((isSparseTreeLang_iff _).mp hsparse))
        ((hasAsymptoticDensity_iff _ _).mp h1)
    norm_num at h01

/-- A 2-state complete, reduced, **nondeterministic** tree automaton over `Fin 2` has a nonempty
rejecting sink `V = {false}` disjoint from `A.accept = {true}`, yet accepts all nonempty trees
(`ℙ_lim = 1 ≠ 0`), refuting `(3) → (1)` of literal Theorem 3.7 (`main.tex:810-823`). -/
theorem counterexample_tree_condition_nondet :
    ∃ (A : TreeAutomaton (Fin 2) Bool),
      A.IsReduced ∧
      (∀ ql qr a, ∃ q, A.trans ql qr a q) ∧
      (∃ V : Set Bool, V.Nonempty ∧ A.IsSink V ∧ Disjoint V A.accept) ∧
      ¬ IsSparseTreeLang A.language := by
  let A : TreeAutomaton (Fin 2) Bool :=
    { trans := fun ql qr _ q =>
        if q = false then (ql = none ∧ qr = none) ∨ ql = some false ∨ qr = some false
        else ql ≠ some false ∧ qr ≠ some false
      accept := {true} }
  have hrun_true : ∀ t : BinaryTree (Fin 2), t ≠ .nil → A.HasRun t (some true) := by
    intro t ht
    induction t with
    | nil => exact absurd rfl ht
    | node a l r ihl ihr =>
      cases l with
      | nil =>
        cases r with
        | nil =>
          exact TreeAutomaton.HasRun.node TreeAutomaton.HasRun.nil TreeAutomaton.HasRun.nil
            (by simp [A])
        | node _ _ _ =>
          exact TreeAutomaton.HasRun.node TreeAutomaton.HasRun.nil (ihr (by simp)) (by simp [A])
      | node _ _ _ =>
        cases r with
        | nil =>
          exact TreeAutomaton.HasRun.node (ihl (by simp)) TreeAutomaton.HasRun.nil (by simp [A])
        | node _ _ _ =>
          exact TreeAutomaton.HasRun.node (ihl (by simp)) (ihr (by simp)) (by simp [A])
  refine ⟨A, ?_, ?_, ⟨{false}, Set.singleton_nonempty false, ?_, ?_⟩, ?_⟩
  · rw [A.isReduced_iff]
    intro q
    rw [A.isReachable_iff]
    cases q with
    | false =>
      exact ⟨.node 0 .nil .nil,
        TreeAutomaton.HasRun.node TreeAutomaton.HasRun.nil TreeAutomaton.HasRun.nil (by simp [A])⟩
    | true => exact ⟨.node 0 .nil .nil, hrun_true _ (by simp)⟩
  · intro ql qr a
    by_cases h : ql = some false ∨ qr = some false
    · exact ⟨false, by simp [A, h]⟩
    · push Not at h
      exact ⟨true, by simp [A, h]⟩
  · rw [A.isSink_iff]
    intro q hq q' a r
    rw [Set.mem_singleton_iff] at hq
    subst hq
    constructor
    · intro htr
      cases r with
      | false => exact rfl
      | true => simp [A] at htr
    · intro htr
      cases r with
      | false => exact rfl
      | true => simp [A] at htr
  · simp [A]
  · intro hsparse
    have h1 : HasAsymptoticDensity A.language 1 := by
      rw [hasAsymptoticDensity_iff]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have heq : probTree n A.language = probTree n (Set.univ : Set (BinaryTree (Fin 2))) := by
        classical
        rw [probTree_eq_card_div, probTree_eq_card_div]
        have hfilt : (labelledTreesOfSize (Fin 2) n).filter (· ∈ A.language) =
            (labelledTreesOfSize (Fin 2) n).filter (· ∈ (Set.univ : Set (BinaryTree (Fin 2)))) := by
          refine Finset.filter_congr fun t ht => ?_
          have hne : t ≠ .nil := numNodes_pos_iff.mp (by rw [mem_labelledTreesOfSize.mp ht]; omega)
          simp only [TreeAutomaton.mem_language, Set.mem_univ, iff_true]
          exact ⟨true, Set.mem_singleton true, hrun_true t hne⟩
        rw [hfilt]
      rw [heq, probTree_univ]
    have h01 : (0 : ℝ) = 1 :=
      tendsto_nhds_unique ((hasAsymptoticDensity_iff _ _).mp ((isSparseTreeLang_iff _).mp hsparse))
        ((hasAsymptoticDensity_iff _ _).mp h1)
    norm_num at h01

/-- A 1-state deterministic, reduced, **incomplete** tree automaton over `Fin 2` accepts only the
single-node tree `conc 0 nil nil` (hence `ℙ_lim = 0`), yet has no nonempty sink disjoint from
`A.accept = {()}`, refuting `(1) → (3)` of literal Theorem 3.7 (`main.tex:810-823`). -/
theorem counterexample_tree_condition_incomplete :
    ∃ (A : TreeAutomaton (Fin 2) Unit),
      A.IsReduced ∧
      (∀ ql qr a q₁ q₂, A.trans ql qr a q₁ → A.trans ql qr a q₂ → q₁ = q₂) ∧
      IsSparseTreeLang A.language ∧
      ¬ ∃ V : Set Unit, V.Nonempty ∧ A.IsSink V ∧ Disjoint V A.accept := by
  let A : TreeAutomaton (Fin 2) Unit :=
    { trans := fun ql qr a _ => ql = none ∧ qr = none ∧ a = 0
      accept := Set.univ }
  refine ⟨A, ?_, fun _ _ _ _ _ _ _ => rfl, ?_, ?_⟩
  · rw [A.isReduced_iff]
    intro _
    rw [A.isReachable_iff]
    exact ⟨.node 0 .nil .nil,
      TreeAutomaton.HasRun.node TreeAutomaton.HasRun.nil TreeAutomaton.HasRun.nil ⟨rfl, rfl, rfl⟩⟩
  · rw [isSparseTreeLang_iff, hasAsymptoticDensity_iff]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    classical
    rw [probTree_eq_card_div]
    have h0 : ((labelledTreesOfSize (Fin 2) n).filter (· ∈ A.language)).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro t ht hacc
      obtain ⟨_, _, hrun⟩ := (A.mem_language).mp hacc
      cases hrun with
      | node hl hr htr =>
        rcases htr with ⟨hql, hqr, _⟩
        subst hql; subst hqr
        have hl' : _ = BinaryTree.nil := (A.hasRun_eq_none_iff).mp hl
        have hr' : _ = BinaryTree.nil := (A.hasRun_eq_none_iff).mp hr
        rw [hl', hr'] at ht
        have hsz := mem_labelledTreesOfSize.mp ht
        simp [BinaryTree.numNodes] at hsz
        omega
    rw [h0]
    simp
  · rintro ⟨V, ⟨u, huV⟩, _, hdisj⟩
    exact Set.disjoint_left.mp hdisj huV (Set.mem_univ u)

end Papers.arxiv_2507_03465
