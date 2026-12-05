module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yisai Xue, "A directed
   Andrásfai-Erdős-Sós theorem and chromatic profiles of oriented cycles", arXiv:2509.07760,
   https://arxiv.org/abs/2509.07760. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_07760.Defs
public import Papers.arxiv_2509_07760.DirectedOddCycles
public import Papers.arxiv_2509_07760.PentagonPathIntersection

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Arbitrary Oriented Cycles and Triangle Case for Pentagons (`arxiv-2509.07760`)

Formalization of `cor:cycles` and repaired `lmm:og=3` from Yisai Xue, *"A directed
Andrásfai–Erdős–Sós theorem and chromatic profiles of oriented cycles"* (`arXiv:2509.07760`),
verified under standard Lean axioms.

## Main declarations

- `orientedCycle_all_false_iso_all_true`: isomorphism between `\overrightarrow{C}_k` and its
  all-backward orientation via negation on `ZMod k`.
- `containsCopy_orientedCycle_of_minOutDegree`,
  `containsCopy_of_isOrientedCycle_of_minOutDegree`: `cor:cycles`, showing every sufficiently
  large loopless digraph with `δ⁺(D) ≥ (1 / 2 + ε) |V|` contains every orientation of `C_k`
  (`k ≥ 2`).
- `c5TwoBack_of_oddGirth_three`, `c5OneBack_of_oddGirth_three`,
  `c5TwoSinkTwoSource_of_oddGirth_three`, `containsCopy_pentagons_of_oddGirth_three`: repaired
  `lmm:og=3`, showing every sufficiently large loopless digraph `D` with `g_odd(D) = 3` and
  `δ⁺(D) ≥ (1 / 3 + ε) |V|` contains `C'_5`, `C''_5`, and `C'''_5`.
- `cor_cycles_nonvacuous`, `lmm_og3_nonvacuous`: joint non-vacuity witnesses on
  `(⊤ : Digraph (Fin N)).loopless`.

## Source correspondence

- `main.tex` (`arXiv:2509.07760`, lines 866–1222):
  - `\label{cor:cycles}`: `containsCopy_orientedCycle_of_minOutDegree`,
    `containsCopy_of_isOrientedCycle_of_minOutDegree`.
  - `\label{lmm:og=3}`: `c5TwoBack_of_oddGirth_three`, `c5OneBack_of_oddGirth_three`,
    `c5TwoSinkTwoSource_of_oddGirth_three`, `containsCopy_pentagons_of_oddGirth_three`.

## Formalization Notes

See `README.md#formalization-notes` for `lmm:og=3`: the literal statement omits looplessness
and a lower bound `N₀ ≤ |V|` on the vertex count (counterexample: `(⊤ : Digraph (Fin 3)).loopless`
for `ε ≤ 1 / 3`).
-/

public section

namespace Papers.arxiv_2509_07760

open Finset Function

universe u

/-! ### Common Combinatorial Helpers -/

section Helpers

private lemma nodup_five {α : Type*} {a b c d e : α}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e)
    (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e)
    (hcd : c ≠ d) (hce : c ≠ e) (hde : d ≠ e) :
    ([a, b, c, d, e] : List α).Nodup := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, not_false_eq_true, and_true]
  exact ⟨⟨hab, hac, had, hae⟩, ⟨hbc, hbd, hbe⟩, ⟨hcd, hce⟩, hde⟩

private lemma exists_mem_sdiff_singleton {α : Type*} {S : Finset α} (a : α)
    (h : 2 ≤ S.card) : ∃ y ∈ S, y ≠ a := by
  classical
  have hle := Finset.card_le_card_sdiff_add_card (s := S) (t := {a})
  rw [Finset.card_singleton] at hle
  obtain ⟨y, hy⟩ := Finset.card_pos.mp (by omega : 0 < (S \ {a}).card)
  exact ⟨y, (Finset.mem_sdiff.mp hy).1, Finset.notMem_singleton.mp (Finset.mem_sdiff.mp hy).2⟩

private lemma exists_mem_sdiff_pair {α : Type*} {S : Finset α} (a b : α)
    (h : 3 ≤ S.card) : ∃ y ∈ S, y ≠ a ∧ y ≠ b := by
  classical
  have hle := Finset.card_le_card_sdiff_add_card (s := S) (t := {a, b})
  have h2 : ({a, b} : Finset α).card ≤ 2 := Finset.card_le_two
  obtain ⟨y, hy⟩ := Finset.card_pos.mp (by omega : 0 < (S \ {a, b}).card)
  have hyn := (Finset.mem_sdiff.mp hy).2
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hyn
  exact ⟨y, (Finset.mem_sdiff.mp hy).1, hyn.1, hyn.2⟩

private lemma exists_two_mem {α : Type*} {S : Finset α} (h : 2 ≤ S.card) :
    ∃ x₁ ∈ S, ∃ x₂ ∈ S, x₁ ≠ x₂ := by
  obtain ⟨x₁, hx₁⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  obtain ⟨x₂, hx₂, hne⟩ := exists_mem_sdiff_singleton x₁ h
  exact ⟨x₁, hx₁, x₂, hx₂, hne.symm⟩

private lemma exists_three_mem {α : Type*} {S : Finset α} (h : 3 ≤ S.card) :
    ∃ x₁ ∈ S, ∃ x₂ ∈ S, ∃ x₃ ∈ S, x₁ ≠ x₂ ∧ x₂ ≠ x₃ ∧ x₁ ≠ x₃ := by
  obtain ⟨x₁, hx₁⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  obtain ⟨x₂, hx₂, h21⟩ := exists_mem_sdiff_singleton x₁ (by omega : 2 ≤ S.card)
  obtain ⟨x₃, hx₃, h31, h32⟩ := exists_mem_sdiff_pair x₁ x₂ h
  exact ⟨x₁, hx₁, x₂, hx₂, x₃, hx₃, h21.symm, h32.symm, h31.symm⟩

private lemma card_filter_adj_ge {V : Type*} [Fintype V] (D : Digraph V) [DecidableRel D.Adj]
    {c : ℝ} (hdeg : c * (Fintype.card V : ℝ) ≤ (D.minOutDegree : ℝ)) (v : V) :
    c * (Fintype.card V : ℝ) ≤ ((Finset.univ.filter (D.Adj v)).card : ℝ) := by
  rw [← D.outDegree_eq_card_filter v]
  exact hdeg.trans (Nat.cast_le.mpr (D.minOutDegree_le v))

end Helpers

/-! ### Arbitrary Orientations of `C_k` (`cor:cycles`) -/

section ArbitraryOrientedCycles

/-- The canonical all-forward `k`-cycle is isomorphic to the all-backward `k`-cycle via `i ↦ -i`
on `ZMod k`. -/
def orientedCycle_all_false_iso_all_true (k : ℕ) :
    (Digraph.orientedCycle k (fun _ ↦ true)).Iso (Digraph.orientedCycle k (fun _ ↦ false)) where
  toEquiv := Equiv.neg (ZMod k)
  map_rel_iff' {i j} := by
    simp only [Digraph.orientedCycle_adj, Equiv.neg_apply, Bool.true_eq_false, and_false,
      or_false, Bool.false_eq_true, false_or, and_true]
    exact ⟨fun h ↦ by linear_combination h, fun h ↦ by linear_combination h⟩

@[simp]
theorem orientedCycle_all_false_iso_all_true_apply (k : ℕ) (i : ZMod k) :
    orientedCycle_all_false_iso_all_true k i = -i := by
  rfl

private lemma containsCopy_orientedCycle_two {V : Type*} [Fintype V] (D : Digraph V)
    (hN : 2 ≤ Fintype.card V) (hloop : D.IsLoopless) {ε : ℝ} (hε : 0 < ε)
    (hdeg : (1 / 2 + ε) * (Fintype.card V : ℝ) ≤ (D.minOutDegree : ℝ))
    (dirs : ZMod 2 → Bool) :
    (Digraph.orientedCycle 2 dirs).ContainsCopy D := by
  have h01 : (0 : ZMod 2) ≠ 0 + 1 := by decide
  have h10 : (1 : ZMod 2) ≠ 1 + 1 := by decide
  have h1_ne_0 : (1 : ZMod 2) ≠ 0 := by decide
  classical
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  by_cases hsame : dirs 0 = dirs 1
  · have hbidir : ∃ u v : V, u ≠ v ∧ D.Adj u v ∧ D.Adj v u := by
      by_contra hnone; push Not at hnone
      let S : Finset (V × V) := Finset.univ.filter fun p ↦ D.Adj p.1 p.2
      have hdisj : Disjoint S (S.image Prod.swap) := by
        rw [Finset.disjoint_left]; rintro ⟨u, v⟩ huv hswap
        obtain ⟨⟨a, b⟩, hab, heq⟩ := Finset.mem_image.mp hswap
        simp only [Prod.swap_prod_mk, Prod.mk.injEq] at heq; rcases heq with ⟨rfl, rfl⟩
        exact hnone b a (hloop.ne_of_adj (Finset.mem_filter.mp huv).2)
          (Finset.mem_filter.mp huv).2 (Finset.mem_filter.mp hab).2
      have hsum_card : (∑ v : V, D.outDegree v) = S.card := by
        simp_rw [D.outDegree_eq_card_filter, S, ← Finset.card_sigma]
        refine Finset.card_bij (fun p _ ↦ (p.1, p.2))
          (fun p hp ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).2).2⟩)
          (fun _ _ _ _ h ↦ Sigma.ext (congrArg Prod.fst h) (heq_of_eq (congrArg Prod.snd h)))
          (fun p hp ↦ ⟨⟨p.1, p.2⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩⟩, rfl⟩)
      have hunion :=
        (Finset.card_le_univ (S ∪ S.image Prod.swap)).trans_eq (Fintype.card_prod V V)
      rw [Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injective S Prod.swap_injective] at hunion
      have hdeg_sum : Fintype.card V * D.minOutDegree ≤ S.card := by
        rw [← hsum_card]
        calc Fintype.card V * D.minOutDegree = ∑ _v : V, D.minOutDegree := by simp
          _ ≤ ∑ v : V, D.outDegree v := Finset.sum_le_sum fun v _ ↦ D.minOutDegree_le v
      have hmul : Fintype.card V * (2 * D.minOutDegree) ≤ Fintype.card V * Fintype.card V := by
        rw [mul_left_comm]; omega
      have hmin_r : (2 : ℝ) * (D.minOutDegree : ℝ) ≤ (Fintype.card V : ℝ) := by
        exact_mod_cast Nat.le_of_mul_le_mul_left hmul (by omega)
      rw [add_mul] at hdeg
      have hpos : 0 < ε * (Fintype.card V : ℝ) := mul_pos hε (Nat.cast_pos.mpr (by omega))
      linarith
    obtain ⟨u, v, huv_ne, huv, hvu⟩ := hbidir
    let f : ZMod 2 → V := fun i ↦ if i = 0 then u else v
    have hf0 : f 0 = u := ite_eq_left_iff.mpr fun h ↦ absurd rfl h
    have hf1 : f 1 = v := ite_eq_right_iff.mpr fun h ↦ absurd h h1_ne_0
    refine ⟨⟨⟨f, fun {i j} hij ↦ ?_⟩, fun i j hij ↦ ?_⟩⟩
    · have hne_ij := Digraph.orientedCycle_isLoopless (by omega) dirs |>.ne_of_adj hij
      fin_cases i <;> fin_cases j <;> try exact absurd rfl hne_ij
      · change D.Adj (f 0) (f 1); rw [hf0, hf1]; exact huv
      · change D.Adj (f 1) (f 0); rw [hf0, hf1]; exact hvu
    · fin_cases i <;> fin_cases j <;>
        (first
        | rfl
        | exact absurd (hf0.symm.trans (hij.trans hf1)) huv_ne
        | exact absurd (hf1.symm.trans (hij.trans hf0)).symm huv_ne)
  · obtain ⟨u₀⟩ := hne
    have hpos_deg : 0 < (Finset.univ.filter (D.Adj u₀)).card := by
      rw [← D.outDegree_eq_card_filter u₀]
      have hn2 : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hN
      have hmin_ge : (1 : ℝ) < (D.minOutDegree : ℝ) := by nlinarith
      exact Nat.lt_of_lt_of_le Nat.zero_lt_one ((Nat.cast_pos.mp
        (by linarith : (0 : ℝ) < D.minOutDegree)).trans_le (D.minOutDegree_le u₀))
    obtain ⟨v₀, hv₀⟩ := Finset.card_pos.mp hpos_deg
    have huv₀ : D.Adj u₀ v₀ := (Finset.mem_filter.mp hv₀).2
    have hne₀ : u₀ ≠ v₀ := hloop.ne_of_adj huv₀
    let p₀ : V := if dirs 0 then u₀ else v₀; let p₁ : V := if dirs 0 then v₀ else u₀
    have hp_ne : p₀ ≠ p₁ := by cases h0 : dirs 0 <;> simp [p₀, p₁, h0, hne₀, hne₀.symm]
    let f : ZMod 2 → V := fun i ↦ if i = 0 then p₀ else p₁
    have hf0 : f 0 = p₀ := ite_eq_left_iff.mpr fun h ↦ absurd rfl h
    have hf1 : f 1 = p₁ := ite_eq_right_iff.mpr fun h ↦ absurd h h1_ne_0
    refine ⟨⟨⟨f, fun {i j} hij ↦ ?_⟩, fun i j hij ↦ ?_⟩⟩
    · rw [Digraph.orientedCycle_adj] at hij
      fin_cases i <;> fin_cases j
      · rcases hij with ⟨h, _⟩ | ⟨h, _⟩ <;> exact absurd h h01
      · have h0 : dirs 0 = true := hij.elim (·.2) fun h ↦
          Bool.eq_true_of_not_eq_false fun hf ↦ hsame (hf.trans (h.2 : dirs 1 = false).symm)
        change D.Adj (f 0) (f 1); simp only [hf0, hf1, p₀, p₁, h0, ↓reduceIte]; exact huv₀
      · have h0 : dirs 0 = false := hij.elim (fun h ↦
          Bool.eq_false_iff.mpr fun ht ↦ hsame (ht.trans (h.2 : dirs 1 = true).symm)) (·.2)
        change D.Adj (f 1) (f 0)
        simp only [hf0, hf1, p₀, p₁, h0, Bool.false_eq_true, ↓reduceIte]; exact huv₀
      · rcases hij with ⟨h, _⟩ | ⟨h, _⟩ <;> exact absurd h h10
    · fin_cases i <;> fin_cases j <;>
        (first
        | rfl
        | exact absurd (hf0.symm.trans (hij.trans hf1)) hp_ne
        | exact absurd (hf1.symm.trans (hij.trans hf0)).symm hp_ne)

private lemma exists_sink_of_not_isDirectedCycleOrientation {k : ℕ} (hk : 3 ≤ k)
    (dirs : ZMod k → Bool) (hnot : ¬ Digraph.IsDirectedCycleOrientation k dirs) :
    ∃ i : ZMod k, dirs (i - 1) = true ∧ dirs i = false := by
  have : NeZero k := ⟨by omega⟩
  rw [Digraph.isDirectedCycleOrientation_iff] at hnot; push Not at hnot
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hnot
  have ha' : dirs a = false := Bool.eq_false_iff.mpr ha
  have hb' : dirs b = true := by cases h : dirs b <;> simp_all
  by_contra hno; push Not at hno
  have hwalk : ∀ m : ℕ, dirs (b + (m : ZMod k)) = true := by
    intro m; induction m with
    | zero => simpa using hb'
    | succ m ih =>
      have hstep : dirs ((b + ((m + 1 : ℕ) : ZMod k)) - 1) = true := by
        simpa [add_sub_assoc] using ih
      have hne := hno (b + ((m + 1 : ℕ) : ZMod k)) hstep
      cases h : dirs (b + ((m + 1 : ℕ) : ZMod k)) <;> simp_all
  have hba := hwalk (a - b).val
  rw [ZMod.natCast_zmod_val, add_sub_cancel] at hba
  rw [hba] at ha'; exact Bool.noConfusion ha'

private noncomputable def blowupPathThreshold (k t : ℕ) : ℕ :=
  if ht : 1 ≤ t + 1 ∧ 1 ≤ k - 1 then
    (containsCopy_digraphBlowup_orientedPath_of_minOutDegree.{u}
      (ε := 1 / 2) (by norm_num) (t + 1) (k - 1) ht.1 ht.2).choose
  else 0

private lemma blowupPathThreshold_spec {k t : ℕ} (hk : 3 ≤ k) (ht1 : 1 ≤ t)
    {V : Type u} [Fintype V] (D : Digraph V) (hN : blowupPathThreshold.{u} k t ≤ Fintype.card V)
    (hloop : D.IsLoopless) (hdeg : (1 / 2 : ℝ) * (Fintype.card V : ℝ) ≤ (D.minOutDegree : ℝ)) :
    ((Digraph.orientedPath t (fun _ ↦ true)).lexProd
      (⊥ : Digraph (Fin (k - 1)))).ContainsCopy D := by
  have hcond : 1 ≤ t + 1 ∧ 1 ≤ k - 1 := ⟨by omega, by omega⟩
  have hN' :
      (containsCopy_digraphBlowup_orientedPath_of_minOutDegree.{u}
        (ε := 1 / 2) (by norm_num) (t + 1) (k - 1) hcond.1 hcond.2).choose ≤
        Fintype.card V := by simpa [blowupPathThreshold, hcond] using hN
  simpa [Nat.add_sub_cancel t 1] using
    (containsCopy_digraphBlowup_orientedPath_of_minOutDegree.{u}
      (ε := 1 / 2) (by norm_num) (t + 1) (k - 1) hcond.1 hcond.2).choose_spec D
      hN' hloop hdeg

private lemma containsCopy_orientedCycle_of_sink {V : Type u} [Fintype V] {k : ℕ} (hk : 3 ≤ k)
    (D : Digraph V) (hloop : D.IsLoopless) {ε : ℝ} (hε : 0 < ε)
    (hdeg : (1 / 2 + ε) * (Fintype.card V : ℝ) ≤ (D.minOutDegree : ℝ))
    (hN_path : (Finset.Icc 1 (k - 2)).sup (blowupPathThreshold.{u} k) ≤ Fintype.card V)
    (hN_close : (k - 1 : ℝ) < 2 * ε * (Fintype.card V : ℝ))
    (dirs : ZMod k → Bool) {i : ZMod k} (hsink₁ : dirs (i - 1) = true)
    (hsink₂ : dirs i = false) :
    (Digraph.orientedCycle k dirs).ContainsCopy D := by
  classical
  have : NeZero k := ⟨by omega⟩
  let dirs' : Fin (k - 2) → Bool := fun j ↦ dirs (i + 1 + (j.val : ZMod k))
  obtain ⟨t, ht1, htk, ⟨φ⟩⟩ := orientedPath_hom_directed (k - 2) (by omega) dirs'
  have hN_t : blowupPathThreshold.{u} k t ≤ Fintype.card V :=
    (Finset.le_sup (Finset.mem_Icc.mpr ⟨ht1, htk⟩)).trans hN_path
  have hdeg_half : (1 / 2 : ℝ) * (Fintype.card V : ℝ) ≤ (D.minOutDegree : ℝ) := by
    have : (0 : ℝ) ≤ ε * (Fintype.card V : ℝ) := mul_nonneg hε.le (Nat.cast_nonneg _); linarith
  obtain ⟨ψ⟩ := blowupPathThreshold_spec hk ht1 D hN_t hloop hdeg_half
  let g : Fin (k - 2 + 1) → V := fun j ↦ ψ (φ j, ⟨j.val, by omega⟩)
  have hg_inj : Injective g := fun j₁ j₂ hjj ↦
    have h2 : (⟨j₁.val, by omega⟩ : Fin (k - 1)) = ⟨j₂.val, by omega⟩ :=
      congrArg Prod.snd (ψ.injective hjj)
    Fin.ext (congrArg (@Fin.val (k - 1)) h2)
  have hg_adj : ∀ {j₁ j₂ : Fin (k - 2 + 1)},
      (Digraph.orientedPath (k - 2) dirs').Adj j₁ j₂ → D.Adj (g j₁) (g j₂) := fun hj ↦
    ψ.map_adj ((Digraph.lexProd_adj _ _ _ _).mpr (.inl (φ.map_rel hj)))
  let u : V := g 0; let w : V := g (Fin.last (k - 2))
  let VP : Finset V := Finset.univ.image g
  let Au : Finset V := Finset.univ.filter (D.Adj u)
  let Aw : Finset V := Finset.univ.filter (D.Adj w)
  have hAu_card := card_filter_adj_ge D hdeg u
  have hAw_card := card_filter_adj_ge D hdeg w
  have hAuAw_card : 2 * ε * (Fintype.card V : ℝ) ≤ ((Au ∩ Aw).card : ℝ) := by
    have hcu := Finset.card_union_add_card_inter Au Aw
    have hunion := Finset.card_le_univ (Au ∪ Aw)
    have h1 : (Au.card : ℝ) + (Aw.card : ℝ) ≤ (Fintype.card V : ℝ) + ((Au ∩ Aw).card : ℝ) := by
      exact_mod_cast (by omega : Au.card + Aw.card ≤ Fintype.card V + (Au ∩ Aw).card)
    linarith
  have hVP_card : VP.card = k - 1 := by
    rw [Finset.card_image_of_injective _ hg_inj, Finset.card_univ, Fintype.card_fin]; omega
  have hdiff_pos : 0 < ((Au ∩ Aw) \ VP).card := by
    have hsdiff := Finset.card_le_card_sdiff_add_card (s := Au ∩ Aw) (t := VP)
    have h2 : (VP.card : ℝ) = (k - 1 : ℝ) := by
      rw [hVP_card, Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
    have h3 : ((Au ∩ Aw).card : ℝ) ≤ (((Au ∩ Aw) \ VP).card : ℝ) + (VP.card : ℝ) := by
      exact_mod_cast hsdiff
    exact Nat.cast_pos.mp (by linarith : (0 : ℝ) < (((Au ∩ Aw) \ VP).card : ℝ))
  obtain ⟨v', hv'⟩ := Finset.card_pos.mp hdiff_pos
  have hv'_mem := Finset.mem_sdiff.mp hv'; have hv'_inter := Finset.mem_inter.mp hv'_mem.1
  have huv' : D.Adj u v' := (Finset.mem_filter.mp hv'_inter.1).2
  have hwv' : D.Adj w v' := (Finset.mem_filter.mp hv'_inter.2).2
  have hv'_notMem : ∀ j : Fin (k - 2 + 1), g j ≠ v' := fun j hj ↦
    hv'_mem.2 (hj ▸ Finset.mem_image_of_mem g (Finset.mem_univ j))
  have hcast_neg1 : (-1 : ZMod k) = ((k - 1 : ℕ) : ZMod k) := by
    rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one, ZMod.natCast_self, zero_sub]
  have hval_neg1 : ((-1 : ZMod k)).val = k - 1 := by
    rw [hcast_neg1, ZMod.val_natCast_of_lt (by omega)]
  have hval_eq_sink : ∀ x : ZMod k, (x - (i + 1)).val = k - 1 ↔ x = i := fun x ↦ by
    refine ⟨fun hx ↦ ?_, fun hx ↦ by rw [hx, show i - (i + 1) = -1 by ring, hval_neg1]⟩
    have h1 : ((x - (i + 1)).val : ZMod k) = ((k - 1 : ℕ) : ZMod k) := congrArg Nat.cast hx
    rw [ZMod.natCast_zmod_val, ← hcast_neg1] at h1
    linear_combination h1
  let f : ZMod k → V := fun x ↦
    if hx : (x - (i + 1)).val = k - 1 then v'
    else g ⟨(x - (i + 1)).val, by have := (x - (i + 1)).val_lt; omega⟩
  have hf_sink : f i = v' := by
    dsimp only [f]; split_ifs with h
    · rfl
    · exact absurd ((hval_eq_sink i).mpr rfl) h
  have hf_ne_sink : ∀ {x : ZMod k} (hx : x ≠ i),
      f x = g ⟨(x - (i + 1)).val, by
        have hlt := (x - (i + 1)).val_lt; have hne := (hval_eq_sink x).not.mpr hx; omega⟩ :=
    fun {x} hx ↦ by
      dsimp only [f]; split_ifs with h
      · exact absurd ((hval_eq_sink x).mp h) hx
      · rfl
  have hf_succ : f (i + 1) = u := by
    have hne : i + 1 ≠ i := fun h ↦ by
      have h1 := congrArg ZMod.val (add_left_cancel (a := i) (by simpa using h : i + 1 = i + 0))
      rw [ZMod.val_zero, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega)] at h1; omega
    rw [hf_ne_sink hne]; exact congrArg g (Fin.ext (by simp))
  have hf_pred : f (i - 1) = w := by
    have hne : i - 1 ≠ i := fun h ↦ by
      have hv := congrArg ZMod.val (show (-1 : ZMod k) = 0 by linear_combination h)
      rw [hval_neg1, ZMod.val_zero] at hv; omega
    rw [hf_ne_sink hne]; refine congrArg g (Fin.ext ?_)
    have hsub : (i - 1) - (i + 1) = ((k - 2 : ℕ) : ZMod k) := by
      rw [Nat.cast_sub (by omega : 2 ≤ k), Nat.cast_ofNat, ZMod.natCast_self]; ring
    dsimp only; rw [Fin.val_mk, Fin.val_last, hsub, ZMod.val_natCast_of_lt (by omega)]
  have hstep : ∀ z : ZMod k, z ≠ i → z + 1 ≠ i →
      (z - (i + 1)).val < k - 2 ∧ (z + 1 - (i + 1)).val = (z - (i + 1)).val + 1 := by
    intro z hzi hz1i
    have hzlt : (z - (i + 1)).val < k - 1 := by
      have hlt := (z - (i + 1)).val_lt; have hne := (hval_eq_sink z).not.mpr hzi; omega
    have hz_not_last : (z - (i + 1)).val < k - 2 := by
      by_contra hge
      have hz1 : z + 1 - (i + 1) = -1 := by
        have hz_cast : z - (i + 1) = ((k - 2 : ℕ) : ZMod k) := by
          rw [← show (z - (i + 1)).val = k - 2 by omega, ZMod.natCast_zmod_val]
        rw [show z + 1 - (i + 1) = (z - (i + 1)) + 1 by ring, hz_cast,
          Nat.cast_sub (by omega : 2 ≤ k), Nat.cast_ofNat, ZMod.natCast_self]; ring
      exact hz1i ((hval_eq_sink (z + 1)).mp (by rw [hz1, hval_neg1]))
    have hadd : z + 1 - (i + 1) = ((z - (i + 1)).val + 1 : ℕ) := by
      push_cast; rw [ZMod.natCast_zmod_val]; ring
    exact ⟨hz_not_last, by rw [hadd, ZMod.val_natCast_of_lt (by omega)]⟩
  refine ⟨⟨⟨f, fun {x y} hxy ↦ ?_⟩, fun x y hxy ↦ ?_⟩⟩
  · rw [Digraph.orientedCycle_adj] at hxy
    have hxi : x ≠ i := fun h ↦ by
      rw [h] at hxy
      rcases hxy with ⟨_, hd⟩ | ⟨heq, hd⟩
      · exact Bool.noConfusion (hsink₂.symm.trans hd)
      · rw [show y = i - 1 by linear_combination -heq, hsink₁] at hd; exact Bool.noConfusion hd
    by_cases hyi : y = i
    · rw [hyi, hf_sink]; rw [hyi] at hxy
      rcases hxy with ⟨heq, _⟩ | ⟨heq, _⟩
      · rw [show x = i - 1 by linear_combination -heq, hf_pred]; exact hwv'
      · rw [heq, hf_succ]; exact huv'
    · rw [hf_ne_sink hxi, hf_ne_sink hyi]; apply hg_adj; rw [Digraph.orientedPath_adj]
      rcases hxy with ⟨rfl, hd⟩ | ⟨rfl, hd⟩
      · obtain ⟨hx_lt, hval_succ⟩ := hstep x hxi hyi
        refine .inl ⟨hx_lt, hval_succ, ?_⟩
        dsimp only [dirs']; rw [ZMod.natCast_zmod_val]; simpa [add_sub_cancel] using hd
      · obtain ⟨hy_lt, hval_succ⟩ := hstep y hyi hxi
        refine .inr ⟨hy_lt, hval_succ, ?_⟩
        dsimp only [dirs']; rw [ZMod.natCast_zmod_val]; simpa [add_sub_cancel] using hd
  · change f x = f y at hxy
    by_cases hxi : x = i <;> by_cases hyi : y = i
    · exact hxi.trans hyi.symm
    · rw [hxi, hf_sink, hf_ne_sink hyi] at hxy; exact absurd hxy.symm (hv'_notMem _)
    · rw [hyi, hf_sink, hf_ne_sink hxi] at hxy; exact absurd hxy (hv'_notMem _)
    · rw [hf_ne_sink hxi, hf_ne_sink hyi] at hxy
      have hz := ZMod.val_injective k (by simpa using congrArg Fin.val (hg_inj hxy))
      linear_combination hz

/-- Lemma `cor:cycles`: for `0 < ε ≤ 1 / 2` and `2 ≤ k`, any sufficiently large loopless digraph
`D` with `δ⁺(D) ≥ (1 / 2 + ε) |V|` contains a copy of `Digraph.orientedCycle k dirs` for every
orientation `dirs : ZMod k → Bool`. -/
theorem containsCopy_orientedCycle_of_minOutDegree {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    {k : ℕ} (hk : 2 ≤ k) :
    ∃ N₀ : ℕ, ∀ {V : Type u} [Fintype V] (D : Digraph V),
      N₀ ≤ Fintype.card V → D.IsLoopless →
      (1 / 2 + ε) * (Fintype.card V : ℝ) ≤ (D.minOutDegree : ℝ) →
      ∀ dirs : ZMod k → Bool, (Digraph.orientedCycle k dirs).ContainsCopy D := by
  by_cases hk2 : k = 2
  · subst hk2
    refine ⟨Nat.ceil (1 / ε), fun {V} _ D hN hloop hdeg dirs ↦ ?_⟩
    have h2_le_inv : (2 : ℝ) ≤ 1 / ε := (le_div_iff₀ hε0).mpr (by linarith)
    have hN2 : 2 ≤ Fintype.card V := by
      exact_mod_cast h2_le_inv.trans ((Nat.le_ceil _).trans (Nat.cast_le.mpr hN))
    exact containsCopy_orientedCycle_two D hN2 hloop hε0 hdeg dirs
  · have hk3 : 3 ≤ k := by omega
    let N_dir : ℕ := Nat.ceil (((k : ℝ) - 2) / (2 * ε))
    let N_path : ℕ := (Finset.Icc 1 (k - 2)).sup (blowupPathThreshold.{u} k)
    obtain ⟨N_close, hN_close⟩ := exists_nat_gt (((k : ℝ) - 1) / (2 * ε))
    refine ⟨max N_dir (max N_path N_close), fun {V} _ D hN hloop hdeg dirs ↦ ?_⟩
    have hle_dir : (((k : ℝ) - 2) / (2 * ε)) ≤ (Fintype.card V : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_left _ _).trans hN))
    have hle_path : N_path ≤ Fintype.card V :=
      (le_max_left _ _).trans ((le_max_right _ _).trans hN)
    have hlt_close : ((k : ℝ) - 1) / (2 * ε) < (Fintype.card V : ℝ) :=
      hN_close.trans_le (Nat.cast_le.mpr ((le_max_right _ _).trans ((le_max_right _ _).trans hN)))
    have h2ε : 0 < 2 * ε := by positivity
    by_cases hdir : Digraph.IsDirectedCycleOrientation k dirs
    · have hmin : ((Fintype.card V : ℝ) + (k : ℝ) - 2) / 2 ≤ (D.minOutDegree : ℝ) := by
        have hmul : (k : ℝ) - 2 ≤ 2 * ε * (Fintype.card V : ℝ) := by
          rw [mul_comm (2 * ε)]; exact (div_le_iff₀ h2ε).mp hle_dir
        linarith
      have htrue : (Digraph.orientedCycle k (fun _ ↦ true)).ContainsCopy D :=
        directedCycle_of_minOutDegree_ge hk3 hloop hmin
      rcases hdir with ht | hf
      · simpa [funext ht] using htrue
      · rw [show dirs = fun _ ↦ false from funext hf]
        exact (orientedCycle_all_false_iso_all_true k).containsCopy_iff_left.mp htrue
    · obtain ⟨i, hs1, hs2⟩ := exists_sink_of_not_isDirectedCycleOrientation hk3 dirs hdir
      have hclose' : (k - 1 : ℝ) < 2 * ε * (Fintype.card V : ℝ) := by
        have h1 := (div_lt_iff₀ h2ε).mp hlt_close; rw [mul_comm] at h1; linarith
      exact containsCopy_orientedCycle_of_sink hk3 D hloop hε0 hdeg hle_path hclose' dirs hs1 hs2

/-- Arbitrarily-typed `Digraph.IsOrientedCycle` form of
`containsCopy_orientedCycle_of_minOutDegree` (`cor:cycles`). -/
theorem containsCopy_of_isOrientedCycle_of_minOutDegree {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2)
    {U : Type*} [Fintype U] (C : Digraph U) (hC : C.IsOrientedCycle) :
    ∃ N₀ : ℕ, ∀ {V : Type u} [Fintype V] (D : Digraph V),
      N₀ ≤ Fintype.card V → D.IsLoopless →
      (1 / 2 + ε) * (Fintype.card V : ℝ) ≤ (D.minOutDegree : ℝ) →
      C.ContainsCopy D := by
  have hk2 : 2 ≤ Fintype.card U := by have := hC.three_le_card; omega
  obtain ⟨N₀, hN₀⟩ := containsCopy_orientedCycle_of_minOutDegree.{u} hε0 hε1 hk2
  obtain ⟨dirs, ⟨φ⟩⟩ := hC.exists_iso_orientedCycle
  exact ⟨N₀, fun D hN hloop hdeg ↦ φ.containsCopy_iff_left.mpr (hN₀ D hN hloop hdeg dirs)⟩

end ArbitraryOrientedCycles

/-! ### Triangle Case for Pentagon Orientations (`lmm:og=3`) -/

section PentagonTriangleCase

private lemma exists_triangle_of_oddGirth_three {V : Type*} {G : SimpleGraph V}
    (hg : G.oddGirth = 3) :
    ∃ a b c : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj a c := by
  have hnb : ¬ G.IsBipartite := fun hb ↦ by rw [SimpleGraph.oddGirth_eq_zero.mpr hb] at hg; omega
  obtain ⟨a, w, _, _, hlen⟩ := SimpleGraph.exists_oddGirth_eq_length hnb
  rw [hg] at hlen
  cases w with
  | nil => simp at hlen
  | @cons _ b _ hab w₁ => cases w₁ with
    | nil => simp at hlen
    | @cons _ c _ hbc w₂ => cases w₂ with
      | nil => simp at hlen
      | @cons _ d _ hcd w₃ => cases w₃ with
        | nil => exact ⟨a, b, c, hab, hbc, hcd.symm⟩
        | cons _ _ => simp at hlen

private lemma three_finsets_card_inter_sum {V : Type*} [Fintype V] [DecidableEq V]
    (A B C : Finset V) :
    A.card + B.card + C.card ≤
      Fintype.card V + (A ∩ B).card + (B ∩ C).card + (A ∩ C).card := by
  have h1 := Finset.card_union_add_card_inter (A ∪ B) C
  have h2 := Finset.card_union_add_card_inter A B
  have h3 : ((A ∪ B) ∩ C).card ≤ (A ∩ C).card + (B ∩ C).card :=
    Finset.union_inter_distrib_right A B C ▸ Finset.card_union_le _ _
  have hu : ((A ∪ B) ∪ C).card ≤ Fintype.card V := Finset.card_le_univ _
  omega

private lemma exists_pair_commonOut_ge_of_three {V : Type*} [Fintype V]
    (D : Digraph V) [DecidableRel D.Adj] {ε : ℝ}
    (hdeg : (1 / 3 + ε) * (Fintype.card V : ℝ) ≤ (D.minOutDegree : ℝ))
    (u₁ u₂ u₃ : V) (h12 : u₁ ≠ u₂) (h23 : u₂ ≠ u₃) (h13 : u₁ ≠ u₃) :
    ∃ p q : V, p ≠ q ∧ ((p = u₁ ∧ q = u₂) ∨ (p = u₂ ∧ q = u₃) ∨ (p = u₁ ∧ q = u₃)) ∧
      ε * (Fintype.card V : ℝ) ≤
        ((Finset.univ.filter fun x ↦ D.Adj p x ∧ D.Adj q x).card : ℝ) := by
  classical
  let A₁ := Finset.univ.filter (D.Adj u₁)
  let A₂ := Finset.univ.filter (D.Adj u₂)
  let A₃ := Finset.univ.filter (D.Adj u₃)
  have hA₁ := card_filter_adj_ge D hdeg u₁
  have hA₂ := card_filter_adj_ge D hdeg u₂
  have hA₃ := card_filter_adj_ge D hdeg u₃
  have hsum : (A₁.card : ℝ) + (A₂.card : ℝ) + (A₃.card : ℝ) ≤
      (Fintype.card V : ℝ) + ((A₁ ∩ A₂).card : ℝ) +
        ((A₂ ∩ A₃).card : ℝ) + ((A₁ ∩ A₃).card : ℝ) := by
    exact_mod_cast three_finsets_card_inter_sum A₁ A₂ A₃
  have hinter_eq : ∀ a b : V, Finset.univ.filter (D.Adj a) ∩ Finset.univ.filter (D.Adj b) =
      Finset.univ.filter fun x ↦ D.Adj a x ∧ D.Adj b x := fun a b ↦ by ext x; simp
  by_cases hA12 : ε * (Fintype.card V : ℝ) ≤ ((A₁ ∩ A₂).card : ℝ)
  · exact ⟨u₁, u₂, h12, .inl ⟨rfl, rfl⟩, by rwa [← hinter_eq u₁ u₂]⟩
  · by_cases hA23 : ε * (Fintype.card V : ℝ) ≤ ((A₂ ∩ A₃).card : ℝ)
    · exact ⟨u₂, u₃, h23, .inr (.inl ⟨rfl, rfl⟩), by rwa [← hinter_eq u₂ u₃]⟩
    · exact ⟨u₁, u₃, h13, .inr (.inr ⟨rfl, rfl⟩), by rw [← hinter_eq u₁ u₃]; linarith⟩

/-- Part (i) of `lmm:og=3`: every sufficiently large loopless digraph with odd girth `3` and
`δ⁺(D) ≥ (1 / 3 + ε) |V|` contains `C''_5` (`c5TwoBack`). -/
theorem c5TwoBack_of_oddGirth_three {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ {V : Type*} [Fintype V] (D : Digraph V),
      N₀ ≤ Fintype.card V → D.IsLoopless →
      D.toSimpleGraphInclusive.oddGirth = 3 →
      (1 / 3 + ε) * (Fintype.card V : ℝ) ≤ (D.minOutDegree : ℝ) →
      c5TwoBack.ContainsCopy D := by
  refine ⟨Nat.ceil (3 / ε), fun {V} _ D hN hloop hg hdeg ↦ ?_⟩
  classical
  have h3ε : 3 ≤ ε * (Fintype.card V : ℝ) := by
    have h1 := (div_le_iff₀ hε).mp ((Nat.le_ceil _).trans (Nat.cast_le.mpr hN)); linarith
  obtain ⟨u₁, u₂, u₃, h12, h23, h13⟩ := exists_triangle_of_oddGirth_three hg
  obtain ⟨p, q, _, hcases, hpq⟩ :=
    exists_pair_commonOut_ge_of_three D hdeg u₁ u₂ u₃ h12.ne h23.ne h13.ne
  have hGpq : D.toSimpleGraphInclusive.Adj p q := by
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
  have hpair_arc : ∃ a b : V, D.Adj a b ∧
      3 ≤ (Finset.univ.filter fun x ↦ D.Adj a x ∧ D.Adj b x).card := by
    have hnat : 3 ≤ (Finset.univ.filter fun x ↦ D.Adj p x ∧ D.Adj q x).card := by
      exact_mod_cast h3ε.trans hpq
    rcases hGpq.2 with hpq_d | hqp_d
    · exact ⟨p, q, hpq_d, hnat⟩
    · refine ⟨q, p, hqp_d, ?_⟩
      rwa [show (Finset.univ.filter fun x ↦ D.Adj q x ∧ D.Adj p x) =
        Finset.univ.filter fun x ↦ D.Adj p x ∧ D.Adj q x by ext x; simp [and_comm]]
  obtain ⟨a, b, hab, hS⟩ := hpair_arc
  let S : Finset V := Finset.univ.filter fun x ↦ D.Adj a x ∧ D.Adj b x
  obtain ⟨x₁, _, x₂, _, x₃, _, hx₁₂, hx₂₃, hx₁₃⟩ := exists_three_mem (show 3 ≤ S.card from hS)
  obtain ⟨c, d, hcd, hc_cases, hc_d⟩ :=
    exists_pair_commonOut_ge_of_three D hdeg x₁ x₂ x₃ hx₁₂ hx₂₃ hx₁₃
  have hc_mem : c ∈ S := by rcases hc_cases with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> assumption
  have hd_mem : d ∈ S := by rcases hc_cases with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> assumption
  have hac := (Finset.mem_filter.mp hc_mem).2.1; have hbc := (Finset.mem_filter.mp hc_mem).2.2
  have had := (Finset.mem_filter.mp hd_mem).2.1; have hbd := (Finset.mem_filter.mp hd_mem).2.2
  let T : Finset V := Finset.univ.filter fun y ↦ D.Adj c y ∧ D.Adj d y
  obtain ⟨y, hyT, hya, hyb⟩ :=
    exists_mem_sdiff_pair a b (by exact_mod_cast h3ε.trans hc_d : 3 ≤ T.card)
  have hcy := (Finset.mem_filter.mp hyT).2.1; have hdy := (Finset.mem_filter.mp hyT).2.2
  have hnodup : ([a, b, c, y, d] : List V).Nodup :=
    nodup_five (hloop.ne_of_adj hab) (hloop.ne_of_adj hac) hya.symm
      (hloop.ne_of_adj had) (hloop.ne_of_adj hbc) hyb.symm
      (hloop.ne_of_adj hbd) (hloop.ne_of_adj hcy) hcd (hloop.ne_of_adj hdy).symm
  exact copy_c5TwoBack_of_arcs hnodup hab hbc hcy had hdy

/-- Part (ii) of `lmm:og=3`: every sufficiently large loopless digraph with odd girth `3` and
`δ⁺(D) ≥ (1 / 3 + ε) |V|` contains `C'_5` (`c5OneBack`). -/
theorem c5OneBack_of_oddGirth_three {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ {V : Type*} [Fintype V] (D : Digraph V),
      N₀ ≤ Fintype.card V → D.IsLoopless →
      D.toSimpleGraphInclusive.oddGirth = 3 →
      (1 / 3 + ε) * (Fintype.card V : ℝ) ≤ (D.minOutDegree : ℝ) →
      c5OneBack.ContainsCopy D := by
  obtain ⟨N₁, hN₁⟩ := c5TwoBack_of_oddGirth_three hε
  refine ⟨max N₁ (Nat.ceil (11 / (3 * ε))), fun {V} _ D hN hloop hg hdeg ↦ ?_⟩
  classical
  have h11 : 11 ≤ 3 * ε * (Fintype.card V : ℝ) := by
    have h1 : 11 / (3 * ε) ≤ (Fintype.card V : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right _ _).trans hN))
    have h2 := (div_le_iff₀ (by positivity : 0 < 3 * ε)).mp h1; linarith
  obtain ⟨f⟩ := hN₁ D ((le_max_left _ _).trans hN) hloop hg hdeg
  let v₁ := f 0; let v₂ := f 1; let v₃ := f 2; let v₄ := f 3; let v₅ := f 4
  have hf_adj : ∀ a b : ZMod 5, c5TwoBack.Adj a b → D.Adj (f a) (f b) := fun _ _ h ↦ f.map_adj h
  have hv12 := hf_adj 0 1
    (by rw [c5TwoBack_def, Digraph.orientedCycle_adj]; exact .inl ⟨rfl, by decide⟩)
  have hv23 := hf_adj 1 2
    (by rw [c5TwoBack_def, Digraph.orientedCycle_adj]; exact .inl ⟨rfl, by decide⟩)
  have hv34 := hf_adj 2 3
    (by rw [c5TwoBack_def, Digraph.orientedCycle_adj]; exact .inl ⟨rfl, by decide⟩)
  have hv15 := hf_adj 0 4
    (by rw [c5TwoBack_def, Digraph.orientedCycle_adj]; exact .inr ⟨rfl, by decide⟩)
  have hv54 := hf_adj 4 3
    (by rw [c5TwoBack_def, Digraph.orientedCycle_adj]; exact .inr ⟨rfl, by decide⟩)
  have hfne : ∀ a b : ZMod 5, a ≠ b → f a ≠ f b := fun a b h hab ↦ h (f.injective hab)
  let N14 : Finset V := Finset.univ.filter fun y ↦ D.Adj v₁ y ∧ D.Adj v₄ y
  by_cases hN14 : 3 ≤ N14.card
  · obtain ⟨y, hyN, hyv2, hyv3⟩ := exists_mem_sdiff_pair v₂ v₃ hN14
    have hv1y := (Finset.mem_filter.mp hyN).2.1; have hv4y := (Finset.mem_filter.mp hyN).2.2
    have hnodup : ([v₁, v₂, v₃, v₄, y] : List V).Nodup :=
      nodup_five (hfne 0 1 (by decide)) (hfne 0 2 (by decide)) (hfne 0 3 (by decide))
        (hloop.ne_of_adj hv1y) (hfne 1 2 (by decide)) (hfne 1 3 (by decide))
        hyv2.symm (hfne 2 3 (by decide)) hyv3.symm (hloop.ne_of_adj hv4y)
    exact copy_c5OneBack_of_arcs hnodup hv12 hv23 hv34 hv4y hv1y
  · have hN14_le : N14.card ≤ 2 := by omega
    let N1 := Finset.univ.filter (D.Adj v₁); let N4 := Finset.univ.filter (D.Adj v₄)
    let X := N4 \ N1; let X' := X \ {v₁}; let Y := N1 \ N4
    let Z := Finset.univ \ (X ∪ Y)
    have hdiff_lb : ∀ a b : V,
        (Finset.univ.filter (D.Adj a) ∩ Finset.univ.filter (D.Adj b)).card ≤ 2 →
        (1 / 3 + ε) * (Fintype.card V : ℝ) - 2 ≤
          (((Finset.univ.filter (D.Adj a)) \ (Finset.univ.filter (D.Adj b))).card : ℝ) := by
      intro a b hcm
      have ha := card_filter_adj_ge D hdeg a
      have hs : ((Finset.univ.filter (D.Adj a) \ Finset.univ.filter (D.Adj b)).card : ℝ) +
          ((Finset.univ.filter (D.Adj a) ∩ Finset.univ.filter (D.Adj b)).card : ℝ) =
          ((Finset.univ.filter (D.Adj a)).card : ℝ) := by
        exact_mod_cast Finset.card_sdiff_add_card_inter
          (Finset.univ.filter (D.Adj a)) (Finset.univ.filter (D.Adj b))
      have h2 : ((Finset.univ.filter (D.Adj a) ∩ Finset.univ.filter (D.Adj b)).card : ℝ) ≤ 2 :=
        Nat.cast_le.mpr hcm
      linarith
    have hX_lb : (1 / 3 + ε) * (Fintype.card V : ℝ) - 2 ≤ (X.card : ℝ) :=
      hdiff_lb v₄ v₁ (by convert hN14_le using 2; ext y; simp [N14, and_comm])
    have hY_lb : (1 / 3 + ε) * (Fintype.card V : ℝ) - 2 ≤ (Y.card : ℝ) :=
      hdiff_lb v₁ v₄ (by convert hN14_le using 2; ext y; simp [N14])
    have hXY_disj : Disjoint X Y := Finset.disjoint_left.mpr fun _ hzX hzY ↦
      (Finset.mem_sdiff.mp hzY).2 (Finset.mem_sdiff.mp hzX).1
    have hZ_ub : (Z.card : ℝ) ≤ (1 / 3 - 2 * ε) * (Fintype.card V : ℝ) + 4 := by
      have hsum : X.card + Y.card + Z.card = Fintype.card V := by
        have hc := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (X ∪ Y))
        rw [Finset.card_univ, Finset.card_union_of_disjoint hXY_disj] at hc
        dsimp only [Z]; omega
      have hcast : (X.card : ℝ) + (Y.card : ℝ) + (Z.card : ℝ) = (Fintype.card V : ℝ) := by
        exact_mod_cast hsum
      linarith
    have hX'_ne : X'.Nonempty := by
      have hle : X.card ≤ X'.card + ({v₁} : Finset V).card := Finset.card_le_card_sdiff_add_card
      have h1 : ({v₁} : Finset V).card = 1 := Finset.card_singleton v₁
      have hcast : (X.card : ℝ) ≤ (X'.card : ℝ) + 1 := by
        exact_mod_cast (by omega : X.card ≤ X'.card + 1)
      exact Finset.card_pos.mp (Nat.cast_pos.mp (by linarith : (0 : ℝ) < (X'.card : ℝ)))
    by_cases hdegX : ∀ x ∈ X', 4 ≤ (X'.filter (D.Adj x)).card
    · obtain ⟨x₁, hx₁⟩ := hX'_ne
      obtain ⟨x₂, hx₂⟩ := Finset.card_pos.mp (by have := hdegX x₁ hx₁; omega :
        0 < (X'.filter (D.Adj x₁)).card)
      have hx₂_X := (Finset.mem_filter.mp hx₂).1; have h12' := (Finset.mem_filter.mp hx₂).2
      obtain ⟨x₃, hx₃f, hne31⟩ := exists_mem_sdiff_singleton x₁
        (by have := hdegX x₂ hx₂_X; omega : 2 ≤ (X'.filter (D.Adj x₂)).card)
      have hx₃_X := (Finset.mem_filter.mp hx₃f).1; have h23' := (Finset.mem_filter.mp hx₃f).2
      obtain ⟨x₄, hx₄f, hne41, hne42⟩ := exists_mem_sdiff_pair x₁ x₂
        (by have := hdegX x₃ hx₃_X; omega : 3 ≤ (X'.filter (D.Adj x₃)).card)
      have hx₄_X := (Finset.mem_filter.mp hx₄f).1; have h34' := (Finset.mem_filter.mp hx₄f).2
      have h4_adj : ∀ z ∈ X', D.Adj v₄ z := fun z hz ↦
        (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hz).1).1).2
      have hv4x1 := h4_adj x₁ hx₁; have hv4x2 := h4_adj x₂ hx₂_X
      have hv4x3 := h4_adj x₃ hx₃_X; have hv4x4 := h4_adj x₄ hx₄_X
      have hnodup : ([v₄, x₁, x₂, x₃, x₄] : List V).Nodup :=
        nodup_five (hloop.ne_of_adj hv4x1) (hloop.ne_of_adj hv4x2)
          (hloop.ne_of_adj hv4x3) (hloop.ne_of_adj hv4x4)
          (hloop.ne_of_adj h12') hne31.symm hne41.symm
          (hloop.ne_of_adj h23') hne42.symm (hloop.ne_of_adj h34')
      exact copy_c5OneBack_of_arcs hnodup hv4x1 h12' h23' h34' hv4x4
    · push Not at hdegX
      obtain ⟨x, hxX', hx_lt⟩ := hdegX
      have hxX := (Finset.mem_sdiff.mp hxX').1
      have hxv1 : x ≠ v₁ := Finset.notMem_singleton.mp (Finset.mem_sdiff.mp hxX').2
      have hv4x : D.Adj v₄ x := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hxX).1).2
      have hxv5 : x ≠ v₅ := fun h ↦
        (Finset.mem_sdiff.mp hxX).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h ▸ hv15⟩)
      have hX_deg : (X.filter (D.Adj x)).card ≤ 4 := by
        have hsub : X.filter (D.Adj x) ⊆ (X'.filter (D.Adj x)) ∪ {v₁} := fun z hz ↦ by
          have hz' := Finset.mem_filter.mp hz
          by_cases hzv1 : z = v₁
          · exact Finset.mem_union_right _ (by simp [hzv1])
          · exact Finset.mem_union_left _
              (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hz'.1, by simp [hzv1]⟩, hz'.2⟩)
        have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
        have h1 : ({v₁} : Finset V).card = 1 := Finset.card_singleton v₁
        omega
      have hNx_sub : Finset.univ.filter (D.Adj x) ⊆
          (X.filter (D.Adj x)) ∪ ((Y \ {v₄, v₅}).filter (D.Adj x)) ∪ Z ∪ {v₄, v₅} := by
        intro y hy; have hadj := (Finset.mem_filter.mp hy).2
        by_cases hyX : y ∈ X
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨hyX, hadj⟩)))
        · by_cases hyY : y ∈ Y
          · by_cases hy45 : y = v₄ ∨ y = v₅
            · exact Finset.mem_union_right _ (by rcases hy45 with rfl | rfl <;> simp)
            · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
                (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hyY, by simp [hy45]⟩, hadj⟩)))
          · exact Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [hyX, hyY]⟩))
      have hNx_le : D.outDegree x ≤ (X.filter (D.Adj x)).card +
          ((Y \ {v₄, v₅}).filter (D.Adj x)).card + Z.card + ({v₄, v₅} : Finset V).card := by
        have h_out : D.outDegree x = (Finset.univ.filter (D.Adj x)).card := by
          convert D.outDegree_eq_card_filter x
        have h0 := Finset.card_le_card hNx_sub
        have h1 := Finset.card_union_le ((X.filter (D.Adj x)) ∪
          ((Y \ {v₄, v₅}).filter (D.Adj x)) ∪ Z) {v₄, v₅}
        have h2 := Finset.card_union_le
          ((X.filter (D.Adj x)) ∪ ((Y \ {v₄, v₅}).filter (D.Adj x))) Z
        have h3 := Finset.card_union_le (X.filter (D.Adj x)) ((Y \ {v₄, v₅}).filter (D.Adj x))
        omega
      have hY_pos : 0 < ((Y \ {v₄, v₅}).filter (D.Adj x)).card := by
        have h45 : ({v₄, v₅} : Finset V).card ≤ 2 := Finset.card_le_two
        have hx_deg : (1 / 3 + ε) * (Fintype.card V : ℝ) ≤ (D.outDegree x : ℝ) :=
          hdeg.trans (Nat.cast_le.mpr (D.minOutDegree_le x))
        have hreal : (D.outDegree x : ℝ) ≤ (4 : ℝ) +
            (((Y \ {v₄, v₅}).filter (D.Adj x)).card : ℝ) + (Z.card : ℝ) + 2 := by
          exact_mod_cast (by omega : D.outDegree x ≤
            4 + ((Y \ {v₄, v₅}).filter (D.Adj x)).card + Z.card + 2)
        exact Nat.cast_pos.mp
          (by linarith : (0 : ℝ) < (((Y \ {v₄, v₅}).filter (D.Adj x)).card : ℝ))
      obtain ⟨y, hy⟩ := Finset.card_pos.mp hY_pos
      have hyY := (Finset.mem_filter.mp hy).1; have hxy := (Finset.mem_filter.mp hy).2
      have hynot := (Finset.mem_sdiff.mp hyY).2
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hynot
      have hv1y : D.Adj v₁ y :=
        (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hyY).1).1).2
      have hnodup : ([v₁, v₅, v₄, x, y] : List V).Nodup :=
        nodup_five (hfne 0 4 (by decide)) (hfne 0 3 (by decide)) hxv1.symm
          (hloop.ne_of_adj hv1y) (hfne 4 3 (by decide)) hxv5.symm (Ne.symm hynot.2)
          (hloop.ne_of_adj hv4x) (Ne.symm hynot.1) (hloop.ne_of_adj hxy)
      exact copy_c5OneBack_of_arcs hnodup hv15 hv54 hv4x hxy hv1y

private lemma exists_arc_commonOut_le_two {V : Type*} [Fintype V] (D : Digraph V)
    [DecidableRel D.Adj] (hloop : D.IsLoopless) (hpos : 1 ≤ D.minOutDegree) [Nonempty V]
    (hfree : c5TwoSinkTwoSource.IsFree D) :
    ∃ u₁ u₂ : V, D.Adj u₁ u₂ ∧
      (Finset.univ.filter fun x ↦ D.Adj u₁ x ∧ D.Adj u₂ x).card ≤ 2 := by
  by_contra hno; push Not at hno
  obtain ⟨u⟩ := ‹Nonempty V›
  have hu_deg : 0 < (Finset.univ.filter (D.Adj u)).card := by
    rw [← D.outDegree_eq_card_filter u]
    exact Nat.lt_of_lt_of_le Nat.zero_lt_one (hpos.trans (D.minOutDegree_le u))
  obtain ⟨v, hv⟩ := Finset.card_pos.mp hu_deg
  have huv : D.Adj u v := (Finset.mem_filter.mp hv).2
  let S1 := Finset.univ.filter fun x ↦ D.Adj u x ∧ D.Adj v x
  have hS1 : 2 < S1.card := by convert hno u v huv
  obtain ⟨A, hA, C, hC, hAC⟩ := exists_two_mem (by omega : 2 ≤ S1.card)
  have huA := (Finset.mem_filter.mp hA).2.1; have hvA := (Finset.mem_filter.mp hA).2.2
  have huC := (Finset.mem_filter.mp hC).2.1; have hvC := (Finset.mem_filter.mp hC).2.2
  let S2 := Finset.univ.filter fun x ↦ D.Adj v x ∧ D.Adj C x
  obtain ⟨E, hES2, hEu, hEA⟩ := exists_mem_sdiff_pair u A (hno v C hvC : 3 ≤ S2.card)
  have hvE := (Finset.mem_filter.mp hES2).2.1; have hCE := (Finset.mem_filter.mp hES2).2.2
  have hnodup : ([u, C, E, v, A] : List V).Nodup :=
    nodup_five (hloop.ne_of_adj huC) hEu.symm (hloop.ne_of_adj huv) (hloop.ne_of_adj huA)
      (hloop.ne_of_adj hCE) (hloop.ne_of_adj hvC).symm hAC.symm
      (hloop.ne_of_adj hvE).symm hEA (hloop.ne_of_adj hvA)
  exact hfree (copy_c5TwoSinkTwoSource_of_arcs hnodup huC hCE hvE hvA huA)

private lemma cl_zero_eps {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V)
    [DecidableRel D.Adj] (hloop : D.IsLoopless) {ε₀ : ℝ}
    (hdeg : (1 / 3 + ε₀) * (Fintype.card V : ℝ) ≤ (D.minOutDegree : ℝ))
    (h9 : 9 ≤ 3 * ε₀ * (Fintype.card V : ℝ))
    {u₁ u₂ : V} (hu12 : D.Adj u₁ u₂) {U₁ U₂ U₃ : Finset V}
    (hU1_sub : ∀ x ∈ U₁, D.Adj u₁ x ∧ ¬ D.Adj u₂ x ∧ x ≠ u₂)
    (hU2_sub : ∀ x ∈ U₂, D.Adj u₂ x ∧ ¬ D.Adj u₁ x ∧ x ≠ u₁)
    (hU_disj : Disjoint U₁ U₂)
    (hU3_def : U₃ = Finset.univ \ (U₁ ∪ U₂ ∪ {u₁, u₂}))
    (hU3_ub : (U₃.card : ℝ) ≤ (1 / 3 - 2 * ε₀) * (Fintype.card V : ℝ) + 4)
    (hfree : c5TwoSinkTwoSource.IsFree D)
    {w : V} (hw1 : w ≠ u₁) (hw2 : w ≠ u₂) :
    ((Finset.univ.filter (D.Adj w) ∩ U₁).Nonempty ↔
      ¬ (Finset.univ.filter (D.Adj w) ∩ U₂).Nonempty) ∧
    ((Finset.univ.filter (D.Adj w) ∩ U₁).Nonempty →
      3 * ε₀ * (Fintype.card V : ℝ) - 6 ≤
        ((Finset.univ.filter (D.Adj w) ∩ U₁).card : ℝ)) ∧
    ((Finset.univ.filter (D.Adj w) ∩ U₂).Nonempty →
      3 * ε₀ * (Fintype.card V : ℝ) - 6 ≤
        ((Finset.univ.filter (D.Adj w) ∩ U₂).card : ℝ)) := by
  have hnot_both : ¬ ((Finset.univ.filter (D.Adj w) ∩ U₁).Nonempty ∧
      (Finset.univ.filter (D.Adj w) ∩ U₂).Nonempty) := by
    rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
    have hx1 := (Finset.mem_filter.mp (Finset.mem_inter.mp hx).1).2
    have hxU := (Finset.mem_inter.mp hx).2
    have hy1 := (Finset.mem_filter.mp (Finset.mem_inter.mp hy).1).2
    have hyU := (Finset.mem_inter.mp hy).2
    have hxy : x ≠ y := fun h ↦ Finset.disjoint_left.mp hU_disj hxU (h ▸ hyU)
    have hnodup : ([u₁, u₂, y, w, x] : List V).Nodup :=
      nodup_five (hloop.ne_of_adj hu12) (hU2_sub y hyU).2.2.symm hw1.symm
        (hloop.ne_of_adj (hU1_sub x hxU).1) (hloop.ne_of_adj (hU2_sub y hyU).1) hw2.symm
        (hU1_sub x hxU).2.2.symm (hloop.ne_of_adj hy1).symm hxy.symm (hloop.ne_of_adj hx1)
    exact hfree (copy_c5TwoSinkTwoSource_of_arcs hnodup hu12 (hU2_sub y hyU).1 hy1 hx1
      (hU1_sub x hxU).1)
  have hlb_side : ∀ (Ua Ub : Finset V),
      (∀ z : V, z ∉ Ua → z ∉ Ub → z ≠ u₁ → z ≠ u₂ → z ∈ U₃) →
      ¬ (Finset.univ.filter (D.Adj w) ∩ Ub).Nonempty →
      3 * ε₀ * (Fintype.card V : ℝ) - 6 ≤ ((Finset.univ.filter (D.Adj w) ∩ Ua).card : ℝ) := by
    intro Ua Ub hcov3 hbot
    have hsub : Finset.univ.filter (D.Adj w) ⊆
        (Finset.univ.filter (D.Adj w) ∩ Ua) ∪ U₃ ∪ {u₁, u₂} := by
      intro z hz; have hzb : z ∉ Ub := fun hb ↦ hbot ⟨z, Finset.mem_inter.mpr ⟨hz, hb⟩⟩
      by_cases hza : z ∈ Ua
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hz, hza⟩))
      · by_cases hz12 : z = u₁ ∨ z = u₂
        · exact Finset.mem_union_right _ (by rcases hz12 with rfl | rfl <;> simp)
        · rw [not_or] at hz12
          exact Finset.mem_union_left _ (Finset.mem_union_right _ (hcov3 z hza hzb hz12.1 hz12.2))
    have hc1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hc2 := Finset.card_union_le (Finset.univ.filter (D.Adj w) ∩ Ua) U₃
    have h12 : ({u₁, u₂} : Finset V).card ≤ 2 := Finset.card_le_two
    have hw_deg := card_filter_adj_ge D hdeg w
    have hreal : ((Finset.univ.filter (D.Adj w)).card : ℝ) ≤
        ((Finset.univ.filter (D.Adj w) ∩ Ua).card : ℝ) + (U₃.card : ℝ) + 2 := by
      exact_mod_cast (by omega : (Finset.univ.filter (D.Adj w)).card ≤
        (Finset.univ.filter (D.Adj w) ∩ Ua).card + U₃.card + 2)
    linarith
  have hcov1 : ∀ z : V, z ∉ U₁ → z ∉ U₂ → z ≠ u₁ → z ≠ u₂ → z ∈ U₃ := fun z hz1 hz2 h1 h2 ↦ by
    rw [hU3_def]; exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [hz1, hz2, h1, h2]⟩
  have h_either : (Finset.univ.filter (D.Adj w) ∩ U₁).Nonempty ∨
      (Finset.univ.filter (D.Adj w) ∩ U₂).Nonempty := by
    by_contra hnone; rw [not_or] at hnone
    have h1 := hlb_side U₁ U₂ hcov1 hnone.2
    have h0 : (Finset.univ.filter (D.Adj w) ∩ U₁).card = 0 :=
      Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hnone.1)
    rw [h0, Nat.cast_zero] at h1; linarith
  refine ⟨⟨fun h1 h2 ↦ hnot_both ⟨h1, h2⟩, fun h2 ↦ h_either.resolve_right h2⟩,
    fun h1 ↦ hlb_side U₁ U₂ hcov1 (fun h2 ↦ hnot_both ⟨h1, h2⟩),
    fun h2 ↦ hlb_side U₂ U₁ (fun z hz2 hz1 ↦ hcov1 z hz1 hz2) (fun h1 ↦ hnot_both ⟨h1, h2⟩)⟩

private lemma cl_odd_even_sym {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V)
    [DecidableRel D.Adj] (hloop : D.IsLoopless) {ε₀ : ℝ} (h9 : 9 ≤ 3 * ε₀ * (Fintype.card V : ℝ))
    (u_b : V) (U_b : Finset V) (hUb_sub : ∀ x ∈ U_b, D.Adj u_b x)
    (hfree : c5TwoSinkTwoSource.IsFree D)
    {w w' : V} (hw'b : w' ≠ u_b) (hwb : w ≠ u_b) (hww' : D.toSimpleGraphInclusive.Adj w w')
    (hw_lb : 3 * ε₀ * (Fintype.card V : ℝ) - 6 ≤ ((Finset.univ.filter (D.Adj w) ∩ U_b).card : ℝ))
    (hw'_lb : (Finset.univ.filter (D.Adj w') ∩ U_b).Nonempty →
      3 * ε₀ * (Fintype.card V : ℝ) - 6 ≤ ((Finset.univ.filter (D.Adj w') ∩ U_b).card : ℝ)) :
    ¬ (Finset.univ.filter (D.Adj w') ∩ U_b).Nonempty := by
  intro hw'_ne
  have hw'_card := hw'_lb hw'_ne
  have hy3 : 3 ≤ (Finset.univ.filter (D.Adj w') ∩ U_b).card := by
    exact_mod_cast (by linarith : (3 : ℝ) ≤ ((Finset.univ.filter (D.Adj w') ∩ U_b).card : ℝ))
  obtain ⟨y, hy_inter, hyw⟩ := exists_mem_sdiff_singleton w
    (by omega : 2 ≤ (Finset.univ.filter (D.Adj w') ∩ U_b).card)
  have hy_adj := (Finset.mem_filter.mp (Finset.mem_inter.mp hy_inter).1).2
  have hyUb := (Finset.mem_inter.mp hy_inter).2
  have hx3 : 3 ≤ (Finset.univ.filter (D.Adj w) ∩ U_b).card := by
    exact_mod_cast (by linarith : (3 : ℝ) ≤ ((Finset.univ.filter (D.Adj w) ∩ U_b).card : ℝ))
  obtain ⟨x, hx_inter, hxy, hxw'⟩ := exists_mem_sdiff_pair y w' hx3
  have hx_adj := (Finset.mem_filter.mp (Finset.mem_inter.mp hx_inter).1).2
  have hxUb := (Finset.mem_inter.mp hx_inter).2
  rcases hww'.2 with hdir | hdir
  · have hnodup : ([w, w', y, u_b, x] : List V).Nodup :=
      nodup_five hww'.ne hyw.symm hwb (hloop.ne_of_adj hx_adj)
        (hloop.ne_of_adj hy_adj) hw'b hxw'.symm
        (hloop.ne_of_adj (hUb_sub y hyUb)).symm hxy.symm (hloop.ne_of_adj (hUb_sub x hxUb))
    exact hfree (copy_c5TwoSinkTwoSource_of_arcs hnodup hdir hy_adj
      (hUb_sub y hyUb) (hUb_sub x hxUb) hx_adj)
  · have hnodup : ([w', w, x, u_b, y] : List V).Nodup :=
      nodup_five hww'.ne.symm hxw'.symm hw'b (hloop.ne_of_adj hy_adj)
        (hloop.ne_of_adj hx_adj) hwb hyw.symm
        (hloop.ne_of_adj (hUb_sub x hxUb)).symm hxy (hloop.ne_of_adj (hUb_sub y hyUb))
    exact hfree (copy_c5TwoSinkTwoSource_of_arcs hnodup hdir hx_adj
      (hUb_sub x hxUb) (hUb_sub y hyUb) hy_adj)

private lemma cl_connect_to_u_sym {V : Type u} [Fintype V] [DecidableEq V] (D : Digraph V)
    [DecidableRel D.Adj] (hloop : D.IsLoopless) {ε₀ : ℝ} (hε₀0 : 0 < ε₀) (hε₀4 : ε₀ ≤ 1 / 4)
    (hdeg : (1 / 3 + ε₀) * (Fintype.card V : ℝ) ≤ (D.minOutDegree : ℝ))
    (h21 : 21 ≤ 5 * ε₀ * (Fintype.card V : ℝ)) (N_c5 : ℕ)
    (hN_c5 : ∀ {W : Type u} [Fintype W] (E : Digraph W),
      N_c5 ≤ Fintype.card W → E.IsLoopless →
      (1 / 2 + ε₀) * (Fintype.card W : ℝ) ≤ (E.minOutDegree : ℝ) →
      c5TwoSinkTwoSource.ContainsCopy E)
    (h3N : 3 * N_c5 ≤ Fintype.card V) (hfree : c5TwoSinkTwoSource.IsFree D)
    (u_a u_b : V) (U_a U_b : Finset V)
    (hUa_sub : ∀ z ∈ U_a, D.Adj u_a z ∧ ¬ D.Adj u_b z ∧ z ≠ u_b)
    (hUb_sub : ∀ z ∈ U_b, D.Adj u_b z)
    (hUa_lb : (1 / 3 + ε₀) * (Fintype.card V : ℝ) - 3 ≤ (U_a.card : ℝ))
    (hUb_lb : (1 / 3 + ε₀) * (Fintype.card V : ℝ) - 3 ≤ (U_b.card : ℝ))
    (hcl0 : ∀ z : V, z ≠ u_a → z ≠ u_b →
      ((Finset.univ.filter (D.Adj z) ∩ U_a).Nonempty →
        ¬ (Finset.univ.filter (D.Adj z) ∩ U_b).Nonempty ∧
          3 * ε₀ * (Fintype.card V : ℝ) - 6 ≤
            ((Finset.univ.filter (D.Adj z) ∩ U_a).card : ℝ)))
    {w : V} (hwu : D.toSimpleGraphInclusive.Adj w u_a) :
    ¬ (Finset.univ.filter (D.Adj w) ∩ U_a).Nonempty := by
  by_cases hwb : w = u_b
  · subst hwb; rintro ⟨z, hz⟩
    exact (hUa_sub z (Finset.mem_inter.mp hz).2).2.1
      (Finset.mem_filter.mp (Finset.mem_inter.mp hz).1).2
  · have hwa : w ≠ u_a := hwu.ne
    intro hw_ne
    have h9 : 9 ≤ 3 * ε₀ * (Fintype.card V : ℝ) := by linarith
    have hw_none : ∀ w' : V, w' ≠ u_a → w' ≠ u_b → w' ≠ w →
        ¬ (Finset.univ.filter (D.Adj w') ∩ U_a).Nonempty := by
      intro w' hw'a hw'b hw'w hw'_ne
      have hw_not_b := (hcl0 w hwa hwb hw_ne).1
      have hw'_not_b := (hcl0 w' hw'a hw'b hw'_ne).1
      have hw'_lb := (hcl0 w' hw'a hw'b hw'_ne).2
      let Aw := Finset.univ.filter (D.Adj w); let Aw' := Finset.univ.filter (D.Adj w')
      have hsub : Aw ∪ Aw' ⊆ Finset.univ \ U_b := fun z hz ↦
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hzU ↦ by
          rcases Finset.mem_union.mp hz with hzw | hzw'
          · exact hw_not_b ⟨z, Finset.mem_inter.mpr ⟨hzw, hzU⟩⟩
          · exact hw'_not_b ⟨z, Finset.mem_inter.mpr ⟨hzw', hzU⟩⟩⟩
      have hU_compl : ((Finset.univ \ U_b).card : ℝ) ≤
          (2 / 3 - ε₀) * (Fintype.card V : ℝ) + 3 := by
        have h1 : (Finset.univ \ U_b).card + U_b.card = Fintype.card V :=
          (Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _)).trans Finset.card_univ
        have hcast : ((Finset.univ \ U_b).card : ℝ) + (U_b.card : ℝ) = (Fintype.card V : ℝ) := by
          exact_mod_cast h1
        linarith
      have hAw_lb := card_filter_adj_ge D hdeg w; have hAw'_lb := card_filter_adj_ge D hdeg w'
      have hinter_lb : 3 * ε₀ * (Fintype.card V : ℝ) - 3 ≤ ((Aw ∩ Aw').card : ℝ) := by
        have hcu := Finset.card_union_add_card_inter Aw Aw'
        have hunion := Finset.card_le_card hsub
        have h1 : (Aw.card : ℝ) + (Aw'.card : ℝ) ≤
            ((Finset.univ \ U_b).card : ℝ) + ((Aw ∩ Aw').card : ℝ) := by
          exact_mod_cast (by omega :
            Aw.card + Aw'.card ≤ (Finset.univ \ U_b).card + (Aw ∩ Aw').card)
        linarith
      have hy3 : 3 ≤ (Aw' ∩ U_a).card := by
        exact_mod_cast (by linarith : (3 : ℝ) ≤ ((Aw' ∩ U_a).card : ℝ))
      obtain ⟨y, hy_inter, hyw⟩ := exists_mem_sdiff_singleton w (by omega : 2 ≤ (Aw' ∩ U_a).card)
      have hy_adj := (Finset.mem_filter.mp (Finset.mem_inter.mp hy_inter).1).2
      have hyUa := (Finset.mem_inter.mp hy_inter).2
      have hx3 : 3 ≤ (Aw ∩ Aw').card := by
        exact_mod_cast (by linarith : (3 : ℝ) ≤ ((Aw ∩ Aw').card : ℝ))
      obtain ⟨x, hx_inter, hxua, hxy⟩ := exists_mem_sdiff_pair u_a y hx3
      have hwx := (Finset.mem_filter.mp (Finset.mem_inter.mp hx_inter).1).2
      have hw'x := (Finset.mem_filter.mp (Finset.mem_inter.mp hx_inter).2).2
      have hua_y := (hUa_sub y hyUa).1
      rcases hwu.2 with hdwu | hduw
      · have hnodup : ([w, u_a, y, w', x] : List V).Nodup :=
          nodup_five hwa hyw.symm hw'w.symm (hloop.ne_of_adj hwx)
            (hloop.ne_of_adj hua_y) hw'a.symm hxua.symm
            (hloop.ne_of_adj hy_adj).symm hxy.symm (hloop.ne_of_adj hw'x)
        exact hfree (copy_c5TwoSinkTwoSource_of_arcs hnodup hdwu hua_y hy_adj hw'x hwx)
      · have hnodup : ([u_a, w, x, w', y] : List V).Nodup :=
          nodup_five hwa.symm hxua.symm hw'a.symm (hloop.ne_of_adj hua_y)
            (hloop.ne_of_adj hwx) hw'w.symm hyw.symm
            (hloop.ne_of_adj hw'x).symm hxy (hloop.ne_of_adj hy_adj)
        exact hfree (copy_c5TwoSinkTwoSource_of_arcs hnodup hduw hwx hw'x hy_adj hua_y)
    let S₁ : Finset V := Finset.univ \ (insert u_a (insert w U_a))
    let D₁ : Digraph (S₁ : Set V) := D.induce (S₁ : Set V)
    have hua_not_Ua : u_a ∉ U_a := fun hu ↦ hloop.not_adj_self u_a (hUa_sub u_a hu).1
    have hS1_ub : (S₁.card : ℝ) ≤ (2 / 3 - ε₀) * (Fintype.card V : ℝ) + 2 := by
      have hcard_ins : U_a.card + 1 ≤ (insert u_a (insert w U_a)).card := by
        rw [← Finset.card_insert_of_notMem hua_not_Ua]
        exact Finset.card_le_card (Finset.insert_subset_insert u_a (Finset.subset_insert w U_a))
      have hsum : (insert u_a (insert w U_a)).card + S₁.card = Fintype.card V := by
        rw [← Finset.card_univ, add_comm]
        exact Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _)
      have hcast : ((insert u_a (insert w U_a)).card : ℝ) + (S₁.card : ℝ) =
          (Fintype.card V : ℝ) := by exact_mod_cast hsum
      have h1 : (U_a.card : ℝ) + 1 ≤ ((insert u_a (insert w U_a)).card : ℝ) := by
        exact_mod_cast hcard_ins
      linarith
    have hS1_lb : (Fintype.card V : ℝ) / 3 ≤ (S₁.card : ℝ) := by
      have hsub : (Finset.univ.filter (D.Adj u_b)) \ {u_a, w} ⊆ S₁ := fun z hz ↦ by
        have hzf := Finset.mem_sdiff.mp hz; have hznot := hzf.2
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hznot
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hmem ↦ ?_⟩
        simp only [Finset.mem_insert] at hmem
        rcases hmem with rfl | rfl | hzU
        · exact hznot.1 rfl
        · exact hznot.2 rfl
        · exact (hUa_sub z hzU).2.1 (Finset.mem_filter.mp hzf.1).2
      have hle := Finset.card_le_card hsub
      have hsdiff := Finset.card_le_card_sdiff_add_card
        (s := Finset.univ.filter (D.Adj u_b)) (t := {u_a, w})
      have h2 : ({u_a, w} : Finset V).card ≤ 2 := Finset.card_le_two
      have hub_deg := card_filter_adj_ge D hdeg u_b
      have hcast : ((Finset.univ.filter (D.Adj u_b)).card : ℝ) ≤ (S₁.card : ℝ) + 2 := by
        exact_mod_cast (by omega : (Finset.univ.filter (D.Adj u_b)).card ≤ S₁.card + 2)
      linarith
    have hS1_card_eq : Fintype.card (S₁ : Set V) = S₁.card := Fintype.card_coe S₁
    have hS1_ge_Nc5 : N_c5 ≤ Fintype.card (S₁ : Set V) := by
      rw [hS1_card_eq]
      have h3 : (3 : ℝ) * (N_c5 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast h3N
      exact_mod_cast (by linarith : (N_c5 : ℝ) ≤ (S₁.card : ℝ))
    have hS1_ne : Nonempty (S₁ : Set V) := Finset.Nonempty.coe_sort
      (Finset.card_pos.mp (Nat.cast_pos.mp (by linarith : (0 : ℝ) < S₁.card)))
    have : DecidableRel D₁.Adj :=
      fun a b ↦ decidable_of_iff (D.Adj a.1 b.1) Digraph.induce_adj.symm
    have hD_min2 : 2 ≤ D.minOutDegree := by
      exact_mod_cast (by linarith : (2 : ℝ) ≤ D.minOutDegree)
    have hD1_min : D.minOutDegree - 2 ≤ D₁.minOutDegree := by
      rw [Digraph.le_minOutDegree_iff]
      rintro ⟨v, hv⟩
      have hv_not := (Finset.mem_sdiff.mp (Finset.mem_coe.mp hv)).2
      simp only [Finset.mem_insert, not_or] at hv_not
      have hv_no_Ua : ∀ z ∈ U_a, ¬ D.Adj v z := fun z hzU hvz ↦ by
        by_cases hvb : v = u_b
        · subst hvb; exact (hUa_sub z hzU).2.1 hvz
        · exact hw_none v hv_not.1 hvb hv_not.2.1 ⟨z, Finset.mem_inter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvz⟩, hzU⟩⟩
      have hsub : Finset.univ.filter (D.Adj v) ⊆ (S₁.filter (D.Adj v)) ∪ {u_a, w} := fun z hz ↦ by
        have hvz := (Finset.mem_filter.mp hz).2
        by_cases hza : z = u_a
        · exact Finset.mem_union_right _ (by simp [hza])
        · by_cases hzw : z = w
          · exact Finset.mem_union_right _ (by simp [hzw])
          · have hzUa : z ∉ U_a := fun hzU ↦ hv_no_Ua z hzU hvz
            exact Finset.mem_union_left _ (Finset.mem_filter.mpr
              ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [hza, hzw, hzUa]⟩, hvz⟩)
      have hD1_out : (S₁.filter (D.Adj v)).card = D₁.outDegree ⟨v, hv⟩ := by
        rw [Digraph.outDegree_eq_card_filter]
        refine Finset.card_bij
          (fun z hz ↦ ⟨z, Finset.mem_coe.mpr (Finset.mem_filter.mp hz).1⟩)
          (fun z hz ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            Digraph.induce_adj.mpr (Finset.mem_filter.mp hz).2⟩)
          (fun _ _ _ _ hab ↦ congrArg Subtype.val hab)
          (fun ⟨z, hz⟩ hzm ↦ ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_coe.mp hz,
            Digraph.induce_adj.mp (Finset.mem_filter.mp hzm).2⟩, Subtype.ext rfl⟩)
      have hout_le := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have h2 : ({u_a, w} : Finset V).card ≤ 2 := Finset.card_le_two
      rw [← D.outDegree_eq_card_filter v] at hout_le
      have hmv := D.minOutDegree_le v; omega
    have hD1_deg : (1 / 2 + ε₀) * (Fintype.card (S₁ : Set V) : ℝ) ≤ (D₁.minOutDegree : ℝ) := by
      rw [hS1_card_eq]
      have h1 : (1 / 2 + ε₀) * (S₁.card : ℝ) ≤
          (1 / 2 + ε₀) * ((2 / 3 - ε₀) * (Fintype.card V : ℝ) + 2) :=
        mul_le_mul_of_nonneg_left hS1_ub (by linarith)
      have hsq : 0 ≤ ε₀ * ε₀ * (Fintype.card V : ℝ) :=
        mul_nonneg (mul_nonneg hε₀0.le hε₀0.le) (Nat.cast_nonneg _)
      have h2 : (1 / 2 + ε₀) * ((2 / 3 - ε₀) * (Fintype.card V : ℝ) + 2) ≤
          (1 / 3 + ε₀ / 6) * (Fintype.card V : ℝ) + 3 / 2 := by nlinarith
      have h4 : (D.minOutDegree : ℝ) - 2 ≤ (D₁.minOutDegree : ℝ) := by
        have hcast : ((D.minOutDegree - 2 : ℕ) : ℝ) ≤ (D₁.minOutDegree : ℝ) :=
          Nat.cast_le.mpr hD1_min
        rwa [Nat.cast_sub hD_min2, Nat.cast_ofNat] at hcast
      linarith
    exact hfree ((hN_c5 D₁ hS1_ge_Nc5 (hloop.induce _) hD1_deg).trans
      ⟨Digraph.Copy.induce D (S₁ : Set V)⟩)

private lemma isBipartite_induce_compl_u1_u2 {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) [DecidableRel D.Adj] (u₁ u₂ : V) (U₁ U₂ : Finset V)
    (hcl0 : ∀ w : V, w ≠ u₁ → w ≠ u₂ →
      ((Finset.univ.filter (D.Adj w) ∩ U₁).Nonempty ↔
        ¬ (Finset.univ.filter (D.Adj w) ∩ U₂).Nonempty))
    (hodd12 : ∀ w w' : V, w ≠ u₁ → w ≠ u₂ → w' ≠ u₁ → w' ≠ u₂ →
      D.toSimpleGraphInclusive.Adj w w' →
      ¬ (Finset.univ.filter (D.Adj w) ∩ U₁).Nonempty →
      ¬ (Finset.univ.filter (D.Adj w') ∩ U₂).Nonempty)
    (hodd21 : ∀ w w' : V, w ≠ u₁ → w ≠ u₂ → w' ≠ u₁ → w' ≠ u₂ →
      D.toSimpleGraphInclusive.Adj w w' →
      ¬ (Finset.univ.filter (D.Adj w) ∩ U₂).Nonempty →
      ¬ (Finset.univ.filter (D.Adj w') ∩ U₁).Nonempty) :
    (D.toSimpleGraphInclusive.induce (({u₁, u₂} : Set V)ᶜ)).IsBipartite := by
  classical
  let col : ↑(({u₁, u₂} : Set V)ᶜ) → Fin 2 := fun w ↦
    if (Finset.univ.filter (D.Adj w.1) ∩ U₁).Nonempty then 0 else 1
  refine ⟨SimpleGraph.Coloring.mk col ?_⟩
  rintro ⟨w, hw⟩ ⟨w', hw'⟩ hww'
  simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hw hw'
  rw [SimpleGraph.induce_adj] at hww'; dsimp only [col]
  by_cases h1 : (Finset.univ.filter (D.Adj w) ∩ U₁).Nonempty <;>
    by_cases h2 : (Finset.univ.filter (D.Adj w') ∩ U₁).Nonempty <;>
    simp only [h1, h2, ↓reduceIte]
  · exact absurd h2 (hodd21 w w' hw.1 hw.2 hw'.1 hw'.2 hww' ((hcl0 w hw.1 hw.2).mp h1))
  · decide
  · decide
  · exact absurd ((hcl0 w' hw'.1 hw'.2).mpr (hodd12 w w' hw.1 hw.2 hw'.1 hw'.2 hww' h1)) h2

/-- Part (iii) of `lmm:og=3`: every sufficiently large loopless digraph with odd girth `3` and
`δ⁺(D) ≥ (1 / 3 + ε) |V|` contains `C'''_5` (`c5TwoSinkTwoSource`). -/
theorem c5TwoSinkTwoSource_of_oddGirth_three {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ {V : Type u} [Fintype V] (D : Digraph V),
      N₀ ≤ Fintype.card V → D.IsLoopless →
      D.toSimpleGraphInclusive.oddGirth = 3 →
      (1 / 3 + ε) * (Fintype.card V : ℝ) ≤ (D.minOutDegree : ℝ) →
      c5TwoSinkTwoSource.ContainsCopy D := by
  let ε₀ : ℝ := min ε (1 / 4)
  have hε₀0 : 0 < ε₀ := lt_min hε (by norm_num)
  have hε₀4 : ε₀ ≤ 1 / 4 := min_le_right _ _
  have hε₀_le : ε₀ ≤ ε := min_le_left _ _
  obtain ⟨N_c5, hN_c5⟩ := containsCopy_orientedCycle_of_minOutDegree.{u}
    (ε := ε₀) hε₀0 (by linarith) (k := 5) (by omega)
  have hN_c5_copy : ∀ {W : Type u} [Fintype W] (E : Digraph W),
      N_c5 ≤ Fintype.card W → E.IsLoopless →
      (1 / 2 + ε₀) * (Fintype.card W : ℝ) ≤ (E.minOutDegree : ℝ) →
      c5TwoSinkTwoSource.ContainsCopy E := fun E hNW hEloop hEdeg ↦ by
    rw [c5TwoSinkTwoSource_def]; exact hN_c5 E hNW hEloop hEdeg _
  refine ⟨max (max 6 (3 * N_c5)) (Nat.ceil (21 / (5 * ε₀))), fun {V} _ D hN hloop hg hdeg ↦ ?_⟩
  classical
  have hN6 : 6 ≤ Fintype.card V := (le_max_left _ _).trans ((le_max_left _ _).trans hN)
  have h3N : 3 * N_c5 ≤ Fintype.card V := (le_max_right _ _).trans ((le_max_left _ _).trans hN)
  have h21 : 21 ≤ 5 * ε₀ * (Fintype.card V : ℝ) := by
    have h1 : 21 / (5 * ε₀) ≤ (Fintype.card V : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right _ _).trans hN))
    have h2 := (div_le_iff₀ (by positivity : 0 < 5 * ε₀)).mp h1; linarith
  have h9 : 9 ≤ 3 * ε₀ * (Fintype.card V : ℝ) := by linarith
  have hdeg0 : (1 / 3 + ε₀) * (Fintype.card V : ℝ) ≤ (D.minOutDegree : ℝ) :=
    (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)).trans hdeg
  by_contra hfree
  change c5TwoSinkTwoSource.IsFree D at hfree
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hmin1 : 1 ≤ D.minOutDegree := by exact_mod_cast (by linarith : (1 : ℝ) ≤ D.minOutDegree)
  obtain ⟨u₁, u₂, hu12, hcommon⟩ := exists_arc_commonOut_le_two D hloop hmin1 hfree
  have hu12_ne : u₁ ≠ u₂ := hloop.ne_of_adj hu12
  let N1 := Finset.univ.filter (D.Adj u₁); let N2 := Finset.univ.filter (D.Adj u₂)
  let U₁ := N1 \ (insert u₂ N2); let U₂ := N2 \ (insert u₁ N1)
  let U₃ := Finset.univ \ (U₁ ∪ U₂ ∪ {u₁, u₂})
  have hU_sub : ∀ a b : V,
      ∀ x ∈ Finset.univ.filter (D.Adj a) \ insert b (Finset.univ.filter (D.Adj b)),
      D.Adj a x ∧ ¬ D.Adj b x ∧ x ≠ b := fun a b x hx ↦ by
    have hxm := Finset.mem_sdiff.mp hx; have hxnot := hxm.2
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hxnot
    exact ⟨(Finset.mem_filter.mp hxm.1).2, hxnot.2, hxnot.1⟩
  have hU1_sub := hU_sub u₁ u₂; have hU2_sub := hU_sub u₂ u₁
  have hU_disj : Disjoint U₁ U₂ :=
    Finset.disjoint_left.mpr fun x hx1 hx2 ↦ (hU2_sub x hx2).2.1 (hU1_sub x hx1).1
  have hU_lb : ∀ a b : V, (Finset.univ.filter fun x ↦ D.Adj a x ∧ D.Adj b x).card ≤ 2 →
      (1 / 3 + ε₀) * (Fintype.card V : ℝ) - 3 ≤
        ((Finset.univ.filter (D.Adj a) \ insert b (Finset.univ.filter (D.Adj b))).card : ℝ) := by
    intro a b hcm
    let Na := Finset.univ.filter (D.Adj a); let Nb := Finset.univ.filter (D.Adj b)
    have hsub : Na ⊆ (Na \ insert b Nb) ∪
        (Finset.univ.filter fun x ↦ D.Adj a x ∧ D.Adj b x) ∪ {b} := fun x hx ↦ by
      by_cases hxb : x = b
      · exact Finset.mem_union_right _ (by simp [hxb])
      · by_cases hxab : D.Adj b x
        · exact Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2, hxab⟩))
        · exact Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_sdiff.mpr ⟨hx, by simp [Nb, hxb, hxab]⟩))
    have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have h2 := Finset.card_union_le (Na \ insert b Nb)
      (Finset.univ.filter fun x ↦ D.Adj a x ∧ D.Adj b x)
    have h1 : ({b} : Finset V).card = 1 := Finset.card_singleton b
    have hdega := card_filter_adj_ge D hdeg0 a
    have hcast : (Na.card : ℝ) ≤ ((Na \ insert b Nb).card : ℝ) + 3 := by
      exact_mod_cast (by omega : Na.card ≤ (Na \ insert b Nb).card + 3)
    linarith
  have hU1_lb : (1 / 3 + ε₀) * (Fintype.card V : ℝ) - 3 ≤ (U₁.card : ℝ) := hU_lb u₁ u₂ hcommon
  have hU2_lb : (1 / 3 + ε₀) * (Fintype.card V : ℝ) - 3 ≤ (U₂.card : ℝ) := hU_lb u₂ u₁ (by
    rwa [show (Finset.univ.filter fun x ↦ D.Adj u₂ x ∧ D.Adj u₁ x) =
      Finset.univ.filter fun x ↦ D.Adj u₁ x ∧ D.Adj u₂ x by ext x; simp [and_comm]])
  have hU3_ub : (U₃.card : ℝ) ≤ (1 / 3 - 2 * ε₀) * (Fintype.card V : ℝ) + 4 := by
    have hdisj12 : Disjoint (U₁ ∪ U₂) {u₁, u₂} := by
      rw [Finset.disjoint_right]; rintro x hx hmem
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> rcases Finset.mem_union.mp hmem with h1 | h2
      · exact hloop.not_adj_self _ (hU1_sub _ h1).1
      · exact (hU2_sub _ h2).2.2 rfl
      · exact (hU1_sub _ h1).2.2 rfl
      · exact hloop.not_adj_self _ (hU2_sub _ h2).1
    have hsum : U₁.card + U₂.card + 2 + U₃.card = Fintype.card V := by
      have hc := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (U₁ ∪ U₂ ∪ {u₁, u₂}))
      rw [Finset.card_univ, Finset.card_union_of_disjoint hdisj12,
        Finset.card_union_of_disjoint hU_disj, Finset.card_pair hu12_ne] at hc
      dsimp only [U₃]; omega
    have hcast : (U₁.card : ℝ) + (U₂.card : ℝ) + 2 + (U₃.card : ℝ) = (Fintype.card V : ℝ) := by
      exact_mod_cast hsum
    linarith
  have hcl0 (w : V) (hw1 : w ≠ u₁) (hw2 : w ≠ u₂) :=
    cl_zero_eps D hloop hdeg0 h9 hu12 hU1_sub hU2_sub hU_disj rfl hU3_ub hfree hw1 hw2
  have hodd12 : ∀ w w' : V, w ≠ u₁ → w ≠ u₂ → w' ≠ u₁ → w' ≠ u₂ →
      D.toSimpleGraphInclusive.Adj w w' → ¬ (Finset.univ.filter (D.Adj w) ∩ U₁).Nonempty →
      ¬ (Finset.univ.filter (D.Adj w') ∩ U₂).Nonempty := fun w w' hw1 hw2 hw'1 hw'2 hww' hw_no1 ↦
    cl_odd_even_sym D hloop h9 u₂ U₂ (fun x hx ↦ (hU2_sub x hx).1) hfree hw'2 hw2 hww'
      ((hcl0 w hw1 hw2).2.2 (by by_contra h; exact hw_no1 ((hcl0 w hw1 hw2).1.mpr h)))
      (fun h ↦ (hcl0 w' hw'1 hw'2).2.2 h)
  have hodd21 : ∀ w w' : V, w ≠ u₁ → w ≠ u₂ → w' ≠ u₁ → w' ≠ u₂ →
      D.toSimpleGraphInclusive.Adj w w' → ¬ (Finset.univ.filter (D.Adj w) ∩ U₂).Nonempty →
      ¬ (Finset.univ.filter (D.Adj w') ∩ U₁).Nonempty := fun w w' hw1 hw2 hw'1 hw'2 hww' hw_no2 ↦
    cl_odd_even_sym D hloop h9 u₁ U₁ (fun x hx ↦ (hU1_sub x hx).1) hfree
      hw'1 hw1 hww' ((hcl0 w hw1 hw2).2.1 ((hcl0 w hw1 hw2).1.mpr hw_no2))
      (fun h ↦ (hcl0 w' hw'1 hw'2).2.1 h)
  have hconn1 : ∀ {w : V}, D.toSimpleGraphInclusive.Adj w u₁ →
      ¬ (Finset.univ.filter (D.Adj w) ∩ U₁).Nonempty := fun hwu ↦
    cl_connect_to_u_sym D hloop hε₀0 hε₀4 hdeg0 h21 N_c5 hN_c5_copy h3N hfree u₁ u₂ U₁ U₂ hU1_sub
      (fun z hz ↦ (hU2_sub z hz).1) hU1_lb hU2_lb
      (fun z hz1 hz2 hne ↦ ⟨(hcl0 z hz1 hz2).1.mp hne, (hcl0 z hz1 hz2).2.1 hne⟩) hwu
  have hconn2 : ∀ {w : V}, D.toSimpleGraphInclusive.Adj w u₂ →
      ¬ (Finset.univ.filter (D.Adj w) ∩ U₂).Nonempty := fun hwu ↦
    cl_connect_to_u_sym D hloop hε₀0 hε₀4 hdeg0 h21 N_c5 hN_c5_copy h3N hfree u₂ u₁ U₂ U₁ hU2_sub
      (fun z hz ↦ (hU1_sub z hz).1) hU2_lb hU1_lb
      (fun z hz2 hz1 hne ↦ ⟨fun h1 ↦ (hcl0 z hz1 hz2).1.mp h1 hne, (hcl0 z hz1 hz2).2.2 hne⟩) hwu
  have hbip := isBipartite_induce_compl_u1_u2 D u₁ u₂ U₁ U₂
    (fun w hw1 hw2 ↦ (hcl0 w hw1 hw2).1) hodd12 hodd21
  have hno_both : ∀ w, w ≠ u₁ → w ≠ u₂ →
      D.toSimpleGraphInclusive.Adj w u₁ → D.toSimpleGraphInclusive.Adj w u₂ → False :=
    fun w hw1 hw2 h1 h2 ↦ hconn1 h1 ((hcl0 w hw1 hw2).1.mpr (hconn2 h2))
  have hcase_u1 : ∀ x y z : V, x = u₁ → D.toSimpleGraphInclusive.Adj x y →
      D.toSimpleGraphInclusive.Adj y z → D.toSimpleGraphInclusive.Adj x z → False := by
    rintro x y z rfl hxy hyz hxz
    have hy1 := hxy.ne.symm; have hz1 := hxz.ne.symm
    by_cases hy2 : y = u₂
    · subst hy2; exact hno_both z hz1 hyz.ne.symm hxz.symm hyz.symm
    · by_cases hz2 : z = u₂
      · subst hz2; exact hno_both y hy1 hyz.ne hxy.symm hyz
      · exact hconn1 hxz.symm ((hcl0 z hz1 hz2).1.mpr
          (hodd12 y z hy1 hy2 hz1 hz2 hyz (hconn1 hxy.symm)))
  have hcase_u2 : ∀ x y z : V, x = u₂ → D.toSimpleGraphInclusive.Adj x y →
      D.toSimpleGraphInclusive.Adj y z → D.toSimpleGraphInclusive.Adj x z → False := by
    rintro x y z rfl hxy hyz hxz
    have hy2 := hxy.ne.symm; have hz2 := hxz.ne.symm
    by_cases hy1 : y = u₁
    · subst hy1; exact hno_both z hyz.ne.symm hz2 hyz.symm hxz.symm
    · by_cases hz1 : z = u₁
      · subst hz1; exact hno_both y hyz.ne hy2 hyz hxy.symm
      · exact hodd21 y z hy1 hy2 hz1 hz2 hyz (hconn2 hxy.symm)
          ((hcl0 z hz1 hz2).1.mpr (hconn2 hxz.symm))
  obtain ⟨a, b, c, hab, hbc, hac⟩ := exists_triangle_of_oddGirth_three hg
  by_cases ha1 : a = u₁
  · exact hcase_u1 a b c ha1 hab hbc hac
  · by_cases hb1 : b = u₁
    · exact hcase_u1 b a c hb1 hab.symm hac hbc
    · by_cases hc1 : c = u₁
      · exact hcase_u1 c a b hc1 hac.symm hab hbc.symm
      · by_cases ha2 : a = u₂
        · exact hcase_u2 a b c ha2 hab hbc hac
        · by_cases hb2 : b = u₂
          · exact hcase_u2 b a c hb2 hab.symm hac hbc
          · by_cases hc2 : c = u₂
            · exact hcase_u2 c a b hc2 hac.symm hab hbc.symm
            · obtain ⟨col⟩ := hbip
              have ha_m : a ∈ (({u₁, u₂} : Set V)ᶜ) := by simp [ha1, ha2]
              have hb_m : b ∈ (({u₁, u₂} : Set V)ᶜ) := by simp [hb1, hb2]
              have hc_m : c ∈ (({u₁, u₂} : Set V)ᶜ) := by simp [hc1, hc2]
              have h1 := Fin.val_ne_of_ne
                (col.valid (v := ⟨a, ha_m⟩) (w := ⟨b, hb_m⟩) (SimpleGraph.induce_adj.mpr hab))
              have h2 := Fin.val_ne_of_ne
                (col.valid (v := ⟨b, hb_m⟩) (w := ⟨c, hc_m⟩) (SimpleGraph.induce_adj.mpr hbc))
              have h3 := Fin.val_ne_of_ne
                (col.valid (v := ⟨a, ha_m⟩) (w := ⟨c, hc_m⟩) (SimpleGraph.induce_adj.mpr hac))
              have hlt1 := (col ⟨a, ha_m⟩).isLt; have hlt2 := (col ⟨b, hb_m⟩).isLt
              have hlt3 := (col ⟨c, hc_m⟩).isLt; omega

/-- Repaired Lemma `lmm:og=3`: for `0 < ε`, any sufficiently large loopless digraph `D` with
`oddGirth(G(D)) = 3` and `δ⁺(D) ≥ (1 / 3 + ε) |V|` contains `C'_5`, `C''_5`, and `C'''_5`. -/
theorem containsCopy_pentagons_of_oddGirth_three {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ {V : Type u} [Fintype V] (D : Digraph V),
      N₀ ≤ Fintype.card V → D.IsLoopless →
      D.toSimpleGraphInclusive.oddGirth = 3 →
      (1 / 3 + ε) * (Fintype.card V : ℝ) ≤ (D.minOutDegree : ℝ) →
      c5OneBack.ContainsCopy D ∧ c5TwoBack.ContainsCopy D ∧
        c5TwoSinkTwoSource.ContainsCopy D := by
  obtain ⟨N₁, hN₁⟩ := c5OneBack_of_oddGirth_three hε
  obtain ⟨N₂, hN₂⟩ := c5TwoBack_of_oddGirth_three hε
  obtain ⟨N₃, hN₃⟩ := c5TwoSinkTwoSource_of_oddGirth_three.{u} hε
  refine ⟨max N₁ (max N₂ N₃), fun D hN hloop hg hdeg ↦
    ⟨hN₁ D ((le_max_left _ _).trans hN) hloop hg hdeg,
     hN₂ D ((le_max_left _ _).trans ((le_max_right _ _).trans hN)) hloop hg hdeg,
     hN₃ D ((le_max_right _ _).trans ((le_max_right _ _).trans hN)) hloop hg hdeg⟩⟩

end PentagonTriangleCase

/-! ### Non-Vacuity Witnesses -/

section NonVacuity

private lemma loopless_top_minOutDegree (N : ℕ) (hN : 1 ≤ N) :
    ((⊤ : Digraph (Fin N)).loopless).minOutDegree = N - 1 := by
  classical
  let D : Digraph (Fin N) := (⊤ : Digraph (Fin N)).loopless
  have hne : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
  have hout : ∀ v : Fin N, D.outDegree v = N - 1 := fun v ↦ by
    rw [D.outDegree_eq_card_filter, show Finset.univ.filter (D.Adj v) = Finset.univ.erase v
      from by ext w; simp [D, Digraph.loopless_adj, eq_comm],
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  refine le_antisymm ((D.minOutDegree_le ⟨0, hN⟩).trans_eq (hout _)) ?_
  rw [Digraph.le_minOutDegree_iff]; exact fun v ↦ (hout v).ge

/-- Joint non-vacuity witness for `cor:cycles` (`containsCopy_orientedCycle_of_minOutDegree`):
for `2 ≤ k` and large `N`, `(⊤ : Digraph (Fin N)).loopless` satisfies all hypotheses at
`ε = 1 / 4` and contains every orientation of `C_k`. -/
theorem cor_cycles_nonvacuous (k : ℕ) (hk : 2 ≤ k) :
    ∃ (N : ℕ) (D : Digraph (Fin N)), 2 ≤ N ∧ D.IsLoopless ∧
      (1 / 2 + 1 / 4 : ℝ) * (N : ℝ) ≤ (D.minOutDegree : ℝ) ∧
      ∀ dirs : ZMod k → Bool, (Digraph.orientedCycle k dirs).ContainsCopy D := by
  obtain ⟨N₀, hmain⟩ :=
    containsCopy_orientedCycle_of_minOutDegree (ε := 1 / 4) (by norm_num) (by norm_num) hk
  let N : ℕ := max N₀ 4; let D : Digraph (Fin N) := (⊤ : Digraph (Fin N)).loopless
  have hN4 : 4 ≤ N := le_max_right _ _
  have hdeg : (1 / 2 + 1 / 4 : ℝ) * (N : ℝ) ≤ (D.minOutDegree : ℝ) := by
    rw [loopless_top_minOutDegree N (by omega), Nat.cast_sub (by omega), Nat.cast_one]
    have h4 : (4 : ℝ) ≤ N := Nat.cast_le.mpr hN4; linarith
  exact ⟨N, D, by omega, Digraph.isLoopless_loopless _, hdeg,
    hmain D (by rw [Fintype.card_fin]; exact le_max_left N₀ 4)
      (Digraph.isLoopless_loopless _) (by rw [Fintype.card_fin]; exact hdeg)⟩

/-- Joint non-vacuity witness for repaired `lmm:og=3`
(`containsCopy_pentagons_of_oddGirth_three`): for large `N`, `(⊤ : Digraph (Fin N)).loopless` is
loopless with odd girth `3` and `δ⁺ ≥ (1 / 3 + 1 / 6) N`, and contains `C'_5`, `C''_5`, and
`C'''_5`. -/
theorem lmm_og3_nonvacuous :
    ∃ (N : ℕ) (D : Digraph (Fin N)), 3 ≤ N ∧ D.IsLoopless ∧
      D.toSimpleGraphInclusive.oddGirth = 3 ∧
      (1 / 3 + 1 / 6 : ℝ) * (N : ℝ) ≤ (D.minOutDegree : ℝ) ∧
      c5OneBack.ContainsCopy D ∧ c5TwoBack.ContainsCopy D ∧
        c5TwoSinkTwoSource.ContainsCopy D := by
  obtain ⟨N₀, hmain⟩ := containsCopy_pentagons_of_oddGirth_three (ε := 1 / 6) (by norm_num)
  let N : ℕ := max N₀ 3; let D : Digraph (Fin N) := (⊤ : Digraph (Fin N)).loopless
  have hN3 : 3 ≤ N := le_max_right _ _
  have hg : D.toSimpleGraphInclusive.oddGirth = 3 := by
    rw [show D.toSimpleGraphInclusive = (⊤ : SimpleGraph (Fin N)) from by
      dsimp only [D]; rw [← SimpleGraph.toDigraph_top_eq_loopless_top,
        SimpleGraph.toSimpleGraphInclusive_toDigraph]]
    exact SimpleGraph.oddGirth_top (by simpa using hN3)
  have hdeg : (1 / 3 + 1 / 6 : ℝ) * (N : ℝ) ≤ (D.minOutDegree : ℝ) := by
    rw [loopless_top_minOutDegree N (by omega), Nat.cast_sub (by omega), Nat.cast_one]
    have h3 : (3 : ℝ) ≤ N := Nat.cast_le.mpr hN3; linarith
  exact ⟨N, D, hN3, Digraph.isLoopless_loopless _, hg, hdeg,
    hmain D (by rw [Fintype.card_fin]; exact le_max_left N₀ 3)
      (Digraph.isLoopless_loopless _) hg (by rw [Fintype.card_fin]; exact hdeg)⟩

end NonVacuity

end Papers.arxiv_2509_07760
