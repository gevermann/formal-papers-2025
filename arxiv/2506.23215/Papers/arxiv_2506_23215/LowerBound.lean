module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Koustav Bhanja, Asaf Petruschka,
   "Near-Optimal Vertex Fault-Tolerant Labels for Steiner Connectivity", arXiv:2506.23215,
   https://arxiv.org/abs/2506.23215. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Papers.arxiv_2506_23215.Defs

import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Worst-Case Lower Bound for Fault-Tolerant Steiner Connectivity Labels

This module gives an unconditional proof of the `Ω(k^{1 - 1/f} / f)` bit-length lower bound
for `f`-fault-tolerant Steiner connectivity labeling schemes on `n`-vertex graphs with `k`
terminals (`main.tex:258-262`, citing `[LongPS25]`).

## Main definitions

- `lowerBoundGraph`: bipartite-plus-clique hard instance on `Fin n` with `a` clique terminals,
  `b` independent terminals whose neighborhoods realize a chosen family of `b` subsets of size
  `f` inside the clique, and `n - (a + b)` isolated vertices.

## Main results

- `isSteinerCut_lowerBoundGraph_iff`: an `f`-subset `F` of the clique is a Steiner cut of
  `lowerBoundGraph` iff `F` belongs to the encoded family `S`.
- `steiner_lower_bound_pigeonhole`: any uniform `f`-FT Steiner connectivity labeling scheme with
  label length at most `L` satisfies `C(C(a, f), b) ≤ (2 ^ (L + 1)) ^ a`.
- `thm_steiner_label_lower_bound`: for all `f ≥ 1` and `3 ≤ k ≤ n`, any uniform `f`-FT Steiner
  connectivity labeling scheme for `n`-vertex graphs with `k` terminals has label length
  `L ≥ k ^ (1 - 1 / f) / (20 * f)`.
-/

public section

namespace Papers.arxiv_2506_23215

open SimpleGraph

/-! ### Elementary Combinatorial and Bitstring Counting Lemmas -/

section CountingHelpers

/-- Bijective-on-prefixes binary encoding of bitstrings into positive natural numbers
(equivalent to prepending a leading `1` bit in little-endian order). -/
private def encodeBitstringNat : List Bool → ℕ
  | [] => 1
  | b :: bs => (if b then 1 else 0) + 2 * encodeBitstringNat bs

private theorem encodeBitstringNat_pos (bs : List Bool) : 1 ≤ encodeBitstringNat bs := by
  induction bs with
  | nil => simp [encodeBitstringNat]
  | cons b bs ih =>
    simp only [encodeBitstringNat]
    omega

private theorem encodeBitstringNat_lt (bs : List Bool) :
    encodeBitstringNat bs < 2 ^ (bs.length + 1) := by
  induction bs with
  | nil => simp [encodeBitstringNat]
  | cons b bs ih =>
    simp only [encodeBitstringNat, List.length_cons, pow_succ']
    split_ifs <;> omega

private theorem encodeBitstringNat_injective : Function.Injective encodeBitstringNat := by
  intro bs₁
  induction bs₁ with
  | nil =>
    intro bs₂ h
    cases bs₂ with
    | nil => rfl
    | cons b bs₂ =>
      simp only [encodeBitstringNat] at h
      have hpos := encodeBitstringNat_pos bs₂
      split_ifs at h <;> omega
  | cons b₁ bs₁ ih =>
    intro bs₂ h
    cases bs₂ with
    | nil =>
      simp only [encodeBitstringNat] at h
      have hpos := encodeBitstringNat_pos bs₁
      split_ifs at h <;> omega
    | cons b₂ bs₂ =>
      simp only [encodeBitstringNat] at h
      have hb : b₁ = b₂ := by
        cases b₁ <;> cases b₂ <;> simp at h ⊢ <;> omega
      subst hb
      have htail : encodeBitstringNat bs₁ = encodeBitstringNat bs₂ := by
        split_ifs at h <;> omega
      exact congrArg (List.cons b₁) (ih htail)

/-- Central binomial lower bound: `2 ^ b ≤ (2 * b).choose b` for all `b : ℕ`. -/
private theorem two_pow_le_choose_two_mul (b : ℕ) : 2 ^ b ≤ (2 * b).choose b := by
  induction b with
  | zero => simp
  | succ b ih =>
    have hsym : (2 * b + 1).choose (b + 1) = (2 * b + 1).choose b := by
      have h := Nat.choose_symm (by omega : b ≤ 2 * b + 1)
      have hsub : 2 * b + 1 - b = b + 1 := by omega
      rwa [hsub] at h
    have hsucc : (2 * (b + 1)).choose (b + 1) = 2 * (2 * b + 1).choose b := by
      have h2 : 2 * (b + 1) = (2 * b + 1) + 1 := by omega
      rw [h2, Nat.choose_succ_succ, hsym]
      omega
    have hmono : (2 * b).choose b ≤ (2 * b + 1).choose b :=
      Nat.choose_le_choose b (by omega)
    rw [hsucc, pow_succ']
    exact Nat.mul_le_mul_left 2 (ih.trans hmono)

/-- Elementary binomial lower bound: `a ^ f ≤ f ^ f * a.choose f` whenever `f ≤ a`. -/
private theorem pow_le_pow_mul_choose {a f : ℕ} (hfa : f ≤ a) :
    a ^ f ≤ f ^ f * a.choose f := by
  have hprod_le : ∀ m : ℕ, m ≤ f →
      ∏ i ∈ Finset.range m, (a * (f - i)) ≤ ∏ i ∈ Finset.range m, ((a - i) * f) := by
    intro m hm
    apply Finset.prod_le_prod
    intro i hi
    have hi_lt : i < m := Finset.mem_range.mp hi
    have hi_le_f : i ≤ f := by omega
    have hi_le_a : i ≤ a := by omega
    zify [hi_le_f, hi_le_a]
    nlinarith
  have hmain := hprod_le f le_rfl
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const,
    Finset.card_range] at hmain
  have hfac : ∏ i ∈ Finset.range f, (f - i) = f.factorial := by
    clear hmain hprod_le hfa
    have haux : ∀ k : ℕ, ∏ i ∈ Finset.range k, (k - i) = k.factorial := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Finset.prod_range_succ']
        simp only [Nat.sub_zero, Nat.succ_sub_succ_eq_sub, ih, Nat.factorial_succ, mul_comm]
    exact haux f
  have hdesc : ∏ i ∈ Finset.range f, (a - i) = a.descFactorial f := by
    rw [Nat.descFactorial_eq_prod_range]
  rw [hfac, hdesc, Nat.descFactorial_eq_factorial_mul_choose] at hmain
  have hrearr : f.factorial * a ^ f ≤ f.factorial * (f ^ f * a.choose f) := by
    linarith
  exact Nat.le_of_mul_le_mul_left hrearr (Nat.factorial_pos f)

end CountingHelpers

/-! ### Hard Graph Family for the Steiner Connectivity Lower Bound -/

section HardInstances

/-- Lower-bound graph `G_{a,b,f}(S)` on `Fin n` (`main.tex:258-262`):
- `A = {i | i < a}` induces a clique;
- `B = {i | a ≤ i < a + b}` is an independent set, with the `j`-th vertex `a + j` adjacent to
  every vertex in `e j ⊆ A`;
- the remaining `n - (a + b)` vertices are isolated. -/
def lowerBoundGraph (n a b : ℕ) (e : Fin b → Finset (Fin n)) :
    SimpleGraph (Fin n) where
  Adj u v :=
    u ≠ v ∧
    ((u.val < a ∧ v.val < a) ∨
      (∃ j : Fin b, u.val = a + j.val ∧ v ∈ e j) ∨
      (∃ j : Fin b, v.val = a + j.val ∧ u ∈ e j))
  symm := ⟨by
    intro u v ⟨hne, h⟩
    refine ⟨hne.symm, ?_⟩
    rcases h with ⟨hu, hv⟩ | h1 | h2
    · exact Or.inl ⟨hv, hu⟩
    · exact Or.inr (Or.inr h1)
    · exact Or.inr (Or.inl h2)⟩
  loopless := ⟨fun u h ↦ h.1 rfl⟩

/-- The clique vertices `A = {i : Fin n | i.val < a}`. -/
def lbClique (n a : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n ↦ i.val < a

/-- The terminal set `U = {i : Fin n | i.val < a + b}` of size `a + b` when `a + b ≤ n`. -/
def lbTerminals (n a b : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n ↦ i.val < a + b

/-- Cardinality of `lbClique n a` when `a ≤ n`. -/
theorem card_lbClique {n a : ℕ} (han : a ≤ n) : (lbClique n a).card = a := by
  let emb : Fin a ↪ Fin n :=
    ⟨fun i : Fin a ↦ (⟨i.val, lt_of_lt_of_le i.isLt han⟩ : Fin n),
      fun i j h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
  have hbij : (Finset.univ.map emb).card = (lbClique n a).card := by
    congr 1
    ext x
    simp only [lbClique, Finset.mem_map, Finset.mem_univ, emb, true_and, Finset.mem_filter]
    constructor
    · rintro ⟨i, rfl⟩
      exact i.isLt
    · intro hx
      exact ⟨⟨x.val, hx⟩, rfl⟩
  rw [← hbij, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- Cardinality of `lbTerminals n a b` when `a + b ≤ n`. -/
theorem card_lbTerminals {n a b : ℕ} (hab : a + b ≤ n) : (lbTerminals n a b).card = a + b :=
  card_lbClique hab

/-- Core cut characterization: if `e : Fin b → Finset (Fin n)` assigns each vertex of `B` an
`f`-element subset of the clique `A` (with `|A| = a ≥ f + 1`), then an `f`-subset `F ⊆ A` is a
`U`-Steiner cut in `lowerBoundGraph n a b e` iff `F` is in the range of `e`. -/
theorem isSteinerCut_lowerBoundGraph_iff {n a b f : ℕ} (hab : a + b ≤ n) (haf : f + 1 ≤ a)
    (e : Fin b → Finset (Fin n))
    (he_sub : ∀ j : Fin b, e j ⊆ lbClique n a)
    (he_card : ∀ j : Fin b, (e j).card = f)
    {F : Finset (Fin n)} (hFA : F ⊆ lbClique n a) (hFcard : F.card = f) :
    IsSteinerCut (lowerBoundGraph n a b e) (lbTerminals n a b) F ↔ ∃ j : Fin b, e j = F := by
  classical
  -- Pick a clique vertex `x₀ ∈ A \ F`, which exists since `|A| = a ≥ f + 1 > |F|`.
  have hA_card : (lbClique n a).card = a := card_lbClique (by omega)
  have hdiff_ne : (lbClique n a \ F).Nonempty := by
    rw [← Finset.card_pos, Finset.card_sdiff_of_subset hFA, hA_card, hFcard]
    omega
  obtain ⟨x₀, hx₀⟩ := hdiff_ne
  obtain ⟨hx₀A, hx₀F⟩ := Finset.mem_sdiff.mp hx₀
  have hx₀_lt : x₀.val < a := (Finset.mem_filter.mp hx₀A).2
  have hx₀U : x₀ ∈ lbTerminals n a b := by
    simp only [lbTerminals, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  rw [isSteinerCut_iff, separates_iff]
  constructor
  · -- Contrapositive: if `F ∉ range e`, every terminal in `U \ F` reaches `x₀` in `G - F`.
    intro hcut
    by_contra hnot
    push Not at hnot
    obtain ⟨u₁, hu₁U, hu₁F, u₂, hu₂U, hu₂F, hnr⟩ := hcut
    have hreach_x₀ : ∀ u ∈ lbTerminals n a b, u ∉ F →
        ReachableAvoid (lowerBoundGraph n a b e) F u x₀ := by
      intro u huU huF
      have hu_lt : u.val < a + b := (Finset.mem_filter.mp huU).2
      by_cases hua : u.val < a
      · -- `u ∈ A \ F`: directly adjacent (or equal) to `x₀` in the clique `A`.
        by_cases hux : u = x₀
        · subst hux
          exact ReachableAvoid.refl hx₀F
        · exact ReachableAvoid.of_adj ⟨hux, Or.inl ⟨hua, hx₀_lt⟩⟩ huF hx₀F
      · -- `u ∈ B`: `u.val = a + j` for some `j : Fin b`, and `e j ≠ F` implies `e j \ F ≠ ∅`.
        let j : Fin b := ⟨u.val - a, by omega⟩
        have huj : u.val = a + j.val := by simp [j]; omega
        have hej_not_sub : ¬ (e j ⊆ F) := by
          intro hsub
          have heq : e j = F := Finset.eq_of_subset_of_card_le hsub (by rw [he_card j, hFcard])
          exact hnot j heq
        rw [Finset.not_subset] at hej_not_sub
        obtain ⟨y, hy_ej, hyF⟩ := hej_not_sub
        have hyA : y ∈ lbClique n a := he_sub j hy_ej
        have hy_lt : y.val < a := (Finset.mem_filter.mp hyA).2
        have huy : u ≠ y := fun h ↦ by
          have : u.val = y.val := congrArg Fin.val h
          omega
        have hstep : ReachableAvoid (lowerBoundGraph n a b e) F u y :=
          ReachableAvoid.of_adj ⟨huy, Or.inr (Or.inl ⟨j, huj, hy_ej⟩)⟩ huF hyF
        have hyx₀ : ReachableAvoid (lowerBoundGraph n a b e) F y x₀ := by
          by_cases hyx : y = x₀
          · subst hyx
            exact ReachableAvoid.refl hx₀F
          · exact ReachableAvoid.of_adj ⟨hyx, Or.inl ⟨hy_lt, hx₀_lt⟩⟩ hyF hx₀F
        exact hstep.trans hyx₀
    exact hnr ((hreach_x₀ u₁ hu₁U hu₁F).trans (hreach_x₀ u₂ hu₂U hu₂F).symm)
  · -- Forward: if `e j = F`, vertex `v_j = a + j ∈ B ⊆ U \ F` is isolated from `x₀` in `G - F`.
    rintro ⟨j, hj⟩
    let vj : Fin n := ⟨a + j.val, by omega⟩
    have hvjU : vj ∈ lbTerminals n a b := by
      simp only [lbTerminals, Finset.mem_filter, Finset.mem_univ, true_and, vj]
      omega
    have hvjF : vj ∉ F := by
      intro hmem
      have hlt := (Finset.mem_filter.mp (hFA hmem)).2
      simp only [vj] at hlt
      omega
    refine ⟨vj, hvjU, hvjF, x₀, hx₀U, hx₀F, fun hr ↦ ?_⟩
    obtain ⟨p, hp⟩ := reachableAvoid_iff.mp hr
    have hvj_ne : vj ≠ x₀ := fun h ↦ by
      have : vj.val = x₀.val := congrArg Fin.val h
      simp only [vj] at this
      omega
    generalize hs : vj = s at p hp
    generalize ht : x₀ = t at p
    cases p with
    | nil => exact hvj_ne (hs.trans ht.symm)
    | @cons _ w _ hadj _ =>
      subst hs
      have hwF : w ∉ F := hp w (by simp)
      rcases hadj.2 with ⟨hvj_lt, _⟩ | ⟨j', hj', hw_ej'⟩ | ⟨j', hw_j', hvj_ej'⟩
      · simp only [vj] at hvj_lt
        omega
      · have hj_eq : j' = j := Fin.ext (by simp only [vj] at hj'; omega)
        subst hj_eq
        exact hwF (hj ▸ hw_ej')
      · have hvj_lt := (Finset.mem_filter.mp (he_sub j' hvj_ej')).2
        simp only [vj] at hvj_lt
        omega

end HardInstances

/-! ### Uniform Lower Bound (`main.tex:260-262`) -/

section LowerBoundTheorems

/-- Any uniform `f`-FT Steiner connectivity labeling scheme for `n`-vertex graphs with `k ≥ 3`
terminals and `f ≥ 1` requires at least `1` bit per label. -/
private theorem one_le_maxLen_of_uniform {n k f L : ℕ} (hf : 1 ≤ f) (hk : 3 ≤ k) (hkn : k ≤ n)
    (query : Multiset (List Bool) → Bool)
    (hscheme : ∀ (G : SimpleGraph (Fin n)) (U : Finset (Fin n)), U.card = k →
      ∃ scheme : SteinerConnLabelingScheme G U f, scheme.query = query ∧ scheme.maxLen ≤ L) :
    1 ≤ L := by
  classical
  by_contra hL0
  have hLeq : L = 0 := by omega
  let U : Finset (Fin n) := lbTerminals n k 0
  have hUcard : U.card = k := by simpa using card_lbTerminals (n := n) (a := k) (b := 0) (by omega)
  obtain ⟨sTop, hqTop, hlenTop⟩ := hscheme ⊤ U hUcard
  obtain ⟨sBot, hqBot, hlenBot⟩ := hscheme ⊥ U hUcard
  let v0 : Fin n := ⟨0, by omega⟩
  let v1 : Fin n := ⟨1, by omega⟩
  let v2 : Fin n := ⟨2, by omega⟩
  have h0_top : sTop.label v0 = [] := by
    have h := (sTop.label_length_le v0).trans hlenTop
    rw [hLeq, Nat.le_zero, List.length_eq_zero_iff] at h
    exact h
  have h0_bot : sBot.label v0 = [] := by
    have h := (sBot.label_length_le v0).trans hlenBot
    rw [hLeq, Nat.le_zero, List.length_eq_zero_iff] at h
    exact h
  have hFne : ({v0} : Finset (Fin n)).Nonempty := Finset.singleton_nonempty v0
  have hFcard : ({v0} : Finset (Fin n)).card ≤ f := by simpa using hf
  have hnot_cut_top : ¬ IsSteinerCut (⊤ : SimpleGraph (Fin n)) U {v0} := by
    rw [isSteinerCut_iff, separates_iff]
    rintro ⟨u₁, _, hu₁F, u₂, _, hu₂F, hnr⟩
    by_cases h12 : u₁ = u₂
    · exact hnr (h12 ▸ ReachableAvoid.refl hu₁F)
    · exact hnr (ReachableAvoid.of_adj (by simp [h12]) hu₁F hu₂F)
  have hcut_bot : IsSteinerCut (⊥ : SimpleGraph (Fin n)) U {v0} := by
    rw [isSteinerCut_iff, separates_iff]
    have hv1U : v1 ∈ U := by simp [U, lbTerminals, v1]; omega
    have hv2U : v2 ∈ U := by simp [U, lbTerminals, v2]; omega
    have hv1F : v1 ∉ ({v0} : Finset (Fin n)) := by simp [Fin.ext_iff, v0, v1]
    have hv2F : v2 ∉ ({v0} : Finset (Fin n)) := by simp [Fin.ext_iff, v0, v2]
    refine ⟨v1, hv1U, hv1F, v2, hv2U, hv2F, fun hr ↦ ?_⟩
    obtain ⟨p, _⟩ := reachableAvoid_iff.mp hr
    have hv12 : v1 ≠ v2 := by simp [Fin.ext_iff, v1, v2]
    generalize h1 : v1 = s at p
    generalize h2 : v2 = t at p
    cases p with
    | nil => exact hv12 (h1.trans h2.symm)
    | cons hadj _ => exact hadj
  have hfalse : query ({[]} : Multiset (List Bool)) = false := by
    rw [← hqTop]
    have hcorr := sTop.correct {v0} hFne hFcard
    have hne_t : sTop.query (({v0} : Finset (Fin n)).val.map sTop.label) ≠ true :=
      fun ht ↦ hnot_cut_top (hcorr.mp ht)
    have hval : (({v0} : Finset (Fin n)).val.map sTop.label) = {[]} := by
      simp [h0_top]
    rw [hval] at hne_t
    exact Bool.eq_false_iff.mpr hne_t
  have htrue : query ({[]} : Multiset (List Bool)) = true := by
    rw [← hqBot]
    have hcorr := (sBot.correct {v0} hFne hFcard).mpr hcut_bot
    have hval : (({v0} : Finset (Fin n)).val.map sBot.label) = {[]} := by
      simp [h0_bot]
    rwa [hval] at hcorr
  rw [hfalse] at htrue
  exact Bool.noConfusion htrue

/-- Pigeonhole counting inequality (`main.tex:260-262`): any uniform `f`-FT Steiner connectivity
labeling scheme with label length at most `L` for `n`-vertex graphs with `a + b` terminals
(where `1 ≤ f`, `f + 1 ≤ a`, `a + b ≤ n`) satisfies `C(C(a, f), b) ≤ (2 ^ (L + 1)) ^ a`. -/
theorem steiner_lower_bound_pigeonhole {n a b f L : ℕ} (hf : 1 ≤ f) (haf : f + 1 ≤ a)
    (hab : a + b ≤ n)
    (query : Multiset (List Bool) → Bool)
    (hscheme : ∀ (G : SimpleGraph (Fin n)) (U : Finset (Fin n)), U.card = a + b →
      ∃ scheme : SteinerConnLabelingScheme G U f, scheme.query = query ∧ scheme.maxLen ≤ L) :
    (a.choose f).choose b ≤ (2 ^ (L + 1)) ^ a := by
  classical
  let A := lbClique n a
  let U := lbTerminals n a b
  have hAcard : A.card = a := card_lbClique (by omega)
  have hUcard : U.card = a + b := card_lbTerminals hab
  let Fam : Finset (Finset (Finset (Fin n))) := (A.powersetCard f).powersetCard b
  have hFam_card : Fam.card = (a.choose f).choose b := by
    simp [Fam, Finset.card_powersetCard, hAcard]
  -- For each `S ∈ Fam`, build the hard graph `G_S` and extract a scheme with `query` and `≤ L`.
  have hGraphFor : ∀ S ∈ Fam,
      ∃ e : Fin b → Finset (Fin n),
        (∀ j, e j ∈ S) ∧ (∀ F ∈ S, ∃ j, e j = F) := by
    intro S hS
    have hScard : S.card = b := (Finset.mem_powersetCard.mp hS).2
    have hcard_coe : Fintype.card S = b := by simpa using hScard
    let eqv : Fin b ≃ S := (Fintype.equivFinOfCardEq hcard_coe).symm
    refine ⟨fun j ↦ (eqv j).val, fun j ↦ (eqv j).prop, fun F hF ↦ ?_⟩
    exact ⟨eqv.symm ⟨F, hF⟩, by simp⟩
  let encodeS : Fam → (Fin a → Fin (2 ^ (L + 1))) := fun S ↦
    let e := Classical.choose (hGraphFor S.val S.prop)
    let G := lowerBoundGraph n a b e
    let scheme := Classical.choose (hscheme G U hUcard)
    fun i ↦
      let v : Fin n := ⟨i.val, lt_of_lt_of_le i.isLt (by omega)⟩
      let hlen : (scheme.label v).length ≤ L :=
        (scheme.label_length_le v).trans (Classical.choose_spec (hscheme G U hUcard)).2
      ⟨encodeBitstringNat (scheme.label v),
        lt_of_lt_of_le (encodeBitstringNat_lt (scheme.label v))
          (Nat.pow_le_pow_right (by omega) (by omega))⟩
  have hinj : Function.Injective encodeS := by
    intro S₁ S₂ heq
    apply Subtype.ext
    have hS₁_sub : S₁.val ⊆ A.powersetCard f := (Finset.mem_powersetCard.mp S₁.prop).1
    have hS₂_sub : S₂.val ⊆ A.powersetCard f := (Finset.mem_powersetCard.mp S₂.prop).1
    let e₁ := Classical.choose (hGraphFor S₁.val S₁.prop)
    let he₁ := Classical.choose_spec (hGraphFor S₁.val S₁.prop)
    let G₁ := lowerBoundGraph n a b e₁
    let sch₁ := Classical.choose (hscheme G₁ U hUcard)
    let hsch₁ := Classical.choose_spec (hscheme G₁ U hUcard)
    let e₂ := Classical.choose (hGraphFor S₂.val S₂.prop)
    let he₂ := Classical.choose_spec (hGraphFor S₂.val S₂.prop)
    let G₂ := lowerBoundGraph n a b e₂
    let sch₂ := Classical.choose (hscheme G₂ U hUcard)
    let hsch₂ := Classical.choose_spec (hscheme G₂ U hUcard)
    have hlabel_eq : ∀ v ∈ A, sch₁.label v = sch₂.label v := by
      intro v hvA
      have hv_lt : v.val < a := (Finset.mem_filter.mp hvA).2
      let i : Fin a := ⟨v.val, hv_lt⟩
      have hval := congrArg (fun fn ↦ (fn i).val) heq
      dsimp only [encodeS] at hval
      exact encodeBitstringNat_injective hval
    have hcut_eq : ∀ F ∈ A.powersetCard f,
        IsSteinerCut G₁ U F ↔ IsSteinerCut G₂ U F := by
      intro F hF
      obtain ⟨hFA, hFcard⟩ := Finset.mem_powersetCard.mp hF
      have hFne : F.Nonempty := Finset.card_pos.mp (by omega)
      have hFle : F.card ≤ f := by omega
      have hmap_eq : F.val.map sch₁.label = F.val.map sch₂.label :=
        Multiset.map_congr rfl fun v hv ↦ hlabel_eq v (hFA hv)
      rw [← sch₁.correct F hFne hFle, ← sch₂.correct F hFne hFle, hsch₁.1, hsch₂.1, hmap_eq]
    have hmem_iff : ∀ F ∈ A.powersetCard f, F ∈ S₁.val ↔ F ∈ S₂.val := by
      intro F hF
      obtain ⟨hFA, hFcard⟩ := Finset.mem_powersetCard.mp hF
      have he₁_sub : ∀ j, e₁ j ⊆ A := fun j ↦ (Finset.mem_powersetCard.mp (hS₁_sub (he₁.1 j))).1
      have he₁_card : ∀ j, (e₁ j).card = f := fun j ↦
        (Finset.mem_powersetCard.mp (hS₁_sub (he₁.1 j))).2
      have he₂_sub : ∀ j, e₂ j ⊆ A := fun j ↦ (Finset.mem_powersetCard.mp (hS₂_sub (he₂.1 j))).1
      have he₂_card : ∀ j, (e₂ j).card = f := fun j ↦
        (Finset.mem_powersetCard.mp (hS₂_sub (he₂.1 j))).2
      have h1 : F ∈ S₁.val ↔ ∃ j, e₁ j = F :=
        ⟨fun h ↦ he₁.2 F h, fun ⟨j, hj⟩ ↦ hj ▸ he₁.1 j⟩
      have h2 : F ∈ S₂.val ↔ ∃ j, e₂ j = F :=
        ⟨fun h ↦ he₂.2 F h, fun ⟨j, hj⟩ ↦ hj ▸ he₂.1 j⟩
      rw [h1, h2,
        ← isSteinerCut_lowerBoundGraph_iff hab haf e₁ he₁_sub he₁_card hFA hFcard,
        ← isSteinerCut_lowerBoundGraph_iff hab haf e₂ he₂_sub he₂_card hFA hFcard]
      exact hcut_eq F hF
    ext F
    constructor
    · intro hF
      exact (hmem_iff F (hS₁_sub hF)).mp hF
    · intro hF
      exact (hmem_iff F (hS₂_sub hF)).mpr hF
  have hcard_le := Fintype.card_le_of_injective encodeS hinj
  simpa [Fintype.card_coe, hFam_card] using hcard_le

/-- Theorem (`main.tex:260-262`, `[LongPS25]`): any uniform `f`-FT Steiner connectivity labeling
scheme for `n`-vertex graphs with `k` terminals (`1 ≤ f`, `3 ≤ k ≤ n`) has worst-case label length
at least `k ^ (1 - 1 / f) / (20 * f)` bits (i.e., `Ω(k^{1 - 1/f} / f)`). -/
theorem thm_steiner_label_lower_bound {n k f L : ℕ} (hf : 1 ≤ f) (hk : 3 ≤ k) (hkn : k ≤ n)
    (query : Multiset (List Bool) → Bool)
    (hscheme : ∀ (G : SimpleGraph (Fin n)) (U : Finset (Fin n)), U.card = k →
      ∃ scheme : SteinerConnLabelingScheme G U f, scheme.query = query ∧ scheme.maxLen ≤ L) :
    (k : ℝ) ^ (1 - 1 / (f : ℝ)) / (20 * (f : ℝ)) ≤ (L : ℝ) := by
  have hL1 : 1 ≤ L := one_le_maxLen_of_uniform hf hk hkn query hscheme
  have hL1_r : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL1
  have hf_pos : (0 : ℝ) < (f : ℝ) := by exact_mod_cast (by omega : 0 < f)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
  by_cases hsmall : (k : ℝ) ^ (1 - 1 / (f : ℝ)) ≤ 10 * (f : ℝ)
  · have h20f : (0 : ℝ) < 20 * (f : ℝ) := by positivity
    rw [div_le_iff₀ h20f]
    nlinarith
  · push Not at hsmall
    -- Since `k^{1 - 1/f} > 10 f`, we necessarily have `f ≥ 2`.
    have hf2 : 2 ≤ f := by
      by_contra hlt
      have hf1 : f = 1 := by omega
      subst hf1
      simp only [Nat.cast_one, div_one, sub_self, Real.rpow_zero, mul_one] at hsmall
      linarith
    have hinv_nonneg : (0 : ℝ) ≤ 1 / (f : ℝ) := by positivity
    have hinv_le1 : (1 : ℝ) / (f : ℝ) ≤ 1 := (div_le_one hf_pos).mpr (by exact_mod_cast hf)
    have hkr_ge1 : (1 : ℝ) ≤ (k : ℝ) ^ (1 / (f : ℝ)) := Real.one_le_rpow hk_ge1 hinv_nonneg
    have hkr_pos : (0 : ℝ) < (k : ℝ) ^ (1 / (f : ℝ)) := by linarith
    have h2r_le2 : (2 : ℝ) ^ (1 / (f : ℝ)) ≤ 2 := by
      calc (2 : ℝ) ^ (1 / (f : ℝ)) ≤ (2 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) hinv_le1
        _ = 2 := Real.rpow_one 2
    have h2k_rpow : (2 * (k : ℝ)) ^ (1 / (f : ℝ)) ≤ 2 * (k : ℝ) ^ (1 / (f : ℝ)) := by
      rw [Real.mul_rpow (by positivity) (le_of_lt hk_pos)]
      exact mul_le_mul_of_nonneg_right h2r_le2 (le_of_lt hkr_pos)
    have h2k_ge1 : (1 : ℝ) ≤ (2 * (k : ℝ)) ^ (1 / (f : ℝ)) :=
      Real.one_le_rpow (by linarith) hinv_nonneg
    -- Choose clique size `a = f * ⌈(2 k)^{1/f}⌉ + 1` and independent set size `b = k - a`.
    let c : ℕ := Nat.ceil ((2 * (k : ℝ)) ^ (1 / (f : ℝ)))
    let a : ℕ := f * c + 1
    let b : ℕ := k - a
    have hc_ge1 : 1 ≤ c := Nat.one_le_iff_ne_zero.mpr fun h0 ↦ by
      have h := Nat.le_ceil ((2 * (k : ℝ)) ^ (1 / (f : ℝ)))
      rw [show (c : ℝ) = 0 by exact_mod_cast h0] at h
      linarith
    have haf : f + 1 ≤ a := by
      have : f * 1 ≤ f * c := Nat.mul_le_mul_left f hc_ge1
      omega
    have hc_lt : (c : ℝ) < (2 * (k : ℝ)) ^ (1 / (f : ℝ)) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have ha_le : (a : ℝ) ≤ 4 * (f : ℝ) * (k : ℝ) ^ (1 / (f : ℝ)) := by
      have hf_ge1 : (1 : ℝ) ≤ (f : ℝ) := by exact_mod_cast hf
      have ha_cast : (a : ℝ) = (f : ℝ) * (c : ℝ) + 1 := by simp [a]
      have hfc : (f : ℝ) * (c : ℝ) ≤ (f : ℝ) * (3 * (k : ℝ) ^ (1 / (f : ℝ))) :=
        mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hf_pos)
      nlinarith
    have hk_split : (k : ℝ) = (k : ℝ) ^ (1 - 1 / (f : ℝ)) * (k : ℝ) ^ (1 / (f : ℝ)) := by
      rw [← Real.rpow_add hk_pos]
      ring_nf
      exact (Real.rpow_one (k : ℝ)).symm
    have hk_gt_10 : 10 * (f : ℝ) * (k : ℝ) ^ (1 / (f : ℝ)) < (k : ℝ) := by
      conv_rhs => rw [hk_split]
      exact mul_lt_mul_of_pos_right hsmall hkr_pos
    have ha_lt_half : 2 * a < k := by
      have hreal : (2 * (a : ℝ)) < (k : ℝ) := by linarith
      exact_mod_cast hreal
    have hab_eq : a + b = k := by omega
    have hb_ge_half : (k : ℝ) / 2 ≤ (b : ℝ) := by
      have h2b : k ≤ 2 * b := by omega
      have h2b_r : (k : ℝ) ≤ 2 * (b : ℝ) := by exact_mod_cast h2b
      linarith
    -- Show `2 * b ≤ a.choose f`.
    have h2b_le_choose : 2 * b ≤ a.choose f := by
      have hc_ge : (2 * (k : ℝ)) ^ (1 / (f : ℝ)) ≤ (c : ℝ) := Nat.le_ceil _
      have ha_ge : (f : ℝ) * (2 * (k : ℝ)) ^ (1 / (f : ℝ)) ≤ (a : ℝ) := by
        have h1 : (f : ℝ) * (2 * (k : ℝ)) ^ (1 / (f : ℝ)) ≤ (f : ℝ) * (c : ℝ) :=
          mul_le_mul_of_nonneg_left hc_ge (le_of_lt hf_pos)
        have h2 : (a : ℝ) = (f : ℝ) * (c : ℝ) + 1 := by simp [a]
        linarith
      have hpow_r : ((f : ℝ) * (2 * (k : ℝ)) ^ (1 / (f : ℝ))) ^ f ≤ (a : ℝ) ^ f :=
        pow_le_pow_left₀ (by positivity) ha_ge f
      have hlhs : ((f : ℝ) * (2 * (k : ℝ)) ^ (1 / (f : ℝ))) ^ f =
          (f : ℝ) ^ f * (2 * (k : ℝ)) := by
        rw [mul_pow, ← Real.rpow_natCast ((2 * (k : ℝ)) ^ (1 / (f : ℝ))) f,
          ← Real.rpow_mul (by positivity), one_div_mul_cancel (ne_of_gt hf_pos), Real.rpow_one]
      rw [hlhs] at hpow_r
      have hpow_nat : f ^ f * (2 * k) ≤ a ^ f := by exact_mod_cast hpow_r
      have hchoose_nat : a ^ f ≤ f ^ f * a.choose f := pow_le_pow_mul_choose (by omega)
      have h2k_le : 2 * k ≤ a.choose f :=
        Nat.le_of_mul_le_mul_left (hpow_nat.trans hchoose_nat) (Nat.pow_pos (by omega : 0 < f))
      omega
    -- Apply pigeonhole bound `2 ^ b ≤ C(2b, b) ≤ C(C(a, f), b) ≤ (2 ^ (L + 1)) ^ a`.
    have hpig := steiner_lower_bound_pigeonhole (n := n) (a := a) (b := b) (f := f) (L := L)
      hf haf (by omega) query (fun G U hU ↦ hscheme G U (hU.trans hab_eq))
    have hpow_le : 2 ^ b ≤ 2 ^ (a * (L + 1)) := by
      calc 2 ^ b
          ≤ (2 * b).choose b := two_pow_le_choose_two_mul b
        _ ≤ (a.choose f).choose b := Nat.choose_le_choose b h2b_le_choose
        _ ≤ (2 ^ (L + 1)) ^ a := hpig
        _ = 2 ^ (a * (L + 1)) := by rw [← pow_mul, mul_comm]
    have hb_le_aL : b ≤ a * (L + 1) := (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp hpow_le
    have hb_le_r : (b : ℝ) ≤ (a : ℝ) * ((L : ℝ) + 1) := by exact_mod_cast hb_le_aL
    have haL_le : (a : ℝ) * ((L : ℝ) + 1) ≤
        8 * (f : ℝ) * (k : ℝ) ^ (1 / (f : ℝ)) * (L : ℝ) := by
      have h1 : (L : ℝ) + 1 ≤ 2 * (L : ℝ) := by linarith
      have h2 : (a : ℝ) * ((L : ℝ) + 1) ≤
          (4 * (f : ℝ) * (k : ℝ) ^ (1 / (f : ℝ))) * (2 * (L : ℝ)) :=
        mul_le_mul ha_le h1 (by positivity) (by positivity)
      linarith
    have hfinal : (k : ℝ) ≤ 16 * (f : ℝ) * (k : ℝ) ^ (1 / (f : ℝ)) * (L : ℝ) := by linarith
    have h20f : (0 : ℝ) < 20 * (f : ℝ) := by positivity
    rw [div_le_iff₀ h20f]
    have hgoal : (k : ℝ) ^ (1 - 1 / (f : ℝ)) * (k : ℝ) ^ (1 / (f : ℝ)) ≤
        (20 * (f : ℝ) * (L : ℝ)) * (k : ℝ) ^ (1 / (f : ℝ)) := by
      rw [← hk_split]
      have hpos_rhs : (0 : ℝ) ≤ (f : ℝ) * (k : ℝ) ^ (1 / (f : ℝ)) * (L : ℝ) := by positivity
      linarith
    exact le_of_mul_le_mul_right (by linarith) hkr_pos

end LowerBoundTheorems

end Papers.arxiv_2506_23215

end
