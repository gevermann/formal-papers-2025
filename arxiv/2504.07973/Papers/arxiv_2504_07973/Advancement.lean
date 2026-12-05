module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Daniel A. N. Vargas, "Dynamical structure of AGM over finite fields with order congruent to
5 mod 8", arXiv:2504.07973 (submission-with-bbl.tex, 2025-03-25),
https://arxiv.org/abs/2504.07973. Original paper copyright (c) 2025 Daniel A. N. Vargas, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
Papers/arxiv_2504_07973/README.md. -/

public import Papers.arxiv_2504_07973.Basic
public import Mathlib.Algebra.Field.ZMod

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import TauCeti.FieldTheory.Finite.Card
import TauCeti.FieldTheory.Finite.EulerCriterion

/-!
# AGM Advancement Criteria over Fields and Finite Fields with $q \equiv 3 \bmod 4$ or $5 \bmod 8$

This module formalizes Section 2 of Vargas (arXiv:2504.07973), together with parts (1)–(4) of the
$q \equiv 3 \bmod 4$ structure theorem and the concrete advancement examples over $\mathbb{F}_7$
and $\mathbb{F}_{29}$:

1. **One-step advancement and children**:
   `AGM.mem_advSet_one_iff` ($u \in S_K^{\mathrm{adv}_1} \iff ab \in K^2$) and
   `AGM.adj_iff_eq_or_eq_neg` (a node with an AGM child $(a_1, b_1)$ has exactly two distinct
   children $(a_1, b_1)$ and $(a_1, -b_1)$).
2. **The $q \equiv 3 \bmod 4$ advancement results** (`\label{3mod4results}` parts 1–4):
   `AGM.advInfSet_eq_advSet_one_of_mod_four_eq_three`,
   `AGM.advInfSet_eq_isSquare_of_mod_four_eq_three`,
   `AGM.card_advInfSet_of_mod_four_eq_three`,
   `AGM.existsUnique_adj_advInfGraph_of_mod_four_eq_three`, and
   `AGM.outDegree_advInfGraph_eq_one_of_mod_four_eq_three`.
3. **Twice-advanceability fourth-power criterion**:
   `AGM.mem_advSet_two_iff` (over any field with $2 \ne 0$, $u \in S_K^{\mathrm{adv}_2}$ iff
   $((a + b)/2)^2 ab$ is a fourth power), `AGM.mem_advSet_two_iff_four_mul` (equivalently
   $4ab(a+b)^2$ is a fourth power), and `AGM.children_mem_advSet_one_of_mem_advSet_two` (when
   $-1$ is a square, both children lie in $S_K^{\mathrm{adv}_1}$).
4. **Unique continuation and stabilization for $q \equiv 5 \bmod 8$**:
   `AGM.not_both_children_mem_advSet_two` (general-field remark when $-1$ is not a fourth
   power), `AGM.existsUnique_child_mem_advSet_two_of_mod_eight_eq_five`,
   `AGM.advInfSet_eq_advSet_two_of_mod_eight_eq_five`,
   `AGM.advInfSet_eq_isFourthPower_of_mod_eight_eq_five`,
   `AGM.existsUnique_adj_advInfGraph_of_mod_eight_eq_five`, and
   `AGM.outDegree_advInfGraph_eq_one_of_mod_eight_eq_five`.
5. **Concrete examples**: Section 1 nodes over $\mathbb{F}_{29}$ and $\mathbb{F}_7$.

## Source correspondence

- Compiled TeX source (`submission-with-bbl.tex`):
  - Section 1 Example (lines 210–236): `AGM.f29_one_eleven_notMem_advOne`,
    `AGM.f29_six_twentyFive_mem_advOne_sdiff_advTwo`, `AGM.f29_thirteen_twentyEight_mem_advTwo`,
    `AGM.f7_one_four_mem_advNine_and_advInf`.
  - Section 1 Theorem `\label{3mod4results}` (1)–(4):
    `AGM.advInfSet_eq_advSet_one_of_mod_four_eq_three`,
    `AGM.advInfSet_eq_isSquare_of_mod_four_eq_three`,
    `AGM.card_advInfSet_of_mod_four_eq_three`,
    `AGM.existsUnique_adj_advInfGraph_of_mod_four_eq_three`,
    `AGM.outDegree_advInfGraph_eq_one_of_mod_four_eq_three`.
  - Section 2 Lemma `\label{fourth power lemma}`: `AGM.mem_advSet_two_iff`,
    `AGM.children_mem_advSet_one_of_mem_advSet_two`.
  - Section 2 Lemma `\label{advanceability extension}` & Remark:
    `AGM.not_both_children_mem_advSet_two`,
    `AGM.existsUnique_child_mem_advSet_two_of_mod_eight_eq_five`.
  - Section 2 Corollary `\label{SFqadm formula}` & Remark:
    `AGM.advInfSet_eq_advSet_two_of_mod_eight_eq_five`,
    `AGM.advInfSet_eq_isFourthPower_of_mod_eight_eq_five`,
    `AGM.existsUnique_adj_advInfGraph_of_mod_eight_eq_five`,
    `AGM.outDegree_advInfGraph_eq_one_of_mod_eight_eq_five`.

## Formalization Notes

In the proof of Lemma `\ref{advanceability extension}` (`submission-with-bbl.tex` line 403), the
text writes $AB = -((a_0 - b_0)/4)^4 b_0^4$; the true identity is
$AB = -((a_0 - b_0)/4)^4 a_1^2 b_1^2$ (which equals $-((a_0 - b_0)/4)^4 b_2^4$ where
$b_2^2 = \pm a_1 b_1$, not $b_0^4$). The statement of Lemma `\ref{advanceability extension}`
itself holds unconditionally for $q \equiv 5 \bmod 8$, and `AGM.not_both_children_mem_advSet_two`
establishes the sharp product identity directly using $a_1^2 b_1^2$.
-/

@[expose] public section

namespace Papers.arxiv_2504_07973

open Finset Function

namespace AGM

section GeneralField

variable {K : Type*} [Field K] [NeZero (2 : K)]

/-- Construct the nontrivial AGM node `((a + b) / 2, d)` when `(a, b) ∈ S_K` and `d² = a * b`. -/
theorem step_mk_node {u : nodeSet K} {d : K} (hd : d ^ 2 = u.1.1 * u.1.2) :
    ((u.1.1 + u.1.2) / 2, d) ∈ nodeSet K := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  have hstep : Step K u.1 ((u.1.1 + u.1.2) / 2, d) := ⟨by field_simp, hd⟩
  exact (nontrivial_of_step_iff hstep).mp u.2

/-- Given a node `u ∈ nodeSet K` and a square root `d` of `u.1.1 * u.1.2`, package the child node
`((u.1.1 + u.1.2) / 2, d)` in `nodeSet K`. -/
def mkChild (u : nodeSet K) {d : K} (hd : d ^ 2 = u.1.1 * u.1.2) : nodeSet K :=
  ⟨((u.1.1 + u.1.2) / 2, d), step_mk_node hd⟩

@[simp]
theorem mkChild_fst (u : nodeSet K) {d : K} (hd : d ^ 2 = u.1.1 * u.1.2) :
    (mkChild u hd).1.1 = (u.1.1 + u.1.2) / 2 := rfl

@[simp]
theorem mkChild_snd (u : nodeSet K) {d : K} (hd : d ^ 2 = u.1.1 * u.1.2) :
    (mkChild u hd).1.2 = d := rfl

theorem adj_mkChild (u : nodeSet K) {d : K} (hd : d ^ 2 = u.1.1 * u.1.2) :
    (graph K).Adj u (mkChild u hd) := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  rw [graph_adj, step_iff]
  exact ⟨by dsimp [mkChild]; field_simp, hd⟩

/-- A nontrivial node `(a, b)` can be advanced at least once iff `a * b` is a square in `K`. -/
theorem mem_advSet_one_iff (u : nodeSet K) :
    u ∈ advSet K 1 ↔ IsSquare (u.1.1 * u.1.2) := by
  rw [mem_advSet_succ_iff]
  constructor
  · rintro ⟨v, _, hv⟩
    rw [graph_adj, step_iff] at hv
    exact ⟨v.1.2, by linear_combination -hv.2⟩
  · rintro ⟨d, hd⟩
    have hd2 : d ^ 2 = u.1.1 * u.1.2 := by linear_combination -hd
    exact ⟨mkChild u hd2, trivial, adj_mkChild u hd2⟩

/-- If `u` has a child `v` in `graph K`, then the children of `u` are precisely `v` and the
negated-second-coordinate node `(v.1.1, -v.1.2)`. -/
theorem adj_iff_eq_or_eq_neg {u v w : nodeSet K} (huv : (graph K).Adj u v) :
    (graph K).Adj u w ↔ w = v ∨ w.1 = (v.1.1, -v.1.2) := by
  rw [graph_adj, step_iff] at huv
  rw [graph_adj, step_iff]
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  constructor
  · rintro ⟨hw1, hw2⟩
    have hx : w.1.1 = v.1.1 := by
      apply mul_left_cancel₀ h2
      linear_combination hw1 - huv.1
    have hsq : w.1.2 ^ 2 = v.1.2 ^ 2 := hw2.trans huv.2.symm
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hy | hy
    · left
      exact Subtype.ext (Prod.ext hx hy)
    · right
      exact Prod.ext hx hy
  · rintro (rfl | hneg)
    · exact huv
    · rw [hneg]
      exact ⟨huv.1, by simp [huv.2]⟩

/-- Given a child `v` of `u`, its sibling `(v.1.1, -v.1.2)` is also a nontrivial node and a child
of `u`, distinct from `v`. -/
theorem neg_child_mem_and_adj {u v : nodeSet K} (huv : (graph K).Adj u v) :
    ∃ v' : nodeSet K, v'.1 = (v.1.1, -v.1.2) ∧ (graph K).Adj u v' ∧ v' ≠ v := by
  rw [graph_adj, step_iff] at huv
  have hstep : Step K u.1 (v.1.1, -v.1.2) := ⟨huv.1, by linear_combination huv.2⟩
  have hmem : (v.1.1, -v.1.2) ∈ nodeSet K := (nontrivial_of_step_iff hstep).mp u.2
  refine ⟨⟨(v.1.1, -v.1.2), hmem⟩, rfl, hstep, fun heq ↦ ?_⟩
  have hy : -v.1.2 = v.1.2 := congrArg (fun x : nodeSet K ↦ x.1.2) heq
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  have hy0 : v.1.2 = 0 := by
    apply mul_left_cancel₀ h2
    linear_combination -hy
  exact ((mem_nodeSet_iff v.1).mp v.2).2.1 hy0

/-- **Fourth-power criterion for twice-advanceability** (`\label{fourth power lemma}`, first part):
over any field `K` with `2 ≠ 0`, `(a₀, b₀) ∈ S_K` is at least twice advanceable iff
`((a₀ + b₀)/2)^2 * a₀ * b₀` is a fourth power. -/
theorem mem_advSet_two_iff (u : nodeSet K) :
    u ∈ advSet K 2 ↔ IsFourthPower (((u.1.1 + u.1.2) / 2) ^ 2 * (u.1.1 * u.1.2)) := by
  constructor
  · intro hu
    obtain ⟨v, hv1, huv⟩ := (mem_advSet_succ_iff 1 u).mp hu
    rw [mem_advSet_one_iff] at hv1
    obtain ⟨d, hd⟩ := hv1
    rw [graph_adj, step_iff] at huv
    have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
    have hv1_eq : v.1.1 = (u.1.1 + u.1.2) / 2 := by
      calc
        v.1.1 = (2 * v.1.1) / 2 := (mul_div_cancel_left₀ _ h2).symm
        _ = (u.1.1 + u.1.2) / 2 := by rw [huv.1]
    refine ⟨d, ?_⟩
    calc
      d ^ 4 = (d * d) ^ 2 := by ring
      _ = (v.1.1 * v.1.2) ^ 2 := by rw [← hd]
      _ = v.1.1 ^ 2 * v.1.2 ^ 2 := by ring
      _ = ((u.1.1 + u.1.2) / 2) ^ 2 * (u.1.1 * u.1.2) := by rw [hv1_eq, huv.2]
  · rintro ⟨d, hd⟩
    have hsq_prod : IsSquare (((u.1.1 + u.1.2) / 2) ^ 2 * (u.1.1 * u.1.2)) := ⟨d ^ 2, by
      linear_combination -hd⟩
    have ha1_nz : (u.1.1 + u.1.2) / 2 ≠ 0 := by
      have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
      exact div_ne_zero ((mem_nodeSet_iff u.1).mp u.2).2.2.1 h2
    obtain ⟨r, hr⟩ := hsq_prod
    let b₁ : K := r / ((u.1.1 + u.1.2) / 2)
    have hb₁ : b₁ ^ 2 = u.1.1 * u.1.2 := by
      have hsq_nz : ((u.1.1 + u.1.2) / 2) ^ 2 ≠ 0 := pow_ne_zero 2 ha1_nz
      calc
        b₁ ^ 2 = (r * r) / ((u.1.1 + u.1.2) / 2) ^ 2 := by dsimp [b₁]; rw [div_pow, pow_two]
        _ = (((u.1.1 + u.1.2) / 2) ^ 2 * (u.1.1 * u.1.2)) / ((u.1.1 + u.1.2) / 2) ^ 2 := by
            rw [← hr]
        _ = u.1.1 * u.1.2 := mul_div_cancel_left₀ _ hsq_nz
    let v := mkChild u hb₁
    have h16_eq : (v.1.1 * v.1.2) ^ 2 = d ^ 4 := by
      calc
        (v.1.1 * v.1.2) ^ 2 = (((u.1.1 + u.1.2) / 2) * b₁) ^ 2 := by dsimp [v]
        _ = ((u.1.1 + u.1.2) / 2) ^ 2 * b₁ ^ 2 := by ring
        _ = ((u.1.1 + u.1.2) / 2) ^ 2 * (u.1.1 * u.1.2) := by rw [hb₁]
        _ = d ^ 4 := hd.symm
    have hchoice : v.1.1 * v.1.2 = d ^ 2 ∨ v.1.1 * v.1.2 = -(d ^ 2) :=
      sq_eq_sq_iff_eq_or_eq_neg.mp (by linear_combination h16_eq)
    rcases hchoice with hv_pos | hv_neg
    · exact ⟨v, (mem_advSet_one_iff v).mpr ⟨d, by linear_combination hv_pos⟩, adj_mkChild u hb₁⟩
    · have hb₁' : (-b₁) ^ 2 = u.1.1 * u.1.2 := by linear_combination hb₁
      let v' := mkChild u hb₁'
      have hv'_sq : v'.1.1 * v'.1.2 = d ^ 2 := by
        calc
          v'.1.1 * v'.1.2 = -(v.1.1 * v.1.2) := by simp [v, v']
          _ = d ^ 2 := by linear_combination -hv_neg
      exact ⟨v', (mem_advSet_one_iff v').mpr ⟨d, by linear_combination hv'_sq⟩,
        adj_mkChild u hb₁'⟩

/-- Equivalent polynomial form `4 * a * b * (a + b) ^ 2` of `mem_advSet_two_iff`. -/
theorem mem_advSet_two_iff_four_mul (u : nodeSet K) :
    u ∈ advSet K 2 ↔ IsFourthPower (4 * u.1.1 * u.1.2 * (u.1.1 + u.1.2) ^ 2) := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  have hid : 4 * u.1.1 * u.1.2 * (u.1.1 + u.1.2) ^ 2 =
      (((u.1.1 + u.1.2) / 2) ^ 2 * (u.1.1 * u.1.2)) * (2 : K) ^ 4 := by
    field_simp
    ring
  rw [mem_advSet_two_iff, hid, isFourthPower_mul_self_sq_iff h2]

/-- Second part of Lemma `\label{fourth power lemma}`: if `-1` is a square in `K` and
`u ∈ S_K^{\mathrm{adv}_2}`, then *both* children of `u` belong to `S_K^{\mathrm{adv}_1}`. -/
theorem children_mem_advSet_one_of_mem_advSet_two (hneg1 : IsSquare (-1 : K)) {u v : nodeSet K}
    (hu : u ∈ advSet K 2) (huv : (graph K).Adj u v) : v ∈ advSet K 1 := by
  obtain ⟨v₀, hv₀, huv₀⟩ := (mem_advSet_succ_iff 1 u).mp hu
  rw [mem_advSet_one_iff] at hv₀ ⊢
  rcases (adj_iff_eq_or_eq_neg huv₀).mp huv with rfl | hneg
  · exact hv₀
  · rw [hneg]
    change IsSquare (v₀.1.1 * (-v₀.1.2))
    rw [show v₀.1.1 * (-v₀.1.2) = (-1) * (v₀.1.1 * v₀.1.2) by ring]
    exact hneg1.mul hv₀

private lemma child_fourthPower_product {u v₁ v₂ : nodeSet K}
    (huv₁ : (graph K).Adj u v₁) (hneg : v₂.1 = (v₁.1.1, -v₁.1.2)) {d : K}
    (hd : d ^ 2 = v₁.1.1 * v₁.1.2) :
    (((v₁.1.1 + v₁.1.2) / 2) ^ 2 * (v₁.1.1 * v₁.1.2)) *
        (((v₂.1.1 + v₂.1.2) / 2) ^ 2 * (v₂.1.1 * v₂.1.2)) =
      (-1 : K) * (((u.1.1 - u.1.2) / 4) * d) ^ 4 := by
  have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
  have h4 : (4 : K) ≠ 0 := by rw [show (4 : K) = 2 ^ 2 by norm_num]; exact pow_ne_zero 2 h2
  have h256 : (256 : K) ≠ 0 := by
    rw [show (256 : K) = 2 ^ 8 by norm_num]; exact pow_ne_zero 8 h2
  rw [graph_adj, step_iff] at huv₁
  have h4diff : 4 * (v₁.1.1 ^ 2 - v₁.1.2 ^ 2) = (u.1.1 - u.1.2) ^ 2 := by
    linear_combination (2 * v₁.1.1 + u.1.1 + u.1.2) * huv₁.1 - 4 * huv₁.2
  rw [hneg]
  change (((v₁.1.1 + v₁.1.2) / 2) ^ 2 * (v₁.1.1 * v₁.1.2)) *
      (((v₁.1.1 + -v₁.1.2) / 2) ^ 2 * (v₁.1.1 * -v₁.1.2)) = _
  apply mul_left_cancel₀ h256
  have hlhs :
      256 * ((((v₁.1.1 + v₁.1.2) / 2) ^ 2 * (v₁.1.1 * v₁.1.2)) *
        (((v₁.1.1 + -v₁.1.2) / 2) ^ 2 * (v₁.1.1 * -v₁.1.2))) =
      -((4 * (v₁.1.1 ^ 2 - v₁.1.2 ^ 2)) ^ 2 * (v₁.1.1 * v₁.1.2) ^ 2) := by
    have hmul2p : 2 * ((v₁.1.1 + v₁.1.2) / 2) = v₁.1.1 + v₁.1.2 := mul_div_cancel₀ _ h2
    have hmul2m : 2 * ((v₁.1.1 + -v₁.1.2) / 2) = v₁.1.1 - v₁.1.2 := by
      rw [mul_div_cancel₀ _ h2]; ring
    calc
      256 * ((((v₁.1.1 + v₁.1.2) / 2) ^ 2 * (v₁.1.1 * v₁.1.2)) *
          (((v₁.1.1 + -v₁.1.2) / 2) ^ 2 * (v₁.1.1 * -v₁.1.2)))
        = -(16 * (2 * ((v₁.1.1 + v₁.1.2) / 2)) ^ 2 * (2 * ((v₁.1.1 + -v₁.1.2) / 2)) ^ 2 *
            (v₁.1.1 * v₁.1.2) ^ 2) := by ring
      _ = -(16 * (v₁.1.1 + v₁.1.2) ^ 2 * (v₁.1.1 - v₁.1.2) ^ 2 * (v₁.1.1 * v₁.1.2) ^ 2) := by
            rw [hmul2p, hmul2m]
      _ = -((4 * (v₁.1.1 ^ 2 - v₁.1.2 ^ 2)) ^ 2 * (v₁.1.1 * v₁.1.2) ^ 2) := by ring
  have hrhs :
      256 * ((-1 : K) * (((u.1.1 - u.1.2) / 4) * d) ^ 4) =
        -((u.1.1 - u.1.2) ^ 4 * (v₁.1.1 * v₁.1.2) ^ 2) := by
    have hmul4 : 4 * ((u.1.1 - u.1.2) / 4) = u.1.1 - u.1.2 := mul_div_cancel₀ _ h4
    calc
      256 * ((-1 : K) * (((u.1.1 - u.1.2) / 4) * d) ^ 4)
        = -((4 * ((u.1.1 - u.1.2) / 4)) ^ 4 * (d ^ 2) ^ 2) := by ring
      _ = -((u.1.1 - u.1.2) ^ 4 * (v₁.1.1 * v₁.1.2) ^ 2) := by rw [hmul4, hd]
  rw [hlhs, hrhs, h4diff]
  ring

/-- Remark after Lemma `\label{advanceability extension}`: over any field `K` with `2 ≠ 0` in
which `-1` is not a fourth power, no node has two distinct children in `S_K^{\mathrm{adv}_2}`. -/
theorem not_both_children_mem_advSet_two (hneg1_n4 : ¬ IsFourthPower (-1 : K))
    {u v₁ v₂ : nodeSet K} (huv₁ : (graph K).Adj u v₁) (huv₂ : (graph K).Adj u v₂)
    (hv₁ : v₁ ∈ advSet K 2) (hv₂ : v₂ ∈ advSet K 2) : v₁ = v₂ := by
  by_contra hne
  rcases (adj_iff_eq_or_eq_neg huv₁).mp huv₂ with h_eq | h_neg
  · exact hne h_eq.symm
  · have hA := (mem_advSet_two_iff v₁).mp hv₁
    have hB := (mem_advSet_two_iff v₂).mp hv₂
    have hAB := hA.mul hB
    have hv₁_1 : v₁ ∈ advSet K 1 := Digraph.advSet_succ_subset (graph K) 1 hv₁
    obtain ⟨d, hd⟩ := (mem_advSet_one_iff v₁).mp hv₁_1
    have hd2 : d ^ 2 = v₁.1.1 * v₁.1.2 := by linear_combination -hd
    rw [child_fourthPower_product huv₁ h_neg hd2] at hAB
    have h2 : (2 : K) ≠ 0 := NeZero.ne (2 : K)
    have h4 : (4 : K) ≠ 0 := by
      rw [show (4 : K) = 2 ^ 2 by norm_num]
      exact pow_ne_zero 2 h2
    have hd0 : d ≠ 0 := by
      intro h0
      rw [h0, zero_pow two_ne_zero] at hd2
      have hv1_nz := ((mem_nodeSet_iff v₁.1).mp v₁.2)
      exact mul_ne_zero hv1_nz.1 hv1_nz.2.1 hd2.symm
    have hdiff0 : u.1.1 - u.1.2 ≠ 0 := ((mem_nodeSet_iff u.1).mp u.2).2.2.2
    have hc0 : ((u.1.1 - u.1.2) / 4) * d ≠ 0 := mul_ne_zero (div_ne_zero hdiff0 h4) hd0
    exact hneg1_n4 ((isFourthPower_mul_self_sq_iff hc0).mp hAB)

end GeneralField

section ThreeModFour

variable {F : Type*} [Field F] [Finite F]

/-- Over a finite field `F` with `|F| ≡ 3 (mod 4)`, advancement on `S_F^{\mathrm{adv}_1}` is
unique (every node in `S_F^{\mathrm{adv}_1}` has a unique child in `S_F^{\mathrm{adv}_1}`). -/
theorem existsUnique_child_mem_advSet_one_of_mod_four_eq_three
    (hq : Nat.card F % 4 = 3) {u : nodeSet F} (hu : u ∈ advSet F 1) :
    ∃! v : nodeSet F, (graph F).Adj u v ∧ v ∈ advSet F 1 := by
  have : NeZero (2 : F) := neZero_two_of_odd_card (by omega)
  have hns : ¬ IsSquare (-1 : F) := not_isSquare_neg_one_of_mod_four_eq_three hq
  obtain ⟨v, hv_triv, huv⟩ := hu
  clear hv_triv
  obtain ⟨v', hv'_eq, huv', hv'_ne⟩ := neg_child_mem_and_adj huv
  have hv_or : IsSquare (v.1.1 * v.1.2) ∨ IsSquare (v'.1.1 * v'.1.2) := by
    have h1 : v'.1.1 * v'.1.2 = (-1 : F) * (v.1.1 * v.1.2) := by
      rw [hv'_eq]; ring
    by_cases hv_sq : IsSquare (v.1.1 * v.1.2)
    · exact .inl hv_sq
    · right
      let _ : Fintype F := Fintype.ofFinite F
      have hF : ringChar F ≠ 2 :=
        TauCeti.FiniteField.ringChar_ne_two_of_odd_card (Nat.odd_iff.mpr (by omega))
      have hv_nz : v.1.1 * v.1.2 ≠ 0 :=
        mul_ne_zero ((mem_nodeSet_iff v.1).mp v.2).1 ((mem_nodeSet_iff v.1).mp v.2).2.1
      rw [h1, FiniteField.isSquare_iff hF (mul_ne_zero (by simp) hv_nz), mul_pow]
      have hm1_pow : (-1 : F) ^ (Fintype.card F / 2) = -1 := by
        simpa [Nat.card_eq_fintype_card] using TauCeti.FiniteField.pow_card_div_two_eq_neg_one hns
      have hv_pow : (v.1.1 * v.1.2) ^ (Fintype.card F / 2) = -1 := by
        simpa [Nat.card_eq_fintype_card] using
          TauCeti.FiniteField.pow_card_div_two_eq_neg_one hv_sq
      rw [hm1_pow, hv_pow]
      ring
  have huniq : ∀ w₁ w₂ : nodeSet F, (graph F).Adj u w₁ → w₁ ∈ advSet F 1 →
      (graph F).Adj u w₂ → w₂ ∈ advSet F 1 → w₁ = w₂ := by
    intro w₁ w₂ huw₁ hw₁ huw₂ hw₂
    by_contra hne
    rcases (adj_iff_eq_or_eq_neg huw₁).mp huw₂ with rfl | hneg
    · exact hne rfl
    · rw [mem_advSet_one_iff] at hw₁ hw₂
      rw [hneg] at hw₂
      have hneg1_sq : IsSquare (-1 : F) := by
        change IsSquare (w₁.1.1 * (-w₁.1.2)) at hw₂
        have hw1_nz : w₁.1.1 * w₁.1.2 ≠ 0 :=
          mul_ne_zero ((mem_nodeSet_iff w₁.1).mp w₁.2).1 ((mem_nodeSet_iff w₁.1).mp w₁.2).2.1
        obtain ⟨x, hx⟩ := hw₁
        obtain ⟨y, hy⟩ := hw₂
        have hx0 : x ≠ 0 := fun h ↦ hw1_nz (by rw [hx, h, mul_zero])
        refine ⟨y / x, ?_⟩
        calc
          (-1 : F) = ((-1 : F) * (w₁.1.1 * w₁.1.2)) / (w₁.1.1 * w₁.1.2) := by
            rw [mul_div_cancel_right₀ _ hw1_nz]
          _ = (w₁.1.1 * (-w₁.1.2)) / (w₁.1.1 * w₁.1.2) := by ring
          _ = (y * y) / (x * x) := by rw [← hy, ← hx]
          _ = (y / x) * (y / x) := by ring
      exact hns hneg1_sq
  rcases hv_or with hv_sq | hv'_sq
  · exact ⟨v, ⟨huv, (mem_advSet_one_iff v).mpr hv_sq⟩,
      fun w ⟨huw, hw⟩ ↦ huniq w v huw hw huv ((mem_advSet_one_iff v).mpr hv_sq)⟩
  · exact ⟨v', ⟨huv', (mem_advSet_one_iff v').mpr hv'_sq⟩,
      fun w ⟨huw, hw⟩ ↦ huniq w v' huw hw huv' ((mem_advSet_one_iff v').mpr hv'_sq)⟩

/-- **Theorem `\ref{3mod4results}` (1)**: for `q ≡ 3 (mod 4)`,
`S_{\mathbb{F}_q}^{\mathrm{adv}_\infty} = S_{\mathbb{F}_q}^{\mathrm{adv}_1}`. -/
theorem advInfSet_eq_advSet_one_of_mod_four_eq_three (hq : Nat.card F % 4 = 3) :
    advInfSet F = advSet F 1 := by
  have : NeZero (2 : F) := neZero_two_of_odd_card (by omega)
  refine Digraph.advInfSet_eq_advSet_of_forall_adj (D := graph F) fun u hu ↦ ?_
  obtain ⟨v, ⟨huv, hv1⟩, -⟩ := existsUnique_child_mem_advSet_one_of_mod_four_eq_three hq hu
  exact ⟨v, hv1, huv⟩

/-- **Theorem `\ref{3mod4results}` (2)**: for `q ≡ 3 (mod 4)`,
`S_{\mathbb{F}_q}^{\mathrm{adv}_\infty}` equals
`{(a, b) ∈ S_{\mathbb{F}_q} : ab ∈ (\mathbb{F}_q^\times)²}`. -/
theorem advInfSet_eq_isSquare_of_mod_four_eq_three (hq : Nat.card F % 4 = 3) :
    let _ : NeZero (2 : F) := neZero_two_of_odd_card (by omega)
    advInfSet F = {u : nodeSet F | IsSquare (u.1.1 * u.1.2)} := by
  have : NeZero (2 : F) := neZero_two_of_odd_card (by omega)
  ext u
  rw [advInfSet_eq_advSet_one_of_mod_four_eq_three hq, mem_advSet_one_iff]
  rfl

/-- **Theorem `\ref{3mod4results}` (3)**: for `q ≡ 3 (mod 4)`,
`|S_{\mathbb{F}_q}^{\mathrm{adv}_\infty}| = (q - 1)(q - 3) / 2`. -/
theorem card_advInfSet_of_mod_four_eq_three (hq : Nat.card F % 4 = 3) :
    Nat.card (advInfSet F) = (Nat.card F - 1) * (Nat.card F - 3) / 2 := by
  classical
  let _ : Fintype F := Fintype.ofFinite F
  have : NeZero (2 : F) := neZero_two_of_odd_card (by omega)
  have h2 : (2 : F) ≠ 0 := NeZero.ne (2 : F)
  -- Step 1: bijection `advInfSet F ≃ Fˣ × {k : F // k ∈ kSet F ∧ IsSquare k}`.
  let S_k := {k : F // k ∈ kSet F ∧ IsSquare k}
  have heq : advInfSet F ≃ Fˣ × S_k :=
    { toFun := fun ⟨⟨⟨a, b⟩, hnode⟩, hadv⟩ ↦
        have ha : a ≠ 0 := ((mem_nodeSet_iff (a, b)).mp hnode).1
        have hb : b ≠ 0 := ((mem_nodeSet_iff (a, b)).mp hnode).2.1
        have habp : a + b ≠ 0 := ((mem_nodeSet_iff (a, b)).mp hnode).2.2.1
        have habm : a - b ≠ 0 := ((mem_nodeSet_iff (a, b)).mp hnode).2.2.2
        have hsq : IsSquare (a * b) := by
          have hmem := (advInfSet_eq_isSquare_of_mod_four_eq_three hq) ▸ hadv
          exact hmem
        ⟨Units.mk0 a ha, ⟨b / a, ⟨div_ne_zero hb ha,
          fun h1 ↦ habm (by rw [div_eq_one_iff_eq ha] at h1; linear_combination -h1),
          fun hm1 ↦ habp (by
            have hba : b = -a := by
              calc b = (b / a) * a := (div_mul_cancel₀ b ha).symm
                _ = -1 * a := by rw [hm1]
                _ = -a := by ring
            linear_combination hba)⟩, by
          obtain ⟨r, hr⟩ := hsq
          exact ⟨r / a, by calc
            b / a = (a * b) / (a * a) := by field_simp
            _ = (r * r) / (a * a) := by rw [hr]
            _ = (r / a) * (r / a) := by ring⟩⟩⟩
      invFun := fun ⟨a, ⟨k, hk_set, hk_sq⟩⟩ ↦
        have ha0 : (a : F) ≠ 0 := a.ne_zero
        have hnode : ((a : F), k * (a : F)) ∈ nodeSet F := by
          rw [mem_nodeSet_iff]
          refine ⟨ha0, mul_ne_zero hk_set.1 ha0, ?_, ?_⟩
          · rw [show (a : F) + k * a = (1 + k) * a by ring]
            exact mul_ne_zero (fun h ↦ hk_set.2.2 (by linear_combination h)) ha0
          · rw [show (a : F) - k * a = (1 - k) * a by ring]
            exact mul_ne_zero (fun h ↦ hk_set.2.1 (by linear_combination -h)) ha0
        have hadv : (⟨((a : F), k * a), hnode⟩ : nodeSet F) ∈ advInfSet F := by
          rw [advInfSet_eq_isSquare_of_mod_four_eq_three hq]
          obtain ⟨r, hr⟩ := hk_sq
          exact ⟨r * a, by calc
            (a : F) * (k * a) = k * (a * a) := by ring
            _ = (r * r) * (a * a) := by rw [hr]
            _ = (r * a) * (r * a) := by ring⟩
        ⟨⟨((a : F), k * a), hnode⟩, hadv⟩
      left_inv := fun ⟨⟨⟨a, b⟩, hnode⟩, hadv⟩ ↦ by
        have ha : a ≠ 0 := ((mem_nodeSet_iff (a, b)).mp hnode).1
        ext <;> simp [div_mul_cancel₀ b ha]
      right_inv := fun ⟨a, ⟨k, hk_set, hk_sq⟩⟩ ↦ by
        ext
        · rfl
        · simp [mul_div_cancel_right₀ k a.ne_zero] }
  -- Step 2: count nonzero squares in `Fˣ`.
  let sqSet : Finset Fˣ := Finset.univ.filter fun u : Fˣ ↦ IsSquare (u : F)
  have hfiber : ∀ u ∈ sqSet, #{y : Fˣ | y ^ 2 = u} = 2 := by
    intro u hu
    rw [Finset.mem_filter] at hu
    obtain ⟨r, hr⟩ := hu.2
    have hr0 : r ≠ 0 := by rintro rfl; simp only [mul_zero] at hr; exact u.ne_zero hr
    let ru : Fˣ := Units.mk0 r hr0
    have hru2 : ru ^ 2 = u := Units.ext (by simp [ru, sq, hr])
    have hset : Finset.univ.filter (fun y : Fˣ ↦ y ^ 2 = u) = {ru, -ru} := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · intro hy
        have hsq' : (y : F) ^ 2 = (ru : F) ^ 2 := by
          rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, hy, hru2]
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq' with heq' | heq'
        · left; exact Units.ext heq'
        · right; exact Units.ext heq'
      · rintro (rfl | rfl)
        · exact hru2
        · simp [hru2]
    have hne : ru ≠ -ru := fun h ↦ h2 (by
      have hv : (ru : F) = -(ru : F) := congrArg Units.val h
      have h2r : (2 : F) * r = 0 := by
        dsimp [ru] at hv
        linear_combination hv
      exact (mul_eq_zero.mp h2r).resolve_right hr0)
    rw [hset, Finset.card_pair hne]
  have hcard_units : Fintype.card Fˣ = 2 * sqSet.card := by
    have hsum := Finset.card_eq_sum_card_fiberwise (f := fun y : Fˣ ↦ y ^ 2)
      (s := Finset.univ) (t := sqSet) fun y _ ↦ by
        exact Finset.mem_coe.mpr
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨(y : F), by simp [sq]⟩⟩)
    rw [← Finset.card_univ (α := Fˣ), hsum, Finset.sum_congr rfl hfiber, Finset.sum_const,
      smul_eq_mul, mul_comm]
  have hcard_sq : 2 * sqSet.card = Nat.card F - 1 := by
    rw [← hcard_units, ← Nat.card_eq_fintype_card, Nat.card_units]
  -- Step 3: relate `S_k` to `sqSet.erase 1`.
  have h1_mem : (1 : Fˣ) ∈ sqSet := by simp [sqSet]
  have hSk_equiv : S_k ≃ (sqSet.erase 1 : Finset Fˣ) :=
    { toFun := fun ⟨k, hk_set, hk_sq⟩ ↦
        ⟨Units.mk0 k hk_set.1, Finset.mem_erase.mpr
          ⟨fun h ↦ hk_set.2.1 (by simpa [Units.ext_iff] using h),
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hk_sq⟩⟩⟩
      invFun := fun ⟨u, hu⟩ ↦
        have hu1 : (u : F) ≠ 1 := fun h ↦
          (Finset.mem_erase.mp hu).1 (Units.ext (by simpa using h))
        have hum1 : (u : F) ≠ -1 := fun h ↦ by
          have hsq : IsSquare (-1 : F) := h ▸ (Finset.mem_filter.mp (Finset.mem_erase.mp hu).2).2
          exact not_isSquare_neg_one_of_mod_four_eq_three hq hsq
        ⟨(u : F), ⟨u.ne_zero, hu1, hum1⟩, (Finset.mem_filter.mp (Finset.mem_erase.mp hu).2).2⟩
      left_inv := fun ⟨k, _, _⟩ ↦ rfl
      right_inv := fun ⟨u, _⟩ ↦ by ext; rfl }
  have hcard_Sk : Nat.card S_k = (Nat.card F - 3) / 2 := by
    rw [Nat.card_congr hSk_equiv, Nat.card_eq_fintype_card, Fintype.card_coe,
      Finset.card_erase_of_mem h1_mem]
    omega
  rw [Nat.card_congr heq, Nat.card_prod, Nat.card_units, hcard_Sk]
  have hdvd : 2 ∣ Nat.card F - 3 := by omega
  obtain ⟨m, hm⟩ := hdvd
  rw [show Nat.card F - 3 = 2 * m by omega, show Nat.card F - 1 = 2 * m + 2 by omega]
  rw [Nat.mul_div_right _ two_pos, show (2 * m + 2) * (2 * m) = 2 * ((2 * m + 2) * m) by ring,
    Nat.mul_div_right _ two_pos]

/-- **Theorem `\ref{3mod4results}` (4)**: for `q ≡ 3 (mod 4)`, every node in
`F_{\mathbb{F}_q}^{\mathrm{adv}_\infty}` has a unique child in
`F_{\mathbb{F}_q}^{\mathrm{adv}_\infty}`. -/
theorem existsUnique_adj_advInfGraph_of_mod_four_eq_three (hq : Nat.card F % 4 = 3)
    (u : advInfSet F) : ∃! v : advInfSet F, (advInfGraph F).Adj u v := by
  have heq := Set.ext_iff.mp (advInfSet_eq_advSet_one_of_mod_four_eq_three hq)
  have hmem1 : u.1 ∈ advSet F 1 := (heq u.1).mp u.2
  obtain ⟨v, ⟨huv, hv1⟩, huniq⟩ := existsUnique_child_mem_advSet_one_of_mod_four_eq_three hq hmem1
  have hv_inf : v ∈ advInfSet F := (heq v).mpr hv1
  refine ⟨⟨v, hv_inf⟩, (advInfGraph_adj _ _).mpr ((graph_adj u.1 v).mp huv), fun w hw ↦ ?_⟩
  exact Subtype.ext
    (huniq w.1 ⟨(graph_adj u.1 w.1).mpr ((advInfGraph_adj _ _).mp hw), (heq w.1).mp w.2⟩)

/-- In terms of `Digraph.outDegree`, every vertex of `F_{\mathbb{F}_q}^{\mathrm{adv}_\infty}` has
out-degree `1` when `q ≡ 3 (mod 4)`. -/
theorem outDegree_advInfGraph_eq_one_of_mod_four_eq_three (hq : Nat.card F % 4 = 3)
    [Fintype (advInfSet F)] (u : advInfSet F) : (advInfGraph F).outDegree u = 1 := by
  classical
  rw [Digraph.outDegree_eq_card_filter]
  obtain ⟨v, hv, huniq⟩ := existsUnique_adj_advInfGraph_of_mod_four_eq_three hq u
  have hset : Finset.univ.filter (fun w ↦ (advInfGraph F).Adj u w) = {v} := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun hw ↦ huniq w hw, fun hw ↦ hw ▸ hv⟩
  rw [hset, Finset.card_singleton]

end ThreeModFour

section FiveModEight

variable {F : Type*} [Field F] [Finite F]

/-- **Lemma `\ref{advanceability extension}`**: if `q ≡ 5 (mod 8)` and
`(a₀, b₀) ∈ S_{\mathbb{F}_q}^{\mathrm{adv}_2}`, then **exactly one** of its children lies in
`S_{\mathbb{F}_q}^{\mathrm{adv}_2}`. -/
theorem existsUnique_child_mem_advSet_two_of_mod_eight_eq_five
    (hq : Nat.card F % 8 = 5) {u : nodeSet F} (hu : u ∈ advSet F 2) :
    ∃! v : nodeSet F, (graph F).Adj u v ∧ v ∈ advSet F 2 := by
  have : NeZero (2 : F) := neZero_two_of_odd_card (by omega)
  have hneg1_sq : IsSquare (-1 : F) := isSquare_neg_one_of_mod_four_eq_one (by omega)
  have hneg1_n4 : ¬ IsFourthPower (-1 : F) := not_isFourthPower_neg_one_of_mod_eight_eq_five hq
  have hu_copy := hu
  obtain ⟨v₁, -, huv₁⟩ := hu_copy
  obtain ⟨v₂, hv₂_eq, huv₂, hv₂_ne⟩ := neg_child_mem_and_adj huv₁
  have hv₁_1 : v₁ ∈ advSet F 1 :=
    children_mem_advSet_one_of_mem_advSet_two hneg1_sq hu huv₁
  have hv₂_1 : v₂ ∈ advSet F 1 :=
    children_mem_advSet_one_of_mem_advSet_two hneg1_sq hu huv₂
  obtain ⟨d, hd⟩ := (mem_advSet_one_iff v₁).mp hv₁_1
  have hd2 : d ^ 2 = v₁.1.1 * v₁.1.2 := by linear_combination -hd
  have hA_sq : IsSquare (((v₁.1.1 + v₁.1.2) / 2) ^ 2 * (v₁.1.1 * v₁.1.2)) :=
    ⟨((v₁.1.1 + v₁.1.2) / 2) * d, by
      calc (((v₁.1.1 + v₁.1.2) / 2) ^ 2 * (v₁.1.1 * v₁.1.2))
        _ = ((v₁.1.1 + v₁.1.2) / 2) ^ 2 * (d * d) := by rw [hd]
        _ = (((v₁.1.1 + v₁.1.2) / 2) * d) * (((v₁.1.1 + v₁.1.2) / 2) * d) := by ring⟩
  have hv₂_sq : IsSquare (v₂.1.1 * v₂.1.2) := (mem_advSet_one_iff v₂).mp hv₂_1
  obtain ⟨d', hd'⟩ := hv₂_sq
  have hB_sq : IsSquare (((v₂.1.1 + v₂.1.2) / 2) ^ 2 * (v₂.1.1 * v₂.1.2)) :=
    ⟨((v₂.1.1 + v₂.1.2) / 2) * d', by
      calc (((v₂.1.1 + v₂.1.2) / 2) ^ 2 * (v₂.1.1 * v₂.1.2))
        _ = ((v₂.1.1 + v₂.1.2) / 2) ^ 2 * (d' * d') := by rw [hd']
        _ = (((v₂.1.1 + v₂.1.2) / 2) * d') * (((v₂.1.1 + v₂.1.2) / 2) * d') := by ring⟩
  have h2 : (2 : F) ≠ 0 := NeZero.ne (2 : F)
  have h4 : (4 : F) ≠ 0 := by
    rw [show (4 : F) = 2 ^ 2 by norm_num]; exact pow_ne_zero 2 h2
  have hd0 : d ≠ 0 := by
    intro h0; rw [h0, zero_pow two_ne_zero] at hd2
    have hnz := (mem_nodeSet_iff v₁.1).mp v₁.2
    exact mul_ne_zero hnz.1 hnz.2.1 hd2.symm
  have hc0 : ((u.1.1 - u.1.2) / 4) * d ≠ 0 :=
    mul_ne_zero (div_ne_zero ((mem_nodeSet_iff u.1).mp u.2).2.2.2 h4) hd0
  have hAB_n4 : ¬ IsFourthPower
      ((((v₁.1.1 + v₁.1.2) / 2) ^ 2 * (v₁.1.1 * v₁.1.2)) *
       (((v₂.1.1 + v₂.1.2) / 2) ^ 2 * (v₂.1.1 * v₂.1.2))) := by
    rw [child_fourthPower_product huv₁ hv₂_eq hd2, isFourthPower_mul_self_sq_iff hc0]
    exact hneg1_n4
  rcases xor_isFourthPower_of_isSquare_of_not_isFourthPower_mul hq hA_sq hB_sq hAB_n4 with
    ⟨h1, _⟩ | ⟨h2_4, _⟩
  · have hv₁_2 : v₁ ∈ advSet F 2 := (mem_advSet_two_iff v₁).mpr h1
    refine ⟨v₁, ⟨huv₁, hv₁_2⟩, fun w ⟨huw, hw2⟩ ↦ ?_⟩
    exact not_both_children_mem_advSet_two hneg1_n4 huw huv₁ hw2 hv₁_2
  · have hv₂_2 : v₂ ∈ advSet F 2 := (mem_advSet_two_iff v₂).mpr h2_4
    refine ⟨v₂, ⟨huv₂, hv₂_2⟩, fun w ⟨huw, hw2⟩ ↦ ?_⟩
    exact not_both_children_mem_advSet_two hneg1_n4 huw huv₂ hw2 hv₂_2

/-- **Corollary `\ref{SFqadm formula}` (part 1)**: for `q ≡ 5 (mod 8)`,
`S_{\mathbb{F}_q}^{\mathrm{adv}_\infty} = S_{\mathbb{F}_q}^{\mathrm{adv}_2}`. -/
theorem advInfSet_eq_advSet_two_of_mod_eight_eq_five (hq : Nat.card F % 8 = 5) :
    advInfSet F = advSet F 2 := by
  refine Digraph.advInfSet_eq_advSet_of_forall_adj (D := graph F) fun u hu ↦ ?_
  obtain ⟨v, ⟨huv, hv2⟩, -⟩ := existsUnique_child_mem_advSet_two_of_mod_eight_eq_five hq hu
  exact ⟨v, hv2, huv⟩

/-- **Corollary `\ref{SFqadm formula}` (part 2)**: for `q ≡ 5 (mod 8)`,
`S_{\mathbb{F}_q}^{\mathrm{adv}_\infty}` consists of those `(a, b) ∈ S_{\mathbb{F}_q}` for
which `((a + b) / 2)² a b ∈ (\mathbb{F}_q^\times)⁴`. -/
theorem advInfSet_eq_isFourthPower_of_mod_eight_eq_five (hq : Nat.card F % 8 = 5) :
    let _ : NeZero (2 : F) := neZero_two_of_odd_card (by omega)
    advInfSet F =
      {u : nodeSet F | IsFourthPower (((u.1.1 + u.1.2) / 2) ^ 2 * (u.1.1 * u.1.2))} := by
  have : NeZero (2 : F) := neZero_two_of_odd_card (by omega)
  ext u
  rw [advInfSet_eq_advSet_two_of_mod_eight_eq_five hq, mem_advSet_two_iff]
  rfl

/-- Equivalent `4 * a * b * (a + b) ^ 2` characterization of `advInfSet F` for `q ≡ 5 (mod 8)`. -/
theorem advInfSet_eq_isFourthPower_four_mul_of_mod_eight_eq_five (hq : Nat.card F % 8 = 5) :
    advInfSet F = {u : nodeSet F | IsFourthPower (4 * u.1.1 * u.1.2 * (u.1.1 + u.1.2) ^ 2)} := by
  have : NeZero (2 : F) := neZero_two_of_odd_card (by omega)
  ext u
  rw [advInfSet_eq_advSet_two_of_mod_eight_eq_five hq, mem_advSet_two_iff_four_mul]
  rfl

/-- **Corollary `\ref{SFqadm formula}` (part 3)**: for `q ≡ 5 (mod 8)`, every node in
`F_{\mathbb{F}_q}^{\mathrm{adv}_\infty}` has a unique child in
`F_{\mathbb{F}_q}^{\mathrm{adv}_\infty}`. -/
theorem existsUnique_adj_advInfGraph_of_mod_eight_eq_five (hq : Nat.card F % 8 = 5)
    (u : advInfSet F) : ∃! v : advInfSet F, (advInfGraph F).Adj u v := by
  have heq := Set.ext_iff.mp (advInfSet_eq_advSet_two_of_mod_eight_eq_five hq)
  have hu2 : u.1 ∈ advSet F 2 := (heq u.1).mp u.2
  obtain ⟨v, ⟨huv, hv2⟩, huniq⟩ := existsUnique_child_mem_advSet_two_of_mod_eight_eq_five hq hu2
  have hv_inf : v ∈ advInfSet F := (heq v).mpr hv2
  refine ⟨⟨v, hv_inf⟩, (advInfGraph_adj _ _).mpr ((graph_adj u.1 v).mp huv), fun w hw ↦ ?_⟩
  exact Subtype.ext
    (huniq w.1 ⟨(graph_adj u.1 w.1).mpr ((advInfGraph_adj _ _).mp hw), (heq w.1).mp w.2⟩)

/-- In terms of `Digraph.outDegree`, every vertex of `F_{\mathbb{F}_q}^{\mathrm{adv}_\infty}` has
out-degree `1` when `q ≡ 5 (mod 8)`. -/
theorem outDegree_advInfGraph_eq_one_of_mod_eight_eq_five (hq : Nat.card F % 8 = 5)
    [Fintype (advInfSet F)] (u : advInfSet F) : (advInfGraph F).outDegree u = 1 := by
  classical
  rw [Digraph.outDegree_eq_card_filter]
  obtain ⟨v, hv, huniq⟩ := existsUnique_adj_advInfGraph_of_mod_eight_eq_five hq u
  have hset : Finset.univ.filter (fun w ↦ (advInfGraph F).Adj u w) = {v} := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun hw ↦ huniq w hw, fun hw ↦ hw ▸ hv⟩
  rw [hset, Finset.card_singleton]

/-- Remark after Corollary `\ref{SFqadm formula}`: the fourth-power formula also holds for
`q ≡ 3 (mod 4)` because every square in `\mathbb{F}_q` is a fourth power. -/
theorem advInfSet_eq_isFourthPower_of_mod_four_eq_three (hq : Nat.card F % 4 = 3) :
    let _ : NeZero (2 : F) := neZero_two_of_odd_card (by omega)
    advInfSet F =
      {u : nodeSet F | IsFourthPower (((u.1.1 + u.1.2) / 2) ^ 2 * (u.1.1 * u.1.2))} := by
  have : NeZero (2 : F) := neZero_two_of_odd_card (by omega)
  have h2 : (2 : F) ≠ 0 := NeZero.ne (2 : F)
  ext u
  rw [advInfSet_eq_isSquare_of_mod_four_eq_three hq]
  simp only [Set.mem_ofPred_eq, isFourthPower_iff_isSquare_of_mod_four_eq_three hq]
  constructor
  · rintro ⟨d, hd⟩
    exact ⟨((u.1.1 + u.1.2) / 2) * d, by
      calc (((u.1.1 + u.1.2) / 2) ^ 2 * (u.1.1 * u.1.2))
        _ = ((u.1.1 + u.1.2) / 2) ^ 2 * (d * d) := by rw [hd]
        _ = (((u.1.1 + u.1.2) / 2) * d) * (((u.1.1 + u.1.2) / 2) * d) := by ring⟩
  · rintro ⟨r, hr⟩
    have ha1_nz : (u.1.1 + u.1.2) / 2 ≠ 0 :=
      div_ne_zero ((mem_nodeSet_iff u.1).mp u.2).2.2.1 h2
    have hsq_nz : ((u.1.1 + u.1.2) / 2) ^ 2 ≠ 0 := pow_ne_zero 2 ha1_nz
    exact ⟨r / ((u.1.1 + u.1.2) / 2), by
      calc u.1.1 * u.1.2
        _ = (((u.1.1 + u.1.2) / 2) ^ 2 * (u.1.1 * u.1.2)) / ((u.1.1 + u.1.2) / 2) ^ 2 :=
            (mul_div_cancel_left₀ _ hsq_nz).symm
        _ = (r * r) / ((u.1.1 + u.1.2) / 2) ^ 2 := by rw [hr]
        _ = (r / ((u.1.1 + u.1.2) / 2)) * (r / ((u.1.1 + u.1.2) / 2)) := by
            rw [← pow_two, ← pow_two]
            exact (div_pow r ((u.1.1 + u.1.2) / 2) 2).symm⟩

end FiveModEight

section Examples

private lemma zmod_nodeSet_of_nat {p : ℕ} [Fact p.Prime] {a b : ℕ}
    (ha : ¬ p ∣ a) (hb : ¬ p ∣ b) (hp : ¬ p ∣ a + b) (hm : ¬ (p : ℤ) ∣ (a : ℤ) - b) :
    ((a : ZMod p), (b : ZMod p)) ∈ nodeSet (ZMod p) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (ZMod.natCast_eq_zero_iff a p).not.mpr ha
  · exact (ZMod.natCast_eq_zero_iff b p).not.mpr hb
  · rw [← Nat.cast_add]; exact (ZMod.natCast_eq_zero_iff (a + b) p).not.mpr hp
  · rw [← Int.cast_natCast a, ← Int.cast_natCast b, ← Int.cast_sub]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).not.mpr hm

private lemma zmod_step_of_nat {p : ℕ} [Fact p.Prime] {a b c d : ℕ}
    (h1 : (2 * (c : ℤ)) ≡ (a + b : ℤ) [ZMOD p])
    (h2 : ((d : ℤ) ^ 2) ≡ ((a : ℤ) * b) [ZMOD p]) :
    Step (ZMod p) (a, b) (c, d) := by
  constructor
  · change 2 * (c : ZMod p) = (a : ZMod p) + b
    exact_mod_cast (ZMod.intCast_eq_intCast_iff _ _ p).mpr h1
  · change (d : ZMod p) ^ 2 = (a : ZMod p) * b
    exact_mod_cast (ZMod.intCast_eq_intCast_iff _ _ p).mpr h2

private lemma fin29_sq_mod_ne_eleven : ∀ n : Fin 29, (n.1 * n.1) % 29 ≠ 11 := by decide

private lemma fin29_pow4_mod_ne_six_twentyFive :
    ∀ n : Fin 29, (n.1 ^ 4) % 29 ≠ (4 * 6 * 25 * (6 + 25) ^ 2) % 29 := by decide

private lemma f7_six_cycle_nodup :
    ([(6, 5), (2, 4), (3, 6), (1, 2), (5, 3), (4, 1)] : List (ℕ × ℕ)).Nodup := by decide

/-- Over `𝔽₂₉`, `(1, 11)` is not advanceable (`11` is not a square in `𝔽₂₉`). -/
theorem f29_one_eleven_notMem_advOne :
    let _ : Fact (Nat.Prime 29) := ⟨by decide⟩
    ∃ u : nodeSet (ZMod 29), u.1 = (1, 11) ∧ u ∉ advSet (ZMod 29) 1 := by
  have _ : Fact (Nat.Prime 29) := ⟨by decide⟩
  have _ : NeZero (2 : ZMod 29) := ⟨(ZMod.natCast_eq_zero_iff 2 29).not.mpr (by decide)⟩
  refine ⟨⟨(1, 11), zmod_nodeSet_of_nat (by decide) (by decide) (by decide) (by decide)⟩, rfl, ?_⟩
  intro hu
  rw [mem_advSet_one_iff] at hu
  rcases hu with ⟨x, hx⟩
  have hval := congrArg ZMod.val hx.symm
  rw [ZMod.val_mul] at hval
  have h11 : ((1 : ZMod 29) * (11 : ZMod 29)).val = 11 := by
    rw [one_mul]
    change ((11 : ℕ) : ZMod 29).val = 11
    rw [ZMod.val_natCast]
  rw [h11] at hval
  exact fin29_sq_mod_ne_eleven ⟨x.val, ZMod.val_lt x⟩ hval

/-- Over `𝔽₂₉`, `(6, 25)` can be advanced once (`(6, 25) ↦ (1, 11)`) but not twice. -/
theorem f29_six_twentyFive_mem_advOne_sdiff_advTwo :
    let _ : Fact (Nat.Prime 29) := ⟨by decide⟩
    ∃ u : nodeSet (ZMod 29), u.1 = (6, 25) ∧
      u ∈ advSet (ZMod 29) 1 ∧ u ∉ advSet (ZMod 29) 2 := by
  have _ : Fact (Nat.Prime 29) := ⟨by decide⟩
  have _ : NeZero (2 : ZMod 29) := ⟨(ZMod.natCast_eq_zero_iff 2 29).not.mpr (by decide)⟩
  refine ⟨⟨(6, 25), zmod_nodeSet_of_nat (by decide) (by decide) (by decide) (by decide)⟩, rfl,
    ?_, ?_⟩
  · rw [mem_advSet_one_iff]
    refine ⟨11, ?_⟩
    exact_mod_cast (ZMod.intCast_eq_intCast_iff (6 * 25 : ℤ) (11 * 11 : ℤ) 29).mpr (by decide)
  · intro hu
    rw [mem_advSet_two_iff_four_mul] at hu
    rcases hu with ⟨x, hx⟩
    have hcast : x ^ 4 = ((x.val ^ 4 : ℕ) : ZMod 29) := by
      push_cast
      rw [ZMod.natCast_zmod_val]
    have hx_nat : ((x.val ^ 4 : ℕ) : ZMod 29) = ((4 * 6 * 25 * (6 + 25) ^ 2 : ℕ) : ZMod 29) := by
      calc ((x.val ^ 4 : ℕ) : ZMod 29) = x ^ 4 := hcast.symm
        _ = 4 * (6 : ZMod 29) * 25 * (6 + 25) ^ 2 := hx
        _ = ((4 * 6 * 25 * (6 + 25) ^ 2 : ℕ) : ZMod 29) := by push_cast; ring
    have hval := congrArg ZMod.val hx_nat
    rw [ZMod.val_natCast, ZMod.val_natCast] at hval
    exact fin29_pow4_mod_ne_six_twentyFive ⟨x.val, ZMod.val_lt x⟩ hval

/-- Over `𝔽₂₉`, `(13, 28)` can be advanced at least twice (`(13, 28) ↦ (6, 25) ↦ (1, 11)`). -/
theorem f29_thirteen_twentyEight_mem_advTwo :
    let _ : Fact (Nat.Prime 29) := ⟨by decide⟩
    ∃ u : nodeSet (ZMod 29), u.1 = (13, 28) ∧ u ∈ advSet (ZMod 29) 2 := by
  have _ : Fact (Nat.Prime 29) := ⟨by decide⟩
  have _ : NeZero (2 : ZMod 29) := ⟨(ZMod.natCast_eq_zero_iff 2 29).not.mpr (by decide)⟩
  refine ⟨⟨(13, 28), zmod_nodeSet_of_nat (by decide) (by decide) (by decide) (by decide)⟩, rfl, ?_⟩
  rw [mem_advSet_two_iff_four_mul]
  refine ⟨7, ?_⟩
  change (7 : ZMod 29) ^ 4 = 4 * (13 : ZMod 29) * 28 * (13 + 28) ^ 2
  exact_mod_cast (ZMod.intCast_eq_intCast_iff ((7 ^ 4 : ℕ) : ℤ)
    ((4 * 13 * 28 * (13 + 28) ^ 2 : ℕ) : ℤ) 29).mpr (by decide)

/-- Over `𝔽₇`, `(1, 4)` is both `9`-times advanceable and indefinitely advanceable (it steps to
the 6-cycle `(6, 5) ↦ (2, 4) ↦ (3, 6) ↦ (1, 2) ↦ (5, 3) ↦ (4, 1) ↦ (6, 5)`). -/
theorem f7_one_four_mem_advNine_and_advInf :
    let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
    ∃ u : nodeSet (ZMod 7), u.1 = (1, 4) ∧
      u ∈ advSet (ZMod 7) 9 ∧ u ∈ advInfSet (ZMod 7) := by
  have _ : Fact (Nat.Prime 7) := ⟨by decide⟩
  have _ : NeZero (2 : ZMod 7) := ⟨(ZMod.natCast_eq_zero_iff 2 7).not.mpr (by decide)⟩
  let u : nodeSet (ZMod 7) :=
    ⟨((1 : ℕ), (4 : ℕ)), zmod_nodeSet_of_nat (by decide) (by decide) (by decide) (by decide)⟩
  let c₀ : nodeSet (ZMod 7) :=
    ⟨((6 : ℕ), (5 : ℕ)), zmod_nodeSet_of_nat (by decide) (by decide) (by decide) (by decide)⟩
  let c₁ : nodeSet (ZMod 7) :=
    ⟨((2 : ℕ), (4 : ℕ)), zmod_nodeSet_of_nat (by decide) (by decide) (by decide) (by decide)⟩
  let c₂ : nodeSet (ZMod 7) :=
    ⟨((3 : ℕ), (6 : ℕ)), zmod_nodeSet_of_nat (by decide) (by decide) (by decide) (by decide)⟩
  let c₃ : nodeSet (ZMod 7) :=
    ⟨((1 : ℕ), (2 : ℕ)), zmod_nodeSet_of_nat (by decide) (by decide) (by decide) (by decide)⟩
  let c₄ : nodeSet (ZMod 7) :=
    ⟨((5 : ℕ), (3 : ℕ)), zmod_nodeSet_of_nat (by decide) (by decide) (by decide) (by decide)⟩
  let c₅ : nodeSet (ZMod 7) :=
    ⟨((4 : ℕ), (1 : ℕ)), zmod_nodeSet_of_nat (by decide) (by decide) (by decide) (by decide)⟩
  have hcyc : (graph (ZMod 7)).IsDirectedCycle [c₀, c₁, c₂, c₃, c₄, c₅] := by
    refine ⟨by simp, ?_, ?_, zmod_step_of_nat (by decide) (by decide)⟩
    · refine List.Nodup.of_map (fun x : nodeSet (ZMod 7) ↦ (x.1.1.val, x.1.2.val)) ?_
      have hlist : ([c₀, c₁, c₂, c₃, c₄, c₅].map
          fun x : nodeSet (ZMod 7) ↦ (x.1.1.val, x.1.2.val)) =
          [(6, 5), (2, 4), (3, 6), (1, 2), (5, 3), (4, 1)] := by
        simp only [List.map_cons, List.map_nil, c₀, c₁, c₂, c₃, c₄, c₅, ZMod.val_natCast]
      rw [hlist]
      exact f7_six_cycle_nodup
    · simp only [List.isChain_cons_cons, List.isChain_singleton, and_true, graph_adj]
      exact ⟨zmod_step_of_nat (by decide) (by decide), zmod_step_of_nat (by decide) (by decide),
        zmod_step_of_nat (by decide) (by decide), zmod_step_of_nat (by decide) (by decide),
        zmod_step_of_nat (by decide) (by decide)⟩
  have huc : (graph (ZMod 7)).Adj u c₀ := zmod_step_of_nat (by decide) (by decide)
  have hu_inf : u ∈ advInfSet (ZMod 7) :=
    (Digraph.mem_advInfSet_iff_exists_descendant_in_cycle (graph (ZMod 7)) u).mpr
      ⟨[c₀, c₁, c₂, c₃, c₄, c₅], hcyc, c₀, by simp, .single huc⟩
  exact ⟨u, rfl, Digraph.advInfSet_subset_advSet (graph (ZMod 7)) 9 hu_inf, hu_inf⟩

end Examples

end AGM

end Papers.arxiv_2504_07973

end
