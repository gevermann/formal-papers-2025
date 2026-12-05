module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Larrauri, "Ineffectiveness for
   Search and Undecidability of PCSP Meta-Problems", arXiv:2504.04639,
   https://arxiv.org/abs/2504.04639. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_04639.BLPSuperGridBase
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 6.3.2: 2-Ary BLP Grid Interpretation and Theorem `th:BLP_main`

This module formalizes Section 6.3.2 of Larrauri (`arXiv:2504.04639`, `main.tex:2016-2183`) and
assembles the full **Theorem `th:BLP_main`** (`main.tex:480-490`):

- `blpGridInterp`: 2-ary grid interpretation `I` over `M_BLP` encoding `(m, n)` via
  `1 / (2^(m-1) * 3^(n-1))` with computable embedding `blpGridEmbed` and retraction `blpGridProj`.
- `blpGridDescOrig` & `blpGrid_claim3_literal_refutation`: formal disproof of the literal Claim 3
  (`main.tex:2066-2073`) for the 4-element description `D_orig = {U^I, O^I, D_{1/2}, D_{1/3}}`
  witnessed by `(1/5, 4/5)` and `(1/5, 1/5, 3/5)`.
- `blpGridDesc`: repaired 6-element binary description
  `D = {U^I, O^I, D_{1/2}, D_{1/3}, D_{<1/2}, D_{<1/3}}` (all arity `≤ 2`, preserving `K_2^5`),
  proving `blpGridInterp_isDescStable` and `blpGridInterp_isInternal`.
- `blpGridBlockSpec`, `blpGridPatternInst`, `blpGridPattern`: 5-ary polynomial-time pattern over
  `K_2^5`.
- `th_BLP_main` (**Theorem `th:BLP_main`**): parts (1)–(4).
-/

public section

namespace Papers.arxiv_2504_04639

open Turing.MultiTapeTM

section BLPGrid

/-- Construct `(1/(2d), 1/(2d), 1/2 - 1/(2d), 1/2 - 1/(2d)) ∈ M_BLP(4)` for `d ≥ 1`. -/
@[expose] def blpGridE1Elem (d : ℕ) (hd : 1 ≤ d) : BLPElem 4 where
  val := ![1 / (2 * (d : ℚ)), 1 / (2 * (d : ℚ)),
           1 / 2 - 1 / (2 * (d : ℚ)), 1 / 2 - 1 / (2 * (d : ℚ))]
  nonneg i := by
    have hd1 : (1 : ℚ) ≤ (d : ℚ) := by exact_mod_cast hd
    have hle : 1 / (2 * (d : ℚ)) ≤ 1 / 2 := by
      have : (2 : ℚ) ≤ 2 * (d : ℚ) := by linarith
      exact one_div_le_one_div_of_le (by norm_num) this
    fin_cases i <;>
      [(change 0 ≤ 1 / (2 * (d : ℚ)); positivity);
       (change 0 ≤ 1 / (2 * (d : ℚ)); positivity);
       (change 0 ≤ 1 / 2 - _; linarith);
       (change 0 ≤ 1 / 2 - _; linarith)]
  sum_eq := by
    change ∑ i : Fin 4, (![1 / (2 * (d : ℚ)), 1 / (2 * (d : ℚ)),
      1 / 2 - 1 / (2 * (d : ℚ)), 1 / 2 - 1 / (2 * (d : ℚ))] : Fin 4 → ℚ) i = 1
    rw [Fin.sum_univ_four]; dsimp; ring

@[simp] theorem blpGridE1Elem_val_zero (d : ℕ) (hd : 1 ≤ d) :
    (blpGridE1Elem d hd).val 0 = 1 / (2 * (d : ℚ)) := rfl
@[simp] theorem blpGridE1Elem_val_one (d : ℕ) (hd : 1 ≤ d) :
    (blpGridE1Elem d hd).val 1 = 1 / (2 * (d : ℚ)) := rfl
@[simp] theorem blpGridE1Elem_val_two (d : ℕ) (hd : 1 ≤ d) :
    (blpGridE1Elem d hd).val 2 = 1 / 2 - 1 / (2 * (d : ℚ)) := rfl
@[simp] theorem blpGridE1Elem_val_three (d : ℕ) (hd : 1 ≤ d) :
    (blpGridE1Elem d hd).val 3 = 1 / 2 - 1 / (2 * (d : ℚ)) := rfl

/-- Construct `(1/(3d), 1/(3d), 1/(3d), 1/3 - 1/(3d), 2/3 - 2/(3d)) ∈ M_BLP(5)` for `d ≥ 1`. -/
@[expose] def blpGridE2Elem (d : ℕ) (hd : 1 ≤ d) : BLPElem 5 where
  val := ![1 / (3 * (d : ℚ)), 1 / (3 * (d : ℚ)), 1 / (3 * (d : ℚ)),
           1 / 3 - 1 / (3 * (d : ℚ)), 2 / 3 - 2 / (3 * (d : ℚ))]
  nonneg i := by
    have hd1 : (1 : ℚ) ≤ (d : ℚ) := by exact_mod_cast hd
    have hle : 1 / (3 * (d : ℚ)) ≤ 1 / 3 := by
      have : (3 : ℚ) ≤ 3 * (d : ℚ) := by linarith
      exact one_div_le_one_div_of_le (by norm_num) this
    have hle2 : 2 / (3 * (d : ℚ)) ≤ 2 / 3 := by
      have h1 : 2 / (3 * (d : ℚ)) = 2 * (1 / (3 * (d : ℚ))) := by ring
      linarith
    fin_cases i <;>
      [(change 0 ≤ 1 / (3 * (d : ℚ)); positivity);
       (change 0 ≤ 1 / (3 * (d : ℚ)); positivity);
       (change 0 ≤ 1 / (3 * (d : ℚ)); positivity);
       (change 0 ≤ 1 / 3 - _; linarith);
       (change 0 ≤ 2 / 3 - _; linarith)]
  sum_eq := by
    change ∑ i : Fin 5, (![1 / (3 * (d : ℚ)), 1 / (3 * (d : ℚ)), 1 / (3 * (d : ℚ)),
      1 / 3 - 1 / (3 * (d : ℚ)), 2 / 3 - 2 / (3 * (d : ℚ))] : Fin 5 → ℚ) i = 1
    rw [Fin.sum_univ_five]; dsimp; ring

@[simp] theorem blpGridE2Elem_val_zero (d : ℕ) (hd : 1 ≤ d) :
    (blpGridE2Elem d hd).val 0 = 1 / (3 * (d : ℚ)) := rfl
@[simp] theorem blpGridE2Elem_val_one (d : ℕ) (hd : 1 ≤ d) :
    (blpGridE2Elem d hd).val 1 = 1 / (3 * (d : ℚ)) := rfl
@[simp] theorem blpGridE2Elem_val_two (d : ℕ) (hd : 1 ≤ d) :
    (blpGridE2Elem d hd).val 2 = 1 / (3 * (d : ℚ)) := rfl
@[simp] theorem blpGridE2Elem_val_three (d : ℕ) (hd : 1 ≤ d) :
    (blpGridE2Elem d hd).val 3 = 1 / 3 - 1 / (3 * (d : ℚ)) := rfl
@[simp] theorem blpGridE2Elem_val_four (d : ℕ) (hd : 1 ≤ d) :
    (blpGridE2Elem d hd).val 4 = 2 / 3 - 2 / (3 * (d : ℚ)) := rfl

/-- 2-ary grid interpretation `I` over `M_BLP` (`main.tex:2023-2041`). -/
@[expose] def blpGridInterp : Interpretation gridSig blpMinion where
  dom := ⟨2, {f | ∃ m n : ℕ, f.val 0 = 1 / ((2 ^ m * 3 ^ n : ℕ) : ℚ)}⟩
  rel
    | .O => ⟨2, {f | f.val 0 = 1}⟩
    | .E1 => ⟨4, {g | g.val 0 + g.val 2 = 1 / 2 ∧ g.val 1 + g.val 2 = 1 / 2}⟩
    | .E2 => ⟨5, {g | g.val 0 + g.val 3 = 1 / 3 ∧ g.val 1 + g.val 3 = 1 / 3 ∧
                      g.val 2 + g.val 3 = 1 / 3}⟩
  proj
    | .O, _ => id
    | .E1, i => if i.val = 0 then ![0, 0, 1, 1] else ![0, 1, 1, 1]
    | .E2, i => if i.val = 0 then ![0, 0, 0, 1, 1] else ![0, 1, 1, 1, 1]

/-- Original 4-element binary description `D_orig = {U^I, O^I, D_{1/2}, D_{1/3}}` stated in
`main.tex:2056-2058`. -/
@[expose] def blpGridDescOrig : Description blpMinion where
  Idx := Fin 4
  prop
    | ⟨0, _⟩ => blpGridInterp.dom
    | ⟨1, _⟩ => blpGridInterp.rel .O
    | ⟨2, _⟩ => ⟨2, {f | f.val 0 = 1 / 2}⟩
    | ⟨3, _⟩ => ⟨2, {f | f.val 0 = 1 / 3}⟩

/-- Repaired 6-element binary description `D = {U^I, O^I, D_{1/2}, D_{1/3}, D_{<1/2}, D_{<1/3}}`
(all arity `2`, preserving `K_2^5`) under which Claims 1–7 of Section 6.3.2 hold verbatim. -/
@[expose] def blpGridDesc : Description blpMinion where
  Idx := Fin 6
  prop
    | ⟨0, _⟩ => blpGridInterp.dom
    | ⟨1, _⟩ => blpGridInterp.rel .O
    | ⟨2, _⟩ => ⟨2, {f | f.val 0 = 1 / 2}⟩
    | ⟨3, _⟩ => ⟨2, {f | f.val 0 = 1 / 3}⟩
    | ⟨4, _⟩ => ⟨2, {f | f.val 0 < 1 / 2}⟩
    | ⟨5, _⟩ => ⟨2, {f | f.val 0 < 1 / 3}⟩

/-- `blpGridDesc` is finite. -/
theorem blpGridDesc_isFinite : blpGridDesc.IsFinite := inferInstanceAs (Finite (Fin 6))

/-- **Source note disproof for Claim 3 of Section 6.3.2** (`main.tex:2066-2073`,
`arXiv:2504.04639`): Under the literal 4-element description `blpGridDescOrig = {U^I, O^I, D_{1/2},
D_{1/3}}`, neither `φ_{1/2}(x) ≡ (x = x^{(2, 1)})` nor `φ_{1/3}(x) ≡ ∃^3 y (y = y^{(3, 1, 2)} ∧
y = y^{(2, 3, 1)} ∧ x = y^{(1, 2, 2)})` is an internal definition of `D_{1/2}` or `D_{1/3}`: the
element `x = (1/5, 4/5) ∉ D_{1/2} ∪ D_{1/3}` satisfies both formulas in `M_BLP / D_orig` (with
witness `y = (1/5, 1/5, 3/5)` for `φ_{1/3}`). Adding the two binary threshold predicates `D_{<1/2}`
and `D_{<1/3}` (`blpGridDesc`) repairs Claim 3 while keeping all properties binary (`K_2^5`). -/
theorem blpGrid_claim3_literal_refutation :
    ∃ (x : BLPElem 2) (y : BLPElem 3),
      x.val 0 ≠ 1 / 2 ∧ x.val 0 ≠ 1 / 3 ∧
      (quotMk blpGridDescOrig).toFun x =
        (quotMinion blpGridDescOrig).minor ((quotMk blpGridDescOrig).toFun x)
          (![1, 0] : Fin (2 : ℕ+) → Fin (2 : ℕ+)) ∧
      (quotMk blpGridDescOrig).toFun y =
        (quotMinion blpGridDescOrig).minor ((quotMk blpGridDescOrig).toFun y)
          (![2, 0, 1] : Fin (3 : ℕ+) → Fin (3 : ℕ+)) ∧
      (quotMk blpGridDescOrig).toFun y =
        (quotMinion blpGridDescOrig).minor ((quotMk blpGridDescOrig).toFun y)
          (![1, 2, 0] : Fin (3 : ℕ+) → Fin (3 : ℕ+)) ∧
      (quotMk blpGridDescOrig).toFun x =
        (quotMinion blpGridDescOrig).minor ((quotMk blpGridDescOrig).toFun y)
          (![0, 1, 1] : Fin (3 : ℕ+) → Fin (2 : ℕ+)) := by
  have hNotSmooth : ∀ (k : ℕ), 1 ≤ k → k ≤ 4 →
      ¬ ∃ m n : ℕ, (k : ℚ) / 5 = 1 / ((2 ^ m * 3 ^ n : ℕ) : ℚ) := by
    intro k hk1 hk4 ⟨m, n, h⟩
    have hpos : (0 : ℚ) < ((2 ^ m * 3 ^ n : ℕ) : ℚ) := by
      exact_mod_cast Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
    have hq : ((k * (2 ^ m * 3 ^ n) : ℕ) : ℚ) = (5 : ℚ) := by
      have h' : (k : ℚ) * ((2 ^ m * 3 ^ n : ℕ) : ℚ) = 5 := by field_simp at h; linarith
      simpa only [Nat.cast_mul] using h'
    have hnat : k * (2 ^ m * 3 ^ n) = 5 := Nat.cast_injective hq
    have hdvd : k ∣ 5 := ⟨2 ^ m * 3 ^ n, hnat.symm⟩
    have hk1' : k = 1 := by
      rcases (show k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 by omega) with rfl | rfl | rfl | rfl
      · rfl
      · exfalso; obtain ⟨c, hc⟩ := hdvd; omega
      · exfalso; obtain ⟨c, hc⟩ := hdvd; omega
      · exfalso; obtain ⟨c, hc⟩ := hdvd; omega
    subst hk1'; simp only [one_mul] at hnat
    cases m with
    | zero =>
      simp only [pow_zero, one_mul] at hnat
      cases n with
      | zero => simp at hnat
      | succ n =>
        cases n with
        | zero => simp at hnat
        | succ n =>
          have h9 : 9 ≤ 3 ^ (n + 2) := by
            have : (9 : ℕ) = 3 ^ 2 := by decide
            rw [this]; exact Nat.pow_le_pow_right (by decide) (by omega)
          omega
    | succ m =>
      have heven : 2 ∣ 2 ^ (m + 1) * 3 ^ n := by
        rw [pow_succ]; exact ⟨2 ^ m * 3 ^ n, by ring⟩
      rw [hnat] at heven; obtain ⟨c, hc⟩ := heven; omega
  have hNotOrig : ∀ (k : ℕ), 1 ≤ k → k ≤ 4 → ∀ (p : BLPElem 2), p.val 0 = (k : ℚ) / 5 →
      (p ∉ blpGridInterp.dom.pred) ∧ (p ∉ (blpGridInterp.rel .O).pred) ∧
      (p.val 0 ≠ 1 / 2) ∧ (p.val 0 ≠ 1 / 3) := by
    intro k hk1 hk4 p hp
    refine ⟨fun h => hNotSmooth k hk1 hk4 (hp ▸ h), ?_, ?_, ?_⟩
    · change p.val 0 ≠ 1; rw [hp]
      rcases (show k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 by omega) with rfl | rfl | rfl | rfl <;> norm_num
    · rw [hp]
      rcases (show k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 by omega) with rfl | rfl | rfl | rfl <;> norm_num
    · rw [hp]
      rcases (show k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 by omega) with rfl | rfl | rfl | rfl <;> norm_num
  have hDescOf : ∀ {n : ℕ+} {a b : BLPElem n},
      (∀ π : Fin n → Fin (2 : ℕ+),
        blpMinion.minor a π = blpMinion.minor b π ∨
        ((∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 ∧ (blpMinion.minor a π).val 0 = (k : ℚ) / 5) ∧
         (∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 ∧ (blpMinion.minor b π).val 0 = (k : ℚ) / 5))) →
      descEquiv blpGridDescOrig a b := by
    intro n a b h idx π
    match idx with
    | ⟨0, _⟩ =>
      rcases h π with heq | ⟨⟨k1, h1a, h1b, h1v⟩, ⟨k2, h2a, h2b, h2v⟩⟩
      · erw [heq]; rfl
      · exact iff_of_false (hNotOrig k1 h1a h1b _ h1v).1 (hNotOrig k2 h2a h2b _ h2v).1
    | ⟨1, _⟩ =>
      rcases h π with heq | ⟨⟨k1, h1a, h1b, h1v⟩, ⟨k2, h2a, h2b, h2v⟩⟩
      · erw [heq]; rfl
      · exact iff_of_false (hNotOrig k1 h1a h1b _ h1v).2.1 (hNotOrig k2 h2a h2b _ h2v).2.1
    | ⟨2, _⟩ =>
      rcases h π with heq | ⟨⟨k1, h1a, h1b, h1v⟩, ⟨k2, h2a, h2b, h2v⟩⟩
      · erw [heq]; rfl
      · exact iff_of_false (hNotOrig k1 h1a h1b _ h1v).2.2.1 (hNotOrig k2 h2a h2b _ h2v).2.2.1
    | ⟨3, _⟩ =>
      rcases h π with heq | ⟨⟨k1, h1a, h1b, h1v⟩, ⟨k2, h2a, h2b, h2v⟩⟩
      · erw [heq]; rfl
      · exact iff_of_false (hNotOrig k1 h1a h1b _ h1v).2.2.2 (hNotOrig k2 h2a h2b _ h2v).2.2.2
  let x : BLPElem 2 := blpElem2 (1 / 5) (by norm_num) (by norm_num)
  let y : BLPElem 3 := blpElem3 (1 / 5) (1 / 5) (by norm_num) (by norm_num) (by norm_num)
  have hPerm : ∀ (σ : Fin (3 : ℕ+) → Fin (3 : ℕ+)), Function.Bijective σ →
      descEquiv blpGridDescOrig y (blpMinion.minor y σ) := fun σ hbij => by
    apply hDescOf
    intro π
    by_cases h0 : ∀ j : Fin 3, π j = 0
    · left; apply blpElem2_eq_of_val0
      erw [blpMinion_minor_val, blpMinion_minor_val]
      have hf : Finset.univ.filter (fun j : Fin (3 : ℕ+) => π j = 0) = Finset.univ := by
        ext j; rw [Finset.mem_filter]; simp only [Finset.mem_univ, iff_true, true_and]; exact h0 j
      rw [hf, y.sum_eq, (blpMinion.minor y σ).sum_eq]
    · by_cases h1 : ∀ j : Fin 3, π j = 1
      · left; apply blpElem2_eq_of_val0
        erw [blpMinion_minor_val, blpMinion_minor_val]
        have hf : Finset.univ.filter (fun j : Fin (3 : ℕ+) => π j = 0) = ∅ := by
          ext j; rw [Finset.mem_filter]
          simp only [Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          rw [h1 j]; decide
        rw [hf, Finset.sum_empty, Finset.sum_empty]
      · right
        have hValSum : ∀ (f : Fin (3 : ℕ+) → Fin (2 : ℕ+)),
            (∃ j, f j = 0) → (∃ j, f j = 1) →
            ∃ k : ℕ, 1 ≤ k ∧ k ≤ 4 ∧ (blpMinion.minor y f).val 0 = (k : ℚ) / 5 :=
          fun f ⟨a, ha⟩ ⟨b, hb⟩ => by
            let s := Finset.univ.filter (fun j : Fin (3 : ℕ+) => f j = 0)
            have hVal : (blpMinion.minor y f).val 0 =
                ∑ j ∈ s, (((if j.val = 2 then 3 else 1 : ℕ) : ℚ) / 5) := by
              rw [blpMinion_minor_val]
              refine Finset.sum_congr rfl fun j _ => ?_
              fin_cases j
              · rfl
              · rfl
              · change (y.val 2 : ℚ) = 3 / 5; simp [y]; norm_num
            rw [hVal, ← Finset.sum_div]
            refine ⟨∑ j ∈ s, (if j.val = 2 then 3 else 1 : ℕ), ?_, ?_, by
              rw [Nat.cast_sum]⟩
            · have hmem : a ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩
              have hle := Finset.single_le_sum
                (f := fun j : Fin (3 : ℕ+) => (if j.val = 2 then 3 else 1 : ℕ))
                (fun _ _ => Nat.zero_le _) hmem
              have ha1 : 1 ≤ (if a.val = 2 then 3 else 1 : ℕ) := by split_ifs <;> decide
              exact le_trans ha1 hle
            · have hbnot : b ∉ s := by
                intro hbm; have := (Finset.mem_filter.mp hbm).2
                rw [hb] at this; exact absurd this (by decide)
              have htot : ∑ j : Fin (3 : ℕ+), (if j.val = 2 then 3 else 1 : ℕ) = 5 := by
                change ∑ j : Fin 3, (if j.val = 2 then 3 else 1 : ℕ) = 5
                rw [Fin.sum_univ_three]; decide
              have hsub : s ⊆ Finset.univ.erase b := fun j hj =>
                Finset.mem_erase.mpr ⟨fun hjb => hbnot (hjb ▸ hj), Finset.mem_univ j⟩
              have hle := Finset.sum_le_sum_of_subset
                (f := fun j : Fin (3 : ℕ+) => (if j.val = 2 then 3 else 1 : ℕ)) hsub
              have herase := Finset.add_sum_erase Finset.univ
                (fun j : Fin (3 : ℕ+) => (if j.val = 2 then 3 else 1 : ℕ)) (Finset.mem_univ b)
              have hb1 : 1 ≤ (if b.val = 2 then 3 else 1 : ℕ) := by split_ifs <;> decide
              omega
        push Not at h0 h1
        obtain ⟨b, hb⟩ := h0; obtain ⟨a, ha⟩ := h1
        have hb1 : π b = 1 := by
          have : (π b).val < 2 := (π b).isLt
          exact Fin.ext (by
            have hne : (π b).val ≠ 0 := fun h => hb (Fin.ext h)
            change (π b).val = 1; omega)
        have ha0 : π a = 0 := by
          have : (π a).val < 2 := (π a).isLt
          exact Fin.ext (by
            have hne : (π a).val ≠ 1 := fun h => ha (Fin.ext h)
            change (π a).val = 0; omega)
        obtain ⟨a', ha'⟩ := hbij.2 a; obtain ⟨b', hb'⟩ := hbij.2 b
        refine ⟨hValSum π ⟨a, ha0⟩ ⟨b, hb1⟩, ?_⟩
        obtain ⟨k2, hk2a, hk2b, hk2⟩ := hValSum (π ∘ σ)
          ⟨a', by change π (σ a') = 0; rw [ha', ha0]⟩
          ⟨b', by change π (σ b') = 1; rw [hb', hb1]⟩
        have hcomp : blpMinion.minor (blpMinion.minor y σ) π = blpMinion.minor y (π ∘ σ) :=
          (blpMinion.minor_comp y π σ).symm
        rw [hcomp]; exact ⟨k2, hk2a, hk2b, hk2⟩
  refine ⟨x, y, by simp [x], by simp [x], ?_, ?_, ?_, ?_⟩
  · apply (quotMk_eq_iff blpGridDescOrig).mpr
    apply hDescOf
    intro π
    let τ : Fin (2 : ℕ+) → Fin (2 : ℕ+) := ![1, 0]
    have hcases : (π 0 = 0 ∧ π 1 = 0) ∨ (π 0 = 1 ∧ π 1 = 1) ∨
        (π 0 = 0 ∧ π 1 = 1) ∨ (π 0 = 1 ∧ π 1 = 0) := by
      have h0lt : (π 0).val < 2 := (π 0).isLt
      have h1lt : (π 1).val < 2 := (π 1).isLt
      rcases (show (π 0).val = 0 ∨ (π 0).val = 1 by omega) with h0 | h0 <;>
        rcases (show (π 1).val = 0 ∨ (π 1).val = 1 by omega) with h1 | h1
      · exact Or.inl ⟨Fin.ext h0, Fin.ext h1⟩
      · exact Or.inr (Or.inr (Or.inl ⟨Fin.ext h0, Fin.ext h1⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨Fin.ext h0, Fin.ext h1⟩))
      · exact Or.inr (Or.inl ⟨Fin.ext h0, Fin.ext h1⟩)
    rcases hcases with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
    · left; apply blpElem2_eq_of_val0
      erw [blpMinion_minor_val, blpMinion_minor_val]
      have hf : Finset.univ.filter (fun j : Fin (2 : ℕ+) => π j = 0) = Finset.univ := by
        ext j; rw [Finset.mem_filter]; simp only [Finset.mem_univ, iff_true, true_and]
        fin_cases j
        · exact h0
        · exact h1
      rw [hf, x.sum_eq, (blpMinion.minor x τ).sum_eq]
    · left; apply blpElem2_eq_of_val0
      erw [blpMinion_minor_val, blpMinion_minor_val]
      have hf : Finset.univ.filter (fun j : Fin (2 : ℕ+) => π j = 0) = ∅ := by
        ext j; rw [Finset.mem_filter]
        simp only [Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        fin_cases j
        · erw [h0]; decide
        · erw [h1]; decide
      rw [hf, Finset.sum_empty, Finset.sum_empty]
    · right
      have hL : (blpMinion.minor x π).val 0 = ((1 : ℕ) : ℚ) / 5 := by
        rw [blpMinion_minor_val]
        have hf : Finset.univ.filter (fun j : Fin (2 : ℕ+) => π j = 0) = {0} := by
          ext j; rw [Finset.mem_filter, Finset.mem_singleton]; simp only [Finset.mem_univ, true_and]
          fin_cases j
          · exact iff_of_true h0 rfl
          · exact iff_of_false (by erw [h1]; decide) (by decide)
        rw [hf, Finset.sum_singleton]; simp [x]
      have hR : (blpMinion.minor (blpMinion.minor x τ) π).val 0 = ((4 : ℕ) : ℚ) / 5 := by
        have hcomp : blpMinion.minor (blpMinion.minor x τ) π = blpMinion.minor x (π ∘ τ) :=
          (blpMinion.minor_comp x π τ).symm
        rw [hcomp, blpMinion_minor_val]
        have hf : Finset.univ.filter (fun j : Fin (2 : ℕ+) => (π ∘ τ) j = 0) = {1} := by
          ext j; rw [Finset.mem_filter, Finset.mem_singleton]; simp only [Finset.mem_univ, true_and]
          fin_cases j
          · exact iff_of_false (by change π 1 ≠ 0; rw [h1]; decide) (by decide)
          · exact iff_of_true (by change π 0 = 0; exact h0) rfl
        rw [hf, Finset.sum_singleton]; simp [x]; norm_num
      exact ⟨⟨1, by decide, by decide, hL⟩, ⟨4, by decide, by decide, hR⟩⟩
    · right
      have hL : (blpMinion.minor x π).val 0 = ((4 : ℕ) : ℚ) / 5 := by
        rw [blpMinion_minor_val]
        have hf : Finset.univ.filter (fun j : Fin (2 : ℕ+) => π j = 0) = {1} := by
          ext j; rw [Finset.mem_filter, Finset.mem_singleton]; simp only [Finset.mem_univ, true_and]
          fin_cases j
          · exact iff_of_false (by erw [h0]; decide) (by decide)
          · exact iff_of_true h1 rfl
        rw [hf, Finset.sum_singleton]; simp [x]; norm_num
      have hR : (blpMinion.minor (blpMinion.minor x τ) π).val 0 = ((1 : ℕ) : ℚ) / 5 := by
        have hcomp : blpMinion.minor (blpMinion.minor x τ) π = blpMinion.minor x (π ∘ τ) :=
          (blpMinion.minor_comp x π τ).symm
        rw [hcomp, blpMinion_minor_val]
        have hf : Finset.univ.filter (fun j : Fin (2 : ℕ+) => (π ∘ τ) j = 0) = {0} := by
          ext j; rw [Finset.mem_filter, Finset.mem_singleton]; simp only [Finset.mem_univ, true_and]
          fin_cases j
          · exact iff_of_true (by change π 1 = 0; exact h1) rfl
          · exact iff_of_false (by change π 0 ≠ 0; rw [h0]; decide) (by decide)
        rw [hf, Finset.sum_singleton]; simp [x]
      exact ⟨⟨4, by decide, by decide, hL⟩, ⟨1, by decide, by decide, hR⟩⟩
  · exact (quotMk_eq_iff blpGridDescOrig).mpr (hPerm ![2, 0, 1] (by
      refine ⟨fun a b h => by
        fin_cases a <;> fin_cases b <;> first | rfl | exact absurd h (by decide),
        fun b => by fin_cases b <;> [exact ⟨1, rfl⟩; exact ⟨2, rfl⟩; exact ⟨0, rfl⟩]⟩))
  · exact (quotMk_eq_iff blpGridDescOrig).mpr (hPerm ![1, 2, 0] (by
      refine ⟨fun a b h => by
        fin_cases a <;> fin_cases b <;> first | rfl | exact absurd h (by decide),
        fun b => by fin_cases b <;> [exact ⟨2, rfl⟩; exact ⟨0, rfl⟩; exact ⟨1, rfl⟩]⟩))
  · have hxy : x = blpMinion.minor y (![0, 1, 1] : Fin (3 : ℕ+) → Fin (2 : ℕ+)) := by
      have hm : (![0, 1, 1] : Fin (3 : ℕ+) → Fin (2 : ℕ+)) = projCoord2 (n := 3) 0 := by
        funext k; fin_cases k <;> rfl
      rw [hm]; exact blpElem2_eq_of_val0 (by rw [blp_minor_projCoord2_val0]; rfl)
    rw [hxy]; rfl

/-! ### Repaired `blpGridDesc` Stability, Embeddings, Internality, and Pattern -/

/-- First check map `Fin 4 → Fin 2` for `E_1` in `blpGridInterp`. -/
@[expose] def bgMapE1c0 : Fin (4 : ℕ+) → Fin (2 : ℕ+) := ![0, 1, 0, 1]
/-- Second check map `Fin 4 → Fin 2` for `E_1` in `blpGridInterp`. -/
@[expose] def bgMapE1c1 : Fin (4 : ℕ+) → Fin (2 : ℕ+) := ![1, 0, 0, 1]
/-- First endpoint projection `Fin 4 → Fin 2` for `E_1` in `blpGridInterp`. -/
@[expose] def bgMapE1p0 : Fin (4 : ℕ+) → Fin (2 : ℕ+) := ![0, 0, 1, 1]
/-- Second endpoint projection `Fin 4 → Fin 2` for `E_1` in `blpGridInterp`. -/
@[expose] def bgMapE1p1 : Fin (4 : ℕ+) → Fin (2 : ℕ+) := ![0, 1, 1, 1]
/-- First check map `Fin 5 → Fin 2` for `E_2` in `blpGridInterp`. -/
@[expose] def bgMapE2c0 : Fin (5 : ℕ+) → Fin (2 : ℕ+) := ![0, 1, 1, 0, 1]
/-- Second check map `Fin 5 → Fin 2` for `E_2` in `blpGridInterp`. -/
@[expose] def bgMapE2c1 : Fin (5 : ℕ+) → Fin (2 : ℕ+) := ![1, 0, 1, 0, 1]
/-- Third check map `Fin 5 → Fin 2` for `E_2` in `blpGridInterp`. -/
@[expose] def bgMapE2c2 : Fin (5 : ℕ+) → Fin (2 : ℕ+) := ![1, 1, 0, 0, 1]
/-- First endpoint projection `Fin 5 → Fin 2` for `E_2` in `blpGridInterp`. -/
@[expose] def bgMapE2p0 : Fin (5 : ℕ+) → Fin (2 : ℕ+) := ![0, 0, 0, 1, 1]
/-- Second endpoint projection `Fin 5 → Fin 2` for `E_2` in `blpGridInterp`. -/
@[expose] def bgMapE2p1 : Fin (5 : ℕ+) → Fin (2 : ℕ+) := ![0, 1, 1, 1, 1]

/-- Coordinate 0 of `g.minor bgMapE1c0`. -/
theorem blpGrid_minor_E1_check0 (g : BLPElem 4) :
    (blpMinion.minor g bgMapE1c0).val 0 = g.val 0 + g.val 2 := by
  have h : Finset.univ.filter (fun j : Fin (4 : ℕ+) => bgMapE1c0 j = 0) = {0, 2} := by
    ext j; fin_cases j <;> decide
  rw [blpMinion_minor_val]
  rw [h, Finset.sum_pair (by decide)]

/-- Coordinate 0 of `g.minor bgMapE1c1`. -/
theorem blpGrid_minor_E1_check1 (g : BLPElem 4) :
    (blpMinion.minor g bgMapE1c1).val 0 = g.val 1 + g.val 2 := by
  have h : Finset.univ.filter (fun j : Fin (4 : ℕ+) => bgMapE1c1 j = 0) = {1, 2} := by
    ext j; fin_cases j <;> decide
  rw [blpMinion_minor_val]
  rw [h, Finset.sum_pair (by decide)]

/-- Coordinate 0 of `g.minor bgMapE1p0`. -/
theorem blpGrid_minor_E1_p0 (g : BLPElem 4) :
    (blpMinion.minor g bgMapE1p0).val 0 = g.val 0 + g.val 1 := by
  have h : Finset.univ.filter (fun j : Fin (4 : ℕ+) => bgMapE1p0 j = 0) = {0, 1} := by
    ext j; fin_cases j <;> decide
  rw [blpMinion_minor_val]
  rw [h, Finset.sum_pair (by decide)]

/-- Coordinate 0 of `g.minor bgMapE1p1`. -/
theorem blpGrid_minor_E1_p1 (g : BLPElem 4) :
    (blpMinion.minor g bgMapE1p1).val 0 = g.val 0 := by
  have h : Finset.univ.filter (fun j : Fin (4 : ℕ+) => bgMapE1p1 j = 0) = {0} := by
    ext j; fin_cases j <;> decide
  rw [blpMinion_minor_val]
  rw [h, Finset.sum_singleton]

/-- Coordinate 0 of `g.minor bgMapE2c0`. -/
theorem blpGrid_minor_E2_check0 (g : BLPElem 5) :
    (blpMinion.minor g bgMapE2c0).val 0 = g.val 0 + g.val 3 := by
  have h : Finset.univ.filter (fun j : Fin (5 : ℕ+) => bgMapE2c0 j = 0) = {0, 3} := by
    ext j; fin_cases j <;> decide
  rw [blpMinion_minor_val]
  rw [h, Finset.sum_pair (by decide)]

/-- Coordinate 0 of `g.minor bgMapE2c1`. -/
theorem blpGrid_minor_E2_check1 (g : BLPElem 5) :
    (blpMinion.minor g bgMapE2c1).val 0 = g.val 1 + g.val 3 := by
  have h : Finset.univ.filter (fun j : Fin (5 : ℕ+) => bgMapE2c1 j = 0) = {1, 3} := by
    ext j; fin_cases j <;> decide
  rw [blpMinion_minor_val]
  rw [h, Finset.sum_pair (by decide)]

/-- Coordinate 0 of `g.minor bgMapE2c2`. -/
theorem blpGrid_minor_E2_check2 (g : BLPElem 5) :
    (blpMinion.minor g bgMapE2c2).val 0 = g.val 2 + g.val 3 := by
  have h : Finset.univ.filter (fun j : Fin (5 : ℕ+) => bgMapE2c2 j = 0) = {2, 3} := by
    ext j; fin_cases j <;> decide
  rw [blpMinion_minor_val]
  rw [h, Finset.sum_pair (by decide)]

/-- Coordinate 0 of `g.minor bgMapE2p0`. -/
theorem blpGrid_minor_E2_p0 (g : BLPElem 5) :
    (blpMinion.minor g bgMapE2p0).val 0 = g.val 0 + g.val 1 + g.val 2 := by
  have h : Finset.univ.filter (fun j : Fin (5 : ℕ+) => bgMapE2p0 j = 0) = {0, 1, 2} := by
    ext j; fin_cases j <;> decide
  rw [blpMinion_minor_val]
  rw [h, Finset.sum_insert (by decide), Finset.sum_pair (by decide)]; ring

/-- Coordinate 0 of `g.minor bgMapE2p1`. -/
theorem blpGrid_minor_E2_p1 (g : BLPElem 5) :
    (blpMinion.minor g bgMapE2p1).val 0 = g.val 0 := by
  have h : Finset.univ.filter (fun j : Fin (5 : ℕ+) => bgMapE2p1 j = 0) = {0} := by
    ext j; fin_cases j <;> decide
  rw [blpMinion_minor_val]
  rw [h, Finset.sum_singleton]

/-- **Claim 1 (`main.tex:2063`)**: `blpGridInterp` is `blpGridDesc`-stable. -/
theorem blpGridInterp_isDescStable : blpGridInterp.IsDescStable blpGridDesc := by
  refine ⟨isDescStable_of_mem_desc blpGridDesc ⟨0, by decide⟩, fun R f g hfg hf => ?_⟩
  cases R with
  | O => exact isDescStable_of_mem_desc blpGridDesc ⟨1, by decide⟩ hfg hf
  | E1 =>
    have h0 := hfg ⟨2, by decide⟩ bgMapE1c0
    have h1 := hfg ⟨2, by decide⟩ bgMapE1c1
    change (blpMinion.minor f bgMapE1c0).val 0 = 1 / 2 ↔
      (blpMinion.minor g bgMapE1c0).val 0 = 1 / 2 at h0
    change (blpMinion.minor f bgMapE1c1).val 0 = 1 / 2 ↔
      (blpMinion.minor g bgMapE1c1).val 0 = 1 / 2 at h1
    erw [blpGrid_minor_E1_check0, blpGrid_minor_E1_check0] at h0
    erw [blpGrid_minor_E1_check1, blpGrid_minor_E1_check1] at h1
    exact ⟨h0.mp hf.1, h1.mp hf.2⟩
  | E2 =>
    have h0 := hfg ⟨3, by decide⟩ bgMapE2c0
    have h1 := hfg ⟨3, by decide⟩ bgMapE2c1
    have h2 := hfg ⟨3, by decide⟩ bgMapE2c2
    change (blpMinion.minor f bgMapE2c0).val 0 = 1 / 3 ↔
      (blpMinion.minor g bgMapE2c0).val 0 = 1 / 3 at h0
    change (blpMinion.minor f bgMapE2c1).val 0 = 1 / 3 ↔
      (blpMinion.minor g bgMapE2c1).val 0 = 1 / 3 at h1
    change (blpMinion.minor f bgMapE2c2).val 0 = 1 / 3 ↔
      (blpMinion.minor g bgMapE2c2).val 0 = 1 / 3 at h2
    erw [blpGrid_minor_E2_check0, blpGrid_minor_E2_check0] at h0
    erw [blpGrid_minor_E2_check1, blpGrid_minor_E2_check1] at h1
    erw [blpGrid_minor_E2_check2, blpGrid_minor_E2_check2] at h2
    exact ⟨h0.mp hf.1, h1.mp hf.2.1, h2.mp hf.2.2⟩

/-- Explicit computable embedding `Γ → S_I` via `(m, n) ↦ (1/(2^(m-1) 3^(n-1)), ...)`
(`main.tex:2046-2048`). -/
def blpGridEmbed : RelHom gridStruct (globalStruct blpGridInterp) where
  toFun p :=
    let d : ℕ := 2 ^ (p.fst.val - 1) * 3 ^ (p.snd.val - 1)
    have hd : 1 ≤ d := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
    ⟨blpElem2 (1 / (d : ℚ)) (by positivity)
      (by rw [div_le_one (by exact_mod_cast hd)]; exact_mod_cast hd),
     ⟨p.fst.val - 1, p.snd.val - 1, rfl⟩⟩
  map_rel R t ht := by
    cases R with
    | O =>
      have h0 : t 0 = ⟨1, 1⟩ := ht
      refine ⟨blpOne2, rfl, fun i => ?_⟩
      fin_cases i; erw [blpMinion.minor_id]
      exact blpElem2_eq_of_val0 (by
        change 1 / ((2 ^ ((t 0).fst.val - 1) * 3 ^ ((t 0).snd.val - 1) : ℕ) : ℚ) = 1
        rw [h0]; norm_num)
    | E1 =>
      have ht1 : t 1 = ⟨(t 0).fst + 1, (t 0).snd⟩ := ht
      set d : ℕ := 2 ^ ((t 0).fst.val - 1) * 3 ^ ((t 0).snd.val - 1)
      have hd : 1 ≤ d := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
      refine ⟨blpGridE1Elem d hd, ⟨by simp, by simp⟩, fun i => ?_⟩
      fin_cases i
      · exact blpElem2_eq_of_val0 (by
          change 1 / (d : ℚ) = (blpMinion.minor (blpGridE1Elem d hd) bgMapE1p0).val 0
          rw [blpGrid_minor_E1_p0]; dsimp [blpGridE1Elem]; ring)
      · exact blpElem2_eq_of_val0 (by
          change 1 / ((2 ^ ((t 1).fst.val - 1) * 3 ^ ((t 1).snd.val - 1) : ℕ) : ℚ) =
            (blpMinion.minor (blpGridE1Elem d hd) bgMapE1p1).val 0
          rw [blpGrid_minor_E1_p1]; dsimp [blpGridE1Elem]; rw [ht1]
          have hp := (t 0).fst.pos
          have hsub : ((t 0).fst + 1 : ℕ+).val - 1 = ((t 0).fst.val - 1) + 1 := by
            rw [PNat.add_coe, PNat.val_ofNat]; omega
          rw [hsub, pow_succ]; dsimp only [d]; push_cast; ring)
    | E2 =>
      have ht1 : t 1 = ⟨(t 0).fst, (t 0).snd + 1⟩ := ht
      set d : ℕ := 2 ^ ((t 0).fst.val - 1) * 3 ^ ((t 0).snd.val - 1)
      have hd : 1 ≤ d := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
      refine ⟨blpGridE2Elem d hd, ⟨by simp, by simp, by simp⟩, fun i => ?_⟩
      fin_cases i
      · exact blpElem2_eq_of_val0 (by
          change 1 / (d : ℚ) = (blpMinion.minor (blpGridE2Elem d hd) bgMapE2p0).val 0
          rw [blpGrid_minor_E2_p0]; dsimp [blpGridE2Elem]; ring)
      · exact blpElem2_eq_of_val0 (by
          change 1 / ((2 ^ ((t 1).fst.val - 1) * 3 ^ ((t 1).snd.val - 1) : ℕ) : ℚ) =
            (blpMinion.minor (blpGridE2Elem d hd) bgMapE2p1).val 0
          rw [blpGrid_minor_E2_p1]; dsimp [blpGridE2Elem]; rw [ht1]
          have hp := (t 0).snd.pos
          have hsub : ((t 0).snd + 1 : ℕ+).val - 1 = ((t 0).snd.val - 1) + 1 := by
            rw [PNat.add_coe, PNat.val_ofNat]; omega
          rw [hsub, pow_succ]; dsimp only [d]; push_cast; ring)

/-- Backwards homomorphism `S_I → Γ` for `blpGridInterp`. -/
noncomputable def blpGridProj : RelHom (globalStruct blpGridInterp) gridStruct where
  toFun x :=
    let m := x.2.choose
    let n := x.2.choose_spec.choose
    ⟨⟨m + 1, Nat.succ_pos _⟩, ⟨n + 1, Nat.succ_pos _⟩⟩
  map_rel R t ht := by
    have hsp : ∀ x : (globalStruct blpGridInterp).Dom,
        x.val.val 0 = 1 / ((2 ^ x.2.choose * 3 ^ x.2.choose_spec.choose : ℕ) : ℚ) :=
      fun x => x.2.choose_spec.choose_spec
    have hInvEq : ∀ a b : ℕ, 0 < a → 0 < b → (1 : ℚ) / (a : ℚ) = 1 / (b : ℚ) → a = b :=
      fun a b ha hb h => by
        have ha' : (0 : ℚ) < a := by exact_mod_cast ha
        have hb' : (0 : ℚ) < b := by exact_mod_cast hb
        have hq : (a : ℚ) = (b : ℚ) := by field_simp at h; linarith
        exact Nat.cast_injective hq
    cases R with
    | O =>
      obtain ⟨g, hg, hgt⟩ := ht
      have h0 := congrArg (fun x : BLPElem 2 => x.val 0) (hgt 0)
      erw [blpMinion.minor_id] at h0
      have hg0 : g.val 0 = 1 := hg
      have heq := hInvEq (2 ^ (t 0).2.choose * 3 ^ (t 0).2.choose_spec.choose) (2 ^ 0 * 3 ^ 0)
        (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))) (by decide)
        (by erw [← hsp (t 0), h0, hg0]; norm_num)
      obtain ⟨hm, hn⟩ := pow2_mul_pow3_inj heq
      exact GridPt.ext (PNat.eq (by change (t 0).2.choose + 1 = 1; omega))
        (PNat.eq (by change (t 0).2.choose_spec.choose + 1 = 1; omega))
    | E1 =>
      obtain ⟨g, hg, hgt⟩ := ht
      let g' : BLPElem 4 := g
      have h0 := (congrArg (fun x : BLPElem 2 => x.val 0) (hgt 0)).trans (blpGrid_minor_E1_p0 g')
      have h1 := (congrArg (fun x : BLPElem 2 => x.val 0) (hgt 1)).trans (blpGrid_minor_E1_p1 g')
      have ⟨hge0, hge1⟩ : g'.val 0 + g'.val 2 = 1 / 2 ∧ g'.val 1 + g'.val 2 = 1 / 2 := hg
      have hg01 : g'.val 0 = g'.val 1 := by linarith
      have hdiv : (1 : ℚ) / ((2 ^ (t 1).2.choose * 3 ^ (t 1).2.choose_spec.choose : ℕ) : ℚ) =
          1 / ((2 ^ ((t 0).2.choose + 1) * 3 ^ (t 0).2.choose_spec.choose : ℕ) : ℚ) := by
        erw [← hsp (t 1), h1, pow_succ]
        have h2g : 2 * g'.val 0 =
            1 / ((2 ^ (t 0).2.choose * 3 ^ (t 0).2.choose_spec.choose : ℕ) : ℚ) := by
          erw [← hsp (t 0), h0, hg01]; ring
        rw [show g'.val 0 = (2 * g'.val 0) / 2 by ring, h2g]; push_cast; ring
      have heq := hInvEq _ _
        (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)))
        (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))) hdiv
      obtain ⟨hm, hn⟩ := pow2_mul_pow3_inj heq
      refine GridPt.ext (PNat.eq ?_) (PNat.eq ?_)
      · change (t 1).2.choose + 1 = ((t 0).2.choose + 1) + 1; omega
      · change (t 1).2.choose_spec.choose + 1 = (t 0).2.choose_spec.choose + 1; omega
    | E2 =>
      obtain ⟨g, hg, hgt⟩ := ht
      let g' : BLPElem 5 := g
      have h0 := (congrArg (fun x : BLPElem 2 => x.val 0) (hgt 0)).trans (blpGrid_minor_E2_p0 g')
      have h1 := (congrArg (fun x : BLPElem 2 => x.val 0) (hgt 1)).trans (blpGrid_minor_E2_p1 g')
      have ⟨hge0, hge1, hge2⟩ : g'.val 0 + g'.val 3 = 1 / 3 ∧ g'.val 1 + g'.val 3 = 1 / 3 ∧
          g'.val 2 + g'.val 3 = 1 / 3 := hg
      have hg01 : g'.val 0 = g'.val 1 := by linarith
      have hg02 : g'.val 0 = g'.val 2 := by linarith
      have hdiv : (1 : ℚ) / ((2 ^ (t 1).2.choose * 3 ^ (t 1).2.choose_spec.choose : ℕ) : ℚ) =
          1 / ((2 ^ (t 0).2.choose * 3 ^ ((t 0).2.choose_spec.choose + 1) : ℕ) : ℚ) := by
        erw [← hsp (t 1), h1, pow_succ]
        have h3g : 3 * g'.val 0 =
            1 / ((2 ^ (t 0).2.choose * 3 ^ (t 0).2.choose_spec.choose : ℕ) : ℚ) := by
          erw [← hsp (t 0), h0, ← hg01, ← hg02]; ring
        rw [show g'.val 0 = (3 * g'.val 0) / 3 by ring, h3g]; push_cast; ring
      have heq := hInvEq _ _
        (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)))
        (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))) hdiv
      obtain ⟨hm, hn⟩ := pow2_mul_pow3_inj heq
      refine GridPt.ext (PNat.eq ?_) (PNat.eq ?_)
      · change (t 1).2.choose + 1 = (t 0).2.choose + 1; omega
      · change (t 1).2.choose_spec.choose + 1 = ((t 0).2.choose_spec.choose + 1) + 1; omega

/-- `blpGridEmbed` is computable in the plain encoding of `M_BLP` (`main.tex:2048`). -/
theorem computable_blpGridEmbed :
    Computable (fun p : GridPt =>
      (⟨blpGridInterp.dom.ar, (blpGridEmbed p).val⟩ : blpMinion.Total)) := by
  let _ : Primcodable {l : List (ℕ × ℕ) // isValidBLPRaw l = true} :=
    Primcodable.subtype (Primrec.eq.comp primrec_isValidBLPRaw (Primrec.const true))
  have hp : Primrec (fun p : GridPt => GridPt.equivProd p) :=
    Primrec.of_equiv (e := GridPt.equivProd)
  have hpow : ∀ b : ℕ, Primrec (fun n : ℕ => b ^ n) := fun b =>
    (Primrec.list_foldl Primrec.list_range (Primrec.const 1)
      (show Primrec₂ (fun (_ : ℕ) (p : ℕ × ℕ) => p.1 * b) from
        Primrec.nat_mul.comp (Primrec.fst.comp Primrec.snd) (Primrec.const b))).of_eq fun n => by
      suffices ∀ (l : List ℕ) (acc : ℕ), l.foldl (fun a _ => a * b) acc = acc * b ^ l.length by
        simpa using this (List.range n) 1
      intro l; induction l with
      | nil => intro acc; simp
      | cons _ tl ih =>
        intro acc; simp only [List.foldl_cons, List.length_cons, ih, pow_succ']; ring
  have hd : Primrec (fun p : GridPt => 2 ^ (p.fst.val - 1) * 3 ^ (p.snd.val - 1)) :=
    (Primrec.nat_mul.comp
      ((hpow 2).comp (Primrec.fst.comp hp))
      ((hpow 3).comp (Primrec.snd.comp hp))).of_eq fun _ => rfl
  have hraw : Primrec (fun p : GridPt =>
      let d := 2 ^ (p.fst.val - 1) * 3 ^ (p.snd.val - 1)
      if d = 1 then [(1, 1), (0, 1)] else [(1, d), (d - 1, d)]) :=
    Primrec.ite (Primrec.eq.comp hd (Primrec.const 1))
      (Primrec.const [(1, 1), (0, 1)])
      (Primrec.list_cons.comp (Primrec.pair (Primrec.const 1) hd)
        (Primrec.list_cons.comp (Primrec.pair (Primrec.nat_sub.comp hd (Primrec.const 1)) hd)
          (Primrec.const [])))
  have heq : ∀ p : GridPt,
      blpTotalToRaw ⟨blpGridInterp.dom.ar, (blpGridEmbed p).val⟩ =
        let d := 2 ^ (p.fst.val - 1) * 3 ^ (p.snd.val - 1)
        if d = 1 then [(1, 1), (0, 1)] else [(1, d), (d - 1, d)] := by
    intro p
    set d := 2 ^ (p.fst.val - 1) * 3 ^ (p.snd.val - 1)
    have hdPos : 1 ≤ d := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
    change [(((1 / (d : ℚ)).num.toNat), (1 / (d : ℚ)).den),
      (((1 - 1 / (d : ℚ)).num.toNat), (1 - 1 / (d : ℚ)).den)] = _
    by_cases hd1 : d = 1
    · rw [hd1]; norm_num
    · simp only [hd1, ↓reduceIte]
      have hcop : Nat.Coprime (d - 1) d := by
        have h1 : d = (d - 1) + 1 := by omega
        rw [h1]; exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
      let q1 : ℚ := ⟨1, d, by omega, by simp⟩
      let q2 : ℚ := ⟨((d - 1 : ℕ) : ℤ), d, by omega, by simpa using hcop⟩
      have hq1 : (1 : ℚ) / (d : ℚ) = q1 := by simpa [q1] using Rat.num_div_den q1
      have hq2 : (1 : ℚ) - 1 / (d : ℚ) = q2 := by
        have hq2' : ((d - 1 : ℕ) : ℚ) / (d : ℚ) = q2 := by simpa [q2] using Rat.num_div_den q2
        rw [← hq2']
        have hsub : ((d - 1 : ℕ) : ℚ) = (d : ℚ) - 1 := by rw [Nat.cast_sub hdPos]; simp
        have hdn : (d : ℚ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
        rw [hsub]; field_simp
      rw [hq2, hq1]; simp [q1, q2]
  have hsub : Primrec (fun p : GridPt =>
      blpTotalEquivValidRaw ⟨blpGridInterp.dom.ar, (blpGridEmbed p).val⟩) :=
    Primrec.subtype_mk (hraw.of_eq fun p => by erw [blpTotalEquivValidRaw_val]; exact (heq p).symm)
  exact ((Primrec.of_equiv_symm (e := blpTotalEquivValidRaw)).comp hsub).of_eq (fun p =>
    blpTotalEquivValidRaw.symm_apply_apply _) |>.to_comp

/-- Quotient fixpoint under `[0, 0]` forces coordinate 0 equal to `1`. -/
theorem blpGrid_quot_O_of_fix {q : (quotMinion blpGridDesc).Elem 2}
    (hq : q = (quotMinion blpGridDesc).minor q (![0, 0] : Fin (2 : ℕ+) → Fin (2 : ℕ+))) :
    ∀ f : BLPElem 2, (quotMk blpGridDesc).toFun f = q → f.val 0 = 1 := by
  intro f hf; subst hf
  let π00 : Fin (2 : ℕ+) → Fin (2 : ℕ+) := ![0, 0]
  have heq : descEquiv blpGridDesc f (blpMinion.minor f π00) := (quotMk_eq_iff blpGridDesc).mp hq
  have h1 : (blpMinion.minor f π00).val 0 = 1 := by
    rw [blpMinion_minor_val]
    have hfilt : Finset.univ.filter (fun j : Fin (2 : ℕ+) => π00 j = 0) = Finset.univ := by
      ext j; fin_cases j <;> decide
    rw [hfilt]; exact f.sum_eq
  exact isDescStable_of_mem_desc blpGridDesc ⟨1, by decide⟩ (descEquiv_symm _ heq) h1

/-- Quotient fixpoint under `[1, 0]` forces coordinate 0 equal to `1 / 2`. -/
theorem blpGrid_quot_half_of_swap {q : (quotMinion blpGridDesc).Elem 2}
    (hq : q = (quotMinion blpGridDesc).minor q (![1, 0] : Fin (2 : ℕ+) → Fin (2 : ℕ+))) :
    ∀ f : BLPElem 2, (quotMk blpGridDesc).toFun f = q → f.val 0 = 1 / 2 := by
  intro f hf; subst hf
  let π10 : Fin (2 : ℕ+) → Fin (2 : ℕ+) := ![1, 0]
  have heq : descEquiv blpGridDesc f (blpMinion.minor f π10) := (quotMk_eq_iff blpGridDesc).mp hq
  have hlt := heq ⟨4, by decide⟩ id
  erw [blpMinion.minor_id, blpMinion.minor_id] at hlt
  change f.val 0 < 1 / 2 ↔ (blpMinion.minor f π10).val 0 < 1 / 2 at hlt
  have hval : (blpMinion.minor f π10).val 0 = 1 - f.val 0 := by
    rw [blpMinion_minor_val]
    have hf : Finset.univ.filter (fun j : Fin (2 : ℕ+) => π10 j = 0) = {1} := by
      ext j; fin_cases j <;> decide
    rw [hf, Finset.sum_singleton]
    have hs := blp_sum_2 f; linarith
  rw [hval] at hlt
  rcases lt_trichotomy (f.val 0) (1 / 2) with h1 | h2 | h3
  · have := hlt.mp h1; linarith
  · exact h2
  · have := hlt.mpr (by linarith); linarith

/-- Quotient cyclic invariance forces coordinate 0 equal to `1 / 3`. -/
theorem blpGrid_quot_third_of_cyc {q : (quotMinion blpGridDesc).Elem 2}
    {y : (quotMinion blpGridDesc).Elem 3}
    (h1 : y = (quotMinion blpGridDesc).minor y (![2, 0, 1] : Fin (3 : ℕ+) → Fin (3 : ℕ+)))
    (h2 : y = (quotMinion blpGridDesc).minor y (![1, 2, 0] : Fin (3 : ℕ+) → Fin (3 : ℕ+)))
    (h3 : q = (quotMinion blpGridDesc).minor y (![0, 1, 1] : Fin (3 : ℕ+) → Fin (2 : ℕ+))) :
    ∀ f : BLPElem 2, (quotMk blpGridDesc).toFun f = q → f.val 0 = 1 / 3 := by
  intro f hf; subst hf
  obtain ⟨ry, hry⟩ := Quotient.exists_rep y
  rw [← hry] at h1 h2 h3
  let σ1 : Fin (3 : ℕ+) → Fin (3 : ℕ+) := ![2, 0, 1]
  let σ2 : Fin (3 : ℕ+) → Fin (3 : ℕ+) := ![1, 2, 0]
  have hd1 : descEquiv blpGridDesc ry (blpMinion.minor ry σ1) := (quotMk_eq_iff blpGridDesc).mp h1
  have hd2 : descEquiv blpGridDesc ry (blpMinion.minor ry σ2) := (quotMk_eq_iff blpGridDesc).mp h2
  have hd3 : descEquiv blpGridDesc f (blpMinion.minor ry (projCoord2 (n := 3) 0)) := by
    have hm : (![0, 1, 1] : Fin (3 : ℕ+) → Fin (2 : ℕ+)) = projCoord2 (n := 3) 0 := by
      funext k; fin_cases k <;> rfl
    rw [hm] at h3; exact (quotMk_eq_iff blpGridDesc).mp h3
  have hs1 : (blpMinion.minor ry σ1).val 0 = ry.val 1 := by
    erw [blpMinion_minor_val]
    have hf : Finset.univ.filter (fun j : Fin (3 : ℕ+) => σ1 j = 0) = {1} := by
      ext j; fin_cases j <;> decide
    rw [hf, Finset.sum_singleton]
  have hs2 : (blpMinion.minor ry σ2).val 0 = ry.val 2 := by
    erw [blpMinion_minor_val]
    have hf : Finset.univ.filter (fun j : Fin (3 : ℕ+) => σ2 j = 0) = {2} := by
      ext j; fin_cases j <;> decide
    rw [hf, Finset.sum_singleton]
  have hlt1 := hd1 ⟨5, by decide⟩ (projCoord2 (n := 3) 0)
  have hlt2 := hd2 ⟨5, by decide⟩ (projCoord2 (n := 3) 0)
  change (blpMinion.minor ry (projCoord2 (n := 3) 0)).val 0 < 1 / 3 ↔
    (blpMinion.minor (blpMinion.minor ry σ1) (projCoord2 (n := 3) 0)).val 0 < 1 / 3 at hlt1
  change (blpMinion.minor ry (projCoord2 (n := 3) 0)).val 0 < 1 / 3 ↔
    (blpMinion.minor (blpMinion.minor ry σ2) (projCoord2 (n := 3) 0)).val 0 < 1 / 3 at hlt2
  erw [blp_minor_projCoord2_val0, blp_minor_projCoord2_val0, hs1] at hlt1
  erw [blp_minor_projCoord2_val0, blp_minor_projCoord2_val0, hs2] at hlt2
  have hsum := blp_sum_3 ry
  have hge0 : 1 / 3 ≤ ry.val 0 := by
    by_contra hlt; push Not at hlt
    have h1' := hlt1.mp hlt; have h2' := hlt2.mp hlt; linarith
  have hge1 : 1 / 3 ≤ ry.val 1 := by
    by_contra hlt; push Not at hlt; have := hlt1.mpr hlt; linarith
  have hge2 : 1 / 3 ≤ ry.val 2 := by
    by_contra hlt; push Not at hlt; have := hlt2.mpr hlt; linarith
  have hry0 : ry.val 0 = 1 / 3 := by linarith
  exact isDescStable_of_mem_desc blpGridDesc ⟨3, by decide⟩ (descEquiv_symm _ hd3)
    ((blp_minor_projCoord2_val0 ry 0).trans hry0)

/-- **Claims 2–7 (`main.tex:2065-2150`, repaired with `blpGridDesc`)**:
`blpGridInterp` is internal at arity `5` w.r.t. `blpGridDesc`. -/
theorem blpGridInterp_isInternal : blpGridInterp.IsInternal blpGridDesc 5 := by
  have hstab := blpGridInterp_isDescStable
  let blpHalf2 : BLPElem 2 := blpElem2 (1 / 2) (by norm_num) (by norm_num)
  let blpThird3 : BLPElem 3 := blpElem3 (1 / 3) (1 / 3) (by norm_num) (by norm_num) (by norm_num)
  let blpThird2 : BLPElem 2 := blpElem2 (1 / 3) (by norm_num) (by norm_num)
  let π00 : Fin (2 : ℕ+) → Fin (2 : ℕ+) := ![0, 0]
  let π10 : Fin (2 : ℕ+) → Fin (2 : ℕ+) := ![1, 0]
  let σ1 : Fin (3 : ℕ+) → Fin (3 : ℕ+) := ![2, 0, 1]
  let σ2 : Fin (3 : ℕ+) → Fin (3 : ℕ+) := ![1, 2, 0]
  have hFO : ∀ (F : PartialMinionHom blpMinion (quotMinion blpGridDesc) 5) (r : BLPElem 2),
      (quotMk blpGridDesc).toFun r = F.toFun (by decide) blpOne2 → r.val 0 = 1 := by
    intro F r hr
    have hfix : blpOne2 = blpMinion.minor blpOne2 π00 := by
      apply blpElem2_eq_of_val0
      rw [blpMinion_minor_val]
      have hf : Finset.univ.filter (fun j : Fin (2 : ℕ+) => π00 j = 0) = Finset.univ := by
        ext j; fin_cases j <;> decide
      rw [hf]; exact blpOne2.sum_eq.symm
    have hFq : F.toFun (by decide) blpOne2 =
        (quotMinion blpGridDesc).minor (F.toFun (by decide) blpOne2) π00 := by
      rw [← F.map_minor (by decide) (by decide) blpOne2 π00, ← hfix]
    exact blpGrid_quot_O_of_fix hFq r hr
  have hFHalf : ∀ (F : PartialMinionHom blpMinion (quotMinion blpGridDesc) 5) (r : BLPElem 2),
      (quotMk blpGridDesc).toFun r = F.toFun (by decide) blpHalf2 → r.val 0 = 1 / 2 := by
    intro F r hr
    have hfix : blpHalf2 = blpMinion.minor blpHalf2 π10 := by
      apply blpElem2_eq_of_val0
      rw [blpMinion_minor_val]
      have hf : Finset.univ.filter (fun j : Fin (2 : ℕ+) => π10 j = 0) = {1} := by
        ext j; fin_cases j <;> decide
      rw [hf, Finset.sum_singleton]; simp [blpHalf2]; norm_num
    have hFq : F.toFun (by decide) blpHalf2 =
        (quotMinion blpGridDesc).minor (F.toFun (by decide) blpHalf2) π10 := by
      rw [← F.map_minor (by decide) (by decide) blpHalf2 π10, ← hfix]
    exact blpGrid_quot_half_of_swap hFq r hr
  have hFThird : ∀ (F : PartialMinionHom blpMinion (quotMinion blpGridDesc) 5) (r : BLPElem 2),
      (quotMk blpGridDesc).toFun r = F.toFun (by decide) blpThird2 → r.val 0 = 1 / 3 := by
    intro F r hr
    have hc1 : blpThird3 = blpMinion.minor blpThird3 σ1 := by
      apply blpElem3_eq_of_coords
      · rw [blpMinion_minor_val]
        have hf : Finset.univ.filter (fun j : Fin (3 : ℕ+) => σ1 j = 0) = {1} := by
          ext j; fin_cases j <;> decide
        rw [hf, Finset.sum_singleton]; rfl
      · rw [blpMinion_minor_val]
        have hf : Finset.univ.filter (fun j : Fin (3 : ℕ+) => σ1 j = 1) = {2} := by
          ext j; fin_cases j <;> decide
        rw [hf, Finset.sum_singleton]; simp [blpThird3]; norm_num
    have hc2 : blpThird3 = blpMinion.minor blpThird3 σ2 := by
      apply blpElem3_eq_of_coords
      · rw [blpMinion_minor_val]
        have hf : Finset.univ.filter (fun j : Fin (3 : ℕ+) => σ2 j = 0) = {2} := by
          ext j; fin_cases j <;> decide
        rw [hf, Finset.sum_singleton]; simp [blpThird3]; norm_num
      · rw [blpMinion_minor_val]
        have hf : Finset.univ.filter (fun j : Fin (3 : ℕ+) => σ2 j = 1) = {0} := by
          ext j; fin_cases j <;> decide
        rw [hf, Finset.sum_singleton]; rfl
    have hc3 : blpThird2 = blpMinion.minor blpThird3 (![0, 1, 1] : Fin (3 : ℕ+) →
      Fin (2 : ℕ+)) := by
      have hm : (![0, 1, 1] : Fin (3 : ℕ+) → Fin (2 : ℕ+)) = projCoord2 (n := 3) 0 := by
        funext k; fin_cases k <;> rfl
      rw [hm]; exact blpElem2_eq_of_val0 (by rw [blp_minor_projCoord2_val0]; rfl)
    exact blpGrid_quot_third_of_cyc
      (y := F.toFun (by decide) blpThird3)
      (by rw [← F.map_minor (by decide) (by decide) blpThird3 σ1, ← hc1])
      (by rw [← F.map_minor (by decide) (by decide) blpThird3 σ2, ← hc2])
      (by rw [← F.map_minor (by decide) (by decide) blpThird3 ![0, 1, 1], ← hc3]) r hr
  have hFE1 : ∀ (F : PartialMinionHom blpMinion (quotMinion blpGridDesc) 5) (g : BLPElem 4),
      g ∈ (blpGridInterp.rel .E1).pred →
      ∀ r : BLPElem 4, (quotMk blpGridDesc).toFun r = F.toFun (by decide) g →
        r ∈ (blpGridInterp.rel .E1).pred := by
    intro F g hg r hr
    have h0 := blpElem2_eq_of_val0 ((blpGrid_minor_E1_check0 g).trans hg.1) (y := blpHalf2)
    have h1 := blpElem2_eq_of_val0 ((blpGrid_minor_E1_check1 g).trans hg.2) (y := blpHalf2)
    have hr0 := hFHalf F (blpMinion.minor r bgMapE1c0) (by
      change (quotMinion blpGridDesc).minor ((quotMk blpGridDesc).toFun r) bgMapE1c0 = _
      erw [hr, ← F.map_minor (by decide) (by decide), h0])
    have hr1 := hFHalf F (blpMinion.minor r bgMapE1c1) (by
      change (quotMinion blpGridDesc).minor ((quotMk blpGridDesc).toFun r) bgMapE1c1 = _
      erw [hr, ← F.map_minor (by decide) (by decide), h1])
    rw [blpGrid_minor_E1_check0] at hr0; rw [blpGrid_minor_E1_check1] at hr1
    exact ⟨hr0, hr1⟩
  have hFE2 : ∀ (F : PartialMinionHom blpMinion (quotMinion blpGridDesc) 5) (g : BLPElem 5),
      g ∈ (blpGridInterp.rel .E2).pred →
      ∀ r : BLPElem 5, (quotMk blpGridDesc).toFun r = F.toFun (by decide) g →
        r ∈ (blpGridInterp.rel .E2).pred := by
    intro F g hg r hr
    have h0 := blpElem2_eq_of_val0 ((blpGrid_minor_E2_check0 g).trans hg.1) (y := blpThird2)
    have h1 := blpElem2_eq_of_val0 ((blpGrid_minor_E2_check1 g).trans hg.2.1) (y := blpThird2)
    have h2 := blpElem2_eq_of_val0 ((blpGrid_minor_E2_check2 g).trans hg.2.2) (y := blpThird2)
    have hr0 := hFThird F (blpMinion.minor r bgMapE2c0) (by
      change (quotMinion blpGridDesc).minor ((quotMk blpGridDesc).toFun r) bgMapE2c0 = _
      erw [hr, ← F.map_minor (by decide) (by decide), h0])
    have hr1 := hFThird F (blpMinion.minor r bgMapE2c1) (by
      change (quotMinion blpGridDesc).minor ((quotMk blpGridDesc).toFun r) bgMapE2c1 = _
      erw [hr, ← F.map_minor (by decide) (by decide), h1])
    have hr2 := hFThird F (blpMinion.minor r bgMapE2c2) (by
      change (quotMinion blpGridDesc).minor ((quotMk blpGridDesc).toFun r) bgMapE2c2 = _
      erw [hr, ← F.map_minor (by decide) (by decide), h2])
    rw [blpGrid_minor_E2_check0] at hr0; rw [blpGrid_minor_E2_check1] at hr1
    rw [blpGrid_minor_E2_check2] at hr2
    exact ⟨hr0, hr1, hr2⟩
  refine ⟨⟨by decide, hstab.1, fun F f _ ⟨m, n, hf⟩ => ?_⟩, fun R => ?_⟩
  · have hstep : ∀ a b : ℕ, ∀ x : BLPElem 2, x.val 0 = 1 / ((2 ^ a * 3 ^ b : ℕ) : ℚ) →
        F.toFun (by decide) x ∈ (blpGridInterp.dom.quot blpGridDesc).pred := by
      intro a b
      induction b generalizing a with
      | zero =>
        induction a with
        | zero =>
          intro x hx
          have hxe : x = blpOne2 := blpElem2_eq_of_val0 (by simpa using hx)
          subst hxe
          obtain ⟨r, hr⟩ := Quotient.exists_rep (F.toFun (by decide) blpOne2)
          exact ⟨r, ⟨0, 0, by rw [hFO F r hr]; norm_num⟩, hr⟩
        | succ a iha =>
          intro x hx
          set d : ℕ := 2 ^ a * 3 ^ 0
          have hd : 1 ≤ d := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
          let y0 : BLPElem 2 := blpElem2 (1 / (d : ℚ)) (by positivity)
            (by rw [div_le_one (by exact_mod_cast hd)]; exact_mod_cast hd)
          obtain ⟨ry, hryU, hryEq⟩ := iha y0 rfl
          let g := blpGridE1Elem d hd
          obtain ⟨rz, hrzEq⟩ := Quotient.exists_rep (F.toFun (by decide) g)
          change (quotMk blpGridDesc).toFun rz = F.toFun (by decide) g at hrzEq
          have hrzE := hFE1 F g ⟨by simp [g], by simp [g]⟩ rz hrzEq
          have hrz01 : rz.val 0 = rz.val 1 := by linarith [hrzE.1, hrzE.2]
          have hg0 : blpMinion.minor g bgMapE1p0 = y0 :=
            blpElem2_eq_of_val0 (by
              rw [blpGrid_minor_E1_p0]; simp [g, y0]; ring)
          have hg1 : blpMinion.minor g bgMapE1p1 = x :=
            blpElem2_eq_of_val0 (by
              rw [blpGrid_minor_E1_p1, hx]; dsimp [g, blpGridE1Elem, d]
              rw [pow_succ]; push_cast; ring)
          have heqY : descEquiv blpGridDesc ry (blpMinion.minor rz bgMapE1p0) := by
            apply (quotMk_eq_iff blpGridDesc).mp
            change (quotMk blpGridDesc).toFun ry =
              (quotMinion blpGridDesc).minor ((quotMk blpGridDesc).toFun rz) bgMapE1p0
            erw [hryEq, hrzEq, ← F.map_minor (by decide) (by decide), hg0]
          obtain ⟨a', b', hab⟩ := hstab.1 heqY hryU
          erw [blpGrid_minor_E1_p0, ← hrz01] at hab
          refine ⟨blpMinion.minor rz bgMapE1p1, ⟨a' + 1, b', ?_⟩, ?_⟩
          · erw [blpGrid_minor_E1_p1]; rw [pow_succ]
            have h1 : rz.val 0 = (rz.val 0 + rz.val 0) / 2 := by ring
            rw [h1, hab]; push_cast; ring
          · change (quotMinion blpGridDesc).minor ((quotMk blpGridDesc).toFun rz) bgMapE1p1 = _
            erw [hrzEq, ← F.map_minor (by decide) (by decide), hg1]
      | succ b ihb =>
        intro x hx
        set d : ℕ := 2 ^ a * 3 ^ b
        have hd : 1 ≤ d := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
        let y0 : BLPElem 2 := blpElem2 (1 / (d : ℚ)) (by positivity)
          (by rw [div_le_one (by exact_mod_cast hd)]; exact_mod_cast hd)
        obtain ⟨ry, hryU, hryEq⟩ := ihb a y0 rfl
        let g := blpGridE2Elem d hd
        obtain ⟨rz, hrzEq⟩ := Quotient.exists_rep (F.toFun (by decide) g)
        change (quotMk blpGridDesc).toFun rz = F.toFun (by decide) g at hrzEq
        have hrzE := hFE2 F g ⟨by simp [g], by simp [g], by simp [g]⟩ rz hrzEq
        have hrz01 : rz.val 0 = rz.val 1 := by linarith [hrzE.1, hrzE.2.1]
        have hrz02 : rz.val 0 = rz.val 2 := by linarith [hrzE.1, hrzE.2.2]
        have hg0 : blpMinion.minor g bgMapE2p0 = y0 :=
          blpElem2_eq_of_val0 (by
            rw [blpGrid_minor_E2_p0]; simp [g, y0]; ring)
        have hg1 : blpMinion.minor g bgMapE2p1 = x :=
          blpElem2_eq_of_val0 (by
            rw [blpGrid_minor_E2_p1, hx]; dsimp [g, blpGridE2Elem, d]
            rw [pow_succ]; push_cast; ring)
        have heqY : descEquiv blpGridDesc ry (blpMinion.minor rz bgMapE2p0) := by
          apply (quotMk_eq_iff blpGridDesc).mp
          change (quotMk blpGridDesc).toFun ry =
            (quotMinion blpGridDesc).minor ((quotMk blpGridDesc).toFun rz) bgMapE2p0
          erw [hryEq, hrzEq, ← F.map_minor (by decide) (by decide), hg0]
        obtain ⟨a', b', hab⟩ := hstab.1 heqY hryU
        erw [blpGrid_minor_E2_p0, ← hrz01, ← hrz02] at hab
        refine ⟨blpMinion.minor rz bgMapE2p1, ⟨a', b' + 1, ?_⟩, ?_⟩
        · erw [blpGrid_minor_E2_p1]; rw [pow_succ]
          have h1 : rz.val 0 = (rz.val 0 + rz.val 0 + rz.val 0) / 3 := by ring
          rw [h1, hab]; push_cast; ring
        · change (quotMinion blpGridDesc).minor ((quotMk blpGridDesc).toFun rz) bgMapE2p1 = _
          erw [hrzEq, ← F.map_minor (by decide) (by decide), hg1]
    exact hstep m n f hf
  · cases R with
    | O =>
      refine ⟨by decide, hstab.2 .O, fun F f _ hf => ?_⟩
      have hfeq : f = blpOne2 := blpElem2_eq_of_val0 hf
      subst hfeq
      obtain ⟨r, hr⟩ := Quotient.exists_rep (F.toFun (by decide) blpOne2)
      exact ⟨r, hFO F r hr, hr⟩
    | E1 =>
      refine ⟨by decide, hstab.2 .E1, fun F g _ hg => ?_⟩
      obtain ⟨r, hr⟩ := Quotient.exists_rep (F.toFun (by decide) g)
      exact ⟨r, hFE1 F g hg r hr, hr⟩
    | E2 =>
      refine ⟨by decide, hstab.2 .E2, fun F g _ hg => ?_⟩
      obtain ⟨r, hr⟩ := Quotient.exists_rep (F.toFun (by decide) g)
      exact ⟨r, hFE2 F g hg r hr, hr⟩

end BLPGrid

end Papers.arxiv_2504_04639
