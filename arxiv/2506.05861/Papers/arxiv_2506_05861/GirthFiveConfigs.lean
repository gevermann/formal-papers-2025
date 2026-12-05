module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krystal Guo, Gordon F. Royle, "Cubic graphs
   with no eigenvalues in the interval (-2,0)", arXiv:2506.05861 (v1),
   https://arxiv.org/abs/2506.05861v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_05861.GirthFiveCorona

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Girth-Five Thickening Configurations `X₀..X₁₂` (`arXiv:2506.05861v1`)

This module formalizes the `13` canonical corona-thickening graphs `X₀..X₁₂` (`fig:possibles`,
`X0.tex..X12.tex`) and the exhaustive reduction of `5`-cycle thickenings in cubic graphs with
`(5 : ℕ∞) ≤ G.egirth` and `NoEigenvaluesInOpenNegTwoZero G` (`girth5X.tex:55-101`):

1. **Canonical configurations `X₀..X₁₂`**: defines `girth5ConfigConsec`, `girth5ConfigStar`,
   `girth5ConfigMasks`, and `girth5ConfigGraph k` (`k : Fin 13`).
2. **Strong-open-neighborhood bitmask classification**: proves `exists_d5_girth5ConfigProfile`,
   `nonempty_iso_thickeningSubgraph_girth5ConfigGraph`, and
   `exists_iso_thickeningSubgraph_girth5ConfigGraph`.

## Main declarations

- `Papers.«arxiv-2506.05861».girth5ConfigConsec`,
  `Papers.«arxiv-2506.05861».girth5ConfigStar`,
  `Papers.«arxiv-2506.05861».girth5ConfigMasks`,
  `Papers.«arxiv-2506.05861».Girth5ConfigVerts`,
  `Papers.«arxiv-2506.05861».girth5ConfigGraph`: canonical `5`-cycle thickening graphs `X₀..X₁₂`.
- `Papers.«arxiv-2506.05861».exists_d5_girth5ConfigProfile`,
  `Papers.«arxiv-2506.05861».nonempty_iso_thickeningSubgraph_girth5ConfigGraph`,
  `Papers.«arxiv-2506.05861».exists_iso_thickeningSubgraph_girth5ConfigGraph`: exhaustive
  classification of `5`-cycle thickenings up to isomorphism.

## Source correspondence

- `girth5X.tex` (`55-101`, `\label{fig:possibles}`, `X0.tex..X12.tex`): `girth5ConfigGraph`,
  `exists_d5_girth5ConfigProfile`, `exists_iso_thickeningSubgraph_girth5ConfigGraph`.

-/

@[expose] public section

open scoped BigOperators Finset Matrix

namespace Papers.arxiv_2506_05861

section ExhaustiveConfigs

/-- Consecutive `2`-path profile of canonical configuration `X_k` (`k : Fin 13`, matching
`X0.tex..X12.tex`). -/
def girth5ConfigConsec : Fin 13 → ZMod 5 → Fin 2
  | 0 => fun _ ↦ 0 | 1 => fun _ ↦ 1 | 2 => ![1, 0, 0, 0, 0] | 3 => ![1, 0, 0, 0, 1]
  | 4 => ![1, 1, 0, 0, 1] | 5 => ![1, 0, 1, 0, 1] | 6 => ![1, 1, 1, 0, 1] | 7 => fun _ ↦ 1
  | 8 => ![1, 0, 1, 0, 0] | 9 => ![1, 0, 1, 1, 1] | 10 => ![1, 1, 1, 0, 0] | 11 => fun _ ↦ 1
  | 12 => ![1, 1, 1, 0, 0]

/-- Definitional evaluation of `girth5ConfigConsec` at `1` (`X₁`). -/
@[simp] theorem girth5ConfigConsec_one : girth5ConfigConsec 1 = fun _ ↦ 1 := rfl

/-- Definitional evaluation of `girth5ConfigConsec` at `7` (`X₇`). -/
@[simp] theorem girth5ConfigConsec_seven : girth5ConfigConsec 7 = fun _ ↦ 1 := rfl

/-- Star profile of canonical configuration `X_k` (`k : Fin 13`, matching `X0.tex..X12.tex`). -/
def girth5ConfigStar : Fin 13 → ZMod 5 → Fin 3
  | 0 => fun _ ↦ 0 | 1 => fun _ ↦ 2 | 2 => fun _ ↦ 0 | 3 => fun _ ↦ 0
  | 4 => fun _ ↦ 0 | 5 => fun _ ↦ 0 | 6 => fun _ ↦ 0 | 7 => fun _ ↦ 0
  | 8 => ![0, 0, 0, 1, 0] | 9 => ![0, 0, 0, 1, 0] | 10 => ![0, 0, 0, 1, 0]
  | 11 => ![0, 0, 1, 0, 0] | 12 => ![2, 2, 0, 2, 0]

/-- Definitional evaluation of `girth5ConfigStar` at `1` (Petersen configuration `X₁`). -/
@[simp] theorem girth5ConfigStar_one : girth5ConfigStar 1 = fun _ ↦ 2 := rfl

/-- Definitional evaluation of `girth5ConfigStar` at `7` (dodecahedron configuration `X₇`). -/
@[simp] theorem girth5ConfigStar_seven : girth5ConfigStar 7 = fun _ ↦ 0 := rfl

/-- Strong-open-neighborhood pendant neighbor lists for `X_k` (`k : Fin 13`, `X0.tex..X12.tex`). -/
def girth5ConfigMasks : Fin 13 → List (List (ZMod 5))
  | 0 => [] | 1 => [] | 2 => [[0, 1]] | 3 => [[0, 1], [0, 4]]
  | 4 => [[0, 1], [0, 4], [1, 2]] | 5 => [[0, 1], [0, 4], [2, 3]]
  | 6 => [[0, 1], [0, 4], [1, 2], [2, 3]] | 7 => [[0, 1], [0, 4], [1, 2], [2, 3], [3, 4]]
  | 8 => [[0, 1], [0, 3], [2, 3]] | 9 => [[0, 1], [2, 3], [0, 3, 4]]
  | 10 => [[0, 1], [0, 3], [1, 2], [2, 3]] | 11 => [[0, 1], [0, 4], [1, 2], [2, 3, 4]]
  | 12 => [[1, 2]]

/-- Definitional evaluation of `girth5ConfigMasks` at `1`. -/
@[simp] theorem girth5ConfigMasks_one : girth5ConfigMasks 1 = [] := rfl

/-- Vertex type of canonical thickening configuration `X_k`: `5` cycle vertices, `5` pendant
vertices, and `(girth5ConfigMasks k).length` strong-open-neighborhood vertices. -/
abbrev Girth5ConfigVerts (k : Fin 13) : Type :=
  ZMod 5 ⊕ ZMod 5 ⊕ Fin (girth5ConfigMasks k).length

/-- Definitional expansion of `Girth5ConfigVerts`. -/
theorem Girth5ConfigVerts_def (k : Fin 13) :
    Girth5ConfigVerts k = (ZMod 5 ⊕ ZMod 5 ⊕ Fin (girth5ConfigMasks k).length) := rfl

/-- Adjacency predicate for canonical thickening graph `X_k` (`k : Fin 13`, `X0.tex..X12.tex`). -/
def girth5ConfigAdj (k : Fin 13) : Girth5ConfigVerts k → Girth5ConfigVerts k → Prop
  | .inl i, .inl j => j = i + 1 ∨ i = j + 1
  | .inl i, .inr (.inl j) => i = j
  | .inr (.inl i), .inl j => i = j
  | .inr (.inl i), .inr (.inl j) =>
      (j = i + 2 ∧ girth5ConfigStar k i = 2) ∨ (i = j + 2 ∧ girth5ConfigStar k j = 2)
  | .inr (.inl i), .inr (.inr m) => i ∈ (girth5ConfigMasks k)[m.val]
  | .inr (.inr m), .inr (.inl i) => i ∈ (girth5ConfigMasks k)[m.val]
  | _, _ => False

/-- Cycle-vertex adjacency in `girth5ConfigAdj`. -/
@[simp]
theorem girth5ConfigAdj_inl_inl (k : Fin 13) (i j : ZMod 5) :
    girth5ConfigAdj k (.inl i) (.inl j) ↔ j = i + 1 ∨ i = j + 1 := Iff.rfl

/-- Explicit simple graph `X_k` (`k : Fin 13`) from `fig:possibles` (`X0.tex..X12.tex`). -/
def girth5ConfigGraph (k : Fin 13) : SimpleGraph (Girth5ConfigVerts k) where
  Adj := girth5ConfigAdj k
  symm := ⟨fun x y h ↦ by
    rcases x with i | (i | m) <;> rcases y with j | (j | n) <;>
      simp only [girth5ConfigAdj] at h ⊢
    exacts [h.symm, h.symm, h.symm, h.symm, h, h]⟩
  loopless := ⟨fun x h ↦ by
    rcases x with i | (i | m) <;> simp only [girth5ConfigAdj] at h
    · exact ((by decide : ∀ a : ZMod 5, ¬ (a = a + 1 ∨ a = a + 1)) i) h
    · exact ((by decide : ∀ a : ZMod 5, a ≠ a + 2) i) (h.elim And.left And.left)⟩

/-- Decidable adjacency instance for `girth5ConfigGraph k`. -/
instance instDecidableRelGirth5ConfigGraphAdj (k : Fin 13) :
    DecidableRel (girth5ConfigGraph k).Adj := by
  intro x y
  rcases x with i | (i | m) <;> rcases y with j | (j | n) <;>
    dsimp [girth5ConfigGraph, girth5ConfigAdj] <;> infer_instance

/-- Definitional expansion of adjacency in `girth5ConfigGraph k`. -/
@[simp, grind =]
theorem girth5ConfigGraph_adj (k : Fin 13) (x y : Girth5ConfigVerts k) :
    (girth5ConfigGraph k).Adj x y ↔ girth5ConfigAdj k x y := Iff.rfl

private def rawExclConsec : Fin 4 → ZMod 5 → Fin 2 := fun _ _ ↦ 1

private def rawExclStar : Fin 4 → ZMod 5 → Fin 3
  | 0 => ![0, 0, 0, 0, 2] | 1 => ![0, 0, 0, 1, 1] | 2 => ![0, 0, 0, 1, 2] | 3 => ![0, 2, 0, 2, 2]

private lemma allowedProfileCodes_subset :
    allowedGirth5ProfileCodes.all (fun code ↦
      ((List.finRange 13).any fun k ↦
        code == encGirth5Profile
          (girth5ConfigConsec k 0).val (girth5ConfigConsec k 1).val (girth5ConfigConsec k 2).val
          (girth5ConfigConsec k 3).val (girth5ConfigConsec k 4).val
          (girth5ConfigStar k 0).val (girth5ConfigStar k 1).val (girth5ConfigStar k 2).val
          (girth5ConfigStar k 3).val (girth5ConfigStar k 4).val) ||
      ((List.finRange 4).any fun j ↦
        code == encGirth5Profile
          (rawExclConsec j 0).val (rawExclConsec j 1).val (rawExclConsec j 2).val
          (rawExclConsec j 3).val (rawExclConsec j 4).val
          (rawExclStar j 0).val (rawExclStar j 1).val (rawExclStar j 2).val
          (rawExclStar j 3).val (rawExclStar j 4).val)) = true := by decide

private lemma encGirth5Profile_inj (c₁ c₂ : ZMod 5 → Fin 2) (s₁ s₂ : ZMod 5 → Fin 3)
    (h : encGirth5Profile (c₁ 0).val (c₁ 1).val (c₁ 2).val (c₁ 3).val (c₁ 4).val
           (s₁ 0).val (s₁ 1).val (s₁ 2).val (s₁ 3).val (s₁ 4).val =
         encGirth5Profile (c₂ 0).val (c₂ 1).val (c₂ 2).val (c₂ 3).val (c₂ 4).val
           (s₂ 0).val (s₂ 1).val (s₂ 2).val (s₂ 3).val (s₂ 4).val) :
    c₁ = c₂ ∧ s₁ = s₂ := by
  have hc : ∀ i, (c₁ i).val < 2 ∧ (c₂ i).val < 2 := fun i ↦ ⟨(c₁ i).isLt, (c₂ i).isLt⟩
  have hs : ∀ i, (s₁ i).val < 3 ∧ (s₂ i).val < 3 := fun i ↦ ⟨(s₁ i).isLt, (s₂ i).isLt⟩
  have h0 := hc 0; have h1 := hc 1; have h2 := hc 2; have h3 := hc 3; have h4 := hc 4
  have t0 := hs 0; have t1 := hs 1; have t2 := hs 2; have t3 := hs 3; have t4 := hs 4
  rw [encGirth5Profile_def, encGirth5Profile_def] at h
  have hc_eq : (c₁ 0).val = (c₂ 0).val ∧ (c₁ 1).val = (c₂ 1).val ∧ (c₁ 2).val = (c₂ 2).val ∧
      (c₁ 3).val = (c₂ 3).val ∧ (c₁ 4).val = (c₂ 4).val := by omega
  have hs_eq : (s₁ 0).val = (s₂ 0).val ∧ (s₁ 1).val = (s₂ 1).val ∧ (s₁ 2).val = (s₂ 2).val ∧
      (s₁ 3).val = (s₂ 3).val ∧ (s₁ 4).val = (s₂ 4).val := by omega
  refine ⟨?_, ?_⟩
  · funext i; fin_cases i
    exacts [Fin.ext hc_eq.1, Fin.ext hc_eq.2.1, Fin.ext hc_eq.2.2.1, Fin.ext hc_eq.2.2.2.1,
      Fin.ext hc_eq.2.2.2.2]
  · funext i; fin_cases i
    exacts [Fin.ext hs_eq.1, Fin.ext hs_eq.2.1, Fin.ext hs_eq.2.2.1, Fin.ext hs_eq.2.2.2.1,
      Fin.ext hs_eq.2.2.2.2]

private lemma allowedCode_imp (c : ZMod 5 → Fin 2) (s : ZMod 5 → Fin 3)
    (h : allowedGirth5ProfileCodes.contains
      (encGirth5Profile (c 0).val (c 1).val (c 2).val (c 3).val (c 4).val
        (s 0).val (s 1).val (s 2).val (s 3).val (s 4).val) = true) :
    (∃ k : Fin 13, c = girth5ConfigConsec k ∧ s = girth5ConfigStar k) ∨
      (∃ j : Fin 4, c = rawExclConsec j ∧ s = rawExclStar j) := by
  simp only [List.contains_eq_mem, decide_eq_true_eq] at h
  have hsub := List.all_eq_true.mp allowedProfileCodes_subset _ h
  simp only [Bool.or_eq_true, List.any_eq_true, beq_iff_eq] at hsub
  exact hsub.imp (fun ⟨k, _, hk⟩ ↦ ⟨k, encGirth5Profile_inj _ _ _ _ hk⟩)
    (fun ⟨j, _, hj⟩ ↦ ⟨j, encGirth5Profile_inj _ _ _ _ hj⟩)

private def maskMem (m : Fin 32) (i : ZMod 5) : Bool := m.val.testBit i.val

private def boolToMask (b : ZMod 5 → Bool) : Fin 32 :=
  ⟨(if b 0 then 1 else 0) + (if b 1 then 2 else 0) + (if b 2 then 4 else 0) +
    (if b 3 then 8 else 0) + (if b 4 then 16 else 0), by
    cases b 0 <;> cases b 1 <;> cases b 2 <;> cases b 3 <;> cases b 4 <;> decide⟩

private def listToMask (A : List (ZMod 5)) : Fin 32 := boolToMask (fun i ↦ decide (i ∈ A))

private lemma maskMem_boolToMask (b : ZMod 5 → Bool) (i : ZMod 5) :
    maskMem (boolToMask b) i = b i := by
  have h : ∀ b0 b1 b2 b3 b4 : Bool, ∀ j : Fin 5,
      ((if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) +
        (if b3 then 8 else 0) + (if b4 then 16 else 0)).testBit j.val =
        ![b0, b1, b2, b3, b4] j := by decide
  fin_cases i <;> exact h (b 0) (b 1) (b 2) (b 3) (b 4) _

private def isExtPairFin (c : ZMod 5 → Fin 2) (s : ZMod 5 → Fin 3) (i j : Fin 5) : Bool :=
  (j.val == (i.val + 1) % 5 && c i.val == 1 &&
    !(s ((i.val + 3) % 5 : ℕ) == 2 && s ((i.val + 1) % 5 : ℕ) == 2)) ||
  (i.val == (j.val + 1) % 5 && c j.val == 1 &&
    !(s ((j.val + 3) % 5 : ℕ) == 2 && s ((j.val + 1) % 5 : ℕ) == 2)) ||
  (j.val == (i.val + 2) % 5 && s i.val == 1) ||
  (i.val == (j.val + 2) % 5 && s j.val == 1)

private def allowedBitmasks (c : ZMod 5 → Fin 2) (s : ZMod 5 → Fin 3) : List (Fin 32) :=
  (List.finRange 32).filter fun m ↦
    let pop := (List.finRange 5).countP (fun i ↦ m.val.testBit i.val)
    (pop == 2 || pop == 3) &&
    (List.finRange 5).all fun i ↦ (List.finRange 5).all fun j ↦
      !(i != j && m.val.testBit i.val && m.val.testBit j.val) || isExtPairFin c s i j

private def starDegFin (s : ZMod 5 → Fin 3) (i : Fin 5) : ℕ :=
  (if s i.val = 2 then 1 else 0) + (if s ((i.val + 3) % 5 : ℕ) = 2 then 1 else 0)

private def validMaskList (c : ZMod 5 → Fin 2) (s : ZMod 5 → Fin 3) (ms : List (Fin 32)) : Bool :=
  ((List.finRange 5).all fun i ↦ (List.finRange 5).all fun j ↦
    !(i != j && isExtPairFin c s i j) ||
      ms.any (fun m ↦ m.val.testBit i.val && m.val.testBit j.val)) &&
  (ms.all fun m₁ ↦ ms.all fun m₂ ↦
    !(m₁ != m₂) ||
      decide (((List.finRange 5).countP fun i ↦ m₁.val.testBit i.val && m₂.val.testBit i.val) ≤
        1)) &&
  ((List.finRange 5).all fun i ↦
    decide ((ms.countP fun m ↦ m.val.testBit i.val) + starDegFin s i ≤ 2))

private def configBitmasks : Fin 13 → List (Fin 32)
  | 0 => [] | 1 => [] | 2 => [3] | 3 => [3, 17] | 4 => [3, 17, 6] | 5 => [3, 17, 12]
  | 6 => [3, 17, 6, 12] | 7 => [3, 17, 6, 12, 24] | 8 => [3, 9, 12] | 9 => [3, 12, 25]
  | 10 => [3, 9, 6, 12] | 11 => [3, 17, 6, 28] | 12 => [6]

private lemma configBitmasks_eq (k : Fin 13) :
    (girth5ConfigMasks k).map listToMask = configBitmasks k := by decide +revert

private def allSublists (f : List (Fin 32) → Bool) : List (Fin 32) → List (Fin 32) → Bool
  | [], acc => f acc.reverse
  | x :: xs, acc => allSublists f xs acc && allSublists f xs (x :: acc)

private lemma allSublists_of_sublist (f : List (Fin 32) → Bool) :
    ∀ {ms l : List (Fin 32)}, ms.Sublist l → ∀ acc : List (Fin 32),
      allSublists f l acc = true → f (acc.reverse ++ ms) = true
  | _, _, .slnil, acc, h => by simpa [allSublists] using h
  | _, _, .cons _ hsub, acc, h =>
    allSublists_of_sublist f hsub acc ((Bool.and_eq_true _ _).mp h).1
  | _, _, .cons_cons x hsub, acc, h => by
    simpa [List.reverse_cons, List.append_assoc] using
      allSublists_of_sublist f hsub (x :: acc) ((Bool.and_eq_true _ _).mp h).2

private lemma rawExcl_no_validMaskList (j : Fin 4) :
    allSublists (fun ms ↦ !validMaskList (rawExclConsec j) (rawExclStar j) ms)
      (allowedBitmasks (rawExclConsec j) (rawExclStar j)) [] = true := by
  fin_cases j <;> decide

private lemma config_unique_validMaskList (k : Fin 13) :
    allSublists (fun ms ↦ !validMaskList (girth5ConfigConsec k) (girth5ConfigStar k) ms ||
        (List.finRange 32).all (fun m ↦ decide (m ∈ ms) == decide (m ∈ configBitmasks k)))
      (allowedBitmasks (girth5ConfigConsec k) (girth5ConfigStar k)) [] = true := by
  fin_cases k <;> decide

private lemma listToMask_configMasks_inj (k : Fin 13)
    (a b : Fin (girth5ConfigMasks k).length)
    (h : listToMask (girth5ConfigMasks k)[a.val] = listToMask (girth5ConfigMasks k)[b.val]) :
    a = b := by
  fin_cases k <;> decide +revert

private lemma countP_gt_one_imp {P : Fin 5 → Bool}
    (h : ¬ (((List.finRange 5).countP P) ≤ 1)) :
    ∃ a b : Fin 5, a ≠ b ∧ P a = true ∧ P b = true := by
  have hdec : ∀ b0 b1 b2 b3 b4 : Bool,
      ¬ (((List.finRange 5).countP fun x ↦ ![b0, b1, b2, b3, b4] x) ≤ 1) →
      ∃ a b : Fin 5, a ≠ b ∧ ![b0, b1, b2, b3, b4] a = true ∧ ![b0, b1, b2, b3, b4] b = true :=
    by decide
  have heq : (fun x ↦ ![P 0, P 1, P 2, P 3, P 4] x) = P := by ext x; fin_cases x <;> rfl
  simpa [heq] using hdec (P 0) (P 1) (P 2) (P 3) (P 4) (by simpa [heq] using h)

private lemma countP_boolToMask (b : ZMod 5 → Bool) :
    ((List.finRange 5).countP fun i ↦ (boolToMask b).val.testBit i.val) =
      (Finset.univ.filter fun i : ZMod 5 ↦ b i = true).card := by
  have hdec : ∀ f : ZMod 5 → Bool,
      ((List.finRange 5).countP fun i ↦ (boolToMask f).val.testBit i.val) =
        (Finset.univ.filter fun i : ZMod 5 ↦ f i = true).card := by decide
  exact hdec b

private lemma vMask_properties {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 3)
    (hg5 : (5 : ℕ∞) ≤ G.egirth) {u : ZMod 5 → V} (hu_inj : Function.Injective u)
    (hu_adj : ∀ t : ZMod 5, G.Adj (u t) (u (t + 1))) :
    let S := girth5CoronaVerts G hreg u hu_inj hu_adj
    let v := girth5Pendant G hreg u hu_inj hu_adj
    let c := girth5ConsecProfile G hreg u hu_inj hu_adj
    let s := girth5StarProfile G hreg u hu_inj hu_adj
    let vMask : V → Fin 32 := fun w ↦ boolToMask (fun i ↦ decide (G.Adj (v i) w))
    Set.InjOn vMask (strongOpenNeighborhood G S : Set V) ∧
    ∃ ms : List (Fin 32),
      (∀ m : Fin 32, m ∈ ms ↔ m ∈ (strongOpenNeighborhood G S).image vMask) ∧
      ms.Sublist (allowedBitmasks c s) ∧
      validMaskList c s ms = true := by
  intro S v c s vMask
  let ms := (allowedBitmasks c s).filter (· ∈ (strongOpenNeighborhood G S).image vMask)
  have hg4 : (4 : ℕ∞) ≤ G.egirth := le_trans (by decide) hg5
  have hv_inj : Function.Injective v :=
    thirdNeighbor_injective_of_five_le_egirth (g := 5) hreg (by decide) hg5 hu_inj hu_adj
  have hv_out : ∀ i : ZMod 5, v i ∉ Set.range u :=
    thirdNeighbor_notMem_range_of_egirth hreg (by decide) hg5 hu_inj hu_adj
  have hvm_fin : ∀ w (i : Fin 5), (vMask w).val.testBit i.val = true ↔ G.Adj (v i.val) w :=
    fun w i ↦ by
      have hval : ((i.val : ZMod 5)).val = i.val := ZMod.val_natCast_of_lt i.isLt
      have h' : (vMask w).val.testBit i.val = decide (G.Adj (v i.val) w) := by
        simpa [maskMem, vMask, hval] using maskMem_boolToMask (fun k ↦ decide (G.Adj (v k) w)) i.val
      rw [h', decide_eq_true_eq]
  have hnb_S : ∀ w : V, w ∉ S →
      G.neighborFinset w ∩ S = (Finset.univ.filter fun i : ZMod 5 ↦ G.Adj (v i) w).image v := by
    intro w hw; ext y
    simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, S, mem_girth5CoronaVerts,
      Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨?_, fun ⟨i, hvi, hy⟩ ↦ ⟨hy ▸ hvi.symm, Or.inr ⟨i, hy⟩⟩⟩
    rintro ⟨hwy, ⟨i, rfl⟩ | ⟨i, rfl⟩⟩
    · have hyw : w ∈ G.neighborFinset (u i) := (G.mem_neighborFinset _ _).mpr hwy.symm
      rw [cycle5_neighborFinset_eq hreg hu_inj hu_adj i] at hyw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hyw
      rcases hyw with rfl | rfl | rfl <;> exact False.elim (hw (by simp [S, mem_girth5CoronaVerts]))
    · exact ⟨i, hwy.symm, rfl⟩
  have hpop_eq : ∀ w, ((List.finRange 5).countP fun i ↦ (vMask w).val.testBit i.val) =
      (Finset.univ.filter fun i : ZMod 5 ↦ G.Adj (v i) w).card := fun w ↦ by
    simpa [vMask] using countP_boolToMask (fun i ↦ decide (G.Adj (v i) w))
  have hinj : Set.InjOn vMask (strongOpenNeighborhood G S : Set V) := by
    intro w₁ hw₁ w₂ hw₂ heq
    obtain ⟨hw₁S, h2⟩ := (mem_strongOpenNeighborhood G S w₁).mp hw₁
    rw [hnb_S w₁ hw₁S, Finset.card_image_of_injective _ hv_inj] at h2
    obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp (Nat.lt_of_lt_of_le (by decide) h2)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
    let fi : Fin 5 := ⟨i.val, ZMod.val_lt i⟩
    let fj : Fin 5 := ⟨j.val, ZMod.val_lt j⟩
    have hi' : G.Adj (v fi.val) w₁ := by simpa [fi, ZMod.natCast_zmod_val] using hi
    have hj' : G.Adj (v fj.val) w₁ := by simpa [fj, ZMod.natCast_zmod_val] using hj
    have hi2 : G.Adj (v i) w₂ := by
      simpa [fi, ZMod.natCast_zmod_val] using (hvm_fin w₂ fi).mp (heq ▸ (hvm_fin w₁ fi).mpr hi')
    have hj2 : G.Adj (v j) w₂ := by
      simpa [fj, ZMod.natCast_zmod_val] using (hvm_fin w₂ fj).mp (heq ▸ (hvm_fin w₁ fj).mpr hj')
    by_contra hne
    have hle := card_inter_neighborFinset_le_one_of_five_le_egirth hg5 (hv_inj.ne hij)
    have hgt : 1 < (G.neighborFinset (v i) ∩ G.neighborFinset (v j)).card :=
      Finset.one_lt_card.mpr ⟨w₁, Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr hi,
        (G.mem_neighborFinset _ _).mpr hj⟩, w₂, Finset.mem_inter.mpr
        ⟨(G.mem_neighborFinset _ _).mpr hi2, (G.mem_neighborFinset _ _).mpr hj2⟩, hne⟩
    omega
  have hext_iff : ∀ i j : Fin 5, i ≠ j →
      (isExtPairFin c s i j = true ↔ ∃ w ∉ S, G.Adj (v i.val) w ∧ G.Adj (v j.val) w) := by
    have hstar2 := girth5StarProfile_eq_two_iff hreg hu_inj hu_adj
    have hconsec_pair : ∀ (k k1 k3 : ZMod 5), k + 1 = k1 → k + 3 = k3 →
        ((c k = 1 ∧ (¬ s k3 = 2 ∨ ¬ s k1 = 2)) ↔
          ∃ w ∉ S, G.Adj (v k) w ∧ G.Adj (v k1) w) := by
      intro k k1 k3 hk1 hk3; rw [← hk1, ← hk3, ← not_and_or]
      have hne_vk : v k ≠ v (k + 1) := hv_inj.ne ((by decide : ∀ a : ZMod 5, a ≠ a + 1) k)
      constructor
      · rintro ⟨hck, hns⟩
        have hcard1 : (G.neighborFinset (v k) ∩ G.neighborFinset (v (k + 1))).card = 1 := by
          have hck' : girth5ConsecProfile G hreg u hu_inj hu_adj k = 1 := hck
          rw [girth5ConsecProfile_def] at hck'; split_ifs at hck' with hc
          · exact hc
          · exact absurd hck' (by decide)
        obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hcard1
        have hwm := Finset.mem_inter.mp (hw ▸ Finset.mem_singleton_self w)
        rw [SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset] at hwm
        refine ⟨w, fun hwS ↦ hns ?_, hwm.1, hwm.2⟩
        rcases (mem_girth5CoronaVerts G hreg u hu_inj hu_adj w).mp hwS with ⟨m, rfl⟩ | ⟨m, rfl⟩
        · exact ((commonNeighbor_thirdNeighbor_imp_of_five_le_egirth (g := 5) hreg (by decide) hg5
            hu_inj hu_adj ((by decide : ∀ a : ZMod 5, a ≠ a + 1) k) hwm.1 hwm.2).1 ⟨m, rfl⟩).elim
        · rcases adj_thirdNeighbor_five_imp hreg hg5 hu_inj hu_adj hwm.1 with hm1 | hm1 <;>
          rcases adj_thirdNeighbor_five_imp hreg hg5 hu_inj hu_adj hwm.2 with hm2 | hm2
          · exact ((by decide : ∀ a m : ZMod 5, m = a + 2 → m ≠ a + 1 + 2) k m hm1 hm2).elim
          · exact ((by decide : ∀ a m : ZMod 5, m = a + 2 → a + 1 ≠ m + 2) k m hm1 hm2).elim
          · have hmk : m = k + 3 := (by decide : ∀ a m : ZMod 5, a = m + 2 → m = a + 3) k m hm1
            subst hmk
            have hk32 : k + 3 + 2 = k := (by decide : ∀ a : ZMod 5, a + 3 + 2 = a) k
            have hk12 : k + 1 + 2 = k + 3 := (by decide : ∀ a : ZMod 5, a + 1 + 2 = a + 3) k
            exact ⟨(hstar2 (k + 3)).mpr (by rw [hk32]; exact hwm.1.symm),
              (hstar2 (k + 1)).mpr (by rw [hk12]; exact hwm.2)⟩
          · exact ((by decide : ∀ a m : ZMod 5, a = m + 2 → a + 1 ≠ m + 2) k m hm1 hm2).elim
      · rintro ⟨w, hwS, hwk, hwk1⟩
        have hle := card_inter_neighborFinset_le_one_of_five_le_egirth hg5 hne_vk
        have hmem := Finset.mem_inter.mpr
          ⟨(G.mem_neighborFinset _ _).mpr hwk, (G.mem_neighborFinset _ _).mpr hwk1⟩
        have hcard1 : (G.neighborFinset (v k) ∩ G.neighborFinset (v (k + 1))).card = 1 := by
          have := Finset.card_pos.mpr ⟨w, hmem⟩; omega
        refine ⟨by dsimp only [c]; rw [girth5ConsecProfile_def, ite_eq_left_of_eq_true _ _
          (eq_true hcard1)], fun ⟨hs3, hs1⟩ ↦ hwS ?_⟩
        have ha3 : G.Adj (v (k + 3)) (v (k + 3 + 2)) := (hstar2 (k + 3)).mp hs3
        have ha1 : G.Adj (v (k + 1)) (v (k + 1 + 2)) := (hstar2 (k + 1)).mp hs1
        rw [(by decide : ∀ a : ZMod 5, a + 3 + 2 = a) k] at ha3
        rw [(by decide : ∀ a : ZMod 5, a + 1 + 2 = a + 3) k] at ha1
        have hm3 := Finset.mem_inter.mpr
          ⟨(G.mem_neighborFinset _ _).mpr ha3.symm, (G.mem_neighborFinset _ _).mpr ha1⟩
        obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hcard1
        have hwz : w = z := Finset.mem_singleton.mp (by rwa [← hz])
        have hm3z : v (k + 3) = z := Finset.mem_singleton.mp (by rwa [← hz])
        rw [hwz, ← hm3z]
        exact (mem_girth5CoronaVerts G hreg u hu_inj hu_adj _).mpr (Or.inr ⟨k + 3, rfl⟩)
    have hstar_pair : ∀ (k k2 : ZMod 5), k + 2 = k2 →
        ((s k = 1) ↔ ∃ w ∉ S, G.Adj (v k) w ∧ G.Adj (v k2) w) := by
      intro k k2 hk2; rw [← hk2]
      have hne_vk : v k ≠ v (k + 2) := hv_inj.ne ((by decide : ∀ a : ZMod 5, a ≠ a + 2) k)
      constructor
      · intro hsk
        have hsk' : girth5StarProfile G hreg u hu_inj hu_adj k = 1 := hsk
        rw [girth5StarProfile_def] at hsk'
        split_ifs at hsk' with hadj hcard1
        · exact absurd hsk' (by decide)
        · obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hcard1
          have hwm := Finset.mem_inter.mp (hw ▸ Finset.mem_singleton_self w)
          rw [SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset] at hwm
          refine ⟨w, fun hwS ↦ ?_, hwm.1, hwm.2⟩
          rcases (mem_girth5CoronaVerts G hreg u hu_inj hu_adj w).mp hwS with ⟨m, rfl⟩ | ⟨m, rfl⟩
          · exact (commonNeighbor_thirdNeighbor_imp_of_five_le_egirth (g := 5) hreg (by decide) hg5
              hu_inj hu_adj ((by decide : ∀ a : ZMod 5, a ≠ a + 2) k) hwm.1 hwm.2).1 ⟨m, rfl⟩
          · exact ((by decide : ∀ a m : ZMod 5, ¬ ((m = a + 2 ∨ a = m + 2) ∧
              (m = a + 2 + 2 ∨ a + 2 = m + 2))) k m)
              ⟨adj_thirdNeighbor_five_imp hreg hg5 hu_inj hu_adj hwm.1,
               adj_thirdNeighbor_five_imp hreg hg5 hu_inj hu_adj hwm.2⟩
        · exact absurd hsk' (by decide)
      · rintro ⟨w, _, hwk, hwk2⟩
        have hmem := Finset.mem_inter.mpr
          ⟨(G.mem_neighborFinset _ _).mpr hwk, (G.mem_neighborFinset _ _).mpr hwk2⟩
        have hnadj : ¬ G.Adj (v k) (v (k + 2)) := fun hadj ↦
          Finset.disjoint_left.mp (disjoint_neighborFinset_of_adj_of_four_le_egirth hg4 hadj)
            ((G.mem_neighborFinset _ _).mpr hwk) ((G.mem_neighborFinset _ _).mpr hwk2)
        have hle := card_inter_neighborFinset_le_one_of_five_le_egirth hg5 hne_vk
        have hcard1 : (G.neighborFinset (v k) ∩ G.neighborFinset (v (k + 2))).card = 1 := by
          have := Finset.card_pos.mpr ⟨w, hmem⟩; omega
        dsimp only [s]; rw [girth5StarProfile_def, ite_eq_right_of_eq_false _ _ (eq_false hnadj),
          ite_eq_left_of_eq_true _ _ (eq_true hcard1)]
    have hsymm : ∀ x y : ZMod 5,
        (∃ w ∉ S, G.Adj (v x) w ∧ G.Adj (v y) w) ↔ ∃ w ∉ S, G.Adj (v y) w ∧ G.Adj (v x) w :=
      fun _ _ ↦ ⟨fun ⟨w, hw, h1, h2⟩ ↦ ⟨w, hw, h2, h1⟩, fun ⟨w, hw, h1, h2⟩ ↦ ⟨w, hw, h2, h1⟩⟩
    have z0 : ((0 : ℕ) : ZMod 5) = 0 := rfl; have z1 : ((1 : ℕ) : ZMod 5) = 1 := rfl
    have z2 : ((2 : ℕ) : ZMod 5) = 2 := rfl; have z3 : ((3 : ℕ) : ZMod 5) = 3 := rfl
    have z4 : ((4 : ℕ) : ZMod 5) = 4 := rfl
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp only [ne_eq, not_true_eq_false] at hij
    · simpa [isExtPairFin, z0, z1, z3] using hconsec_pair 0 1 3 rfl rfl
    · simpa [isExtPairFin, z0, z2] using hstar_pair 0 2 rfl
    · simpa [isExtPairFin, z0, z3] using (hstar_pair 3 0 rfl).trans (hsymm 3 0)
    · simpa [isExtPairFin, z0, z2, z4] using (hconsec_pair 4 0 2 rfl rfl).trans (hsymm 4 0)
    · simpa [isExtPairFin, z0, z1, z3] using (hconsec_pair 0 1 3 rfl rfl).trans (hsymm 0 1)
    · simpa [isExtPairFin, z1, z2, z4] using hconsec_pair 1 2 4 rfl rfl
    · simpa [isExtPairFin, z1, z3] using hstar_pair 1 3 rfl
    · simpa [isExtPairFin, z1, z4] using (hstar_pair 4 1 rfl).trans (hsymm 4 1)
    · simpa [isExtPairFin, z0, z2] using (hstar_pair 0 2 rfl).trans (hsymm 0 2)
    · simpa [isExtPairFin, z1, z2, z4] using (hconsec_pair 1 2 4 rfl rfl).trans (hsymm 1 2)
    · simpa [isExtPairFin, z0, z2, z3] using hconsec_pair 2 3 0 rfl rfl
    · simpa [isExtPairFin, z2, z4] using hstar_pair 2 4 rfl
    · simpa [isExtPairFin, z0, z3] using hstar_pair 3 0 rfl
    · simpa [isExtPairFin, z1, z3] using (hstar_pair 1 3 rfl).trans (hsymm 1 3)
    · simpa [isExtPairFin, z0, z2, z3] using (hconsec_pair 2 3 0 rfl rfl).trans (hsymm 2 3)
    · simpa [isExtPairFin, z1, z3, z4] using hconsec_pair 3 4 1 rfl rfl
    · simpa [isExtPairFin, z0, z2, z4] using hconsec_pair 4 0 2 rfl rfl
    · simpa [isExtPairFin, z1, z4] using hstar_pair 4 1 rfl
    · simpa [isExtPairFin, z2, z4] using (hstar_pair 2 4 rfl).trans (hsymm 2 4)
    · simpa [isExtPairFin, z1, z3, z4] using (hconsec_pair 3 4 1 rfl rfl).trans (hsymm 3 4)
  have hmem_allowed : ∀ w ∈ strongOpenNeighborhood G S, vMask w ∈ allowedBitmasks c s := by
    intro w hw
    obtain ⟨hwS, h2⟩ := (mem_strongOpenNeighborhood G S w).mp hw
    have hcard_eq : (G.neighborFinset w ∩ S).card =
        (Finset.univ.filter fun i : ZMod 5 ↦ G.Adj (v i) w).card := by
      rw [hnb_S w hwS, Finset.card_image_of_injective _ hv_inj]
    have hle : (G.neighborFinset w ∩ S).card ≤ 3 := by
      have hsub :=
        Finset.card_le_card (Finset.inter_subset_left (s₁ := G.neighborFinset w) (s₂ := S))
      rwa [G.card_neighborFinset_eq_degree, hreg w] at hsub
    simp only [allowedBitmasks, List.mem_filter, List.mem_finRange, true_and, hpop_eq w,
      Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.all_eq_true]
    refine ⟨by omega, fun i _ j _ ↦ ?_⟩
    by_cases hcond :
        i ≠ j ∧ (vMask w).val.testBit i.val = true ∧ (vMask w).val.testBit j.val = true
    · exact Or.inr ((hext_iff i j hcond.1).mpr ⟨w, hwS, (hvm_fin w i).mp hcond.2.1,
        (hvm_fin w j).mp hcond.2.2⟩)
    · left
      rcases not_and_or.mp hcond with hij | hrest
      · simp [not_ne_iff.mp hij]
      · rcases not_and_or.mp hrest with h1 | h2
        · simp [Bool.eq_false_iff.mpr h1]
        · simp [Bool.eq_false_iff.mpr h2]
  have hms_iff : ∀ m : Fin 32, m ∈ ms ↔ m ∈ (strongOpenNeighborhood G S).image vMask := fun m ↦ by
    simp only [ms, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h ↦ h.2, fun hm ↦
      let ⟨w, hw, hwm⟩ := Finset.mem_image.mp hm
      ⟨hwm ▸ hmem_allowed w hw, hm⟩⟩
  have hms_nodup : ms.Nodup := ((List.nodup_finRange 32).filter _).filter _
  refine ⟨hinj, ms, hms_iff, List.filter_sublist, ?_⟩
  simp only [validMaskList, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
  refine ⟨⟨fun i _ j _ ↦ ?_, fun m₁ hm₁ m₂ hm₂ ↦ ?_⟩, fun i _ ↦ ?_⟩
  · rw [Bool.or_eq_true]
    by_cases hcond : i ≠ j ∧ isExtPairFin c s i j = true
    · right
      have hij' : (i.val : ZMod 5) ≠ (j.val : ZMod 5) := fun h ↦
        hcond.1 ((by decide : ∀ x y : Fin 5, (x.val : ZMod 5) = y.val → x = y) i j h)
      obtain ⟨w, hwS, hwi, hwj⟩ := (hext_iff i j hcond.1).mp hcond.2
      have hsub : ({(i.val : ZMod 5), (j.val : ZMod 5)} : Finset (ZMod 5)) ⊆
          Finset.univ.filter (fun k ↦ G.Adj (v k) w) := fun k hk ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        rcases hk with rfl | rfl <;> simp [hwi, hwj]
      have hwN : w ∈ strongOpenNeighborhood G S := by
        rw [mem_strongOpenNeighborhood, hnb_S w hwS, Finset.card_image_of_injective _ hv_inj]
        exact ⟨hwS, by simpa [Finset.card_pair hij'] using Finset.card_le_card hsub⟩
      exact List.any_eq_true.mpr ⟨vMask w, (hms_iff _).mpr (Finset.mem_image_of_mem _ hwN),
        by simp [(hvm_fin w i).mpr hwi, (hvm_fin w j).mpr hwj]⟩
    · left
      rcases not_and_or.mp hcond with hij | h2
      · simp [not_ne_iff.mp hij]
      · simp [Bool.eq_false_iff.mpr h2]
  · rw [Bool.or_eq_true]
    by_cases hne : m₁ = m₂
    · left; simp [hne]
    · right; rw [decide_eq_true_eq]
      obtain ⟨w₁, hw₁, rfl⟩ := Finset.mem_image.mp ((hms_iff m₁).mp hm₁)
      obtain ⟨w₂, hw₂, rfl⟩ := Finset.mem_image.mp ((hms_iff m₂).mp hm₂)
      have hw_ne : w₁ ≠ w₂ := fun h ↦ hne (congrArg vMask h)
      by_contra hgt
      obtain ⟨a, b, hab, ha, hb⟩ := countP_gt_one_imp hgt
      simp only [Bool.and_eq_true, hvm_fin] at ha hb
      have hab' : (a.val : ZMod 5) ≠ (b.val : ZMod 5) := fun h ↦
        hab ((by decide : ∀ x y : Fin 5, (x.val : ZMod 5) = y.val → x = y) a b h)
      have hle := card_inter_neighborFinset_le_one_of_five_le_egirth hg5 (hv_inj.ne hab')
      have hgt' : 1 < (G.neighborFinset (v a.val) ∩ G.neighborFinset (v b.val)).card :=
        Finset.one_lt_card.mpr ⟨w₁, Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr ha.1,
          (G.mem_neighborFinset _ _).mpr hb.1⟩, w₂, Finset.mem_inter.mpr
          ⟨(G.mem_neighborFinset _ _).mpr ha.2, (G.mem_neighborFinset _ _).mpr hb.2⟩, hw_ne⟩
      omega
  · let W_ext := (strongOpenNeighborhood G S).filter (fun w ↦ G.Adj (v i.val) w)
    have hcount_eq : (ms.countP fun m ↦ m.val.testBit i.val) = W_ext.card := by
      rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (hms_nodup.filter _)]
      have heq_set : (ms.filter fun m ↦ m.val.testBit i.val).toFinset = W_ext.image vMask := by
        ext m
        simp only [List.mem_toFinset, List.mem_filter, hms_iff, Finset.mem_image, W_ext,
          Finset.mem_filter]
        exact ⟨fun ⟨⟨w, hw, hm⟩, hmk⟩ ↦ ⟨w, ⟨hw, (hvm_fin w i).mp (hm ▸ hmk)⟩, hm⟩,
          fun ⟨w, ⟨hw, hwk⟩, hm⟩ ↦ ⟨⟨w, hw, hm⟩, hm ▸ (hvm_fin w i).mpr hwk⟩⟩
      rw [heq_set, Finset.card_image_of_injOn (hinj.mono fun w hw ↦ (Finset.mem_filter.mp hw).1)]
    let W_star := ({(i.val : ZMod 5) + 2, (i.val : ZMod 5) + 3} : Finset (ZMod 5)).filter
      (fun j ↦ G.Adj (v i.val) (v j)) |>.image v
    have hstar_card : W_star.card = starDegFin s i := by
      have hne23 := (by decide : ∀ a : ZMod 5, a + 2 ≠ a + 3) i.val
      have hs2 : s i.val = 2 ↔ G.Adj (v i.val) (v ((i.val : ZMod 5) + 2)) :=
        girth5StarProfile_eq_two_iff hreg hu_inj hu_adj i.val
      have hmod3 : (((i.val + 3) % 5 : ℕ) : ZMod 5) = (i.val : ZMod 5) + 3 :=
        (by decide : ∀ a : Fin 5, (((a.val + 3) % 5 : ℕ) : ZMod 5) = (a.val : ZMod 5) + 3) i
      have hs3 : s ((i.val : ZMod 5) + 3) = 2 ↔ G.Adj (v i.val) (v ((i.val : ZMod 5) + 3)) := by
        dsimp only [s, v]
        rw [girth5StarProfile_eq_two_iff hreg hu_inj hu_adj,
          (by decide : ∀ a : ZMod 5, a + 3 + 2 = a) i.val, G.adj_comm]
      rw [Finset.card_image_of_injective _ hv_inj]
      simp only [Finset.filter_insert, Finset.filter_singleton, starDegFin, hmod3, hs2, hs3]
      by_cases h1 : G.Adj (v i.val) (v ((i.val : ZMod 5) + 2)) <;>
        by_cases h2 : G.Adj (v i.val) (v ((i.val : ZMod 5) + 3)) <;>
        simp [h1, h2, hne23]
    have hsub : insert (u i.val) (W_star ∪ W_ext) ⊆ G.neighborFinset (v i.val) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_union, W_star, Finset.mem_image, Finset.mem_filter,
        W_ext, SimpleGraph.mem_neighborFinset] at hx ⊢
      rcases hx with rfl | ⟨j, ⟨_, hadj⟩, rfl⟩ | ⟨_, hadj⟩
      · exact (thirdNeighbor_adj hreg (by decide) hu_inj hu_adj i.val).symm
      · exact hadj
      · exact hadj
    have hdisj_SW : Disjoint W_star W_ext := by
      rw [Finset.disjoint_left]; intro x hx hw
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
      exact ((mem_strongOpenNeighborhood G S (v j)).mp (Finset.mem_filter.mp hw).1).1
        ((mem_girth5CoronaVerts G hreg u hu_inj hu_adj _).mpr (Or.inr ⟨j, rfl⟩))
    have hui_not : u i.val ∉ W_star ∪ W_ext := by
      simp only [Finset.mem_union, not_or, W_star, Finset.mem_image, W_ext, Finset.mem_filter]
      exact ⟨fun ⟨j, _, hj⟩ ↦ hv_out j ⟨i.val, hj.symm⟩, fun h ↦
        ((mem_strongOpenNeighborhood G S (u i.val)).mp h.1).1
          ((mem_girth5CoronaVerts G hreg u hu_inj hu_adj _).mpr (Or.inl ⟨i.val, rfl⟩))⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hui_not, Finset.card_union_of_disjoint hdisj_SW,
      G.card_neighborFinset_eq_degree, hreg (v i.val), hstar_card, ← hcount_eq] at hle
    omega

/-- Every `5`-cycle in a finite cubic graph `G` with `(5 : ℕ∞) ≤ G.egirth` and
`NoEigenvaluesInOpenNegTwoZero G` has a `D₅`-reparametrization matching one of the `13` canonical
profiles `(girth5ConfigConsec k, girth5ConfigStar k)`. -/
theorem exists_d5_girth5ConfigProfile {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 3)
    (hg5 : (5 : ℕ∞) ≤ G.egirth) (hno : NoEigenvaluesInOpenNegTwoZero G)
    {u : ZMod 5 → V} (hu_inj : Function.Injective u)
    (hu_adj : ∀ t : ZMod 5, G.Adj (u t) (u (t + 1))) :
    ∃ (k : Fin 13) (a b : ZMod 5) (_ : a = 1 ∨ a = -1),
      d5Consec (girth5ConsecProfile G hreg u hu_inj hu_adj) a b = girth5ConfigConsec k ∧
      d5Star (girth5StarProfile G hreg u hu_inj hu_adj) a b = girth5ConfigStar k := by
  obtain ⟨a, b, ha, hmem⟩ := exists_d5_allowedGirth5ProfileCode hreg hg5 hno hu_inj hu_adj
  rcases allowedCode_imp _ _ hmem with ⟨k, hk1, hk2⟩ | ⟨j, hj1, hj2⟩
  · exact ⟨k, a, b, ha, hk1, hk2⟩
  · exfalso
    obtain ⟨hu'_inj, hu'_adj, _, _, hc', hs'⟩ := girth5_d5_reparam hreg u hu_inj hu_adj ha b
    obtain ⟨_, ms, _, hsub, hval⟩ := vMask_properties hreg hg5 hu'_inj hu'_adj
    rw [hc', hs', hj1, hj2] at hsub hval
    have hno_ms := allSublists_of_sublist _ hsub [] (rawExcl_no_validMaskList j)
    simp [hval] at hno_ms

/-- When a `5`-cycle `u` in `G` (`(5 : ℕ∞) ≤ G.egirth`) has profile
`(girth5ConfigConsec k, girth5ConfigStar k)`, its thickening `(thickeningSubgraph G S).coe` is
isomorphic to `girth5ConfigGraph k`. -/
theorem nonempty_iso_thickeningSubgraph_girth5ConfigGraph {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 3)
    (hg5 : (5 : ℕ∞) ≤ G.egirth) {u : ZMod 5 → V} (hu_inj : Function.Injective u)
    (hu_adj : ∀ t : ZMod 5, G.Adj (u t) (u (t + 1))) (k : Fin 13)
    (hc : girth5ConsecProfile G hreg u hu_inj hu_adj = girth5ConfigConsec k)
    (hs : girth5StarProfile G hreg u hu_inj hu_adj = girth5ConfigStar k) :
    Nonempty ((thickeningSubgraph G (girth5CoronaVerts G hreg u hu_inj hu_adj)).coe ≃g
      girth5ConfigGraph k) := by
  let S := girth5CoronaVerts G hreg u hu_inj hu_adj
  let v := girth5Pendant G hreg u hu_inj hu_adj
  let vMask : V → Fin 32 := fun w ↦ boolToMask (fun i ↦ decide (G.Adj (v i) w))
  have hv_inj : Function.Injective v :=
    thirdNeighbor_injective_of_five_le_egirth (g := 5) hreg (by decide) hg5 hu_inj hu_adj
  have hv_out : ∀ i : ZMod 5, v i ∉ Set.range u :=
    thirdNeighbor_notMem_range_of_egirth hreg (by decide) hg5 hu_inj hu_adj
  obtain ⟨hinj, ms, hms_iff, hsub, hval⟩ := vMask_properties hreg hg5 hu_inj hu_adj
  rw [hc, hs] at hsub hval
  have huniq := allSublists_of_sublist _ hsub [] (config_unique_validMaskList k)
  simp only [List.reverse_nil, List.nil_append, hval, Bool.not_true, Bool.false_or,
    List.all_eq_true, beq_iff_eq] at huniq
  have hmem_iff : ∀ m : Fin 32, m ∈ (strongOpenNeighborhood G S).image vMask ↔
      m ∈ configBitmasks k := fun m ↦
    (hms_iff m).symm.trans (decide_eq_decide.mp (huniq m (List.mem_finRange m)))
  have hmem_masks : ∀ m : Fin (girth5ConfigMasks k).length,
      listToMask (girth5ConfigMasks k)[m.val] ∈ (strongOpenNeighborhood G S).image vMask :=
    fun m ↦ (hmem_iff _).mpr (configBitmasks_eq k ▸ List.mem_map_of_mem (List.getElem_mem m.isLt))
  obtain ⟨wOf, hwOf_spec⟩ := Classical.axiomOfChoice fun m : Fin (girth5ConfigMasks k).length ↦
    Finset.mem_image.mp (hmem_masks m)
  have hwOf_inj : Function.Injective wOf := fun m₁ m₂ hm ↦ listToMask_configMasks_inj k m₁ m₂
    ((hwOf_spec m₁).2.symm.trans ((congrArg vMask hm).trans (hwOf_spec m₂).2))
  have hwOf_surj : ∀ w ∈ strongOpenNeighborhood G S, ∃ m, wOf m = w := fun w hw ↦ by
    have hmem : vMask w ∈ (girth5ConfigMasks k).map listToMask :=
      configBitmasks_eq k ▸ (hmem_iff _).mp (Finset.mem_image_of_mem vMask hw)
    obtain ⟨A, hA, hAm⟩ := List.mem_map.mp hmem
    obtain ⟨m, hm⟩ := List.mem_iff_get.mp hA
    exact ⟨m, hinj (hwOf_spec m).1 hw ((hwOf_spec m).2.trans ((congrArg listToMask hm).trans hAm))⟩
  have hw_notS : ∀ m, wOf m ∉ S := fun m ↦ ((mem_strongOpenNeighborhood G S _).mp (hwOf_spec m).1).1
  have huS : ∀ i, u i ∈ S := fun i ↦ (mem_girth5CoronaVerts G hreg u hu_inj hu_adj _).mpr
    (Or.inl ⟨i, rfl⟩)
  have hvS : ∀ i, v i ∈ S := fun i ↦ (mem_girth5CoronaVerts G hreg u hu_inj hu_adj _).mpr
    (Or.inr ⟨i, rfl⟩)
  have hmemT : ∀ {x}, x ∈ S ∪ strongOpenNeighborhood G S → x ∈ (thickeningSubgraph G S).verts :=
    fun hx ↦ by rwa [thickeningSubgraph_verts, Finset.mem_coe]
  let toVert : Girth5ConfigVerts k → (thickeningSubgraph G S).verts
    | .inl i => ⟨u i, hmemT (Finset.mem_union_left _ (huS i))⟩
    | .inr (.inl i) => ⟨v i, hmemT (Finset.mem_union_left _ (hvS i))⟩
    | .inr (.inr m) => ⟨wOf m, hmemT (Finset.mem_union_right _ (hwOf_spec m).1)⟩
  have htoVert_bij : Function.Bijective toVert := ⟨fun a b h ↦ by
    rcases a with i | (i | m) <;> rcases b with j | (j | n) <;> simp only [toVert,
      Subtype.mk.injEq] at h
    exacts [congrArg Sum.inl (hu_inj h), (hv_out j ⟨i, h⟩).elim, (hw_notS n (h ▸ huS i)).elim,
      (hv_out i ⟨j, h.symm⟩).elim, congrArg (Sum.inr ∘ Sum.inl) (hv_inj h),
      (hw_notS n (h ▸ hvS i)).elim, (hw_notS m (h.symm ▸ huS j)).elim,
      (hw_notS m (h.symm ▸ hvS j)).elim, congrArg (Sum.inr ∘ Sum.inr) (hwOf_inj h)],
    fun ⟨x, hx⟩ ↦ by
      simp only [thickeningSubgraph_verts, Finset.coe_union, Set.mem_union, Finset.mem_coe, S,
        mem_girth5CoronaVerts] at hx
      rcases hx with (⟨i, rfl⟩ | ⟨i, rfl⟩) | hx
      exacts [⟨.inl i, rfl⟩, ⟨.inr (.inl i), rfl⟩, let ⟨m, hm⟩ := hwOf_surj x hx; ⟨.inr (.inr m),
        Subtype.ext hm⟩]⟩
  have hwN : ∀ m, wOf m ∈ strongOpenNeighborhood G S := fun m ↦ (hwOf_spec m).1
  have hu_not_w : ∀ i m, ¬ G.Adj (u i) (wOf m) := fun i m hadj ↦ by
    have hmem := (cycle5_neighborFinset_eq hreg hu_inj hu_adj i) ▸ (G.mem_neighborFinset _ _).mpr
      hadj
    rcases Finset.mem_insert.mp hmem with h | h
    · exact hw_notS m (h ▸ huS _)
    · rcases Finset.mem_insert.mp h with h | h
      exacts [hw_notS m (h ▸ huS _), hw_notS m (Finset.mem_singleton.mp h ▸ hvS _)]
  have hstar2 : ∀ i, girth5ConfigStar k i = 2 ↔ G.Adj (v i) (v (i + 2)) := fun i ↦
    hs ▸ girth5StarProfile_eq_two_iff hreg hu_inj hu_adj i
  have huv_iff : ∀ i j, G.Adj (u j) (v i) ↔ j = i := fun i j ↦
    cycle_adj_thirdNeighbor_iff_of_five_le_egirth (g := 5) hreg (by decide) hg5 hu_inj hu_adj i j
  have hmask_adj : ∀ i m, i ∈ (girth5ConfigMasks k)[m.val] ↔ G.Adj (v i) (wOf m) := fun i m ↦ by
    have h : decide (G.Adj (v i) (wOf m)) = decide (i ∈ (girth5ConfigMasks k)[m.val]) := by
      simpa [vMask, listToMask, maskMem_boolToMask] using congrArg (fun x ↦ maskMem x i)
        (hwOf_spec m).2
    exact (decide_eq_decide.mp h).symm
  have hadj_iff : ∀ x y : Girth5ConfigVerts k,
      (thickeningSubgraph G S).coe.Adj (toVert x) (toVert y) ↔
        (girth5ConfigGraph k).Adj x y := fun x y ↦ by
    rw [SimpleGraph.Subgraph.coe_adj, girth5ConfigGraph_adj]
    rcases x with i | (i | m) <;> rcases y with j | (j | n) <;>
      simp only [toVert, girth5ConfigAdj, thickeningSubgraph_adj]
    · simp only [huS, true_or, and_true, true_and, cycle_adj_iff_of_egirth hg5 u hu_inj hu_adj]
      exact ⟨fun h ↦ h.imp id (fun h' ↦ by linear_combination -h'),
        fun h ↦ h.imp id (fun h' ↦ by linear_combination -h')⟩
    · simp only [huS, hvS, true_or, and_true, true_and, huv_iff]
    · simp [huS, hwN, hu_not_w]
    · rw [G.adj_comm]; simp only [huS, hvS, true_or, and_true, true_and, huv_iff, eq_comm]
    · simp only [hvS, true_or, and_true, true_and]; rw [hstar2 i, hstar2 j]
      exact ⟨fun hadj ↦ (adj_thirdNeighbor_five_imp hreg hg5 hu_inj hu_adj hadj).imp
        (fun h ↦ ⟨h, h ▸ hadj⟩) (fun h ↦ ⟨h, h ▸ hadj.symm⟩),
        fun h ↦ h.elim (fun ⟨rfl, h⟩ ↦ h) (fun ⟨rfl, h⟩ ↦ h.symm)⟩
    · simp [hvS, hwN, hmask_adj]
    · rw [G.adj_comm]; simp [huS, hwN, hu_not_w]
    · rw [G.adj_comm]; simp [hvS, hwN, hmask_adj]
    · simp [hwN, hw_notS]
  let iso : girth5ConfigGraph k ≃g (thickeningSubgraph G S).coe :=
    ⟨Equiv.ofBijective toVert htoVert_bij, hadj_iff _ _⟩
  exact ⟨iso.symm⟩

/-- Exhaustive `13`-configuration theorem (`girth5X.tex:58`, `fig:possibles`): for any `5`-cycle `u`
in a cubic graph `G` with `(5 : ℕ∞) ≤ G.egirth` and `NoEigenvaluesInOpenNegTwoZero G`, the
thickening `(thickeningSubgraph G S).coe` is isomorphic to `girth5ConfigGraph k` for some
`k : Fin 13`. -/
theorem exists_iso_thickeningSubgraph_girth5ConfigGraph {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 3)
    (hg5 : (5 : ℕ∞) ≤ G.egirth) (hno : NoEigenvaluesInOpenNegTwoZero G)
    {u : ZMod 5 → V} (hu_inj : Function.Injective u)
    (hu_adj : ∀ t : ZMod 5, G.Adj (u t) (u (t + 1))) :
    ∃ k : Fin 13,
      Nonempty ((thickeningSubgraph G (girth5CoronaVerts G hreg u hu_inj hu_adj)).coe ≃g
        girth5ConfigGraph k) := by
  obtain ⟨k, a, b, ha, hc', hs'⟩ := exists_d5_girth5ConfigProfile hreg hg5 hno hu_inj hu_adj
  obtain ⟨hu'_inj, hu'_adj, _, hS_eq, hcp, hsp⟩ := girth5_d5_reparam hreg u hu_inj hu_adj ha b
  rw [← hS_eq]
  exact ⟨k, nonempty_iso_thickeningSubgraph_girth5ConfigGraph hreg hg5 hu'_inj hu'_adj k
    (hcp.trans hc') (hsp.trans hs')⟩

end ExhaustiveConfigs

end Papers.arxiv_2506_05861
