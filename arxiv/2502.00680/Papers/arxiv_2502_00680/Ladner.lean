module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Klaus Meer, Adrian Wurm, "Some structural
   complexity results for $\exists\mathbb R$", arXiv:2502.00680,
   https://arxiv.org/abs/2502.00680, DOI: https://doi.org/10.1007/978-3-031-95908-0_22. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Classes.EXP
public import CslibFrontier.Computability.Complexity.Classes.NP
public import CslibFrontier.Computability.Complexity.Classes.Time
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
public import Papers.arxiv_2502_00680.BSSTheorem1
public import Papers.arxiv_2502_00680.LadnerProp1
public import Papers.arxiv_2502_00680.QPS
import CslibFrontier.Computability.Complexity.Classes.Inclusions
import CslibFrontier.Computability.Complexity.Classes.Ladner.Basic
import CslibFrontier.Computability.Complexity.Classes.Ladner.Density
import CslibFrontier.Computability.Complexity.Classes.Ladner.PolyTime
import CslibFrontier.Computability.Complexity.Classes.NP.Witness
import CslibFrontier.Computability.Complexity.Classes.RecursivelyPresentable
import CslibFrontier.Computability.Complexity.Classes.RecursivelyPresentable.Classes
import CslibFrontier.Computability.Complexity.Classes.UniformDiagonalization
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.CourseOfValues
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Halting.Partrec
import CslibFrontier.Computability.Machines.Turing.MultiTape.Universal.Clocked
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential
import Mathlib.Data.Set.Finite.List

/-!
# Ladner-Type Theorems for `NP` versus `∃ℝ` (Section 4)

This module formalizes Section 4 of Meer and Wurm (`arXiv:2502.00680`):
* **Theorem 5** (`Satz:Ladner`, `theorem5_ladner`): assuming `∃ℝ ≠ NP`, there exists an
  intermediate problem in `∃ℝ \ NP` that is not `∃ℝ`-complete (proved directly via Schöning's
  uniform diagonalization theorem).
* **Definition 10** (`definition:L(a)`): exponential-gap sequences (`HasExpGap`), length-banded
  restrictions of `QPS0` (`langOfSeq`), and polynomial-time unary index computation
  (`PolyTimeMaxIndex`).
* **Lemma 2** (`lemma:L(a)-in-exr`, `langOfSeq_mem_ExistsR`): if `PolyTimeMaxIndex a` holds for a
  strictly increasing sequence `a`, then `langOfSeq a ∈ ExistsR`.
* **Lemma 1** (`lemma:L(a)notcomplete`): we provide a compiling witness
  (`verbatim_lemma1_rule_counterexample`) showing that the decision rule sketched in the source
  proof (`|f(x)| ≤ log |x| ∧ f(x) ∈ QPS⁰`) produces false positives on inactive-band inputs, and
  prove the sharp repaired statement (`not_ExistsRComplete_of_hasTimeGap`) under a time-bound gap
  `HasTimeGap T a b` matching a `DTIME(T)` solver for `QPS0` (with `PolyTimeMaxIndex` on `a, b`).
* **Theorem 6** (Section 4 constructive Ladner theorem): we provide a compiling witness
  (`verbatim_step42_excludes_witness`) for the off-by-one endpoint assignment `a_{2i+2} := n` when
  a witness of length `k = n` is found, and prove the repaired 4-phase delayed-diagonalization
  construction (`theorem6_repaired`) producing explicit sequences `diagSeqA`, `diagSeqB` with
  `HasTimeGap`, `HasExpGap`, `PolyTimeMaxIndex`, `langOfSeq diagSeqA ∈ ExistsR \ NP`,
  `langOfSeq diagSeqB ∈ ExistsR \ NP`, and neither `∃ℝ`-complete.

## Main definitions

* `Papers.arxiv_2502_00680.HasExpGap`: Definition 10(a), exponential-gap sequence pair.
* `Papers.arxiv_2502_00680.HasTimeGap`: generalized gap matching a `DTIME(T)` bound for `QPS0`.
* `Papers.arxiv_2502_00680.langOfSeq`: Definition 10(b), length-banded restriction `L(a)` of
  `QPS0`.
* `Papers.arxiv_2502_00680.PolyTimeMaxIndex`: condition (ii), unary polynomial-time maximal index.

## Main results

* `Papers.arxiv_2502_00680.theorem5_ladner`: Theorem 5 (existence of an `∃ℝ`-intermediate problem
  between `NP` and `∃ℝ`-complete under `∃ℝ ≠ NP`).
* `Papers.arxiv_2502_00680.langOfSeq_mem_ExistsR`: Lemma 2.
* `Papers.arxiv_2502_00680.verbatim_lemma1_rule_counterexample`: counterexample to the literal
  proof decision rule in Lemma 1.
* `Papers.arxiv_2502_00680.not_ExistsRComplete_of_hasTimeGap`: sharp repaired Lemma 1.
* `Papers.arxiv_2502_00680.verbatim_step42_excludes_witness`: witness for the off-by-one in
  Steps (2.2)/(4.2) of Section 4.
* `Papers.arxiv_2502_00680.theorem6_repaired`: repaired Theorem 6 via 4-phase delayed
  diagonalization.
-/

public section

namespace Papers.arxiv_2502_00680

open Cslib.Complexity
open Turing Turing.MultiTapeTM Turing.MultiTapeTM.Universal ComputableInPolyTime
open scoped symmDiff

/-! ### Theorem 5: Ladner's theorem for `NP` versus `∃ℝ` -/

/-- If `∃ℝ ≠ NP`, then `QPS0` does not lie in `NP encBits`. -/
theorem QPS0_notMem_NP_of_ne (hne : ExistsR ≠ NP encBits) : QPS0 ∉ NP encBits := by
  intro hQPS
  apply hne
  refine Set.Subset.antisymm (fun L hL => ?_) NP_subset_ExistsR
  exact (mem_ExistsR_iff.mp hL).mem_NP hQPS

/-- **Theorem 5** (`Satz:Ladner`, `arXiv:2502.00680`): assuming `∃ℝ ≠ NP`, there exists a decision
problem in `∃ℝ \ NP` that is not `∃ℝ`-complete under polynomial-time many-one reductions. -/
theorem theorem5_ladner (hne : ExistsR ≠ NP encBits) :
    ∃ L ∈ ExistsR, L ∉ NP encBits ∧ ¬ExistsRComplete L := by
  have hQPS_notNP : QPS0 ∉ NP encBits := QPS0_notMem_NP_of_ne hne
  have hQPS_notP : QPS0 ∉ P encBits := fun hP => hQPS_notNP (P_subset_NP hP)
  have hempty_notDeg : (∅ : Set (List Bool)) ∉ polyTimeDegree QPS0 := fun h =>
    hQPS_notP (h.2.mem_P empty_mem_P)
  obtain ⟨G, hG, hnotDeg, hnotNP⟩ := exists_mem_P_ite_notMem
    (recursivelyPresentable_polyTimeDegree QPS0_isDecidable hQPS_notP)
    recursivelyPresentable_NP
    (closedUnderFiniteVariation_polyTimeDegree hQPS_notP)
    (closedUnderFiniteVariation_NP encBits)
    (isDecidable_of_mem_P empty_mem_P) QPS0_isDecidable hempty_notDeg hQPS_notNP
  have hred : PolyTimeReducible encBits encBits (G.ite ∅ QPS0) QPS0 :=
    polyTimeReducible_ite_of_mem_P hG empty_mem_P
      encQPS_unsolvableQPS_notMem encQPS_solvableQPS_mem
  refine ⟨G.ite ∅ QPS0, mem_ExistsR_iff.mpr hred, hnotNP, fun hcomp => ?_⟩
  exact hnotDeg ⟨hred, (existsRComplete_iff.mp hcomp).2⟩

/-! ### Definition 10 and Lemma 2 -/

/-- **Definition 10(a)** (`definition:L(a)`): two sequences `a, b : ℕ → ℕ` (0-indexed, shifting the
paper's 1-indexed `a₁, a₂, …` by one) have an *exponential gap* iff both are strictly increasing
and `2^(a (2i+1)) ≤ b (2i)` and `2^(b (2i+1)) ≤ a (2i+2)` for all `i ∈ ℕ`. -/
@[expose] def HasExpGap (a b : ℕ → ℕ) : Prop :=
  StrictMono a ∧ StrictMono b ∧
    ∀ i : ℕ, 2 ^ (a (2 * i + 1)) ≤ b (2 * i) ∧ 2 ^ (b (2 * i + 1)) ≤ a (2 * i + 2)

/-- Generalized time-gap condition matching a deterministic time bound `T` for `QPS0`:
both sequences are strictly increasing and `T (a (2i+1)) ≤ b (2i)` and
`T (b (2i+1)) ≤ a (2i+2)` for all `i ∈ ℕ`. -/
@[expose] def HasTimeGap (T a b : ℕ → ℕ) : Prop :=
  StrictMono a ∧ StrictMono b ∧
    ∀ i : ℕ, T (a (2 * i + 1)) ≤ b (2 * i) ∧ T (b (2 * i + 1)) ≤ a (2 * i + 2)

/-- Any `HasTimeGap T a b` with `∀ m, 2 ^ m ≤ T m` implies `HasExpGap a b`. -/
theorem HasTimeGap.hasExpGap {T a b : ℕ → ℕ} (hT : ∀ m, 2 ^ m ≤ T m)
    (hgap : HasTimeGap T a b) : HasExpGap a b :=
  ⟨hgap.1, hgap.2.1, fun i =>
    ⟨(hT _).trans (hgap.2.2 i).1, (hT _).trans (hgap.2.2 i).2⟩⟩

/-- **Definition 10(b)** (`definition:L(a)`): the length-banded restriction `L(a)` of `QPS⁰`,
matching `QPS0` on lengths `n ∈ [a (2i), a (2i+1))` and empty on all other lengths. -/
@[expose] def langOfSeq (a : ℕ → ℕ) : Set (List Bool) :=
  {w | w ∈ QPS0 ∧ ∃ i : ℕ, a (2 * i) ≤ w.length ∧ w.length < a (2 * i + 1)}

/-- Condition (ii) of Section 4: given `n ∈ ℕ` in unary, the maximal index `j` with `a j ≤ n`
(or `none` if `n < a 0`) is computable in polynomial time. -/
@[expose] def PolyTimeMaxIndex (a : ℕ → ℕ) : Prop :=
  ∃ idx : ℕ → Option ℕ,
    ComputableInPolyTime idx encUnary (encOption encUnary) ∧
    ∀ n : ℕ,
      (idx n = none ↔ n < a 0) ∧
      (∀ j : ℕ, idx n = some j ↔ a j ≤ n ∧ n < a (j + 1))

private theorem activeBand_iff_of_maxIndex {a : ℕ → ℕ} (_ha : StrictMono a)
    {idx : ℕ → Option ℕ}
    (hidx : ∀ n, (idx n = none ↔ n < a 0) ∧ ∀ j, idx n = some j ↔ a j ≤ n ∧ n < a (j + 1))
    (n : ℕ) :
    (∃ i : ℕ, a (2 * i) ≤ n ∧ n < a (2 * i + 1)) ↔ ∃ j : ℕ, idx n = some j ∧ j % 2 = 0 := by
  constructor
  · rintro ⟨i, hlo, hhi⟩
    exact ⟨2 * i, (hidx n).2 (2 * i) |>.mpr ⟨hlo, hhi⟩, by omega⟩
  · rintro ⟨j, hj, hev⟩
    obtain ⟨hlo, hhi⟩ := ((hidx n).2 j).mp hj
    refine ⟨j / 2, ?_, ?_⟩
    · rwa [show 2 * (j / 2) = j by omega]
    · rwa [show 2 * (j / 2) + 1 = j + 1 by omega]

private theorem not_activeBand_of_idx_odd {a : ℕ → ℕ} (ha : StrictMono a) {n j : ℕ}
    (hlo : a j ≤ n) (hhi : n < a (j + 1)) (hodd : j % 2 ≠ 0) :
    ¬∃ i : ℕ, a (2 * i) ≤ n ∧ n < a (2 * i + 1) := by
  rintro ⟨i, hi1, hi2⟩
  rcases lt_or_ge (2 * i) j with hlt | hge
  · have h1 : 2 * i + 1 ≤ j := by omega
    have := ha.monotone h1
    omega
  · have h1 : j + 1 ≤ 2 * i := by omega
    have := ha.monotone h1
    omega

/-- **Lemma 2** (`lemma:L(a)-in-exr`, `arXiv:2502.00680`): if `a` is strictly increasing and its
maximal index below unary `n` is computable in polynomial time, then `langOfSeq a ∈ ExistsR`. -/
theorem langOfSeq_mem_ExistsR {a : ℕ → ℕ} (ha : StrictMono a) (hidx : PolyTimeMaxIndex a) :
    langOfSeq a ∈ ExistsR := by
  obtain ⟨idx, hidx_pt, hidx_spec⟩ := hidx
  rw [mem_ExistsR_iff]
  let red : List Bool → List Bool := fun w =>
    (idx w.length).elim (encQPS unsolvableQPS) fun j =>
      if j % 2 = 0 then w else encQPS unsolvableQPS
  have hred_pt : ComputableInPolyTime red encBits encBits := by
    have h1 : ComputableInPolyTime (fun w : List Bool => idx w.length)
        encBits (encOption encUnary) := hidx_pt.comp (encoding_length encBits)
    have hsome : ComputableInPolyTime (fun p : List Bool × ℕ =>
        if p.2 % 2 = 0 then p.1 else encQPS unsolvableQPS) (encPair encBits encUnary) encBits := by
      have hcond : ComputableInPolyTime (fun p : List Bool × ℕ => decide (p.2 % 2 = 0))
          (encPair encBits encUnary) encBool := by fun_prop
      exact (ComputableInPolyTime.ite' hcond (fst _ _) (.const (encQPS unsolvableQPS))).of_enc_eq
        fun p => by by_cases h : p.2 % 2 = 0 <;> simp [h]
    exact (ComputableInPolyTime.optionElimWithInput h1 (.const (encQPS unsolvableQPS))
      hsome).of_enc_eq fun _ => rfl
  refine ⟨red, hred_pt, fun w => ?_⟩
  dsimp only [red, langOfSeq, Set.mem_ofPred_eq]
  cases h : idx w.length with
  | none =>
    have hlt : w.length < a 0 := (hidx_spec w.length).1.mp h
    simp only [Option.elim_none, encQPS_unsolvableQPS_notMem, iff_false]
    rintro ⟨_, i, hi, _⟩
    have := ha.monotone (Nat.zero_le (2 * i))
    omega
  | some j =>
    obtain ⟨hlo, hhi⟩ := ((hidx_spec w.length).2 j).mp h
    simp only [Option.elim_some]
    by_cases hev : j % 2 = 0
    · simp only [hev, ↓reduceIte]
      have hact : ∃ i, a (2 * i) ≤ w.length ∧ w.length < a (2 * i + 1) :=
        (activeBand_iff_of_maxIndex ha hidx_spec w.length).mpr ⟨j, h, hev⟩
      simp [hact]
    · simp only [hev, ↓reduceIte, encQPS_unsolvableQPS_notMem, iff_false]
      rintro ⟨_, hact⟩
      exact not_activeBand_of_idx_odd ha hlo hhi hev hact

/-! ### Lemma 1: Witness for the source proof rule and sharp repaired theorem -/

/-- **Witness for the Lemma 1 proof decision rule**
(`2025-CiE-structural-results-existsR.tex:761-767`):
for any exponential-gap sequences `a, b` with `(encQPS solvableQPS).length < a 0` and
`PolyTimeMaxIndex b`, any valid polynomial-time reduction `f` from `L(b)` to `L(a)` can be
modified on inactive `b`-band inputs into another valid polynomial-time reduction `f'` from `L(b)`
to `L(a)` for which there exists an inactive-band word `x ∉ L(b)` with
`|f' x| ≤ Nat.log 2 |x|` and `f' x ∈ QPS0`. Consequently, the literal decision rule
"`|f'(x)| ≤ log |x|` and `f'(x) ∈ QPS⁰`" falsely accepts `x ∉ L(b)`. -/
theorem verbatim_lemma1_rule_counterexample {a b : ℕ → ℕ}
    (hgap : HasExpGap a b) (hPb : PolyTimeMaxIndex b)
    (hL : (encQPS solvableQPS).length < a 0)
    {f : List Bool → List Bool} (hf_pt : ComputableInPolyTime f encBits encBits)
    (hf_red : ∀ x, x ∈ langOfSeq b ↔ f x ∈ langOfSeq a) :
    ∃ f' : List Bool → List Bool,
      ComputableInPolyTime f' encBits encBits ∧
      (∀ x, x ∈ langOfSeq b ↔ f' x ∈ langOfSeq a) ∧
      ∃ x : List Bool, x ∉ langOfSeq b ∧ (f' x).length ≤ Nat.log 2 x.length ∧ f' x ∈ QPS0 := by
  obtain ⟨idxB, hidxB_pt, hidxB_spec⟩ := hPb
  let f' : List Bool → List Bool := fun x =>
    (idxB x.length).elim (encQPS solvableQPS) fun jb =>
      if jb % 2 = 0 then f x else encQPS solvableQPS
  have hf'_pt : ComputableInPolyTime f' encBits encBits := by
    have h1 : ComputableInPolyTime (fun x : List Bool => idxB x.length)
        encBits (encOption encUnary) := hidxB_pt.comp (encoding_length encBits)
    have hsome : ComputableInPolyTime (fun p : List Bool × ℕ =>
        if p.2 % 2 = 0 then f p.1 else encQPS solvableQPS) (encPair encBits encUnary) encBits := by
      have hcond : ComputableInPolyTime (fun p : List Bool × ℕ => decide (p.2 % 2 = 0))
          (encPair encBits encUnary) encBool := by fun_prop
      exact (ComputableInPolyTime.ite' hcond (hf_pt.comp (fst _ _))
        (.const (encQPS solvableQPS))).of_enc_eq fun p => by by_cases h : p.2 % 2 = 0 <;> simp [h]
    exact (ComputableInPolyTime.optionElimWithInput h1 (.const (encQPS solvableQPS))
      hsome).of_enc_eq fun _ => rfl
  have hsol_not_a : encQPS solvableQPS ∉ langOfSeq a := by
    rintro ⟨_, i, hi, _⟩
    have := hgap.1.monotone (Nat.zero_le (2 * i))
    omega
  refine ⟨f', hf'_pt, fun x => ?_, List.replicate (b 1) false, ?_, ?_, ?_⟩
  · dsimp only [f']
    cases h : idxB x.length with
    | none =>
      simp only [Option.elim_none, hsol_not_a, iff_false]
      have hlt : x.length < b 0 := (hidxB_spec x.length).1.mp h
      rintro ⟨_, i, hi, _⟩
      have := hgap.2.1.monotone (Nat.zero_le (2 * i))
      omega
    | some jb =>
      obtain ⟨hlo, hhi⟩ := ((hidxB_spec x.length).2 jb).mp h
      simp only [Option.elim_some]
      by_cases hev : jb % 2 = 0
      · simp only [hev, ↓reduceIte]; exact hf_red x
      · simp only [hev, ↓reduceIte, hsol_not_a, iff_false]
        rintro ⟨_, hact⟩
        exact not_activeBand_of_idx_odd hgap.2.1 hlo hhi hev hact
  · rintro ⟨_, hact⟩
    have hlen : (List.replicate (b 1) false).length = b 1 := List.length_replicate
    rw [hlen] at hact
    exact not_activeBand_of_idx_odd hgap.2.1 le_rfl (hgap.2.1 (by omega : 1 < 2)) (by decide) hact
  · have hlen : (List.replicate (b 1) false).length = b 1 := List.length_replicate
    have hidx1 : idxB (b 1) = some 1 :=
      ((hidxB_spec (b 1)).2 1).mpr ⟨le_rfl, hgap.2.1 (by omega : 1 < 2)⟩
    have hfx : f' (List.replicate (b 1) false) = encQPS solvableQPS := by
      simp [f', hlen, hidx1]
    rw [hfx, hlen]
    have ha01 : a 0 < a 1 := hgap.1 (by decide)
    have hpow : 2 ^ (encQPS solvableQPS).length ≤ b 1 := calc
      2 ^ (encQPS solvableQPS).length ≤ 2 ^ a 1 := Nat.pow_le_pow_right (by decide) (by omega)
      _ ≤ b 0 := (hgap.2.2 0).1
      _ ≤ b 1 := (hgap.2.1 (by decide)).le
    exact Nat.le_log_of_pow_le (by decide) hpow
  · have hlen : (List.replicate (b 1) false).length = b 1 := List.length_replicate
    have hidx1 : idxB (b 1) = some 1 :=
      ((hidxB_spec (b 1)).2 1).mpr ⟨le_rfl, hgap.2.1 (by omega : 1 < 2)⟩
    have hfx : f' (List.replicate (b 1) false) = encQPS solvableQPS := by
      simp [f', hlen, hidx1]
    rw [hfx]
    exact encQPS_solvableQPS_mem

/-- Helper: if `g` is polynomial-time computable and `T (|g x|) ≤ |x| + C` for all `x`, where
`QPS0 ∈ DTIME encBits T`, then `g ⁻¹' QPS0 ∈ P encBits`. -/
private theorem preimage_QPS0_mem_P {T : ℕ → ℕ} (hDT : QPS0 ∈ DTIME encBits T)
    {g : List Bool → List Bool} (hg : ComputableInPolyTime g encBits encBits)
    {C : ℕ} (hbound : ∀ x : List Bool, T (g x).length ≤ x.length + C) :
    g ⁻¹' QPS0 ∈ P encBits := by
  obtain ⟨Tg, Sg, hTg, -, hgO⟩ := hg.exists_computableInO
  obtain ⟨c, d, hcd⟩ := hTg.exists_le
  have hmem : g ⁻¹' QPS0 ∈ DTIME encBits (fun n => n ^ max d 1) := by
    let K := 2 * c * 2 ^ d + 1 + C
    refine preimage_mem_DTIME (C := K) hDT hgO fun x => ?_
    have h1 : Tg x ≤ c * (x.length + 1) ^ d := hcd x
    have h2 : c * (x.length + 1) ^ d ≤ c * 2 ^ d * x.length ^ d + c * 2 ^ d := by
      have := Nat.mul_add_one_pow_le_two_pow c d x.length
      have h2d : 1 ≤ 2 ^ d := Nat.one_le_two_pow
      nlinarith
    have h3 : T (g x).length ≤ x.length + C := hbound x
    have hpow1 : x.length ^ d ≤ x.length ^ max d 1 + 1 := by
      rcases eq_or_ne x.length 0 with h0 | hne
      · simp [h0]; cases d <;> simp
      · exact (Nat.pow_le_pow_right (Nat.pos_of_ne_zero hne) (le_max_left d 1)).trans
          (Nat.le_succ _)
    have hpow2 : x.length ≤ x.length ^ max d 1 := by
      calc x.length = x.length ^ 1 := (pow_one _).symm
        _ ≤ x.length ^ max d 1 := by
          rcases eq_or_ne x.length 0 with h0 | hne
          · simp [h0]
          · exact Nat.pow_le_pow_right (Nat.pos_of_ne_zero hne) (le_max_right d 1)
    simp only [encBits_apply]
    have hmul : c * 2 ^ d * x.length ^ d ≤ c * 2 ^ d * x.length ^ max d 1 + c * 2 ^ d := by
      have := Nat.mul_le_mul_left (c * 2 ^ d) hpow1
      omega
    have hK : K * x.length ^ max d 1 + K =
        2 * (c * 2 ^ d * x.length ^ max d 1) + x.length ^ max d 1 + C * x.length ^ max d 1 +
          (2 * (c * 2 ^ d) + 1 + C) := by
      dsimp only [K]; ring
    omega
  exact mem_P_iff_exists_mem_DTIME.mpr ⟨max d 1, hmem⟩

/-- If `L(b) ≤ₘᵖ L(a)` under `HasTimeGap T a b` with `QPS0 ∈ DTIME encBits T`, then `L(b) ∈ P`. -/
theorem langOfSeq_right_mem_P_of_reducible {T a b : ℕ → ℕ}
    (hDT : QPS0 ∈ DTIME encBits T) (hTmono : Monotone T) (hTexp : ∀ m, 2 ^ m ≤ T m)
    (hgap : HasTimeGap T a b) (hPa : PolyTimeMaxIndex a) (hPb : PolyTimeMaxIndex b)
    (hred : PolyTimeReducible encBits encBits (langOfSeq b) (langOfSeq a)) :
    langOfSeq b ∈ P encBits := by
  obtain ⟨f, hf_pt, hf_red⟩ := hred
  obtain ⟨idxA, hidxA_pt, hidxA_spec⟩ := hPa
  obtain ⟨idxB, hidxB_pt, hidxB_spec⟩ := hPb
  obtain ⟨c, d, hlen_f⟩ := hf_pt.polyBounded_length.exists_le
  have hev : ∀ᶠ n in Filter.atTop, c * (n + 1) ^ d < 2 ^ n :=
    Cslib.PolynomiallyBounded.eventually_lt_two_pow (f := fun n => c * (n + 1) ^ d) (by fun_prop)
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hev
  let g : List Bool → List Bool := fun x =>
    (idxB x.length).elim (encQPS unsolvableQPS) fun jb =>
      (idxA (f x).length).elim (encQPS unsolvableQPS) fun ja =>
        if jb % 2 = 0 ∧ ja % 2 = 0 ∧ ja ≤ jb then f x else encQPS unsolvableQPS
  have hg_pt : ComputableInPolyTime g encBits encBits := by
    have hB : ComputableInPolyTime (fun x : List Bool => idxB x.length)
        encBits (encOption encUnary) := hidxB_pt.comp (encoding_length encBits)
    have hA : ComputableInPolyTime (fun p : List Bool × ℕ => idxA (f p.1).length)
        (encPair encBits encUnary) (encOption encUnary) :=
      hidxA_pt.comp ((encoding_length encBits).comp (hf_pt.comp (fst _ _)))
    have hinner : ComputableInPolyTime (fun q : (List Bool × ℕ) × ℕ =>
        if q.1.2 % 2 = 0 ∧ q.2 % 2 = 0 ∧ q.2 ≤ q.1.2 then f q.1.1 else encQPS unsolvableQPS)
        (encPair (encPair encBits encUnary) encUnary) encBits := by
      have hcond : ComputableInPolyTime (fun q : (List Bool × ℕ) × ℕ =>
          decide (q.1.2 % 2 = 0) && decide (q.2 % 2 = 0) && decide (q.2 ≤ q.1.2))
          (encPair (encPair encBits encUnary) encUnary) encBool := by fun_prop
      exact (ComputableInPolyTime.ite' hcond (hf_pt.comp ((fst _ _).comp (fst _ _)))
        (.const (encQPS unsolvableQPS))).of_enc_eq fun q => by
          by_cases h1 : q.1.2 % 2 = 0 <;> by_cases h2 : q.2 % 2 = 0 <;>
            by_cases h3 : q.2 ≤ q.1.2 <;> simp [h1, h2, h3]
    have hmid : ComputableInPolyTime (fun p : List Bool × ℕ =>
        (idxA (f p.1).length).elim (encQPS unsolvableQPS) fun ja =>
          if p.2 % 2 = 0 ∧ ja % 2 = 0 ∧ ja ≤ p.2 then f p.1 else encQPS unsolvableQPS)
        (encPair encBits encUnary) encBits :=
      (ComputableInPolyTime.optionElimWithInput hA (.const (encQPS unsolvableQPS))
        hinner).of_enc_eq fun _ => rfl
    exact (ComputableInPolyTime.optionElimWithInput hB (.const (encQPS unsolvableQPS))
      hmid).of_enc_eq fun _ => rfl
  have hg_memP : g ⁻¹' QPS0 ∈ P encBits := by
    refine preimage_QPS0_mem_P hDT hg_pt (C := T (encQPS unsolvableQPS).length) fun x => ?_
    dsimp only [g]
    cases hB : idxB x.length with
    | none => simp only [Option.elim_none]; omega
    | some jb =>
      cases hA : idxA (f x).length with
      | none => simp only [Option.elim_some, Option.elim_none]; omega
      | some ja =>
        simp only [Option.elim_some]
        split_ifs with hc
        · obtain ⟨hbEv, haEv, hle⟩ := hc
          obtain ⟨hb_lo, _⟩ := ((hidxB_spec x.length).2 jb).mp hB
          obtain ⟨_, ha_hi⟩ := ((hidxA_spec (f x).length).2 ja).mp hA
          have hki : ja / 2 ≤ jb / 2 := by omega
          have hja1 : ja + 1 ≤ 2 * (jb / 2) + 1 := by omega
          have hjb0 : 2 * (jb / 2) = jb := by omega
          have hfa_lt : (f x).length ≤ a (2 * (jb / 2) + 1) :=
            ha_hi.le.trans (hgap.1.monotone hja1)
          have hTle : T (f x).length ≤ x.length := calc
            T (f x).length ≤ T (a (2 * (jb / 2) + 1)) := hTmono hfa_lt
            _ ≤ b (2 * (jb / 2)) := (hgap.2.2 (jb / 2)).1
            _ = b jb := by rw [hjb0]
            _ ≤ x.length := hb_lo
          omega
        · omega
  refine closedUnderFiniteVariation_P encBits hg_memP
    ((List.finite_length_lt Bool N₀).subset fun x hx => ?_)
  by_contra hlen
  simp only [Set.mem_ofPred_eq, not_lt] at hlen
  have hiff : x ∈ g ⁻¹' QPS0 ↔ x ∈ langOfSeq b := by
    simp only [Set.mem_preimage, g]
    cases hB : idxB x.length with
    | none =>
      have hlt : x.length < b 0 := (hidxB_spec x.length).1.mp hB
      simp only [Option.elim_none, encQPS_unsolvableQPS_notMem, false_iff]
      rintro ⟨_, i, hi, _⟩
      have := hgap.2.1.monotone (Nat.zero_le (2 * i))
      omega
    | some jb =>
      obtain ⟨hb_lo, hb_hi⟩ := ((hidxB_spec x.length).2 jb).mp hB
      simp only [Option.elim_some]
      by_cases hbEv : jb % 2 = 0
      · rw [hf_red x]
        have hfx_lt : (f x).length < a (2 * (jb / 2) + 2) := calc
          (f x).length ≤ c * (x.length + 1) ^ d := by simpa [encBits_apply] using hlen_f x
          _ < 2 ^ x.length := hN₀ x.length hlen
          _ ≤ 2 ^ b (2 * (jb / 2) + 1) :=
            Nat.pow_le_pow_right (by decide)
              (by rw [show 2 * (jb / 2) + 1 = jb + 1 by omega]; exact hb_hi.le)
          _ ≤ T (b (2 * (jb / 2) + 1)) := hTexp _
          _ ≤ a (2 * (jb / 2) + 2) := (hgap.2.2 (jb / 2)).2
        cases hA : idxA (f x).length with
        | none =>
          have hltA : (f x).length < a 0 := (hidxA_spec (f x).length).1.mp hA
          simp only [Option.elim_none, encQPS_unsolvableQPS_notMem, false_iff]
          rintro ⟨_, k, hk, _⟩
          have := hgap.1.monotone (Nat.zero_le (2 * k))
          omega
        | some ja =>
          obtain ⟨ha_lo, ha_hi⟩ := ((hidxA_spec (f x).length).2 ja).mp hA
          simp only [Option.elim_some]
          by_cases haEv : ja % 2 = 0
          · have hja_lt : ja < 2 * (jb / 2) + 2 := by
              by_contra hge; push Not at hge
              have := hgap.1.monotone hge
              omega
            have hle : ja ≤ jb := by omega
            simp only [hbEv, haEv, hle, and_self, ↓reduceIte, langOfSeq, Set.mem_ofPred_eq]
            have hact : ∃ k, a (2 * k) ≤ (f x).length ∧ (f x).length < a (2 * k + 1) :=
              (activeBand_iff_of_maxIndex hgap.1 hidxA_spec (f x).length).mpr ⟨ja, hA, haEv⟩
            simp [hact]
          · simp only [haEv, false_and, and_false, ↓reduceIte, encQPS_unsolvableQPS_notMem,
              false_iff]
            rintro ⟨_, hact⟩
            exact not_activeBand_of_idx_odd hgap.1 ha_lo ha_hi haEv hact
      · have hnotb : x ∉ langOfSeq b := fun ⟨_, hact⟩ =>
          not_activeBand_of_idx_odd hgap.2.1 hb_lo hb_hi hbEv hact
        cases hA : idxA (f x).length <;>
          simp [hbEv, hnotb, encQPS_unsolvableQPS_notMem]
  rw [Set.mem_symmDiff] at hx
  rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact h2 (hiff.mp h1)
  · exact h2 (hiff.mpr h1)

/-- Symmetric direction: if `L(a) ≤ₘᵖ L(b)` under `HasTimeGap T a b` with `QPS0 ∈ DTIME encBits T`,
then `L(a) ∈ P`. -/
theorem langOfSeq_left_mem_P_of_reducible {T a b : ℕ → ℕ}
    (hDT : QPS0 ∈ DTIME encBits T) (hTmono : Monotone T) (hTexp : ∀ m, 2 ^ m ≤ T m)
    (hgap : HasTimeGap T a b) (hPa : PolyTimeMaxIndex a) (hPb : PolyTimeMaxIndex b)
    (hred : PolyTimeReducible encBits encBits (langOfSeq a) (langOfSeq b)) :
    langOfSeq a ∈ P encBits := by
  obtain ⟨f, hf_pt, hf_red⟩ := hred
  obtain ⟨idxA, hidxA_pt, hidxA_spec⟩ := hPa
  obtain ⟨idxB, hidxB_pt, hidxB_spec⟩ := hPb
  obtain ⟨c, d, hlen_f⟩ := hf_pt.polyBounded_length.exists_le
  have hev : ∀ᶠ n in Filter.atTop, c * (n + 1) ^ d < 2 ^ n :=
    Cslib.PolynomiallyBounded.eventually_lt_two_pow (f := fun n => c * (n + 1) ^ d) (by fun_prop)
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hev
  let M₀ := max N₀ (a 2)
  let g : List Bool → List Bool := fun x =>
    (idxA x.length).elim (encQPS unsolvableQPS) fun ja =>
      (idxB (f x).length).elim (encQPS unsolvableQPS) fun jb =>
        if ja % 2 = 0 ∧ jb % 2 = 0 ∧ jb < ja then f x else encQPS unsolvableQPS
  have hg_pt : ComputableInPolyTime g encBits encBits := by
    have hA : ComputableInPolyTime (fun x : List Bool => idxA x.length)
        encBits (encOption encUnary) := hidxA_pt.comp (encoding_length encBits)
    have hB : ComputableInPolyTime (fun p : List Bool × ℕ => idxB (f p.1).length)
        (encPair encBits encUnary) (encOption encUnary) :=
      hidxB_pt.comp ((encoding_length encBits).comp (hf_pt.comp (fst _ _)))
    have hinner : ComputableInPolyTime (fun q : (List Bool × ℕ) × ℕ =>
        if q.1.2 % 2 = 0 ∧ q.2 % 2 = 0 ∧ q.2 < q.1.2 then f q.1.1 else encQPS unsolvableQPS)
        (encPair (encPair encBits encUnary) encUnary) encBits := by
      have hcond : ComputableInPolyTime (fun q : (List Bool × ℕ) × ℕ =>
          decide (q.1.2 % 2 = 0) && decide (q.2 % 2 = 0) && decide (q.2 < q.1.2))
          (encPair (encPair encBits encUnary) encUnary) encBool := by fun_prop
      exact (ComputableInPolyTime.ite' hcond (hf_pt.comp ((fst _ _).comp (fst _ _)))
        (.const (encQPS unsolvableQPS))).of_enc_eq fun q => by
          by_cases h1 : q.1.2 % 2 = 0 <;> by_cases h2 : q.2 % 2 = 0 <;>
            by_cases h3 : q.2 < q.1.2 <;> simp [h1, h2, h3]
    have hmid : ComputableInPolyTime (fun p : List Bool × ℕ =>
        (idxB (f p.1).length).elim (encQPS unsolvableQPS) fun jb =>
          if p.2 % 2 = 0 ∧ jb % 2 = 0 ∧ jb < p.2 then f p.1 else encQPS unsolvableQPS)
        (encPair encBits encUnary) encBits :=
      (ComputableInPolyTime.optionElimWithInput hB (.const (encQPS unsolvableQPS))
        hinner).of_enc_eq fun _ => rfl
    exact (ComputableInPolyTime.optionElimWithInput hA (.const (encQPS unsolvableQPS))
      hmid).of_enc_eq fun _ => rfl
  have hg_memP : g ⁻¹' QPS0 ∈ P encBits := by
    refine preimage_QPS0_mem_P hDT hg_pt (C := T (encQPS unsolvableQPS).length) fun x => ?_
    dsimp only [g]
    cases hA : idxA x.length with
    | none => simp only [Option.elim_none]; omega
    | some ja =>
      cases hB : idxB (f x).length with
      | none => simp only [Option.elim_some, Option.elim_none]; omega
      | some jb =>
        simp only [Option.elim_some]
        split_ifs with hc
        · obtain ⟨haEv, hbEv, hlt⟩ := hc
          obtain ⟨ha_lo, _⟩ := ((hidxA_spec x.length).2 ja).mp hA
          obtain ⟨_, hb_hi⟩ := ((hidxB_spec (f x).length).2 jb).mp hB
          have hja_ge2 : 2 ≤ ja := by omega
          let i' := ja / 2 - 1
          have hja_eq : 2 * i' + 2 = ja := by omega
          have hjb1 : jb + 1 ≤ 2 * i' + 1 := by omega
          have hfb_le : (f x).length ≤ b (2 * i' + 1) :=
            hb_hi.le.trans (hgap.2.1.monotone hjb1)
          have hTle : T (f x).length ≤ x.length := calc
            T (f x).length ≤ T (b (2 * i' + 1)) := hTmono hfb_le
            _ ≤ a (2 * i' + 2) := (hgap.2.2 i').2
            _ = a ja := by rw [hja_eq]
            _ ≤ x.length := ha_lo
          omega
        · omega
  refine closedUnderFiniteVariation_P encBits hg_memP
    ((List.finite_length_lt Bool M₀).subset fun x hx => ?_)
  by_contra hlen
  simp only [Set.mem_ofPred_eq, not_lt] at hlen
  have hlenN : N₀ ≤ x.length := (le_max_left _ _).trans hlen
  have hlenA2 : a 2 ≤ x.length := (le_max_right _ _).trans hlen
  have hiff : x ∈ g ⁻¹' QPS0 ↔ x ∈ langOfSeq a := by
    simp only [Set.mem_preimage, g]
    cases hA : idxA x.length with
    | none =>
      have hlt : x.length < a 0 := (hidxA_spec x.length).1.mp hA
      simp only [Option.elim_none, encQPS_unsolvableQPS_notMem, false_iff]
      rintro ⟨_, i, hi, _⟩
      have := hgap.1.monotone (Nat.zero_le (2 * i))
      omega
    | some ja =>
      obtain ⟨ha_lo, ha_hi⟩ := ((hidxA_spec x.length).2 ja).mp hA
      simp only [Option.elim_some]
      by_cases haEv : ja % 2 = 0
      · rw [hf_red x]
        have hja_ge2 : 2 ≤ ja := by
          by_contra hlt2
          have h1 : ja + 1 ≤ 2 := by omega
          have := hgap.1.monotone h1
          omega
        have hfx_lt : (f x).length < b ja := calc
          (f x).length ≤ c * (x.length + 1) ^ d := by simpa [encBits_apply] using hlen_f x
          _ < 2 ^ x.length := hN₀ x.length hlenN
          _ ≤ 2 ^ a (2 * (ja / 2) + 1) :=
            Nat.pow_le_pow_right (by decide)
              (by rw [show 2 * (ja / 2) + 1 = ja + 1 by omega]; exact ha_hi.le)
          _ ≤ T (a (2 * (ja / 2) + 1)) := hTexp _
          _ ≤ b (2 * (ja / 2)) := (hgap.2.2 (ja / 2)).1
          _ = b ja := by rw [show 2 * (ja / 2) = ja by omega]
        cases hB : idxB (f x).length with
        | none =>
          have hltB : (f x).length < b 0 := (hidxB_spec (f x).length).1.mp hB
          simp only [Option.elim_none, encQPS_unsolvableQPS_notMem, false_iff]
          rintro ⟨_, k, hk, _⟩
          have := hgap.2.1.monotone (Nat.zero_le (2 * k))
          omega
        | some jb =>
          obtain ⟨hb_lo, hb_hi⟩ := ((hidxB_spec (f x).length).2 jb).mp hB
          simp only [Option.elim_some]
          by_cases hbEv : jb % 2 = 0
          · have hlt_jb : jb < ja := by
              by_contra hge; push Not at hge
              have := hgap.2.1.monotone hge
              omega
            simp only [haEv, hbEv, hlt_jb, and_self, ↓reduceIte, langOfSeq, Set.mem_ofPred_eq]
            have hact : ∃ k, b (2 * k) ≤ (f x).length ∧ (f x).length < b (2 * k + 1) :=
              (activeBand_iff_of_maxIndex hgap.2.1 hidxB_spec (f x).length).mpr ⟨jb, hB, hbEv⟩
            simp [hact]
          · simp only [hbEv, false_and, and_false, ↓reduceIte, encQPS_unsolvableQPS_notMem,
              false_iff]
            rintro ⟨_, hact⟩
            exact not_activeBand_of_idx_odd hgap.2.1 hb_lo hb_hi hbEv hact
      · have hnota : x ∉ langOfSeq a := fun ⟨_, hact⟩ =>
          not_activeBand_of_idx_odd hgap.1 ha_lo ha_hi haEv hact
        cases hB : idxB (f x).length <;>
          simp [haEv, hnota, encQPS_unsolvableQPS_notMem]
  rw [Set.mem_symmDiff] at hx
  rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact h2 (hiff.mp h1)
  · exact h2 (hiff.mpr h1)

/-- **Repaired Lemma 1** (`lemma:L(a)notcomplete`, `arXiv:2502.00680`): under a `DTIME(T)` gap
`HasTimeGap T a b` matching a deterministic solver `QPS0 ∈ DTIME encBits T` (`Monotone T`,
`∀ m, 2^m ≤ T m`) and polynomial-time unary index functions for `a` and `b`, if
`L(a), L(b) ∈ ∃ℝ \ NP`, then neither `L(a)` nor `L(b)` is `∃ℝ`-complete. -/
theorem not_ExistsRComplete_of_hasTimeGap {T a b : ℕ → ℕ}
    (hDT : QPS0 ∈ DTIME encBits T) (hTmono : Monotone T) (hTexp : ∀ m, 2 ^ m ≤ T m)
    (hgap : HasTimeGap T a b) (hPa : PolyTimeMaxIndex a) (hPb : PolyTimeMaxIndex b)
    (haE : langOfSeq a ∈ ExistsR) (hbE : langOfSeq b ∈ ExistsR)
    (haNotNP : langOfSeq a ∉ NP encBits) (hbNotNP : langOfSeq b ∉ NP encBits) :
    ¬ExistsRComplete (langOfSeq a) ∧ ¬ExistsRComplete (langOfSeq b) := by
  refine ⟨fun hcompA => ?_, fun hcompB => ?_⟩
  · have hred : PolyTimeReducible encBits encBits (langOfSeq b) (langOfSeq a) :=
      (mem_ExistsR_iff.mp hbE).trans (existsRComplete_iff.mp hcompA).2
    exact hbNotNP
      (P_subset_NP (langOfSeq_right_mem_P_of_reducible hDT hTmono hTexp hgap hPa hPb hred))
  · have hred : PolyTimeReducible encBits encBits (langOfSeq a) (langOfSeq b) :=
      (mem_ExistsR_iff.mp haE).trans (existsRComplete_iff.mp hcompB).2
    exact haNotNP
      (P_subset_NP (langOfSeq_left_mem_P_of_reducible hDT hTmono hTexp hgap hPa hPb hred))

/-! ### Theorem 6: Off-by-one witness and repaired 4-phase delayed diagonalization -/

/-- **Witness for Steps (2.2)/(4.2) off-by-one**
(`2025-CiE-structural-results-existsR.tex:877, 894`):
if a witness `x` has length `k = n` and the algorithm sets the closing endpoint `a_{2i+2} := n`,
then `x.length` does NOT lie in the half-open active band `[a_{2i+1}, a_{2i+2})`. Setting the
closing endpoint to `k + 1` (or requiring `k < n` when setting `a_{2i+2} := n`) repairs this. -/
theorem verbatim_step42_excludes_witness (aStart n : ℕ) (x : List Bool) (hx : x.length = n) :
    ¬(aStart ≤ x.length ∧ x.length < n) := by
  omega

namespace FourPhaseDiag

open Ladner (word index word_index index_word length_word_lt capPow computableInPolyTime_capPow)

/-- Polynomial-time test for `2 ^ (m ^ K) ≤ n` in unary `(m, n)`. -/
private def gapReached (K m n : ℕ) : Bool :=
  decide (1 ≤ n) && decide (capPow m K (Nat.log 2 n + 1) ≤ Nat.log 2 n)

private theorem gapReached_eq_true_iff (K m n : ℕ) :
    gapReached K m n = true ↔ 2 ^ (m ^ K) ≤ n := by
  unfold gapReached capPow
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨hn1, hmin⟩
    have hle : m ^ K ≤ Nat.log 2 n := by omega
    exact Nat.pow_le_of_le_log (by omega) hle
  · intro hpow
    have hpos : 1 ≤ 2 ^ (m ^ K) := Nat.one_le_two_pow
    have hn1 : 1 ≤ n := hpos.trans hpow
    have hle : m ^ K ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by decide) hpow
    exact ⟨hn1, by omega⟩

private def disagreeOpt (u v : Option Bool) : Bool :=
  u.isSome && v.isSome && !decide (u = v)

private theorem disagreeOpt_iff {u v : Option Bool} :
    disagreeOpt u v = true ↔ ∃ b : Bool, u = some b ∧ v = some !b := by
  rcases u with _ | (_ | _) <;> rcases v with _ | (_ | _) <;> simp [disagreeOpt]

/-- Search among words `word j` with `j < tbl.length` for a word whose length was assigned to
stage `s` and on which `dQPS` and `dNP` (for index `s / 4`) both halt within `tbl.length` steps
and disagree. -/
private def witnessAtStage (dQPS dNP : Desc) (tbl : List ℕ) (s : ℕ) : Bool :=
  (List.range tbl.length).any fun j =>
    decide (tbl.getD (word j).length 0 = s) &&
      disagreeOpt (runBool dQPS (word j) tbl.length)
        (runBool dNP (encPair encUnary encBits (s / 4, word j)) tbl.length)

/-- One step of the 4-phase delayed-diagonalization course-of-values recursion. -/
private def stageStep (K : ℕ) (dQPS dNP : Desc) (tbl : List ℕ) : ℕ :=
  if tbl.isEmpty then 0
  else
    let s := tbl.getD (tbl.length - 1) 0
    if s % 4 = 0 ∨ s % 4 = 2 then
      if witnessAtStage dQPS dNP tbl s then s + 1 else s
    else
      let lastEnd := tbl.countP fun v => decide (v < s)
      if gapReached K lastEnd tbl.length then s + 1 else s

private def diagTable (K : ℕ) (dQPS dNP : Desc) : ℕ → List ℕ :=
  List.courseOfValues (stageStep K dQPS dNP)

private def diagStage (K : ℕ) (dQPS dNP : Desc) (n : ℕ) : ℕ :=
  stageStep K dQPS dNP (diagTable K dQPS dNP n)

private theorem diagTable_eq (K : ℕ) (dQPS dNP : Desc) (n : ℕ) :
    diagTable K dQPS dNP n = (List.range n).map (diagStage K dQPS dNP) :=
  List.courseOfValues_eq (stageStep K dQPS dNP) n

private theorem length_diagTable (K : ℕ) (dQPS dNP : Desc) (n : ℕ) :
    (diagTable K dQPS dNP n).length = n :=
  List.length_courseOfValues (stageStep K dQPS dNP) n

private theorem getD_diagTable (K : ℕ) (dQPS dNP : Desc) {n m : ℕ} (h : m < n) :
    (diagTable K dQPS dNP n).getD m 0 = diagStage K dQPS dNP m :=
  List.getD_courseOfValues (stageStep K dQPS dNP) 0 h

private theorem diagStage_zero (K : ℕ) (dQPS dNP : Desc) : diagStage K dQPS dNP 0 = 0 := by
  simp [diagStage, stageStep, diagTable]

private theorem diagStage_succ (K : ℕ) (dQPS dNP : Desc) (n : ℕ) :
    diagStage K dQPS dNP (n + 1) =
      let tbl := diagTable K dQPS dNP (n + 1)
      let s := diagStage K dQPS dNP n
      if s % 4 = 0 ∨ s % 4 = 2 then
        if witnessAtStage dQPS dNP tbl s then s + 1 else s
      else
        let lastEnd := tbl.countP fun v => decide (v < s)
        if gapReached K lastEnd (n + 1) then s + 1 else s := by
  conv_lhs => unfold diagStage stageStep
  dsimp only
  have hlen : (diagTable K dQPS dNP (n + 1)).length = n + 1 := length_diagTable K dQPS dNP (n + 1)
  have hne : (diagTable K dQPS dNP (n + 1)).isEmpty = false := by
    rw [List.isEmpty_eq_false_iff_exists_mem]
    have hpos : 0 < (diagTable K dQPS dNP (n + 1)).length := by omega
    exact ⟨(diagTable K dQPS dNP (n + 1))[0]'hpos, List.getElem_mem hpos⟩
  simp only [hne, Bool.false_eq_true, ↓reduceIte, hlen, Nat.add_sub_cancel,
    getD_diagTable K dQPS dNP (Nat.lt_succ_self n)]

private theorem diagStage_le_succ (K : ℕ) (dQPS dNP : Desc) (n : ℕ) :
    diagStage K dQPS dNP n ≤ diagStage K dQPS dNP (n + 1) := by
  rw [diagStage_succ]; dsimp only; split_ifs <;> omega

private theorem diagStage_succ_le (K : ℕ) (dQPS dNP : Desc) (n : ℕ) :
    diagStage K dQPS dNP (n + 1) ≤ diagStage K dQPS dNP n + 1 := by
  rw [diagStage_succ]; dsimp only; split_ifs <;> omega

private theorem diagStage_mono (K : ℕ) (dQPS dNP : Desc) : Monotone (diagStage K dQPS dNP) :=
  monotone_nat_of_le_succ (diagStage_le_succ K dQPS dNP)

private theorem diagStage_le_self (K : ℕ) (dQPS dNP : Desc) (n : ℕ) :
    diagStage K dQPS dNP n ≤ n := by
  induction n with
  | zero => rw [diagStage_zero]
  | succ n ih => have := diagStage_succ_le K dQPS dNP n; omega

/-- Count of entries strictly below `s` in `diagTable n` when `s` is first attained at `m ≤ n`. -/
private theorem countP_lt_eq_first (K : ℕ) (dQPS dNP : Desc) {s m n : ℕ}
    (hmn : m ≤ n) (hm : diagStage K dQPS dNP m = s)
    (hmin : ∀ k < m, diagStage K dQPS dNP k < s) :
    ((diagTable K dQPS dNP n).countP fun v => decide (v < s)) = m := by
  rw [diagTable_eq, List.countP_map]
  have hpart : List.range n = List.range m ++ (List.range (n - m)).map (m + ·) := by
    refine List.ext_getElem (by simp; omega) fun i h1 h2 => ?_
    simp only [List.getElem_range, List.getElem_append, List.length_range, List.getElem_map]
    split_ifs with hi
    · simp
    · omega
  rw [hpart, List.countP_append]
  have h1 : ((List.range m).countP fun k => decide (diagStage K dQPS dNP k < s)) = m := by
    rw [List.countP_eq_length.mpr fun k hk => by
      simp only [List.mem_range] at hk
      exact decide_eq_true (hmin k hk)]
    exact List.length_range
  have h2 : (((List.range (n - m)).map (m + ·)).countP fun k =>
      decide (diagStage K dQPS dNP k < s)) = 0 := by
    rw [List.countP_eq_zero]
    intro k hk
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp hk
    have hge : s ≤ diagStage K dQPS dNP (m + r) :=
      hm ▸ diagStage_mono K dQPS dNP (Nat.le_add_right m r)
    simp [not_lt.mpr hge]
  change ((List.range m).countP fun k => decide (diagStage K dQPS dNP k < s)) +
      (((List.range (n - m)).map (m + ·)).countP fun k =>
        decide (diagStage K dQPS dNP k < s)) = m
  rw [h1, h2, add_zero]

/-! #### Polynomial-time computability of `diagStage` -/

private theorem pt_gapReached (K : ℕ) :
    ComputableInPolyTime (fun p : ℕ × ℕ => gapReached K p.1 p.2)
      (encPair encUnary encUnary) encBool := by
  unfold gapReached
  fun_prop

private theorem pt_disagreeOpt :
    ComputableInPolyTime (fun p : Option Bool × Option Bool => disagreeOpt p.1 p.2)
      (encPair (encOption encBool) (encOption encBool)) encBool := by
  unfold disagreeOpt
  fun_prop

private theorem pt_witnessAtStage (dQPS dNP : Desc) :
    ComputableInPolyTime (fun p : List ℕ × ℕ => witnessAtStage dQPS dNP p.1 p.2)
      (encPair (encList encUnary) encUnary) encBool := by
  have hd := pt_disagreeOpt
  have hbody : ComputableInPolyTime (fun q : (List ℕ × ℕ) × ℕ =>
      decide (q.1.1.getD (word q.2).length 0 = q.1.2) &&
        disagreeOpt (runBool dQPS (word q.2) q.1.1.length)
          (runBool dNP (encPair encUnary encBits (q.1.2 / 4, word q.2)) q.1.1.length))
      (encPair (encPair (encList encUnary) encUnary) encUnary) encBool := by
    fun_prop
  unfold witnessAtStage
  fun_prop

private theorem pt_stageStep (K : ℕ) (dQPS dNP : Desc) :
    ComputableInPolyTime (stageStep K dQPS dNP) (encList encUnary) encUnary := by
  have hw := pt_witnessAtStage dQPS dNP
  have hgap := pt_gapReached K
  have hcount : ComputableInPolyTime
      (fun tbl : List ℕ => tbl.countP fun v => decide (v < tbl.getD (tbl.length - 1) 0))
      (encList encUnary) encUnary := by
    have hpred : ComputableInPolyTime
        (fun q : List ℕ × ℕ => decide (q.2 < q.1.getD (q.1.length - 1) 0))
        (encPair (encList encUnary) encUnary) encBool := by fun_prop
    exact countPWithInput (encA := encUnary) .id' hpred
  have hs : ComputableInPolyTime (fun tbl : List ℕ => tbl.getD (tbl.length - 1) 0)
      (encList encUnary) encUnary := by fun_prop
  have hcondPhase : ComputableInPolyTime
      (fun tbl : List ℕ =>
        decide (tbl.getD (tbl.length - 1) 0 % 4 = 0) ||
          decide (tbl.getD (tbl.length - 1) 0 % 4 = 2))
      (encList encUnary) encBool := by fun_prop
  have hbr1 : ComputableInPolyTime (fun tbl : List ℕ =>
      if witnessAtStage dQPS dNP tbl (tbl.getD (tbl.length - 1) 0) then
        tbl.getD (tbl.length - 1) 0 + 1
      else tbl.getD (tbl.length - 1) 0) (encList encUnary) encUnary := by fun_prop
  have hbr2 : ComputableInPolyTime (fun tbl : List ℕ =>
      if gapReached K (tbl.countP fun v => decide (v < tbl.getD (tbl.length - 1) 0)) tbl.length then
        tbl.getD (tbl.length - 1) 0 + 1
      else tbl.getD (tbl.length - 1) 0) (encList encUnary) encUnary := by fun_prop
  have hmid : ComputableInPolyTime (fun tbl : List ℕ =>
      if tbl.isEmpty then 0
      else if (decide (tbl.getD (tbl.length - 1) 0 % 4 = 0) ||
          decide (tbl.getD (tbl.length - 1) 0 % 4 = 2)) then
        if witnessAtStage dQPS dNP tbl (tbl.getD (tbl.length - 1) 0) then
          tbl.getD (tbl.length - 1) 0 + 1
        else tbl.getD (tbl.length - 1) 0
      else
        if gapReached K (tbl.countP fun v => decide (v < tbl.getD (tbl.length - 1) 0))
            tbl.length then
          tbl.getD (tbl.length - 1) 0 + 1
        else tbl.getD (tbl.length - 1) 0) (encList encUnary) encUnary := by fun_prop
  refine hmid.of_enc_eq fun tbl => congrArg encUnary ?_
  unfold stageStep
  simp only [Bool.or_eq_true, decide_eq_true_eq]

private theorem pt_diagTable (K : ℕ) (dQPS dNP : Desc) :
    ComputableInPolyTime (diagTable K dQPS dNP) encUnary (encList encUnary) :=
  .courseOfValues (pt_stageStep K dQPS dNP) .id fun n i hi => by
    have hs : List.courseOfValuesVal (stageStep K dQPS dNP) i = diagStage K dQPS dNP i := rfl
    simpa only [encUnary_apply, List.length_replicate, hs] using
      (diagStage_le_self K dQPS dNP i).trans hi.le

private theorem pt_diagStage (K : ℕ) (dQPS dNP : Desc) :
    ComputableInPolyTime (diagStage K dQPS dNP) encUnary encUnary :=
  (pt_stageStep K dQPS dNP).comp (pt_diagTable K dQPS dNP)

/-! #### Liveness and soundness of the 4-phase construction -/

private structure DiagSpec (dQPS dNP : Desc) (F : ℕ → Set (List Bool)) : Prop where
  soundQ : ∀ w t c, runBool dQPS w t = some c → (c = true ↔ w ∈ QPS0)
  completeQ : ∀ w, ∃ T, ∀ t, T ≤ t → ∃ c, runBool dQPS w t = some c
  soundF : ∀ i w t c, runBool dNP (encPair encUnary encBits (i, w)) t = some c →
    (c = true ↔ w ∈ F i)
  completeF : ∀ i w, ∃ T, ∀ t, T ≤ t →
    ∃ c, runBool dNP (encPair encUnary encBits (i, w)) t = some c

private theorem exists_diagStage_eq {K : ℕ} {dQPS dNP : Desc} {F : ℕ → Set (List Bool)}
    (hS : DiagSpec dQPS dNP F) (hinf : ∀ i, (QPS0 ∆ F i).Infinite) (s : ℕ) :
    ∃ n, diagStage K dQPS dNP n = s := by
  induction s with
  | zero => exact ⟨0, diagStage_zero K dQPS dNP⟩
  | succ s ih =>
    obtain ⟨n₀, hn₀⟩ := ih
    have hex : ∃ m, s ≤ diagStage K dQPS dNP m := ⟨n₀, hn₀.ge⟩
    let m₀ := Nat.find hex
    have hm₀_ge : s ≤ diagStage K dQPS dNP m₀ := Nat.find_spec hex
    have hm₀_min : ∀ k < m₀, diagStage K dQPS dNP k < s := fun k hk =>
      not_le.mp (Nat.find_min hex hk)
    have hm₀_eq : diagStage K dQPS dNP m₀ = s := by
      cases hm : m₀ with
      | zero =>
        rw [hm, diagStage_zero] at hm₀_ge
        rw [diagStage_zero]; omega
      | succ p =>
        have hp : diagStage K dQPS dNP p < s := hm₀_min p (by omega)
        have hstep := diagStage_succ_le K dQPS dNP p
        rw [hm] at hm₀_ge; omega
    by_contra hne
    simp only [not_exists] at hne
    have hstay : ∀ n, m₀ ≤ n → diagStage K dQPS dNP n = s := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => exact hm₀_eq
      | succ n _ ihn =>
        exact Nat.le_antisymm
          (Nat.lt_succ_iff.mp (lt_of_le_of_ne (ihn ▸ diagStage_succ_le K dQPS dNP n) (hne (n + 1))))
          (ihn ▸ diagStage_le_succ K dQPS dNP n)
    by_cases hph : s % 4 = 0 ∨ s % 4 = 2
    · refine hinf (s / 4) ((List.finite_length_lt Bool m₀).subset fun w hw => ?_)
      refine Nat.lt_of_not_le fun hlen => ?_
      have hsep : ¬(w ∈ QPS0 ↔ w ∈ F (s / 4)) := fun hiff =>
        (Set.mem_symmDiff.mp hw).elim (fun h => h.2 (hiff.mp h.1)) fun h => h.2 (hiff.mpr h.1)
      obtain ⟨T₁, hT₁⟩ := hS.completeQ w
      obtain ⟨T₂, hT₂⟩ := hS.completeF (s / 4) w
      let N := max (max m₀ (index w + 1)) (max T₁ T₂)
      have hwit : witnessAtStage dQPS dNP (diagTable K dQPS dNP (N + 1)) s = true := by
        refine List.any_eq_true.mpr ⟨index w, ?_, ?_⟩
        · rw [length_diagTable, List.mem_range]; omega
        · have hwlen : w.length < N + 1 :=
            (word_index w ▸ length_word_lt (index w)).trans_le (by omega)
          obtain ⟨c₁, hc₁⟩ := hT₁ (N + 1) (by omega)
          obtain ⟨c₂, hc₂⟩ := hT₂ (N + 1) (by omega)
          have h1 := hS.soundQ w (N + 1) c₁ hc₁
          have h2 := hS.soundF (s / 4) w (N + 1) c₂ hc₂
          rw [word_index, length_diagTable, getD_diagTable K dQPS dNP hwlen, hstay w.length hlen,
            hc₁, hc₂]
          simp only [decide_true, Bool.true_and]
          refine disagreeOpt_iff.mpr ⟨c₁, rfl, ?_⟩
          cases c₁ <;> cases c₂ <;> simp_all
      have hstep := diagStage_succ K dQPS dNP N
      rw [hstay N (by omega)] at hstep
      simp only [hph, ↓reduceIte, hwit] at hstep
      exact hne (N + 1) hstep
    · let N := max m₀ (2 ^ (m₀ ^ K))
      have hcnt : ((diagTable K dQPS dNP (N + 1)).countP fun v => decide (v < s)) = m₀ :=
        countP_lt_eq_first K dQPS dNP (by omega) hm₀_eq hm₀_min
      have hgap : gapReached K m₀ (N + 1) = true :=
        (gapReached_eq_true_iff K m₀ (N + 1)).mpr (by omega)
      have hstep := diagStage_succ K dQPS dNP N
      rw [hstay N (le_max_left _ _)] at hstep
      simp only [hph, ↓reduceIte, hcnt, hgap] at hstep
      exact hne (N + 1) hstep

end FourPhaseDiag

/-- **Repaired Theorem 6** (`arXiv:2502.00680`, Section 4): assuming `∃ℝ ≠ NP`, there exist a
monotone super-exponential time bound `T` with `QPS0 ∈ DTIME encBits T` and `∀ m, 2^m ≤ T m`,
together with two strictly increasing sequences `a, b : ℕ → ℕ` built by 4-phase delayed
diagonalization, satisfying:
1. `HasTimeGap T a b` and `HasExpGap a b`;
2. `PolyTimeMaxIndex a` and `PolyTimeMaxIndex b` (condition (ii));
3. `langOfSeq a ∈ ExistsR \ NP` and `langOfSeq b ∈ ExistsR \ NP`;
4. neither `langOfSeq a` nor `langOfSeq b` is `∃ℝ`-complete. -/
theorem theorem6_repaired (hne : ExistsR ≠ NP encBits) :
    ∃ (T a b : ℕ → ℕ),
      QPS0 ∈ DTIME encBits T ∧
      Monotone T ∧
      (∀ m, 2 ^ m ≤ T m) ∧
      HasTimeGap T a b ∧
      HasExpGap a b ∧
      PolyTimeMaxIndex a ∧
      PolyTimeMaxIndex b ∧
      langOfSeq a ∈ ExistsR ∧ langOfSeq a ∉ NP encBits ∧ ¬ExistsRComplete (langOfSeq a) ∧
      langOfSeq b ∈ ExistsR ∧ langOfSeq b ∉ NP encBits ∧ ¬ExistsRComplete (langOfSeq b) := by
  classical
  have hQPS_notNP : QPS0 ∉ NP encBits := QPS0_notMem_NP_of_ne hne
  obtain ⟨K₀, hDT₀⟩ := mem_EXP_iff.mp QPS0_mem_EXP
  let K := max K₀ 1
  let T : ℕ → ℕ := fun m => 2 ^ (m ^ K)
  have hK1 : 1 ≤ K := le_max_right K₀ 1
  have hK0 : K₀ ≤ K := le_max_left K₀ 1
  have hDT : QPS0 ∈ DTIME encBits T := by
    refine DTIME_mono_of_eventually_le (Filter.eventually_atTop.mpr ⟨1, fun m hm => ?_⟩) hDT₀
    exact Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right hm hK0)
  have hTmono : Monotone T := fun m₁ m₂ h =>
    Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_left h K)
  have hTexp : ∀ m, 2 ^ m ≤ T m := fun m => by
    refine Nat.pow_le_pow_right (by decide) ?_
    rcases eq_or_ne m 0 with rfl | hm
    · simp
    · calc m = m ^ 1 := (pow_one m).symm
        _ ≤ m ^ K := Nat.pow_le_pow_right (Nat.pos_of_ne_zero hm) hK1
  obtain ⟨fQ, hfQ_comp, hfQ_spec⟩ := QPS0_isDecidable.exists_isComputable
  obtain ⟨dQPS, hQ_sound, hQ_comp⟩ := hfQ_comp.exists_runBool
  obtain ⟨F_NP_fn, hFNP_comp, hNP_eq⟩ := recursivelyPresentable_NP
  obtain ⟨dNP, hNP_sound, hNP_comp⟩ := hFNP_comp.exists_runBool
  let F : ℕ → Set (List Bool) := fun i => {w | F_NP_fn (i, w) = true}
  have hSpec : FourPhaseDiag.DiagSpec dQPS dNP F :=
    { soundQ := fun w t c h => hQ_sound w t c h ▸ (hfQ_spec w).symm
      completeQ := fun w => (hQ_comp w).imp fun _ hT t ht => ⟨_, hT t ht⟩
      soundF := fun i w t c h => hNP_sound (i, w) t c h ▸ Iff.rfl
      completeF := fun i w => (hNP_comp (i, w)).imp fun _ hT t ht => ⟨_, hT t ht⟩ }
  have hinf : ∀ i, (QPS0 ∆ F i).Infinite := fun i =>
    (closedUnderFiniteVariation_NP encBits).infinite_symmDiff hQPS_notNP
      (hNP_eq.symm ▸ Set.mem_range_self i)
  have hexStage : ∀ s, ∃ n, FourPhaseDiag.diagStage K dQPS dNP n = s :=
    FourPhaseDiag.exists_diagStage_eq hSpec hinf
  let fst : ℕ → ℕ := fun s => Nat.find (hexStage s)
  have hfst_eq : ∀ s, FourPhaseDiag.diagStage K dQPS dNP (fst s) = s := fun s =>
    Nat.find_spec (hexStage s)
  have hfst_min : ∀ s k, k < fst s → FourPhaseDiag.diagStage K dQPS dNP k < s := by
    intro s k hk
    have hne : FourPhaseDiag.diagStage K dQPS dNP k ≠ s := Nat.find_min (hexStage s) hk
    have hle : FourPhaseDiag.diagStage K dQPS dNP k ≤ s :=
      (hfst_eq s) ▸ FourPhaseDiag.diagStage_mono K dQPS dNP hk.le
    omega
  have hfst_strictMono : StrictMono fst := by
    refine strictMono_nat_of_lt_succ fun s => ?_
    by_contra hge; push Not at hge
    have h1 := FourPhaseDiag.diagStage_mono K dQPS dNP hge
    rw [hfst_eq, hfst_eq] at h1
    omega
  have hstage_iff : ∀ s n, s ≤ FourPhaseDiag.diagStage K dQPS dNP n ↔ fst s ≤ n := by
    intro s n
    constructor
    · intro hge
      by_contra hlt; push Not at hlt
      have := hfst_min s n hlt
      omega
    · intro hle
      exact (hfst_eq s) ▸ FourPhaseDiag.diagStage_mono K dQPS dNP hle
  let a : ℕ → ℕ := fun k => if k % 2 = 0 then fst (2 * k) else fst (2 * k - 1)
  let b : ℕ → ℕ := fun k => if k % 2 = 0 then fst (2 * k + 2) else fst (2 * k + 1)
  have ha_even : ∀ i, a (2 * i) = fst (4 * i) := fun i => by simp [a]; ring_nf
  have ha_odd : ∀ i, a (2 * i + 1) = fst (4 * i + 1) := fun i => by
    have hmod : (2 * i + 1) % 2 ≠ 0 := by omega
    simp only [a, hmod, ↓reduceIte]
    congr 1; omega
  have hb_even : ∀ i, b (2 * i) = fst (4 * i + 2) := fun i => by simp [b]; ring_nf
  have hb_odd : ∀ i, b (2 * i + 1) = fst (4 * i + 3) := fun i => by
    have hmod : (2 * i + 1) % 2 ≠ 0 := by omega
    simp only [b, hmod, ↓reduceIte]
    congr 1; omega
  have ha_mono : StrictMono a := by
    refine strictMono_nat_of_lt_succ fun k => ?_
    rcases Nat.even_or_odd k with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · rw [← two_mul, ha_even, ha_odd]; exact hfst_strictMono (by omega)
    · rw [ha_odd, show 2 * i + 1 + 1 = 2 * (i + 1) by omega, ha_even]
      exact hfst_strictMono (by omega)
  have hb_mono : StrictMono b := by
    refine strictMono_nat_of_lt_succ fun k => ?_
    rcases Nat.even_or_odd k with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · rw [← two_mul, hb_even, hb_odd]; exact hfst_strictMono (by omega)
    · rw [hb_odd, show 2 * i + 1 + 1 = 2 * (i + 1) by omega, hb_even]
      exact hfst_strictMono (by omega)
  -- Gap property at every odd phase transition (4*i+1 -> 4*i+2 and 4*i+3 -> 4*i+4)
  have hgap_step : ∀ s, ¬(s % 4 = 0 ∨ s % 4 = 2) → T (fst s) ≤ fst (s + 1) := by
    intro s hph
    have hpos : 0 < fst (s + 1) :=
      (Nat.zero_le (fst 0)).trans_lt (hfst_strictMono (Nat.zero_lt_succ s))
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
    change fst (s + 1) = n + 1 at hn
    have hprev_lt : FourPhaseDiag.diagStage K dQPS dNP n < s + 1 :=
      hfst_min (s + 1) n (by omega)
    have hstep := FourPhaseDiag.diagStage_succ K dQPS dNP n
    have heq1 : FourPhaseDiag.diagStage K dQPS dNP (n + 1) = s + 1 := by
      rw [← hn]; exact hfst_eq (s + 1)
    have hge_s : FourPhaseDiag.diagStage K dQPS dNP n = s := by
      have hle := FourPhaseDiag.diagStage_succ_le K dQPS dNP n
      rw [heq1] at hle
      omega
    have hmn : fst s ≤ n + 1 := by
      have hlt : fst s < fst (s + 1) := hfst_strictMono (Nat.lt_succ_self s)
      omega
    have hcnt := FourPhaseDiag.countP_lt_eq_first K dQPS dNP hmn (hfst_eq s) (hfst_min s)
    rw [heq1, hge_s] at hstep
    simp only [hph, ↓reduceIte, hcnt] at hstep
    split_ifs at hstep with hgr
    · rw [hn]; exact (FourPhaseDiag.gapReached_eq_true_iff K (fst s) (n + 1)).mp hgr
    · omega
  have hTimeGap : HasTimeGap T a b := ⟨ha_mono, hb_mono, fun i => by
    rw [ha_odd, hb_even, hb_odd, show 2 * i + 2 = 2 * (i + 1) by omega, ha_even]
    refine ⟨hgap_step (4 * i + 1) (by omega), ?_⟩
    simpa [show 4 * (i + 1) = (4 * i + 3) + 1 by omega] using hgap_step (4 * i + 3) (by omega)⟩
  have hExpGap : HasExpGap a b := hTimeGap.hasExpGap hTexp
  -- PolyTimeMaxIndex for `a` and `b`
  have hPa : PolyTimeMaxIndex a := by
    let idxA : ℕ → Option ℕ := fun n =>
      let s := FourPhaseDiag.diagStage K dQPS dNP n
      some (2 * (s / 4) + if s % 4 = 0 then 0 else 1)
    have hpt : ComputableInPolyTime idxA encUnary (encOption encUnary) := by
      have hst := FourPhaseDiag.pt_diagStage K dQPS dNP
      unfold idxA
      fun_prop
    refine ⟨idxA, hpt, fun n => ⟨?_, fun j => ?_⟩⟩
    · have ha0 : a 0 = 0 := by
        rw [show (0 : ℕ) = 2 * 0 by rfl, ha_even]
        exact Nat.eq_zero_of_le_zero (by rw [← hstage_iff, FourPhaseDiag.diagStage_zero])
      simp [idxA, ha0]
    · simp only [idxA, Option.some.injEq]
      set s := FourPhaseDiag.diagStage K dQPS dNP n
      have hsn : fst s ≤ n ∧ n < fst (s + 1) := by
        constructor
        · exact (hstage_iff s n).mp le_rfl
        · by_contra hge; push Not at hge
          have := (hstage_iff (s + 1) n).mpr hge
          omega
      constructor
      · rintro rfl
        by_cases h0 : s % 4 = 0
        · simp only [h0, ↓reduceIte, add_zero]
          rw [ha_even, ha_odd, show 4 * (s / 4) = s by omega]
          exact hsn
        · simp only [h0, ↓reduceIte]
          rw [ha_odd, show 2 * (s / 4) + 1 + 1 = 2 * (s / 4 + 1) by omega, ha_even]
          refine ⟨(hfst_strictMono.monotone (by omega)).trans hsn.1,
            hsn.2.trans_le (hfst_strictMono.monotone (by omega))⟩
      · rintro ⟨hlo, hhi⟩
        rcases Nat.even_or_odd j with ⟨i, rfl⟩ | ⟨i, rfl⟩
        · rw [← two_mul] at hlo hhi ⊢
          rw [ha_even] at hlo; rw [ha_odd] at hhi
          have h1 : 4 * i ≤ s := (hstage_iff (4 * i) n).mpr hlo
          have h2 : s < 4 * i + 1 := by
            by_contra hge; push Not at hge
            have := (hstage_iff (4 * i + 1) n).mp hge
            omega
          have hs_eq : s = 4 * i := by omega
          simp [hs_eq]
        · rw [ha_odd] at hlo
          rw [show 2 * i + 1 + 1 = 2 * (i + 1) by omega, ha_even] at hhi
          have h1 : 4 * i + 1 ≤ s := (hstage_iff (4 * i + 1) n).mpr hlo
          have h2 : s < 4 * (i + 1) := by
            by_contra hge; push Not at hge
            have := (hstage_iff (4 * (i + 1)) n).mp hge
            omega
          have hdiv : s / 4 = i := by omega
          have hmod : s % 4 ≠ 0 := by omega
          simp [hdiv, hmod]
  have hPb : PolyTimeMaxIndex b := by
    let idxB : ℕ → Option ℕ := fun n =>
      let s := FourPhaseDiag.diagStage K dQPS dNP n
      if s < 2 then none
      else some (2 * ((s - 2) / 4) + if (s - 2) % 4 = 0 then 0 else 1)
    have hpt : ComputableInPolyTime idxB encUnary (encOption encUnary) := by
      have hst := FourPhaseDiag.pt_diagStage K dQPS dNP
      unfold idxB
      fun_prop
    refine ⟨idxB, hpt, fun n => ⟨?_, fun j => ?_⟩⟩
    · simp only [idxB]
      have hb0 : b 0 = fst 2 := by simpa using hb_even 0
      rw [hb0]
      split_ifs with hlt
      · simp only [true_iff]
        by_contra hge; push Not at hge
        have := (hstage_iff 2 n).mpr hge
        omega
      · simp only [false_iff, not_lt]
        exact (hstage_iff 2 n).mp (by omega)
    · simp only [idxB]
      set s := FourPhaseDiag.diagStage K dQPS dNP n
      have hsn : fst s ≤ n ∧ n < fst (s + 1) := by
        constructor
        · exact (hstage_iff s n).mp le_rfl
        · by_contra hge; push Not at hge
          have := (hstage_iff (s + 1) n).mpr hge
          omega
      by_cases hlt : s < 2
      · simp only [hlt, ↓reduceIte, reduceCtorEq, false_iff]
        rintro ⟨hlo, _⟩
        have hb0 : b 0 ≤ b j := hb_mono.monotone (Nat.zero_le j)
        have hb0_eq : b 0 = fst 2 := by simpa using hb_even 0
        rw [hb0_eq] at hb0
        have := (hstage_iff 2 n).mpr (hb0.trans hlo)
        omega
      · simp only [hlt, ↓reduceIte, Option.some.injEq]
        constructor
        · rintro rfl
          by_cases h0 : (s - 2) % 4 = 0
          · simp only [h0, ↓reduceIte, add_zero]
            rw [hb_even, hb_odd, show 4 * ((s - 2) / 4) + 2 = s by omega,
              show 4 * ((s - 2) / 4) + 3 = s + 1 by omega]
            exact hsn
          · simp only [h0, ↓reduceIte]
            rw [hb_odd, show 2 * ((s - 2) / 4) + 1 + 1 = 2 * ((s - 2) / 4 + 1) by omega, hb_even]
            refine ⟨(hfst_strictMono.monotone (by omega)).trans hsn.1,
              hsn.2.trans_le (hfst_strictMono.monotone (by omega))⟩
        · rintro ⟨hlo, hhi⟩
          rcases Nat.even_or_odd j with ⟨i, rfl⟩ | ⟨i, rfl⟩
          · rw [← two_mul] at hlo hhi ⊢
            rw [hb_even] at hlo; rw [hb_odd] at hhi
            have h1 : 4 * i + 2 ≤ s := (hstage_iff (4 * i + 2) n).mpr hlo
            have h2 : s < 4 * i + 3 := by
              by_contra hge; push Not at hge
              have := (hstage_iff (4 * i + 3) n).mp hge
              omega
            have hs_eq : s = 4 * i + 2 := by omega
            simp [hs_eq]
          · rw [hb_odd] at hlo
            rw [show 2 * i + 1 + 1 = 2 * (i + 1) by omega, hb_even] at hhi
            have h1 : 4 * i + 3 ≤ s := (hstage_iff (4 * i + 3) n).mpr hlo
            have h2 : s < 4 * (i + 1) + 2 := by
              by_contra hge; push Not at hge
              have := (hstage_iff (4 * (i + 1) + 2) n).mp hge
              omega
            have hdiv : (s - 2) / 4 = i := by omega
            have hmod : (s - 2) % 4 ≠ 0 := by omega
            simp [hdiv, hmod]
  -- Witness soundness at even phases (4*i -> 4*i+1 and 4*i+2 -> 4*i+3)
  have hwit_sep : ∀ s, (s % 4 = 0 ∨ s % 4 = 2) →
      ∃ w : List Bool, FourPhaseDiag.diagStage K dQPS dNP w.length = s ∧
        ¬(w ∈ QPS0 ↔ w ∈ F (s / 4)) := by
    intro s hph
    have hpos : 0 < fst (s + 1) :=
      (Nat.zero_le (fst 0)).trans_lt (hfst_strictMono (Nat.zero_lt_succ s))
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
    change fst (s + 1) = n + 1 at hn
    have hprev_lt : FourPhaseDiag.diagStage K dQPS dNP n < s + 1 :=
      hfst_min (s + 1) n (by omega)
    have heq1 : FourPhaseDiag.diagStage K dQPS dNP (n + 1) = s + 1 := by
      rw [← hn]; exact hfst_eq (s + 1)
    have hge_s : FourPhaseDiag.diagStage K dQPS dNP n = s := by
      have hle := FourPhaseDiag.diagStage_succ_le K dQPS dNP n
      rw [heq1] at hle
      omega
    have hstep := FourPhaseDiag.diagStage_succ K dQPS dNP n
    rw [heq1, hge_s] at hstep
    simp only [hph, ↓reduceIte] at hstep
    split_ifs at hstep with hwit
    · obtain ⟨j, hj, hcond⟩ := List.any_eq_true.mp hwit
      rw [FourPhaseDiag.length_diagTable, List.mem_range] at hj
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      obtain ⟨hstg, hdis⟩ := hcond
      have hwlen : (Ladner.word j).length < n + 1 :=
        (Ladner.length_word_lt j).trans_le hj
      rw [FourPhaseDiag.getD_diagTable K dQPS dNP hwlen] at hstg
      obtain ⟨c, hc₁, hc₂⟩ := FourPhaseDiag.disagreeOpt_iff.mp hdis
      have h1 := hSpec.soundQ (Ladner.word j) _ c hc₁
      have h2 := hSpec.soundF (s / 4) (Ladner.word j) _ (!c) hc₂
      exact ⟨Ladner.word j, hstg, by cases c <;> simp_all⟩
    · omega
  have haE : langOfSeq a ∈ ExistsR := langOfSeq_mem_ExistsR ha_mono hPa
  have hbE : langOfSeq b ∈ ExistsR := langOfSeq_mem_ExistsR hb_mono hPb
  have haNotNP : langOfSeq a ∉ NP encBits := by
    intro hmem
    rw [hNP_eq] at hmem
    obtain ⟨i, hi⟩ := hmem
    obtain ⟨w, hstg, hsep⟩ := hwit_sep (4 * i) (Or.inl (by omega))
    have hdiv : 4 * i / 4 = i := by omega
    rw [hdiv] at hsep
    have hw_lo : a (2 * i) ≤ w.length := by
      rw [ha_even]; exact (hstage_iff (4 * i) w.length).mp hstg.ge
    have hw_hi : w.length < a (2 * i + 1) := by
      rw [ha_odd]; by_contra hge; push Not at hge
      have := (hstage_iff (4 * i + 1) w.length).mpr hge
      omega
    have hmem_iff : w ∈ langOfSeq a ↔ w ∈ QPS0 := by
      simp only [langOfSeq, Set.mem_ofPred_eq, and_iff_left_iff_imp]
      intro _; exact ⟨i, hw_lo, hw_hi⟩
    have hFeq : w ∈ F i ↔ w ∈ langOfSeq a := by
      dsimp only at hi
      change w ∈ {u | F_NP_fn (i, u) = true} ↔ _
      rw [hi]
    exact hsep (hmem_iff.symm.trans hFeq.symm)
  have hbNotNP : langOfSeq b ∉ NP encBits := by
    intro hmem
    rw [hNP_eq] at hmem
    obtain ⟨i, hi⟩ := hmem
    obtain ⟨w, hstg, hsep⟩ := hwit_sep (4 * i + 2) (Or.inr (by omega))
    have hdiv : (4 * i + 2) / 4 = i := by omega
    rw [hdiv] at hsep
    have hw_lo : b (2 * i) ≤ w.length := by
      rw [hb_even]; exact (hstage_iff (4 * i + 2) w.length).mp hstg.ge
    have hw_hi : w.length < b (2 * i + 1) := by
      rw [hb_odd]; by_contra hge; push Not at hge
      have := (hstage_iff (4 * i + 3) w.length).mpr hge
      omega
    have hmem_iff : w ∈ langOfSeq b ↔ w ∈ QPS0 := by
      simp only [langOfSeq, Set.mem_ofPred_eq, and_iff_left_iff_imp]
      intro _; exact ⟨i, hw_lo, hw_hi⟩
    have hFeq : w ∈ F i ↔ w ∈ langOfSeq b := by
      dsimp only at hi
      change w ∈ {u | F_NP_fn (i, u) = true} ↔ _
      rw [hi]
    exact hsep (hmem_iff.symm.trans hFeq.symm)
  obtain ⟨haNotComp, hbNotComp⟩ :=
    not_ExistsRComplete_of_hasTimeGap hDT hTmono hTexp hTimeGap hPa hPb haE hbE haNotNP hbNotNP
  exact ⟨T, a, b, hDT, hTmono, hTexp, hTimeGap, hExpGap, hPa, hPb,
    haE, haNotNP, haNotComp, hbE, hbNotNP, hbNotComp⟩

end Papers.arxiv_2502_00680
