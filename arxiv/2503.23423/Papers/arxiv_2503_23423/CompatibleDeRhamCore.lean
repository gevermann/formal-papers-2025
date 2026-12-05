module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kazuki Okamura, "Construction of
   graph-directed invariant sets of weak contractions on semi-metric spaces", arXiv:2503.23423,
   https://arxiv.org/abs/2503.23423, DOI: https://doi.org/10.1007/s00010-025-01189-y. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.FixedPoint.ComparisonFunction
public import Mathlib.Topology.UnitInterval

/-!
# Graph-Directed de Rham Functional Equations: Compatible Families and Conjugate Solutions

This module formalizes compatible families on $[0, 1]$, division sets, cylinder-interval
partitions and codings, diameter contraction, well-definedness, and the conjugate solution
$(\varphi_0, \varphi_1)$ of the two-vertex graph-directed de Rham functional equation from
Section 5 of Kazuki Okamura, *Construction of graph-directed invariant sets of weak contractions
on semi-metric spaces* (`arXiv:2503.23423v2`), working on `unitInterval` ($I = [0, 1]$) with
vertex indices `0, 1 : Fin 2` corresponding to $\{1, 2\}$ under standard Lean axioms.

## Main declarations

- `Dynamics.IsCompatibleDeRhamFamily`, `Dynamics.exists_isCompatibleDeRhamFamily`
- `Dynamics.gdDeRhamWordMap`, `Dynamics.gdDeRhamDivSetAt`, `Dynamics.gdDeRhamDivSet`,
  `Dynamics.gdDeRhamDivSetAt_mono`
- `Dynamics.gdDeRhamInterval`, `Dynamics.gdDeRhamIntervalFamily`,
  `Dynamics.gdDeRhamInterval_split`, `Dynamics.xor_mem_gdDeRhamInterval_snoc_of_notMem`,
  `Dynamics.gdDeRhamCodePrefix`, `Dynamics.gdDeRhamCode`,
  `Dynamics.exists_mem_gdDeRhamInterval_prefix`,
  `Dynamics.existsUnique_mem_gdDeRhamInterval_prefix_of_notMem`
- `Dynamics.gdDeRhamMaxLen`, `Dynamics.abs_sub_gdDeRhamWordMap_one_zero_le`,
  `Dynamics.tendsto_gdDeRhamMaxLen`, `Dynamics.dense_gdDeRhamDivSet`
- `Dynamics.gdDeRhamWordMap_eq_of_eq_same_len`, `Dynamics.gdDeRhamWordMap_eq_of_eq`,
  `Dynamics.gdDeRhamSol`, `Dynamics.gdDeRhamSol_gdDeRhamWordMap`,
  `Dynamics.iInter_gdDeRhamInterval_eq_singleton_gdDeRhamSol`
- `Dynamics.monotone_gdDeRhamSol`, `Dynamics.strictMono_gdDeRhamSol`,
  `Dynamics.gdDeRhamOrderIso`, `Dynamics.continuous_gdDeRhamSol`,
  `Dynamics.comp_gdDeRhamSol_eq`, `Dynamics.gdDeRhamSol_four_equations`,
  `Dynamics.eq_gdDeRhamSol_of_comp_eq`

## Source correspondence

- Source file: `gdset-arXiv-v2.tex` (`arXiv:2503.23423v2`)
- `\label{sec:fe}`: Section 5 setup on $[0, 1]$
- `\label{eq:compatibility-def}`: `Dynamics.IsCompatibleDeRhamFamily`,
  `Dynamics.IsCompatibleDeRhamFamily.compatibility_chain`
- `\label{eq:interval-split}`: `Dynamics.gdDeRhamInterval_split`,
  `Dynamics.xor_mem_gdDeRhamInterval_snoc_of_notMem`,
  `Dynamics.exists_mem_gdDeRhamInterval_prefix`,
  `Dynamics.existsUnique_mem_gdDeRhamInterval_prefix_of_notMem`
- `\label{eq:interval-shrink}`: `Dynamics.gdDeRhamMaxLen`,
  `Dynamics.abs_sub_gdDeRhamWordMap_one_zero_le`, `Dynamics.tendsto_gdDeRhamMaxLen`,
  `Dynamics.dense_gdDeRhamDivSet`
- `\label{eq:assumption-well-defined}`, `\label{eq:conclusion-well-defined}`:
  `Dynamics.gdDeRhamWordMap_eq_of_eq_same_len`, `Dynamics.gdDeRhamWordMap_eq_of_eq`
- `\label{prop:basic-sol-gd-dR}`: `Dynamics.monotone_gdDeRhamSol`,
  `Dynamics.strictMono_gdDeRhamSol`, `Dynamics.continuous_gdDeRhamSol`,
  `Dynamics.comp_gdDeRhamSol_eq`
- `\label{eq:gd-dR-fe-def}`: `Dynamics.comp_gdDeRhamSol_eq`, `Dynamics.gdDeRhamSol_map_apply`,
  `Dynamics.eq_gdDeRhamSol_of_comp_eq`
- `\label{eq:gd-dR-fe-def-alt}`: `Dynamics.gdDeRhamSol_four_equations`,
  `Dynamics.forall_comp_eq_iff_four_equations`
-/

@[expose] public section

namespace Papers.arxiv_2503_23423

namespace Dynamics

open Set Filter
open scoped Topology

/-! ### Compatible families on the unit interval -/

section CompatibleFamily

variable {φ : ℝ → ℝ} {h : Fin 2 → Fin 2 → unitInterval → unitInterval}

/-- A doubly-indexed family $h : \mathrm{Fin}\,2 \to \mathrm{Fin}\,2 \to I \to I$ on $I = [0, 1]$
is a *compatible family* with comparison function $\varphi$ if each $h_{i, j}$ is strictly
increasing and a Matkowski $\varphi$-contraction under the Euclidean metric on $I$, and
$h_{i, 0}(0) = 0$, $h_{i, 0}(1) = h_{i, 1}(0)$, and $h_{i, 1}(1) = 1$ hold for every
$i \in \mathrm{Fin}\,2$. Together with strict monotonicity, these yield
$0 = h_{i, 0}(0) < h_{i, 0}(1) = h_{i, 1}(0) < h_{i, 1}(1) = 1$. -/
def IsCompatibleDeRhamFamily (φ : ℝ → ℝ)
    (h : Fin 2 → Fin 2 → unitInterval → unitInterval) : Prop :=
  (∀ i j, StrictMono (h i j)) ∧ (∀ i j, IsPhiContraction φ (h i j)) ∧
    ∀ i, h i 0 0 = 0 ∧ h i 0 1 = h i 1 0 ∧ h i 1 1 = 1

lemma isCompatibleDeRhamFamily_def (φ : ℝ → ℝ)
    (h : Fin 2 → Fin 2 → unitInterval → unitInterval) :
    IsCompatibleDeRhamFamily φ h =
      ((∀ i j, StrictMono (h i j)) ∧ (∀ i j, IsPhiContraction φ (h i j)) ∧
        ∀ i, h i 0 0 = 0 ∧ h i 0 1 = h i 1 0 ∧ h i 1 1 = 1) := rfl

@[grind =]
lemma isCompatibleDeRhamFamily_iff :
    IsCompatibleDeRhamFamily φ h ↔
      (∀ i j, StrictMono (h i j)) ∧ (∀ i j, IsPhiContraction φ (h i j)) ∧
        ∀ i, h i 0 0 = 0 ∧ h i 0 1 = h i 1 0 ∧ h i 1 1 = 1 := Iff.rfl

/-- Each component map $h_{i, j}$ of a compatible family is strictly increasing. -/
lemma IsCompatibleDeRhamFamily.strictMono (hf : IsCompatibleDeRhamFamily φ h) (i j : Fin 2) :
    StrictMono (h i j) := hf.1 i j

/-- Each component map $h_{i, j}$ of a compatible family is monotone. -/
lemma IsCompatibleDeRhamFamily.monotone (hf : IsCompatibleDeRhamFamily φ h) (i j : Fin 2) :
    Monotone (h i j) := (hf.strictMono i j).monotone

/-- Each component map $h_{i, j}$ of a compatible family is injective. -/
lemma IsCompatibleDeRhamFamily.injective (hf : IsCompatibleDeRhamFamily φ h) (i j : Fin 2) :
    Function.Injective (h i j) := (hf.strictMono i j).injective

/-- Each component map $h_{i, j}$ of a compatible family is a Matkowski $\varphi$-contraction. -/
lemma IsCompatibleDeRhamFamily.isPhiContraction (hf : IsCompatibleDeRhamFamily φ h)
    (i j : Fin 2) : IsPhiContraction φ (h i j) := hf.2.1 i j

/-- The control function $\varphi$ of a compatible family is a Matkowski–Rus comparison
function. -/
lemma IsCompatibleDeRhamFamily.isComparisonFunction (hf : IsCompatibleDeRhamFamily φ h) :
    IsComparisonFunction φ := (hf.isPhiContraction 0 0).isComparisonFunction

/-- Each component map $h_{i, j}$ of a compatible family is continuous on $I$. -/
lemma IsCompatibleDeRhamFamily.continuous (hf : IsCompatibleDeRhamFamily φ h) (i j : Fin 2) :
    Continuous (h i j) := (hf.isPhiContraction i j).continuous

/-- Left-endpoint identity $h_{i, 0}(0) = 0$ for a compatible family. -/
lemma IsCompatibleDeRhamFamily.map_zero_zero (hf : IsCompatibleDeRhamFamily φ h) (i : Fin 2) :
    h i 0 0 = 0 := (hf.2.2 i).1

/-- Interior gluing identity $h_{i, 0}(1) = h_{i, 1}(0)$ for a compatible family. -/
lemma IsCompatibleDeRhamFamily.map_zero_one_eq_map_one_zero (hf : IsCompatibleDeRhamFamily φ h)
    (i : Fin 2) : h i 0 1 = h i 1 0 := (hf.2.2 i).2.1

/-- Right-endpoint identity $h_{i, 1}(1) = 1$ for a compatible family. -/
lemma IsCompatibleDeRhamFamily.map_one_one (hf : IsCompatibleDeRhamFamily φ h) (i : Fin 2) :
    h i 1 1 = 1 := (hf.2.2 i).2.2

/-- Complete compatibility chain
$0 = h_{i, 0}(0) < h_{i, 0}(1) = h_{i, 1}(0) < h_{i, 1}(1) = 1$ for every $i \in \mathrm{Fin}\,2$.
-/
theorem IsCompatibleDeRhamFamily.compatibility_chain (hf : IsCompatibleDeRhamFamily φ h)
    (i : Fin 2) :
    0 = h i 0 0 ∧ h i 0 0 < h i 0 1 ∧ h i 0 1 = h i 1 0 ∧ h i 1 0 < h i 1 1 ∧ h i 1 1 = 1 :=
  ⟨(hf.map_zero_zero i).symm, hf.strictMono i 0 zero_lt_one,
    hf.map_zero_one_eq_map_one_zero i, hf.strictMono i 1 zero_lt_one, hf.map_one_one i⟩

private noncomputable def dyadicWitnessFamily : Fin 2 → Fin 2 → unitInterval → unitInterval :=
  fun _ j x ↦
    if j = 0 then ⟨(x : ℝ) / 2, ⟨by linarith [x.2.1], by linarith [x.2.2]⟩⟩
    else ⟨((x : ℝ) + 1) / 2, ⟨by linarith [x.2.1], by linarith [x.2.2]⟩⟩

/-- Concrete dyadic inhabitation check confirming that `IsCompatibleDeRhamFamily` is satisfied on
`unitInterval` by $h_{i, 0}(x) = x / 2$ and $h_{i, 1}(x) = (x + 1) / 2$ with $\varphi(t) = t / 2$.
-/
theorem exists_isCompatibleDeRhamFamily :
    ∃ (φ : ℝ → ℝ) (h : Fin 2 → Fin 2 → unitInterval → unitInterval),
      IsCompatibleDeRhamFamily φ h := by
  refine ⟨fun t ↦ (1 / 2 : ℝ) * t, dyadicWitnessFamily, ?_, ?_, ?_⟩
  · intro i j x y hxy
    rw [← Subtype.coe_lt_coe] at hxy ⊢
    dsimp [dyadicWitnessFamily]; split_ifs <;> linarith
  · intro i j
    rw [isPhiContraction_iff]
    refine ⟨isComparisonFunction_const_mul (by norm_num) (by norm_num), fun x y ↦ ?_⟩
    simp only [Subtype.dist_eq, Real.dist_eq, dyadicWitnessFamily]
    split_ifs <;> · refine abs_le.mpr ⟨?_, ?_⟩ <;>
      linarith [le_abs_self ((x : ℝ) - y), neg_le_abs ((x : ℝ) - y)]
  · intro i
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    refine ⟨Subtype.ext ?_, Subtype.ext ?_, Subtype.ext ?_⟩ <;> simp [dyadicWitnessFamily, h10]

end CompatibleFamily

/-! ### Word compositions, division sets, and cylinder intervals -/

section WordAndIntervals

/-- Iterated composition $h_{i, w_0} \circ h_{w_0, w_1} \circ \dots \circ h_{w_{n-2}, w_{n-1}}$
along a finite word $w : \mathrm{Fin}\,n \to \mathrm{Fin}\,2$ starting from vertex $i \in
\mathrm{Fin}\,2$ (equal to $\mathrm{id}$ for the empty word $n = 0$). -/
def gdDeRhamWordMap (h : Fin 2 → Fin 2 → unitInterval → unitInterval) (i : Fin 2) :
    ∀ {n : ℕ}, (Fin n → Fin 2) → unitInterval → unitInterval
  | 0, _ => id
  | _ + 1, w => h i (w 0) ∘ gdDeRhamWordMap h (w 0) (Fin.tail w)

@[simp, grind =]
lemma gdDeRhamWordMap_zero (h : Fin 2 → Fin 2 → unitInterval → unitInterval) (i : Fin 2)
    (w : Fin 0 → Fin 2) : gdDeRhamWordMap h i w = id := rfl

lemma gdDeRhamWordMap_succ (h : Fin 2 → Fin 2 → unitInterval → unitInterval) (i : Fin 2)
    {n : ℕ} (w : Fin (n + 1) → Fin 2) :
    gdDeRhamWordMap h i w = h i (w 0) ∘ gdDeRhamWordMap h (w 0) (Fin.tail w) := rfl

@[simp, grind =]
lemma gdDeRhamWordMap_succ_apply (h : Fin 2 → Fin 2 → unitInterval → unitInterval) (i : Fin 2)
    {n : ℕ} (w : Fin (n + 1) → Fin 2) (x : unitInterval) :
    gdDeRhamWordMap h i w x = h i (w 0) (gdDeRhamWordMap h (w 0) (Fin.tail w) x) := rfl

lemma gdDeRhamWordMap_cons_apply (h : Fin 2 → Fin 2 → unitInterval → unitInterval)
    (i j : Fin 2) {n : ℕ} (w : Fin n → Fin 2) (x : unitInterval) :
    gdDeRhamWordMap h i (Fin.cons j w) x = h i j (gdDeRhamWordMap h j w x) := by simp

private lemma tail_snoc_eq {α : Type*} {n : ℕ} (w : Fin (n + 1) → α) (a : α) :
    Fin.tail (@Fin.snoc (n + 1) (fun _ ↦ α) w a) = @Fin.snoc n (fun _ ↦ α) (Fin.tail w) a := by
  funext k; refine Fin.lastCases ?_ (fun r ↦ ?_) k
  · exact (@Fin.snoc_last (n + 1) (fun _ ↦ α) a w).trans
      (@Fin.snoc_last n (fun _ ↦ α) a (Fin.tail w)).symm
  · dsimp only [Fin.tail]; rw [Fin.succ_castSucc]
    exact (@Fin.snoc_castSucc (n + 1) (fun _ ↦ α) a w r.succ).trans
      (@Fin.snoc_castSucc n (fun _ ↦ α) a (Fin.tail w) r).symm

/-- Right-extension formula for `gdDeRhamWordMap` along `Fin.snoc w j`: appending $j$ composes on
the right with $h_{v, j}$, where $v$ is the terminal vertex of $(i, w_0, \dots, w_{n-1})$. -/
theorem gdDeRhamWordMap_snoc (h : Fin 2 → Fin 2 → unitInterval → unitInterval) (i : Fin 2)
    {n : ℕ} (w : Fin n → Fin 2) (j : Fin 2) :
    gdDeRhamWordMap h i (Fin.snoc w j) =
      gdDeRhamWordMap h i w ∘ h ((Fin.cons i w : Fin (n + 1) → Fin 2) (Fin.last n)) j := by
  induction n generalizing i with
  | zero =>
    funext x
    have hsnoc : @Fin.snoc 0 (fun _ ↦ Fin 2) w j (Fin.last 0) = j :=
      @Fin.snoc_last 0 (fun _ ↦ Fin 2) j w
    have h0 : (0 : Fin 1) = Fin.last 0 := rfl
    have hcons : (Fin.cons i w : Fin 1 → Fin 2) (Fin.last 0) = i :=
      @Fin.cons_zero 0 (fun _ ↦ Fin 2) i w
    rw [Function.comp_apply, gdDeRhamWordMap_succ_apply, gdDeRhamWordMap_zero, id_eq,
      gdDeRhamWordMap_zero, id_eq, hcons, h0, hsnoc]
  | succ m ih =>
    have h0 : @Fin.snoc (m + 1) (fun _ ↦ Fin 2) w j 0 = w 0 :=
      @Fin.snoc_castSucc (m + 1) (fun _ ↦ Fin 2) j w 0
    have hlast : (Fin.cons (w 0) (Fin.tail w) : Fin (m + 1) → Fin 2) (Fin.last m) =
        w (Fin.last m) := by rw [Fin.cons_self_tail]
    have hcons : (Fin.cons i w : Fin (m + 2) → Fin 2) (Fin.last (m + 1)) = w (Fin.last m) := by
      rw [← Fin.succ_last m, Fin.cons_succ]
    rw [gdDeRhamWordMap_succ h i (Fin.snoc w j), gdDeRhamWordMap_succ h i w, h0, tail_snoc_eq,
      ih (w 0) (Fin.tail w), hlast, hcons, Function.comp_assoc]

lemma gdDeRhamWordMap_snoc_apply (h : Fin 2 → Fin 2 → unitInterval → unitInterval) (i : Fin 2)
    {n : ℕ} (w : Fin n → Fin 2) (j : Fin 2) (x : unitInterval) :
    gdDeRhamWordMap h i (Fin.snoc w j) x =
      gdDeRhamWordMap h i w (h ((Fin.cons i w : Fin (n + 1) → Fin 2) (Fin.last n)) j x) :=
  congrFun (gdDeRhamWordMap_snoc h i w j) x

/-- Level-$n$ division set $D^h_{i, n} := \{\mathrm{gdDeRhamWordMap}\;h\;i\;w\;b \mid
w : \mathrm{Fin}\,n \to \mathrm{Fin}\,2,\; b \in \{0, 1\}\}$ on $I$. -/
def gdDeRhamDivSetAt (h : Fin 2 → Fin 2 → unitInterval → unitInterval) (i : Fin 2)
    (n : ℕ) : Set unitInterval :=
  {x | ∃ (w : Fin n → Fin 2) (b : unitInterval),
    b ∈ ({0, 1} : Set unitInterval) ∧ gdDeRhamWordMap h i w b = x}

lemma gdDeRhamDivSetAt_def (h : Fin 2 → Fin 2 → unitInterval → unitInterval) (i : Fin 2)
    (n : ℕ) : gdDeRhamDivSetAt h i n =
      {x | ∃ (w : Fin n → Fin 2) (b : unitInterval),
        b ∈ ({0, 1} : Set unitInterval) ∧ gdDeRhamWordMap h i w b = x} := rfl

@[simp, grind =]
lemma mem_gdDeRhamDivSetAt_iff {h : Fin 2 → Fin 2 → unitInterval → unitInterval} {i : Fin 2}
    {n : ℕ} {x : unitInterval} :
    x ∈ gdDeRhamDivSetAt h i n ↔ ∃ (w : Fin n → Fin 2) (b : unitInterval),
      b ∈ ({0, 1} : Set unitInterval) ∧ gdDeRhamWordMap h i w b = x := Iff.rfl

/-- Full division set $D^h_i := \bigcup_{n \ge 1} D^h_{i, n}$ on $I$. -/
def gdDeRhamDivSet (h : Fin 2 → Fin 2 → unitInterval → unitInterval) (i : Fin 2) :
    Set unitInterval :=
  ⋃ n : ℕ, gdDeRhamDivSetAt h i (n + 1)

lemma gdDeRhamDivSet_def (h : Fin 2 → Fin 2 → unitInterval → unitInterval) (i : Fin 2) :
    gdDeRhamDivSet h i = ⋃ n : ℕ, gdDeRhamDivSetAt h i (n + 1) := rfl

@[simp, grind =]
lemma mem_gdDeRhamDivSet_iff {h : Fin 2 → Fin 2 → unitInterval → unitInterval} {i : Fin 2}
    {x : unitInterval} :
    x ∈ gdDeRhamDivSet h i ↔ ∃ n : ℕ, x ∈ gdDeRhamDivSetAt h i (n + 1) := mem_iUnion

/-- Every boundary word image of length $n \ge 1$ belongs to $D^h_i$. -/
lemma gdDeRhamWordMap_mem_gdDeRhamDivSet (h : Fin 2 → Fin 2 → unitInterval → unitInterval)
    (i : Fin 2) {n : ℕ} (hn : 1 ≤ n) (w : Fin n → Fin 2) {b : unitInterval}
    (hb : b ∈ ({0, 1} : Set unitInterval)) :
    gdDeRhamWordMap h i w b ∈ gdDeRhamDivSet h i := by
  refine mem_gdDeRhamDivSet_iff.mpr ⟨n - 1, ?_⟩
  rw [Nat.sub_add_cancel hn]; exact ⟨w, b, hb, rfl⟩

/-- Cylinder interval $I^h_i(w) := [\mathrm{gdDeRhamWordMap}\;h\;i\;w\;0,
\mathrm{gdDeRhamWordMap}\;h\;i\;w\;1]$ on $I$. -/
def gdDeRhamInterval (h : Fin 2 → Fin 2 → unitInterval → unitInterval) (i : Fin 2) {n : ℕ}
    (w : Fin n → Fin 2) : Set unitInterval :=
  Icc (gdDeRhamWordMap h i w 0) (gdDeRhamWordMap h i w 1)

lemma gdDeRhamInterval_def (h : Fin 2 → Fin 2 → unitInterval → unitInterval) (i : Fin 2)
    {n : ℕ} (w : Fin n → Fin 2) :
    gdDeRhamInterval h i w = Icc (gdDeRhamWordMap h i w 0) (gdDeRhamWordMap h i w 1) := rfl

@[simp, grind =]
lemma mem_gdDeRhamInterval_iff {h : Fin 2 → Fin 2 → unitInterval → unitInterval} {i : Fin 2}
    {n : ℕ} {w : Fin n → Fin 2} {x : unitInterval} :
    x ∈ gdDeRhamInterval h i w ↔
      gdDeRhamWordMap h i w 0 ≤ x ∧ x ≤ gdDeRhamWordMap h i w 1 := Iff.rfl

/-- Family $\mathcal{I}^h_{i, n} := \{I^h_i(w) \mid w : \mathrm{Fin}\,n \to \mathrm{Fin}\,2\}$ of
level-$n$ cylinder intervals on $I$. -/
def gdDeRhamIntervalFamily (h : Fin 2 → Fin 2 → unitInterval → unitInterval) (i : Fin 2)
    (n : ℕ) : Set (Set unitInterval) :=
  range (gdDeRhamInterval h i (n := n))

lemma gdDeRhamIntervalFamily_def (h : Fin 2 → Fin 2 → unitInterval → unitInterval) (i : Fin 2)
    (n : ℕ) : gdDeRhamIntervalFamily h i n = range (gdDeRhamInterval h i (n := n)) := rfl

@[simp, grind =]
lemma mem_gdDeRhamIntervalFamily_iff {h : Fin 2 → Fin 2 → unitInterval → unitInterval}
    {i : Fin 2} {n : ℕ} {s : Set unitInterval} :
    s ∈ gdDeRhamIntervalFamily h i n ↔ ∃ w : Fin n → Fin 2, gdDeRhamInterval h i w = s := Iff.rfl

/-- Canonical left-biased level-$n$ cylinder-coding word of $x \in I$ starting at vertex
$i \in \mathrm{Fin}\,2$. -/
noncomputable def gdDeRhamCodePrefix
    (h : Fin 2 → Fin 2 → unitInterval → unitInterval) (i : Fin 2) (x : unitInterval) :
    ∀ n : ℕ, Fin n → Fin 2
  | 0 => Fin.elim0
  | n + 1 => by
    classical
    let w := gdDeRhamCodePrefix h i x n
    exact if x ∈ gdDeRhamInterval h i (Fin.snoc w 0) then Fin.snoc w 0 else Fin.snoc w 1

/-- Canonical left-biased infinite cylinder-coding sequence $\omega : \mathbb{N} \to
\mathrm{Fin}\,2$ of $x \in I$ starting at vertex $i \in \mathrm{Fin}\,2$. -/
noncomputable def gdDeRhamCode
    (h : Fin 2 → Fin 2 → unitInterval → unitInterval) (i : Fin 2) (x : unitInterval)
    (n : ℕ) : Fin 2 :=
  gdDeRhamCodePrefix h i x (n + 1) (Fin.last n)

/-- Maximum length $\Delta^h_{i, n} := \max_{w : \mathrm{Fin}\,n \to \mathrm{Fin}\,2}
|I^h_i(w)|$ of level-$n$ cylinder intervals on $I$. -/
noncomputable def gdDeRhamMaxLen (h : Fin 2 → Fin 2 → unitInterval → unitInterval) (i : Fin 2)
    (n : ℕ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun w : Fin n → Fin 2 ↦
    |(gdDeRhamWordMap h i w 1 : ℝ) - gdDeRhamWordMap h i w 0|

lemma gdDeRhamMaxLen_def (h : Fin 2 → Fin 2 → unitInterval → unitInterval) (i : Fin 2) (n : ℕ) :
    gdDeRhamMaxLen h i n = Finset.univ.sup' Finset.univ_nonempty fun w : Fin n → Fin 2 ↦
      |(gdDeRhamWordMap h i w 1 : ℝ) - gdDeRhamWordMap h i w 0| := rfl

lemma abs_sub_le_gdDeRhamMaxLen (h : Fin 2 → Fin 2 → unitInterval → unitInterval) (i : Fin 2)
    {n : ℕ} (w : Fin n → Fin 2) :
    |(gdDeRhamWordMap h i w 1 : ℝ) - gdDeRhamWordMap h i w 0| ≤ gdDeRhamMaxLen h i n :=
  Finset.le_sup' (f := fun u : Fin n → Fin 2 ↦
    |(gdDeRhamWordMap h i u 1 : ℝ) - gdDeRhamWordMap h i u 0|) (Finset.mem_univ w)

@[simp, grind =]
lemma gdDeRhamMaxLen_le_iff {h : Fin 2 → Fin 2 → unitInterval → unitInterval} {i : Fin 2}
    {n : ℕ} {c : ℝ} : gdDeRhamMaxLen h i n ≤ c ↔
      ∀ w : Fin n → Fin 2, |(gdDeRhamWordMap h i w 1 : ℝ) - gdDeRhamWordMap h i w 0| ≤ c := by
  simp [gdDeRhamMaxLen]

lemma gdDeRhamMaxLen_nonneg (h : Fin 2 → Fin 2 → unitInterval → unitInterval) (i : Fin 2)
    (n : ℕ) : 0 ≤ gdDeRhamMaxLen h i n :=
  le_trans (abs_nonneg _) (abs_sub_le_gdDeRhamMaxLen h i fun _ ↦ 0)

lemma dist_le_gdDeRhamMaxLen_of_mem_gdDeRhamInterval
    {h : Fin 2 → Fin 2 → unitInterval → unitInterval} {i : Fin 2} {n : ℕ} {w : Fin n → Fin 2}
    {x y : unitInterval} (hx : x ∈ gdDeRhamInterval h i w) (hy : y ∈ gdDeRhamInterval h i w) :
    dist x y ≤ gdDeRhamMaxLen h i n := by
  have hx0 : (gdDeRhamWordMap h i w 0 : ℝ) ≤ x := hx.1
  have hx1 : (x : ℝ) ≤ gdDeRhamWordMap h i w 1 := hx.2
  have hy0 : (gdDeRhamWordMap h i w 0 : ℝ) ≤ y := hy.1
  have hy1 : (y : ℝ) ≤ gdDeRhamWordMap h i w 1 := hy.2
  have habs : |(x : ℝ) - y| ≤ |(gdDeRhamWordMap h i w 1 : ℝ) - gdDeRhamWordMap h i w 0| :=
    le_trans (abs_le.mpr ⟨by linarith, by linarith⟩) (le_abs_self _)
  simpa only [Subtype.dist_eq, Real.dist_eq] using le_trans habs (abs_sub_le_gdDeRhamMaxLen h i w)

section CompatibleIntervalProperties

variable {φ : ℝ → ℝ} {h : Fin 2 → Fin 2 → unitInterval → unitInterval}

/-- For a compatible family $h$, every word composition `gdDeRhamWordMap h i w` is strictly
increasing on $I$. -/
theorem strictMono_gdDeRhamWordMap (hf : IsCompatibleDeRhamFamily φ h) (i : Fin 2) {n : ℕ}
    (w : Fin n → Fin 2) : StrictMono (gdDeRhamWordMap h i w) := by
  induction n generalizing i with
  | zero => exact strictMono_id
  | succ m ih => exact (hf.strictMono i (w 0)).comp (ih (w 0) (Fin.tail w))

/-- For a compatible family $h$, every word composition `gdDeRhamWordMap h i w` is monotone. -/
lemma monotone_gdDeRhamWordMap (hf : IsCompatibleDeRhamFamily φ h) (i : Fin 2) {n : ℕ}
    (w : Fin n → Fin 2) : Monotone (gdDeRhamWordMap h i w) :=
  (strictMono_gdDeRhamWordMap hf i w).monotone

/-- For a compatible family $h$, every word composition `gdDeRhamWordMap h i w` is continuous. -/
theorem continuous_gdDeRhamWordMap (hf : IsCompatibleDeRhamFamily φ h) (i : Fin 2) {n : ℕ}
    (w : Fin n → Fin 2) : Continuous (gdDeRhamWordMap h i w) := by
  induction n generalizing i with
  | zero => exact continuous_id
  | succ m ih => exact (hf.continuous i (w 0)).comp (ih (w 0) (Fin.tail w))

/-- Ordering of cylinder endpoints `gdDeRhamWordMap h i w 0 ≤ gdDeRhamWordMap h i w 1` for a
compatible family $h$. -/
lemma gdDeRhamWordMap_zero_le_one (hf : IsCompatibleDeRhamFamily φ h) (i : Fin 2) {n : ℕ}
    (w : Fin n → Fin 2) : gdDeRhamWordMap h i w 0 ≤ gdDeRhamWordMap h i w 1 :=
  (strictMono_gdDeRhamWordMap hf i w zero_lt_one).le

/-- Iterated $\varphi$-contraction estimate along a word of length $n$:
$d(\mathrm{gdDeRhamWordMap}\;h\;i\;w\;x, \mathrm{gdDeRhamWordMap}\;h\;i\;w\;y) \le
\varphi^{[n]}(d(x, y))$. -/
theorem dist_gdDeRhamWordMap_le (hf : IsCompatibleDeRhamFamily φ h) (i : Fin 2) {n : ℕ}
    (w : Fin n → Fin 2) (x y : unitInterval) :
    dist (gdDeRhamWordMap h i w x) (gdDeRhamWordMap h i w y) ≤ (φ^[n]) (dist x y) := by
  induction n generalizing i with
  | zero => simp
  | succ m ih =>
    simp only [gdDeRhamWordMap_succ_apply, Function.iterate_succ_apply']
    exact le_trans ((hf.isPhiContraction i (w 0)).dist_le _ _)
      (hf.isComparisonFunction.monotoneOn dist_nonneg
        (hf.isComparisonFunction.iterate_nonneg m dist_nonneg) (ih (w 0) (Fin.tail w)))

/-- Cylinder-endpoint distance bound
$|\mathrm{gdDeRhamWordMap}\;h\;i\;w\;1 - \mathrm{gdDeRhamWordMap}\;h\;i\;w\;0| \le
\varphi^{[n]}(1)$ for a compatible family $h$ with comparison function $\varphi$. -/
theorem abs_sub_gdDeRhamWordMap_one_zero_le (hf : IsCompatibleDeRhamFamily φ h) (i : Fin 2)
    {n : ℕ} (w : Fin n → Fin 2) :
    |(gdDeRhamWordMap h i w 1 : ℝ) - gdDeRhamWordMap h i w 0| ≤ (φ^[n]) 1 := by
  have hd := dist_gdDeRhamWordMap_le hf i w 1 0
  have hdist10 : dist (1 : unitInterval) (0 : unitInterval) = 1 := by
    simp [Subtype.dist_eq, Real.dist_eq]
  rwa [hdist10, Subtype.dist_eq, Real.dist_eq] at hd

/-- Characterization of when a word composition takes the value $0$:
$\mathrm{gdDeRhamWordMap}\;h\;i\;w\;x = 0$ if and only if every letter of $w$ is $0$ and $x = 0$.
-/
theorem gdDeRhamWordMap_eq_zero_iff (hf : IsCompatibleDeRhamFamily φ h) (i : Fin 2) {n : ℕ}
    (w : Fin n → Fin 2) (x : unitInterval) :
    gdDeRhamWordMap h i w x = 0 ↔ (∀ k, w k = 0) ∧ x = 0 := by
  induction n generalizing i with
  | zero => simp
  | succ m ih =>
    rw [gdDeRhamWordMap_succ_apply]
    rcases Fin.exists_fin_two.mp ⟨w 0, rfl⟩ with hw0 | hw0
    · rw [hw0]
      have hinj : ∀ y, h i 0 y = 0 ↔ y = 0 := fun y ↦
        ⟨fun hy ↦ hf.injective i 0 (hy.trans (hf.map_zero_zero i).symm),
          fun hy ↦ hy ▸ hf.map_zero_zero i⟩
      rw [hinj, ih 0 (Fin.tail w)]
      exact ⟨fun ⟨ht, hx⟩ ↦ ⟨fun k ↦ Fin.cases hw0 ht k, hx⟩,
        fun ⟨ha, hx⟩ ↦ ⟨fun k ↦ ha k.succ, hx⟩⟩
    · rw [hw0]
      have hpos : (0 : unitInterval) < h i 1 (gdDeRhamWordMap h 1 (Fin.tail w) x) :=
        lt_of_lt_of_le
          (by simpa [hf.map_zero_zero i, hf.map_zero_one_eq_map_one_zero i] using
            hf.strictMono i 0 zero_lt_one)
          (hf.monotone i 1 unitInterval.nonneg')
      exact ⟨fun heq ↦ absurd heq hpos.ne',
        fun ⟨ha, _⟩ ↦ absurd ((ha 0).symm.trans hw0) (by decide)⟩

/-- Characterization of when a word composition takes the value $1$:
$\mathrm{gdDeRhamWordMap}\;h\;i\;w\;x = 1$ if and only if every letter of $w$ is $1$ and $x = 1$.
-/
theorem gdDeRhamWordMap_eq_one_iff (hf : IsCompatibleDeRhamFamily φ h) (i : Fin 2) {n : ℕ}
    (w : Fin n → Fin 2) (x : unitInterval) :
    gdDeRhamWordMap h i w x = 1 ↔ (∀ k, w k = 1) ∧ x = 1 := by
  induction n generalizing i with
  | zero => simp
  | succ m ih =>
    rw [gdDeRhamWordMap_succ_apply]
    rcases Fin.exists_fin_two.mp ⟨w 0, rfl⟩ with hw0 | hw0
    · rw [hw0]
      have hlt : h i 0 (gdDeRhamWordMap h 0 (Fin.tail w) x) < 1 :=
        lt_of_le_of_lt (hf.monotone i 0 unitInterval.le_one')
          (by simpa [hf.map_one_one i, ← hf.map_zero_one_eq_map_one_zero i] using
            hf.strictMono i 1 zero_lt_one)
      exact ⟨fun heq ↦ absurd heq hlt.ne,
        fun ⟨ha, _⟩ ↦ absurd ((ha 0).symm.trans hw0) (by decide)⟩
    · rw [hw0]
      have hinj : ∀ y, h i 1 y = 1 ↔ y = 1 := fun y ↦
        ⟨fun hy ↦ hf.injective i 1 (hy.trans (hf.map_one_one i).symm),
          fun hy ↦ hy ▸ hf.map_one_one i⟩
      rw [hinj, ih 1 (Fin.tail w)]
      exact ⟨fun ⟨ht, hx⟩ ↦ ⟨fun k ↦ Fin.cases hw0 ht k, hx⟩,
        fun ⟨ha, hx⟩ ↦ ⟨fun k ↦ ha k.succ, hx⟩⟩

private noncomputable def padBit (b : unitInterval) : Fin 2 := if b = 0 then 0 else 1

private lemma gdDeRhamWordMap_snoc_padBit (hf : IsCompatibleDeRhamFamily φ h) (i : Fin 2)
    {n : ℕ} (w : Fin n → Fin 2) {b : unitInterval} (hb : b ∈ ({0, 1} : Set unitInterval)) :
    gdDeRhamWordMap h i (Fin.snoc w (padBit b)) b = gdDeRhamWordMap h i w b := by
  rw [gdDeRhamWordMap_snoc_apply]
  rcases mem_insert_iff.mp hb with rfl | hb1
  · simp [padBit, hf.map_zero_zero]
  · rcases mem_singleton_iff.mp hb1 with rfl
    have h10 : (1 : unitInterval) ≠ 0 := one_ne_zero
    simp [padBit, h10, hf.map_one_one]

private noncomputable def padWord {n : ℕ} (w : Fin n → Fin 2) (b : unitInterval) :
    ∀ k : ℕ, Fin (n + k) → Fin 2
  | 0 => w
  | k + 1 => Fin.snoc (padWord w b k) (padBit b)

private lemma gdDeRhamWordMap_padWord (hf : IsCompatibleDeRhamFamily φ h) (i : Fin 2)
    {n : ℕ} (w : Fin n → Fin 2) {b : unitInterval} (hb : b ∈ ({0, 1} : Set unitInterval))
    (k : ℕ) : gdDeRhamWordMap h i (padWord w b k) b = gdDeRhamWordMap h i w b := by
  induction k with
  | zero => rfl
  | succ r ih => simpa [padWord, ih] using gdDeRhamWordMap_snoc_padBit hf i (padWord w b r) hb

/-- For a compatible family $h$, the sequence of division sets $(D^h_{i, n})_{n \in \mathbb{N}}$
is increasing with respect to $n$. -/
theorem gdDeRhamDivSetAt_mono (hf : IsCompatibleDeRhamFamily φ h) (i : Fin 2) :
    Monotone (gdDeRhamDivSetAt h i) := by
  refine monotone_nat_of_le_succ fun n x hx ↦ ?_
  rcases hx with ⟨w, b, hb, rfl⟩
  exact ⟨Fin.snoc w (padBit b), b, hb, gdDeRhamWordMap_snoc_padBit hf i w hb⟩

/-- Cylinder-interval splitting identity
$I^h_i(w) = I^h_i(\mathrm{Fin.snoc}\;w\;0) \cup I^h_i(\mathrm{Fin.snoc}\;w\;1)$ for a compatible
family $h$. -/
theorem gdDeRhamInterval_split (hf : IsCompatibleDeRhamFamily φ h) (i : Fin 2) {n : ℕ}
    (w : Fin n → Fin 2) : gdDeRhamInterval h i w =
      gdDeRhamInterval h i (Fin.snoc w 0) ∪ gdDeRhamInterval h i (Fin.snoc w 1) := by
  set v := (Fin.cons i w : Fin (n + 1) → Fin 2) (Fin.last n)
  have hl0 : gdDeRhamWordMap h i (Fin.snoc w 0) 0 = gdDeRhamWordMap h i w 0 := by
    rw [gdDeRhamWordMap_snoc_apply, hf.map_zero_zero v]
  have hmid : gdDeRhamWordMap h i (Fin.snoc w 0) 1 = gdDeRhamWordMap h i (Fin.snoc w 1) 0 := by
    rw [gdDeRhamWordMap_snoc_apply, gdDeRhamWordMap_snoc_apply, hf.map_zero_one_eq_map_one_zero v]
  have hr1 : gdDeRhamWordMap h i (Fin.snoc w 1) 1 = gdDeRhamWordMap h i w 1 := by
    rw [gdDeRhamWordMap_snoc_apply, hf.map_one_one v]
  rw [gdDeRhamInterval_def, gdDeRhamInterval_def, gdDeRhamInterval_def, ← hmid, hl0, hr1]
  exact (Icc_union_Icc_eq_Icc
    (hl0 ▸ gdDeRhamWordMap_zero_le_one hf i (Fin.snoc w 0))
    (hr1 ▸ hmid ▸ gdDeRhamWordMap_zero_le_one hf i (Fin.snoc w 1))).symm

/-- Child cylinder intervals `gdDeRhamInterval h i (Fin.snoc w j)` lie inside the parent cylinder
interval `gdDeRhamInterval h i w`. -/
lemma gdDeRhamInterval_snoc_subset (hf : IsCompatibleDeRhamFamily φ h) (i : Fin 2) {n : ℕ}
    (w : Fin n → Fin 2) (j : Fin 2) :
    gdDeRhamInterval h i (Fin.snoc w j) ⊆ gdDeRhamInterval h i w := by
  rw [gdDeRhamInterval_split hf i w]
  rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl
  · exact subset_union_left
  · exact subset_union_right

/-- Stepwise `Xor` cylinder-splitting dichotomy off $D^h_i$: if $x \in I^h_i(w)$ and
$x \notin D^h_i$, then $x$ belongs to exactly one of $I^h_i(\mathrm{Fin.snoc}\;w\;0)$ and
$I^h_i(\mathrm{Fin.snoc}\;w\;1)$. -/
theorem xor_mem_gdDeRhamInterval_snoc_of_notMem (hf : IsCompatibleDeRhamFamily φ h)
    {i : Fin 2} {n : ℕ} {w : Fin n → Fin 2} {x : unitInterval}
    (hx : x ∈ gdDeRhamInterval h i w) (hnot : x ∉ gdDeRhamDivSet h i) :
    Xor (x ∈ gdDeRhamInterval h i (Fin.snoc w 0))
      (x ∈ gdDeRhamInterval h i (Fin.snoc w 1)) := by
  have hnot_both : ¬ (x ∈ gdDeRhamInterval h i (Fin.snoc w 0) ∧
      x ∈ gdDeRhamInterval h i (Fin.snoc w 1)) := by
    rintro ⟨⟨_, hx0⟩, ⟨hx1, _⟩⟩
    have hmid : gdDeRhamWordMap h i (Fin.snoc w 0) 1 = gdDeRhamWordMap h i (Fin.snoc w 1) 0 := by
      rw [gdDeRhamWordMap_snoc_apply, gdDeRhamWordMap_snoc_apply,
        hf.map_zero_one_eq_map_one_zero]
    have heq : x = gdDeRhamWordMap h i (Fin.snoc w 0) 1 := le_antisymm hx0 (hmid.symm ▸ hx1)
    exact hnot (heq ▸ gdDeRhamWordMap_mem_gdDeRhamDivSet h i (Nat.succ_pos n) (Fin.snoc w 0)
      (by simp))
  rw [gdDeRhamInterval_split hf i w] at hx
  exact hx.elim (fun hx0 ↦ Or.inl ⟨hx0, fun hx1 ↦ hnot_both ⟨hx0, hx1⟩⟩)
    (fun hx1 ↦ Or.inr ⟨hx1, fun hx0 ↦ hnot_both ⟨hx0, hx1⟩⟩)

private lemma gdDeRhamCodePrefix_castLE (i : Fin 2) (x : unitInterval) {m n : ℕ} (hmn : m ≤ n)
    (k : Fin m) :
    gdDeRhamCodePrefix h i x n (Fin.castLE hmn k) = gdDeRhamCodePrefix h i x m k := by
  induction n with
  | zero => obtain rfl : m = 0 := Nat.eq_zero_of_le_zero hmn; exact k.elim0
  | succ r ih =>
    rcases Nat.of_le_succ hmn with hle | rfl
    · have hcast : Fin.castLE hmn k = (Fin.castLE hle k).castSucc := rfl
      have hstep : ∀ q : Fin r, gdDeRhamCodePrefix h i x (r + 1) q.castSucc =
          gdDeRhamCodePrefix h i x r q := fun q ↦ by
        classical
        dsimp only [gdDeRhamCodePrefix]
        split_ifs <;> exact @Fin.snoc_castSucc r (fun _ ↦ Fin 2) _ _ q
      rw [hcast, hstep (Fin.castLE hle k), ih hle]
    · rfl

private lemma gdDeRhamCodePrefix_eq_prefix (i : Fin 2) (x : unitInterval) (n : ℕ) :
    gdDeRhamCodePrefix h i x n = fun k : Fin n ↦ gdDeRhamCode h i x k := by
  funext k
  have hk : k = Fin.castLE (Nat.succ_le_of_lt k.isLt) (Fin.last k.val) := by ext; rfl
  conv_lhs => rw [hk]
  exact gdDeRhamCodePrefix_castLE i x (Nat.succ_le_of_lt k.isLt) (Fin.last k.val)

/-- For a compatible family $h$, every point $x \in I$ belongs to every finite prefix cylinder
interval of `gdDeRhamCode h i x`. -/
theorem mem_gdDeRhamInterval_gdDeRhamCode (hf : IsCompatibleDeRhamFamily φ h) (i : Fin 2)
    (x : unitInterval) (n : ℕ) :
    x ∈ gdDeRhamInterval h i (fun k : Fin (n + 1) ↦ gdDeRhamCode h i x k) := by
  rw [← gdDeRhamCodePrefix_eq_prefix]
  suffices hall : ∀ m : ℕ, x ∈ gdDeRhamInterval h i (gdDeRhamCodePrefix h i x m) from hall (n + 1)
  intro m; induction m with
  | zero => exact ⟨unitInterval.nonneg', unitInterval.le_one'⟩
  | succ r ih =>
    classical
    dsimp [gdDeRhamCodePrefix]
    split_ifs with hx0
    · exact hx0
    · rw [gdDeRhamInterval_split hf i (gdDeRhamCodePrefix h i x r)] at ih
      exact ih.resolve_left hx0

private lemma prefix_succ_eq_snoc (ω : ℕ → Fin 2) (n : ℕ) :
    (fun k : Fin (n + 1) ↦ ω k) = Fin.snoc (fun k : Fin n ↦ ω k) (ω n) := by
  funext k; refine Fin.lastCases ?_ (fun r ↦ ?_) k
  · exact (@Fin.snoc_last n (fun _ ↦ Fin 2) (ω n) (fun k : Fin n ↦ ω k)).symm
  · exact (@Fin.snoc_castSucc n (fun _ ↦ Fin 2) (ω n) (fun k : Fin n ↦ ω k) r).symm

/-- Existence of an infinite cylinder-coding sequence: for every compatible family $h$, every
$i \in \mathrm{Fin}\,2$, and every $x \in I$, there exists $\omega : \mathbb{N} \to \mathrm{Fin}\,2$
such that $x \in I^h_i(\omega_0, \dots, \omega_n)$ for all $n \in \mathbb{N}$. -/
theorem exists_mem_gdDeRhamInterval_prefix (hf : IsCompatibleDeRhamFamily φ h) (i : Fin 2)
    (x : unitInterval) :
    ∃ ω : ℕ → Fin 2, ∀ n : ℕ, x ∈ gdDeRhamInterval h i (fun k : Fin (n + 1) ↦ ω k) :=
  ⟨gdDeRhamCode h i x, mem_gdDeRhamInterval_gdDeRhamCode hf i x⟩

/-- Uniqueness of infinite cylinder coding off the division set $D^h_i$: for every compatible
family $h$, every $i \in \mathrm{Fin}\,2$, and every $x \in I \setminus D^h_i$, there exists a
unique $\omega : \mathbb{N} \to \mathrm{Fin}\,2$ such that
$x \in I^h_i(\omega_0, \dots, \omega_n)$ for all $n \in \mathbb{N}$. -/
theorem existsUnique_mem_gdDeRhamInterval_prefix_of_notMem (hf : IsCompatibleDeRhamFamily φ h)
    {i : Fin 2} {x : unitInterval} (hx : x ∉ gdDeRhamDivSet h i) :
    ∃! ω : ℕ → Fin 2, ∀ n : ℕ, x ∈ gdDeRhamInterval h i (fun k : Fin (n + 1) ↦ ω k) := by
  refine ⟨gdDeRhamCode h i x, mem_gdDeRhamInterval_gdDeRhamCode hf i x, fun ω hω ↦ ?_⟩
  set ω₀ := gdDeRhamCode h i x
  have hω₀ := mem_gdDeRhamInterval_gdDeRhamCode hf i x
  have hpref : ∀ n : ℕ, (fun k : Fin n ↦ ω k) = (fun k : Fin n ↦ ω₀ k) := fun n ↦ by
    induction n with
    | zero => funext k; exact k.elim0
    | succ m ih =>
      have hxm : x ∈ gdDeRhamInterval h i (fun k : Fin m ↦ ω₀ k) := by
        cases m with
        | zero => exact ⟨unitInterval.nonneg', unitInterval.le_one'⟩
        | succ r => exact hω₀ r
      have h1 : x ∈ gdDeRhamInterval h i (Fin.snoc (fun k : Fin m ↦ ω₀ k) (ω m)) := by
        simpa only [← ih, ← prefix_succ_eq_snoc] using hω m
      have h2 : x ∈ gdDeRhamInterval h i (Fin.snoc (fun k : Fin m ↦ ω₀ k) (ω₀ m)) := by
        simpa only [← prefix_succ_eq_snoc] using hω₀ m
      have hxor := xor_mem_gdDeRhamInterval_snoc_of_notMem hf hxm hx
      have heq_m : ω m = ω₀ m := by
        rcases Fin.exists_fin_two.mp ⟨ω m, rfl⟩ with ha | ha <;>
          rcases Fin.exists_fin_two.mp ⟨ω₀ m, rfl⟩ with hb | hb
        · exact ha.trans hb.symm
        · rw [ha] at h1; rw [hb] at h2
          exact hxor.elim (fun h0 ↦ False.elim (h0.2 h2)) (fun h1' ↦ False.elim (h1'.2 h1))
        · rw [ha] at h1; rw [hb] at h2
          exact hxor.elim (fun h0 ↦ False.elim (h0.2 h1)) (fun h1' ↦ False.elim (h1'.2 h2))
        · exact ha.trans hb.symm
      rw [prefix_succ_eq_snoc, prefix_succ_eq_snoc, ih, heq_m]
  exact funext fun n ↦ congrFun (hpref (n + 1)) (Fin.last n)

/-- Iterated comparison bound $\Delta^h_{i, n} \le \varphi^{[n]}(1)$ for a compatible family $h$
with comparison function $\varphi$. -/
theorem gdDeRhamMaxLen_le_iterate (hf : IsCompatibleDeRhamFamily φ h) (i : Fin 2) (n : ℕ) :
    gdDeRhamMaxLen h i n ≤ (φ^[n]) 1 :=
  gdDeRhamMaxLen_le_iff.mpr fun w ↦ abs_sub_gdDeRhamWordMap_one_zero_le hf i w

/-- Decay of maximum cylinder length $\lim_{n \to \infty} \Delta^h_{i, n + 1} = 0$ for a
compatible family $h$. -/
theorem tendsto_gdDeRhamMaxLen (hf : IsCompatibleDeRhamFamily φ h) (i : Fin 2) :
    Tendsto (fun n ↦ gdDeRhamMaxLen h i (n + 1)) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    ((tendsto_add_atTop_iff_nat 1).mpr (hf.isComparisonFunction.tendsto_iterate_of_pos zero_lt_one))
    (fun n ↦ gdDeRhamMaxLen_nonneg h i (n + 1)) (fun n ↦ gdDeRhamMaxLen_le_iterate hf i (n + 1))

/-- For a compatible family $h$, the division set $D^h_i$ is dense in `unitInterval`. -/
theorem dense_gdDeRhamDivSet (hf : IsCompatibleDeRhamFamily φ h) (i : Fin 2) :
    Dense (gdDeRhamDivSet h i) := by
  rw [Metric.dense_iff]; intro x ε hε
  obtain ⟨n, hn⟩ := (Metric.tendsto_atTop.mp (tendsto_gdDeRhamMaxLen hf i)) ε hε
  have hlen : gdDeRhamMaxLen h i (n + 1) < ε := by
    simpa [Real.dist_eq, abs_of_nonneg (gdDeRhamMaxLen_nonneg h i (n + 1))] using hn n le_rfl
  let w : Fin (n + 1) → Fin 2 := fun k ↦ gdDeRhamCode h i x k
  refine ⟨gdDeRhamWordMap h i w 0, ?_,
    gdDeRhamWordMap_mem_gdDeRhamDivSet h i (Nat.succ_pos n) w (by simp)⟩
  rw [Metric.mem_ball, dist_comm]
  exact lt_of_le_of_lt
    (dist_le_gdDeRhamMaxLen_of_mem_gdDeRhamInterval
      (mem_gdDeRhamInterval_gdDeRhamCode hf i x n) ⟨le_rfl, gdDeRhamWordMap_zero_le_one hf i w⟩)
    hlen

end CompatibleIntervalProperties

end WordAndIntervals

/-! ### Well-definedness, conjugate map `gdDeRhamSol`, and functional equations -/

section ConjugateSolution

private lemma wordOrder_dichotomy {n : ℕ} (u v : Fin n → Fin 2) :
    u = v ∨
      (∀ (φ : ℝ → ℝ) (h : Fin 2 → Fin 2 → unitInterval → unitInterval),
        IsCompatibleDeRhamFamily φ h → ∀ i : Fin 2,
          gdDeRhamWordMap h i u 1 ≤ gdDeRhamWordMap h i v 0) ∨
      (∀ (φ : ℝ → ℝ) (h : Fin 2 → Fin 2 → unitInterval → unitInterval),
        IsCompatibleDeRhamFamily φ h → ∀ i : Fin 2,
          gdDeRhamWordMap h i v 1 ≤ gdDeRhamWordMap h i u 0) := by
  induction n with
  | zero => left; funext k; exact k.elim0
  | succ m ih =>
    by_cases huv0 : u 0 = v 0
    · rcases ih (Fin.tail u) (Fin.tail v) with htail | hle | hge
      · left; rw [← Fin.cons_self_tail u, ← Fin.cons_self_tail v, huv0, htail]
      · right; left; intro φ h hf i
        rw [gdDeRhamWordMap_succ_apply, gdDeRhamWordMap_succ_apply, ← huv0]
        exact hf.monotone i (u 0) (hle φ h hf (u 0))
      · right; right; intro φ h hf i
        rw [gdDeRhamWordMap_succ_apply, gdDeRhamWordMap_succ_apply, ← huv0]
        exact hf.monotone i (u 0) (hge φ h hf (u 0))
    · rcases Fin.exists_fin_two.mp ⟨u 0, rfl⟩ with hu0 | hu0 <;>
        rcases Fin.exists_fin_two.mp ⟨v 0, rfl⟩ with hv0 | hv0
      · exact absurd (hu0.trans hv0.symm) huv0
      · right; left; intro φ h hf i
        rw [gdDeRhamWordMap_succ_apply, gdDeRhamWordMap_succ_apply, hu0, hv0]
        exact le_trans (hf.monotone i 0 unitInterval.le_one')
          (hf.map_zero_one_eq_map_one_zero i ▸ hf.monotone i 1 unitInterval.nonneg')
      · right; right; intro φ h hf i
        rw [gdDeRhamWordMap_succ_apply, gdDeRhamWordMap_succ_apply, hu0, hv0]
        exact le_trans (hf.monotone i 0 unitInterval.le_one')
          (hf.map_zero_one_eq_map_one_zero i ▸ hf.monotone i 1 unitInterval.nonneg')
      · exact absurd (hu0.trans hv0.symm) huv0

private lemma wordMap_cross_eq {φ₁ φ₂ : ℝ → ℝ}
    {f g : Fin 2 → Fin 2 → unitInterval → unitInterval}
    (hf : IsCompatibleDeRhamFamily φ₁ f) (hg : IsCompatibleDeRhamFamily φ₂ g)
    {i : Fin 2} {m : ℕ} {t t' : Fin m → Fin 2} {x x' : unitInterval}
    (heq : f i 0 (gdDeRhamWordMap f 0 t x) = f i 1 (gdDeRhamWordMap f 1 t' x')) :
    g i 0 (gdDeRhamWordMap g 0 t x) = g i 1 (gdDeRhamWordMap g 1 t' x') := by
  have hle1 := hf.monotone i 0 (unitInterval.le_one' (t := gdDeRhamWordMap f 0 t x))
  have hge0 := hf.monotone i 1 (unitInterval.nonneg' (t := gdDeRhamWordMap f 1 t' x'))
  have hmid := hf.map_zero_one_eq_map_one_zero i
  have hu1 : gdDeRhamWordMap f 0 t x = 1 :=
    hf.injective i 0 (le_antisymm hle1 (heq ▸ hmid.symm ▸ hge0))
  have hu0' : gdDeRhamWordMap f 1 t' x' = 0 :=
    hf.injective i 1 (le_antisymm (heq.symm ▸ hmid ▸ hle1) hge0)
  have hv1 : gdDeRhamWordMap g 0 t x = 1 :=
    (gdDeRhamWordMap_eq_one_iff hg 0 t x).mpr ((gdDeRhamWordMap_eq_one_iff hf 0 t x).mp hu1)
  have hv0' : gdDeRhamWordMap g 1 t' x' = 0 :=
    (gdDeRhamWordMap_eq_zero_iff hg 1 t' x').mpr ((gdDeRhamWordMap_eq_zero_iff hf 1 t' x').mp hu0')
  rw [hv1, hv0', hg.map_zero_one_eq_map_one_zero i]

variable {φ₁ φ₂ : ℝ → ℝ} {f g : Fin 2 → Fin 2 → unitInterval → unitInterval}

/-- Equal-length well-definedness for compatible families: for any two compatible families $f$ and
$g$ on $I$, if two words $w, w' : \mathrm{Fin}\,n \to \mathrm{Fin}\,2$ of equal length satisfy
$\mathrm{gdDeRhamWordMap}\;f\;i\;w\;x = \mathrm{gdDeRhamWordMap}\;f\;i\;w'\;x'$, then
$\mathrm{gdDeRhamWordMap}\;g\;i\;w\;x = \mathrm{gdDeRhamWordMap}\;g\;i\;w'\;x'$. -/
theorem gdDeRhamWordMap_eq_of_eq_same_len
    (hf : IsCompatibleDeRhamFamily φ₁ f) (hg : IsCompatibleDeRhamFamily φ₂ g)
    {i : Fin 2} {n : ℕ} {w w' : Fin n → Fin 2} {x x' : unitInterval}
    (heq : gdDeRhamWordMap f i w x = gdDeRhamWordMap f i w' x') :
    gdDeRhamWordMap g i w x = gdDeRhamWordMap g i w' x' := by
  induction n generalizing i with
  | zero => simpa using heq
  | succ m ih =>
    rw [gdDeRhamWordMap_succ_apply, gdDeRhamWordMap_succ_apply] at heq ⊢
    by_cases hw0 : w 0 = w' 0
    · rw [← hw0] at heq ⊢
      exact congrArg (g i (w 0)) (ih ((hf.injective i (w 0)) heq))
    · rcases Fin.exists_fin_two.mp ⟨w 0, rfl⟩ with h0 | h0 <;>
        rcases Fin.exists_fin_two.mp ⟨w' 0, rfl⟩ with h0' | h0'
      · exact absurd (h0.trans h0'.symm) hw0
      · rw [h0, h0'] at heq ⊢; exact wordMap_cross_eq hf hg heq
      · rw [h0, h0'] at heq ⊢; exact (wordMap_cross_eq hf hg heq.symm).symm
      · exact absurd (h0.trans h0'.symm) hw0

private lemma gdDeRhamWordMap_cast {h : Fin 2 → Fin 2 → unitInterval → unitInterval}
    (i : Fin 2) {n m : ℕ} (hnm : n = m) (w : Fin m → Fin 2) (x : unitInterval) :
    gdDeRhamWordMap h i (w ∘ Fin.cast hnm) x = gdDeRhamWordMap h i w x := by subst hnm; rfl

/-- General arbitrary-length well-definedness on division sets: for any two compatible families $f$
and $g$ on $I$, words $w : \mathrm{Fin}\,n \to \mathrm{Fin}\,2$ and
$w' : \mathrm{Fin}\,m \to \mathrm{Fin}\,2$ of arbitrary lengths, and boundary points
$b, b' \in \{0, 1\}$, if
$\mathrm{gdDeRhamWordMap}\;f\;i\;w\;b = \mathrm{gdDeRhamWordMap}\;f\;i\;w'\;b'$, then
$\mathrm{gdDeRhamWordMap}\;g\;i\;w\;b = \mathrm{gdDeRhamWordMap}\;g\;i\;w'\;b'$. -/
theorem gdDeRhamWordMap_eq_of_eq
    (hf : IsCompatibleDeRhamFamily φ₁ f) (hg : IsCompatibleDeRhamFamily φ₂ g)
    {i : Fin 2} {n m : ℕ} {w : Fin n → Fin 2} {w' : Fin m → Fin 2}
    {b b' : unitInterval} (hb : b ∈ ({0, 1} : Set unitInterval))
    (hb' : b' ∈ ({0, 1} : Set unitInterval))
    (heq : gdDeRhamWordMap f i w b = gdDeRhamWordMap f i w' b') :
    gdDeRhamWordMap g i w b = gdDeRhamWordMap g i w' b' := by
  let u : Fin (n + m) → Fin 2 := padWord w b m
  let v : Fin (n + m) → Fin 2 := padWord w' b' n ∘ Fin.cast (Nat.add_comm n m)
  have huf := gdDeRhamWordMap_padWord hf i w hb m
  have hug := gdDeRhamWordMap_padWord hg i w hb m
  have hvf : gdDeRhamWordMap f i v b' = gdDeRhamWordMap f i w' b' := by
    rw [gdDeRhamWordMap_cast i (Nat.add_comm n m), gdDeRhamWordMap_padWord hf i w' hb' n]
  have hvg : gdDeRhamWordMap g i v b' = gdDeRhamWordMap g i w' b' := by
    rw [gdDeRhamWordMap_cast i (Nat.add_comm n m), gdDeRhamWordMap_padWord hg i w' hb' n]
  rw [← hug, ← hvg]
  exact gdDeRhamWordMap_eq_of_eq_same_len hf hg (huf.trans (heq.trans hvf.symm))

/-- Along every infinite coding sequence $\omega : \mathbb{N} \to \mathrm{Fin}\,2$, the nested
cylinder intersection $\bigcap_{n \in \mathbb{N}} I^g_i(\omega_0, \dots, \omega_n)$ of a compatible
family $g$ is a singleton in $I$. -/
theorem existsUnique_mem_iInter_gdDeRhamInterval
    (hg : IsCompatibleDeRhamFamily φ₂ g) (i : Fin 2) (ω : ℕ → Fin 2) :
    ∃! y : unitInterval,
      y ∈ ⋂ n : ℕ, gdDeRhamInterval g i (fun k : Fin (n + 1) ↦ ω k) := by
  let S : ℕ → Set unitInterval := fun n ↦ gdDeRhamInterval g i (fun k : Fin (n + 1) ↦ ω k)
  have hsub : ∀ n, S (n + 1) ⊆ S n := fun n ↦ by
    dsimp [S]; rw [prefix_succ_eq_snoc ω (n + 1)]
    exact gdDeRhamInterval_snoc_subset hg i (fun k : Fin (n + 1) ↦ ω k) (ω (n + 1))
  obtain ⟨y, hy⟩ :=
    IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed S hsub
      (fun _ ↦ nonempty_Icc.mpr (gdDeRhamWordMap_zero_le_one hg i _))
      isClosed_Icc.isCompact (fun _ ↦ isClosed_Icc)
  exact ⟨y, hy, fun z hz ↦ dist_le_zero.mp (ge_of_tendsto (tendsto_gdDeRhamMaxLen hg i)
    (Eventually.of_forall fun n ↦
      dist_le_gdDeRhamMaxLen_of_mem_gdDeRhamInterval (mem_iInter.mp hz n) (mem_iInter.mp hy n)))⟩

private lemma gdDeRhamWordMap_mem_iInter_of_coding
    (hf : IsCompatibleDeRhamFamily φ₁ f) (hg : IsCompatibleDeRhamFamily φ₂ g)
    {i : Fin 2} {m : ℕ} (w : Fin m → Fin 2) {b : unitInterval}
    (hb : b ∈ ({0, 1} : Set unitInterval)) {ω : ℕ → Fin 2}
    (hω : ∀ n : ℕ, gdDeRhamWordMap f i w b ∈ gdDeRhamInterval f i (fun k : Fin (n + 1) ↦ ω k)) :
    gdDeRhamWordMap g i w b ∈
      ⋂ n : ℕ, gdDeRhamInterval g i (fun k : Fin (n + 1) ↦ ω k) := by
  have hanti : Antitone (fun n : ℕ ↦ gdDeRhamInterval g i (fun k : Fin (n + 1) ↦ ω k)) :=
    antitone_nat_of_succ_le fun n ↦ by
      rw [prefix_succ_eq_snoc ω (n + 1)]; exact gdDeRhamInterval_snoc_subset hg i _ (ω (n + 1))
  rw [mem_iInter]; intro n
  refine hanti (Nat.le_add_right n m) ?_
  let N := n + m + 1
  let ω' : Fin N → Fin 2 := fun k ↦ ω k
  let w' : Fin N → Fin 2 := padWord w b (n + 1) ∘ Fin.cast (by omega : N = m + (n + 1))
  have hwf : gdDeRhamWordMap f i w' b = gdDeRhamWordMap f i w b := by
    rw [gdDeRhamWordMap_cast i (by omega) (padWord w b (n + 1)) b,
      gdDeRhamWordMap_padWord hf i w hb (n + 1)]
  have hwg : gdDeRhamWordMap g i w' b = gdDeRhamWordMap g i w b := by
    rw [gdDeRhamWordMap_cast i (by omega) (padWord w b (n + 1)) b,
      gdDeRhamWordMap_padWord hg i w hb (n + 1)]
  have hmem_f : gdDeRhamWordMap f i w' b ∈ gdDeRhamInterval f i ω' := hwf.symm ▸ hω (n + m)
  rw [← hwg]
  rcases wordOrder_dichotomy w' ω' with hw | hle | hge
  · rw [hw]; exact ⟨monotone_gdDeRhamWordMap hg i ω' unitInterval.nonneg',
      monotone_gdDeRhamWordMap hg i ω' unitInterval.le_one'⟩
  · have hfb : gdDeRhamWordMap f i w' b = gdDeRhamWordMap f i ω' 0 :=
      le_antisymm
        (le_trans (monotone_gdDeRhamWordMap hf i w' unitInterval.le_one') (hle φ₁ f hf i))
        hmem_f.1
    rw [gdDeRhamWordMap_eq_of_eq_same_len hf hg hfb]
    exact ⟨le_rfl, gdDeRhamWordMap_zero_le_one hg i ω'⟩
  · have hfb : gdDeRhamWordMap f i w' b = gdDeRhamWordMap f i ω' 1 :=
      le_antisymm hmem_f.2
        (le_trans (hge φ₁ f hf i) (monotone_gdDeRhamWordMap hf i w' unitInterval.nonneg'))
    rw [gdDeRhamWordMap_eq_of_eq_same_len hf hg hfb]
    exact ⟨gdDeRhamWordMap_zero_le_one hg i ω', le_rfl⟩

/-- Conjugate solution $\varphi_i : I \to I$ (`Dynamics.gdDeRhamSol f g i`) of the graph-directed
de Rham functional equation $g_{i, j} \circ \varphi_j = \varphi_i \circ f_{i, j}$, defined without
proof arguments so downstream callers can write `gdDeRhamSol f g i` directly. -/
noncomputable def gdDeRhamSol (f g : Fin 2 → Fin 2 → unitInterval → unitInterval)
    (i : Fin 2) (x : unitInterval) : unitInterval :=
  if x = 0 then 0
  else if x = 1 then 1
  else Classical.epsilon fun y ↦
    y ∈ ⋂ n : ℕ, gdDeRhamInterval g i (fun k : Fin (n + 1) ↦ gdDeRhamCode f i x k)

lemma gdDeRhamSol_def (f g : Fin 2 → Fin 2 → unitInterval → unitInterval)
    (i : Fin 2) (x : unitInterval) : gdDeRhamSol f g i x =
      if x = 0 then 0 else if x = 1 then 1
      else Classical.epsilon fun y ↦
        y ∈ ⋂ n : ℕ, gdDeRhamInterval g i (fun k : Fin (n + 1) ↦ gdDeRhamCode f i x k) := rfl

@[simp, grind =]
lemma gdDeRhamSol_zero (f g : Fin 2 → Fin 2 → unitInterval → unitInterval) (i : Fin 2) :
    gdDeRhamSol f g i 0 = 0 := by simp [gdDeRhamSol]

@[simp, grind =]
lemma gdDeRhamSol_one (f g : Fin 2 → Fin 2 → unitInterval → unitInterval) (i : Fin 2) :
    gdDeRhamSol f g i 1 = 1 := by
  have h10 : (1 : unitInterval) ≠ 0 := one_ne_zero; simp [gdDeRhamSol, h10]

private lemma gdDeRhamSol_mem_iInter_code
    (hf : IsCompatibleDeRhamFamily φ₁ f) (hg : IsCompatibleDeRhamFamily φ₂ g)
    (i : Fin 2) (x : unitInterval) :
    gdDeRhamSol f g i x ∈
      ⋂ n : ℕ, gdDeRhamInterval g i (fun k : Fin (n + 1) ↦ gdDeRhamCode f i x k) := by
  by_cases hx0 : x = 0
  · subst hx0; rw [gdDeRhamSol_zero]
    exact gdDeRhamWordMap_mem_iInter_of_coding hf hg Fin.elim0 (by simp)
      (mem_gdDeRhamInterval_gdDeRhamCode hf i 0)
  · by_cases hx1 : x = 1
    · subst hx1; rw [gdDeRhamSol_one]
      exact gdDeRhamWordMap_mem_iInter_of_coding hf hg Fin.elim0 (by simp)
        (mem_gdDeRhamInterval_gdDeRhamCode hf i 1)
    · obtain ⟨y, hy, _⟩ := existsUnique_mem_iInter_gdDeRhamInterval hg i (gdDeRhamCode f i x)
      simp only [gdDeRhamSol_def, hx0, hx1, ↓reduceIte]
      exact Classical.epsilon_spec (p := fun z ↦
        z ∈ ⋂ n : ℕ, gdDeRhamInterval g i (fun k : Fin (n + 1) ↦ gdDeRhamCode f i x k)) ⟨y, hy⟩

/-- Exact evaluation of `gdDeRhamSol` on word images of boundary points (including $D^f_i$ for
$n \ge 1$ and the endpoints $0, 1$ for $n = 0$): for any compatible families $f$ and $g$, word
$w : \mathrm{Fin}\,n \to \mathrm{Fin}\,2$, and $b \in \{0, 1\}$,
$\varphi_i(\mathrm{gdDeRhamWordMap}\;f\;i\;w\;b) = \mathrm{gdDeRhamWordMap}\;g\;i\;w\;b$. -/
theorem gdDeRhamSol_gdDeRhamWordMap
    (hf : IsCompatibleDeRhamFamily φ₁ f) (hg : IsCompatibleDeRhamFamily φ₂ g)
    (i : Fin 2) {n : ℕ} (w : Fin n → Fin 2) {b : unitInterval}
    (hb : b ∈ ({0, 1} : Set unitInterval)) :
    gdDeRhamSol f g i (gdDeRhamWordMap f i w b) = gdDeRhamWordMap g i w b := by
  set x := gdDeRhamWordMap f i w b
  obtain ⟨y, _, hy_uniq⟩ := existsUnique_mem_iInter_gdDeRhamInterval hg i (gdDeRhamCode f i x)
  exact (hy_uniq _ (gdDeRhamSol_mem_iInter_code hf hg i x)).trans
    (hy_uniq _ (gdDeRhamWordMap_mem_iInter_of_coding hf hg w hb
      (mem_gdDeRhamInterval_gdDeRhamCode hf i x))).symm

/-- Singleton cylinder-intersection characterization of `gdDeRhamSol`: for any compatible families
$f$ and $g$ on $I$, any $x \in I$, and *any* sequence $\omega : \mathbb{N} \to \mathrm{Fin}\,2$
satisfying $x \in I^f_i(\omega_0, \dots, \omega_n)$ for all $n \in \mathbb{N}$,
$\bigcap_{n \in \mathbb{N}} I^g_i(\omega_0, \dots, \omega_n) = \{\varphi_i(x)\}$. -/
theorem iInter_gdDeRhamInterval_eq_singleton_gdDeRhamSol
    (hf : IsCompatibleDeRhamFamily φ₁ f) (hg : IsCompatibleDeRhamFamily φ₂ g)
    {i : Fin 2} {x : unitInterval} {ω : ℕ → Fin 2}
    (hω : ∀ n : ℕ, x ∈ gdDeRhamInterval f i (fun k : Fin (n + 1) ↦ ω k)) :
    (⋂ n : ℕ, gdDeRhamInterval g i (fun k : Fin (n + 1) ↦ ω k)) = {gdDeRhamSol f g i x} := by
  obtain ⟨y, _, hy_uniq⟩ := existsUnique_mem_iInter_gdDeRhamInterval hg i ω
  have hmem : gdDeRhamSol f g i x ∈
      ⋂ n : ℕ, gdDeRhamInterval g i (fun k : Fin (n + 1) ↦ ω k) := by
    by_cases hx : x ∈ gdDeRhamDivSet f i
    · rcases mem_gdDeRhamDivSet_iff.mp hx with ⟨m, w, b, hb, rfl⟩
      rw [gdDeRhamSol_gdDeRhamWordMap hf hg i w hb]
      exact gdDeRhamWordMap_mem_iInter_of_coding hf hg w hb hω
    · rw [(existsUnique_mem_gdDeRhamInterval_prefix_of_notMem hf hx).unique
        hω (mem_gdDeRhamInterval_gdDeRhamCode hf i x)]
      exact gdDeRhamSol_mem_iInter_code hf hg i x
  ext z; rw [mem_singleton_iff]
  exact ⟨fun hz ↦ (hy_uniq z hz).trans (hy_uniq _ hmem).symm, fun hzeq ↦ hzeq ▸ hmem⟩

lemma mem_gdDeRhamInterval_gdDeRhamSol
    (hf : IsCompatibleDeRhamFamily φ₁ f) (hg : IsCompatibleDeRhamFamily φ₂ g)
    {i : Fin 2} {x : unitInterval} {ω : ℕ → Fin 2}
    (hω : ∀ n : ℕ, x ∈ gdDeRhamInterval f i (fun k : Fin (n + 1) ↦ ω k)) (n : ℕ) :
    gdDeRhamSol f g i x ∈ gdDeRhamInterval g i (fun k : Fin (n + 1) ↦ ω k) := by
  have hmem : gdDeRhamSol f g i x ∈
      ⋂ m : ℕ, gdDeRhamInterval g i (fun k : Fin (m + 1) ↦ ω k) := by
    rw [iInter_gdDeRhamInterval_eq_singleton_gdDeRhamSol hf hg hω]; exact rfl
  exact mem_iInter.mp hmem n

/-- For any two compatible families $f$ and $g$ on $I$, the conjugate map `gdDeRhamSol f g i` is
monotone (increasing) on $I$. -/
theorem monotone_gdDeRhamSol
    (hf : IsCompatibleDeRhamFamily φ₁ f) (hg : IsCompatibleDeRhamFamily φ₂ g) (i : Fin 2) :
    Monotone (gdDeRhamSol f g i) := by
  intro x y hxy
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · exact le_rfl
  · obtain ⟨n, hn⟩ := (Metric.tendsto_atTop.mp (tendsto_gdDeRhamMaxLen hf i))
      (dist x y) (dist_pos.mpr hlt.ne)
    have hlen : gdDeRhamMaxLen f i (n + 1) < dist x y := by
      simpa [Real.dist_eq, abs_of_nonneg (gdDeRhamMaxLen_nonneg f i (n + 1))] using hn n le_rfl
    set u : Fin (n + 1) → Fin 2 := fun k ↦ gdDeRhamCode f i x k
    set v : Fin (n + 1) → Fin 2 := fun k ↦ gdDeRhamCode f i y k
    have hxu : x ∈ gdDeRhamInterval f i u := mem_gdDeRhamInterval_gdDeRhamCode hf i x n
    have hyv : y ∈ gdDeRhamInterval f i v := mem_gdDeRhamInterval_gdDeRhamCode hf i y n
    have hx_sol : gdDeRhamSol f g i x ∈ gdDeRhamInterval g i u :=
      mem_gdDeRhamInterval_gdDeRhamSol hf hg (mem_gdDeRhamInterval_gdDeRhamCode hf i x) n
    have hy_sol : gdDeRhamSol f g i y ∈ gdDeRhamInterval g i v :=
      mem_gdDeRhamInterval_gdDeRhamSol hf hg (mem_gdDeRhamInterval_gdDeRhamCode hf i y) n
    rcases wordOrder_dichotomy u v with huv | hle | hge
    · rw [← huv] at hyv
      exact False.elim (not_le_of_gt hlen (dist_le_gdDeRhamMaxLen_of_mem_gdDeRhamInterval hxu hyv))
    · exact le_trans hx_sol.2 (le_trans (hle φ₂ g hg i) hy_sol.1)
    · exact False.elim (not_le_of_gt hlt (le_trans hyv.2 (le_trans (hge φ₁ f hf i) hxu.1)))

/-- Inversion law between `gdDeRhamSol f g i` and `gdDeRhamSol g f i`: swapping the compatible
families $f$ and $g$ yields the two-sided inverse on $I$. -/
theorem gdDeRhamSol_leftInverse
    (hf : IsCompatibleDeRhamFamily φ₁ f) (hg : IsCompatibleDeRhamFamily φ₂ g) (i : Fin 2) :
    Function.LeftInverse (gdDeRhamSol g f i) (gdDeRhamSol f g i) := by
  intro x
  have hcode_f := mem_gdDeRhamInterval_gdDeRhamCode hf i x
  have hinter := iInter_gdDeRhamInterval_eq_singleton_gdDeRhamSol hg hf
    (mem_gdDeRhamInterval_gdDeRhamSol hf hg hcode_f)
  have hx_mem : x ∈ ⋂ n : ℕ, gdDeRhamInterval f i
      (fun k : Fin (n + 1) ↦ gdDeRhamCode f i x k) := mem_iInter.mpr hcode_f
  rw [hinter, mem_singleton_iff] at hx_mem
  exact hx_mem.symm

/-- Order isomorphism `unitInterval ≃o unitInterval` induced by `gdDeRhamSol f g i` with inverse
`gdDeRhamSol g f i`. -/
noncomputable def gdDeRhamOrderIso
    (hf : IsCompatibleDeRhamFamily φ₁ f) (hg : IsCompatibleDeRhamFamily φ₂ g)
    (i : Fin 2) : unitInterval ≃o unitInterval where
  toFun := gdDeRhamSol f g i
  invFun := gdDeRhamSol g f i
  left_inv := gdDeRhamSol_leftInverse hf hg i
  right_inv := gdDeRhamSol_leftInverse hg hf i
  map_rel_iff' := fun {x y} ↦
    ⟨fun hle ↦ by
      simpa [gdDeRhamSol_leftInverse hf hg i x, gdDeRhamSol_leftInverse hf hg i y] using
        monotone_gdDeRhamSol hg hf i hle,
      fun hle ↦ monotone_gdDeRhamSol hf hg i hle⟩

@[simp, grind =]
lemma gdDeRhamOrderIso_apply
    (hf : IsCompatibleDeRhamFamily φ₁ f) (hg : IsCompatibleDeRhamFamily φ₂ g)
    (i : Fin 2) (x : unitInterval) :
    gdDeRhamOrderIso hf hg i x = gdDeRhamSol f g i x := rfl

@[simp, grind =]
lemma gdDeRhamOrderIso_symm_apply
    (hf : IsCompatibleDeRhamFamily φ₁ f) (hg : IsCompatibleDeRhamFamily φ₂ g)
    (i : Fin 2) (y : unitInterval) :
    (gdDeRhamOrderIso hf hg i).symm y = gdDeRhamSol g f i y := rfl

/-- For any two compatible families $f$ and $g$ on $I$, the conjugate map `gdDeRhamSol f g i` is
strictly increasing on $I$. -/
theorem strictMono_gdDeRhamSol
    (hf : IsCompatibleDeRhamFamily φ₁ f) (hg : IsCompatibleDeRhamFamily φ₂ g) (i : Fin 2) :
    StrictMono (gdDeRhamSol f g i) :=
  (gdDeRhamOrderIso hf hg i).strictMono

/-- For any two compatible families $f$ and $g$ on $I$, the conjugate map `gdDeRhamSol f g i` is
continuous on $I$. -/
theorem continuous_gdDeRhamSol
    (hf : IsCompatibleDeRhamFamily φ₁ f) (hg : IsCompatibleDeRhamFamily φ₂ g) (i : Fin 2) :
    Continuous (gdDeRhamSol f g i) :=
  (gdDeRhamOrderIso hf hg i).continuous

/-- Graph-directed de Rham functional equation $g_{i, j} \circ \varphi_j = \varphi_i \circ f_{i, j}$
for all $i, j \in \mathrm{Fin}\,2$. -/
theorem comp_gdDeRhamSol_eq
    (hf : IsCompatibleDeRhamFamily φ₁ f) (hg : IsCompatibleDeRhamFamily φ₂ g) (i j : Fin 2) :
    g i j ∘ gdDeRhamSol f g j = gdDeRhamSol f g i ∘ f i j := by
  refine Continuous.ext_on (dense_gdDeRhamDivSet hf j)
    ((hg.continuous i j).comp (continuous_gdDeRhamSol hf hg j))
    ((continuous_gdDeRhamSol hf hg i).comp (hf.continuous i j)) ?_
  intro x hx
  rcases mem_gdDeRhamDivSet_iff.mp hx with ⟨n, w, b, hb, rfl⟩
  simp only [Function.comp_apply, gdDeRhamSol_gdDeRhamWordMap hf hg j w hb,
    ← gdDeRhamWordMap_cons_apply]
  exact (gdDeRhamSol_gdDeRhamWordMap hf hg i (Fin.cons j w) hb).symm

/-- Pointwise form $\varphi_i(f_{i, j}(x)) = g_{i, j}(\varphi_j(x))$ of the graph-directed de Rham
functional equation. -/
lemma gdDeRhamSol_map_apply
    (hf : IsCompatibleDeRhamFamily φ₁ f) (hg : IsCompatibleDeRhamFamily φ₂ g)
    (i j : Fin 2) (x : unitInterval) :
    gdDeRhamSol f g i (f i j x) = g i j (gdDeRhamSol f g j x) :=
  (congrFun (comp_gdDeRhamSol_eq hf hg i j) x).symm

/-- Equivalence between the indexed system $g_{i, j} \circ \psi_j = \psi_i \circ f_{i, j}$ for
$i, j \in \mathrm{Fin}\,2$ and the explicit four-equation system on $I$. -/
theorem forall_comp_eq_iff_four_equations
    (f g : Fin 2 → Fin 2 → unitInterval → unitInterval)
    (ψ : Fin 2 → unitInterval → unitInterval) :
    (∀ i j : Fin 2, g i j ∘ ψ j = ψ i ∘ f i j) ↔
      (∀ x : unitInterval, g 0 0 (ψ 0 x) = ψ 0 (f 0 0 x)) ∧
        (∀ x : unitInterval, g 0 1 (ψ 1 x) = ψ 0 (f 0 1 x)) ∧
        (∀ x : unitInterval, g 1 0 (ψ 0 x) = ψ 1 (f 1 0 x)) ∧
        (∀ x : unitInterval, g 1 1 (ψ 1 x) = ψ 1 (f 1 1 x)) := by
  refine ⟨fun h ↦ ⟨congrFun (h 0 0), congrFun (h 0 1), congrFun (h 1 0), congrFun (h 1 1)⟩,
    fun ⟨h00, h01, h10, h11⟩ i j ↦ funext fun x ↦ ?_⟩
  rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;>
    rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl
  · exact h00 x
  · exact h01 x
  · exact h10 x
  · exact h11 x

/-- Explicit four-equation form of the graph-directed de Rham functional equation satisfied by
$(\varphi_0, \varphi_1) = (\mathrm{gdDeRhamSol}\;f\;g\;0, \mathrm{gdDeRhamSol}\;f\;g\;1)$. -/
theorem gdDeRhamSol_four_equations
    (hf : IsCompatibleDeRhamFamily φ₁ f) (hg : IsCompatibleDeRhamFamily φ₂ g) :
    (∀ x : unitInterval, g 0 0 (gdDeRhamSol f g 0 x) = gdDeRhamSol f g 0 (f 0 0 x)) ∧
      (∀ x : unitInterval, g 0 1 (gdDeRhamSol f g 1 x) = gdDeRhamSol f g 0 (f 0 1 x)) ∧
      (∀ x : unitInterval, g 1 0 (gdDeRhamSol f g 0 x) = gdDeRhamSol f g 1 (f 1 0 x)) ∧
      (∀ x : unitInterval, g 1 1 (gdDeRhamSol f g 1 x) = gdDeRhamSol f g 1 (f 1 1 x)) :=
  (forall_comp_eq_iff_four_equations f g (gdDeRhamSol f g)).mp (comp_gdDeRhamSol_eq hf hg)

private lemma apply_gdDeRhamWordMap_of_comp_eq
    {ψ : Fin 2 → unitInterval → unitInterval}
    (hψ : ∀ i j : Fin 2, g i j ∘ ψ j = ψ i ∘ f i j)
    (i : Fin 2) {n : ℕ} (w : Fin n → Fin 2) (z : unitInterval) :
    ψ i (gdDeRhamWordMap f i w z) =
      gdDeRhamWordMap g i w (ψ ((Fin.cons i w : Fin (n + 1) → Fin 2) (Fin.last n)) z) := by
  induction n generalizing i with
  | zero => simp
  | succ m ih =>
    have hstep : ψ i (f i (w 0) (gdDeRhamWordMap f (w 0) (Fin.tail w) z)) =
        g i (w 0) (ψ (w 0) (gdDeRhamWordMap f (w 0) (Fin.tail w) z)) :=
      (congrFun (hψ i (w 0)) (gdDeRhamWordMap f (w 0) (Fin.tail w) z)).symm
    have hlast : (Fin.cons (w 0) (Fin.tail w) : Fin (m + 1) → Fin 2) (Fin.last m) =
        w (Fin.last m) := by rw [Fin.cons_self_tail]
    have hcons : (Fin.cons i w : Fin (m + 2) → Fin 2) (Fin.last (m + 1)) = w (Fin.last m) := by
      rw [← Fin.succ_last m, Fin.cons_succ]
    simp only [gdDeRhamWordMap_succ_apply, hstep, ih (w 0) (Fin.tail w), hlast, hcons]

/-- Global uniqueness of the solution to the graph-directed de Rham system: for any two compatible
families $f$ and $g$ on $I$, every pair $\psi : \mathrm{Fin}\,2 \to I \to I$ satisfying
$g_{i, j} \circ \psi_j = \psi_i \circ f_{i, j}$ for all $i, j \in \mathrm{Fin}\,2$ equals
`gdDeRhamSol f g` (without requiring continuity or boundary hypotheses on $\psi$). -/
theorem eq_gdDeRhamSol_of_comp_eq
    (hf : IsCompatibleDeRhamFamily φ₁ f) (hg : IsCompatibleDeRhamFamily φ₂ g)
    {ψ : Fin 2 → unitInterval → unitInterval}
    (hψ : ∀ i j : Fin 2, g i j ∘ ψ j = ψ i ∘ f i j) (i : Fin 2) :
    ψ i = gdDeRhamSol f g i := by
  funext x
  have hcode := mem_gdDeRhamInterval_gdDeRhamCode hf i x
  have hmem : ψ i x ∈ ⋂ n : ℕ, gdDeRhamInterval g i
      (fun k : Fin (n + 1) ↦ gdDeRhamCode f i x k) := by
    rw [mem_iInter]; intro n
    set w : Fin (n + 1) → Fin 2 := fun k ↦ gdDeRhamCode f i x k
    have hsurj : gdDeRhamInterval f i w ⊆ gdDeRhamWordMap f i w '' Icc 0 1 :=
      intermediate_value_Icc zero_le_one (continuous_gdDeRhamWordMap hf i w).continuousOn
    obtain ⟨z, _, hz⟩ := hsurj (hcode n)
    have hψx : ψ i x =
        gdDeRhamWordMap g i w (ψ ((Fin.cons i w : Fin (n + 2) → Fin 2) (Fin.last (n + 1))) z) := by
      rw [← hz, apply_gdDeRhamWordMap_of_comp_eq hψ i w z]
    rw [hψx]
    exact ⟨monotone_gdDeRhamWordMap hg i w unitInterval.nonneg',
      monotone_gdDeRhamWordMap hg i w unitInterval.le_one'⟩
  rw [iInter_gdDeRhamInterval_eq_singleton_gdDeRhamSol hf hg hcode, mem_singleton_iff] at hmem
  exact hmem

end ConjugateSolution

end Dynamics

end Papers.arxiv_2503_23423
