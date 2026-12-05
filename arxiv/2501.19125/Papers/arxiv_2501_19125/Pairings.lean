module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: François Arnault, Philippe Gaborit, Wouter
   Rozendaal, Nicolas Saussay, Gilles Zémor, "Upper Bounds on the Minimum Distance of Structured
   LDPC Codes", arXiv:2501.19125, https://arxiv.org/abs/2501.19125. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
François Arnault, Philippe Gaborit, Wouter Rozendaal, Nicolas Saussay, and Gilles Zémor,
"Upper Bounds on the Minimum Distance of Structured LDPC Codes", arXiv:2501.19125 (v1),
https://arxiv.org/abs/2501.19125. Original paper copyright (c) 2025 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See Papers/arxiv_2501_19125/README.md.
-/

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Sym.Card
public import Papers.arxiv_2501_19125.Basic
public import TauCeti.InformationTheory.Coding.Matrix

import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.ZMod.Basic
import TauCeti.InformationTheory.Hamming

/-!
# Multisupports, Pairings, Metric Balls, and the Packing Core

This module formalizes the $\mathbb{Z}_{\ge 0}^m$ multisupport framework, weight-shell sets
$V_c$, multisupport pairings and their circular widths, built-in quasi-collision reductions,
metric-ball intersection, the exact and asymptotic bound on
$|V_c|$, and the repaired lower bound on $|B_{\tilde{\mathbf{v}}, t}|$.

## Main declarations

* `colIntSum`, `tupleWeight`, `toMultiset`, `weightSet`: nonnegative integer column sums,
  multisupports, and $V_c$.
* `lem_V_c_card`, `lem_V_c`, `lem_V_c_lt`: $|V_c| = \binom{m + c - 1}{c}$ and
  $c! \, |V_c| \le (m + c)^c$ (strict when $m, c \ge 1$).
* `IsPairing`, `HasBoundedPairing`, `pairingStrictBall`, `pairingBall`: pairings of bounded width
  and metric balls under strict ($< t / 2$) and repaired ($\le t / 2$) width bounds.
* `HasBuiltinPairs` and `reducedTuple`: $k$-pair built-in quasi-collision reductions
  $\tilde{\mathbf{v}}$ of weight $k(r - 2) + r$.
* `lem_metric_argument` and `lem_metric_argument_of_subsets`: existence of a nonzero codeword of
  weight $\le 2(k + 1) + t(k + 1)r$ from intersecting balls.
* `lem_B_v_t` and `lem_B_v_t_real`: repaired ball-size lower bound
  $|B_{\tilde{\mathbf{v}}, t}| \ge \binom{t + c - 1}{c} \ge t^c / c!$ for $t \le m$ under
  width $\le t / 2$.

## Source correspondence

* `main.tex` (`arXiv:2501.19125v1`):
  * `\label{lem:metric argument}`: `lem_metric_argument`, `lem_metric_argument_of_subsets`.
  * `\label{lem:V_c}`: `lem_V_c_card`, `lem_V_c`.
  * `\label{lem:B_v,t}` (repaired): `lem_B_v_t`, `lem_B_v_t_real`.

## Formalization Notes

In `arXiv:2501.19125v1`, `lem:B_v,t` defines $B_{\tilde{\mathbf{v}}, t}$ using pairing width
strictly less than $t / 2$ and omits the upper bound $t \le m$; see `Errata.lean` and
`README.md#formalization-notes`.
Relaxing the pairing width to $\le t / 2$ (`pairingBall`) and requiring $t \le m$ repairs
`lem:B_v,t` while preserving `lem:metric argument`.
-/

@[expose] public section

open Finset Function Matrix Set
open TauCeti (LinearCode)

namespace Papers.arxiv_2501_19125

/-! ### Integer column sums, multisupports, and $V_c$ -/

/-- The $\mathbb{Z}_{\ge 0}^m$-valued sum of a subset `S` of columns of a binary matrix `M`. -/
def colIntSum {m k : ℕ} (M : Matrix (Fin m) (Fin k) (ZMod 2)) (S : Finset (Fin k)) :
    Fin m → ℕ :=
  fun i ↦ ∑ j ∈ S, if M i j ≠ 0 then 1 else 0

/-- Defining equation for `Papers.arxiv_2501_19125.colIntSum`. -/
theorem colIntSum_def {m k : ℕ} (M : Matrix (Fin m) (Fin k) (ZMod 2)) (S : Finset (Fin k)) :
    colIntSum M S = fun i ↦ ∑ j ∈ S, if M i j ≠ 0 then 1 else 0 :=
  rfl

@[simp]
theorem colIntSum_apply {m k : ℕ} (M : Matrix (Fin m) (Fin k) (ZMod 2)) (S : Finset (Fin k))
    (i : Fin m) :
    colIntSum M S i = ∑ j ∈ S, if M i j ≠ 0 then 1 else 0 :=
  rfl

/-- Total $\ell_1$ weight $\mathrm{wt}(\mathbf{v}) = \sum_{i=1}^m v_i$ of a vector
`v : Fin m → ℕ`. -/
def tupleWeight {m : ℕ} (v : Fin m → ℕ) : ℕ :=
  ∑ i : Fin m, v i

/-- Defining equation for `Papers.arxiv_2501_19125.tupleWeight`. -/
theorem tupleWeight_def {m : ℕ} (v : Fin m → ℕ) :
    tupleWeight v = ∑ i : Fin m, v i :=
  rfl

/-- Reduction of a `Fin m → ℕ` vector modulo `2`. -/
def tupleModTwo {m : ℕ} (v : Fin m → ℕ) : Fin m → ZMod 2 :=
  fun i ↦ (v i : ZMod 2)

/-- Defining equation for `Papers.arxiv_2501_19125.tupleModTwo`. -/
theorem tupleModTwo_def {m : ℕ} (v : Fin m → ℕ) :
    tupleModTwo v = fun i ↦ (v i : ZMod 2) :=
  rfl

@[simp]
theorem tupleModTwo_apply {m : ℕ} (v : Fin m → ℕ) (i : Fin m) :
    tupleModTwo v i = (v i : ZMod 2) :=
  rfl

@[simp]
theorem tupleModTwo_add {m : ℕ} (u v : Fin m → ℕ) :
    tupleModTwo (u + v) = tupleModTwo u + tupleModTwo v := by
  ext i
  simp [tupleModTwo, Nat.cast_add]

private lemma zmod_two_val_indicator (a : ZMod 2) :
    ((if a ≠ 0 then (1 : ℕ) else 0 : ℕ) : ZMod 2) = a := by
  fin_cases a <;> rfl

/-- Modulo `2`, `colIntSum M S` equals `M *ᵥ indicatorWord k S`. -/
theorem tupleModTwo_colIntSum {m k : ℕ} (M : Matrix (Fin m) (Fin k) (ZMod 2))
    (S : Finset (Fin k)) :
    tupleModTwo (colIntSum M S) = M *ᵥ indicatorWord k S := by
  rw [mulVec_indicatorWord]
  ext i
  simp only [tupleModTwo_apply, colIntSum_apply, Nat.cast_sum, Finset.sum_apply, Matrix.col_apply]
  exact Finset.sum_congr rfl fun j _ ↦ zmod_two_val_indicator (M i j)

/-- If every column of `M` has Hamming weight `r`, then `tupleWeight (colIntSum M S) = S.card * r`.
-/
theorem tupleWeight_colIntSum {m k r : ℕ} {M : Matrix (Fin m) (Fin k) (ZMod 2)}
    (hcol : ∀ j : Fin k, hammingNorm (M.col j) = r) (S : Finset (Fin k)) :
    tupleWeight (colIntSum M S) = S.card * r := by
  rw [tupleWeight_def]
  simp_rw [colIntSum_apply]
  rw [Finset.sum_comm]
  have hterm : ∀ j ∈ S, (∑ i : Fin m, if M i j ≠ 0 then 1 else 0) = r := fun j _ ↦ by
    have h1 := hcol j
    rw [hammingNorm, Finset.card_filter] at h1
    exact h1
  rw [Finset.sum_congr rfl hterm]
  simp

/-- The multisupport of `v : Fin m → ℕ` as a `Multiset (Fin m)`. -/
def toMultiset {m : ℕ} (v : Fin m → ℕ) : Multiset (Fin m) :=
  ∑ i : Fin m, Multiset.replicate (v i) i

/-- Defining equation for `Papers.arxiv_2501_19125.toMultiset`. -/
theorem toMultiset_def {m : ℕ} (v : Fin m → ℕ) :
    toMultiset v = ∑ i : Fin m, Multiset.replicate (v i) i :=
  rfl

@[simp]
theorem count_toMultiset {m : ℕ} (v : Fin m → ℕ) (i : Fin m) :
    Multiset.count i (toMultiset v) = v i := by
  rw [toMultiset_def, Multiset.count_sum']
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [Multiset.count_replicate, hji]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

theorem toMultiset_injective {m : ℕ} : Function.Injective (toMultiset (m := m)) := by
  intro u v huv
  ext i
  simpa only [count_toMultiset] using congrArg (Multiset.count i) huv

@[simp]
theorem card_toMultiset {m : ℕ} (v : Fin m → ℕ) :
    (toMultiset v).card = tupleWeight v := by
  rw [toMultiset_def, Multiset.card_sum]
  simp [tupleWeight_def]

@[simp]
theorem toMultiset_add {m : ℕ} (u v : Fin m → ℕ) :
    toMultiset (u + v) = toMultiset u + toMultiset v := by
  ext i
  simp [Multiset.count_add]

@[simp]
theorem toMultiset_zero {m : ℕ} : toMultiset (0 : Fin m → ℕ) = 0 := by
  ext i
  simp

/-- The count vector of a cardinality-`c` multiset `s : Sym (Fin m) c`. -/
def symToTuple {m c : ℕ} (s : Sym (Fin m) c) : Fin m → ℕ :=
  fun i ↦ Multiset.count i (s : Multiset (Fin m))

/-- Defining equation for `Papers.arxiv_2501_19125.symToTuple`. -/
theorem symToTuple_def {m c : ℕ} (s : Sym (Fin m) c) :
    symToTuple s = fun i ↦ Multiset.count i (s : Multiset (Fin m)) :=
  rfl

theorem symToTuple_injective {m c : ℕ} : Function.Injective (symToTuple (m := m) (c := c)) := by
  intro s₁ s₂ h
  apply Sym.ext
  ext i
  exact congrFun h i

@[simp]
theorem toMultiset_symToTuple {m c : ℕ} (s : Sym (Fin m) c) :
    toMultiset (symToTuple s) = (s : Multiset (Fin m)) := by
  ext i
  simp [symToTuple]

@[simp]
theorem tupleWeight_symToTuple {m c : ℕ} (s : Sym (Fin m) c) :
    tupleWeight (symToTuple s) = c := by
  rw [← card_toMultiset, toMultiset_symToTuple, Sym.card_coe]

/-- The finite set $V_c = \{ \mathbf{v} \in \mathbb{Z}_{\ge 0}^m \mid \sum_{i=1}^m v_i = c \}$
of $m$-tuples of nonnegative integers with weight $c$. -/
def weightSet (m c : ℕ) : Finset (Fin m → ℕ) :=
  (Finset.univ : Finset (Sym (Fin m) c)).image symToTuple

/-- Defining equation for `Papers.arxiv_2501_19125.weightSet`. -/
theorem weightSet_def (m c : ℕ) :
    weightSet m c = (Finset.univ : Finset (Sym (Fin m) c)).image symToTuple :=
  rfl

/-- Membership in `weightSet m c` holds iff `tupleWeight v = c`. -/
@[simp]
theorem mem_weightSet_iff {m c : ℕ} {v : Fin m → ℕ} :
    v ∈ weightSet m c ↔ tupleWeight v = c := by
  rw [weightSet_def, Finset.mem_image]
  constructor
  · rintro ⟨s, _, rfl⟩
    exact tupleWeight_symToTuple s
  · intro hv
    let s : Sym (Fin m) c := ⟨toMultiset v, by rw [card_toMultiset, hv]⟩
    refine ⟨s, Finset.mem_univ s, ?_⟩
    ext i
    simp [symToTuple, s]

/-- Exact stars-and-bars formula $|V_c| = \binom{m + c - 1}{c}$. -/
theorem lem_V_c_card (m c : ℕ) : (weightSet m c).card = (m + c - 1).choose c := by
  rw [weightSet_def, Finset.card_image_of_injective _ symToTuple_injective, Finset.card_univ,
    Sym.card_sym_eq_choose, Fintype.card_fin]

/-- **Lemma 3**: $c! \, |V_c| \le (m + c)^c$ in $\mathbb{N}$. -/
theorem lem_V_c (m c : ℕ) : Nat.factorial c * (weightSet m c).card ≤ (m + c) ^ c := by
  rw [lem_V_c_card, ← Nat.descFactorial_eq_factorial_mul_choose]
  exact (Nat.descFactorial_le_pow (m + c - 1) c).trans (Nat.pow_le_pow_left (by omega) c)

/-- Real-valued statement of **Lemma 3**:
$|V_c| \le \frac{(m + c)^c}{c!}$. -/
theorem lem_V_c_real (m c : ℕ) :
    ((weightSet m c).card : ℝ) ≤ ((m + c : ℝ) ^ c) / (Nat.factorial c : ℝ) := by
  rw [le_div_iff₀ (by exact_mod_cast Nat.factorial_pos c)]
  have h := lem_V_c m c
  have hr : ((weightSet m c).card : ℝ) * (Nat.factorial c : ℝ) ≤ ((m + c : ℝ) ^ c) := by
    have hr' : (Nat.factorial c * (weightSet m c).card : ℕ) ≤ (m + c) ^ c := h
    have hr'' : ((Nat.factorial c : ℝ) * ((weightSet m c).card : ℝ)) ≤
        (((m + c : ℕ) : ℝ) ^ c) := by
      exact_mod_cast hr'
    simpa [mul_comm, Nat.cast_add] using hr''
  exact hr

/-- Strict inequality in `\label{lem:V_c}` whenever $m \ge 1$ and $c \ge 1$:
$c! \, |V_c| < (m + c)^c$. -/
theorem lem_V_c_lt {m c : ℕ} (hm : 1 ≤ m) (hc : 1 ≤ c) :
    Nat.factorial c * (weightSet m c).card < (m + c) ^ c := by
  rw [lem_V_c_card, ← Nat.descFactorial_eq_factorial_mul_choose]
  have hlt_base : m + c - 1 < m + c := by omega
  have h1 : (m + c - 1).descFactorial c ≤ (m + c - 1) ^ c :=
    Nat.descFactorial_le_pow _ _
  have h2 : (m + c - 1) ^ c < (m + c) ^ c :=
    Nat.pow_lt_pow_left hlt_base (by omega)
  exact lt_of_le_of_lt h1 h2

/-! ### Pairings, widths, and balls $B_{\tilde{\mathbf{v}}, t}$ -/

/-- A pairing between $\mathbf{u}, \mathbf{v} \in V_c$ is a multiset of pairs whose left
projection is `toMultiset u` and whose right projection is `toMultiset v`. -/
def IsPairing {m : ℕ} (u v : Fin m → ℕ) (P : Multiset (Fin m × Fin m)) : Prop :=
  P.map Prod.fst = toMultiset u ∧ P.map Prod.snd = toMultiset v

/-- Unfolding `Papers.arxiv_2501_19125.IsPairing`. -/
theorem isPairing_iff {m : ℕ} (u v : Fin m → ℕ) (P : Multiset (Fin m × Fin m)) :
    IsPairing u v P ↔ P.map Prod.fst = toMultiset u ∧ P.map Prod.snd = toMultiset v :=
  Iff.rfl

theorem IsPairing.symm {m : ℕ} {u v : Fin m → ℕ} {P : Multiset (Fin m × Fin m)}
    (hP : IsPairing u v P) :
    IsPairing v u (P.map Prod.swap) := by
  refine ⟨?_, ?_⟩
  · simpa [Multiset.map_map, Function.comp_def] using hP.2
  · simpa [Multiset.map_map, Function.comp_def] using hP.1

theorem IsPairing.card_eq {m : ℕ} {u v : Fin m → ℕ} {P : Multiset (Fin m × Fin m)}
    (hP : IsPairing u v P) : P.card = tupleWeight u := by
  have hc := congrArg Multiset.card hP.1
  simpa using hc

/-- Existence of a pairing between `u` and `v` of width at most `w`. -/
def HasBoundedPairing {m : ℕ} (w : ℕ) (u v : Fin m → ℕ) : Prop :=
  ∃ P : Multiset (Fin m × Fin m), IsPairing u v P ∧ ∀ p ∈ P, circDist p.1 p.2 ≤ w

/-- Unfolding `Papers.arxiv_2501_19125.HasBoundedPairing`. -/
theorem hasBoundedPairing_iff {m : ℕ} (w : ℕ) (u v : Fin m → ℕ) :
    HasBoundedPairing w u v ↔
      ∃ P : Multiset (Fin m × Fin m), IsPairing u v P ∧ ∀ p ∈ P, circDist p.1 p.2 ≤ w :=
  Iff.rfl

/-- Existence of a pairing between `u` and `v` with width strictly less than `t / 2`
(i.e. `2 * circDist p.1 p.2 < t`), matching the literal definition in `arXiv:2501.19125v1`. -/
def HasStrictHalfPairing {m : ℕ} (t : ℕ) (u v : Fin m → ℕ) : Prop :=
  ∃ P : Multiset (Fin m × Fin m), IsPairing u v P ∧ ∀ p ∈ P, 2 * circDist p.1 p.2 < t

private lemma exists_perm_map_eq {α β : Type*} (f : α → β) :
    ∀ {l : List α} {m : List β}, List.Perm m (l.map f) →
      ∃ l', List.Perm l' l ∧ l'.map f = m
  | l, [], h => by
    have hl : l.map f = [] := h.symm.eq_nil
    have hl0 : l = [] := List.map_eq_nil_iff.mp hl
    subst hl0
    exact ⟨[], List.Perm.refl [], rfl⟩
  | l, b :: ms, h => by
    classical
    have hb : b ∈ l.map f := h.subset List.mem_cons_self
    rw [List.mem_map] at hb
    obtain ⟨a, ha, hfa⟩ := hb
    have hperm : List.Perm (b :: ms) ((a :: l.erase a).map f) :=
      h.trans ((List.perm_cons_erase ha).map f)
    have hcons : List.Perm (b :: ms) (b :: (l.erase a).map f) := by
      simpa [List.map_cons, hfa] using hperm
    have hms : List.Perm ms ((l.erase a).map f) := (List.perm_cons b).mp hcons
    obtain ⟨l', hl'_perm, hl'_map⟩ := exists_perm_map_eq f hms
    refine ⟨a :: l', ?_, by simp [hfa, hl'_map]⟩
    exact (List.Perm.cons a hl'_perm).trans (List.perm_cons_erase ha).symm

private lemma zipWith_pair_map_fst {α β : Type*} :
    ∀ {l₁ : List (α × β)} {l₂ : List (α × β)}, l₁.length = l₂.length →
      (List.zipWith (fun p q ↦ (p.1, q.1)) l₁ l₂).map Prod.fst = l₁.map Prod.fst
  | [], [], _ => rfl
  | _ :: l₁, _ :: l₂, hlen => by
    simp only [List.zipWith_cons_cons, List.map_cons]
    congr 1
    exact zipWith_pair_map_fst (by simpa using hlen)

private lemma zipWith_pair_map_snd {α β : Type*} :
    ∀ {l₁ : List (α × β)} {l₂ : List (α × β)}, l₁.length = l₂.length →
      (List.zipWith (fun p q ↦ (p.1, q.1)) l₁ l₂).map Prod.snd = l₂.map Prod.fst
  | [], [], _ => rfl
  | _ :: l₁, _ :: l₂, hlen => by
    simp only [List.zipWith_cons_cons, List.map_cons]
    congr 1
    exact zipWith_pair_map_snd (by simpa using hlen)

private lemma mem_zipWith_pair {α β : Type*} :
    ∀ {l₁ l₂ : List (α × β)}, l₁.map Prod.snd = l₂.map Prod.snd →
      ∀ x ∈ List.zipWith (fun p q ↦ (p.1, q.1)) l₁ l₂,
        ∃ p ∈ l₁, ∃ q ∈ l₂, p.2 = q.2 ∧ x = (p.1, q.1)
  | [], [], _, x, hx => by simp at hx
  | _ :: _, [], h, _, _ => by simp at h
  | [], _ :: _, h, _, _ => by simp at h
  | p :: l₁, q :: l₂, h, x, hx => by
    simp only [List.map_cons, List.cons.injEq] at h
    simp only [List.zipWith_cons_cons, List.mem_cons] at hx
    rcases hx with rfl | hx'
    · exact ⟨p, List.mem_cons_self, q, List.mem_cons_self, h.1, rfl⟩
    · obtain ⟨p', hp', q', hq', heq, rfl⟩ := mem_zipWith_pair h.2 x hx'
      exact ⟨p', List.mem_cons_of_mem _ hp', q', List.mem_cons_of_mem _ hq', heq, rfl⟩

/-- Triangle-inequality composition for bounded pairings: if `u` pairs with `z` within `w₁`
and `v` pairs with `z` within `w₂`, then `u` pairs with `v` within `w₁ + w₂`. -/
theorem hasBoundedPairing_trans {m w₁ w₂ : ℕ} {u v z : Fin m → ℕ}
    (hu : HasBoundedPairing w₁ u z) (hv : HasBoundedPairing w₂ v z) :
    HasBoundedPairing (w₁ + w₂) u v := by
  obtain ⟨P₁, hP₁, hP₁_w⟩ := hu
  obtain ⟨P₂, hP₂, hP₂_w⟩ := hv
  obtain ⟨l₁, rfl⟩ := Quotient.exists_rep P₁
  obtain ⟨l₂, rfl⟩ := Quotient.exists_rep P₂
  have hsnd : List.Perm (l₁.map Prod.snd) (l₂.map Prod.snd) := by
    rw [← Multiset.coe_eq_coe]
    change (Multiset.ofList l₁).map Prod.snd = (Multiset.ofList l₂).map Prod.snd
    exact hP₁.2.trans hP₂.2.symm
  obtain ⟨l₂', hl₂'_perm, hl₂'_map⟩ := exists_perm_map_eq Prod.snd hsnd
  have hlen : l₁.length = l₂'.length := by
    have hm := congrArg List.length hl₂'_map
    simpa [List.length_map] using hm.symm
  let l := List.zipWith (fun p q ↦ (p.1, q.1)) l₁ l₂'
  refine ⟨(l : Multiset (Fin m × Fin m)), ⟨?_, ?_⟩, ?_⟩
  · change (Multiset.ofList (l.map Prod.fst)) = toMultiset u
    rw [zipWith_pair_map_fst hlen]
    exact hP₁.1
  · change (Multiset.ofList (l.map Prod.snd)) = toMultiset v
    rw [zipWith_pair_map_snd hlen]
    have hperm_fst : List.Perm (l₂'.map Prod.fst) (l₂.map Prod.fst) := hl₂'_perm.map Prod.fst
    exact (Multiset.coe_eq_coe.mpr hperm_fst).trans hP₂.1
  · intro x hx
    change x ∈ l at hx
    obtain ⟨p, hp, q, hq, hpq, rfl⟩ := mem_zipWith_pair hl₂'_map.symm x hx
    have h1 : circDist p.1 p.2 ≤ w₁ := hP₁_w p (by simpa using hp)
    have h2 : circDist q.1 q.2 ≤ w₂ := hP₂_w q (by
      change q ∈ (l₂ : Multiset (Fin m × Fin m))
      exact hl₂'_perm.subset hq)
    calc
      circDist p.1 q.1 ≤ circDist p.1 p.2 + circDist p.2 q.1 := circDist_triangle _ _ _
      _ = circDist p.1 p.2 + circDist q.1 q.2 := by rw [hpq, circDist_comm q.2 q.1]
      _ ≤ w₁ + w₂ := Nat.add_le_add h1 h2

private lemma mod2_sum_of_pairing {m w : ℕ} {u v : Fin m → ℕ} {P : Multiset (Fin m × Fin m)}
    (hP : IsPairing u v P) (hw : ∀ p ∈ P, circDist p.1 p.2 ≤ w) :
    ∃ x : Fin m → ZMod 2,
      circulantTwoMatrix m *ᵥ x = tupleModTwo u + tupleModTwo v ∧ hammingNorm x ≤ P.card * w := by
  have hstep : ∀ Q : Multiset (Fin m × Fin m), (∀ p ∈ Q, circDist p.1 p.2 ≤ w) →
      ∃ x : Fin m → ZMod 2,
        (∀ i : Fin m, (circulantTwoMatrix m *ᵥ x) i =
          ((Multiset.count i (Q.map Prod.fst) + Multiset.count i (Q.map Prod.snd) : ℕ) :
            ZMod 2)) ∧
        hammingNorm x ≤ Q.card * w := by
    intro Q hQ
    induction Q using Multiset.induction_on with
    | empty =>
      refine ⟨0, fun i ↦ ?_, by simp⟩
      simp
    | @cons p Q ih =>
      have hp : circDist p.1 p.2 ≤ w := hQ p (Multiset.mem_cons_self _ _)
      have hQ' : ∀ q ∈ Q, circDist q.1 q.2 ≤ w :=
        fun q hq ↦ hQ q (Multiset.mem_cons_of_mem hq)
      obtain ⟨x', hx'_eq, hx'_norm⟩ := ih hQ'
      obtain ⟨x₀, hx₀_eq, hx₀_norm⟩ := circDist_mulVec_circulantTwoMatrix p.1 p.2
      refine ⟨x₀ + x', fun i ↦ ?_, ?_⟩
      · have hlin : circulantTwoMatrix m *ᵥ (x₀ + x') =
            circulantTwoMatrix m *ᵥ x₀ + circulantTwoMatrix m *ᵥ x' :=
          Matrix.mulVec_add _ _ _
        rw [hlin, Pi.add_apply, hx₀_eq, Pi.add_apply, hx'_eq]
        simp only [Multiset.map_cons, Multiset.count_cons]
        have hsingle : ∀ a : Fin m,
            ((Pi.single a (1 : ZMod 2) : Fin m → ZMod 2) i) =
              ((if i = a then 1 else 0 : ℕ) : ZMod 2) := by
          intro a
          by_cases hai : i = a
          · subst hai; simp
          · simp [hai]
        rw [hsingle p.1, hsingle p.2]
        push_cast
        ring
      · calc
          hammingNorm (x₀ + x') ≤ hammingNorm x₀ + hammingNorm x' := TauCeti.hammingNorm_add_le _ _
          _ ≤ w + Q.card * w := Nat.add_le_add (hx₀_norm ▸ hp) hx'_norm
          _ = (p ::ₘ Q).card * w := by simp [Nat.succ_mul, Nat.add_comm]
  obtain ⟨x, hx_eq, hx_norm⟩ := hstep P hw
  refine ⟨x, ?_, hx_norm⟩
  ext i
  rw [hx_eq i, hP.1, hP.2, count_toMultiset, count_toMultiset, Nat.cast_add]
  rfl

/-- The strict metric ball $B_{\tilde{\mathbf{v}}, t} \subseteq V_c$ of `arXiv:2501.19125v1`
using pairing width strictly less than $t / 2$. -/
noncomputable def pairingStrictBall (m t : ℕ) (v : Fin m → ℕ) : Finset (Fin m → ℕ) :=
  by
    classical
    exact (weightSet m (tupleWeight v)).filter (HasStrictHalfPairing t v)

/-- The repaired metric ball $B_{\tilde{\mathbf{v}}, t}^{\le} \subseteq V_c$ using pairing width
at most $t / 2$ (i.e. $2 \ell(i - j) \le t$). -/
noncomputable def pairingBall (m t : ℕ) (v : Fin m → ℕ) : Finset (Fin m → ℕ) :=
  by
    classical
    exact (weightSet m (tupleWeight v)).filter (HasBoundedPairing (t / 2) v)

@[simp]
theorem mem_pairingStrictBall {m t : ℕ} {v u : Fin m → ℕ} :
    u ∈ pairingStrictBall m t v ↔ tupleWeight u = tupleWeight v ∧ HasStrictHalfPairing t v u := by
  classical
  simp [pairingStrictBall]

@[simp]
theorem mem_pairingBall {m t : ℕ} {v u : Fin m → ℕ} :
    u ∈ pairingBall m t v ↔ tupleWeight u = tupleWeight v ∧ HasBoundedPairing (t / 2) v u := by
  classical
  simp [pairingBall]

theorem pairingStrictBall_subset_pairingBall (m t : ℕ) (v : Fin m → ℕ) :
    pairingStrictBall m t v ⊆ pairingBall m t v := by
  intro u hu
  rw [mem_pairingStrictBall] at hu
  rw [mem_pairingBall]
  refine ⟨hu.1, ?_⟩
  obtain ⟨P, hP, hPw⟩ := hu.2
  exact ⟨P, hP, fun p hp ↦ by have hp_lt := hPw p hp; omega⟩

theorem pairingBall_subset_weightSet (m t : ℕ) (v : Fin m → ℕ) :
    pairingBall m t v ⊆ weightSet m (tupleWeight v) := by
  intro u hu
  rw [mem_pairingBall] at hu
  exact mem_weightSet_iff.mpr hu.1

/-! ### Built-in quasi-collisions and Lemma 2 -/

/-- A vector `v : Fin m → ℕ` has `k` built-in quasi-colliding pairs of tolerance `t` if its
multisupport contains `k` disjoint pairs `(i, j)` with `circDist i j ≤ t`. -/
def HasBuiltinPairs {m : ℕ} (t k : ℕ) (v : Fin m → ℕ) : Prop :=
  ∃ Q : Multiset (Fin m × Fin m),
    Q.card = k ∧ (∀ p ∈ Q, circDist p.1 p.2 ≤ t) ∧
    Q.map Prod.fst + Q.map Prod.snd ≤ toMultiset v

/-- Unfolding `Papers.arxiv_2501_19125.HasBuiltinPairs`. -/
theorem hasBuiltinPairs_iff {m : ℕ} (t k : ℕ) (v : Fin m → ℕ) :
    HasBuiltinPairs t k v ↔
      ∃ Q : Multiset (Fin m × Fin m),
        Q.card = k ∧ (∀ p ∈ Q, circDist p.1 p.2 ≤ t) ∧
        Q.map Prod.fst + Q.map Prod.snd ≤ toMultiset v :=
  Iff.rfl

/-- Canonical chosen multiset of `k` built-in quasi-colliding pairs for `v`. -/
noncomputable def chosenBuiltinPairs {m : ℕ} (t k : ℕ) (v : Fin m → ℕ)
    (hv : HasBuiltinPairs t k v) : Multiset (Fin m × Fin m) :=
  Classical.choose hv

theorem chosenBuiltinPairs_card {m : ℕ} {t k : ℕ} {v : Fin m → ℕ}
    (hv : HasBuiltinPairs t k v) : (chosenBuiltinPairs t k v hv).card = k :=
  (Classical.choose_spec hv).1

theorem chosenBuiltinPairs_dist {m : ℕ} {t k : ℕ} {v : Fin m → ℕ}
    (hv : HasBuiltinPairs t k v) :
    ∀ p ∈ chosenBuiltinPairs t k v hv, circDist p.1 p.2 ≤ t :=
  (Classical.choose_spec hv).2.1

theorem chosenBuiltinPairs_le {m : ℕ} {t k : ℕ} {v : Fin m → ℕ}
    (hv : HasBuiltinPairs t k v) :
    (chosenBuiltinPairs t k v hv).map Prod.fst + (chosenBuiltinPairs t k v hv).map Prod.snd ≤
      toMultiset v :=
  (Classical.choose_spec hv).2.2

/-- The reduced $m$-tuple $\tilde{\mathbf{v}} = \mathbf{v} - \mathbf{x}$ obtained by removing
`k` built-in quasi-colliding pairs from `v`. -/
noncomputable def reducedTuple {m : ℕ} (t k : ℕ) (v : Fin m → ℕ)
    (hv : HasBuiltinPairs t k v) : Fin m → ℕ :=
  fun i ↦ Multiset.count i
    (toMultiset v -
      ((chosenBuiltinPairs t k v hv).map Prod.fst + (chosenBuiltinPairs t k v hv).map Prod.snd))

/-- Defining equation for `Papers.arxiv_2501_19125.reducedTuple`. -/
theorem reducedTuple_def {m : ℕ} (t k : ℕ) (v : Fin m → ℕ) (hv : HasBuiltinPairs t k v) :
    reducedTuple t k v hv = fun i ↦ Multiset.count i
      (toMultiset v -
        ((chosenBuiltinPairs t k v hv).map Prod.fst +
          (chosenBuiltinPairs t k v hv).map Prod.snd)) :=
  rfl

@[simp]
theorem toMultiset_reducedTuple {m : ℕ} (t k : ℕ) (v : Fin m → ℕ)
    (hv : HasBuiltinPairs t k v) :
    toMultiset (reducedTuple t k v hv) =
      toMultiset v -
        ((chosenBuiltinPairs t k v hv).map Prod.fst +
          (chosenBuiltinPairs t k v hv).map Prod.snd) := by
  ext i
  simp [reducedTuple_def]

theorem tupleWeight_reducedTuple {m : ℕ} (t k : ℕ) (v : Fin m → ℕ)
    (hv : HasBuiltinPairs t k v) :
    tupleWeight (reducedTuple t k v hv) = tupleWeight v - 2 * k := by
  rw [← card_toMultiset, toMultiset_reducedTuple,
    Multiset.card_sub (chosenBuiltinPairs_le hv), card_toMultiset, Multiset.card_add,
    Multiset.card_map, Multiset.card_map, chosenBuiltinPairs_card hv]
  omega

private lemma mulVec_reducedTuple_diff {m : ℕ} (t k : ℕ) (v : Fin m → ℕ)
    (hv : HasBuiltinPairs t k v) :
    ∃ x : Fin m → ZMod 2,
      circulantTwoMatrix m *ᵥ x = tupleModTwo v + tupleModTwo (reducedTuple t k v hv) ∧
        hammingNorm x ≤ t * k := by
  let Q := chosenBuiltinPairs t k v hv
  let rem := reducedTuple t k v hv
  have hQ_sub : Q.map Prod.fst + Q.map Prod.snd ≤ toMultiset v := chosenBuiltinPairs_le hv
  have hadd : toMultiset rem + (Q.map Prod.fst + Q.map Prod.snd) = toMultiset v := by
    rw [toMultiset_reducedTuple]
    exact tsub_add_cancel_of_le hQ_sub
  let q₁ : Fin m → ℕ := fun i ↦ Multiset.count i (Q.map Prod.fst)
  let q₂ : Fin m → ℕ := fun i ↦ Multiset.count i (Q.map Prod.snd)
  have hP : IsPairing q₁ q₂ Q := by
    refine ⟨?_, ?_⟩
    · ext i; simp [q₁]
    · ext i; simp [q₂]
  have hQ_dist : ∀ p ∈ Q, circDist p.1 p.2 ≤ t := chosenBuiltinPairs_dist hv
  obtain ⟨x, hx_eq, hx_norm⟩ := mod2_sum_of_pairing hP hQ_dist
  refine ⟨x, ?_, ?_⟩
  · have hv_eq : v = rem + q₁ + q₂ := by
      apply toMultiset_injective
      rw [toMultiset_add, toMultiset_add, ← hadd, add_assoc]
      congr 1
      ext i
      simp [q₁, q₂]
    rw [hx_eq]
    conv_rhs => lhs; rw [hv_eq]
    ext i
    simp only [tupleModTwo_apply, Pi.add_apply, Nat.cast_add]
    have hrem : (rem i : ZMod 2) + (rem i : ZMod 2) = 0 := CharTwo.add_self_eq_zero _
    rw [show (rem i : ZMod 2) + (q₁ i : ZMod 2) + (q₂ i : ZMod 2) + (rem i : ZMod 2) =
        (q₁ i : ZMod 2) + (q₂ i : ZMod 2) + ((rem i : ZMod 2) + (rem i : ZMod 2)) by ring,
      hrem, add_zero]
  · rw [chosenBuiltinPairs_card hv] at hx_norm
    rwa [Nat.mul_comm]

/-- **Lemma 2, subset form**: if two distinct $(k + 1)$-element
column subsets `S₁ ≠ S₂` of $\mathbf{M}$ both admit `k` built-in quasi-colliding pairs and their
reduced metric balls intersect nontrivially, then `structuredLDPCCode hm M` has a nonzero
codeword of Hamming weight at most `2 * (k + 1) + t * (k + 1) * r`. -/
theorem lem_metric_argument_of_subsets {n m r t k : ℕ} (hm : m ≤ n)
    {M : Matrix (Fin m) (Fin (n - m)) (ZMod 2)} (hM : IsStructuredLDPCMatrix M r)
    {S₁ S₂ : Finset (Fin (n - m))} (hS₁ : S₁.card = k + 1) (hS₂ : S₂.card = k + 1)
    (hne : S₁ ≠ S₂)
    (hu : HasBuiltinPairs t k (colIntSum M S₁)) (hv : HasBuiltinPairs t k (colIntSum M S₂))
    (hinter : (pairingBall m t (reducedTuple t k (colIntSum M S₁) hu) ∩
      pairingBall m t (reducedTuple t k (colIntSum M S₂) hv)).Nonempty) :
    ∃ w ∈ structuredLDPCCode hm M,
      w ≠ 0 ∧ hammingNorm w ≤ 2 * (k + 1) + t * (k + 1) * r := by
  obtain ⟨z, hz⟩ := hinter
  rw [Finset.mem_inter, mem_pairingBall, mem_pairingBall] at hz
  obtain ⟨⟨_, hzu⟩, ⟨_, hzv⟩⟩ := hz
  have hz_pair : HasBoundedPairing (t / 2 + t / 2)
      (reducedTuple t k (colIntSum M S₁) hu)
      (reducedTuple t k (colIntSum M S₂) hv) :=
    hasBoundedPairing_trans hzu hzv
  obtain ⟨P, hP, hPw⟩ := hz_pair
  have hPw_t : ∀ p ∈ P, circDist p.1 p.2 ≤ t := fun p hp ↦ by
    have hp_le := hPw p hp
    omega
  obtain ⟨xP, hxP_eq, hxP_norm⟩ := mod2_sum_of_pairing hP hPw_t
  obtain ⟨x₁, hx₁_eq, hx₁_norm⟩ := mulVec_reducedTuple_diff t k (colIntSum M S₁) hu
  obtain ⟨x₂, hx₂_eq, hx₂_norm⟩ := mulVec_reducedTuple_diff t k (colIntSum M S₂) hv
  let xC := x₁ + x₂ + xP
  let xM := indicatorWord (n - m) S₁ + indicatorWord (n - m) S₂
  have hxC_mul : circulantTwoMatrix m *ᵥ xC = M *ᵥ xM := by
    calc
      circulantTwoMatrix m *ᵥ (x₁ + x₂ + xP)
          = circulantTwoMatrix m *ᵥ x₁ + circulantTwoMatrix m *ᵥ x₂ +
              circulantTwoMatrix m *ᵥ xP := by
        simp only [Matrix.mulVec_add, add_assoc]
      _ = (tupleModTwo (colIntSum M S₁) +
              tupleModTwo (reducedTuple t k (colIntSum M S₁) hu)) +
            (tupleModTwo (colIntSum M S₂) +
              tupleModTwo (reducedTuple t k (colIntSum M S₂) hv)) +
            (tupleModTwo (reducedTuple t k (colIntSum M S₁) hu) +
              tupleModTwo (reducedTuple t k (colIntSum M S₂) hv)) := by
        rw [hx₁_eq, hx₂_eq, hxP_eq]
      _ = tupleModTwo (colIntSum M S₁) + tupleModTwo (colIntSum M S₂) := by
        ext i
        simp only [Pi.add_apply]
        ring_nf
        have h2 : (2 : ZMod 2) = 0 := rfl
        simp [h2]
      _ = M *ᵥ xM := by
        rw [tupleModTwo_colIntSum, tupleModTwo_colIntSum, Matrix.mulVec_add]
  have hxM_ne : xM ≠ 0 := by
    intro h0
    apply hne
    ext j
    have hj := congrFun h0 j
    simp only [xM, Pi.add_apply, Pi.zero_apply, indicatorWord_apply] at hj
    by_cases h1 : j ∈ S₁ <;> by_cases h2 : j ∈ S₂ <;> simp [h1, h2] at hj ⊢
  have hxM_norm : hammingNorm xM ≤ 2 * (k + 1) := by
    calc
      hammingNorm (indicatorWord (n - m) S₁ + indicatorWord (n - m) S₂)
          ≤ hammingNorm (indicatorWord (n - m) S₁) +
              hammingNorm (indicatorWord (n - m) S₂) := TauCeti.hammingNorm_add_le _ _
      _ = S₁.card + S₂.card := by simp
      _ = 2 * (k + 1) := by rw [hS₁, hS₂]; ring
  have hP_card : P.card = (k + 1) * r - 2 * k := by
    rw [hP.card_eq, tupleWeight_reducedTuple, tupleWeight_colIntSum hM.2.2.2, hS₁]
  have h2k_le : 2 * k ≤ (k + 1) * r := by
    have hr := hM.2.1
    nlinarith
  have hxP_norm' : hammingNorm xP ≤ t * ((k + 1) * r - 2 * k) := by
    calc
      hammingNorm xP ≤ P.card * t := hxP_norm
      _ = t * ((k + 1) * r - 2 * k) := by rw [hP_card, Nat.mul_comm]
  have hxC_norm : hammingNorm xC ≤ t * (k + 1) * r := by
    calc
      hammingNorm (x₁ + x₂ + xP) ≤ hammingNorm (x₁ + x₂) + hammingNorm xP :=
        TauCeti.hammingNorm_add_le _ _
      _ ≤ (hammingNorm x₁ + hammingNorm x₂) + hammingNorm xP :=
        Nat.add_le_add_right (TauCeti.hammingNorm_add_le _ _) _
      _ ≤ (t * k + t * k) + t * ((k + 1) * r - 2 * k) :=
        Nat.add_le_add (Nat.add_le_add hx₁_norm hx₂_norm) hxP_norm'
      _ = t * (2 * k + ((k + 1) * r - 2 * k)) := by ring
      _ = t * ((k + 1) * r) := by rw [Nat.add_sub_cancel' h2k_le]
      _ = t * (k + 1) * r := by ring
  refine ⟨splitToWord hm xC xM, ?_, splitToWord_ne_zero_of_right hm xC hxM_ne, ?_⟩
  · rw [structuredLDPCCode_def, splitToWord_mem_checkedBy_iff]
    exact hxC_mul
  · rw [hammingNorm_splitToWord]
    omega

/-- **Lemma 2, vector form**: if two distinct vectors
`u ≠ v` are $\mathbb{Z}$-sums of $(k + 1)$-element column subsets of $\mathbf{M}$ with `k`
built-in quasi-colliding pairs and intersecting reduced metric balls, there is a nonzero
codeword of Hamming weight at most `2 * (k + 1) + t * (k + 1) * r`. -/
theorem lem_metric_argument {n m r t k : ℕ} (hm : m ≤ n)
    {M : Matrix (Fin m) (Fin (n - m)) (ZMod 2)} (hM : IsStructuredLDPCMatrix M r)
    {u v : Fin m → ℕ} {S₁ S₂ : Finset (Fin (n - m))}
    (hS₁ : S₁.card = k + 1) (hS₂ : S₂.card = k + 1)
    (hu_eq : u = colIntSum M S₁) (hv_eq : v = colIntSum M S₂) (huv : u ≠ v)
    (hu : HasBuiltinPairs t k u) (hv : HasBuiltinPairs t k v)
    (hinter : (pairingBall m t (reducedTuple t k u hu) ∩
      pairingBall m t (reducedTuple t k v hv)).Nonempty) :
    ∃ w ∈ structuredLDPCCode hm M,
      w ≠ 0 ∧ hammingNorm w ≤ 2 * (k + 1) + t * (k + 1) * r := by
  subst hu_eq hv_eq
  have hne : S₁ ≠ S₂ := fun h ↦ huv (by rw [h])
  exact lem_metric_argument_of_subsets hm hM hS₁ hS₂ hne hu hv hinter

/-! ### General multiset-ball volume lower bound and Lemma 4 -/

private noncomputable def multisetImageBall {α : Type*} [DecidableEq α] {c : ℕ}
    (A : Fin c → Finset α) : Finset (Sym α c) :=
  ((Finset.univ : Finset (Fin c)).pi fun i ↦ A i).image
    fun f ↦ Sym.mk (Multiset.ofList (List.ofFn fun i ↦ f i (Finset.mem_univ i))) (by simp)

private lemma mem_multisetImageBall_iff {α : Type*} [DecidableEq α] {c : ℕ}
    (A : Fin c → Finset α) (s : Sym α c) :
    s ∈ multisetImageBall A ↔
      ∃ f : Fin c → α, (∀ i, f i ∈ A i) ∧
        (s : Multiset α) = Multiset.ofList (List.ofFn f) := by
  rw [multisetImageBall, Finset.mem_image]
  constructor
  · rintro ⟨f, hf, rfl⟩
    refine ⟨fun i ↦ f i (Finset.mem_univ i), fun i ↦ ?_, rfl⟩
    exact Finset.mem_pi.mp hf i (Finset.mem_univ i)
  · rintro ⟨f, hf, hs⟩
    refine ⟨fun i _ ↦ f i, Finset.mem_pi.mpr fun i _ ↦ hf i, ?_⟩
    apply Sym.ext
    simpa [Sym.mk] using hs.symm

private lemma card_multisetImageBall_aux {α : Type*} [DecidableEq α] :
    ∀ (N c K : ℕ), c + K = N → ∀ (A : Fin c → Finset α),
      (∀ i, K ≤ (A i).card) → (K + c - 1).choose c ≤ (multisetImageBall A).card
  | _, 0, _, _, A, _ => by
    have h0 : (Sym.nil : Sym α 0) ∈ multisetImageBall A := by
      rw [mem_multisetImageBall_iff]
      exact ⟨Fin.elim0, fun i ↦ Fin.elim0 i, by simp⟩
    have hpos : 0 < (multisetImageBall A).card := Finset.card_pos.mpr ⟨_, h0⟩
    simpa using hpos
  | _, _ + 1, 0, _, _, _ => by
    simp
  | N, c + 1, K + 1, hN, A, hA => by
    have hpos0 : 0 < (A 0).card := lt_of_lt_of_le (by omega) (hA 0)
    obtain ⟨z, hz0⟩ := Finset.card_pos.mp hpos0
    let A_tail : Fin c → Finset α := fun i ↦ A i.succ
    have hA_tail : ∀ i, K + 1 ≤ (A_tail i).card := fun i ↦ hA i.succ
    have ih1 := card_multisetImageBall_aux (c + (K + 1)) c (K + 1) rfl A_tail hA_tail
    let A_erase : Fin (c + 1) → Finset α := fun i ↦ (A i).erase z
    have hA_erase : ∀ i, K ≤ (A_erase i).card := fun i ↦ by
      have hAi := hA i
      have her := Finset.pred_card_le_card_erase (s := A i) (a := z)
      dsimp [A_erase]
      omega
    have ih2 := card_multisetImageBall_aux ((c + 1) + K) (c + 1) K rfl A_erase hA_erase
    let B₁ : Finset (Sym α (c + 1)) :=
      (multisetImageBall A_tail).image (fun s ↦ z ::ₛ s)
    let B₂ : Finset (Sym α (c + 1)) := multisetImageBall A_erase
    have hB₁_sub : B₁ ⊆ multisetImageBall A := by
      intro s hs
      rw [Finset.mem_image] at hs
      obtain ⟨s', hs', rfl⟩ := hs
      rw [mem_multisetImageBall_iff] at hs' ⊢
      obtain ⟨f, hf, hs'⟩ := hs'
      refine ⟨Fin.cons z f, ?_, ?_⟩
      · intro i
        refine Fin.cases ?_ (fun j ↦ ?_) i
        · simpa using hz0
        · simpa [A_tail] using hf j
      · rw [Sym.coe_cons, hs']
        simp [List.ofFn_succ]
    have hB₂_sub : B₂ ⊆ multisetImageBall A := by
      intro s hs
      rw [mem_multisetImageBall_iff] at hs ⊢
      obtain ⟨f, hf, hs⟩ := hs
      exact ⟨f, fun i ↦ Finset.erase_subset z (A i) (hf i), hs⟩
    have hdisj : Disjoint B₁ B₂ := by
      rw [Finset.disjoint_left]
      intro s hs₁ hs₂
      rw [Finset.mem_image] at hs₁
      obtain ⟨s', _, rfl⟩ := hs₁
      rw [mem_multisetImageBall_iff] at hs₂
      obtain ⟨f, hf, hEq⟩ := hs₂
      have hz_mem : z ∈ (z ::ₛ s' : Multiset α) := Multiset.mem_cons_self z _
      rw [hEq, Multiset.mem_coe, List.mem_ofFn] at hz_mem
      obtain ⟨i, hi⟩ := hz_mem
      have hfi := hf i
      rw [hi] at hfi
      exact (Finset.mem_erase.mp hfi).1 rfl
    have hB₁_card : B₁.card = (multisetImageBall A_tail).card :=
      Finset.card_image_of_injective _ fun s₁ s₂ h ↦ (Sym.cons_inj_right z s₁ s₂).mp h
    have hsum : B₁.card + B₂.card ≤ (multisetImageBall A).card := by
      rw [← Finset.card_union_of_disjoint hdisj]
      exact Finset.card_le_card (Finset.union_subset hB₁_sub hB₂_sub)
    calc
      ((K + 1) + (c + 1) - 1).choose (c + 1)
          = (K + c + 1).choose (c + 1) := by congr 1; omega
      _ = (K + c).choose c + (K + c).choose (c + 1) := Nat.choose_succ_succ (K + c) c
      _ ≤ (multisetImageBall A_tail).card + (multisetImageBall A_erase).card := by
        have h1 : (K + c).choose c = (K + 1 + c - 1).choose c := by congr 1; omega
        have h2 : (K + c).choose (c + 1) = (K + (c + 1) - 1).choose (c + 1) := rfl
        rw [h1, h2]
        exact Nat.add_le_add ih1 ih2
      _ = B₁.card + B₂.card := by rw [hB₁_card]
      _ ≤ (multisetImageBall A).card := hsum

private theorem card_multisetImageBall {α : Type*} [DecidableEq α] {c K : ℕ}
    (A : Fin c → Finset α) (hA : ∀ i, K ≤ (A i).card) :
    (K + c - 1).choose c ≤ (multisetImageBall A).card :=
  card_multisetImageBall_aux (c + K) c K rfl A hA

/-- The closed circular ball $\{ j \in \mathrm{Fin}\, m \mid \ell(j - i) \le r \}$. -/
def circClosedBall (m : ℕ) (i : Fin m) (rad : ℕ) : Finset (Fin m) :=
  Finset.univ.filter fun j ↦ circDist i j ≤ rad

/-- Defining equation for `Papers.arxiv_2501_19125.circClosedBall`. -/
theorem circClosedBall_def (m : ℕ) (i : Fin m) (rad : ℕ) :
    circClosedBall m i rad = Finset.univ.filter fun j ↦ circDist i j ≤ rad :=
  rfl

@[simp]
theorem mem_circClosedBall {m : ℕ} {i j : Fin m} {rad : ℕ} :
    j ∈ circClosedBall m i rad ↔ circDist i j ≤ rad := by
  simp [circClosedBall]

private lemma card_circClosedBall_ge {m t : ℕ} (ht : t ≤ m) (i : Fin m) :
    t ≤ (circClosedBall m i (t / 2)).card := by
  have hm : 0 < m := Fin.pos i
  have : NeZero m := ⟨hm.ne'⟩
  by_cases hm_small : m ≤ 2 * (t / 2) + 1
  · have huniv : circClosedBall m i (t / 2) = Finset.univ := by
      ext j
      simp only [mem_circClosedBall, Finset.mem_univ, iff_true]
      have h2 := two_mul_circDist_le i j
      omega
    rw [huniv, Finset.card_univ, Fintype.card_fin]
    exact ht
  · have hm_gt : 2 * (t / 2) + 1 < m := Nat.lt_of_not_ge hm_small
    let s : ℕ := t / 2
    let f : Fin (2 * s + 1) → Fin m := fun d ↦
      i + ⟨d.1, by omega⟩ - ⟨s, by omega⟩
    have hf_inj : Function.Injective f := by
      intro d₁ d₂ hd
      have h1 : (⟨d₁.1, by omega⟩ : Fin m) = ⟨d₂.1, by omega⟩ := by
        dsimp [f] at hd
        exact add_left_cancel (sub_left_injective hd)
      have hval : (⟨d₁.1, by omega⟩ : Fin m).1 = (⟨d₂.1, by omega⟩ : Fin m).1 :=
        congrArg Fin.val h1
      exact Fin.ext hval
    have hf_mem : ∀ d : Fin (2 * s + 1), f d ∈ circClosedBall m i s := by
      intro d
      rw [mem_circClosedBall]
      dsimp [f]
      by_cases hds : s ≤ d.1
      · have hdiff : f d - i = ⟨d.1 - s, by omega⟩ := by
          dsimp [f]
          have hsub : i + ⟨d.1, by omega⟩ - ⟨s, by omega⟩ - i =
              ⟨d.1, by omega⟩ - ⟨s, by omega⟩ := by abel
          rw [hsub]
          ext
          exact Fin.sub_val_of_le hds
        have hdist_le : circDist i (f d) ≤ (f d - i).val := by
          rw [circDist_comm, circDist_def]
          exact Nat.min_le_left _ _
        rw [hdiff] at hdist_le
        exact hdist_le.trans (by dsimp; omega)
      · have hsd : d.1 ≤ s := Nat.le_of_not_ge hds
        have hdiff : i - f d = ⟨s - d.1, by omega⟩ := by
          dsimp [f]
          have hsub : i - (i + ⟨d.1, by omega⟩ - ⟨s, by omega⟩) =
              ⟨s, by omega⟩ - ⟨d.1, by omega⟩ := by abel
          rw [hsub]
          ext
          exact Fin.sub_val_of_le hsd
        have hdist_le : circDist i (f d) ≤ (i - f d).val := by
          rw [circDist_def]
          exact Nat.min_le_left _ _
        rw [hdiff] at hdist_le
        exact hdist_le.trans (by dsimp; omega)
    have hsub : Finset.univ.map ⟨f, hf_inj⟩ ⊆ circClosedBall m i s := by
      intro j hj
      rw [Finset.mem_map] at hj
      obtain ⟨d, _, rfl⟩ := hj
      exact hf_mem d
    calc
      t ≤ 2 * s + 1 := by omega
      _ = (Finset.univ.map ⟨f, hf_inj⟩).card := by rw [Finset.card_map, Finset.card_fin]
      _ ≤ (circClosedBall m i s).card := Finset.card_le_card hsub

/-- **Lemma 4, repaired binomial bound**: for $t \le m$ and
$\tilde{\mathbf{v}} \in V_c$, the repaired ball `pairingBall m t v` has cardinality at least
$\binom{t + c - 1}{c}$. -/
theorem lem_B_v_t_choose {m c t : ℕ} (ht : t ≤ m) {v : Fin m → ℕ} (hv : v ∈ weightSet m c) :
    (t + c - 1).choose c ≤ (pairingBall m t v).card := by
  have hwt : tupleWeight v = c := mem_weightSet_iff.mp hv
  obtain ⟨s, rfl⟩ : ∃ s : Sym (Fin m) c, symToTuple s = v := by
    refine ⟨⟨toMultiset v, by rw [card_toMultiset, hwt]⟩, ?_⟩
    ext i
    simp [symToTuple]
  let l : List (Fin m) := (s : Multiset (Fin m)).toList
  have hl_len : l.length = c := by
    rw [Multiset.length_toList, Sym.card_coe]
  have hl_mset : Multiset.ofList l = (s : Multiset (Fin m)) := Multiset.coe_toList _
  let x : Fin c → Fin m := fun i ↦ l[i.1]'(by rw [hl_len]; exact i.2)
  have hx_mset : Multiset.ofList (List.ofFn x) = toMultiset (symToTuple s) := by
    rw [toMultiset_symToTuple, ← hl_mset]
    congr 1
    apply List.ext_getElem (by simp [hl_len])
    intro i hi₁ hi₂
    simp [x]
  let A : Fin c → Finset (Fin m) := fun i ↦ circClosedBall m (x i) (t / 2)
  have hA : ∀ i, t ≤ (A i).card := fun i ↦ card_circClosedBall_ge ht (x i)
  have hcard_ball := card_multisetImageBall A hA
  have hinj : ∀ s' ∈ multisetImageBall A, symToTuple s' ∈ pairingBall m t (symToTuple s) := by
    intro s' hs'
    rw [mem_multisetImageBall_iff] at hs'
    obtain ⟨f, hf, hs'eq⟩ := hs'
    rw [mem_pairingBall]
    refine ⟨by rw [tupleWeight_symToTuple, tupleWeight_symToTuple], ?_⟩
    let P : Multiset (Fin m × Fin m) := Multiset.ofList (List.ofFn fun i : Fin c ↦ (x i, f i))
    refine ⟨P, ⟨?_, ?_⟩, ?_⟩
    · change Multiset.map Prod.fst (Multiset.ofList (List.ofFn fun i ↦ (x i, f i))) =
          toMultiset (symToTuple s)
      rw [show Multiset.ofList (List.ofFn fun i ↦ (x i, f i)) =
          ((List.ofFn fun i ↦ (x i, f i) : List (Fin m × Fin m)) : Multiset (Fin m × Fin m))
          from rfl, Multiset.map_coe, List.map_ofFn]
      exact hx_mset
    · change Multiset.map Prod.snd (Multiset.ofList (List.ofFn fun i ↦ (x i, f i))) =
          toMultiset (symToTuple s')
      rw [show Multiset.ofList (List.ofFn fun i ↦ (x i, f i)) =
          ((List.ofFn fun i ↦ (x i, f i) : List (Fin m × Fin m)) : Multiset (Fin m × Fin m))
          from rfl, Multiset.map_coe, List.map_ofFn, toMultiset_symToTuple]
      exact hs'eq.symm
    · intro p hp
      change p ∈ List.ofFn (fun i : Fin c ↦ (x i, f i)) at hp
      rw [List.mem_ofFn] at hp
      obtain ⟨i, rfl⟩ := hp
      have hfi := hf i
      rw [mem_circClosedBall] at hfi
      exact hfi
  have himage : (multisetImageBall A).image symToTuple ⊆ pairingBall m t (symToTuple s) := by
    intro u hu
    rw [Finset.mem_image] at hu
    obtain ⟨s', hs', rfl⟩ := hu
    exact hinj s' hs'
  calc
    (t + c - 1).choose c ≤ (multisetImageBall A).card := hcard_ball
    _ = ((multisetImageBall A).image symToTuple).card :=
      (Finset.card_image_of_injective _ symToTuple_injective).symm
    _ ≤ (pairingBall m t (symToTuple s)).card := Finset.card_le_card himage

/-- **Lemma 4, repaired factorial bound**: for $t \le m$ and
$\tilde{\mathbf{v}} \in V_c$, $t^c \le c! \, |B_{\tilde{\mathbf{v}}, t}^{\le}|$ in
$\mathbb{N}$. -/
theorem lem_B_v_t {m c t : ℕ} (ht : t ≤ m) {v : Fin m → ℕ} (hv : v ∈ weightSet m c) :
    t ^ c ≤ Nat.factorial c * (pairingBall m t v).card := by
  have h1 : t ^ c ≤ (t + c - 1).descFactorial c := by
    by_cases hc : c = 0
    · subst hc; simp
    · by_cases ht0 : t = 0
      · subst ht0
        rw [zero_pow hc]
        exact Nat.zero_le _
      · have hsub : t ≤ (t + c - 1) + 1 - c := by omega
        calc
          t ^ c ≤ ((t + c - 1) + 1 - c) ^ c := Nat.pow_le_pow_left hsub c
          _ ≤ (t + c - 1).descFactorial c := Nat.pow_sub_le_descFactorial (t + c - 1) c
  calc
    t ^ c ≤ (t + c - 1).descFactorial c := h1
    _ = Nat.factorial c * (t + c - 1).choose c := Nat.descFactorial_eq_factorial_mul_choose _ _
    _ ≤ Nat.factorial c * (pairingBall m t v).card :=
      Nat.mul_le_mul_left _ (lem_B_v_t_choose ht hv)

/-- Real-valued statement of **Lemma 4** (repaired): for $t \le m$ and
$\tilde{\mathbf{v}} \in V_c$, $|B_{\tilde{\mathbf{v}}, t}^{\le}| \ge \frac{t^c}{c!}$. -/
theorem lem_B_v_t_real {m c t : ℕ} (ht : t ≤ m) {v : Fin m → ℕ} (hv : v ∈ weightSet m c) :
    ((t : ℝ) ^ c) / (Nat.factorial c : ℝ) ≤ ((pairingBall m t v).card : ℝ) := by
  rw [div_le_iff₀ (by exact_mod_cast Nat.factorial_pos c)]
  have hnat := lem_B_v_t ht hv
  have hr : ((t : ℝ) ^ c) ≤ ((pairingBall m t v).card : ℝ) * (Nat.factorial c : ℝ) := by
    have hr' : (t : ℕ) ^ c ≤ Nat.factorial c * (pairingBall m t v).card := hnat
    have hr'' : ((t : ℝ) ^ c) ≤ ((Nat.factorial c : ℝ) * ((pairingBall m t v).card : ℝ)) := by
      exact_mod_cast hr'
    simpa [mul_comm] using hr''
  exact hr

end Papers.arxiv_2501_19125
