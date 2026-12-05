module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryota Inagaki, Tanya Khovanova, Austin Luo,
   "Permutation-based Strategies for Labeled Chip-Firing on $k$-ary Trees", arXiv:2503.09577,
   https://arxiv.org/abs/2503.09577, DOI: https://doi.org/10.46298/dmtcs.16108. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ChipFiring.DirectedConfluence
public import PaperLib.Combinatorics.Derangements.Excedance
public import PaperLib.GroupTheory.Perm.LehmerCode
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Order.PiLex
public import TauCeti.Data.Finset.Inversions

import Mathlib.Data.Finset.Sort

/-!
# Core Definitions for Permutation-Based Labeled Chip-Firing on $k$-ary Trees

Canonical carriers, definitions, and basic API lemmas for Sections 1–5 of
`Inagaki_Khovanova_Luo_dmtcs-episciences.tex` (`arXiv:2503.09577`):

1. **Infinite rooted directed $k$-ary tree (`sec:definitions`)**: `kAryTreeDigraph k` on
   `List (Fin k)` with finite out-neighborhoods of cardinality `k` and vertex-layer index
   `v.length + 1`.
2. **Unlabeled chip-firing on $k$-ary trees (`sec:unlabeled`)**: `unlabeledInitConfig` and
   `unlabeledStableConfig`.
3. **Labeled chip-firing on $k$-ary trees (`sec:labeled`)**: `LabeledConfig`, `initLabeledConfig`,
   `CanFireLabeled`, `fireLabeled`, `IsLegalLabeledSeq`, `runLabeledSeq`, `IsStableLabeled`,
   together with commutativity of disjoint-tuple firings at a vertex.
4. **MSB-first base-$k$ digit encoding**: `msbDigitEquiv` (built on `finFunctionFinEquiv` and
   `Fin.revPerm`), `msbDigit`, positional sum identities, and the exact order-isomorphism with
   `Lex (Fin n → Fin k)`.
5. **Permutation-based strategies and statistics (`def:maindef`, `sec:bundling`, `sec:inversions`,
   `sec:descents`)**: `permTupleFun`, `permTuple`, `layerMoves`, `permStrategy`, `stablePerm`
   ($\mathcal{C}_{k,n,w}$), `revComplementPerm` ($B(w)$), `invCount` ($I(k,n,w)$), `lehmerDom`
   ($w \preceq w'$), `lehmerSupport` ($\mathrm{supp}(c_w)$), `paperDescentSet`, and `desCount`
   ($D(k,n,w)$).

## Main declarations

- `kAryTreeDigraph`, `kAryTreeDigraph_outNeighborSet_finite`, `kAryTreeDigraph_outNeighborSet_ncard`
- `unlabeledInitConfig`, `unlabeledStableConfig`
- `LabeledConfig`, `initLabeledConfig`, `CanFireLabeled`, `fireLabeled`, `IsLegalLabeledSeq`,
  `runLabeledSeq`, `IsStableLabeled`, `fireLabeled_comm_disjoint`
- `msbDigitEquiv`, `msbDigit`, `msbDigitEquiv_lt_iff`, `lt_iff_lex_msbDigit`
- `stablePerm`, `permTupleFun`, `permTuple`, `layerMoves`, `permStrategy`, `revComplementPerm`,
  `invCount`, `lehmerDom`, `lehmerSupport`, `paperDescentSet`, `desCount`

## Source correspondence

- `Inagaki_Khovanova_Luo_dmtcs-episciences.tex` (`arXiv:2503.09577`):
  - `\label{sec:definitions}`: `kAryTreeDigraph`.
  - `\label{sec:unlabeled}`: `unlabeledInitConfig`, `unlabeledStableConfig`.
  - `\label{sec:labeled}`: `LabeledConfig`, `initLabeledConfig`, `CanFireLabeled`, `fireLabeled`,
    `IsLegalLabeledSeq`, `runLabeledSeq`, `IsStableLabeled`, `fireLabeled_comm_disjoint`.
  - `\label{def:maindef}`, `\label{sec:bundling}`: `msbDigitEquiv`, `msbDigit`, `permTuple`,
    `permStrategy`, `stablePerm`, `revComplementPerm`.
  - `\label{sec:inversions}`, `\label{sec:descents}`: `invCount`, `lehmerDom`, `lehmerSupport`,
    `paperDescentSet`, `desCount`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2503_09577

/-! ### 1. Infinite Rooted Directed $k$-ary Tree -/

section KAryTree

/-- The infinite rooted directed $k$-ary tree on traversal strings `List (Fin k)`, where `u` has
an arc to `u ++ [a]` for each `a : Fin k`. The root `[]` lies on layer `1`, and `v` lies on
layer `v.length + 1`. -/
def kAryTreeDigraph (k : ℕ) : Digraph (List (Fin k)) where
  Adj u v := ∃ a : Fin k, v = u ++ [a]

theorem kAryTreeDigraph_def (k : ℕ) :
    kAryTreeDigraph k = ⟨fun u v ↦ ∃ a : Fin k, v = u ++ [a]⟩ := by
  rfl

@[simp, grind =]
theorem kAryTreeDigraph_adj (k : ℕ) (u v : List (Fin k)) :
    (kAryTreeDigraph k).Adj u v ↔ ∃ a : Fin k, v = u ++ [a] := by
  rfl

theorem kAryTreeDigraph_outNeighborSet (k : ℕ) (u : List (Fin k)) :
    (kAryTreeDigraph k).outNeighborSet u = Set.range (fun a : Fin k ↦ u ++ [a]) := by
  ext v
  simp [Digraph.mem_outNeighborSet_iff, eq_comm]

theorem kAryTreeDigraph_outNeighborSet_finite (k : ℕ) (u : List (Fin k)) :
    ((kAryTreeDigraph k).outNeighborSet u).Finite := by
  rw [kAryTreeDigraph_outNeighborSet]
  exact Set.finite_range _

theorem kAryTreeDigraph_outNeighborSet_ncard (k : ℕ) (u : List (Fin k)) :
    ((kAryTreeDigraph k).outNeighborSet u).ncard = k := by
  rw [kAryTreeDigraph_outNeighborSet]
  have hinj : Function.Injective (fun a : Fin k ↦ u ++ [a]) := fun a b h ↦ by
    simpa using h
  rw [← Set.image_univ, Set.ncard_image_of_injective _ hinj, Set.ncard_univ, Nat.card_fin]

/-- Initial unlabeled chip configuration placing `k ^ n` chips at the root `[]` and `0` elsewhere.
-/
def unlabeledInitConfig (k n : ℕ) (v : List (Fin k)) : ℕ :=
  by classical exact if v = [] then k ^ n else 0

theorem unlabeledInitConfig_def (k n : ℕ) :
    unlabeledInitConfig k n = fun v ↦ by classical exact if v = [] then k ^ n else 0 := by
  rfl

@[simp]
theorem unlabeledInitConfig_nil (k n : ℕ) : unlabeledInitConfig k n [] = k ^ n := by
  classical simp [unlabeledInitConfig]

@[simp]
theorem unlabeledInitConfig_ne_nil (k n : ℕ) {v : List (Fin k)} (hv : v ≠ []) :
    unlabeledInitConfig k n v = 0 := by
  classical simp [unlabeledInitConfig, hv]

/-- Target stable unlabeled configuration placing `1` chip at every vertex on layer `n + 1`
(`v.length = n`) and `0` elsewhere. -/
def unlabeledStableConfig (k n : ℕ) (v : List (Fin k)) : ℕ :=
  if v.length = n then 1 else 0

theorem unlabeledStableConfig_def (k n : ℕ) :
    unlabeledStableConfig k n = fun v ↦ if v.length = n then 1 else 0 := by
  rfl

@[simp]
theorem unlabeledStableConfig_apply_eq (k n : ℕ) {v : List (Fin k)} (hv : v.length = n) :
    unlabeledStableConfig k n v = 1 := by
  simp [unlabeledStableConfig, hv]

@[simp]
theorem unlabeledStableConfig_apply_ne (k n : ℕ) {v : List (Fin k)} (hv : v.length ≠ n) :
    unlabeledStableConfig k n v = 0 := by
  simp [unlabeledStableConfig, hv]

theorem isStableUnlabeledConfig_unlabeledStableConfig {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    (kAryTreeDigraph k).IsStableUnlabeledConfig (kAryTreeDigraph_outNeighborSet_finite k)
      (unlabeledStableConfig k n) := by
  rw [Digraph.isStableUnlabeledConfig_iff]
  intro v hv
  rw [Digraph.canUnlabeledFire_iff, kAryTreeDigraph_outNeighborSet_ncard] at hv
  rcases hv with ⟨_, hle⟩
  by_cases hlen : v.length = n
  · simp [unlabeledStableConfig, hlen] at hle; omega
  · simp [unlabeledStableConfig, hlen] at hle; omega

end KAryTree

/-! ### 2. MSB-First Base-$k$ Digit Representation -/

section Digits

/-- Canonical MSB-first base-$k$ encoding `(Fin n → Fin k) ≃ Fin (k ^ n)`, built by reversing
indices in `finFunctionFinEquiv` so index `0` is the most significant digit (`k ^ (n - 1)`). -/
def msbDigitEquiv (k n : ℕ) : (Fin n → Fin k) ≃ Fin (k ^ n) :=
  (Equiv.piCongrLeft' (fun _ ↦ Fin k) Fin.revPerm).trans finFunctionFinEquiv

/-- Extract the `i`-th most significant base-$k$ digit of `c : Fin (k ^ n)`. -/
def msbDigit (k n : ℕ) (c : Fin (k ^ n)) (i : Fin n) : Fin k :=
  (msbDigitEquiv k n).symm c i

theorem msbDigitEquiv_symm_apply (k n : ℕ) (c : Fin (k ^ n)) (i : Fin n) :
    (msbDigitEquiv k n).symm c i = msbDigit k n c i := by
  rfl

@[simp, grind =]
theorem msbDigit_msbDigitEquiv (k n : ℕ) (f : Fin n → Fin k) (i : Fin n) :
    msbDigit k n (msbDigitEquiv k n f) i = f i := by
  simp [msbDigit]

@[simp, grind =]
theorem msbDigitEquiv_msbDigit (k n : ℕ) (c : Fin (k ^ n)) :
    msbDigitEquiv k n (msbDigit k n c) = c := by
  exact (msbDigitEquiv k n).apply_symm_apply c

theorem msbDigit_injective (k n : ℕ) : Function.Injective (msbDigit k n) := by
  intro c₁ c₂ h
  have := congrArg (msbDigitEquiv k n) h
  simpa using this

@[simp]
theorem msbDigit_inj (k n : ℕ) {c₁ c₂ : Fin (k ^ n)} :
    msbDigit k n c₁ = msbDigit k n c₂ ↔ c₁ = c₂ :=
  (msbDigit_injective k n).eq_iff

theorem msbDigit_eq_iff (k n : ℕ) (c : Fin (k ^ n)) (f : Fin n → Fin k) :
    msbDigit k n c = f ↔ c = msbDigitEquiv k n f := by
  constructor
  · intro h; subst h; simp
  · intro h; subst h; ext i; simp

theorem val_msbDigitEquiv (k n : ℕ) (f : Fin n → Fin k) :
    (msbDigitEquiv k n f).val = ∑ i : Fin n, (f i).val * k ^ (n - 1 - i.val) := by
  rw [msbDigitEquiv, Equiv.trans_apply, finFunctionFinEquiv_apply]
  change (∑ i : Fin n, ((f (Fin.rev i)).val * k ^ i.val)) =
      ∑ i : Fin n, (f i).val * k ^ (n - 1 - i.val)
  rw [← Equiv.sum_comp Fin.revPerm (fun j : Fin n ↦ (f j).val * k ^ (n - 1 - j.val))]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Fin.revPerm_apply, Fin.val_rev]
  congr 2
  omega

theorem val_eq_sum_msbDigit (k n : ℕ) (c : Fin (k ^ n)) :
    c.val = ∑ i : Fin n, (msbDigit k n c i).val * k ^ (n - 1 - i.val) := by
  conv_lhs => rw [← msbDigitEquiv_msbDigit k n c]
  exact val_msbDigitEquiv k n (msbDigit k n c)

private lemma sum_msb_suffix_lt {k n : ℕ} (f : Fin n → Fin k) (i : Fin n) :
    (∑ j ∈ Finset.univ.filter fun j : Fin n ↦ i < j, (f j).val * k ^ (n - 1 - j.val)) <
      k ^ (n - 1 - i.val) := by
  have hle : ∀ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j),
      (f j).val * k ^ (n - 1 - j.val) ≤ (k - 1) * k ^ (n - 1 - j.val) := fun j _ ↦
    Nat.mul_le_mul_right _ (Nat.le_pred_of_lt (f j).isLt)
  have hsum_le := Finset.sum_le_sum hle
  have hbij : (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j), (k - 1) * k ^ (n - 1 - j.val)) =
      ∑ m ∈ Finset.range (n - 1 - i.val), (k - 1) * k ^ m := by
    refine Finset.sum_bij (fun j _ ↦ n - 1 - j.val) ?_ ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at hj
      simp only [Finset.mem_range]; omega
    · intro j₁ hj₁ j₂ hj₂ heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at hj₁ hj₂
      exact Fin.ext (by omega)
    · intro m hm
      simp only [Finset.mem_range] at hm
      refine ⟨⟨n - 1 - m, by omega⟩, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]; omega
      · dsimp; omega
    · intro _ _; rfl
  have hgeo : ∀ r : ℕ, (∑ m ∈ Finset.range r, (k - 1) * k ^ m) + 1 = k ^ r := by
    intro r
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Finset.sum_range_succ]
      rcases k with _ | k'
      · exact (f i).elim0
      · have hk_sub : k' + 1 - 1 = k' := Nat.add_sub_cancel k' 1
        rw [hk_sub] at ih ⊢
        rw [pow_succ']
        nlinarith
  have hgeo_i := hgeo (n - 1 - i.val)
  omega

private lemma msbDigitEquiv_val_split {k n : ℕ} (h : Fin n → Fin k) (i : Fin n) :
    (msbDigitEquiv k n h).val =
      (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j < i),
        (h j).val * k ^ (n - 1 - j.val)) +
      (h i).val * k ^ (n - 1 - i.val) +
      ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j),
        (h j).val * k ^ (n - 1 - j.val) := by
  rw [val_msbDigitEquiv]
  have h1 := Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin n ↦ j < i)
    (fun j ↦ (h j).val * k ^ (n - 1 - j.val))
  have h2 := Finset.sum_filter_add_sum_filter_not
    (Finset.univ.filter fun j : Fin n ↦ ¬ j < i) (fun j : Fin n ↦ j = i)
    (fun j ↦ (h j).val * k ^ (n - 1 - j.val))
  have heq_i :
      (Finset.univ.filter (fun j : Fin n ↦ ¬ j < i)).filter (fun j ↦ j = i) = {i} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨And.right, fun hj ↦ ⟨hj ▸ lt_irrefl i, hj⟩⟩
  have hgt_i : (Finset.univ.filter (fun j : Fin n ↦ ¬ j < i)).filter (fun j ↦ ¬ j = i) =
      Finset.univ.filter (fun j : Fin n ↦ i < j) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  rw [heq_i, hgt_i, Finset.sum_singleton] at h2
  omega

/-- Strict order on `(Fin n → Fin k)` under `msbDigitEquiv` coincides with lexicographic order
`Lex (Fin n → Fin k)` (MSD at index `0`). -/
theorem msbDigitEquiv_lt_iff {k n : ℕ} {f g : Fin n → Fin k} :
    msbDigitEquiv k n f < msbDigitEquiv k n g ↔ toLex f < toLex g := by
  constructor
  · intro hlt
    by_contra hnot
    rcases eq_or_lt_of_le (not_lt.mp hnot) with heq | hgt
    · have hfg : f = g := (Equiv.injective toLex) heq.symm
      subst hfg; exact lt_irrefl _ hlt
    · obtain ⟨i, hprefix, hgi⟩ := (show Pi.Lex (· < ·) (· < ·) g f from hgt)
      have hpref_sum :
          (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j < i),
            (f j).val * k ^ (n - 1 - j.val)) =
          ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j < i),
            (g j).val * k ^ (n - 1 - j.val) := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [hprefix j (Finset.mem_filter.mp hj).2]
      have hfval := msbDigitEquiv_val_split f i
      have hgval := msbDigitEquiv_val_split g i
      have hsuf_g := sum_msb_suffix_lt g i
      have hpow : (g i).val * k ^ (n - 1 - i.val) + k ^ (n - 1 - i.val) ≤
          (f i).val * k ^ (n - 1 - i.val) := by
        have h1 : (g i).val + 1 ≤ (f i).val := hgi
        have h2 := Nat.mul_le_mul_right (k ^ (n - 1 - i.val)) h1
        rwa [Nat.add_one_mul] at h2
      have hlt_val : (msbDigitEquiv k n f).val < (msbDigitEquiv k n g).val := hlt
      omega
  · intro hlt
    obtain ⟨i, hprefix, hfi⟩ := (show Pi.Lex (· < ·) (· < ·) f g from hlt)
    have hpref_sum :
        (∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j < i),
          (f j).val * k ^ (n - 1 - j.val)) =
        ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j < i),
          (g j).val * k ^ (n - 1 - j.val) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [hprefix j (Finset.mem_filter.mp hj).2]
    have hfval := msbDigitEquiv_val_split f i
    have hgval := msbDigitEquiv_val_split g i
    have hsuf_f := sum_msb_suffix_lt f i
    have hpow : (f i).val * k ^ (n - 1 - i.val) + k ^ (n - 1 - i.val) ≤
        (g i).val * k ^ (n - 1 - i.val) := by
      have h1 : (f i).val + 1 ≤ (g i).val := hfi
      have h2 := Nat.mul_le_mul_right (k ^ (n - 1 - i.val)) h1
      rwa [Nat.add_one_mul] at h2
    change (msbDigitEquiv k n f).val < (msbDigitEquiv k n g).val
    omega

theorem lt_iff_lex_msbDigit {k n : ℕ} {c₁ c₂ : Fin (k ^ n)} :
    c₁ < c₂ ↔ toLex (msbDigit k n c₁) < toLex (msbDigit k n c₂) := by
  conv_lhs => rw [← msbDigitEquiv_msbDigit k n c₁, ← msbDigitEquiv_msbDigit k n c₂]
  exact msbDigitEquiv_lt_iff

end Digits

/-! ### 3. Labeled Chip-Firing on $k$-ary Trees -/

section LabeledChipFiring

/-- A labeled chip configuration on the $k$-ary tree assigns to each vertex a finite set of chip
labels in `Fin (k ^ n)`. -/
abbrev LabeledConfig (k n : ℕ) : Type := List (Fin k) → Finset (Fin (k ^ n))

/-- Initial labeled configuration with all `k ^ n` chips `{0, ..., k ^ n - 1}` at the root `[]`.
-/
def initLabeledConfig (k n : ℕ) : LabeledConfig k n :=
  fun v ↦ if v = [] then Finset.univ else ∅

theorem initLabeledConfig_def (k n : ℕ) :
    initLabeledConfig k n = fun v ↦ if v = [] then Finset.univ else ∅ := by
  rfl

@[simp]
theorem initLabeledConfig_nil (k n : ℕ) : initLabeledConfig k n [] = Finset.univ := by
  simp [initLabeledConfig]

@[simp]
theorem initLabeledConfig_ne_nil (k n : ℕ) {v : List (Fin k)} (hv : v ≠ []) :
    initLabeledConfig k n v = ∅ := by
  simp [initLabeledConfig, hv]

/-- A `k`-element finset `T` of chips at vertex `v` can fire in configuration `cfg` when
`T ⊆ cfg v` and `T.card = k`. -/
def CanFireLabeled {k n : ℕ} (cfg : LabeledConfig k n) (v : List (Fin k))
    (T : Finset (Fin (k ^ n))) : Prop :=
  T ⊆ cfg v ∧ T.card = k

@[simp, grind =]
theorem canFireLabeled_iff {k n : ℕ} (cfg : LabeledConfig k n) (v : List (Fin k))
    (T : Finset (Fin (k ^ n))) :
    CanFireLabeled cfg v T ↔ T ⊆ cfg v ∧ T.card = k := by
  rfl

/-- Fire a `k`-element finset `T` of labeled chips from vertex `v`: remove `T` from `v`, and for
each `j : Fin k` send the `j`-th smallest chip `T.orderEmbOfFin hT j` to child `v ++ [j]`. -/
noncomputable def fireLabeled {k n : ℕ} (cfg : LabeledConfig k n) (v : List (Fin k))
    (T : Finset (Fin (k ^ n))) : LabeledConfig k n :=
  if hT : T.card = k then
    fun w ↦
      (if w = v then cfg v \ T else cfg w) ∪
        ((Finset.univ.filter fun j : Fin k ↦ w = v ++ [j]).image (T.orderEmbOfFin hT))
  else
    cfg

@[simp]
theorem fireLabeled_apply_self {k n : ℕ} (cfg : LabeledConfig k n) (v : List (Fin k))
    {T : Finset (Fin (k ^ n))} (hT : T.card = k) :
    fireLabeled cfg v T v = cfg v \ T := by
  have hne : ∀ j : Fin k, v ≠ v ++ [j] := fun j h ↦ by
    have := congrArg List.length h; simp at this
  simp [fireLabeled, hT, hne]

@[simp]
theorem fireLabeled_apply_child {k n : ℕ} (cfg : LabeledConfig k n) (v : List (Fin k))
    {T : Finset (Fin (k ^ n))} (hT : T.card = k) (j : Fin k) :
    fireLabeled cfg v T (v ++ [j]) = insert (T.orderEmbOfFin hT j) (cfg (v ++ [j])) := by
  have hne : v ++ [j] ≠ v := fun h ↦ by
    have := congrArg List.length h; simp at this
  have hfilt : (Finset.univ.filter fun i : Fin k ↦ v ++ [j] = v ++ [i]) = {j} := by
    ext i; simp [eq_comm]
  simp only [fireLabeled, hT, dite_true, hne, ite_false, hfilt, Finset.image_singleton,
    Finset.union_singleton]

theorem fireLabeled_apply_other {k n : ℕ} (cfg : LabeledConfig k n) {v w : List (Fin k)}
    (T : Finset (Fin (k ^ n))) (hwv : w ≠ v) (hwc : ∀ j : Fin k, w ≠ v ++ [j]) :
    fireLabeled cfg v T w = cfg w := by
  by_cases hT : T.card = k
  · have hfilt : (Finset.univ.filter fun j : Fin k ↦ w = v ++ [j]) = ∅ := by
      ext j; simp [hwc j]
    simp [fireLabeled, hT, hwv, hfilt]
  · simp [fireLabeled, hT]

/-- Execute a finite sequence of labeled firing moves `(v, T)`. -/
noncomputable def runLabeledSeq {k n : ℕ} :
    LabeledConfig k n → List (List (Fin k) × Finset (Fin (k ^ n))) → LabeledConfig k n
  | cfg, [] => cfg
  | cfg, (v, T) :: L => runLabeledSeq (fireLabeled cfg v T) L

@[simp]
theorem runLabeledSeq_nil {k n : ℕ} (cfg : LabeledConfig k n) :
    runLabeledSeq cfg [] = cfg := by
  rfl

@[simp]
theorem runLabeledSeq_cons {k n : ℕ} (cfg : LabeledConfig k n) (v : List (Fin k))
    (T : Finset (Fin (k ^ n))) (L : List (List (Fin k) × Finset (Fin (k ^ n)))) :
    runLabeledSeq cfg ((v, T) :: L) = runLabeledSeq (fireLabeled cfg v T) L := by
  rfl

@[simp]
theorem runLabeledSeq_append {k n : ℕ} (cfg : LabeledConfig k n)
    (A B : List (List (Fin k) × Finset (Fin (k ^ n)))) :
    runLabeledSeq cfg (A ++ B) = runLabeledSeq (runLabeledSeq cfg A) B := by
  induction A generalizing cfg with
  | nil => simp
  | cons x A ih => cases x; simp [ih]

/-- Legality predicate for a sequence of labeled firing moves `(v, T)`. -/
def IsLegalLabeledSeq {k n : ℕ} :
    LabeledConfig k n → List (List (Fin k) × Finset (Fin (k ^ n))) → Prop
  | _, [] => True
  | cfg, (v, T) :: L => CanFireLabeled cfg v T ∧ IsLegalLabeledSeq (fireLabeled cfg v T) L

@[simp]
theorem isLegalLabeledSeq_nil {k n : ℕ} (cfg : LabeledConfig k n) :
    IsLegalLabeledSeq cfg [] ↔ True := by
  rfl

@[simp]
theorem isLegalLabeledSeq_cons {k n : ℕ} (cfg : LabeledConfig k n) (v : List (Fin k))
    (T : Finset (Fin (k ^ n))) (L : List (List (Fin k) × Finset (Fin (k ^ n)))) :
    IsLegalLabeledSeq cfg ((v, T) :: L) ↔
      CanFireLabeled cfg v T ∧ IsLegalLabeledSeq (fireLabeled cfg v T) L := by
  rfl

theorem isLegalLabeledSeq_append {k n : ℕ} (cfg : LabeledConfig k n)
    (A B : List (List (Fin k) × Finset (Fin (k ^ n)))) :
    IsLegalLabeledSeq cfg (A ++ B) ↔
      IsLegalLabeledSeq cfg A ∧ IsLegalLabeledSeq (runLabeledSeq cfg A) B := by
  induction A generalizing cfg with
  | nil => simp
  | cons x A ih => cases x; simp [ih, and_assoc]

/-- A labeled configuration is stable when every vertex holds strictly fewer than `k` chips. -/
def IsStableLabeled {k n : ℕ} (cfg : LabeledConfig k n) : Prop :=
  ∀ v : List (Fin k), (cfg v).card < k

@[simp, grind =]
theorem isStableLabeled_iff {k n : ℕ} (cfg : LabeledConfig k n) :
    IsStableLabeled cfg ↔ ∀ v : List (Fin k), (cfg v).card < k := by
  rfl

/-- Observation in Section 2.4: firing two disjoint `k`-element sets `T₁, T₂` at the same vertex
`v` commutes and yields the same distribution of chips to `v` and all its children. -/
theorem fireLabeled_comm_disjoint {k n : ℕ} (cfg : LabeledConfig k n) (v : List (Fin k))
    {T₁ T₂ : Finset (Fin (k ^ n))} (h₁ : T₁.card = k) (h₂ : T₂.card = k) :
    fireLabeled (fireLabeled cfg v T₁) v T₂ = fireLabeled (fireLabeled cfg v T₂) v T₁ := by
  funext w
  by_cases hwv : w = v
  · subst hwv
    rw [fireLabeled_apply_self _ w h₂, fireLabeled_apply_self _ w h₁,
      fireLabeled_apply_self _ w h₁, fireLabeled_apply_self _ w h₂]
    ext x
    simp only [Finset.mem_sdiff]
    tauto
  · by_cases hchild : ∃ j : Fin k, w = v ++ [j]
    · rcases hchild with ⟨j, rfl⟩
      simp only [fireLabeled_apply_child _ v h₂ j, fireLabeled_apply_child _ v h₁ j]
      exact Finset.insert_comm _ _ _
    · push Not at hchild
      rw [fireLabeled_apply_other _ T₂ hwv hchild, fireLabeled_apply_other _ T₁ hwv hchild,
        fireLabeled_apply_other _ T₁ hwv hchild, fireLabeled_apply_other _ T₂ hwv hchild]

end LabeledChipFiring

/-! ### 4. Permutation-Based Strategies and Statistics -/

section StrategiesAndStats

/-- The stable configuration permutation $\mathcal{C}_{k,n,w} \in S_{k^n}$ induced by strategy
$F_w$ (`w : Equiv.Perm (Fin n)`): at leaf `v : Fin (k ^ n)` with traversal string `t`, the chip
`c = stablePerm k n w v` satisfies `msbDigit k n c (w i) = msbDigit k n v i`. -/
def stablePerm (k n : ℕ) (w : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (k ^ n)) :=
  (msbDigitEquiv k n).symm.trans ((Equiv.piCongrLeft' (fun _ ↦ Fin k) w).trans (msbDigitEquiv k n))

@[simp, grind =]
theorem msbDigit_stablePerm (k n : ℕ) (w : Equiv.Perm (Fin n)) (v : Fin (k ^ n)) (j : Fin n) :
    msbDigit k n (stablePerm k n w v) j = msbDigit k n v (w.symm j) := by
  simp [stablePerm, msbDigit, Equiv.piCongrLeft'_apply]

theorem msbDigit_stablePerm_apply (k n : ℕ) (w : Equiv.Perm (Fin n)) (v : Fin (k ^ n))
    (i : Fin n) :
    msbDigit k n (stablePerm k n w v) (w i) = msbDigit k n v i := by
  simp

@[simp]
theorem msbDigit_stablePerm_symm (k n : ℕ) (w : Equiv.Perm (Fin n)) (c : Fin (k ^ n)) (i : Fin n) :
    msbDigit k n ((stablePerm k n w).symm c) i = msbDigit k n c (w i) := by
  have h := msbDigit_stablePerm_apply k n w ((stablePerm k n w).symm c) i
  simpa using h.symm

@[simp]
theorem stablePerm_one (k n : ℕ) : stablePerm k n 1 = 1 := by
  ext v : 1
  apply msbDigit_injective k n
  ext i
  rw [msbDigit_stablePerm]
  rfl

/-- The `d`-th chip inside the `k`-element firing tuple `permTuple k n w i v hv r`. -/
def permTupleFun (k n : ℕ) (w : Equiv.Perm (Fin n)) (i : Fin n) (v : List (Fin k))
    (hv : v.length = i.val) (r : Fin (n - 1 - i.val) → Fin k) (d : Fin k) : Fin (k ^ n) :=
  msbDigitEquiv k n fun pos : Fin n ↦
    let q := w.symm pos
    if hlt : q.val < i.val then v[q.val]'(by omega)
    else if heq : q.val = i.val then d
    else r ⟨q.val - (i.val + 1), by omega⟩

theorem msbDigit_permTupleFun_of_lt (k n : ℕ) (w : Equiv.Perm (Fin n)) (i : Fin n)
    (v : List (Fin k)) (hv : v.length = i.val) (r : Fin (n - 1 - i.val) → Fin k) (d : Fin k)
    {q : Fin n} (hq : q.val < i.val) :
    msbDigit k n (permTupleFun k n w i v hv r d) (w q) = v[q.val]'(by omega) := by
  simp only [permTupleFun, msbDigit_msbDigitEquiv, Equiv.symm_apply_apply]
  split_ifs
  rfl

@[simp]
theorem msbDigit_permTupleFun_self (k n : ℕ) (w : Equiv.Perm (Fin n)) (i : Fin n)
    (v : List (Fin k)) (hv : v.length = i.val) (r : Fin (n - 1 - i.val) → Fin k) (d : Fin k) :
    msbDigit k n (permTupleFun k n w i v hv r d) (w i) = d := by
  simp only [permTupleFun, msbDigit_msbDigitEquiv, Equiv.symm_apply_apply]
  split_ifs <;> first | rfl | omega

theorem msbDigit_permTupleFun_of_gt (k n : ℕ) (w : Equiv.Perm (Fin n)) (i : Fin n)
    (v : List (Fin k)) (hv : v.length = i.val) (r : Fin (n - 1 - i.val) → Fin k) (d : Fin k)
    {q : Fin n} (hq : i.val < q.val) :
    msbDigit k n (permTupleFun k n w i v hv r d) (w q) =
      r ⟨q.val - (i.val + 1), by omega⟩ := by
  simp only [permTupleFun, msbDigit_msbDigitEquiv, Equiv.symm_apply_apply]
  split_ifs <;> first | rfl | omega

theorem permTupleFun_strictMono (k n : ℕ) (w : Equiv.Perm (Fin n)) (i : Fin n)
    (v : List (Fin k)) (hv : v.length = i.val) (r : Fin (n - 1 - i.val) → Fin k) :
    StrictMono (permTupleFun k n w i v hv r) := by
  intro d₁ d₂ hd
  unfold permTupleFun
  rw [msbDigitEquiv_lt_iff]
  refine ⟨w i, ?_, ?_⟩
  · intro pos hpos
    have hne : w.symm pos ≠ i := fun h ↦ by
      have : pos = w i := by simp [← h]
      exact ne_of_lt hpos this
    have hneq : (w.symm pos).val ≠ i.val := fun h ↦ hne (Fin.ext h)
    change (if hlt : (w.symm pos).val < i.val then v[(w.symm pos).val]'(by omega)
      else if heq : (w.symm pos).val = i.val then d₁
      else r ⟨(w.symm pos).val - (i.val + 1), by omega⟩) =
      if hlt : (w.symm pos).val < i.val then v[(w.symm pos).val]'(by omega)
      else if heq : (w.symm pos).val = i.val then d₂
      else r ⟨(w.symm pos).val - (i.val + 1), by omega⟩
    split_ifs <;> rfl
  · simp [hd]

/-- The explicit `k`-element tuple of chips fired from layer-`i` vertex `v` (`v.length = i.val`)
under strategy $F_w$ for fixed outer-digit assignment `r : Fin (n - 1 - i.val) → Fin k`. -/
def permTuple (k n : ℕ) (w : Equiv.Perm (Fin n)) (i : Fin n) (v : List (Fin k))
    (hv : v.length = i.val) (r : Fin (n - 1 - i.val) → Fin k) : Finset (Fin (k ^ n)) :=
  Finset.univ.image (permTupleFun k n w i v hv r)

theorem permTuple_def (k n : ℕ) (w : Equiv.Perm (Fin n)) (i : Fin n) (v : List (Fin k))
    (hv : v.length = i.val) (r : Fin (n - 1 - i.val) → Fin k) :
    permTuple k n w i v hv r = Finset.univ.image (permTupleFun k n w i v hv r) := by
  rfl

@[simp]
theorem mem_permTuple_iff (k n : ℕ) (w : Equiv.Perm (Fin n)) (i : Fin n) (v : List (Fin k))
    (hv : v.length = i.val) (r : Fin (n - 1 - i.val) → Fin k) (c : Fin (k ^ n)) :
    c ∈ permTuple k n w i v hv r ↔
      ∃ d : Fin k, permTupleFun k n w i v hv r d = c := by
  simp [permTuple]

theorem card_permTuple (k n : ℕ) (w : Equiv.Perm (Fin n)) (i : Fin n) (v : List (Fin k))
    (hv : v.length = i.val) (r : Fin (n - 1 - i.val) → Fin k) :
    (permTuple k n w i v hv r).card = k := by
  rw [permTuple,
    Finset.card_image_of_injective _ (permTupleFun_strictMono k n w i v hv r).injective,
    Finset.card_fin]

@[simp]
theorem orderEmbOfFin_permTuple (k n : ℕ) (w : Equiv.Perm (Fin n)) (i : Fin n) (v : List (Fin k))
    (hv : v.length = i.val) (r : Fin (n - 1 - i.val) → Fin k) (j : Fin k) :
    (permTuple k n w i v hv r).orderEmbOfFin (card_permTuple k n w i v hv r) j =
      permTupleFun k n w i v hv r j := by
  let e : Fin k ↪o Fin (k ^ n) :=
    OrderEmbedding.ofStrictMono _ (permTupleFun_strictMono k n w i v hv r)
  have huniq : e = (permTuple k n w i v hv r).orderEmbOfFin (card_permTuple k n w i v hv r) :=
    Finset.orderEmbOfFin_unique' (card_permTuple k n w i v hv r) fun x ↦ by
      change permTupleFun k n w i v hv r x ∈ permTuple k n w i v hv r
      simp [permTuple]
  exact congrArg (fun emb : Fin k ↪o Fin (k ^ n) ↦ emb j) huniq.symm

/-- The list of firing moves `(v, T)` executed at layer `i` under strategy $F_w$. -/
noncomputable def layerMoves (k n : ℕ) (w : Equiv.Perm (Fin n)) (i : Fin n) :
    List (List (Fin k) × Finset (Fin (k ^ n))) :=
  (List.finRange (k ^ i.val)).flatMap fun idx ↦
    let v : List (Fin k) := List.ofFn (msbDigit k i.val idx)
    have hv : v.length = i.val := by simp [v]
    (List.finRange (k ^ (n - 1 - i.val))).map fun ridx ↦
      (v, permTuple k n w i v hv (msbDigit k (n - 1 - i.val) ridx))

theorem layerMoves_def (k n : ℕ) (w : Equiv.Perm (Fin n)) (i : Fin n) :
    layerMoves k n w i =
      (List.finRange (k ^ i.val)).flatMap fun idx ↦
        let v : List (Fin k) := List.ofFn (msbDigit k i.val idx)
        have hv : v.length = i.val := by simp [v]
        (List.finRange (k ^ (n - 1 - i.val))).map fun ridx ↦
          (v, permTuple k n w i v hv (msbDigit k (n - 1 - i.val) ridx)) := by
  rfl

/-- Explicit sequence of `k`-tuple labeled chip-firing moves realizing the permutation-based
strategy $F_w$ layer by layer from `i = 0` to `n - 1`. -/
noncomputable def permStrategy (k n : ℕ) (w : Equiv.Perm (Fin n)) :
    List (List (Fin k) × Finset (Fin (k ^ n))) :=
  (List.finRange n).flatMap (layerMoves k n w)

theorem permStrategy_def (k n : ℕ) (w : Equiv.Perm (Fin n)) :
    permStrategy k n w = (List.finRange n).flatMap (layerMoves k n w) := by
  rfl

/-- The bijection $B(w) = \mathrm{rev}(n + 1 - w)$ on `Equiv.Perm (Fin n)`:
`B(w)(i) = Fin.rev (w (Fin.rev i))`. -/
def revComplementPerm {n : ℕ} (w : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n) :=
  Fin.revPerm.permCongr w

@[simp, grind =]
theorem revComplementPerm_apply {n : ℕ} (w : Equiv.Perm (Fin n)) (i : Fin n) :
    revComplementPerm w i = Fin.rev (w (Fin.rev i)) := by
  simp [revComplementPerm]

theorem revComplementPerm_involutive (n : ℕ) :
    Function.Involutive (revComplementPerm (n := n)) := by
  intro w; ext i; simp

theorem revComplementPerm_bijective (n : ℕ) :
    Function.Bijective (revComplementPerm (n := n)) :=
  (revComplementPerm_involutive n).bijective

/-- Number of inversions $I(k, n, w)$ in the stable configuration $\mathcal{C}_{k,n,w}$. -/
def invCount (k n : ℕ) (w : Equiv.Perm (Fin n)) : ℕ :=
  (Finset.univ.inversions (stablePerm k n w)).card

theorem invCount_def (k n : ℕ) (w : Equiv.Perm (Fin n)) :
    invCount k n w = (Finset.univ.inversions (stablePerm k n w)).card := by
  rfl

/-- Entrywise Lehmer-code domination order $w \preceq w'$ (`∀ i, w.lehmerCode i ≤ w'.lehmerCode i`).
-/
def lehmerDom {n : ℕ} (w w' : Equiv.Perm (Fin n)) : Prop :=
  ∀ i : Fin n, w.lehmerCode i ≤ w'.lehmerCode i

@[simp, grind =]
theorem lehmerDom_iff {n : ℕ} (w w' : Equiv.Perm (Fin n)) :
    lehmerDom w w' ↔ ∀ i : Fin n, w.lehmerCode i ≤ w'.lehmerCode i := by
  rfl

/-- Support $\mathrm{supp}(c_w) = \{i \in \mathrm{Fin}\,n \mid 0 < (c_w)_i\}$ of the Lehmer code
of `w`. -/
def lehmerSupport {n : ℕ} (w : Equiv.Perm (Fin n)) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n ↦ 0 < w.lehmerCode i

theorem lehmerSupport_def {n : ℕ} (w : Equiv.Perm (Fin n)) :
    lehmerSupport w = Finset.univ.filter fun i : Fin n ↦ 0 < w.lehmerCode i := by
  rfl

@[simp, grind =]
theorem mem_lehmerSupport_iff {n : ℕ} (w : Equiv.Perm (Fin n)) (i : Fin n) :
    i ∈ lehmerSupport w ↔ 0 < w.lehmerCode i := by
  simp [lehmerSupport]

/-- The 1-indexed descent set `{i + 1 | i ∈ σ.descentSet}` used in Section 5 (`thm:DescentSets`).
-/
def paperDescentSet {N : ℕ} (σ : Equiv.Perm (Fin N)) : Finset ℕ :=
  σ.descentSet.image fun i : Fin N ↦ i.val + 1

theorem paperDescentSet_def {N : ℕ} (σ : Equiv.Perm (Fin N)) :
    paperDescentSet σ = σ.descentSet.image fun i : Fin N ↦ i.val + 1 := by
  rfl

@[simp, grind =]
theorem mem_paperDescentSet_iff {N : ℕ} (σ : Equiv.Perm (Fin N)) (m : ℕ) :
    m ∈ paperDescentSet σ ↔ ∃ h1 : 0 < m, ∃ hm : m < N,
      σ ⟨m, hm⟩ < σ ⟨m - 1, Nat.lt_trans (Nat.sub_lt h1 Nat.one_pos) hm⟩ := by
  simp only [paperDescentSet, Finset.mem_image, Equiv.Perm.mem_descentSet_iff,
    Equiv.Perm.isDescentAt_iff]
  constructor
  · rintro ⟨i, ⟨hi, hlt⟩, rfl⟩
    exact ⟨Nat.succ_pos i.val, hi, by simpa using hlt⟩
  · rintro ⟨h1, hm, hlt⟩
    let j : Fin N := ⟨m - 1, by omega⟩
    refine ⟨j, ⟨by dsimp [j]; omega, ?_⟩, by dsimp [j]; omega⟩
    convert hlt using 2
    ext; dsimp [j]; omega

theorem card_paperDescentSet {N : ℕ} (σ : Equiv.Perm (Fin N)) :
    (paperDescentSet σ).card = σ.descentCount := by
  rw [paperDescentSet, Finset.card_image_of_injective _ (fun _ _ h ↦ Fin.ext (by omega)),
    Equiv.Perm.descentCount_def]

/-- The number of descents $D(k, n, w)$ in the stable configuration $\mathcal{C}_{k,n,w}$. -/
def desCount (k n : ℕ) (w : Equiv.Perm (Fin n)) : ℕ :=
  (stablePerm k n w).descentCount

theorem desCount_def (k n : ℕ) (w : Equiv.Perm (Fin n)) :
    desCount k n w = (stablePerm k n w).descentCount := by
  rfl

end StrategiesAndStats

end Papers.arxiv_2503_09577
