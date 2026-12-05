module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jung-Chao Ban, Jyy-I Hong, Cheng-Yu Tsai,
   Yu-Liang Wu, "Projected Spread Models", arXiv:2501.01091, https://arxiv.org/abs/2501.01091.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.SymbolicDynamics.TreeShift
public import Mathlib.Algebra.FreeMonoid.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.Order.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.NormNum

/-!
# Tree Patterns, Spread Models, Block Codes, and Incidence Matrices

This module develops the foundational combinatorial infrastructure for topological and projected
spread models on the `d`-tree `FreeMonoid (Fin d)` from Section 2 of *Projected Spread Models*
(`arXiv:2501.01091`).

## Main declarations

* `Papers.arxiv_2501_01091.wordLen`, `sigmaShell`, `deltaLt`, `deltaLe`, `deltaAnnulus`, and
  `deltaAnnulusLe`: word length, depth shells `\Sigma^s`, balls `\Delta_n`, and annuli
  `\Delta_m^n` on `FreeMonoid (Fin d)`, reusing `SymbolicDynamics.FullShift.wordsOfLength` and
  `SymbolicDynamics.FullShift.wordsLt`.
* `Papers.arxiv_2501_01091.TreePattern`: prefix-closed finite `k`-patterns supported in
  `deltaLe d k` containing the root `1`, with computable `DecidableEq`, `Finite`, `truncate`,
  `subpattern`, `map`, and `occCount`.
* `Papers.arxiv_2501_01091.IsSpreadModel`, `RootInjective`, `RootBijective`, `inducedWalk`,
  `inducedInf`, and `inducedIter`: `m`-spread models (`1 <= m`), unique child-pattern lookup,
  induced infinite spread patterns `\tau_p^\infty`, and finite-depth approximations `\tau_p^n`.
* `Papers.arxiv_2501_01091.HasSpreadRate`, `HasProjectedSpreadRate`, `HasProjectedKSpreadRate`:
  asymptotic density limits `s_p(a; S, {k_n})`, `s_p(a; S, \Phi, {k_n})`, and
  `s_p(a; S, \Phi^{[k]}, {k_n})` via `Filter.Tendsto`.
* `Papers.arxiv_2501_01091.xiMatrix` and `xiMatrix_pow_apply_eq_occCount`: the `\xi`-matrix
  of a `1`-spread model and the exact generation-count identity equating `(M^n)_{p(1), c}` with
  the number of occurrences of `c` in `F_{\tau_p} \cap \Sigma^n`.
* `Papers.arxiv_2501_01091.inducedIterAlphabet`, `inducedOneSpread`, and `inducedLowerSpread`:
  the induced `1`-spread model `S^{[k+1]}` (`m - 1 <= k`) and `(m - k)`-spread model `S^{[m-k]}`
  (`k < m - 1`) over `B^{[k]}` together with subpattern/shift invariance theorems and non-vacuous
  model witnesses.

## Source correspondence

* Section 2, Table 1, and Sections 2.1–2.4 of `arXiv:2501.01091v1`.
* Note on `\Delta_n` vs `\Delta_m^n`: Section 2 defines `\Delta_n` both via `\le n` and
  `\bigcup_{i=0}^{n-1} \Sigma^i` (`< n`), while `1`-patterns have root `1` (`|g| = 0`) and
  children at `|g| = 1`, and `\Delta_n^{n+1}(F_{\tau_p}) = F_{\tau_p} \cap \Sigma^n` in the proof
  of Theorem 2.3. Here `deltaLe d k` models `k`-pattern balls `{g : |g| <= k}` and
  `deltaAnnulus d m n` models `{g : m <= |g| < n}`, so
  `deltaAnnulus d n (n + 1) = sigmaShell d n`.

## Formalization notes

Conventions between Section 2 ball notations are disambiguated by providing both
`deltaLe` / `deltaLt` and `deltaAnnulus` / `deltaAnnulusLe`.
-/

@[expose] public section

namespace Papers.arxiv_2501_01091

/-! ### Shells, balls, and annuli on `FreeMonoid (Fin d)` -/

section TreeGeometry

/-- Word length `|g|` of a node `g : FreeMonoid (Fin d)` in the `d`-tree. -/
def wordLen {d : ℕ} (g : FreeMonoid (Fin d)) : ℕ := g.toList.length

theorem wordLen_def {d : ℕ} (g : FreeMonoid (Fin d)) : wordLen g = g.toList.length := rfl

@[simp, grind =]
theorem wordLen_one {d : ℕ} : wordLen (1 : FreeMonoid (Fin d)) = 0 := by simp [wordLen]

@[simp, grind =]
theorem wordLen_of {d : ℕ} (i : Fin d) : wordLen (FreeMonoid.of i) = 1 := by simp [wordLen]

@[simp, grind =]
theorem wordLen_mul {d : ℕ} (u v : FreeMonoid (Fin d)) :
    wordLen (u * v) = wordLen u + wordLen v := by simp [wordLen]

@[simp, grind =]
theorem wordLen_ofList {d : ℕ} (l : List (Fin d)) :
    wordLen (FreeMonoid.ofList l) = l.length := by simp [wordLen]

@[simp]
theorem wordLen_eq_zero_iff {d : ℕ} {g : FreeMonoid (Fin d)} :
    wordLen g = 0 ↔ g = 1 := by simp [wordLen, FreeMonoid.ext_iff]

/-- The depth-`s` shell `\Sigma^s = \{g \in \mathcal{T}_d : |g| = s\}`. -/
def sigmaShell (d s : ℕ) : Finset (FreeMonoid (Fin d)) :=
  SymbolicDynamics.FullShift.wordsOfLength (Fin d) s

theorem sigmaShell_def (d s : ℕ) :
    sigmaShell d s = SymbolicDynamics.FullShift.wordsOfLength (Fin d) s := rfl

@[simp, grind =]
theorem mem_sigmaShell {d s : ℕ} {g : FreeMonoid (Fin d)} :
    g ∈ sigmaShell d s ↔ wordLen g = s := SymbolicDynamics.FullShift.mem_wordsOfLength

@[simp]
theorem sigmaShell_zero (d : ℕ) : sigmaShell d 0 = {1} :=
  SymbolicDynamics.FullShift.wordsOfLength_zero (Fin d)

@[simp]
theorem card_sigmaShell (d s : ℕ) : (sigmaShell d s).card = d ^ s := by simp [sigmaShell]

/-- The strict depth-`n` ball `\Delta_n = \{g \in \mathcal{T}_d : |g| < n\}` (Table 1). -/
def deltaLt (d n : ℕ) : Finset (FreeMonoid (Fin d)) :=
  SymbolicDynamics.FullShift.wordsLt (Fin d) n

theorem deltaLt_def (d n : ℕ) : deltaLt d n = SymbolicDynamics.FullShift.wordsLt (Fin d) n := rfl

@[simp, grind =]
theorem mem_deltaLt {d n : ℕ} {g : FreeMonoid (Fin d)} :
    g ∈ deltaLt d n ↔ wordLen g < n := SymbolicDynamics.FullShift.mem_wordsLt

@[simp]
theorem deltaLt_zero (d : ℕ) : deltaLt d 0 = ∅ := SymbolicDynamics.FullShift.wordsLt_zero (Fin d)

/-- The inclusive depth-`n` ball `\{g \in \mathcal{T}_d : |g| \le n\}` supporting `n`-patterns. -/
def deltaLe (d n : ℕ) : Finset (FreeMonoid (Fin d)) := deltaLt d (n + 1)

theorem deltaLe_def (d n : ℕ) : deltaLe d n = deltaLt d (n + 1) := rfl

@[simp, grind =]
theorem mem_deltaLe {d n : ℕ} {g : FreeMonoid (Fin d)} :
    g ∈ deltaLe d n ↔ wordLen g ≤ n := by simp [deltaLe]

theorem one_mem_deltaLe (d n : ℕ) : (1 : FreeMonoid (Fin d)) ∈ deltaLe d n := by simp

@[simp]
theorem deltaLe_zero (d : ℕ) : deltaLe d 0 = {1} := by ext g; simp

theorem deltaLe_mono {d m n : ℕ} (h : m ≤ n) : deltaLe d m ⊆ deltaLe d n :=
  fun _ hg ↦ mem_deltaLe.mpr ((mem_deltaLe.mp hg).trans h)

/-- Half-open depth annulus `\{g \in \mathcal{T}_d : m \le |g| < n\}` (`\Delta_m^n` in Table 1,
matching `\Delta_n^{n+1} = \Sigma^n`). -/
def deltaAnnulus (d m n : ℕ) : Finset (FreeMonoid (Fin d)) :=
  (deltaLt d n).filter fun g ↦ m ≤ wordLen g

theorem deltaAnnulus_def (d m n : ℕ) :
    deltaAnnulus d m n = (deltaLt d n).filter fun g ↦ m ≤ wordLen g := rfl

@[simp, grind =]
theorem mem_deltaAnnulus {d m n : ℕ} {g : FreeMonoid (Fin d)} :
    g ∈ deltaAnnulus d m n ↔ m ≤ wordLen g ∧ wordLen g < n := by simp [deltaAnnulus, and_comm]

@[simp]
theorem deltaAnnulus_succ_self (d n : ℕ) :
    deltaAnnulus d n (n + 1) = sigmaShell d n := by
  ext g; simp only [mem_deltaAnnulus, mem_sigmaShell]; omega

theorem deltaAnnulus_eq_disjiUnion_sigmaShell (d m n : ℕ) :
    deltaAnnulus d m n =
      (Finset.Ico m n).disjiUnion (sigmaShell d) (by
        intro r _ s _ hrs
        exact Finset.disjoint_left.mpr fun g hgr hgs ↦
          hrs ((mem_sigmaShell.mp hgr).symm.trans (mem_sigmaShell.mp hgs))) := by
  ext g
  simp only [mem_deltaAnnulus, Finset.mem_disjiUnion, Finset.mem_Ico, mem_sigmaShell]
  exact ⟨fun ⟨hm, hn⟩ ↦ ⟨wordLen g, ⟨hm, hn⟩, rfl⟩, fun ⟨_, ⟨hm, hn⟩, h⟩ ↦ h ▸ ⟨hm, hn⟩⟩

/-- Open-closed depth annulus `\{g \in \mathcal{T}_d : m < |g| \le n\}`. -/
def deltaAnnulusLe (d m n : ℕ) : Finset (FreeMonoid (Fin d)) :=
  (deltaLe d n).filter fun g ↦ m < wordLen g

theorem deltaAnnulusLe_def (d m n : ℕ) :
    deltaAnnulusLe d m n = (deltaLe d n).filter fun g ↦ m < wordLen g := rfl

@[simp, grind =]
theorem mem_deltaAnnulusLe {d m n : ℕ} {g : FreeMonoid (Fin d)} :
    g ∈ deltaAnnulusLe d m n ↔ m < wordLen g ∧ wordLen g ≤ n := by
  simp [deltaAnnulusLe, and_comm]

@[simp]
theorem deltaAnnulusLe_succ_self (d n : ℕ) :
    deltaAnnulusLe d n (n + 1) = sigmaShell d (n + 1) := by
  ext g; simp only [mem_deltaAnnulusLe, mem_sigmaShell]; omega

end TreeGeometry

/-! ### Prefix-closed `k`-patterns on `FreeMonoid (Fin d)` -/

section TreePatterns

/-- A prefix-closed `k`-pattern over alphabet `B` on the `d`-tree `FreeMonoid (Fin d)`, represented
via its partial labeling `label : FreeMonoid (Fin d) -> Option B` supported inside `deltaLe d k` and
containing the root `1`. -/
@[ext]
structure TreePattern (d k : ℕ) (B : Type*) where
  /-- Partial labeling assigning `some b` to nodes in the pattern support and `none` outside. -/
  label : FreeMonoid (Fin d) → Option B
  /-- The root node `1` belongs to the support of the pattern. -/
  root_isSome : (label 1).isSome
  /-- Every node in the support has word length at most `k`. -/
  depth_le : ∀ g b, label g = some b → wordLen g ≤ k
  /-- The support of the pattern is closed under tree prefixes. -/
  prefix_closed : ∀ u i, (label (u * FreeMonoid.of i)).isSome → (label u).isSome

/-- A `k`-pattern vanishes outside `deltaLe d k`. -/
theorem TreePattern.label_eq_none_of_gt {d k : ℕ} {B : Type*} (p : TreePattern d k B)
    {g : FreeMonoid (Fin d)} (hg : k < wordLen g) : p.label g = none := by
  cases h : p.label g with
  | none => rfl | some b => exact absurd (p.depth_le g b h) (Nat.not_le_of_gt hg)

/-- Two `k`-patterns are equal iff their labels agree on `deltaLe d k`. -/
theorem TreePattern.ext_deltaLe {d k : ℕ} {B : Type*} {p q : TreePattern d k B}
    (h : ∀ g ∈ deltaLe d k, p.label g = q.label g) : p = q := by
  refine TreePattern.ext (funext fun g ↦ ?_)
  by_cases hg : wordLen g ≤ k
  · exact h g (mem_deltaLe.mpr hg)
  · rw [p.label_eq_none_of_gt (Nat.lt_of_not_le hg), q.label_eq_none_of_gt (Nat.lt_of_not_le hg)]

instance {d k : ℕ} {B : Type*} [DecidableEq B] : DecidableEq (TreePattern d k B) :=
  fun p q ↦ decidable_of_iff (∀ g ∈ deltaLe d k, p.label g = q.label g)
    ⟨TreePattern.ext_deltaLe, fun hpq _ _ ↦ hpq ▸ rfl⟩

instance {d k : ℕ} {B : Type*} [Finite B] : Finite (TreePattern d k B) :=
  Finite.of_injective (fun (p : TreePattern d k B) (g : deltaLe d k) ↦ p.label g.1)
    fun _ _ hpq ↦ TreePattern.ext_deltaLe fun g hg ↦ congrFun hpq ⟨g, hg⟩

/-- The root label `p(1)` of a `k`-pattern `p`. -/
def TreePattern.root {d k : ℕ} {B : Type*} (p : TreePattern d k B) : B :=
  (p.label 1).get p.root_isSome

theorem TreePattern.root_def {d k : ℕ} {B : Type*} (p : TreePattern d k B) :
    p.root = (p.label 1).get p.root_isSome := rfl

@[simp, grind =]
theorem TreePattern.label_one {d k : ℕ} {B : Type*} (p : TreePattern d k B) :
    p.label 1 = some p.root := by simp [TreePattern.root]

/-- The finite support `F_p \subseteq \Delta_k` of a `k`-pattern `p`. -/
def TreePattern.support {d k : ℕ} {B : Type*} (p : TreePattern d k B) :
    Finset (FreeMonoid (Fin d)) := (deltaLe d k).filter fun g ↦ (p.label g).isSome

@[simp, grind =]
theorem TreePattern.mem_support {d k : ℕ} {B : Type*} {p : TreePattern d k B}
    {g : FreeMonoid (Fin d)} : g ∈ p.support ↔ (p.label g).isSome := by
  simp only [TreePattern.support, Finset.mem_filter, mem_deltaLe, and_iff_right_iff_imp]
  cases h : p.label g with | none => simp | some b => intro _; exact p.depth_le g b h

theorem TreePattern.one_mem_support {d k : ℕ} {B : Type*} (p : TreePattern d k B) :
    (1 : FreeMonoid (Fin d)) ∈ p.support := TreePattern.mem_support.mpr p.root_isSome

/-- Every pattern support is prefix-closed in `FreeMonoid (Fin d)`. -/
theorem TreePattern.isPrefixClosed_support {d k : ℕ} {B : Type*} (p : TreePattern d k B) :
    SymbolicDynamics.FullShift.IsPrefixClosed (p.support : Set (FreeMonoid (Fin d))) := by
  intro w u v hw huv; rw [Finset.mem_coe, TreePattern.mem_support] at hw ⊢; subst huv
  have aux : ∀ (l : List (Fin d)) (x : FreeMonoid (Fin d)),
      (p.label (x * FreeMonoid.ofList l)).isSome → (p.label x).isSome := by
    intro l; induction l with
    | nil => intro x hx; simpa using hx
    | cons a l ih =>
      intro x hx
      have hmul : FreeMonoid.ofList (a :: l) = FreeMonoid.of a * FreeMonoid.ofList l := by
        simp [FreeMonoid.ofList_cons]
      rw [hmul, ← mul_assoc] at hx; exact p.prefix_closed x a (ih (x * FreeMonoid.of a) hx)
  exact aux v.toList u (by simpa using hw)

/-- `0`-patterns are uniquely determined by their root symbol. -/
theorem TreePattern.ext_zero {d : ℕ} {B : Type*} {p q : TreePattern d 0 B}
    (h : p.root = q.root) : p = q := by
  refine TreePattern.ext_deltaLe fun g hg ↦ ?_
  rw [deltaLe_zero, Finset.mem_singleton] at hg; subst hg; simp [h]

/-- Construct a `0`-pattern from a single root label `b : B`. -/
def TreePattern.ofRoot {d : ℕ} {B : Type*} (b : B) : TreePattern d 0 B where
  label g := match g.toList with | [] => some b | _ => none
  root_isSome := by simp
  depth_le g a hg := by
    cases h : g.toList with | nil => simp [wordLen, h] | cons _ _ => simp [h] at hg
  prefix_closed u i hu := by
    have hcons : (u * FreeMonoid.of i).toList = u.toList ++ [i] := by simp
    cases h : u.toList with | nil => simp [hcons, h] at hu ⊢ | cons _ _ => simp [hcons, h] at hu

@[simp]
theorem TreePattern.ofRoot_root {d : ℕ} {B : Type*} (b : B) :
    (TreePattern.ofRoot (d := d) b).root = b := by simp [TreePattern.root, TreePattern.ofRoot]

/-- Construct a `1`-pattern `(b; c)` from root `b` and child options `c : Fin d -> Option B`. -/
def TreePattern.ofChildren {d : ℕ} {B : Type*} (b : B) (c : Fin d → Option B) :
    TreePattern d 1 B where
  label g := match g.toList with | [] => some b | [i] => c i | _ => none
  root_isSome := by simp
  depth_le g a hg := by
    cases h : g.toList with
    | nil => simp [wordLen, h]
    | cons _ l => cases l with | nil => simp [wordLen, h] | cons _ _ => simp [h] at hg
  prefix_closed u i hu := by
    cases h : u.toList with
    | nil => simp
    | cons j l =>
      have hlen : (u * FreeMonoid.of i).toList = j :: (l ++ [i]) := by simp [h]
      cases l with | nil => simp [hlen] at hu | cons _ _ => simp [hlen] at hu

@[simp]
theorem TreePattern.ofChildren_root {d : ℕ} {B : Type*} (b : B) (c : Fin d → Option B) :
    (TreePattern.ofChildren b c).root = b := by simp [TreePattern.root, TreePattern.ofChildren]

@[simp]
theorem TreePattern.ofChildren_of {d : ℕ} {B : Type*} (b : B) (c : Fin d → Option B)
    (i : Fin d) : (TreePattern.ofChildren b c).label (FreeMonoid.of i) = c i := by
  simp [TreePattern.ofChildren]

/-- Truncate a `k`-pattern to depth `m`, keeping labels at words of length `<= m`. -/
def TreePattern.truncate {d k : ℕ} {B : Type*} (p : TreePattern d k B) (m : ℕ) :
    TreePattern d m B where
  label g := if wordLen g ≤ m then p.label g else none
  root_isSome := by simp
  depth_le g b hg := by split_ifs at hg with hm; exact hm
  prefix_closed u i hu := by
    split_ifs at hu with hm
    · have hmu : wordLen u ≤ m := by rw [wordLen_mul, wordLen_of] at hm; omega
      simp only [hmu, ↓reduceIte]; exact p.prefix_closed u i hu
    · simp at hu

@[simp, grind =]
theorem TreePattern.truncate_label {d k : ℕ} {B : Type*} (p : TreePattern d k B) (m : ℕ)
    (g : FreeMonoid (Fin d)) :
    (p.truncate m).label g = if wordLen g ≤ m then p.label g else none := rfl

@[simp]
theorem TreePattern.truncate_root {d k : ℕ} {B : Type*} (p : TreePattern d k B) (m : ℕ) :
    (p.truncate m).root = p.root := by
  rw [← Option.some_inj, ← TreePattern.label_one, ← TreePattern.label_one,
    TreePattern.truncate_label]; simp

@[simp]
theorem TreePattern.truncate_self {d k : ℕ} {B : Type*} (p : TreePattern d k B) :
    p.truncate k = p := by refine TreePattern.ext_deltaLe fun g hg ↦ ?_; simp [mem_deltaLe.mp hg]

theorem TreePattern.truncate_truncate {d k : ℕ} {B : Type*} (p : TreePattern d k B)
    {m n : ℕ} (hmn : m ≤ n) : (p.truncate n).truncate m = p.truncate m := by
  ext g; simp only [TreePattern.truncate_label]; split_ifs with hm hn <;> first | rfl | omega

/-- Extract the depth-`m` subpattern of `p` rooted at a node `h` in the support of `p`. -/
def TreePattern.subpattern {d k : ℕ} {B : Type*} (p : TreePattern d k B)
    (h : FreeMonoid (Fin d)) (hh : (p.label h).isSome) (m : ℕ) : TreePattern d m B where
  label g := if wordLen g ≤ m then p.label (h * g) else none
  root_isSome := by simp [hh]
  depth_le g b hg := by split_ifs at hg with hm; exact hm
  prefix_closed u i hu := by
    split_ifs at hu with hm
    · have hmu : wordLen u ≤ m := by rw [wordLen_mul, wordLen_of] at hm; omega
      simp only [hmu, ↓reduceIte]; rw [← mul_assoc] at hu; exact p.prefix_closed (h * u) i hu
    · simp at hu

@[simp, grind =]
theorem TreePattern.subpattern_label {d k : ℕ} {B : Type*} (p : TreePattern d k B)
    (h : FreeMonoid (Fin d)) (hh : (p.label h).isSome) (m : ℕ) (g : FreeMonoid (Fin d)) :
    (p.subpattern h hh m).label g = if wordLen g ≤ m then p.label (h * g) else none := rfl

@[simp]
theorem TreePattern.subpattern_one {d k : ℕ} {B : Type*} (p : TreePattern d k B) (m : ℕ) :
    p.subpattern 1 p.root_isSome m = p.truncate m := by ext g; simp

theorem TreePattern.subpattern_root_eq {d k : ℕ} {B : Type*} (p : TreePattern d k B)
    (h : FreeMonoid (Fin d)) (hh : (p.label h).isSome) (m : ℕ) :
    some (p.subpattern h hh m).root = p.label h := by
  rw [← TreePattern.label_one, TreePattern.subpattern_label]; simp

/-- Apply a `0`-block code `f : B -> A` pointwise to a `k`-pattern over `B`. -/
def TreePattern.map {d k : ℕ} {B A : Type*} (f : B → A) (p : TreePattern d k B) :
    TreePattern d k A where
  label g := (p.label g).map f
  root_isSome := by simp
  depth_le g a hg := by
    cases h : p.label g with | none => simp [h] at hg | some b => exact p.depth_le g b h
  prefix_closed u i hu := by simp only [Option.isSome_map] at hu ⊢; exact p.prefix_closed u i hu

@[simp, grind =]
theorem TreePattern.map_label {d k : ℕ} {B A : Type*} (f : B → A) (p : TreePattern d k B)
    (g : FreeMonoid (Fin d)) : (p.map f).label g = (p.label g).map f := rfl

@[simp]
theorem TreePattern.map_root {d k : ℕ} {B A : Type*} (f : B → A) (p : TreePattern d k B) :
    (p.map f).root = f p.root := by
  rw [← Option.some_inj, ← TreePattern.label_one, TreePattern.map_label, TreePattern.label_one]; rfl

/-- Support of a tree configuration `\tau : FreeMonoid (Fin d) -> Option A` restricted to `F`. -/
def suppOn {d : ℕ} {A : Type*} (τ : FreeMonoid (Fin d) → Option A)
    (F : Finset (FreeMonoid (Fin d))) : Finset (FreeMonoid (Fin d)) := F.filter fun g ↦ (τ g).isSome

/-- Number of occurrences `O_a(\tau|_F)` of symbol `a` in `\tau` restricted to `F`. -/
def occCount {d : ℕ} {A : Type*} [DecidableEq A] (τ : FreeMonoid (Fin d) → Option A)
    (F : Finset (FreeMonoid (Fin d))) (a : A) : ℕ := (F.filter fun g ↦ τ g = some a).card

theorem occCount_def {d : ℕ} {A : Type*} [DecidableEq A] (τ : FreeMonoid (Fin d) → Option A)
    (F : Finset (FreeMonoid (Fin d))) (a : A) :
    occCount τ F a = (F.filter fun g ↦ τ g = some a).card := rfl

theorem occCount_eq_filter_suppOn {d : ℕ} {A : Type*} [DecidableEq A]
    (τ : FreeMonoid (Fin d) → Option A) (F : Finset (FreeMonoid (Fin d))) (a : A) :
    occCount τ F a = ((suppOn τ F).filter fun g ↦ τ g = some a).card := by
  simp only [occCount, suppOn]; congr 1; ext g; simp only [Finset.mem_filter]
  exact ⟨fun h ↦ ⟨⟨h.1, by simp [h.2]⟩, h.2⟩, fun h ↦ ⟨h.1.1, h.2⟩⟩

theorem sum_occCount_eq_card_suppOn {d : ℕ} {A : Type*} [Fintype A] [DecidableEq A]
    (τ : FreeMonoid (Fin d) → Option A) (F : Finset (FreeMonoid (Fin d))) :
    (∑ a : A, occCount τ F a) = (suppOn τ F).card := by
  classical
  simp only [occCount]; rw [← Finset.card_biUnion]
  · congr 1; ext g
    simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and, suppOn,
      Option.isSome_iff_exists]
    exact ⟨fun ⟨a, hg, ha⟩ ↦ ⟨hg, a, ha⟩, fun ⟨hg, a, ha⟩ ↦ ⟨a, hg, ha⟩⟩
  · intro a _ b _ hab
    exact Finset.disjoint_left.mpr fun g ha hb ↦ by
      simp only [Finset.mem_filter] at ha hb; exact hab (Option.some.inj (ha.2.symm.trans hb.2))

theorem occCount_map {d : ℕ} {B A : Type*} [Fintype B] [DecidableEq B] [DecidableEq A]
    (Φ : B → A) (τ : FreeMonoid (Fin d) → Option B) (F : Finset (FreeMonoid (Fin d)))
    (a : A) :
    occCount (fun g ↦ (τ g).map Φ) F a =
      ∑ c ∈ Finset.univ.filter (fun c : B ↦ Φ c = a), occCount τ F c := by
  classical
  simp only [occCount]; rw [← Finset.card_biUnion]
  · congr 1; ext g; simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hg, hmap⟩
      cases hτ : τ g with
      | none => simp [hτ] at hmap
      | some c =>
        simp only [hτ, Option.map_some, Option.some.injEq] at hmap; exact ⟨c, hmap, hg, by simp⟩
    · rintro ⟨c, hc, hg, hτ⟩; exact ⟨hg, by simp [hτ, hc]⟩
  · intro c₁ _ c₂ _ hc
    exact Finset.disjoint_left.mpr fun g h₁ h₂ ↦ by
      simp only [Finset.mem_filter] at h₁ h₂; exact hc (Option.some.inj (h₁.2.symm.trans h₂.2))

@[simp]
theorem card_suppOn_map {d : ℕ} {B A : Type*} (Φ : B → A)
    (τ : FreeMonoid (Fin d) → Option B) (F : Finset (FreeMonoid (Fin d))) :
    (suppOn (fun g ↦ (τ g).map Φ) F).card = (suppOn τ F).card := by simp [suppOn]

end TreePatterns

/-! ### `m`-spread models and induced spread patterns -/

section SpreadModels

/-- An `m`-spread model `S` (`1 <= m`) over `B`: for every `p ∈ S` and child `FreeMonoid.of i`
in the support of `p`, there exists a unique `q ∈ S` whose `(m - 1)`-truncation agrees with the
`(m - 1)`-subpattern of `p` rooted at `FreeMonoid.of i`. -/
def IsSpreadModel {d : ℕ} (m : ℕ) {B : Type*} (S : Finset (TreePattern d m B)) : Prop :=
  1 ≤ m ∧ ∀ p ∈ S, ∀ i : Fin d, ∀ hi : (p.label (FreeMonoid.of i)).isSome,
    ∃! q ∈ S, q.truncate (m - 1) = p.subpattern (FreeMonoid.of i) hi (m - 1)

theorem isSpreadModel_def {d : ℕ} (m : ℕ) {B : Type*} (S : Finset (TreePattern d m B)) :
    IsSpreadModel m S = (1 ≤ m ∧ ∀ p ∈ S, ∀ i : Fin d, ∀ hi : (p.label (FreeMonoid.of i)).isSome,
      ∃! q ∈ S, q.truncate (m - 1) = p.subpattern (FreeMonoid.of i) hi (m - 1)) := rfl

/-- Prefix-injectivity of an `m`-spread model: distinct patterns in `S` have distinct
`(m - 1)`-truncations (`RootInjective` when `m = 1`). -/
def PrefixInjective {d : ℕ} (m : ℕ) {B : Type*} (S : Finset (TreePattern d m B)) : Prop :=
  ∀ p ∈ S, ∀ q ∈ S, p.truncate (m - 1) = q.truncate (m - 1) → p = q

/-- Root-injectivity of a pattern set `S`: distinct patterns in `S` have distinct roots. -/
def RootInjective {d m : ℕ} {B : Type*} (S : Finset (TreePattern d m B)) : Prop :=
  ∀ p ∈ S, ∀ q ∈ S, p.root = q.root → p = q

/-- Root-bijectivity of `S` onto `B`: every `b ∈ B` is the root of a unique pattern in `S`. -/
def RootBijective {d m : ℕ} {B : Type*} (S : Finset (TreePattern d m B)) : Prop :=
  ∀ b : B, ∃! p ∈ S, p.root = b

theorem RootBijective.rootInjective {d m : ℕ} {B : Type*} {S : Finset (TreePattern d m B)}
    (hS : RootBijective S) : RootInjective S := by
  intro p hp q hq hpq
  obtain ⟨r, ⟨_, _⟩, hr_uniq⟩ := hS p.root
  exact (hr_uniq p ⟨hp, rfl⟩).trans (hr_uniq q ⟨hq, hpq.symm⟩).symm

theorem RootInjective.prefixInjective_one {d : ℕ} {B : Type*} {S : Finset (TreePattern d 1 B)}
    (hS : RootInjective S) : PrefixInjective 1 S := by
  intro p hp q hq hpq; exact hS p hp q hq (by simpa using congrArg TreePattern.root hpq)

theorem RootBijective.isSpreadModel_one {d : ℕ} {B : Type*} {S : Finset (TreePattern d 1 B)}
    (hS : RootBijective S) : IsSpreadModel 1 S := by
  refine ⟨le_rfl, fun p _ i hi ↦ ?_⟩
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp hi
  obtain ⟨q, ⟨hqS, hqr⟩, hq_uniq⟩ := hS c
  refine ⟨q, ⟨hqS, TreePattern.ext_zero ?_⟩, fun r ⟨hrS, hr⟩ ↦ hq_uniq r ⟨hrS, ?_⟩⟩
  · rw [TreePattern.truncate_root, ← Option.some_inj, TreePattern.subpattern_root_eq, hc, hqr]
  · have hroot := congrArg (fun t : TreePattern d 0 B ↦ some t.root) hr
    simp only [TreePattern.truncate_root, TreePattern.subpattern_root_eq] at hroot
    exact Option.some.inj (hroot.trans hc)

/-- Unique child pattern extension of `p` in direction `i` in a spread model `S`. -/
noncomputable def inducedStep {d m : ℕ} {B : Type*} (S : Finset (TreePattern d m B))
    (p : TreePattern d m B) (i : Fin d) : Option (TreePattern d m B) :=
  let _ := Classical.propDecidable
  if hi : (p.label (FreeMonoid.of i)).isSome then
    if hq : ∃ q ∈ S, q.truncate (m - 1) = p.subpattern (FreeMonoid.of i) hi (m - 1) then
      some (Classical.choose hq)
    else none
  else none

theorem inducedStep_mem {d m : ℕ} {B : Type*} {S : Finset (TreePattern d m B)}
    {p q : TreePattern d m B} {i : Fin d} (hq : inducedStep S p i = some q) : q ∈ S := by
  classical
  simp only [inducedStep] at hq
  split_ifs at hq with hi hex; cases hq; exact (Classical.choose_spec hex).1

theorem inducedStep_eq_some_iff {d m : ℕ} {B : Type*} {S : Finset (TreePattern d m B)}
    (hS : IsSpreadModel m S) {p q : TreePattern d m B} (hp : p ∈ S) (i : Fin d) :
    inducedStep S p i = some q ↔
      q ∈ S ∧ ∃ hi : (p.label (FreeMonoid.of i)).isSome,
        q.truncate (m - 1) = p.subpattern (FreeMonoid.of i) hi (m - 1) := by
  classical
  constructor
  · intro h; simp only [inducedStep] at h; split_ifs at h with hi hex
    cases h; exact ⟨(Classical.choose_spec hex).1, hi, (Classical.choose_spec hex).2⟩
  · rintro ⟨hqS, hi, htrunc⟩; simp only [inducedStep]; split_ifs with hex
    · rw [Option.some.injEq]; obtain ⟨r₀, _, hr₀⟩ := hS.2 p hp i hi
      exact (hr₀ _ (Classical.choose_spec hex)).trans (hr₀ q ⟨hqS, htrunc⟩).symm
    · exact absurd ⟨q, hqS, htrunc⟩ hex

theorem inducedStep_one_eq_some_iff {d : ℕ} {B : Type*} {S : Finset (TreePattern d 1 B)}
    (hS : IsSpreadModel 1 S) {p q : TreePattern d 1 B} (hp : p ∈ S) (i : Fin d) :
    inducedStep S p i = some q ↔ q ∈ S ∧ p.label (FreeMonoid.of i) = some q.root := by
  rw [inducedStep_eq_some_iff hS hp i]; constructor
  · rintro ⟨hqS, hi, htr⟩
    have hroot := congrArg (fun t : TreePattern d 0 B ↦ some t.root) htr
    simp only [TreePattern.truncate_root, TreePattern.subpattern_root_eq] at hroot
    exact ⟨hqS, hroot.symm⟩
  · rintro ⟨hqS, hlab⟩
    refine ⟨hqS, by simp [hlab], TreePattern.ext_zero ?_⟩
    rw [TreePattern.truncate_root, ← Option.some_inj, TreePattern.subpattern_root_eq, hlab]

theorem inducedStep_eq_none_iff {d m : ℕ} {B : Type*} {S : Finset (TreePattern d m B)}
    (hS : IsSpreadModel m S) {p : TreePattern d m B} (hp : p ∈ S) (i : Fin d) :
    inducedStep S p i = none ↔ p.label (FreeMonoid.of i) = none := by
  classical
  constructor
  · intro h; cases hlab : p.label (FreeMonoid.of i) with
    | none => rfl
    | some b =>
      have hi : (p.label (FreeMonoid.of i)).isSome = true := by simp [hlab]
      obtain ⟨q, hq, _⟩ := hS.2 p hp i hi
      have hsome := (inducedStep_eq_some_iff hS hp i).mpr ⟨hq.1, hi, hq.2⟩
      rw [h] at hsome; simp at hsome
  · intro h; simp [inducedStep, h]

/-- Auxiliary list-indexed walk returning the `m`-pattern situated at path `l` from `p`. -/
noncomputable def inducedWalkList {d m : ℕ} {B : Type*} (S : Finset (TreePattern d m B))
    (p : TreePattern d m B) : List (Fin d) → Option (TreePattern d m B)
  | [] => some p
  | i :: l => (inducedStep S p i).bind fun q ↦ inducedWalkList S q l

/-- Walk along `g : FreeMonoid (Fin d)` from `p` inside spread model `S`. -/
noncomputable def inducedWalk {d m : ℕ} {B : Type*} (S : Finset (TreePattern d m B))
    (p : TreePattern d m B) (g : FreeMonoid (Fin d)) : Option (TreePattern d m B) :=
  inducedWalkList S p g.toList

@[simp]
theorem inducedWalk_one {d m : ℕ} {B : Type*} (S : Finset (TreePattern d m B))
    (p : TreePattern d m B) : inducedWalk S p 1 = some p := by simp [inducedWalk, inducedWalkList]

theorem inducedWalkList_append {d m : ℕ} {B : Type*} (S : Finset (TreePattern d m B))
    (p : TreePattern d m B) (l₁ l₂ : List (Fin d)) :
    inducedWalkList S p (l₁ ++ l₂) =
      (inducedWalkList S p l₁).bind fun q ↦ inducedWalkList S q l₂ := by
  induction l₁ generalizing p with
  | nil => simp [inducedWalkList]
  | cons i l₁ ih =>
    simp only [List.cons_append, inducedWalkList]
    cases hstep : inducedStep S p i with | none => simp | some q => simp [ih q]

theorem inducedWalk_mul {d m : ℕ} {B : Type*} (S : Finset (TreePattern d m B))
    (p : TreePattern d m B) (u v : FreeMonoid (Fin d)) :
    inducedWalk S p (u * v) = (inducedWalk S p u).bind fun q ↦ inducedWalk S q v := by
  simpa [inducedWalk] using inducedWalkList_append S p u.toList v.toList

theorem inducedWalk_of_mul {d m : ℕ} {B : Type*} (S : Finset (TreePattern d m B))
    (p : TreePattern d m B) (i : Fin d) (g : FreeMonoid (Fin d)) :
    inducedWalk S p (FreeMonoid.of i * g) =
      (inducedStep S p i).bind fun q ↦ inducedWalk S q g := by simp [inducedWalk, inducedWalkList]

theorem inducedWalk_mem {d m : ℕ} {B : Type*} {S : Finset (TreePattern d m B)}
    {p q : TreePattern d m B} (hp : p ∈ S) (g : FreeMonoid (Fin d))
    (hq : inducedWalk S p g = some q) : q ∈ S := by
  change inducedWalkList S p g.toList = some q at hq
  induction hlen : g.toList generalizing p g with
  | nil => rw [hlen] at hq; simp only [inducedWalkList, Option.some.injEq] at hq; exact hq ▸ hp
  | cons i l ih =>
    rw [hlen] at hq; simp only [inducedWalkList] at hq
    cases hstep : inducedStep S p i with
    | none => simp [hstep] at hq
    | some r =>
      rw [hstep] at hq; dsimp only [Option.bind] at hq
      exact ih (inducedStep_mem hstep) (FreeMonoid.ofList l) hq rfl

/-- The infinite spread pattern `\tau_p^\infty : FreeMonoid (Fin d) -> Option B` induced from `p`
with respect to spread model `S`. -/
noncomputable def inducedInf {d m : ℕ} {B : Type*} (S : Finset (TreePattern d m B))
    (p : TreePattern d m B) (g : FreeMonoid (Fin d)) : Option B :=
  (inducedWalk S p g).map TreePattern.root

@[simp]
theorem inducedInf_one {d m : ℕ} {B : Type*} (S : Finset (TreePattern d m B))
    (p : TreePattern d m B) : inducedInf S p 1 = some p.root := by simp [inducedInf]

theorem inducedInf_mul {d m : ℕ} {B : Type*} (S : Finset (TreePattern d m B))
    (p : TreePattern d m B) (u v : FreeMonoid (Fin d)) :
    inducedInf S p (u * v) = (inducedWalk S p u).bind fun q ↦ inducedInf S q v := by
  simp only [inducedInf, inducedWalk_mul]; cases inducedWalk S p u <;> rfl

theorem inducedInf_of_mul {d m : ℕ} {B : Type*} (S : Finset (TreePattern d m B))
    (p : TreePattern d m B) (i : Fin d) (g : FreeMonoid (Fin d)) :
    inducedInf S p (FreeMonoid.of i * g) =
      (inducedStep S p i).bind fun q ↦ inducedInf S q g := by
  simp only [inducedInf, inducedWalk_of_mul]; cases inducedStep S p i <;> rfl

theorem inducedInf_prefix_closed {d m : ℕ} {B : Type*} (S : Finset (TreePattern d m B))
    (p : TreePattern d m B) (u : FreeMonoid (Fin d)) (i : Fin d)
    (hu : (inducedInf S p (u * FreeMonoid.of i)).isSome) : (inducedInf S p u).isSome := by
  rw [inducedInf_mul] at hu
  cases hwu : inducedWalk S p u with
  | none => simp [hwu] at hu | some q => simp [inducedInf, hwu]

/-- On an `m`-spread model `S`, `\tau_p^\infty` agrees with `p` on all words of length `<= m`. -/
theorem inducedInf_eq_label_of_le {d m : ℕ} {B : Type*} {S : Finset (TreePattern d m B)}
    (hS : IsSpreadModel m S) {p : TreePattern d m B} (hp : p ∈ S)
    {g : FreeMonoid (Fin d)} (hg : wordLen g ≤ m) : inducedInf S p g = p.label g := by
  have aux : ∀ (l : List (Fin d)) (p : TreePattern d m B), p ∈ S → l.length ≤ m →
      inducedInf S p (FreeMonoid.ofList l) = p.label (FreeMonoid.ofList l) := by
    intro l
    induction l with
    | nil => intro p _ _; simp [inducedInf]
    | cons i l ih =>
      intro p hp hlen; rw [FreeMonoid.ofList_cons, inducedInf_of_mul]
      cases hlab : p.label (FreeMonoid.of i) with
      | none =>
        rw [(inducedStep_eq_none_iff hS hp i).mpr hlab]; dsimp only [Option.bind]
        cases hpall : p.label (FreeMonoid.of i * FreeMonoid.ofList l) with
        | none => rfl
        | some b =>
          have his : (p.label (FreeMonoid.of i)).isSome = true := by
            have := p.isPrefixClosed_support
            rw [SymbolicDynamics.FullShift.isPrefixClosed_iff] at this
            exact TreePattern.mem_support.mp
              (this (TreePattern.mem_support.mpr (by rw [hpall]; rfl)) rfl)
          simp [hlab] at his
      | some c =>
        have hi : (p.label (FreeMonoid.of i)).isSome = true := by simp [hlab]
        obtain ⟨q, ⟨hqS, hqtr⟩, _⟩ := hS.2 p hp i hi
        rw [(inducedStep_eq_some_iff hS hp i).mpr ⟨hqS, hi, hqtr⟩]; dsimp only [Option.bind]
        rw [ih q hqS (by simp only [List.length_cons] at hlen; omega)]
        have hqlen : wordLen (FreeMonoid.ofList l) ≤ m - 1 := by
          simp only [wordLen_ofList, List.length_cons] at hlen ⊢; omega
        have hlbl := congrArg (fun t : TreePattern d (m - 1) B ↦ t.label (FreeMonoid.ofList l))
          hqtr
        simp only [TreePattern.truncate_label, TreePattern.subpattern_label, hqlen,
          ↓reduceIte] at hlbl
        exact hlbl
  simpa using aux g.toList p hp hg

/-- The finite depth-`n` induced spread pattern `\tau_p^n` from `p` with respect to `S`. -/
noncomputable def inducedIter {d m : ℕ} {B : Type*} (S : Finset (TreePattern d m B))
    (p : TreePattern d m B) (n : ℕ) : TreePattern d n B where
  label g := if wordLen g ≤ n then inducedInf S p g else none
  root_isSome := by simp
  depth_le g b hg := by split_ifs at hg with hn; exact hn
  prefix_closed u i hu := by
    split_ifs at hu with hn
    · have hnu : wordLen u ≤ n := by rw [wordLen_mul, wordLen_of] at hn; omega
      simp only [hnu, ↓reduceIte]; exact inducedInf_prefix_closed S p u i hu
    · simp at hu

@[simp, grind =]
theorem inducedIter_label {d m : ℕ} {B : Type*} (S : Finset (TreePattern d m B))
    (p : TreePattern d m B) (n : ℕ) (g : FreeMonoid (Fin d)) :
    (inducedIter S p n).label g = if wordLen g ≤ n then inducedInf S p g else none := rfl

@[simp]
theorem inducedIter_root {d m : ℕ} {B : Type*} (S : Finset (TreePattern d m B))
    (p : TreePattern d m B) (n : ℕ) : (inducedIter S p n).root = p.root := by
  rw [← Option.some_inj, ← TreePattern.label_one, inducedIter_label]; simp

theorem inducedIter_zero {d m : ℕ} {B : Type*} (S : Finset (TreePattern d m B))
    (p : TreePattern d m B) : inducedIter S p 0 = TreePattern.ofRoot p.root :=
  TreePattern.ext_zero (by simp)

theorem inducedIter_truncate {d m : ℕ} {B : Type*} (S : Finset (TreePattern d m B))
    (p : TreePattern d m B) {k n : ℕ} (hkn : k ≤ n) :
    (inducedIter S p n).truncate k = inducedIter S p k := by
  refine TreePattern.ext (funext fun g ↦ ?_)
  simp only [TreePattern.truncate_label, inducedIter_label]
  split_ifs with hk hn <;> first | rfl | omega

theorem inducedIter_eq_self {d m : ℕ} {B : Type*} {S : Finset (TreePattern d m B)}
    (hS : IsSpreadModel m S) {p : TreePattern d m B} (hp : p ∈ S) : inducedIter S p m = p := by
  refine TreePattern.ext_deltaLe fun g hg ↦ ?_
  rw [mem_deltaLe] at hg; simp [inducedIter_label, hg, inducedInf_eq_label_of_le hS hp hg]

theorem inducedIter_succ_of_mul {d m : ℕ} {B : Type*} (S : Finset (TreePattern d m B))
    (p : TreePattern d m B) (n : ℕ) (i : Fin d) (g : FreeMonoid (Fin d)) :
    (inducedIter S p (n + 1)).label (FreeMonoid.of i * g) =
      (inducedStep S p i).bind fun q ↦ (inducedIter S q n).label g := by
  simp only [inducedIter_label, wordLen_mul, wordLen_of, inducedInf_of_mul]
  cases hstep : inducedStep S p i with
  | none => dsimp only [Option.bind]; split_ifs <;> rfl
  | some q =>
    dsimp only [Option.bind]
    have hlen : 1 + wordLen g ≤ n + 1 ↔ wordLen g ≤ n := by omega
    simp only [hlen]

/-- Extract the depth-`k` pattern rooted at `h` from a prefix-closed infinite configuration. -/
def infSubpattern {d : ℕ} {B : Type*} (τ : FreeMonoid (Fin d) → Option B)
    (hclosed : ∀ u i, (τ (u * FreeMonoid.of i)).isSome → (τ u).isSome)
    (h : FreeMonoid (Fin d)) (hh : (τ h).isSome) (k : ℕ) : TreePattern d k B where
  label g := if wordLen g ≤ k then τ (h * g) else none
  root_isSome := by simp [hh]
  depth_le g b hg := by split_ifs at hg with hk; exact hk
  prefix_closed u i hu := by
    split_ifs at hu with hk
    · have hku : wordLen u ≤ k := by rw [wordLen_mul, wordLen_of] at hk; omega
      simp only [hku, ↓reduceIte]; rw [← mul_assoc] at hu; exact hclosed (h * u) i hu
    · simp at hu

@[simp, grind =]
theorem infSubpattern_label {d : ℕ} {B : Type*} (τ : FreeMonoid (Fin d) → Option B)
    (hclosed : ∀ u i, (τ (u * FreeMonoid.of i)).isSome → (τ u).isSome)
    (h : FreeMonoid (Fin d)) (hh : (τ h).isSome) (k : ℕ) (g : FreeMonoid (Fin d)) :
    (infSubpattern τ hclosed h hh k).label g = if wordLen g ≤ k then τ (h * g) else none := rfl

/-- The depth-`k` subpattern of `\tau_p^\infty` rooted at `h` coincides with `\tau_q^k` where
`q` is the pattern reached by walking along `h` from `p`. -/
theorem infSubpattern_inducedInf {d m : ℕ} {B : Type*} (S : Finset (TreePattern d m B))
    (p : TreePattern d m B) (h : FreeMonoid (Fin d)) {q : TreePattern d m B}
    (hq : inducedWalk S p h = some q) (hh : (inducedInf S p h).isSome) (k : ℕ) :
    infSubpattern (inducedInf S p) (inducedInf_prefix_closed S p) h hh k =
      inducedIter S q k := by
  refine TreePattern.ext (funext fun g ↦ ?_)
  simp only [infSubpattern_label, inducedIter_label, inducedInf_mul, hq]; rfl

end SpreadModels

/-! ### Block codes and spread rates -/

section BlockCodesAndRates

/-- Cumulative shell window boundary `s_n = \sum_{i=0}^{n-1} k_i` for a step sequence `k`. -/
def partialSum (k : ℕ → ℕ) (n : ℕ) : ℕ := ∑ i ∈ Finset.range n, k i

@[simp]
theorem partialSum_zero (k : ℕ → ℕ) : partialSum k 0 = 0 := by simp [partialSum]

theorem partialSum_succ (k : ℕ → ℕ) (n : ℕ) :
    partialSum k (n + 1) = partialSum k n + k n := by simp [partialSum, Finset.sum_range_succ]

@[simp]
theorem partialSum_const (c n : ℕ) : partialSum (fun _ ↦ c) n = n * c := by simp [partialSum]

theorem partialSum_one (n : ℕ) : partialSum (fun _ ↦ 1) n = n := by simp [partialSum]

/-- Finite-window occurrence ratio of hidden symbol `a` in `\tau_p^\infty` over
`\Delta_{s_n}^{s_{n+1}}`. -/
noncomputable def spreadRateRatio {d m : ℕ} {B : Type*} [DecidableEq B]
    (S : Finset (TreePattern d m B)) (p : TreePattern d m B) (a : B) (k : ℕ → ℕ) (n : ℕ) : ℝ :=
  (occCount (inducedInf S p) (deltaAnnulus d (partialSum k n) (partialSum k (n + 1))) a : ℝ) /
    ((suppOn (inducedInf S p) (deltaAnnulus d (partialSum k n) (partialSum k (n + 1)))).card : ℝ)

/-- Asymptotic spread rate `s_p(a; S, {k_n}) = r` via `Filter.Tendsto`. -/
def HasSpreadRate {d m : ℕ} {B : Type*} [DecidableEq B]
    (S : Finset (TreePattern d m B)) (p : TreePattern d m B) (a : B) (k : ℕ → ℕ) (r : ℝ) : Prop :=
  Filter.Tendsto (spreadRateRatio S p a k) Filter.atTop (nhds r)

/-- Apply a `0`-block code `\Phi : B -> A` pointwise to a partial tree configuration. -/
def projectedTree {d : ℕ} {B A : Type*} (Φ : B → A) (τ : FreeMonoid (Fin d) → Option B)
    (g : FreeMonoid (Fin d)) : Option A := (τ g).map Φ

@[simp]
theorem projectedTree_apply {d : ℕ} {B A : Type*} (Φ : B → A)
    (τ : FreeMonoid (Fin d) → Option B) (g : FreeMonoid (Fin d)) :
    projectedTree Φ τ g = (τ g).map Φ := rfl

/-- Finite-window occurrence ratio of explicit symbol `a` under `0`-block code `\Phi`. -/
noncomputable def projectedSpreadRateRatio {d m : ℕ} {B A : Type*} [DecidableEq A]
    (S : Finset (TreePattern d m B)) (Φ : B → A) (p : TreePattern d m B) (a : A)
    (k : ℕ → ℕ) (n : ℕ) : ℝ :=
  (occCount (projectedTree Φ (inducedInf S p))
      (deltaAnnulus d (partialSum k n) (partialSum k (n + 1))) a : ℝ) /
    ((suppOn (projectedTree Φ (inducedInf S p))
      (deltaAnnulus d (partialSum k n) (partialSum k (n + 1)))).card : ℝ)

/-- Projected spread rate `s_p(a; S, \Phi, {k_n}) = r` under a `0`-block code `\Phi`. -/
def HasProjectedSpreadRate {d m : ℕ} {B A : Type*} [DecidableEq A]
    (S : Finset (TreePattern d m B)) (Φ : B → A) (p : TreePattern d m B) (a : A)
    (k : ℕ → ℕ) (r : ℝ) : Prop :=
  Filter.Tendsto (projectedSpreadRateRatio S Φ p a k) Filter.atTop (nhds r)

/-- Apply a `k`-block code `\Phi^{[k]} : TreePattern d k B -> A` at every support node of `\tau`. -/
noncomputable def kBlockMap {d k : ℕ} {B A : Type*} (Φk : TreePattern d k B → A)
    (τ : FreeMonoid (Fin d) → Option B)
    (hclosed : ∀ u i, (τ (u * FreeMonoid.of i)).isSome → (τ u).isSome)
    (g : FreeMonoid (Fin d)) : Option A :=
  if hh : (τ g).isSome then some (Φk (infSubpattern τ hclosed g hh k)) else none

@[simp]
theorem kBlockMap_isSome {d k : ℕ} {B A : Type*} (Φk : TreePattern d k B → A)
    (τ : FreeMonoid (Fin d) → Option B)
    (hclosed : ∀ u i, (τ (u * FreeMonoid.of i)).isSome → (τ u).isSome)
    (g : FreeMonoid (Fin d)) : (kBlockMap Φk τ hclosed g).isSome = (τ g).isSome := by
  simp only [kBlockMap]; split_ifs with hh <;> simp [hh]

@[simp]
theorem card_suppOn_kBlockMap {d k : ℕ} {B A : Type*} (Φk : TreePattern d k B → A)
    (τ : FreeMonoid (Fin d) → Option B)
    (hclosed : ∀ u i, (τ (u * FreeMonoid.of i)).isSome → (τ u).isSome)
    (F : Finset (FreeMonoid (Fin d))) :
    (suppOn (kBlockMap Φk τ hclosed) F).card = (suppOn τ F).card := by simp [suppOn]

/-- Finite-window occurrence ratio of explicit symbol `a` under `k`-block code `\Phi^{[k]}`. -/
noncomputable def projectedKSpreadRateRatio {d m k : ℕ} {B A : Type*} [DecidableEq A]
    (S : Finset (TreePattern d m B)) (Φk : TreePattern d k B → A) (p : TreePattern d m B)
    (a : A) (kseq : ℕ → ℕ) (n : ℕ) : ℝ :=
  (occCount (kBlockMap Φk (inducedInf S p) (inducedInf_prefix_closed S p))
      (deltaAnnulus d (partialSum kseq n) (partialSum kseq (n + 1))) a : ℝ) /
    ((suppOn (kBlockMap Φk (inducedInf S p) (inducedInf_prefix_closed S p))
      (deltaAnnulus d (partialSum kseq n) (partialSum kseq (n + 1)))).card : ℝ)

/-- Projected spread rate `s_p(a; S, \Phi^{[k]}, {k_n}) = r` under a `k`-block code. -/
def HasProjectedKSpreadRate {d m k : ℕ} {B A : Type*} [DecidableEq A]
    (S : Finset (TreePattern d m B)) (Φk : TreePattern d k B → A) (p : TreePattern d m B)
    (a : A) (kseq : ℕ → ℕ) (r : ℝ) : Prop :=
  Filter.Tendsto (projectedKSpreadRateRatio S Φk p a kseq) Filter.atTop (nhds r)

end BlockCodesAndRates

/-! ### The `\xi`-matrix and exact generation-count identity -/

section XiMatrix

/-- The `\xi`-matrix `M` of a `1`-spread model `S` over `B`, where `M b c` counts the children
of type `c` among patterns `p ∈ S` with root `b`. When `RootInjective S` holds, row `p.root`
gives the exact child multiplicities of `p`. -/
noncomputable def xiMatrix {d : ℕ} {B : Type*} [DecidableEq B]
    (S : Finset (TreePattern d 1 B)) : Matrix B B ℝ :=
  Matrix.of fun b c ↦ ∑ p ∈ S, if p.root = b then
    ((Finset.univ.filter fun i : Fin d ↦ p.label (FreeMonoid.of i) = some c).card : ℝ)
  else 0

theorem xiMatrix_def {d : ℕ} {B : Type*} [DecidableEq B]
    (S : Finset (TreePattern d 1 B)) (b c : B) :
    xiMatrix S b c = ∑ p ∈ S, if p.root = b then
      ((Finset.univ.filter fun i : Fin d ↦ p.label (FreeMonoid.of i) = some c).card : ℝ)
    else 0 := rfl

theorem xiMatrix_nonneg {d : ℕ} {B : Type*} [DecidableEq B]
    (S : Finset (TreePattern d 1 B)) (b c : B) : 0 ≤ xiMatrix S b c := by
  refine Finset.sum_nonneg fun p _ ↦ ?_
  split_ifs
  · exact Nat.cast_nonneg _
  · exact le_rfl

theorem xiMatrix_apply_of_rootInjective {d : ℕ} {B : Type*} [DecidableEq B]
    {S : Finset (TreePattern d 1 B)} (hInj : RootInjective S)
    {p : TreePattern d 1 B} (hp : p ∈ S) (c : B) :
    xiMatrix S p.root c =
      ((Finset.univ.filter fun i : Fin d ↦ p.label (FreeMonoid.of i) = some c).card : ℝ) := by
  classical
  rw [xiMatrix_def, Finset.sum_eq_single p]
  · simp
  · intro q hq hqp
    have hroot : q.root ≠ p.root := fun h ↦ hqp (hInj q hq p hp h)
    simp [hroot]
  · intro hnot
    exact absurd hp hnot

/-- Exact generation-count identity: for any `1`-spread model `S` with `RootInjective S`, any
`p ∈ S`, any `c : B`, and every `n : ℕ`,
`(M^n)_{p(1), c} = O_c(\tau_p^\infty|_{F_{\tau_p} \cap \Sigma^n})`. -/
theorem xiMatrix_pow_apply_eq_occCount {d : ℕ} {B : Type*} [Fintype B] [DecidableEq B]
    {S : Finset (TreePattern d 1 B)} (hS : IsSpreadModel 1 S) (hInj : RootInjective S)
    {p : TreePattern d 1 B} (hp : p ∈ S) (c : B) (n : ℕ) :
    (xiMatrix S ^ n) p.root c = (occCount (inducedInf S p) (sigmaShell d n) c : ℝ) := by
  classical
  induction n generalizing p with
  | zero =>
    rw [pow_zero, Matrix.one_apply, sigmaShell_zero, occCount_def]
    have hfilt : (Finset.filter (fun g ↦ inducedInf S p g = some c)
        ({1} : Finset (FreeMonoid (Fin d)))) = if p.root = c then {1} else ∅ := by
      ext g; split_ifs with hpc
      · simp only [Finset.mem_filter, Finset.mem_singleton]
        exact ⟨fun h ↦ h.1, by rintro rfl; exact ⟨rfl, by simp [hpc]⟩⟩
      · simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false,
          not_and]; rintro rfl; simp [hpc]
    rw [hfilt]; split_ifs <;> simp
  | succ n ih =>
    rw [pow_succ', Matrix.mul_apply]
    have hcard_shell : occCount (inducedInf S p) (sigmaShell d (n + 1)) c =
        ∑ i : Fin d, (((sigmaShell d n).map (mulLeftEmbedding (FreeMonoid.of i))).filter
          fun g ↦ inducedInf S p g = some c).card := by
      have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin d)) : Set (Fin d))
          (fun i : Fin d ↦ ((sigmaShell d n).map (mulLeftEmbedding (FreeMonoid.of i))).filter
            fun g ↦ inducedInf S p g = some c) := fun i _ j _ hij ↦
        Finset.disjoint_left.mpr fun w hw₁ hw₂ ↦ by
          simp only [Finset.mem_filter, Finset.mem_map, mulLeftEmbedding_apply] at hw₁ hw₂
          rcases hw₁.1 with ⟨u, _, rfl⟩; rcases hw₂.1 with ⟨v, _, huv⟩
          have hlen := congrArg FreeMonoid.toList huv
          simp only [FreeMonoid.toList_mul, FreeMonoid.toList_of, List.singleton_append,
            List.cons.injEq] at hlen; exact hij hlen.1.symm
      have hfilt_shell : ((sigmaShell d (n + 1)).filter fun g ↦ inducedInf S p g = some c) =
          Finset.univ.disjiUnion (fun i : Fin d ↦ ((sigmaShell d n).map
            (mulLeftEmbedding (FreeMonoid.of i))).filter
              fun g ↦ inducedInf S p g = some c) hdisj := by
        ext g
        simp only [sigmaShell, SymbolicDynamics.FullShift.wordsOfLength_succ,
          Finset.mem_filter, Finset.mem_disjiUnion, Finset.mem_univ, true_and]
        exact ⟨fun ⟨⟨i, hi⟩, hp⟩ ↦ ⟨i, hi, hp⟩, fun ⟨i, hi, hp⟩ ↦ ⟨⟨i, hi⟩, hp⟩⟩
      rw [occCount_def, hfilt_shell, Finset.card_disjiUnion]
    rw [hcard_shell]; simp only [Nat.cast_sum]
    have hchild : ∀ i : Fin d,
        ((((sigmaShell d n).map (mulLeftEmbedding (FreeMonoid.of i))).filter
            fun g ↦ inducedInf S p g = some c).card : ℝ) =
          ∑ b : B, if p.label (FreeMonoid.of i) = some b then (xiMatrix S ^ n) b c else 0 := by
      intro i
      cases hstep : inducedStep S p i with
      | none =>
        have hnone := (inducedStep_eq_none_iff hS hp i).mp hstep
        have hempty : ((sigmaShell d n).map (mulLeftEmbedding (FreeMonoid.of i))).filter
            (fun g ↦ inducedInf S p g = some c) = ∅ := by
          ext g; simp only [Finset.mem_filter, Finset.mem_map, mulLeftEmbedding_apply,
            Finset.notMem_empty, iff_false, not_and]
          rintro ⟨u, _, rfl⟩; simp [inducedInf_of_mul, hstep]
        rw [hempty, Finset.card_empty, Nat.cast_zero]; symm
        exact Finset.sum_eq_zero fun b _ ↦ by simp [hnone]
      | some q =>
        have hq := (inducedStep_one_eq_some_iff hS hp i).mp hstep
        have hfilt : (((sigmaShell d n).map (mulLeftEmbedding (FreeMonoid.of i))).filter
            fun g ↦ inducedInf S p g = some c) =
            ((sigmaShell d n).filter fun u ↦ inducedInf S q u = some c).map
              (mulLeftEmbedding (FreeMonoid.of i)) := by
          ext g; simp only [Finset.mem_filter, Finset.mem_map, mulLeftEmbedding_apply]
          constructor
          · rintro ⟨⟨u, hu, rfl⟩, hinf⟩
            exact ⟨u, ⟨hu, by simpa [inducedInf_of_mul, hstep] using hinf⟩, rfl⟩
          · rintro ⟨u, ⟨hu, hinf⟩, rfl⟩
            exact ⟨⟨u, hu, rfl⟩, by simpa [inducedInf_of_mul, hstep] using hinf⟩
        rw [hfilt, Finset.card_map, ← occCount_def, ← ih hq.1]; symm
        rw [Finset.sum_eq_single q.root]
        · simp [hq.2]
        · intro b _ hb; simp [hq.2, hb.symm]
        · intro hnot; exact absurd (Finset.mem_univ q.root) hnot
    simp_rw [hchild]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [xiMatrix_apply_of_rootInjective hInj hp b]
    have hsum : (∑ i : Fin d, if p.label (FreeMonoid.of i) = some b then
        (xiMatrix S ^ n) b c else 0) =
        ((Finset.univ.filter fun i : Fin d ↦ p.label (FreeMonoid.of i) = some b).card : ℝ) *
          (xiMatrix S ^ n) b c := by rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    exact hsum.symm

/-- Row sum of `xiMatrix S ^ n` at row `p.root` equals `|F_{\tau_p} \cap \Sigma^n|`. -/
theorem xiMatrix_pow_rowSum_eq_card_suppOn {d : ℕ} {B : Type*} [Fintype B] [DecidableEq B]
    {S : Finset (TreePattern d 1 B)} (hS : IsSpreadModel 1 S) (hInj : RootInjective S)
    {p : TreePattern d 1 B} (hp : p ∈ S) (n : ℕ) :
    (∑ c : B, (xiMatrix S ^ n) p.root c) =
      ((suppOn (inducedInf S p) (sigmaShell d n)).card : ℝ) := by
  simp_rw [xiMatrix_pow_apply_eq_occCount hS hInj hp _ n, ← Nat.cast_sum,
    sum_occCount_eq_card_suppOn]

end XiMatrix

/-! ### Induced higher-order alphabets and spread models (`Sections 2.2-2.4`) -/

section InducedSpreadModels

/-- Lift an `m`-pattern `p` (`k <= m`) to an `(m - k)`-pattern whose label at `g` (`|g| <= m - k`)
is the `k`-subpattern of `p` rooted at `g`. -/
def TreePattern.liftSubpatterns {d m : ℕ} {B : Type*} (p : TreePattern d m B) (k : ℕ) :
    TreePattern d (m - k) (TreePattern d k B) where
  label g := if wordLen g ≤ m - k then
    if hh : (p.label g).isSome then some (p.subpattern g hh k) else none else none
  root_isSome := by simp
  depth_le g q hg := by split_ifs at hg with hlen hh; exact hlen
  prefix_closed u i hu := by
    split_ifs at hu with hlen hh
    · have hlu : wordLen u ≤ m - k := by rw [wordLen_mul, wordLen_of] at hlen; omega
      simp [hlu, p.prefix_closed u i hh]
    · simp at hu
    · simp at hu

@[simp]
theorem TreePattern.liftSubpatterns_root {d m : ℕ} {B : Type*} (p : TreePattern d m B) (k : ℕ) :
    (p.liftSubpatterns k).root = p.truncate k := by
  have h1 := TreePattern.label_one (p.liftSubpatterns k)
  change (if wordLen (1 : FreeMonoid (Fin d)) ≤ m - k then
    if hh : (p.label 1).isSome then some (p.subpattern 1 hh k) else none else none) = _ at h1
  split_ifs at h1; simp only [TreePattern.subpattern_one, Option.some.injEq] at h1; exact h1.symm

theorem TreePattern.liftSubpatterns_isSome {d m : ℕ} {B : Type*} (p : TreePattern d m B)
    (k : ℕ) (g : FreeMonoid (Fin d)) :
    ((p.liftSubpatterns k).label g).isSome ↔ wordLen g ≤ m - k ∧ (p.label g).isSome := by
  simp only [TreePattern.liftSubpatterns]; split_ifs with hlen hh <;> simp [*]

/-- Lift a `(k + 1)`-pattern `p` to a `1`-pattern over `k`-patterns (`p.truncate k` at root,
`p.subpattern (of i) _ k` at child `i`). -/
def TreePattern.liftOne {d k : ℕ} {B : Type*} (p : TreePattern d (k + 1) B) :
    TreePattern d 1 (TreePattern d k B) :=
  TreePattern.ofChildren (p.truncate k) fun i ↦
    if hi : (p.label (FreeMonoid.of i)).isSome then some (p.subpattern (FreeMonoid.of i) hi k)
    else none

@[simp]
theorem TreePattern.liftOne_root {d k : ℕ} {B : Type*} (p : TreePattern d (k + 1) B) :
    p.liftOne.root = p.truncate k := TreePattern.ofChildren_root _ _

@[simp]
theorem TreePattern.liftOne_of_isSome {d k : ℕ} {B : Type*} (p : TreePattern d (k + 1) B)
    (i : Fin d) :
    (p.liftOne.label (FreeMonoid.of i)).isSome ↔ (p.label (FreeMonoid.of i)).isSome := by
  simp only [TreePattern.liftOne, TreePattern.ofChildren_of]; split_ifs with hi <;> simp [hi]

/-- Truncating `p.liftSubpatterns k` recovers `q.liftSubpatterns k` iff `p` and `q` share the same
`(m - 1)`-truncation when `k + 1 <= m`. -/
theorem TreePattern.liftSubpatterns_truncate_eq_iff {d m k : ℕ} {B : Type*} (hk : k + 1 ≤ m)
    (p q : TreePattern d m B) :
    (p.liftSubpatterns k).truncate (m - k - 1) = (q.liftSubpatterns k).truncate (m - k - 1) ↔
      p.truncate (m - 1) = q.truncate (m - 1) := by
  constructor
  · intro heq; refine TreePattern.ext (funext fun w ↦ ?_); simp only [TreePattern.truncate_label]
    split_ifs with hw
    · let g : FreeMonoid (Fin d) := FreeMonoid.ofList (w.toList.take (m - k - 1))
      let u : FreeMonoid (Fin d) := FreeMonoid.ofList (w.toList.drop (m - k - 1))
      have hgu : g * u = w := by
        rw [← FreeMonoid.ofList_append, List.take_append_drop, FreeMonoid.ofList_toList]
      have hg_len : wordLen g ≤ m - k - 1 := by simp [g]
      have hu_len : wordLen u ≤ k := by simp only [u, List.length_drop, wordLen] at hw ⊢; omega
      have hglab := congrArg
        (fun t : TreePattern d (m - k - 1) (TreePattern d k B) ↦ t.label g) heq
      have hg_le : wordLen g ≤ m - k := by omega
      simp only [TreePattern.truncate_label, hg_len, ↓reduceIte, TreePattern.liftSubpatterns,
        hg_le] at hglab
      by_cases hp : (p.label g).isSome <;> by_cases hq : (q.label g).isSome
      · simp only [hp, hq, ↓reduceDIte, Option.some.injEq] at hglab
        have hsub := congrArg (fun t : TreePattern d k B ↦ t.label u) hglab
        simp only [TreePattern.subpattern_label, hu_len, ↓reduceIte, hgu] at hsub; exact hsub
      · simp [hp, hq] at hglab
      · simp [hp, hq] at hglab
      · cases hpw : p.label w with
        | none =>
          cases hqw : q.label w with
          | none => rfl
          | some b =>
            have hcl := q.isPrefixClosed_support
            rw [SymbolicDynamics.FullShift.isPrefixClosed_iff] at hcl
            exact absurd (TreePattern.mem_support.mp
              (hcl (TreePattern.mem_support.mpr (by rw [hqw]; rfl)) hgu)) hq
        | some b =>
          have hcl := p.isPrefixClosed_support
          rw [SymbolicDynamics.FullShift.isPrefixClosed_iff] at hcl
          exact absurd (TreePattern.mem_support.mp
            (hcl (TreePattern.mem_support.mpr (by rw [hpw]; rfl)) hgu)) hp
    · rfl
  · intro heq; refine TreePattern.ext (funext fun g ↦ ?_); simp only [TreePattern.truncate_label]
    split_ifs with hg
    · have hg_le : wordLen g ≤ m - k := by omega
      simp only [TreePattern.liftSubpatterns, hg_le, ↓reduceIte]
      have hlabel_eq : ∀ u, wordLen u ≤ k → p.label (g * u) = q.label (g * u) := by
        intro u hu; have hwu : wordLen (g * u) ≤ m - 1 := by rw [wordLen_mul]; omega
        have h := congrArg (fun t : TreePattern d (m - 1) B ↦ t.label (g * u)) heq
        simp only [TreePattern.truncate_label, hwu, ↓reduceIte] at h; exact h
      have hg0 := hlabel_eq 1 (Nat.zero_le k); rw [mul_one] at hg0
      by_cases hp : (p.label g).isSome <;> by_cases hq : (q.label g).isSome
      · simp only [hp, hq, ↓reduceDIte, Option.some.injEq]
        refine TreePattern.ext (funext fun u ↦ ?_); simp only [TreePattern.subpattern_label]
        split_ifs with hu
        · exact hlabel_eq u hu
        · rfl
      · rw [hg0] at hp; exact absurd hp hq
      · rw [hg0] at hp; exact absurd hq hp
      · simp [hp, hq]
    · rfl

/-- The induced `k`-pattern alphabet `B^{[k]}` for `k < m`: all `k`-subpatterns of `p ∈ S`. -/
def inducedLowerAlphabet {d m : ℕ} {B : Type*} [DecidableEq B]
    (S : Finset (TreePattern d m B)) (k : ℕ) : Finset (TreePattern d k B) :=
  S.biUnion fun p ↦ (deltaLe d (m - k)).image fun g ↦
    if hh : (p.label g).isSome then p.subpattern g hh k else p.truncate k

/-- The induced `(m - k)`-spread model `S^{[m-k]}` (`k + 1 <= m`), giving `S^{[m]}` at
`k = m - 1`. -/
def inducedLowerSpread {d m : ℕ} {B : Type*} [DecidableEq B]
    (S : Finset (TreePattern d m B)) (k : ℕ) :
    Finset (TreePattern d (m - k) (TreePattern d k B)) :=
  S.image fun p ↦ p.liftSubpatterns k

private theorem liftSubpatterns_step_match {d m k : ℕ} {B : Type*} (hk : k + 1 ≤ m)
    {p q : TreePattern d m B} {i : Fin d} (hi : (p.label (FreeMonoid.of i)).isSome)
    (hi' : ((p.liftSubpatterns k).label (FreeMonoid.of i)).isSome)
    (hqtr : q.truncate (m - 1) = p.subpattern (FreeMonoid.of i) hi (m - 1)) :
    (q.liftSubpatterns k).truncate (m - k - 1) =
      (p.liftSubpatterns k).subpattern (FreeMonoid.of i) hi' (m - k - 1) := by
  refine TreePattern.ext (funext fun g ↦ ?_)
  simp only [TreePattern.truncate_label, TreePattern.subpattern_label]
  split_ifs with hg
  · have hg_le : wordLen g ≤ m - k := by omega
    have hfg_le : wordLen (FreeMonoid.of i * g) ≤ m - k := by rw [wordLen_mul, wordLen_of]; omega
    simp only [TreePattern.liftSubpatterns, hg_le, hfg_le, ↓reduceIte]
    have hq_sub : ∀ u, wordLen u ≤ k → q.label (g * u) = p.label (FreeMonoid.of i * g * u) := by
      intro u hu; have hgu_len : wordLen (g * u) ≤ m - 1 := by rw [wordLen_mul]; omega
      have h := congrArg (fun t : TreePattern d (m - 1) B ↦ t.label (g * u)) hqtr
      simp only [TreePattern.truncate_label, TreePattern.subpattern_label, hgu_len, ↓reduceIte] at h
      simpa [mul_assoc] using h
    have h0 := hq_sub 1 (Nat.zero_le k); rw [mul_one, mul_one] at h0
    by_cases hqg : (q.label g).isSome <;> by_cases hpg : (p.label (FreeMonoid.of i * g)).isSome
    · simp only [hqg, hpg, ↓reduceDIte, Option.some.injEq]
      refine TreePattern.ext (funext fun u ↦ ?_); simp only [TreePattern.subpattern_label]
      split_ifs with hu
      · simpa [mul_assoc] using hq_sub u hu
      · rfl
    · rw [h0] at hqg; exact absurd hqg hpg
    · rw [h0] at hqg; exact absurd hpg hqg
    · simp [hqg, hpg]
  · rfl

/-- If `S` is an `m`-spread model and `k + 1 <= m`, then `S^{[m-k]}` is an `(m - k)`-spread
model over `TreePattern d k B`. -/
theorem isSpreadModel_inducedLowerSpread {d m k : ℕ} {B : Type*} [DecidableEq B]
    {S : Finset (TreePattern d m B)} (hS : IsSpreadModel m S) (hk : k + 1 ≤ m) :
    IsSpreadModel (m - k) (inducedLowerSpread S k) := by
  refine ⟨by omega, fun p' hp' i hi' ↦ ?_⟩
  rcases Finset.mem_image.mp hp' with ⟨p, hpS, rfl⟩
  have hi : (p.label (FreeMonoid.of i)).isSome :=
    ((TreePattern.liftSubpatterns_isSome p k (FreeMonoid.of i)).mp hi').2
  obtain ⟨q, ⟨hqS, hqtr⟩, hq_uniq⟩ := hS.2 p hpS i hi
  have hmatch := liftSubpatterns_step_match hk hi hi' hqtr
  refine ⟨q.liftSubpatterns k, ⟨Finset.mem_image_of_mem _ hqS, hmatch⟩, ?_⟩
  rintro r' ⟨hr', hrmatch⟩
  rcases Finset.mem_image.mp hr' with ⟨r, hrS, rfl⟩
  have hreq : (r.liftSubpatterns k).truncate (m - k - 1) =
      (q.liftSubpatterns k).truncate (m - k - 1) := hrmatch.trans hmatch.symm
  rw [TreePattern.liftSubpatterns_truncate_eq_iff hk] at hreq
  rw [hq_uniq r ⟨hrS, hreq.trans hqtr⟩]

/-- Induced `k`-pattern alphabet `B^{[k]} = {\tau_p^k : p ∈ S}` for a `1`-spread model `S`. -/
noncomputable def inducedIterAlphabet {d m : ℕ} {B : Type*} [DecidableEq B]
    (S : Finset (TreePattern d m B)) (k : ℕ) : Finset (TreePattern d k B) :=
  S.image fun p ↦ inducedIter S p k

/-- Induced `1`-spread model `S^{[k+1]}` over `TreePattern d k B` from an `m`-spread model `S`. -/
noncomputable def inducedOneSpread {d m : ℕ} {B : Type*} [DecidableEq B]
    (S : Finset (TreePattern d m B)) (k : ℕ) :
    Finset (TreePattern d 1 (TreePattern d k B)) :=
  S.image fun p ↦ (inducedIter S p (k + 1)).liftOne

private theorem liftOne_inducedIter_of_eq {d : ℕ} {B : Type*}
    {S : Finset (TreePattern d 1 B)} (hS : IsSpreadModel 1 S) {p q : TreePattern d 1 B}
    (hp : p ∈ S) (k : ℕ) (i : Fin d) (hstep : inducedStep S p i = some q) :
    (inducedIter S p (k + 1)).liftOne.label (FreeMonoid.of i) = some (inducedIter S q k) := by
  have hq : q ∈ S ∧ p.label (FreeMonoid.of i) = some q.root :=
    (inducedStep_one_eq_some_iff hS hp i).mp hstep
  have hpi : ((inducedIter S p (k + 1)).label (FreeMonoid.of i)).isSome := by
    rw [inducedIter_label]
    split_ifs with hlen
    · rw [inducedInf_eq_label_of_le hS hp (by simp), hq.2]; rfl
    · simp at hlen
  simp only [TreePattern.liftOne, TreePattern.ofChildren_of, hpi, ↓reduceDIte, Option.some.injEq]
  refine TreePattern.ext (funext fun u ↦ ?_)
  have hwu : wordLen (FreeMonoid.of i * u) ≤ k + 1 ↔ wordLen u ≤ k := by
    rw [wordLen_mul, wordLen_of]; omega
  simp only [TreePattern.subpattern_label, inducedIter_label, hwu]
  split_ifs
  · rw [inducedInf_of_mul, hstep]; rfl
  · rfl

private theorem liftOne_inducedIter_none {d : ℕ} {B : Type*}
    {S : Finset (TreePattern d 1 B)} (hS : IsSpreadModel 1 S) {p : TreePattern d 1 B}
    (hp : p ∈ S) (k : ℕ) {i : Fin d} (hnone : p.label (FreeMonoid.of i) = none) :
    (inducedIter S p (k + 1)).liftOne.label (FreeMonoid.of i) = none := by
  simp only [TreePattern.liftOne, TreePattern.ofChildren_of]
  rw [dite_eq_right_iff]
  intro hi
  have hinf := inducedInf_eq_label_of_le hS hp (by simp : wordLen (FreeMonoid.of i) ≤ 1)
  rw [inducedIter_label] at hi
  split_ifs at hi with hlen
  · simp [hinf, hnone] at hi
  · simp at hlen

theorem isSpreadModel_inducedOneSpread {d : ℕ} {B : Type*} [DecidableEq B]
    {S : Finset (TreePattern d 1 B)} (hS : IsSpreadModel 1 S) (hInj : RootInjective S) (k : ℕ) :
    IsSpreadModel 1 (inducedOneSpread S k) := by
  refine ⟨le_rfl, fun p' hp' i hi' ↦ ?_⟩
  rcases Finset.mem_image.mp hp' with ⟨p, hpS, rfl⟩
  have hi : (p.label (FreeMonoid.of i)).isSome := by
    rw [TreePattern.liftOne_of_isSome, inducedIter_label] at hi'
    split_ifs at hi' with hlen
    · rwa [inducedInf_eq_label_of_le hS hpS (by simp)] at hi'
    · simp at hlen
  obtain ⟨q, ⟨hqS, hqtr⟩, _⟩ := hS.2 p hpS i hi
  have hstep : inducedStep S p i = some q := (inducedStep_eq_some_iff hS hpS i).mpr ⟨hqS, hi, hqtr⟩
  let q' := (inducedIter S q (k + 1)).liftOne
  have hmatch : q'.truncate 0 =
      (inducedIter S p (k + 1)).liftOne.subpattern (FreeMonoid.of i) hi' 0 := by
    refine TreePattern.ext_zero ?_
    rw [TreePattern.truncate_root, TreePattern.liftOne_root,
      inducedIter_truncate S q (Nat.le_succ k), ← Option.some_inj, TreePattern.subpattern_root_eq,
      liftOne_inducedIter_of_eq hS hpS k i hstep]
  refine ⟨q', ⟨Finset.mem_image_of_mem _ hqS, hmatch⟩, ?_⟩
  rintro r' ⟨hr', hrmatch⟩
  rcases Finset.mem_image.mp hr' with ⟨r, hrS, rfl⟩
  have hroot := congrArg (fun t : TreePattern d 0 (TreePattern d k B) ↦ t.root.root)
    (hrmatch.trans hmatch.symm)
  dsimp only [q'] at hroot; simp only [TreePattern.truncate_root, TreePattern.liftOne_root] at hroot
  rw [inducedIter_root, inducedIter_root] at hroot; rw [hInj r hrS q hqS hroot]

theorem rootInjective_inducedOneSpread {d m : ℕ} {B : Type*} [DecidableEq B]
    {S : Finset (TreePattern d m B)} (hInj : RootInjective S) (k : ℕ) :
    RootInjective (inducedOneSpread S k) := by
  rintro p' hp' q' hq' hpq
  rcases Finset.mem_image.mp hp' with ⟨p, hpS, rfl⟩
  rcases Finset.mem_image.mp hq' with ⟨q, hqS, rfl⟩
  have hroot := congrArg (fun t : TreePattern d k B ↦ t.root)
    (by simpa only [TreePattern.liftOne_root] using hpq)
  simp only [TreePattern.truncate_root, inducedIter_root] at hroot
  rw [hInj p hpS q hqS hroot]

/-- Matrix entry equality `M^{[k+1]}_{\tau_p^k, \tau_q^k} = M_{p(1), q(1)}` for the induced
`1`-spread model `S^{[k+1]}`. -/
theorem xiMatrix_inducedOneSpread_eq {d : ℕ} {B : Type*} [DecidableEq B]
    {S : Finset (TreePattern d 1 B)} (hS : IsSpreadModel 1 S) (hInj : RootInjective S)
    {p q : TreePattern d 1 B} (hp : p ∈ S) (hq : q ∈ S) (k : ℕ) :
    xiMatrix (inducedOneSpread S k) (inducedIter S p k) (inducedIter S q k) =
      xiMatrix S p.root q.root := by
  have hp' : (inducedIter S p (k + 1)).liftOne ∈ inducedOneSpread S k :=
    Finset.mem_image_of_mem _ hp
  have hpr : (inducedIter S p (k + 1)).liftOne.root = inducedIter S p k := by
    rw [TreePattern.liftOne_root, inducedIter_truncate S p (Nat.le_succ k)]
  rw [← hpr, xiMatrix_apply_of_rootInjective (rootInjective_inducedOneSpread hInj k) hp',
    xiMatrix_apply_of_rootInjective hInj hp]
  congr 2; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; constructor
  · intro hlab
    cases hstep : inducedStep S p i with
    | none =>
      rw [liftOne_inducedIter_none hS hp k ((inducedStep_eq_none_iff hS hp i).mp hstep)] at hlab
      simp at hlab
    | some r =>
      have hrlab := liftOne_inducedIter_of_eq hS hp k i hstep
      rw [hrlab, Option.some.injEq] at hlab
      have hreq := congrArg TreePattern.root hlab; simp only [inducedIter_root] at hreq
      exact ((inducedStep_one_eq_some_iff hS hp i).mp hstep).2.trans (congrArg some hreq)
  · intro hlab
    exact liftOne_inducedIter_of_eq hS hp k i ((inducedStep_one_eq_some_iff hS hp i).mpr ⟨hq, hlab⟩)

theorem inducedWalk_inducedOneSpread {d : ℕ} {B : Type*} [DecidableEq B]
    {S : Finset (TreePattern d 1 B)} (hS : IsSpreadModel 1 S) (hInj : RootInjective S)
    {p : TreePattern d 1 B} (hp : p ∈ S) (k : ℕ) (g : FreeMonoid (Fin d)) :
    inducedWalk (inducedOneSpread S k) ((inducedIter S p (k + 1)).liftOne) g =
      (inducedWalk S p g).map fun q ↦ (inducedIter S q (k + 1)).liftOne := by
  have h1 := isSpreadModel_inducedOneSpread hS hInj k
  have aux : ∀ (l : List (Fin d)) (p : TreePattern d 1 B), p ∈ S →
      inducedWalkList (inducedOneSpread S k) ((inducedIter S p (k + 1)).liftOne) l =
        (inducedWalkList S p l).map fun q ↦ (inducedIter S q (k + 1)).liftOne := by
    intro l; induction l with
    | nil => intro p _; simp [inducedWalkList]
    | cons i l ih =>
      intro p hp; simp only [inducedWalkList]
      cases hstep : inducedStep S p i with
      | none =>
        have hnone' : inducedStep (inducedOneSpread S k)
            ((inducedIter S p (k + 1)).liftOne) i = none := by
          rw [inducedStep_eq_none_iff h1 (Finset.mem_image_of_mem _ hp)]
          exact liftOne_inducedIter_none hS hp k ((inducedStep_eq_none_iff hS hp i).mp hstep)
        rw [hnone']; rfl
      | some q =>
        have hq := (inducedStep_one_eq_some_iff hS hp i).mp hstep
        have hstep' : inducedStep (inducedOneSpread S k)
            ((inducedIter S p (k + 1)).liftOne) i = some ((inducedIter S q (k + 1)).liftOne) := by
          rw [inducedStep_one_eq_some_iff h1 (Finset.mem_image_of_mem _ hp)]
          refine ⟨Finset.mem_image_of_mem _ hq.1, ?_⟩
          rw [TreePattern.liftOne_root, inducedIter_truncate S q (Nat.le_succ k)]
          exact liftOne_inducedIter_of_eq hS hp k i hstep
        rw [hstep']; exact ih q hq.1
  exact aux g.toList p hp

theorem inducedInf_inducedOneSpread {d : ℕ} {B : Type*} [DecidableEq B]
    {S : Finset (TreePattern d 1 B)} (hS : IsSpreadModel 1 S) (hInj : RootInjective S)
    {p : TreePattern d 1 B} (hp : p ∈ S) (k : ℕ) (g : FreeMonoid (Fin d)) :
    inducedInf (inducedOneSpread S k) ((inducedIter S p (k + 1)).liftOne) g =
      (inducedWalk S p g).map fun q ↦ inducedIter S q k := by
  rw [inducedInf, inducedWalk_inducedOneSpread hS hInj hp k g, Option.map_map]
  congr 1; ext q; simp [TreePattern.liftOne_root, inducedIter_truncate S q (Nat.le_succ k)]

theorem prefixInjective_inducedLowerSpread {d m k : ℕ} {B : Type*} [DecidableEq B]
    {S : Finset (TreePattern d m B)} (hk : k + 1 ≤ m) (hPre : PrefixInjective m S) :
    PrefixInjective (m - k) (inducedLowerSpread S k) := by
  rintro p' hp' q' hq' hpq
  rcases Finset.mem_image.mp hp' with ⟨p, hpS, rfl⟩
  rcases Finset.mem_image.mp hq' with ⟨q, hqS, rfl⟩
  rw [TreePattern.liftSubpatterns_truncate_eq_iff hk] at hpq; rw [hPre p hpS q hqS hpq]

theorem inducedWalk_inducedLowerSpread {d m k : ℕ} {B : Type*} [DecidableEq B]
    {S : Finset (TreePattern d m B)} (hS : IsSpreadModel m S) (hk : k + 1 ≤ m)
    {p : TreePattern d m B} (hp : p ∈ S) (g : FreeMonoid (Fin d)) :
    inducedWalk (inducedLowerSpread S k) (p.liftSubpatterns k) g =
      (inducedWalk S p g).map fun q ↦ q.liftSubpatterns k := by
  have h1 := isSpreadModel_inducedLowerSpread hS hk
  have aux : ∀ (l : List (Fin d)) (p : TreePattern d m B), p ∈ S →
      inducedWalkList (inducedLowerSpread S k) (p.liftSubpatterns k) l =
        (inducedWalkList S p l).map fun q ↦ q.liftSubpatterns k := by
    intro l; induction l with
    | nil => intro p _; simp [inducedWalkList]
    | cons i l ih =>
      intro p hp; simp only [inducedWalkList]
      cases hstep : inducedStep S p i with
      | none =>
        have hnone := (inducedStep_eq_none_iff hS hp i).mp hstep
        have hnone' : inducedStep (inducedLowerSpread S k) (p.liftSubpatterns k) i = none := by
          rw [inducedStep_eq_none_iff h1 (Finset.mem_image_of_mem _ hp)]
          simp [TreePattern.liftSubpatterns, hnone]
        rw [hnone']; rfl
      | some q =>
        obtain ⟨hqS, hi, hqtr⟩ := (inducedStep_eq_some_iff hS hp i).mp hstep
        have hi' : ((p.liftSubpatterns k).label (FreeMonoid.of i)).isSome :=
          (TreePattern.liftSubpatterns_isSome p k (FreeMonoid.of i)).mpr
            ⟨by rw [wordLen_of]; omega, hi⟩
        have hstep' : inducedStep (inducedLowerSpread S k) (p.liftSubpatterns k) i =
            some (q.liftSubpatterns k) :=
          (inducedStep_eq_some_iff h1 (Finset.mem_image_of_mem _ hp) i).mpr
            ⟨Finset.mem_image_of_mem _ hqS, hi', liftSubpatterns_step_match hk hi hi' hqtr⟩
        rw [hstep']; exact ih q hqS
  exact aux g.toList p hp

theorem inducedInf_inducedLowerSpread {d m k : ℕ} {B : Type*} [DecidableEq B]
    {S : Finset (TreePattern d m B)} (hS : IsSpreadModel m S) (hk : k + 1 ≤ m)
    {p : TreePattern d m B} (hp : p ∈ S) (g : FreeMonoid (Fin d)) :
    inducedInf (inducedLowerSpread S k) (p.liftSubpatterns k) g =
      (inducedWalk S p g).map fun q ↦ q.truncate k := by
  rw [inducedInf, inducedWalk_inducedLowerSpread hS hk hp g, Option.map_map]
  congr 1; funext q; exact TreePattern.liftSubpatterns_root q k

/-- Fiber `\theta_b = \{ \mathbf{b} \in \mathbf{B}^{[m-1]} : \mathbf{b}(1) = b \}` of
`(m - 1)`-patterns with root `b`. -/
def thetaFiber {d m : ℕ} {B : Type*} [DecidableEq B]
    (Bk : Finset (TreePattern d (m - 1) B)) (b : B) : Finset (TreePattern d (m - 1) B) :=
  Bk.filter fun p ↦ p.root = b

/-- Fiber `\Gamma_a^k = \{ p \in S : \Phi^{[k]}(\tau_p^k) = a \}` of patterns whose induced
`k`-pattern maps to `a`. -/
noncomputable def gammaFiber {d k : ℕ} {B A : Type*} [DecidableEq A]
    (S : Finset (TreePattern d 1 B)) (Φk : TreePattern d k B → A) (a : A) :
    Finset (TreePattern d 1 B) :=
  S.filter fun p ↦ Φk (inducedIter S p k) = a

end InducedSpreadModels

/-! ### Non-vacuous `1`-spread model witness -/

section Witnesses

/-- First `1`-pattern `(0; 0, 1, 2)` in the three-type topological witness model. -/
def witnessP0 : TreePattern 3 1 (Fin 3) := TreePattern.ofChildren 0 fun i ↦ some i

/-- Second `1`-pattern `(1; 0, 1, 2)` in the three-type topological witness model. -/
def witnessP1 : TreePattern 3 1 (Fin 3) := TreePattern.ofChildren 1 fun i ↦ some i

/-- Third `1`-pattern `(2; 0, 1)` in the three-type topological witness model. -/
def witnessP2 : TreePattern 3 1 (Fin 3) :=
  TreePattern.ofChildren 2 fun i ↦ if i = 2 then none else some i

/-- Three-type `1`-spread model witnessing `IsSpreadModel` and `RootBijective`. -/
def witnessS411 : Finset (TreePattern 3 1 (Fin 3)) := {witnessP0, witnessP1, witnessP2}

theorem witnessS411_rootBijective : RootBijective witnessS411 := by
  intro b; fin_cases b
  · exact ⟨witnessP0, ⟨by simp [witnessS411], rfl⟩, fun q ⟨hq, hqr⟩ ↦ by
      simp only [witnessS411, Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl | rfl <;> first | rfl | exact absurd hqr (by decide)⟩
  · exact ⟨witnessP1, ⟨by simp [witnessS411], rfl⟩, fun q ⟨hq, hqr⟩ ↦ by
      simp only [witnessS411, Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl | rfl <;> first | rfl | exact absurd hqr (by decide)⟩
  · exact ⟨witnessP2, ⟨by simp [witnessS411], rfl⟩, fun q ⟨hq, hqr⟩ ↦ by
      simp only [witnessS411, Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl | rfl <;> first | rfl | exact absurd hqr (by decide)⟩

theorem witnessS411_isSpreadModel : IsSpreadModel 1 witnessS411 :=
  witnessS411_rootBijective.isSpreadModel_one

theorem witnessS411_xiMatrix_2_2 : xiMatrix witnessS411 2 2 = 0 := by
  have h2 : witnessP2.root = (2 : Fin 3) := rfl
  rw [← h2, xiMatrix_apply_of_rootInjective witnessS411_rootBijective.rootInjective
    (by simp [witnessS411])]; simp [witnessP2]

end Witnesses

end Papers.arxiv_2501_01091
