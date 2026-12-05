module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mike Krebs, Alejandro Leyva, "Chromatic
   numbers of rank-two Abelian Cayley graphs", arXiv:2511.03028v1,
   https://arxiv.org/abs/2511.03028v1, DOI: https://doi.org/10.1007/s00373-026-03080-2. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Circulant
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Core Definitions for Rank-Two Abelian Cayley Graphs (`arXiv:2511.03028`)

Defines Cayley graphs (possibly with loops), standardized Abelian Cayley graphs (SACGs)
associated to integer Heuberger matrices, graph homomorphisms and isomorphisms, chromatic
numbers bridging directly to Mathlib's `SimpleGraph.circulantGraph` and
`SimpleGraph.chromaticNumber`, Heuberger circulants `C_n(a, b)`, modified Hermite normal form
(MHNF) for `3 × 2` matrices, and Conjecture 1.2.

## Main declarations

- `Papers.«arxiv-2511.03028».CayleyColorable`, `cayleyChromaticNumber`,
  `cayleyChromaticNumber_le_of_hom`, `sacgChromaticNumber_le_of_hom`
- `Papers.«arxiv-2511.03028».colSpan`, `SACGGroup`, `sacgGenSet`, `sacgSimpleGraph`
- `Papers.«arxiv-2511.03028».SACGLoop`, `SACGBipartite`, `SACGChromaticNumber`
- `Papers.«arxiv-2511.03028».SACGHom`, `SACGIso`, `sacgHom_of_iso`, `sacgHom_trans`
- `Papers.«arxiv-2511.03028».heubergerCirculant`, `IsHeubergerCirculantParams`, `IsMHNF`,
  `MainConjecture`

## Source correspondence

- `arXiv:2511.03028`, `main.tex`: Conjecture 1.2 (`conjecture`), Lemma 1.5
  (`lem:general-upper-bound`), Lemma 1.6(1, 6) (`lem:homomorphisms`), Definition 2.2 (Heuberger
  circulant), Definition 2.6 (MHNF).
-/

namespace Papers.arxiv_2511_03028

public section

/-- A subset `S` of an additive abelian group is symmetric if `s ∈ S → -s ∈ S`. -/
def IsSymmetricSet {G : Type*} [AddCommGroup G] (S : Set G) : Prop :=
  ∀ s ∈ S, -s ∈ S

/-- Proper `n`-colorability of the Cayley graph `Cay(G, S)` (possibly with loops when `0 ∈ S`). -/
def CayleyColorable (G : Type*) [AddCommGroup G] (S : Set G) (n : ℕ) : Prop :=
  ∃ c : G → Fin n, ∀ u v : G, v - u ∈ S → c u ≠ c v

/-- Chromatic number of the Cayley graph `Cay(G, S)` in `ℕ∞` (`⊤` whenever `0 ∈ S`). -/
noncomputable def cayleyChromaticNumber (G : Type*) [AddCommGroup G] (S : Set G) : ℕ∞ :=
  ⨅ (n : ℕ) (_ : CayleyColorable G S n), (n : ℕ∞)

/-- A Cayley graph homomorphism from `Cay(G₁, S₁)` to `Cay(G₂, S₂)`. -/
def CayleyHom {G₁ G₂ : Type*} [AddCommGroup G₁] [AddCommGroup G₂]
    (S₁ : Set G₁) (S₂ : Set G₂) (f : G₁ → G₂) : Prop :=
  ∀ u v : G₁, v - u ∈ S₁ → f v - f u ∈ S₂

/-- A Cayley graph isomorphism between `Cay(G₁, S₁)` and `Cay(G₂, S₂)`. -/
def CayleyIso {G₁ G₂ : Type*} [AddCommGroup G₁] [AddCommGroup G₂]
    (S₁ : Set G₁) (S₂ : Set G₂) (e : G₁ ≃ G₂) : Prop :=
  ∀ u v : G₁, v - u ∈ S₁ ↔ e v - e u ∈ S₂

lemma isSymmetricSet_iff {G : Type*} [AddCommGroup G] {S : Set G} :
    IsSymmetricSet S ↔ ∀ s ∈ S, -s ∈ S := by rfl

lemma cayleyColorable_iff {G : Type*} [AddCommGroup G] {S : Set G} {n : ℕ} :
    CayleyColorable G S n ↔ ∃ c : G → Fin n, ∀ u v : G, v - u ∈ S → c u ≠ c v := by rfl

lemma cayleyChromaticNumber_def (G : Type*) [AddCommGroup G] (S : Set G) :
    cayleyChromaticNumber G S = ⨅ (n : ℕ) (_ : CayleyColorable G S n), (n : ℕ∞) := by rfl

lemma cayleyHom_iff {G₁ G₂ : Type*} [AddCommGroup G₁] [AddCommGroup G₂]
    {S₁ : Set G₁} {S₂ : Set G₂} {f : G₁ → G₂} :
    CayleyHom S₁ S₂ f ↔ ∀ u v : G₁, v - u ∈ S₁ → f v - f u ∈ S₂ := by rfl

lemma cayleyIso_iff {G₁ G₂ : Type*} [AddCommGroup G₁] [AddCommGroup G₂]
    {S₁ : Set G₁} {S₂ : Set G₂} {e : G₁ ≃ G₂} :
    CayleyIso S₁ S₂ e ↔ ∀ u v : G₁, v - u ∈ S₁ ↔ e v - e u ∈ S₂ := by rfl

/-- A Cayley graph with a loop (`0 ∈ S`) has no proper `n`-coloring. -/
theorem not_cayleyColorable_of_zero_mem {G : Type*} [AddCommGroup G] {S : Set G}
    (h0 : (0 : G) ∈ S) (n : ℕ) : ¬ CayleyColorable G S n := by
  rintro ⟨c, hc⟩
  exact hc 0 0 (by simpa using h0) rfl

/-- A Cayley graph with a loop (`0 ∈ S`) has chromatic number `⊤` (`∞`). -/
theorem cayleyChromaticNumber_eq_top_of_zero_mem {G : Type*} [AddCommGroup G] {S : Set G}
    (h0 : (0 : G) ∈ S) : cayleyChromaticNumber G S = ⊤ := by
  rw [cayleyChromaticNumber_def]
  simp [not_cayleyColorable_of_zero_mem h0]

/-- When `0 ∉ S` and `S` is symmetric, adjacency in `SimpleGraph.circulantGraph S`
is `v - u ∈ S`. -/
theorem circulantGraph_adj_iff {G : Type*} [AddCommGroup G] {S : Set G}
    (h0 : (0 : G) ∉ S) (hsym : IsSymmetricSet S) (u v : G) :
    (SimpleGraph.circulantGraph S).Adj u v ↔ v - u ∈ S := by
  simp only [SimpleGraph.circulantGraph]
  constructor
  · rintro ⟨_, h | h⟩
    · have := hsym (u - v) h
      simpa [neg_sub] using this
    · exact h
  · intro h
    refine ⟨?_, Or.inr h⟩
    rintro rfl
    exact h0 (by simpa using h)

/-- When `0 ∉ S` and `S` is symmetric, `CayleyColorable G S n` agrees with
`(SimpleGraph.circulantGraph S).Colorable n`. -/
theorem cayleyColorable_iff_simpleGraph {G : Type*} [AddCommGroup G] {S : Set G}
    (h0 : (0 : G) ∉ S) (hsym : IsSymmetricSet S) (n : ℕ) :
    CayleyColorable G S n ↔ (SimpleGraph.circulantGraph S).Colorable n := by
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨SimpleGraph.Coloring.mk c (fun {u v} hadj =>
      hc u v ((circulantGraph_adj_iff h0 hsym u v).mp hadj))⟩
  · rintro ⟨C⟩
    exact ⟨C, fun u v h => C.valid ((circulantGraph_adj_iff h0 hsym u v).mpr h)⟩

/-- When `0 ∉ S` and `S` is symmetric, `cayleyChromaticNumber G S` equals Mathlib's
`(SimpleGraph.circulantGraph S).chromaticNumber`. -/
theorem cayleyChromaticNumber_eq_simpleGraph {G : Type*} [AddCommGroup G] {S : Set G}
    (h0 : (0 : G) ∉ S) (hsym : IsSymmetricSet S) :
    cayleyChromaticNumber G S = (SimpleGraph.circulantGraph S).chromaticNumber := by
  rw [cayleyChromaticNumber_def, SimpleGraph.chromaticNumber_eq_biInf]
  congr 1; ext n
  simp [cayleyColorable_iff_simpleGraph h0 hsym n]

/-- When `0 ∉ S` and `S` is symmetric, `CayleyColorable G S 2` agrees with
`(SimpleGraph.circulantGraph S).IsBipartite`. -/
theorem cayleyColorable_two_iff_isBipartite {G : Type*} [AddCommGroup G] {S : Set G}
    (h0 : (0 : G) ∉ S) (hsym : IsSymmetricSet S) :
    CayleyColorable G S 2 ↔ (SimpleGraph.circulantGraph S).IsBipartite :=
  cayleyColorable_iff_simpleGraph h0 hsym 2

/-- Monotonicity of `CayleyColorable` under `CayleyHom`. -/
theorem cayleyColorable_of_hom {G₁ G₂ : Type*} [AddCommGroup G₁] [AddCommGroup G₂]
    {S₁ : Set G₁} {S₂ : Set G₂} {f : G₁ → G₂} (hf : CayleyHom S₁ S₂ f) {n : ℕ}
    (hc : CayleyColorable G₂ S₂ n) : CayleyColorable G₁ S₁ n := by
  rcases hc with ⟨c, hc⟩
  exact ⟨c ∘ f, fun u v h => hc (f u) (f v) (hf u v h)⟩

/-- A Cayley graph homomorphism `X → Y` implies `χ(X) ≤ χ(Y)` (including when `Y` has loops, where
`χ(Y) = ⊤`). -/
theorem cayleyChromaticNumber_le_of_hom {G₁ G₂ : Type*} [AddCommGroup G₁] [AddCommGroup G₂]
    {S₁ : Set G₁} {S₂ : Set G₂} {f : G₁ → G₂} (hf : CayleyHom S₁ S₂ f) :
    cayleyChromaticNumber G₁ S₁ ≤ cayleyChromaticNumber G₂ S₂ := by
  rw [cayleyChromaticNumber_def, cayleyChromaticNumber_def]
  exact le_iInf₂ fun n hn => iInf₂_le n (cayleyColorable_of_hom hf hn)

/-- A Cayley graph isomorphism preserves `cayleyChromaticNumber`. -/
theorem cayleyChromaticNumber_eq_of_iso {G₁ G₂ : Type*} [AddCommGroup G₁] [AddCommGroup G₂]
    {S₁ : Set G₁} {S₂ : Set G₂} {e : G₁ ≃ G₂} (he : CayleyIso S₁ S₂ e) :
    cayleyChromaticNumber G₁ S₁ = cayleyChromaticNumber G₂ S₂ := by
  apply le_antisymm
  · exact cayleyChromaticNumber_le_of_hom (fun u v h => (he u v).mp h)
  · exact cayleyChromaticNumber_le_of_hom (fun u v h => by
      have := (he (e.symm u) (e.symm v)).mpr (by simpa using h)
      exact this)

/-- `cayleyChromaticNumber G S ≤ n` iff `CayleyColorable G S n`. -/
theorem cayleyChromaticNumber_le_iff {G : Type*} [AddCommGroup G] {S : Set G} {n : ℕ} :
    cayleyChromaticNumber G S ≤ n ↔ CayleyColorable G S n := by
  constructor
  · intro h
    by_cases h0 : (0 : G) ∈ S
    · rw [cayleyChromaticNumber_eq_top_of_zero_mem h0] at h
      exact absurd h (by simp)
    · have hsym_col :
          ∀ k, CayleyColorable G S k ↔ CayleyColorable G (S ∪ { s : G | -s ∈ S }) k := by
        intro k
        constructor
        · rintro ⟨c, hc⟩
          refine ⟨c, fun u v h => ?_⟩
          rcases h with h | h
          · exact hc u v h
          · have h' : u - v ∈ S := by
              change -(v - u) ∈ S at h
              simpa [neg_sub] using h
            exact (hc v u h').symm
        · rintro ⟨c, hc⟩
          exact ⟨c, fun u v h => hc u v (Or.inl h)⟩
      have h0' : (0 : G) ∉ S ∪ { s : G | -s ∈ S } := by
        rintro (h | h)
        · exact h0 h
        · change -(0 : G) ∈ S at h
          rw [neg_zero] at h
          exact h0 h
      have hsym' : IsSymmetricSet (S ∪ { s : G | -s ∈ S }) := by
        intro s hs
        rcases hs with hs | hs
        · exact Or.inr (by change -(-s) ∈ S; simpa using hs)
        · exact Or.inl hs
      have hchi : cayleyChromaticNumber G S = cayleyChromaticNumber G (S ∪ { s : G | -s ∈ S }) := by
        rw [cayleyChromaticNumber_def, cayleyChromaticNumber_def]
        congr 1; ext k; simp [hsym_col k]
      rw [hchi, cayleyChromaticNumber_eq_simpleGraph h0' hsym',
        SimpleGraph.chromaticNumber_le_iff_colorable,
        ← cayleyColorable_iff_simpleGraph h0' hsym', ← hsym_col] at h
      exact h
  · intro hc
    rw [cayleyChromaticNumber_def]
    exact iInf₂_le n hc

/-- The `ℤ`-span of the columns of an `m × r` integer matrix `M` inside `Fin m → ℤ`. -/
def colSpan {m r : ℕ} (M : Matrix (Fin m) (Fin r) ℤ) : AddSubgroup (Fin m → ℤ) :=
  AddSubgroup.closure (Set.range fun j : Fin r => fun i : Fin m => M i j)

/-- The underlying quotient abelian group `ℤ^m / colSpan M` of `M^{SACG}`. -/
abbrev SACGGroup {m r : ℕ} (M : Matrix (Fin m) (Fin r) ℤ) : Type :=
  (Fin m → ℤ) ⧸ colSpan M

/-- The canonical quotient map `ℤ^m →+ SACGGroup M`. -/
def sacgMk {m r : ℕ} (M : Matrix (Fin m) (Fin r) ℤ) : (Fin m → ℤ) →+ SACGGroup M :=
  QuotientAddGroup.mk' (colSpan M)

/-- The symmetric generating set `{±(H + e_i) | i : Fin m}` of `M^{SACG}`. -/
def sacgGenSet {m r : ℕ} (M : Matrix (Fin m) (Fin r) ℤ) : Set (SACGGroup M) :=
  { g | ∃ i : Fin m, g = sacgMk M (Pi.single i 1) ∨ g = -sacgMk M (Pi.single i 1) }

/-- The underlying `SimpleGraph` of `M^{SACG}` (canonical Mathlib `SimpleGraph.circulantGraph`). -/
def sacgSimpleGraph {m r : ℕ} (M : Matrix (Fin m) (Fin r) ℤ) : SimpleGraph (SACGGroup M) :=
  SimpleGraph.circulantGraph (sacgGenSet M)

/-- `SACGLoop M` holds when `M^{SACG}` has loops (i.e., `0 ∈ sacgGenSet M`). -/
def SACGLoop {m r : ℕ} (M : Matrix (Fin m) (Fin r) ℤ) : Prop :=
  (0 : SACGGroup M) ∈ sacgGenSet M

/-- `SACGBipartite M` holds when `M^{SACG}` is bipartite (2-colorable as a Cayley graph). -/
def SACGBipartite {m r : ℕ} (M : Matrix (Fin m) (Fin r) ℤ) : Prop :=
  CayleyColorable (SACGGroup M) (sacgGenSet M) 2

/-- Chromatic number `χ(M^{SACG}) ∈ ℕ∞` (`⊤` if `M^{SACG}` has loops, else equals
`(sacgSimpleGraph M).chromaticNumber`). -/
noncomputable def SACGChromaticNumber {m r : ℕ} (M : Matrix (Fin m) (Fin r) ℤ) : ℕ∞ :=
  cayleyChromaticNumber (SACGGroup M) (sacgGenSet M)

/-- Existence of a graph homomorphism `M₁^{SACG} → M₂^{SACG}` (written `M₁ ∘→ M₂` in the paper). -/
def SACGHom {m₁ r₁ m₂ r₂ : ℕ}
    (M₁ : Matrix (Fin m₁) (Fin r₁) ℤ) (M₂ : Matrix (Fin m₂) (Fin r₂) ℤ) : Prop :=
  ∃ f : SACGGroup M₁ → SACGGroup M₂, CayleyHom (sacgGenSet M₁) (sacgGenSet M₂) f

/-- Existence of a graph isomorphism `M₁^{SACG} ≅ M₂^{SACG}` (written `M₁ ≅ M₂` in the paper). -/
def SACGIso {m₁ r₁ m₂ r₂ : ℕ}
    (M₁ : Matrix (Fin m₁) (Fin r₁) ℤ) (M₂ : Matrix (Fin m₂) (Fin r₂) ℤ) : Prop :=
  ∃ e : SACGGroup M₁ ≃ SACGGroup M₂, CayleyIso (sacgGenSet M₁) (sacgGenSet M₂) e

/-- `M` has a zero row. -/
def HasZeroRow {m r : ℕ} (M : Matrix (Fin m) (Fin r) ℤ) : Prop :=
  ∃ i : Fin m, ∀ j : Fin r, M i j = 0

/-- `M` has a row divisible by `d`. -/
def RowDivBy {m r : ℕ} (M : Matrix (Fin m) (Fin r) ℤ) (d : ℤ) : Prop :=
  ∃ i : Fin m, ∀ j : Fin r, d ∣ M i j

/-- An integer square matrix is unimodular if `det U = ±1`. -/
def IsUnimodular {r : ℕ} (U : Matrix (Fin r) (Fin r) ℤ) : Prop :=
  U.det = 1 ∨ U.det = -1

/-- A signed permutation matrix has a permutation `σ` and signs `ε_i ∈ {±1}` such that
`P i j = ε_i` if `j = σ i` and `0` otherwise. -/
def IsSignedPermMatrix {m : ℕ} (P : Matrix (Fin m) (Fin m) ℤ) : Prop :=
  ∃ (σ : Equiv.Perm (Fin m)) (ε : Fin m → ℤ),
    (∀ i, ε i = 1 ∨ ε i = -1) ∧ ∀ i j, P i j = if j = σ i then ε i else 0

lemma colSpan_def {m r : ℕ} (M : Matrix (Fin m) (Fin r) ℤ) :
    colSpan M = AddSubgroup.closure (Set.range fun j : Fin r => fun i : Fin m => M i j) := by rfl

lemma sacgMk_def {m r : ℕ} (M : Matrix (Fin m) (Fin r) ℤ) :
    sacgMk M = QuotientAddGroup.mk' (colSpan M) := by rfl

lemma sacgGenSet_mem_iff {m r : ℕ} (M : Matrix (Fin m) (Fin r) ℤ) (g : SACGGroup M) :
    g ∈ sacgGenSet M ↔
      ∃ i : Fin m, g = sacgMk M (Pi.single i 1) ∨ g = -sacgMk M (Pi.single i 1) := by rfl

lemma sacgSimpleGraph_def {m r : ℕ} (M : Matrix (Fin m) (Fin r) ℤ) :
    sacgSimpleGraph M = SimpleGraph.circulantGraph (sacgGenSet M) := by rfl

lemma sacgLoop_iff_mem {m r : ℕ} (M : Matrix (Fin m) (Fin r) ℤ) :
    SACGLoop M ↔ (0 : SACGGroup M) ∈ sacgGenSet M := by rfl

lemma sacgBipartite_iff_colorable {m r : ℕ} (M : Matrix (Fin m) (Fin r) ℤ) :
    SACGBipartite M ↔ CayleyColorable (SACGGroup M) (sacgGenSet M) 2 := by rfl

lemma sacgChromaticNumber_def {m r : ℕ} (M : Matrix (Fin m) (Fin r) ℤ) :
    SACGChromaticNumber M = cayleyChromaticNumber (SACGGroup M) (sacgGenSet M) := by rfl

lemma sacgHom_iff {m₁ r₁ m₂ r₂ : ℕ}
    (M₁ : Matrix (Fin m₁) (Fin r₁) ℤ) (M₂ : Matrix (Fin m₂) (Fin r₂) ℤ) :
    SACGHom M₁ M₂ ↔
      ∃ f : SACGGroup M₁ → SACGGroup M₂, CayleyHom (sacgGenSet M₁) (sacgGenSet M₂) f := by rfl

lemma sacgIso_iff {m₁ r₁ m₂ r₂ : ℕ}
    (M₁ : Matrix (Fin m₁) (Fin r₁) ℤ) (M₂ : Matrix (Fin m₂) (Fin r₂) ℤ) :
    SACGIso M₁ M₂ ↔
      ∃ e : SACGGroup M₁ ≃ SACGGroup M₂, CayleyIso (sacgGenSet M₁) (sacgGenSet M₂) e := by rfl

lemma hasZeroRow_iff {m r : ℕ} (M : Matrix (Fin m) (Fin r) ℤ) :
    HasZeroRow M ↔ ∃ i : Fin m, ∀ j : Fin r, M i j = 0 := by rfl

lemma rowDivBy_iff {m r : ℕ} (M : Matrix (Fin m) (Fin r) ℤ) (d : ℤ) :
    RowDivBy M d ↔ ∃ i : Fin m, ∀ j : Fin r, d ∣ M i j := by rfl

lemma isUnimodular_iff {r : ℕ} (U : Matrix (Fin r) (Fin r) ℤ) :
    IsUnimodular U ↔ U.det = 1 ∨ U.det = -1 := by rfl

lemma isSignedPermMatrix_iff {m : ℕ} (P : Matrix (Fin m) (Fin m) ℤ) :
    IsSignedPermMatrix P ↔
      ∃ (σ : Equiv.Perm (Fin m)) (ε : Fin m → ℤ),
        (∀ i, ε i = 1 ∨ ε i = -1) ∧ ∀ i j, P i j = if j = σ i then ε i else 0 := by rfl

lemma sacgGenSet_isSymmetric {m r : ℕ} (M : Matrix (Fin m) (Fin r) ℤ) :
    IsSymmetricSet (sacgGenSet M) := by
  rintro g ⟨i, rfl | rfl⟩
  · exact ⟨i, Or.inr rfl⟩
  · exact ⟨i, Or.inl (neg_neg _)⟩

lemma sacgChromaticNumber_eq_top_of_loop {m r : ℕ} {M : Matrix (Fin m) (Fin r) ℤ}
    (h : SACGLoop M) : SACGChromaticNumber M = ⊤ :=
  cayleyChromaticNumber_eq_top_of_zero_mem h

lemma sacgChromaticNumber_eq_simpleGraph {m r : ℕ} {M : Matrix (Fin m) (Fin r) ℤ}
    (h : ¬ SACGLoop M) :
    SACGChromaticNumber M = (sacgSimpleGraph M).chromaticNumber :=
  cayleyChromaticNumber_eq_simpleGraph h (sacgGenSet_isSymmetric M)

lemma sacgBipartite_iff_simpleGraph {m r : ℕ} {M : Matrix (Fin m) (Fin r) ℤ}
    (h : ¬ SACGLoop M) :
    SACGBipartite M ↔ (sacgSimpleGraph M).IsBipartite :=
  cayleyColorable_two_iff_isBipartite h (sacgGenSet_isSymmetric M)

lemma sacgChromaticNumber_le_iff {m r : ℕ} {M : Matrix (Fin m) (Fin r) ℤ} {n : ℕ} :
    SACGChromaticNumber M ≤ n ↔ CayleyColorable (SACGGroup M) (sacgGenSet M) n :=
  cayleyChromaticNumber_le_iff

/-- A graph homomorphism between standardized Abelian Cayley graphs implies `χ(M₁) ≤ χ(M₂)`. -/
lemma sacgChromaticNumber_le_of_hom {m₁ r₁ m₂ r₂ : ℕ}
    {M₁ : Matrix (Fin m₁) (Fin r₁) ℤ} {M₂ : Matrix (Fin m₂) (Fin r₂) ℤ}
    (h : SACGHom M₁ M₂) : SACGChromaticNumber M₁ ≤ SACGChromaticNumber M₂ :=
  let ⟨_, hf⟩ := h; cayleyChromaticNumber_le_of_hom hf

lemma sacgChromaticNumber_eq_of_iso {m₁ r₁ m₂ r₂ : ℕ}
    {M₁ : Matrix (Fin m₁) (Fin r₁) ℤ} {M₂ : Matrix (Fin m₂) (Fin r₂) ℤ}
    (h : SACGIso M₁ M₂) : SACGChromaticNumber M₁ = SACGChromaticNumber M₂ :=
  let ⟨_, he⟩ := h; cayleyChromaticNumber_eq_of_iso he

/-- Every SACG isomorphism induces a SACG homomorphism. -/
lemma sacgHom_of_iso {m₁ r₁ m₂ r₂ : ℕ}
    {M₁ : Matrix (Fin m₁) (Fin r₁) ℤ} {M₂ : Matrix (Fin m₂) (Fin r₂) ℤ}
    (h : SACGIso M₁ M₂) : SACGHom M₁ M₂ :=
  let ⟨e, he⟩ := h; ⟨e, fun u v huv => (he u v).mp huv⟩

lemma sacgIso_refl {m r : ℕ} (M : Matrix (Fin m) (Fin r) ℤ) : SACGIso M M :=
  ⟨Equiv.refl _, fun _ _ => Iff.rfl⟩

lemma sacgIso_symm {m₁ r₁ m₂ r₂ : ℕ}
    {M₁ : Matrix (Fin m₁) (Fin r₁) ℤ} {M₂ : Matrix (Fin m₂) (Fin r₂) ℤ}
    (h : SACGIso M₁ M₂) : SACGIso M₂ M₁ := by
  rcases h with ⟨e, he⟩
  refine ⟨e.symm, fun u v => ?_⟩
  have := he (e.symm u) (e.symm v)
  simpa using this.symm

lemma sacgIso_trans {m₁ r₁ m₂ r₂ m₃ r₃ : ℕ}
    {M₁ : Matrix (Fin m₁) (Fin r₁) ℤ} {M₂ : Matrix (Fin m₂) (Fin r₂) ℤ}
    {M₃ : Matrix (Fin m₃) (Fin r₃) ℤ}
    (h₁ : SACGIso M₁ M₂) (h₂ : SACGIso M₂ M₃) : SACGIso M₁ M₃ := by
  rcases h₁ with ⟨e₁, he₁⟩
  rcases h₂ with ⟨e₂, he₂⟩
  exact ⟨e₁.trans e₂, fun u v => (he₁ u v).trans (he₂ (e₁ u) (e₁ v))⟩

lemma sacgHom_refl {m r : ℕ} (M : Matrix (Fin m) (Fin r) ℤ) : SACGHom M M :=
  ⟨id, fun _ _ h => h⟩

/-- Composition of SACG homomorphisms is a SACG homomorphism. -/
lemma sacgHom_trans {m₁ r₁ m₂ r₂ m₃ r₃ : ℕ}
    {M₁ : Matrix (Fin m₁) (Fin r₁) ℤ} {M₂ : Matrix (Fin m₂) (Fin r₂) ℤ}
    {M₃ : Matrix (Fin m₃) (Fin r₃) ℤ}
    (h₁ : SACGHom M₁ M₂) (h₂ : SACGHom M₂ M₃) : SACGHom M₁ M₃ := by
  rcases h₁ with ⟨f₁, hf₁⟩
  rcases h₂ with ⟨f₂, hf₂⟩
  exact ⟨f₂ ∘ f₁, fun u v h => hf₂ (f₁ u) (f₁ v) (hf₁ u v h)⟩

lemma sacgLoop_iff_of_iso {m₁ r₁ m₂ r₂ : ℕ}
    {M₁ : Matrix (Fin m₁) (Fin r₁) ℤ} {M₂ : Matrix (Fin m₂) (Fin r₂) ℤ}
    (h : SACGIso M₁ M₂) : SACGLoop M₁ ↔ SACGLoop M₂ := by
  rcases h with ⟨e, he⟩
  have h1 := he 0 0
  simpa [SACGLoop] using h1

lemma sacgBipartite_iff_of_iso {m₁ r₁ m₂ r₂ : ℕ}
    {M₁ : Matrix (Fin m₁) (Fin r₁) ℤ} {M₂ : Matrix (Fin m₂) (Fin r₂) ℤ}
    (h : SACGIso M₁ M₂) : SACGBipartite M₁ ↔ SACGBipartite M₂ := by
  constructor
  · intro hb
    have h' := sacgHom_of_iso (sacgIso_symm h)
    rcases h' with ⟨f, hf⟩
    exact cayleyColorable_of_hom hf hb
  · intro hb
    have h' := sacgHom_of_iso h
    rcases h' with ⟨f, hf⟩
    exact cayleyColorable_of_hom hf hb

/-- The Heuberger circulant `C_n(a, b)` is the Cayley graph `Cay(ℤ_n, {±a, ±b})` represented via
Mathlib's `SimpleGraph.circulantGraph`. -/
def heubergerCirculant (n a b : ℤ) : SimpleGraph (ZMod n.natAbs) :=
  SimpleGraph.circulantGraph {(a : ZMod n.natAbs), (b : ZMod n.natAbs)}

/-- Admissibility hypotheses for a Heuberger circulant `C_n(a, b)`:
`gcd(a, b, n) = 1`, `n ≠ 0`, `n ∤ a`, and `n ∤ b`. -/
def IsHeubergerCirculantParams (n a b : ℤ) : Prop :=
  Int.gcd (Int.gcd a b) n = 1 ∧ n ≠ 0 ∧ ¬ (n ∣ a) ∧ ¬ (n ∣ b)

/-- A `3 × 2` integer matrix `M` is in modified Hermite normal form (MHNF) if it has no zero rows,
positive top-left entry, zero top-right entry, `3 ∣ y₁₁ (y₂₂ - y₃₂)`, `y₂₂ ≤ y₃₂`, `|y₂₂| ≤ |y₃₂|`,
and the first-column normalization bound holds. -/
def IsMHNF (M : Matrix (Fin 3) (Fin 2) ℤ) : Prop :=
  ¬ HasZeroRow M ∧
  0 < M 0 0 ∧
  M 0 1 = 0 ∧
  (3 : ℤ) ∣ M 0 0 * (M 1 1 - M 2 1) ∧
  M 1 1 ≤ M 2 1 ∧
  |M 1 1| ≤ |M 2 1| ∧
  ((M 1 1 = 0 ∧ -|M 2 1| ≤ 2 * M 2 0 ∧ M 2 0 ≤ 0) ∨
    (-|M 1 1| ≤ 2 * M 1 0 ∧ M 1 0 ≤ 0))

/-- For every positive integer `r`, for all sufficiently large `m`, every `m × r` integer matrix
`M` with no zero rows whose SACG is not bipartite and has no loops satisfies `χ(M^{SACG}) = 3`. -/
def MainConjecture : Prop :=
  ∀ r : ℕ, 0 < r → ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → ∀ M : Matrix (Fin m) (Fin r) ℤ,
    ¬ HasZeroRow M → ¬ SACGBipartite M → ¬ SACGLoop M → SACGChromaticNumber M = 3

lemma heubergerCirculant_def (n a b : ℤ) :
    heubergerCirculant n a b =
      SimpleGraph.circulantGraph {(a : ZMod n.natAbs), (b : ZMod n.natAbs)} := by rfl

lemma isHeubergerCirculantParams_iff (n a b : ℤ) :
    IsHeubergerCirculantParams n a b ↔
      Int.gcd (Int.gcd a b) n = 1 ∧ n ≠ 0 ∧ ¬ (n ∣ a) ∧ ¬ (n ∣ b) := by rfl

lemma isMHNF_iff (M : Matrix (Fin 3) (Fin 2) ℤ) :
    IsMHNF M ↔
      ¬ HasZeroRow M ∧ 0 < M 0 0 ∧ M 0 1 = 0 ∧
      (3 : ℤ) ∣ M 0 0 * (M 1 1 - M 2 1) ∧ M 1 1 ≤ M 2 1 ∧ |M 1 1| ≤ |M 2 1| ∧
      ((M 1 1 = 0 ∧ -|M 2 1| ≤ 2 * M 2 0 ∧ M 2 0 ≤ 0) ∨
        (-|M 1 1| ≤ 2 * M 1 0 ∧ M 1 0 ≤ 0)) := by rfl

lemma mainConjecture_iff :
    MainConjecture ↔
      ∀ r : ℕ, 0 < r → ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → ∀ M : Matrix (Fin m) (Fin r) ℤ,
        ¬ HasZeroRow M → ¬ SACGBipartite M → ¬ SACGLoop M → SACGChromaticNumber M = 3 := by rfl

end

end Papers.arxiv_2511_03028
