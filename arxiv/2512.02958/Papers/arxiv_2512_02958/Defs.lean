module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rajat Adak, L. Sunil Chandran, "Generalized
   Zykov's Theorem", arXiv:2512.02958 (v3), https://arxiv.org/abs/2512.02958v3. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.LocalClique
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.CompleteMultipartite
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Geometry.Convex.ConvexSpace.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Generalized Zykov's Theorem

Core definitions and basic API lemmas for the vertex-based localization of Zykov's theorem
(`arXiv:2512.02958v3`), built directly on `SimpleGraph`, `SimpleGraph.vertexCliqueNum`,
`SimpleGraph.edgeCliqueNum`, `SimpleGraph.cliqueFinset`, `SimpleGraph.IsCompleteMultipartite`,
`SimpleGraph.IsRegularOfDegree`, and `Convexity.StdSimplex`.

## Main declarations

- **Localization clique numbers and multipartite regularity**:
  `cliqueContainingNum`, `IsRegularCompleteMultipartite`, plus paper-specific bounds on
  `SimpleGraph.vertexCliqueNum` and `SimpleGraph.edgeCliqueNum`.
- **Localized objective weights**:
  `cliqueWeight`, `edgeCliqueWeight`, `kirschWeight`.
- **Simplex functionals and transfer function**:
  `weightedFuncA`, `weightedFuncB`, `weightedPhi`, `weightedDelta`,
  `funcA`, `funcB`, `phi`, `delta`, `transfer`.

## Source correspondence

- `main.tex:119-121` (Definition 1): `SimpleGraph.vertexCliqueNum`.
- `main.tex:99-100,110-115`: `SimpleGraph.edgeCliqueNum`, `edgeCliqueWeight`.
- `main.tex:128,139`: `cliqueContainingNum`, `kirschWeight`.
- `main.tex:143-146`: `IsRegularCompleteMultipartite`, `cliqueWeight`.
- `main.tex:156-179` (Definitions 2–5): `Convexity.StdSimplex ℝ V`, `funcA`, `funcB`, `phi`,
  `delta`, `transfer`.
-/

public section

open Finset

namespace Papers.arxiv_2512_02958

/-! ### 1. Vertex, Edge, and Clique-Containing Numbers; Regular Complete Multipartite Graphs -/

section CliqueNumbers

variable {V : Type*}

private lemma bddAbove_cliqueOrder [Finite V] (G : SimpleGraph V) (P : Finset V → Prop) :
    BddAbove {k : ℕ | ∃ s : Finset V, G.IsNClique k s ∧ P s} := by
  have := Fintype.ofFinite V
  refine ⟨Fintype.card V, ?_⟩
  rintro k ⟨s, hs, _⟩
  rw [← hs.card_eq]
  exact Finset.card_le_univ s

/-- In an `(r + 1)`-clique-free graph, every vertex satisfies `G.vertexCliqueNum v ≤ r`. -/
theorem vertexCliqueNum_le_of_cliqueFree [Finite V] {G : SimpleGraph V} {r : ℕ}
    (hcf : G.CliqueFree (r + 1)) (v : V) : G.vertexCliqueNum v ≤ r := by
  by_contra! hlt
  obtain ⟨s, hs, _⟩ := G.exists_isNClique_vertexCliqueNum v
  have hle : r + 1 ≤ s.card := by rw [hs.card_eq]; omega
  obtain ⟨t, hts, htc⟩ := Finset.exists_subset_card_eq hle
  exact hcf t ⟨hs.isClique.subset hts, htc⟩

/-- `G.vertexCliqueNum v` is at most the total vertex count `Fintype.card V`. -/
theorem vertexCliqueNum_le_card [Fintype V] (G : SimpleGraph V) (v : V) :
    G.vertexCliqueNum v ≤ Fintype.card V := by
  obtain ⟨s, hs, _⟩ := G.exists_isNClique_vertexCliqueNum v
  exact hs.card_eq ▸ Finset.card_le_univ s

/-- `G.vertexCliqueNum v = 1` if and only if `v` is isolated (`G.neighborSet v = ∅`). -/
theorem vertexCliqueNum_eq_one_iff [Finite V] (G : SimpleGraph V) (v : V) :
    G.vertexCliqueNum v = 1 ↔ G.neighborSet v = ∅ := by
  constructor
  · intro h
    ext w
    simp only [SimpleGraph.mem_neighborSet, Set.mem_empty_iff_false, iff_false]
    intro hadj
    classical
    have h2 : (({v, w} : Finset V)).card = 2 := Finset.card_pair hadj.ne
    have hcl : G.IsNClique 2 ({v, w} : Finset V) := by
      refine ⟨?_, h2⟩
      intro a ha b hb hab
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact (hab rfl).elim
      · exact hadj
      · exact hadj.symm
      · exact (hab rfl).elim
    have hle := hcl.le_vertexCliqueNum (Finset.mem_insert_self v {w})
    omega
  · intro h
    apply le_antisymm _ (G.one_le_vertexCliqueNum v)
    obtain ⟨s, hs, hv⟩ := G.exists_isNClique_vertexCliqueNum v
    rw [← hs.card_eq, Finset.card_le_one]
    intro a ha b hb
    have hsub : ∀ x ∈ s, x = v := fun x hx ↦ by
      by_contra hne
      have hadj : x ∈ G.neighborSet v := (hs.isClique hv hx (Ne.symm hne))
      rw [h] at hadj
      exact hadj
    rw [hsub a ha, hsub b hb]

/-- The order $\alpha_G(T)$ of the largest clique in `G` containing the vertex finset `T`. -/
noncomputable def cliqueContainingNum (G : SimpleGraph V) (T : Finset V) : ℕ :=
  sSup {k : ℕ | ∃ s : Finset V, G.IsNClique k s ∧ T ⊆ s}

/-- Definitional expansion of `cliqueContainingNum`. -/
theorem cliqueContainingNum_def (G : SimpleGraph V) (T : Finset V) :
    cliqueContainingNum G T = sSup {k : ℕ | ∃ s : Finset V, G.IsNClique k s ∧ T ⊆ s} := by
  rfl

private lemma bddAbove_cliqueContainingNum [Finite V] (G : SimpleGraph V) (T : Finset V) :
    BddAbove {k : ℕ | ∃ s : Finset V, G.IsNClique k s ∧ T ⊆ s} :=
  bddAbove_cliqueOrder G (fun s ↦ T ⊆ s)

/-- Any `k`-clique containing `T` bounds `cliqueContainingNum G T` from below. -/
theorem isNClique_le_cliqueContainingNum [Finite V] {G : SimpleGraph V} {k : ℕ}
    {s T : Finset V} (hs : G.IsNClique k s) (hTs : T ⊆ s) :
    k ≤ cliqueContainingNum G T :=
  le_csSup (bddAbove_cliqueContainingNum G T) ⟨s, hs, hTs⟩

/-- Every `t`-clique `T` satisfies `t ≤ cliqueContainingNum G T` and lies in a clique of that
order. -/
theorem exists_isNClique_cliqueContainingNum [Finite V] {G : SimpleGraph V} {t : ℕ}
    {T : Finset V} (hT : G.IsNClique t T) :
    t ≤ cliqueContainingNum G T ∧
      ∃ s : Finset V, G.IsNClique (cliqueContainingNum G T) s ∧ T ⊆ s := by
  have hne : ({k : ℕ | ∃ s : Finset V, G.IsNClique k s ∧ T ⊆ s}).Nonempty :=
    ⟨t, T, hT, Finset.Subset.rfl⟩
  exact ⟨isNClique_le_cliqueContainingNum hT Finset.Subset.rfl,
    Nat.sSup_mem hne (bddAbove_cliqueContainingNum G T)⟩

/-- A locally finite simple graph is regular complete multipartite if it is complete multipartite
and regular of some degree `d : ℕ`. -/
def IsRegularCompleteMultipartite {V : Type*} (G : SimpleGraph V) [G.LocallyFinite] : Prop :=
  G.IsCompleteMultipartite ∧ ∃ d : ℕ, G.IsRegularOfDegree d

/-- Definitional expansion of `IsRegularCompleteMultipartite`. -/
theorem isRegularCompleteMultipartite_def {V : Type*} (G : SimpleGraph V) [G.LocallyFinite] :
    IsRegularCompleteMultipartite G =
      (G.IsCompleteMultipartite ∧ ∃ d : ℕ, G.IsRegularOfDegree d) := by
  rfl

/-- Characterization of `IsRegularCompleteMultipartite`. -/
@[grind =]
theorem isRegularCompleteMultipartite_iff {V : Type*} (G : SimpleGraph V) [G.LocallyFinite] :
    IsRegularCompleteMultipartite G ↔
      G.IsCompleteMultipartite ∧ ∃ d : ℕ, G.IsRegularOfDegree d := by
  rfl

end CliqueNumbers

/-! ### 2. Localized Objective Weights -/

section Weights

/-- The vertex-clique localization weight $\frac{1}{c^t}\binom{c}{t}$. -/
noncomputable def cliqueWeight (t c : ℕ) : ℝ :=
  (Nat.choose c t : ℝ) / (c : ℝ) ^ t

/-- Definitional expansion of `cliqueWeight`. -/
theorem cliqueWeight_def (t c : ℕ) :
    cliqueWeight t c = (Nat.choose c t : ℝ) / (c : ℝ) ^ t := by
  rfl

/-- Evaluation of `cliqueWeight` at `c = 0` when `1 ≤ t`. -/
@[simp]
theorem cliqueWeight_zero_right {t : ℕ} (ht : 1 ≤ t) : cliqueWeight t 0 = 0 := by
  simp [cliqueWeight_def, Nat.choose_eq_zero_of_lt ht]

/-- `cliqueWeight t c = 0` whenever `c < t`. -/
theorem cliqueWeight_eq_zero_of_lt {t c : ℕ} (hct : c < t) : cliqueWeight t c = 0 := by
  simp [cliqueWeight_def, Nat.choose_eq_zero_of_lt hct]

/-- Nonnegativity of `cliqueWeight`. -/
theorem cliqueWeight_nonneg (t c : ℕ) : 0 ≤ cliqueWeight t c := by
  rw [cliqueWeight_def]
  positivity

/-- Positivity of `cliqueWeight` when `t ≤ c` and `1 ≤ c`. -/
theorem cliqueWeight_pos {t c : ℕ} (hc : 1 ≤ c) (htc : t ≤ c) : 0 < cliqueWeight t c := by
  rw [cliqueWeight_def]
  exact div_pos (Nat.cast_pos.mpr (Nat.choose_pos htc))
    (pow_pos (Nat.cast_pos.mpr (by omega)) t)

/-- The edge-clique localization weight $\frac{w}{w - 1}$ for Bradač's theorem. -/
noncomputable def edgeCliqueWeight (w : ℕ) : ℝ :=
  (w : ℝ) / ((w : ℝ) - 1)

/-- Definitional expansion of `edgeCliqueWeight`. -/
theorem edgeCliqueWeight_def (w : ℕ) :
    edgeCliqueWeight w = (w : ℝ) / ((w : ℝ) - 1) := by
  rfl

/-- Nonnegativity of `edgeCliqueWeight` when `2 ≤ w`. -/
theorem edgeCliqueWeight_nonneg {w : ℕ} (hw : 2 ≤ w) : 0 ≤ edgeCliqueWeight w := by
  rw [edgeCliqueWeight_def]
  have hw' : (2 : ℝ) ≤ w := by exact_mod_cast hw
  exact div_nonneg (by linarith) (by linarith)

/-- Positivity of `edgeCliqueWeight` when `2 ≤ w`. -/
theorem edgeCliqueWeight_pos {w : ℕ} (hw : 2 ≤ w) : 0 < edgeCliqueWeight w := by
  rw [edgeCliqueWeight_def]
  have hw' : (2 : ℝ) ≤ w := by exact_mod_cast hw
  exact div_pos (by linarith) (by linarith)

/-- The $K_t$-localization weight $\frac{k^t}{\binom{k}{t}}$ for Kirsch–Nir's theorem. -/
noncomputable def kirschWeight (t k : ℕ) : ℝ :=
  (k : ℝ) ^ t / (Nat.choose k t : ℝ)

/-- Definitional expansion of `kirschWeight`. -/
theorem kirschWeight_def (t k : ℕ) :
    kirschWeight t k = (k : ℝ) ^ t / (Nat.choose k t : ℝ) := by
  rfl

/-- Positivity of `kirschWeight` when `1 ≤ k` and `t ≤ k`. -/
theorem kirschWeight_pos {t k : ℕ} (hk : 1 ≤ k) (htk : t ≤ k) : 0 < kirschWeight t k := by
  rw [kirschWeight_def]
  exact div_pos (pow_pos (Nat.cast_pos.mpr (by omega)) t)
    (Nat.cast_pos.mpr (Nat.choose_pos htk))

/-- Nonnegativity of `kirschWeight`. -/
theorem kirschWeight_nonneg (t k : ℕ) : 0 ≤ kirschWeight t k := by
  rw [kirschWeight_def]
  positivity

/-- Reciprocal identity `cliqueWeight t k * kirschWeight t k = 1` for `1 ≤ k` and `t ≤ k`. -/
theorem cliqueWeight_mul_kirschWeight {t k : ℕ} (hk : 1 ≤ k) (htk : t ≤ k) :
    cliqueWeight t k * kirschWeight t k = 1 := by
  rw [cliqueWeight_def, kirschWeight_def]
  have h1 : (k : ℝ) ^ t ≠ 0 := pow_ne_zero t (Nat.cast_ne_zero.mpr (by omega))
  have h2 : (Nat.choose k t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos htk).ne'
  field_simp

private lemma factorial_mul_choose_eq_prod (c t : ℕ) (htc : t ≤ c) :
    (Nat.factorial t : ℝ) * (Nat.choose c t : ℝ) = ∏ k ∈ Finset.range t, ((c : ℝ) - k) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have ht : t ≤ c := by omega
    rw [Finset.prod_range_succ, ← ih ht]
    have hdesc : (t + 1).factorial * c.choose (t + 1) = t.factorial * c.choose t * (c - t) := by
      rw [← Nat.descFactorial_eq_factorial_mul_choose,
        ← Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_succ]
      ring
    have hcast : ((t + 1).factorial : ℝ) * (c.choose (t + 1) : ℝ) =
        ((t.factorial : ℝ) * (c.choose t : ℝ)) * (((c - t : ℕ) : ℝ)) := by
      exact_mod_cast hdesc
    rw [hcast, Nat.cast_sub ht]

private lemma factorial_mul_cliqueWeight {t c : ℕ} (hc : 1 ≤ c) (htc : t ≤ c) :
    (Nat.factorial t : ℝ) * cliqueWeight t c =
      ∏ k ∈ Finset.range t, (1 - (k : ℝ) / (c : ℝ)) := by
  rw [cliqueWeight_def]
  have hc0 : (c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpow : (c : ℝ) ^ t ≠ 0 := pow_ne_zero t hc0
  apply mul_left_cancel₀ hpow
  have hpow_prod : (c : ℝ) ^ t = ∏ _k ∈ Finset.range t, (c : ℝ) := by
    rw [Finset.prod_const, Finset.card_range]
  have hprod : (c : ℝ) ^ t * ∏ k ∈ Finset.range t, (1 - (k : ℝ) / (c : ℝ)) =
      ∏ k ∈ Finset.range t, ((c : ℝ) * (1 - (k : ℝ) / (c : ℝ))) := by
    rw [hpow_prod, ← Finset.prod_mul_distrib]
  rw [hprod]
  have hcongr : ∏ k ∈ Finset.range t, ((c : ℝ) * (1 - (k : ℝ) / (c : ℝ))) =
      ∏ k ∈ Finset.range t, ((c : ℝ) - k) := by
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    field_simp
  rw [hcongr, ← factorial_mul_choose_eq_prod c t htc]
  field_simp

/-- Monotonicity of `cliqueWeight t`: for `a ≤ b`, `cliqueWeight t a ≤ cliqueWeight t b`. -/
theorem cliqueWeight_mono (t : ℕ) {a b : ℕ} (hab : a ≤ b) :
    cliqueWeight t a ≤ cliqueWeight t b := by
  by_cases ht0 : t = 0
  · subst ht0
    simp [cliqueWeight_def]
  · by_cases hat : a < t
    · rw [cliqueWeight_eq_zero_of_lt hat]
      exact cliqueWeight_nonneg t b
    · have hta : t ≤ a := by omega
      have ha1 : 1 ≤ a := by omega
      have hb1 : 1 ≤ b := by omega
      have htb : t ≤ b := by omega
      have hfac : (0 : ℝ) < (Nat.factorial t : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos t)
      rw [← mul_le_mul_iff_right₀ hfac, factorial_mul_cliqueWeight ha1 hta,
        factorial_mul_cliqueWeight hb1 htb]
      refine Finset.prod_le_prod₀ (fun k hk ↦ ?_) (fun k _ ↦ ?_)
      · rw [Finset.mem_range] at hk
        have hka : (k : ℝ) / (a : ℝ) ≤ 1 :=
          (div_le_one (Nat.cast_pos.mpr (by omega))).mpr (by exact_mod_cast (by omega : k ≤ a))
        linarith
      · have hdiv : (k : ℝ) / (b : ℝ) ≤ (k : ℝ) / (a : ℝ) :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg k) (Nat.cast_pos.mpr (by omega))
            (by exact_mod_cast hab)
        linarith

/-- Strict monotonicity of `cliqueWeight t` on `t - 1 ≤ a < b` for `2 ≤ t`. -/
theorem cliqueWeight_strictMono {t a b : ℕ} (ht : 2 ≤ t) (ha : t - 1 ≤ a) (hab : a < b) :
    cliqueWeight t a < cliqueWeight t b := by
  by_cases hat : a < t
  · rw [cliqueWeight_eq_zero_of_lt hat]
    exact cliqueWeight_pos (by omega) (by omega)
  · have hta : t ≤ a := by omega
    have ha1 : 1 ≤ a := by omega
    have hb1 : 1 ≤ b := by omega
    have htb : t ≤ b := by omega
    have hfac : (0 : ℝ) < (Nat.factorial t : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos t)
    rw [← mul_lt_mul_iff_right₀ hfac, factorial_mul_cliqueWeight ha1 hta,
      factorial_mul_cliqueWeight hb1 htb]
    refine Finset.prod_lt_prod₀ (fun k hk ↦ ?_) (fun k _ ↦ ?_)
      ⟨1, Finset.mem_range.mpr (by omega), ?_⟩
    · rw [Finset.mem_range] at hk
      have hka : (k : ℝ) / (a : ℝ) < 1 :=
        (div_lt_one (Nat.cast_pos.mpr (by omega))).mpr (by exact_mod_cast (by omega : k < a))
      linarith
    · have hdiv : (k : ℝ) / (b : ℝ) ≤ (k : ℝ) / (a : ℝ) :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg k) (Nat.cast_pos.mpr (by omega))
          (by exact_mod_cast hab.le)
      linarith
    · have hdiv : (1 : ℝ) / (b : ℝ) < (1 : ℝ) / (a : ℝ) :=
        div_lt_div_of_pos_left one_pos (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast hab)
      simpa using hdiv

/-- Equality characterization for `cliqueWeight t` when `2 ≤ t`, `t - 1 ≤ a`, and `a ≤ b`. -/
theorem cliqueWeight_eq_iff_of_le {t a b : ℕ} (ht : 2 ≤ t) (ha : t - 1 ≤ a) (hab : a ≤ b) :
    cliqueWeight t a = cliqueWeight t b ↔ a = b := by
  refine ⟨fun heq ↦ ?_, fun h ↦ by rw [h]⟩
  rcases hab.eq_or_lt with h | h
  · exact h
  · exact absurd heq (cliqueWeight_strictMono ht ha h).ne

/-- Antitonicity of `kirschWeight t` on `t ≤ a ≤ b` for `1 ≤ t`. -/
theorem kirschWeight_anti {t a b : ℕ} (ht : 1 ≤ t) (ha : t ≤ a) (hab : a ≤ b) :
    kirschWeight t b ≤ kirschWeight t a := by
  have ha1 : 1 ≤ a := by omega
  have hb1 : 1 ≤ b := by omega
  have htb : t ≤ b := by omega
  have hwa : 0 < cliqueWeight t a := cliqueWeight_pos ha1 ha
  have hmono : cliqueWeight t a ≤ cliqueWeight t b := cliqueWeight_mono t hab
  have hka : cliqueWeight t a * kirschWeight t a = 1 := cliqueWeight_mul_kirschWeight ha1 ha
  have hkb : cliqueWeight t b * kirschWeight t b = 1 := cliqueWeight_mul_kirschWeight hb1 htb
  nlinarith [kirschWeight_nonneg t b]

/-- Strict antitonicity of `kirschWeight t` on `t ≤ a < b` for `2 ≤ t`. -/
theorem kirschWeight_strictAnti {t a b : ℕ} (ht : 2 ≤ t) (ha : t ≤ a) (hab : a < b) :
    kirschWeight t b < kirschWeight t a := by
  have ha1 : 1 ≤ a := by omega
  have hb1 : 1 ≤ b := by omega
  have htb : t ≤ b := by omega
  have hwa : 0 < cliqueWeight t a := cliqueWeight_pos ha1 ha
  have hstrict : cliqueWeight t a < cliqueWeight t b := cliqueWeight_strictMono ht (by omega) hab
  have hka : cliqueWeight t a * kirschWeight t a = 1 := cliqueWeight_mul_kirschWeight ha1 ha
  have hkb : cliqueWeight t b * kirschWeight t b = 1 := cliqueWeight_mul_kirschWeight hb1 htb
  have hkb_pos : 0 < kirschWeight t b := kirschWeight_pos hb1 htb
  nlinarith

/-- Equality characterization for `kirschWeight t` when `2 ≤ t ≤ a ≤ b`. -/
theorem kirschWeight_eq_iff_of_le {t a b : ℕ} (ht : 2 ≤ t) (ha : t ≤ a) (hab : a ≤ b) :
    kirschWeight t a = kirschWeight t b ↔ a = b := by
  refine ⟨fun heq ↦ ?_, fun h ↦ by rw [h]⟩
  rcases hab.eq_or_lt with h | h
  · exact h
  · exact absurd heq (kirschWeight_strictAnti ht ha h).ne'

/-- Exact relation `edgeCliqueWeight w = kirschWeight 2 w / 2` for `2 ≤ w`. -/
theorem edgeCliqueWeight_eq_kirschWeight_two {w : ℕ} (hw : 2 ≤ w) :
    edgeCliqueWeight w = kirschWeight 2 w / 2 := by
  rw [edgeCliqueWeight_def, kirschWeight_def]
  have h2 : 2 * w.choose 2 = w * (w - 1) := by
    rw [Nat.choose_two_right, Nat.mul_div_cancel' w.even_mul_pred_self.two_dvd]
  have h2r : (2 : ℝ) * (w.choose 2 : ℝ) = (w : ℝ) * ((w : ℝ) - 1) := by
    have hcast : (2 * w.choose 2 : ℝ) = ((w * (w - 1) : ℕ) : ℝ) := by exact_mod_cast h2
    simpa [Nat.cast_sub (by omega : 1 ≤ w)] using hcast
  have hw0 : (w : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hw1 : (w : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (by omega : w ≠ 1))
  have hch : (w.choose 2 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hw).ne'
  calc
    (w : ℝ) / ((w : ℝ) - 1) = (w : ℝ) ^ 2 / ((w : ℝ) * ((w : ℝ) - 1)) := by field_simp
    _ = (w : ℝ) ^ 2 / ((2 : ℝ) * (w.choose 2 : ℝ)) := by rw [h2r]
    _ = (w : ℝ) ^ 2 / (w.choose 2 : ℝ) / 2 := by field_simp

/-- On a pair edge `s(u, v)`, `G.edgeCliqueNum` equals `cliqueContainingNum G {u, v}`. -/
theorem edgeCliqueNum_eq_cliqueContainingNum {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (u v : V) :
    G.edgeCliqueNum s(u, v) = cliqueContainingNum G {u, v} := by
  rw [G.edgeCliqueNum_def, cliqueContainingNum_def]
  congr 1
  ext k
  constructor
  · rintro ⟨s, hs, hmem⟩
    refine ⟨s, hs, fun w hw ↦ ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl <;> exact hmem _ (by simp)
  · rintro ⟨s, hs, hsub⟩
    refine ⟨s, hs, fun w hw ↦ ?_⟩
    simp only [Sym2.mem_iff] at hw
    rcases hw with rfl | rfl <;> exact hsub (by simp)

end Weights

/-! ### 3. Simplex Functionals and Transfer Function -/

section SimplexFunctionals

variable {V : Type*}

/-- Generalized linear vertex functional $\sum_{v} x_v a(v)$ on `Convexity.StdSimplex ℝ V`. -/
def weightedFuncA [Fintype V] (a : V → ℝ) (x : Convexity.StdSimplex ℝ V) : ℝ :=
  ∑ v : V, x.weights v * a v

/-- Definitional expansion of `weightedFuncA`. -/
theorem weightedFuncA_def [Fintype V] (a : V → ℝ) (x : Convexity.StdSimplex ℝ V) :
    weightedFuncA a x = ∑ v : V, x.weights v * a v := by
  rfl

/-- Generalized $t$-clique multilinear functional $\sum_{K \in K_t(G)} b(K)\prod_{v \in K} x_v$
on `Convexity.StdSimplex ℝ V`. -/
def weightedFuncB [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (t : ℕ) (b : Finset V → ℝ) (x : Convexity.StdSimplex ℝ V) : ℝ :=
  ∑ K ∈ G.cliqueFinset t, b K * ∏ v ∈ K, x.weights v

/-- Definitional expansion of `weightedFuncB`. -/
theorem weightedFuncB_def [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (t : ℕ) (b : Finset V → ℝ) (x : Convexity.StdSimplex ℝ V) :
    weightedFuncB G t b x = ∑ K ∈ G.cliqueFinset t, b K * ∏ v ∈ K, x.weights v := by
  rfl

/-- Generalized Lagrangian objective $\Phi_{a,b}(G, x) = A_a(x) - B_b(G, x)$. -/
def weightedPhi [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (t : ℕ) (a : V → ℝ) (b : Finset V → ℝ) (x : Convexity.StdSimplex ℝ V) : ℝ :=
  weightedFuncA a x - weightedFuncB G t b x

/-- Definitional expansion of `weightedPhi`. -/
theorem weightedPhi_def [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (t : ℕ) (a : V → ℝ) (b : Finset V → ℝ) (x : Convexity.StdSimplex ℝ V) :
    weightedPhi G t a b x = weightedFuncA a x - weightedFuncB G t b x := by
  rfl

/-- Generalized directional slope $\delta_{ij}(a, b; x)$ along non-adjacent vertices `i, j`. -/
def weightedDelta [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (t : ℕ) (a : V → ℝ) (b : Finset V → ℝ) (x : Convexity.StdSimplex ℝ V) (i j : V) : ℝ :=
  (a i - a j) -
    (∑ K ∈ (G.cliqueFinset (t - 1)).filter (fun K ↦ K ⊆ G.neighborFinset i),
        b (insert i K) * ∏ v ∈ K, x.weights v -
      ∑ K ∈ (G.cliqueFinset (t - 1)).filter (fun K ↦ K ⊆ G.neighborFinset j),
        b (insert j K) * ∏ v ∈ K, x.weights v)

/-- Definitional expansion of `weightedDelta`. -/
theorem weightedDelta_def [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (t : ℕ) (a : V → ℝ) (b : Finset V → ℝ) (x : Convexity.StdSimplex ℝ V) (i j : V) :
    weightedDelta G t a b x i j =
      (a i - a j) -
        (∑ K ∈ (G.cliqueFinset (t - 1)).filter (fun K ↦ K ⊆ G.neighborFinset i),
            b (insert i K) * ∏ v ∈ K, x.weights v -
          ∑ K ∈ (G.cliqueFinset (t - 1)).filter (fun K ↦ K ⊆ G.neighborFinset j),
            b (insert j K) * ∏ v ∈ K, x.weights v) := by
  rfl

/-- Antisymmetry `weightedDelta G t a b x i j = - weightedDelta G t a b x j i`. -/
theorem weightedDelta_symm [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (t : ℕ) (a : V → ℝ) (b : Finset V → ℝ) (x : Convexity.StdSimplex ℝ V) (i j : V) :
    weightedDelta G t a b x i j = -weightedDelta G t a b x j i := by
  rw [weightedDelta_def, weightedDelta_def]
  ring

/-- Self-antisymmetry `weightedDelta G t a b x i i = 0`. -/
@[simp]
theorem weightedDelta_self [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (t : ℕ) (a : V → ℝ) (b : Finset V → ℝ) (x : Convexity.StdSimplex ℝ V) (i : V) :
    weightedDelta G t a b x i i = 0 := by
  rw [weightedDelta_def]
  ring

/-- The vertex-localized linear functional $A(G, x) = \sum_{v \in V} \frac{x_v}{c(v)^t}
\binom{c(v)}{t}$. -/
noncomputable def funcA [Fintype V] (G : SimpleGraph V) (t : ℕ)
    (x : Convexity.StdSimplex ℝ V) : ℝ :=
  ∑ v : V, x.weights v * cliqueWeight t (G.vertexCliqueNum v)

/-- Definitional expansion of `funcA`. -/
theorem funcA_def [Fintype V] (G : SimpleGraph V) (t : ℕ) (x : Convexity.StdSimplex ℝ V) :
    funcA G t x = ∑ v : V, x.weights v * cliqueWeight t (G.vertexCliqueNum v) := by
  rfl

/-- Bridge from `funcA` to `weightedFuncA`. -/
theorem funcA_eq_weightedFuncA [Fintype V] (G : SimpleGraph V) (t : ℕ)
    (x : Convexity.StdSimplex ℝ V) :
    funcA G t x = weightedFuncA (fun v ↦ cliqueWeight t (G.vertexCliqueNum v)) x := by
  rfl

/-- The $t$-clique multilinear functional $B(G, x) = \sum_{K_t \subseteq G}
\prod_{v \in V(K_t)} x_v$. -/
def funcB [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (t : ℕ)
    (x : Convexity.StdSimplex ℝ V) : ℝ :=
  ∑ K ∈ G.cliqueFinset t, ∏ v ∈ K, x.weights v

/-- Definitional expansion of `funcB`. -/
theorem funcB_def [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (t : ℕ) (x : Convexity.StdSimplex ℝ V) :
    funcB G t x = ∑ K ∈ G.cliqueFinset t, ∏ v ∈ K, x.weights v := by
  rfl

/-- Bridge from `funcB` to `weightedFuncB`. -/
theorem funcB_eq_weightedFuncB [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (t : ℕ) (x : Convexity.StdSimplex ℝ V) :
    funcB G t x = weightedFuncB G t (fun _ ↦ 1) x := by
  simp [funcB_def, weightedFuncB_def]

/-- The paper's Lagrangian functional $\Phi(G, x) = A(G, x) - B(G, x)$. -/
noncomputable def phi [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (t : ℕ) (x : Convexity.StdSimplex ℝ V) : ℝ :=
  funcA G t x - funcB G t x

/-- Definitional expansion of `phi`. -/
theorem phi_def [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (t : ℕ) (x : Convexity.StdSimplex ℝ V) :
    phi G t x = funcA G t x - funcB G t x := by
  rfl

/-- Bridge from `phi` to `weightedPhi`. -/
theorem phi_eq_weightedPhi [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (t : ℕ) (x : Convexity.StdSimplex ℝ V) :
    phi G t x = weightedPhi G t (fun v ↦ cliqueWeight t (G.vertexCliqueNum v)) (fun _ ↦ 1) x := by
  rw [phi_def, weightedPhi_def, funcA_eq_weightedFuncA, funcB_eq_weightedFuncB]

/-- The paper's directional difference $\delta_{ij}(x)$ for `G`, `t`, and `x`. -/
noncomputable def delta [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (t : ℕ) (x : Convexity.StdSimplex ℝ V) (i j : V) : ℝ :=
  (cliqueWeight t (G.vertexCliqueNum i) - cliqueWeight t (G.vertexCliqueNum j)) -
    (∑ K ∈ (G.cliqueFinset (t - 1)).filter (fun K ↦ K ⊆ G.neighborFinset i),
        ∏ v ∈ K, x.weights v -
      ∑ K ∈ (G.cliqueFinset (t - 1)).filter (fun K ↦ K ⊆ G.neighborFinset j),
        ∏ v ∈ K, x.weights v)

/-- Definitional expansion of `delta`. -/
theorem delta_def [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (t : ℕ) (x : Convexity.StdSimplex ℝ V) (i j : V) :
    delta G t x i j =
      (cliqueWeight t (G.vertexCliqueNum i) - cliqueWeight t (G.vertexCliqueNum j)) -
        (∑ K ∈ (G.cliqueFinset (t - 1)).filter (fun K ↦ K ⊆ G.neighborFinset i),
            ∏ v ∈ K, x.weights v -
          ∑ K ∈ (G.cliqueFinset (t - 1)).filter (fun K ↦ K ⊆ G.neighborFinset j),
            ∏ v ∈ K, x.weights v) := by
  rfl

/-- Bridge from `delta` to `weightedDelta`. -/
theorem delta_eq_weightedDelta [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (t : ℕ) (x : Convexity.StdSimplex ℝ V) (i j : V) :
    delta G t x i j =
      weightedDelta G t (fun v ↦ cliqueWeight t (G.vertexCliqueNum v)) (fun _ ↦ 1) x i j := by
  simp [delta_def, weightedDelta_def]

/-- Antisymmetry $\delta_{ij}(x) = -\delta_{ji}(x)$. -/
theorem delta_symm [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (t : ℕ) (x : Convexity.StdSimplex ℝ V) (i j : V) :
    delta G t x i j = -delta G t x j i := by
  rw [delta_eq_weightedDelta, delta_eq_weightedDelta, weightedDelta_symm]

/-- Self-antisymmetry $\delta_{ii}(x) = 0$. -/
@[simp]
theorem delta_self [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (t : ℕ) (x : Convexity.StdSimplex ℝ V) (i : V) :
    delta G t x i i = 0 := by
  rw [delta_eq_weightedDelta, weightedDelta_self]

/-- The transfer function $T_{\varepsilon}^{ij}(x) = x + \varepsilon (e_i - e_j)$ on
`Convexity.StdSimplex ℝ V`, valid whenever `0 ≤ ε ≤ x.weights j`. -/
noncomputable def transfer (x : Convexity.StdSimplex ℝ V) (i j : V) (ε : ℝ)
    (h0 : 0 ≤ ε) (hle : ε ≤ x.weights j) : Convexity.StdSimplex ℝ V where
  weights := x.weights + (Finsupp.single i ε - Finsupp.single j ε)
  nonneg v := by
    classical
    change 0 ≤ x.weights v + (Finsupp.single i ε v - Finsupp.single j ε v)
    rw [Finsupp.single_apply, Finsupp.single_apply]
    have hxv := x.weights_nonneg v
    by_cases hvi : i = v <;> by_cases hvj : j = v
    · simp [hvi, hvj, hxv]
    · simp [hvi, hvj]; linarith
    · subst hvj; simp [hvi]; linarith
    · simp [hvi, hvj, hxv]
  total := by
    classical
    have hsub : (Finsupp.single i ε - Finsupp.single j ε).sum (fun _ r ↦ r) =
        (Finsupp.single i ε).sum (fun _ r ↦ r) - (Finsupp.single j ε).sum (fun _ r ↦ r) := by
      rw [sub_eq_add_neg, ← Finsupp.single_neg,
        Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
        Finsupp.sum_single_index rfl, Finsupp.sum_single_index rfl,
        Finsupp.sum_single_index rfl]
      ring
    have hsum : (x.weights + (Finsupp.single i ε - Finsupp.single j ε)).sum (fun _ r ↦ r) =
        x.weights.sum (fun _ r ↦ r) +
          (Finsupp.single i ε - Finsupp.single j ε).sum (fun _ r ↦ r) :=
      Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)
    rw [hsum, hsub, x.total, Finsupp.sum_single_index rfl, Finsupp.sum_single_index rfl]
    ring

/-- Coordinate evaluation of `transfer`. -/
@[simp]
theorem transfer_weights_apply [DecidableEq V] (x : Convexity.StdSimplex ℝ V) (i j : V)
    (ε : ℝ) (h0 : 0 ≤ ε) (hle : ε ≤ x.weights j) (v : V) :
    (transfer x i j ε h0 hle).weights v =
      x.weights v + (if i = v then ε else 0) - (if j = v then ε else 0) := by
  change x.weights v + (Finsupp.single i ε v - Finsupp.single j ε v) = _
  rw [Finsupp.single_apply, Finsupp.single_apply]
  ring

/-- `transfer` with `ε = 0` leaves `x` unchanged. -/
@[simp]
theorem transfer_zero (x : Convexity.StdSimplex ℝ V) (i j : V) :
    transfer x i j 0 le_rfl (x.weights_nonneg j) = x := by
  classical
  ext v
  simp

/-- `transfer` with `i = j` leaves `x` unchanged. -/
@[simp]
theorem transfer_self (x : Convexity.StdSimplex ℝ V) (i : V) (ε : ℝ)
    (h0 : 0 ≤ ε) (hle : ε ≤ x.weights i) :
    transfer x i i ε h0 hle = x := by
  classical
  ext v
  simp

/-- For `i ≠ j` and `i ∈ x.weights.support`, transferring all mass `x.weights j` from `j` to `i`
gives support `x.weights.support.erase j`. -/
theorem transfer_support_eq_erase [DecidableEq V] {x : Convexity.StdSimplex ℝ V} {i j : V}
    (hij : i ≠ j) (hi : i ∈ x.weights.support) :
    (transfer x i j (x.weights j) (x.weights_nonneg j) le_rfl).weights.support =
      x.weights.support.erase j := by
  ext v
  simp only [Finsupp.mem_support_iff, ne_eq, Finset.mem_erase, transfer_weights_apply]
  by_cases hvi : v = i
  · subst hvi
    have hi0 : 0 < x.weights v :=
      lt_of_le_of_ne (x.weights_nonneg v) ((Finsupp.mem_support_iff.mp hi).symm)
    have hxj : 0 ≤ x.weights j := x.weights_nonneg j
    simp [hij, hij.symm, show x.weights v + x.weights j ≠ 0 by linarith, hi0.ne']
  · by_cases hvj : v = j
    · subst hvj
      simp [hij]
    · simp [Ne.symm hvi, Ne.symm hvj, hvj]

/-- Every vertex in `x.weights.support` has strictly positive weight. -/
theorem mem_support_iff_pos (x : Convexity.StdSimplex ℝ V) (v : V) :
    v ∈ x.weights.support ↔ 0 < x.weights v := by
  rw [Finsupp.mem_support_iff]
  exact ⟨fun h ↦ lt_of_le_of_ne (x.weights_nonneg v) h.symm, fun h ↦ h.ne'⟩

end SimplexFunctionals

end Papers.arxiv_2512_02958
