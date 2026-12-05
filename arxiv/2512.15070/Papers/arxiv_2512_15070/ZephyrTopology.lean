module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander While, Chen Chen, "QUBO
   Formulations for MIP Symmetry Detection", arXiv:2512.15070 (v1),
   https://arxiv.org/abs/2512.15070v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.GraphMinor.Contraction
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# D-Wave Zephyr Hardware Topology and Clique-Minor Embeddings

Formalization of the D-Wave Zephyr graph family $Z_{g, t}$ (specializing to $t = 4$ as $Z_g$),
universal ceiling qubit-bound identities, constructive minor models of $K_{16 g - 8}$ in $Z_g$,
and chain-length sharpness at $g = 1$.

## Main declarations

- **Zephyr hardware graph**:
  `Papers.arxiv_2512_15070.ZephyrVertex`,
  `Papers.arxiv_2512_15070.card_zephyrVertex`,
  `Papers.arxiv_2512_15070.card_zephyrVertex_four`,
  `Papers.arxiv_2512_15070.zephyrAdj`,
  `Papers.arxiv_2512_15070.zephyrGraph`,
  `Papers.arxiv_2512_15070.degree_zephyrGraph_interior`,
  `Papers.arxiv_2512_15070.degree_zephyrGraph_four_interior`,
  `Papers.arxiv_2512_15070.exists_zephyrGraph_four_interior_degree_twenty`.
- **Qubit threshold and ceiling identities**:
  `Papers.arxiv_2512_15070.zephyrQubitBound_iff`,
  `Papers.arxiv_2512_15070.natCeil_zephyrGrid_le_iff`,
  `Papers.arxiv_2512_15070.natCeil_zephyrGrid_eq_div`,
  `Papers.arxiv_2512_15070.zephyrCompleteQubits`,
  `Papers.arxiv_2512_15070.zephyrCompleteQubits_eq_natCeil`.
- **Constructive $K_{16g-8}$ minor embedding**:
  `Papers.arxiv_2512_15070.zephyrBranchPred`,
  `Papers.arxiv_2512_15070.zephyrBranchSet`,
  `Papers.arxiv_2512_15070.card_zephyrBranchSet`,
  `Papers.arxiv_2512_15070.isMinorModel_completeGraph_zephyrGraph`,
  `Papers.arxiv_2512_15070.hasCliqueMinor_zephyrGraph`,
  `Papers.arxiv_2512_15070.isMinorModel_of_qubit_bound`,
  `Papers.arxiv_2512_15070.isMinor_of_qubit_bound`.
- **Base-case and chain-length sharpness witnesses**:
  `Papers.arxiv_2512_15070.hasCliqueMinor_zephyrGraph_one`,
  `Papers.arxiv_2512_15070.not_isMinorModel_completeGraph_fin8_zephyrGraph_one_card_one`.

## Source correspondence

Formalizes the Zephyr hardware topology $Z_{g, t}$ ($Z_g = Z_{g, 4}$) and clique-minor qubit bound
of Section 2.2.1 (`\label{prop:qubits}`, lines 213–226), Section 3.3 (line 393), and Appendix Table
1 (`\label{tab:dwave-embeddings}`, lines 416–435) of `00ipco.tex` (`arXiv:2512.15070v1`).

## Formalization notes

- Section 2.2.1 (`00ipco.tex`, line 225) remarks inside the proof of Proposition 2 that
  $K_{16g - 8}$ embeds in $Z_g$ with chains of length $g$; our constructive minor model uses
  L-shaped chains of cardinality $g + 1$, and at $g = 1$ no chain-length-$1$ embedding of $K_8$
  exists in $Z_1$ (`not_isMinorModel_completeGraph_fin8_zephyrGraph_one_card_one`).
-/

public section

namespace Papers.arxiv_2512_15070

open SimpleGraph

/-! ### 1. D-Wave Zephyr graph architecture -/

/-- Coordinate type `(u, w, k, j, z)` for the physical qubits of the D-Wave Zephyr graph
$Z_{g, t}$: orientation `u : Fin 2`, major grid coordinate `w : Fin (2 * g + 1)`, tile index
`k : Fin t`, parity shift `j : Fin 2`, and chain segment `z : Fin g`. -/
abbrev ZephyrVertex (g t : ℕ) : Type :=
  Fin 2 × Fin (2 * g + 1) × Fin t × Fin 2 × Fin g

/-- Total number of qubits in $Z_{g, t}$: $4 t g (2 g + 1)$. -/
theorem card_zephyrVertex (g t : ℕ) :
    Fintype.card (ZephyrVertex g t) = 4 * t * g * (2 * g + 1) := by
  simp only [Fintype.card_prod, Fintype.card_fin]
  ring

/-- For tile parameter $t = 4$, $Z_g := Z_{g, 4}$ contains $32 g^2 + 16 g$ qubits. -/
theorem card_zephyrVertex_four (g : ℕ) :
    Fintype.card (ZephyrVertex g 4) = 32 * g ^ 2 + 16 * g := by
  rw [card_zephyrVertex]
  ring

/-- Symmetric adjacency relation of the D-Wave Zephyr topology $Z_{g, t}$, comprising external
couplers along `z`, half-shifted odd couplers between parity partners `j = 0, 1`, and internal
couplers across orientations `u = 0, 1`. -/
def zephyrAdj (g t : ℕ) (x y : ZephyrVertex g t) : Prop :=
  (x.1 = y.1 ∧ x.2.1 = y.2.1 ∧ x.2.2.1 = y.2.2.1 ∧ x.2.2.2.1 = y.2.2.2.1 ∧
    (x.2.2.2.2.1 + 1 = y.2.2.2.2.1 ∨ y.2.2.2.2.1 + 1 = x.2.2.2.2.1)) ∨
  (x.1 = y.1 ∧ x.2.1 = y.2.1 ∧ x.2.2.1 = y.2.2.1 ∧ x.2.2.2.1 ≠ y.2.2.2.1 ∧
    (2 * x.2.2.2.2.1 + x.2.2.2.1.1 + 1 = 2 * y.2.2.2.2.1 + y.2.2.2.1.1 ∨
      2 * y.2.2.2.2.1 + y.2.2.2.1.1 + 1 = 2 * x.2.2.2.2.1 + x.2.2.2.1.1)) ∨
  ((x.1 = 0 ∧ y.1 = 1 ∧
      (y.2.1.1 = 2 * x.2.2.2.2.1 + x.2.2.2.1.1 ∨
        y.2.1.1 = 2 * x.2.2.2.2.1 + x.2.2.2.1.1 + 1) ∧
      (x.2.1.1 = 2 * y.2.2.2.2.1 + y.2.2.2.1.1 ∨
        x.2.1.1 = 2 * y.2.2.2.2.1 + y.2.2.2.1.1 + 1)) ∨
    (y.1 = 0 ∧ x.1 = 1 ∧
      (x.2.1.1 = 2 * y.2.2.2.2.1 + y.2.2.2.1.1 ∨
        x.2.1.1 = 2 * y.2.2.2.2.1 + y.2.2.2.1.1 + 1) ∧
      (y.2.1.1 = 2 * x.2.2.2.2.1 + x.2.2.2.1.1 ∨
        y.2.1.1 = 2 * x.2.2.2.2.1 + x.2.2.2.1.1 + 1)))

lemma zephyrAdj_def (g t : ℕ) (x y : ZephyrVertex g t) :
    zephyrAdj g t x y =
      ((x.1 = y.1 ∧ x.2.1 = y.2.1 ∧ x.2.2.1 = y.2.2.1 ∧ x.2.2.2.1 = y.2.2.2.1 ∧
          (x.2.2.2.2.1 + 1 = y.2.2.2.2.1 ∨ y.2.2.2.2.1 + 1 = x.2.2.2.2.1)) ∨
        (x.1 = y.1 ∧ x.2.1 = y.2.1 ∧ x.2.2.1 = y.2.2.1 ∧ x.2.2.2.1 ≠ y.2.2.2.1 ∧
          (2 * x.2.2.2.2.1 + x.2.2.2.1.1 + 1 = 2 * y.2.2.2.2.1 + y.2.2.2.1.1 ∨
            2 * y.2.2.2.2.1 + y.2.2.2.1.1 + 1 = 2 * x.2.2.2.2.1 + x.2.2.2.1.1)) ∨
        ((x.1 = 0 ∧ y.1 = 1 ∧
            (y.2.1.1 = 2 * x.2.2.2.2.1 + x.2.2.2.1.1 ∨
              y.2.1.1 = 2 * x.2.2.2.2.1 + x.2.2.2.1.1 + 1) ∧
            (x.2.1.1 = 2 * y.2.2.2.2.1 + y.2.2.2.1.1 ∨
              x.2.1.1 = 2 * y.2.2.2.2.1 + y.2.2.2.1.1 + 1)) ∨
          (y.1 = 0 ∧ x.1 = 1 ∧
            (x.2.1.1 = 2 * y.2.2.2.2.1 + y.2.2.2.1.1 ∨
              x.2.1.1 = 2 * y.2.2.2.2.1 + y.2.2.2.1.1 + 1) ∧
            (y.2.1.1 = 2 * x.2.2.2.2.1 + x.2.2.2.1.1 ∨
              y.2.1.1 = 2 * x.2.2.2.2.1 + x.2.2.2.1.1 + 1)))) := by rfl

/-- Decidability of `zephyrAdj g t`. -/
instance instDecidableRelZephyrAdj (g t : ℕ) : DecidableRel (zephyrAdj g t) := fun x y ↦ by
  rw [zephyrAdj_def]
  infer_instance

/-- The D-Wave Zephyr simple graph $Z_{g, t}$. -/
def zephyrGraph (g t : ℕ) : SimpleGraph (ZephyrVertex g t) where
  Adj := zephyrAdj g t
  symm := ⟨by
    rintro x y (⟨h1, h2, h3, h4, h5⟩ | ⟨h1, h2, h3, h4, h5⟩ | (h | h))
    · exact Or.inl ⟨h1.symm, h2.symm, h3.symm, h4.symm, h5.symm⟩
    · exact Or.inr (Or.inl ⟨h1.symm, h2.symm, h3.symm, h4.symm, h5.symm⟩)
    · exact Or.inr (Or.inr (Or.inr h))
    · exact Or.inr (Or.inr (Or.inl h))⟩
  loopless := ⟨by
    rintro x (⟨_, _, _, _, h | h⟩ | ⟨_, _, _, h, _⟩ | (⟨h0, h1, _⟩ | ⟨h0, h1, _⟩))
    · omega
    · omega
    · exact h rfl
    · exact absurd (h0.symm.trans h1) (by decide)
    · exact absurd (h0.symm.trans h1) (by decide)⟩

lemma zephyrGraph_adj_eq (g t : ℕ) :
    (zephyrGraph g t).Adj = zephyrAdj g t := by rfl

@[simp, grind =]
lemma zephyrGraph_adj_iff (g t : ℕ) {x y : ZephyrVertex g t} :
    (zephyrGraph g t).Adj x y ↔ zephyrAdj g t x y := Iff.rfl

/-- Decidability of adjacency in `zephyrGraph g t`. -/
instance instDecidableRelZephyrGraphAdj (g t : ℕ) : DecidableRel (zephyrGraph g t).Adj := fun x y ↦
  decidable_of_iff (zephyrAdj g t x y) (zephyrGraph_adj_iff g t).symm

/-- Every interior qubit `(0, w, k, 0, z)` (`1 ≤ w < 2g`, `1 ≤ z`, `z + 1 < g`) of $Z_{g, t}$ has
exact degree $4 t + 4$ ($2$ external couplers, $2$ odd couplers, and $4 t$ internal couplers). -/
theorem degree_zephyrGraph_interior {g t : ℕ} (w : Fin (2 * g + 1)) (k : Fin t) (z : Fin g)
    (hw₁ : 1 ≤ w.1) (hw₂ : w.1 < 2 * g) (hz₁ : 1 ≤ z.1) (hz₂ : z.1 + 1 < g) :
    (zephyrGraph g t).degree (0, w, k, 0, z) = 4 * t + 4 := by
  let x : ZephyrVertex g t := (0, w, k, 0, z)
  let sSame : Finset (ZephyrVertex g t) :=
    {(0, w, k, 0, ⟨z.1 - 1, by omega⟩), (0, w, k, 0, ⟨z.1 + 1, by omega⟩),
     (0, w, k, 1, ⟨z.1 - 1, by omega⟩), (0, w, k, 1, z)}
  let fIntFun : Fin 2 × Fin t × Fin 2 → ZephyrVertex g t :=
    fun ⟨a, ka, b⟩ ↦ (1, ⟨2 * z.1 + a.1, by omega⟩, ka,
      ⟨(w.1 - 1 + b.1) % 2, by omega⟩, ⟨(w.1 - 1 + b.1) / 2, by omega⟩)
  let fInt : (Fin 2 × Fin t × Fin 2) ↪ ZephyrVertex g t :=
    ⟨fIntFun, by
      rintro ⟨a₁, k₁, b₁⟩ ⟨a₂, k₂, b₂⟩ h
      dsimp only [fIntFun] at h
      simp only [Prod.mk.injEq, Fin.ext_iff] at h
      have ha₁ : a₁.1 < 2 := a₁.2
      have ha₂ : a₂.1 < 2 := a₂.2
      have hb₁ : b₁.1 < 2 := b₁.2
      have hb₂ : b₂.1 < 2 := b₂.2
      exact Prod.ext (Fin.ext (by dsimp only; omega))
        (Prod.ext (Fin.ext h.2.2.1) (Fin.ext (by dsimp only; omega)))⟩
  have hfInt : ∀ p, fInt p = fIntFun p := fun _ ↦ rfl
  have hEq : (zephyrGraph g t).neighborFinset x = sSame ∪ Finset.univ.map fInt := by
    ext y
    simp only [mem_neighborFinset, zephyrGraph_adj_iff, zephyrAdj_def, Finset.mem_union,
      Finset.mem_insert, Finset.mem_singleton, Finset.mem_map, Finset.mem_univ, true_and, sSame,
      hfInt]
    constructor
    · intro hadj
      rcases y with ⟨⟨uy, huy⟩, wy, ky, ⟨jy, hjy⟩, zy⟩
      rcases hadj with ⟨hu, hw, hk, hj, hz⟩ | ⟨hu, hw, hk, hj, hodd⟩ | (hInt | hInt)
      · have huy0 : uy = 0 := congrArg Fin.val hu.symm
        have hjy0 : jy = 0 := congrArg Fin.val hj.symm
        subst huy0; subst hjy0
        rcases hz with hz | hz
        · left; right; left; ext <;> simp [x] at hw hk hz ⊢ <;> omega
        · left; left; ext <;> simp [x] at hw hk hz ⊢ <;> omega
      · have huy0 : uy = 0 := congrArg Fin.val hu.symm
        have hjy1 : jy = 1 := by
          have hne : 0 ≠ jy := fun h0 ↦ hj (Fin.ext h0)
          omega
        subst huy0; subst hjy1
        rcases hodd with hodd | hodd
        · left; right; right; right; ext <;> simp [x] at hw hk hodd ⊢ <;> omega
        · left; right; right; left; ext <;> simp [x] at hw hk hodd ⊢ <;> omega
      · obtain ⟨_, hu1, hw_y, hw_x⟩ := hInt
        have huy1 : uy = 1 := congrArg Fin.val hu1
        subst huy1
        simp only [x, Fin.val_zero] at hw_y hw_x
        right
        refine ⟨(⟨wy.1 - 2 * z.1, by omega⟩, ky, ⟨(2 * zy.1 + jy) - (w.1 - 1), by omega⟩), ?_⟩
        dsimp only [fIntFun]
        ext <;> simp <;> omega
      · have hu0 : uy = 0 := congrArg Fin.val hInt.1
        have hx1 : (0 : ℕ) = 1 := congrArg Fin.val hInt.2.1
        omega
    · rintro ((rfl | rfl | rfl | rfl) | ⟨⟨a, ka, b⟩, rfl⟩)
      · exact Or.inl ⟨rfl, rfl, rfl, rfl, Or.inr (by dsimp [x]; omega)⟩
      · exact Or.inl ⟨rfl, rfl, rfl, rfl, Or.inl rfl⟩
      · exact Or.inr (Or.inl ⟨rfl, rfl, rfl, show (0 : Fin 2) ≠ 1 by decide,
          Or.inr (by dsimp [x]; omega)⟩)
      · exact Or.inr (Or.inl ⟨rfl, rfl, rfl, show (0 : Fin 2) ≠ 1 by decide,
          Or.inl (by dsimp [x])⟩)
      · have ha : a.1 < 2 := a.2
        have hb : b.1 < 2 := b.2
        dsimp only [x, fIntFun]
        refine Or.inr (Or.inr (Or.inl ⟨rfl, rfl, ?_, ?_⟩)) <;> omega
  have hDisj : Disjoint sSame (Finset.univ.map fInt) := by
    rw [Finset.disjoint_left]
    intro y hy₁ hy₂
    simp only [sSame, Finset.mem_insert, Finset.mem_singleton] at hy₁
    simp only [Finset.mem_map, Finset.mem_univ, true_and] at hy₂
    obtain ⟨⟨a, ka, b⟩, rfl⟩ := hy₂
    rcases hy₁ with h | h | h | h <;>
      (have hu : (1 : ℕ) = 0 := congrArg (fun v : ZephyrVertex g t ↦ v.1.1) h; omega)
  have hsCard : sSame.card = 4 := by
    have h1 : (0, w, k, 0, ⟨z.1 - 1, by omega⟩) ∉
        ({(0, w, k, 0, ⟨z.1 + 1, by omega⟩), (0, w, k, 1, ⟨z.1 - 1, by omega⟩),
          (0, w, k, 1, z)} : Finset (ZephyrVertex g t)) := by
      simp [Fin.ext_iff]
    have h2 : (0, w, k, 0, ⟨z.1 + 1, by omega⟩) ∉
        ({(0, w, k, 1, ⟨z.1 - 1, by omega⟩), (0, w, k, 1, z)} : Finset (ZephyrVertex g t)) := by
      simp [Fin.ext_iff]
    have h3 : ((0, w, k, 1, ⟨z.1 - 1, by omega⟩) : ZephyrVertex g t) ≠ (0, w, k, 1, z) := by
      simp [Fin.ext_iff]; omega
    rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2,
      Finset.card_insert_of_notMem (by simpa using h3), Finset.card_singleton]
  rw [SimpleGraph.degree, hEq, Finset.card_union_of_disjoint hDisj, hsCard, Finset.card_map,
    Finset.card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  ring

/-- For tile parameter $t = 4$, every interior qubit `(0, w, k, 0, z)` of $Z_g$ has exact degree
`20`. -/
theorem degree_zephyrGraph_four_interior {g : ℕ} (w : Fin (2 * g + 1)) (k : Fin 4) (z : Fin g)
    (hw₁ : 1 ≤ w.1) (hw₂ : w.1 < 2 * g) (hz₁ : 1 ≤ z.1) (hz₂ : z.1 + 1 < g) :
    (zephyrGraph g 4).degree (0, w, k, 0, z) = 20 := by
  rw [degree_zephyrGraph_interior w k z hw₁ hw₂ hz₁ hz₂]

/-- Concrete non-vacuity witness for `degree_zephyrGraph_four_interior` at minimal grid size
$g = 3$: the interior qubit `(0, 1, 0, 0, 1)` of $Z_3$ has exact degree `20`. -/
theorem exists_zephyrGraph_four_interior_degree_twenty :
    ∃ x : ZephyrVertex 3 4, (zephyrGraph 3 4).degree x = 20 :=
  ⟨(0, 1, 0, 0, 1), degree_zephyrGraph_four_interior (g := 3) 1 0 1
    (by decide) (by decide) (by decide) (by decide)⟩

/-! ### 2. Qubit capacity equivalence and universal ceiling formulas -/

/-- Exact arithmetic equivalence relating the physical qubit count $32 g^2 + 16 g$ of $Z_g$ to the
grid lower bound $q + 8 \le 16 g$ (with $1 \le g$). -/
theorem zephyrQubitBound_iff (q g : ℕ) :
    ((q + 8 : ℝ) ^ 2 / 8 + q + 8 ≤ (32 * g ^ 2 + 16 * g : ℝ)) ↔ 1 ≤ g ∧ q + 8 ≤ 16 * g := by
  constructor
  · intro h
    have hmul : ((q + 12 : ℝ)) ^ 2 ≤ ((16 * g + 4 : ℝ)) ^ 2 := by linarith
    have hle : (q + 12 : ℝ) ≤ 16 * g + 4 := by nlinarith
    have hnat : q + 8 ≤ 16 * g := by exact_mod_cast (by linarith : (q + 8 : ℝ) ≤ 16 * g)
    exact ⟨by omega, hnat⟩
  · rintro ⟨_, hq⟩
    have hqR : (q + 12 : ℝ) ≤ 16 * g + 4 := by exact_mod_cast (by omega : q + 12 ≤ 16 * g + 4)
    have hsq : (q + 12 : ℝ) ^ 2 ≤ (16 * g + 4 : ℝ) ^ 2 := by nlinarith
    linarith

/-- Characterization of the ceiling grid inequality `Nat.ceil (((q : ℝ) + 8) / 16) ≤ g`. -/
theorem natCeil_zephyrGrid_le_iff (q g : ℕ) :
    Nat.ceil (((q : ℝ) + 8) / 16) ≤ g ↔ 1 ≤ g ∧ q + 8 ≤ 16 * g := by
  rw [Nat.ceil_le, div_le_iff₀ (by norm_num : (0 : ℝ) < 16)]
  constructor
  · intro h
    have hnat : q + 8 ≤ g * 16 := by exact_mod_cast h
    exact ⟨by omega, by omega⟩
  · rintro ⟨_, hq⟩
    exact_mod_cast (by omega : q + 8 ≤ g * 16)

/-- Closed integer-division formula `⌈(q + 8) / 16⌉ = (q + 23) / 16` for the minimal admissible
Zephyr grid parameter. -/
theorem natCeil_zephyrGrid_eq_div (q : ℕ) :
    Nat.ceil (((q : ℝ) + 8) / 16) = (q + 23) / 16 := by
  rw [Nat.ceil_eq_iff (by omega : (q + 23) / 16 ≠ 0)]
  rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 16), div_le_iff₀ (by norm_num : (0 : ℝ) < 16)]
  constructor
  · exact_mod_cast (by omega : ((q + 23) / 16 - 1) * 16 < q + 8)
  · exact_mod_cast (by omega : q + 8 ≤ (q + 23) / 16 * 16)

/-- Integer ceiling `((q + 8) * (q + 16) + 7) / 8` of the physical qubit bound
`(q + 8)^2 / 8 + q + 8` for embedding a complete graph $K_q$ into a Zephyr topology. -/
def zephyrCompleteQubits (q : ℕ) : ℕ :=
  ((q + 8) * (q + 16) + 7) / 8

lemma zephyrCompleteQubits_def (q : ℕ) :
    zephyrCompleteQubits q = ((q + 8) * (q + 16) + 7) / 8 := by rfl

/-- Universal identity `⌈(q + 8)^2 / 8 + q + 8⌉ = zephyrCompleteQubits q` for all `q : ℕ`. -/
theorem zephyrCompleteQubits_eq_natCeil (q : ℕ) :
    Nat.ceil (((q : ℝ) + 8) ^ 2 / 8 + q + 8) = zephyrCompleteQubits q := by
  rw [zephyrCompleteQubits_def]
  set N : ℕ := (q + 8) * (q + 16)
  have hN : 1 ≤ N := by dsimp [N]; nlinarith
  have hrew : ((q : ℝ) + 8) ^ 2 / 8 + q + 8 = (N : ℝ) / 8 := by
    dsimp [N]; push_cast; ring
  rw [hrew, Nat.ceil_eq_iff (by omega : (N + 7) / 8 ≠ 0)]
  rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 8), div_le_iff₀ (by norm_num : (0 : ℝ) < 8)]
  constructor
  · exact_mod_cast (by omega : ((N + 7) / 8 - 1) * 8 < N)
  · exact_mod_cast (by omega : N ≤ (N + 7) / 8 * 8)

/-! ### 3. Explicit clique minor construction on $Z_g$ -/

/-- Decidable membership predicate for the branch set of logical vertex `v` in $Z_g$ (`t = 4`).
Splits `v = 8 * i + 2 * k + j` (`k < 4`, `j < 2`), places the turning coordinate at `s = i + 1`
and `z₀ = (s - j) / 2`, and uses orientation `0` on `z ≤ z₀` and orientation `1` on `z₀ ≤ z`. -/
def zephyrBranchPred (g v : ℕ) (x : ZephyrVertex g 4) : Bool :=
  let s := v / 8 + 1
  let k := (v % 8) / 2
  let j := v % 2
  let z₀ := (s - j) / 2
  decide (x.2.1.1 = s ∧ x.2.2.1.1 = k ∧ x.2.2.2.1.1 = j ∧
    if x.1.1 = 0 then x.2.2.2.2.1 ≤ z₀ else z₀ ≤ x.2.2.2.2.1)

lemma zephyrBranchPred_def (g v : ℕ) (x : ZephyrVertex g 4) :
    zephyrBranchPred g v x =
      decide (x.2.1.1 = v / 8 + 1 ∧ x.2.2.1.1 = (v % 8) / 2 ∧ x.2.2.2.1.1 = v % 2 ∧
        if x.1.1 = 0 then x.2.2.2.2.1 ≤ (v / 8 + 1 - v % 2) / 2
        else (v / 8 + 1 - v % 2) / 2 ≤ x.2.2.2.2.1) := by rfl

/-- Branch set of logical vertex `v` inside $Z_g$ (`t = 4`). -/
def zephyrBranchSet (g v : ℕ) : Set (ZephyrVertex g 4) :=
  {x | zephyrBranchPred g v x = true}

lemma zephyrBranchSet_def (g v : ℕ) :
    zephyrBranchSet g v = {x | zephyrBranchPred g v x = true} := by rfl

@[simp, grind =]
lemma mem_zephyrBranchSet_iff {g v : ℕ} {x : ZephyrVertex g 4} :
    x ∈ zephyrBranchSet g v ↔
      x.2.1.1 = v / 8 + 1 ∧ x.2.2.1.1 = (v % 8) / 2 ∧ x.2.2.2.1.1 = v % 2 ∧
        if x.1.1 = 0 then x.2.2.2.2.1 ≤ (v / 8 + 1 - v % 2) / 2
        else (v / 8 + 1 - v % 2) / 2 ≤ x.2.2.2.2.1 := by
  simp [zephyrBranchSet, zephyrBranchPred]

private lemma zephyr_pivot_lt {g v : ℕ} (hg : 1 ≤ g) (hv : v < 16 * g - 8) :
    v / 8 + 1 < 2 * g + 1 ∧ (v % 8) / 2 < 4 ∧ v % 2 < 2 ∧
      (v / 8 + 1 - v % 2) / 2 < g := by
  omega

private lemma zephyr_pivot_crossing (s j : ℕ) (hs : 1 ≤ s) (hj : j < 2) :
    s = 2 * ((s - j) / 2) + j ∨ s = 2 * ((s - j) / 2) + j + 1 := by
  omega

private lemma reachable_along_line {g v : ℕ} (u : Fin 2)
    {w : Fin (2 * g + 1)} {k : Fin 4} {j : Fin 2} {z₁ z₂ : Fin g}
    (h1 : (u, w, k, j, z₁) ∈ zephyrBranchSet g v)
    (h2 : (u, w, k, j, z₂) ∈ zephyrBranchSet g v) :
    ((zephyrGraph g 4).induce (zephyrBranchSet g v)).Reachable
      ⟨(u, w, k, j, z₁), h1⟩ ⟨(u, w, k, j, z₂), h2⟩ := by
  have aux : ∀ d : ℕ, ∀ zA zB : Fin g, zA.1 ≤ zB.1 → zB.1 - zA.1 = d →
      ∀ hA : (u, w, k, j, zA) ∈ zephyrBranchSet g v,
      ∀ hB : (u, w, k, j, zB) ∈ zephyrBranchSet g v,
      ((zephyrGraph g 4).induce (zephyrBranchSet g v)).Reachable
        ⟨(u, w, k, j, zA), hA⟩ ⟨(u, w, k, j, zB), hB⟩ := by
    intro d
    induction d with
    | zero =>
      intro zA zB hle hdiff hA hB
      have hz : zA = zB := Fin.ext (by omega)
      subst hz
      exact .refl _
    | succ d ih =>
      intro zA zB hle hdiff hA hB
      let zMid : Fin g := ⟨zA.1 + 1, by omega⟩
      have hMid : (u, w, k, j, zMid) ∈ zephyrBranchSet g v := by
        rw [mem_zephyrBranchSet_iff] at hA hB ⊢
        refine ⟨hA.1, hA.2.1, hA.2.2.1, ?_⟩
        by_cases hu : u.1 = 0
        · simp only [hu, ↓reduceIte, zMid] at hA hB ⊢; omega
        · simp only [hu, ↓reduceIte, zMid] at hA hB ⊢; omega
      have hadj : ((zephyrGraph g 4).induce (zephyrBranchSet g v)).Adj
          ⟨(u, w, k, j, zA), hA⟩ ⟨(u, w, k, j, zMid), hMid⟩ := by
        rw [comap_adj, zephyrGraph_adj_iff]
        exact Or.inl ⟨rfl, rfl, rfl, rfl, Or.inl rfl⟩
      exact hadj.reachable.trans
        (ih zMid zB (by simp [zMid]; omega) (by simp [zMid]; omega) hMid hB)
  rcases le_total z₁.1 z₂.1 with hle | hle
  · exact aux (z₂.1 - z₁.1) z₁ z₂ hle rfl h1 h2
  · exact (aux (z₁.1 - z₂.1) z₂ z₁ hle rfl h2 h1).symm

/-- Every `zephyrBranchSet g v` (`1 ≤ g`, `v < 16 * g - 8`) has exact cardinality `g + 1`. -/
theorem card_zephyrBranchSet {g v : ℕ} (hg : 1 ≤ g) (hv : v < 16 * g - 8) :
    (zephyrBranchSet g v).ncard = g + 1 := by
  obtain ⟨hs_lt, hk_lt, hj_lt, hz₀_lt⟩ := zephyr_pivot_lt hg hv
  let s : Fin (2 * g + 1) := ⟨v / 8 + 1, hs_lt⟩
  let k : Fin 4 := ⟨(v % 8) / 2, hk_lt⟩
  let j : Fin 2 := ⟨v % 2, hj_lt⟩
  let z₀ : ℕ := (v / 8 + 1 - v % 2) / 2
  have hmem_iff : ∀ x : ZephyrVertex g 4, x ∈ zephyrBranchSet g v ↔
      x.2.1 = s ∧ x.2.2.1 = k ∧ x.2.2.2.1 = j ∧
        ((x.1 = 0 ∧ x.2.2.2.2.1 ≤ z₀) ∨ (x.1 = 1 ∧ z₀ ≤ x.2.2.2.2.1)) := by
    rintro ⟨u, wx, kx, jx, zx⟩
    rw [mem_zephyrBranchSet_iff]
    fin_cases u <;> simp [s, k, j, z₀, Fin.ext_iff]
  let φ : Fin (g + 1) ≃ zephyrBranchSet g v :=
    { toFun := fun t ↦
        if ht : t.1 ≤ z₀ then
          ⟨(0, s, k, j, ⟨t.1, by omega⟩), by simp [hmem_iff, ht]⟩
        else
          ⟨(1, s, k, j, ⟨t.1 - 1, by omega⟩), by simp [hmem_iff]; omega⟩
      invFun := fun x ↦ ⟨if x.1.1.1 = 0 then x.1.2.2.2.2.1 else x.1.2.2.2.2.1 + 1, by
        have hx := (hmem_iff x.1).mp x.2
        have hz : x.1.2.2.2.2.1 < g := x.1.2.2.2.2.2
        split_ifs <;> omega⟩
      left_inv := fun t ↦ by
        ext
        by_cases ht : t.1 ≤ z₀ <;> simp [ht]; omega
      right_inv := fun x ↦ by
        rcases x with ⟨⟨u, wx, kx, jx, zx⟩, hx⟩
        obtain ⟨rfl, rfl, rfl, hdir⟩ := (hmem_iff _).mp hx
        rcases hdir with ⟨rfl, hle⟩ | ⟨rfl, hle⟩
        · simp [hle]
        · dsimp only at hle
          have hnot : ¬ zx.1 + 1 ≤ z₀ := by omega
          simp [hnot] }
  rw [← Nat.card_coe_set_eq, Nat.card_congr φ.symm, Nat.card_fin]

/-- Constructive connected branch-set minor model of `K_{16g - 8}` inside $Z_g$ (`t = 4`)
for every `g ≥ 1`. -/
theorem isMinorModel_completeGraph_zephyrGraph {g : ℕ} (hg : 1 ≤ g) :
    IsMinorModel (⊤ : SimpleGraph (Fin (16 * g - 8))) (zephyrGraph g 4)
      (fun v ↦ zephyrBranchSet g v.1) := by
  rw [isMinorModel_iff]
  refine ⟨fun v ↦ ?_, fun v ↦ ?_, fun v₁ v₂ hne ↦ ?_, fun {v₁ v₂} hadj ↦ ?_⟩
  · obtain ⟨hs, hk, hj, hz₀⟩ := zephyr_pivot_lt hg v.2
    refine ⟨(0, ⟨v.1 / 8 + 1, hs⟩, ⟨(v.1 % 8) / 2, hk⟩, ⟨v.1 % 2, hj⟩,
      ⟨(v.1 / 8 + 1 - v.1 % 2) / 2, hz₀⟩), ?_⟩
    simp
  · obtain ⟨hs, hk, hj, hz₀⟩ := zephyr_pivot_lt hg v.2
    let s : Fin (2 * g + 1) := ⟨v.1 / 8 + 1, hs⟩
    let k : Fin 4 := ⟨(v.1 % 8) / 2, hk⟩
    let j : Fin 2 := ⟨v.1 % 2, hj⟩
    let zPiv : Fin g := ⟨(v.1 / 8 + 1 - v.1 % 2) / 2, hz₀⟩
    have h0mem : (0, s, k, j, zPiv) ∈ zephyrBranchSet g v.1 := by simp [s, k, j, zPiv]
    have h1mem : (1, s, k, j, zPiv) ∈ zephyrBranchSet g v.1 := by simp [s, k, j, zPiv]
    have hcross : ((zephyrGraph g 4).induce (zephyrBranchSet g v.1)).Adj
        ⟨(0, s, k, j, zPiv), h0mem⟩ ⟨(1, s, k, j, zPiv), h1mem⟩ := by
      rw [comap_adj, zephyrGraph_adj_iff]
      refine Or.inr (Or.inr (Or.inl ⟨rfl, rfl, ?_, ?_⟩)) <;>
        exact zephyr_pivot_crossing (v.1 / 8 + 1) (v.1 % 2) (by omega) (by omega)
    rw [connected_iff]
    refine ⟨fun x y ↦ ?_, ⟨⟨(0, s, k, j, zPiv), h0mem⟩⟩⟩
    have hx_part : ∀ a : zephyrBranchSet g v.1,
        ((zephyrGraph g 4).induce (zephyrBranchSet g v.1)).Reachable
          a ⟨(0, s, k, j, zPiv), h0mem⟩ := by
      rintro ⟨⟨u, w, ka, ja, za⟩, ha⟩
      have ha' := ha
      rw [mem_zephyrBranchSet_iff] at ha'
      have hw : w = s := Fin.ext ha'.1
      have hka : ka = k := Fin.ext ha'.2.1
      have hja : ja = j := Fin.ext ha'.2.2.1
      subst hw; subst hka; subst hja
      fin_cases u
      · exact reachable_along_line 0 ha h0mem
      · exact (reachable_along_line 1 ha h1mem).trans hcross.symm.reachable
    exact (hx_part x).trans (hx_part y).symm
  · dsimp only; rw [Set.disjoint_left]
    intro x hx₁ hx₂
    rw [mem_zephyrBranchSet_iff] at hx₁ hx₂
    apply hne
    ext
    omega
  · have hne : v₁ ≠ v₂ := (top_adj v₁ v₂).mp hadj
    obtain ⟨hs₁, hk₁, hj₁, hz₁⟩ := zephyr_pivot_lt hg v₁.2
    obtain ⟨hs₂, hk₂, hj₂, hz₂⟩ := zephyr_pivot_lt hg v₂.2
    let fCross (a b : Fin (16 * g - 8)) (ha : b.1 / 8 ≤ a.1 / 8) :
        ∃ x ∈ zephyrBranchSet g b.1, ∃ y ∈ zephyrBranchSet g a.1, (zephyrGraph g 4).Adj x y := by
      obtain ⟨hsa, hka, hja, _⟩ := zephyr_pivot_lt hg a.2
      obtain ⟨hsb, hkb, hjb, _⟩ := zephyr_pivot_lt hg b.2
      have hza_lt : (a.1 / 8 + 1 - b.1 % 2) / 2 < g := by omega
      have hzb_lt : (b.1 / 8 + 1 - a.1 % 2) / 2 < g := by omega
      let x : ZephyrVertex g 4 :=
        (1, ⟨b.1 / 8 + 1, hsb⟩, ⟨(b.1 % 8) / 2, hkb⟩, ⟨b.1 % 2, hjb⟩,
          ⟨(a.1 / 8 + 1 - b.1 % 2) / 2, hza_lt⟩)
      let y : ZephyrVertex g 4 :=
        (0, ⟨a.1 / 8 + 1, hsa⟩, ⟨(a.1 % 8) / 2, hka⟩, ⟨a.1 % 2, hja⟩,
          ⟨(b.1 / 8 + 1 - a.1 % 2) / 2, hzb_lt⟩)
      refine ⟨x, ?_, y, ?_, ?_⟩
      · simp [x]; omega
      · simp [y]; omega
      · rw [zephyrGraph_adj_iff]
        refine Or.inr (Or.inr (Or.inr ⟨rfl, rfl, ?_, ?_⟩))
        · exact zephyr_pivot_crossing (b.1 / 8 + 1) (a.1 % 2) (by omega) (by omega)
        · exact zephyr_pivot_crossing (a.1 / 8 + 1) (b.1 % 2) (by omega) (by omega)
    rcases le_total (v₁.1 / 8) (v₂.1 / 8) with hle | hle
    · exact fCross v₂ v₁ hle
    · obtain ⟨y, hy, x, hx, hyx⟩ := fCross v₁ v₂ hle
      exact ⟨x, hx, y, hy, hyx.symm⟩

/-- For every `g ≥ 1`, $Z_g$ has a $K_{16g - 8}$ clique minor. -/
theorem hasCliqueMinor_zephyrGraph {g : ℕ} (hg : 1 ≤ g) :
    (zephyrGraph g 4).HasCliqueMinor (16 * g - 8) := by
  rw [hasCliqueMinor_iff]
  exact ⟨fun v ↦ zephyrBranchSet g v.1, isMinorModel_completeGraph_zephyrGraph hg⟩

private lemma isMinorModel_completeGraph_of_le {q g : ℕ} (hg : 1 ≤ g) (hq : q + 8 ≤ 16 * g) :
    IsMinorModel (⊤ : SimpleGraph (Fin q)) (zephyrGraph g 4) (fun v ↦ zephyrBranchSet g v.1) := by
  have hK := isMinorModel_completeGraph_zephyrGraph hg
  have hle : q ≤ 16 * g - 8 := by omega
  let emb : Fin q → Fin (16 * g - 8) := fun v ↦ ⟨v.1, Nat.lt_of_lt_of_le v.2 hle⟩
  have hemb_inj : Function.Injective emb := fun a b h ↦
    Fin.ext (congrArg (Fin.val : Fin (16 * g - 8) → ℕ) h)
  refine ⟨fun v ↦ hK.nonempty (emb v), fun v ↦ hK.connected (emb v),
    fun v₁ v₂ hne ↦ hK.disjoint (hemb_inj.ne hne), fun {v₁ v₂} hadj ↦ ?_⟩
  exact hK.exists_adj ((top_adj _ _).mpr (hemb_inj.ne ((top_adj _ _).mp hadj)))

/-- Every graph `H` on `q` vertices embeds into $Z_g$ using the explicit branch sets
`zephyrBranchSet g` whenever $Z_g$ has at least $(q + 8)^2 / 8 + q + 8$ qubits. -/
theorem isMinorModel_of_qubit_bound {q g : ℕ} (H : SimpleGraph (Fin q))
    (hCap : (q + 8 : ℝ) ^ 2 / 8 + q + 8 ≤ (Fintype.card (ZephyrVertex g 4) : ℝ)) :
    IsMinorModel H (zephyrGraph g 4) (fun v ↦ zephyrBranchSet g v.1) := by
  rw [card_zephyrVertex_four] at hCap
  push_cast at hCap
  obtain ⟨hg, hq⟩ := (zephyrQubitBound_iff q g).mp hCap
  have htop := isMinorModel_completeGraph_of_le hg hq
  exact ⟨htop.nonempty, htop.connected, fun v₁ v₂ hne ↦ htop.disjoint hne,
    fun {v₁ v₂} hadj ↦ htop.exists_adj ((top_adj _ _).mpr hadj.ne)⟩

/-- Graph minor consequence of `isMinorModel_of_qubit_bound`. -/
theorem isMinor_of_qubit_bound {q g : ℕ} (H : SimpleGraph (Fin q))
    (hCap : (q + 8 : ℝ) ^ 2 / 8 + q + 8 ≤ (Fintype.card (ZephyrVertex g 4) : ℝ)) :
    IsMinor H (zephyrGraph g 4) :=
  ⟨fun v ↦ zephyrBranchSet g v.1, isMinorModel_of_qubit_bound H hCap⟩

/-! ### 4. Base-case and chain-length sharpness witnesses -/

/-- Base-case witness: $Z_1$ (`48` qubits) embeds $K_8$ as a graph minor. -/
theorem hasCliqueMinor_zephyrGraph_one : (zephyrGraph 1 4).HasCliqueMinor 8 := by
  simpa using hasCliqueMinor_zephyrGraph (g := 1) le_rfl

private lemma zephyr_one_same_orientation_not_three_clique {a b c : ZephyrVertex 1 4}
    (hab : (zephyrGraph 1 4).Adj a b) (hac : (zephyrGraph 1 4).Adj a c)
    (hbc : (zephyrGraph 1 4).Adj b c) (huab : a.1 = b.1) (huac : a.1 = c.1) : False := by
  have hubc : b.1 = c.1 := huab.symm.trans huac
  have odd_only : ∀ {x y : ZephyrVertex 1 4},
      (zephyrGraph 1 4).Adj x y → x.1 = y.1 → x.2.2.2.1 ≠ y.2.2.2.1 := by
    intro x y hadj hxy
    rw [zephyrGraph_adj_iff] at hadj
    rcases hadj with (⟨_, _, _, _, hz | hz⟩ | ⟨_, _, _, hj, _⟩ | (⟨h0, h1, _⟩ | ⟨h0, h1, _⟩))
    · have : x.2.2.2.2.1 < 1 := x.2.2.2.2.2; have : y.2.2.2.2.1 < 1 := y.2.2.2.2.2; omega
    · have : x.2.2.2.2.1 < 1 := x.2.2.2.2.2; have : y.2.2.2.2.1 < 1 := y.2.2.2.2.2; omega
    · exact hj
    · exact absurd (h0.symm.trans (hxy.trans h1)) (by decide)
    · exact absurd (h0.symm.trans (hxy.symm.trans h1)) (by decide)
  have hjab : a.2.2.2.1 ≠ b.2.2.2.1 := odd_only hab huab
  have hjac : a.2.2.2.1 ≠ c.2.2.2.1 := odd_only hac huac
  have hjbc : b.2.2.2.1 ≠ c.2.2.2.1 := odd_only hbc hubc
  rcases a with ⟨_, _, _, ja, _⟩
  rcases b with ⟨_, _, _, jb, _⟩
  rcases c with ⟨_, _, _, jc, _⟩
  fin_cases ja <;> fin_cases jb <;> fin_cases jc <;> simp_all

/-- Sharpness witness for chain lengths at $g = 1$: no minor model of $K_8$ in $Z_1$ can have
all branch sets of cardinality at most $1$ (so chain length $2 = g + 1$ is strictly necessary at
$g = 1$). -/
theorem not_isMinorModel_completeGraph_fin8_zephyrGraph_one_card_one :
    ¬ ∃ B : Fin 8 → Set (ZephyrVertex 1 4),
      IsMinorModel (⊤ : SimpleGraph (Fin 8)) (zephyrGraph 1 4) B ∧ ∀ v, (B v).ncard ≤ 1 := by
  rintro ⟨B, hB, hcard⟩
  have huniq : ∀ v : Fin 8, ∃ x : ZephyrVertex 1 4, B v = {x} := fun v ↦ by
    obtain ⟨x, hx⟩ := hB.nonempty v
    have hsub : {x} ⊆ B v := Set.singleton_subset_iff.mpr hx
    have hfin : (B v).Finite := Set.toFinite _
    have hle : ({x} : Set _).ncard ≤ (B v).ncard := Set.ncard_le_ncard hsub hfin
    rw [Set.ncard_singleton] at hle
    have h1 : (B v).ncard = 1 := le_antisymm (hcard v) hle
    exact ⟨x, (Set.ncard_eq_one.mp h1).elim fun y hy ↦ by
      rw [hy] at hx; rw [hy, Set.mem_singleton_iff.mp hx]⟩
  choose f hf using huniq
  have hadj : ∀ {u v : Fin 8}, u ≠ v → (zephyrGraph 1 4).Adj (f u) (f v) := fun {u v} huv ↦ by
    obtain ⟨x, hx, y, hy, hxy⟩ := hB.exists_adj ((top_adj u v).mpr huv)
    rw [hf u, Set.mem_singleton_iff] at hx
    rw [hf v, Set.mem_singleton_iff] at hy
    subst hx; subst hy; exact hxy
  have hpig : ∀ S : Finset (Fin 8), 3 ≤ S.card →
      (∀ u ∈ S, (f u).1 = 0) ∨ (∀ u ∈ S, (f u).1 = 1) → False := by
    intro S hS hdir
    have htri : ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ ∃ c ∈ S, a ≠ c ∧ b ≠ c := by
      have hlen : 3 ≤ S.toList.length := by simpa using hS
      match hL : S.toList with
      | [] | [_] | [_, _] => simp [hL] at hlen
      | a :: b :: c :: _ =>
        have hnd := S.nodup_toList
        rw [hL] at hnd
        simp only [List.nodup_cons, List.mem_cons, not_or] at hnd
        have hm : ∀ z, z ∈ a :: b :: c :: _ → z ∈ S := fun z hz ↦ Finset.mem_toList.mp (hL ▸ hz)
        exact ⟨a, hm a (by simp), b, hm b (by simp), hnd.1.1, c, hm c (by simp),
          hnd.1.2.1, hnd.2.1.1⟩
    obtain ⟨a, ha, b, hb, hab, c, hc, hac, hbc⟩ := htri
    rcases hdir with h0 | h1
    · exact zephyr_one_same_orientation_not_three_clique (hadj hab) (hadj hac) (hadj hbc)
        ((h0 a ha).trans (h0 b hb).symm) ((h0 a ha).trans (h0 c hc).symm)
    · exact zephyr_one_same_orientation_not_three_clique (hadj hab) (hadj hac) (hadj hbc)
        ((h1 a ha).trans (h1 b hb).symm) ((h1 a ha).trans (h1 c hc).symm)
  let S0 : Finset (Fin 8) := Finset.univ.filter fun u ↦ (f u).1 = 0
  let S1 : Finset (Fin 8) := Finset.univ.filter fun u ↦ (f u).1 = 1
  have hsum : S0.card + S1.card = 8 := by
    have hunion : S0 ∪ S1 = Finset.univ := by
      ext u; simp only [S0, S1, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        iff_true]
      rcases h : (f u).1 with ⟨_ | k, hk⟩
      · left; rfl
      · right; ext; simp; omega
    have hdisj : Disjoint S0 S1 := Finset.disjoint_left.mpr fun u hu₀ hu₁ ↦ by
      simp only [S0, S1, Finset.mem_filter] at hu₀ hu₁
      exact absurd (hu₀.2.symm.trans hu₁.2) (by decide)
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  rcases le_or_gt 3 S0.card with h3 | hlt3
  · exact hpig S0 h3 (Or.inl fun u hu ↦ (Finset.mem_filter.mp hu).2)
  · have h3' : 3 ≤ S1.card := by omega
    exact hpig S1 h3' (Or.inr fun u hu ↦ (Finset.mem_filter.mp hu).2)

end Papers.arxiv_2512_15070
end
