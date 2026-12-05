module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryan Alweiss, Matthew Bowen, Marcin Sabok,
   "Sums, products, and exponents in two-colorings of the naturals", arXiv:2512.09598,
   https://arxiv.org/abs/2512.09598. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_09598.Defs

import Papers.arxiv_2512_09598.PolynomialDistribution
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multiplicative Structure and Second Proof of the Monochromatic Sum-Product Theorem

This module formalizes Section 3.2 and Theorem 2.5 (rational Moreira theorem) of
`updated.tex` (`arXiv:2512.09598`) under standard Lean axioms:

1. **(Multiplicatively central)$^*$ Moreira theorem (`prop_central_star`,
   `theorem_rational_moreira`, Proposition 3.8 / Theorem 2.5)**: For every finite zero-constant
   rational polynomial family `P ⊆ x ℚ[x]` and finite coloring `c : ℕ+ → κ`, the set of step
   sizes `y` admitting a monochromatic `{x, x * y, x + p(y) : p ∈ P}` configuration is
   `(multiplicatively central)*` and in particular nonempty.
2. **Syndetic-central and syndetic-cover polynomial patterns (`prop_s_plus_c`,
   `cor_all_syndetic`, `cor_all_syndetic_via_moreira`, Proposition 3.7 / Corollary 3.9)**: Every
   subset of `ℕ+` that is both multiplicatively syndetic and multiplicatively central contains
   `{x, y, x * y, x + p(y) : p ∈ P}` for every finite `P ⊆ x ℤ[x]`; consequently, any finite
   cover of `ℕ+` by multiplicatively syndetic sets contains such a configuration in one of its
   pieces (proved both via `prop_s_plus_c` and directly via `theorem_rational_moreira`).
3. **Thick binary covers and second proof of Theorem 1.2 (`all_thick_chain`,
   `lemma_all_thick_one`, `lemma_all_thick`, `theorem_t1_second_proof`)**:
   - `all_thick_chain` establishes the Section 3.2 inductive sequence `R₀ ⊇ ⋯ ⊇ R_N` and
     `t₁, …, t_N ∈ B` for every `k : ℕ` and every `N : ℕ` (repairing the index and bound typos in
     the source).
   - `lemma_all_thick_one` proves the `k = 1` case directly from `all_thick_chain`.
   - `ThickTransferObstruction.lean` (`not_all_thick_transfer_step`) constructs an explicit
     two-coloring obstruction for `k = 2, N = 3` showing that the source's transfer step from
     `a' ∈ R_i` to `x + l * y ∈ B` fails for `k ≥ 2` even under all inductive and
     local-avoidance hypotheses.
   - `lemma_all_thick` handles `k = 0` and `k = 1` via `lemma_all_thick_one` and `k ≥ 2` via
     `theorem_t1_first_proof`, yielding `theorem_t1_second_proof`.
-/

public section

namespace Papers.arxiv_2512_09598

open scoped Pointwise

/-! ### Prefix and Segment Product Helpers -/

private def tuplePrefixProd {k : ℕ} (y : Fin k → ℕ+) (i : Fin (k + 1)) : ℕ+ :=
  ∏ s : Fin k, if s.1 < i.1 then y s else 1

private lemma tuplePrefixProd_zero {k : ℕ} (y : Fin k → ℕ+) :
    tuplePrefixProd y 0 = 1 := by
  simp [tuplePrefixProd]

private lemma tuplePrefixProd_snoc_castSucc {k : ℕ} (y : Fin k → ℕ+) (yNew : ℕ+)
    (i : Fin (k + 1)) :
    tuplePrefixProd (Fin.snoc y yNew) i.castSucc = tuplePrefixProd y i := by
  rw [tuplePrefixProd, Fin.prod_univ_castSucc, tuplePrefixProd]
  have hlast : ¬ (Fin.last k).1 < i.castSucc.1 := by
    have hi : i.1 ≤ k := Nat.le_of_lt_succ i.2
    simp [hi]
  simp only [hlast, ↓reduceIte, mul_one]
  refine Finset.prod_congr rfl fun s _ ↦ ?_
  rw [Fin.snoc_castSucc]
  rfl

private lemma tuplePrefixProd_snoc_last {k : ℕ} (y : Fin k → ℕ+) (yNew : ℕ+) :
    tuplePrefixProd (Fin.snoc y yNew) (Fin.last (k + 1)) =
      tuplePrefixProd y (Fin.last k) * yNew := by
  rw [tuplePrefixProd, Fin.prod_univ_castSucc, tuplePrefixProd]
  have hlast : (Fin.last k).1 < (Fin.last (k + 1)).1 := by simp
  simp only [hlast, ↓reduceIte, Fin.snoc_last]
  congr 1
  refine Finset.prod_congr rfl fun s _ ↦ ?_
  rw [Fin.snoc_castSucc]
  simp [Nat.lt_succ_of_lt s.2, s.2]

private def tupleSegProd {k : ℕ} (y : Fin k → ℕ+) (a b : ℕ) : ℕ+ :=
  ∏ s : Fin k, if a ≤ s.1 ∧ s.1 < b then y s else 1

private lemma tupleSegProd_self {k : ℕ} (y : Fin k → ℕ+) (a : ℕ) :
    tupleSegProd y a a = 1 := by
  have h : ∀ s : Fin k, ¬ (a ≤ s.1 ∧ s.1 < a) := fun s hs ↦ by omega
  simp [tupleSegProd, h]

private lemma tupleSegProd_snoc_of_le {k : ℕ} (y : Fin k → ℕ+) (yNew : ℕ+) (a b : ℕ)
    (hb : b ≤ k) :
    tupleSegProd (Fin.snoc y yNew) a b = tupleSegProd y a b := by
  rw [tupleSegProd, Fin.prod_univ_castSucc, tupleSegProd]
  have hlast : ¬ (a ≤ (Fin.last k).1 ∧ (Fin.last k).1 < b) := by
    simp
    omega
  simp only [hlast, ↓reduceIte, mul_one]
  refine Finset.prod_congr rfl fun s _ ↦ ?_
  rw [Fin.snoc_castSucc]
  rfl

private lemma tupleSegProd_snoc_last {k : ℕ} (y : Fin k → ℕ+) (yNew : ℕ+) (a : ℕ)
    (ha : a ≤ k) :
    tupleSegProd (Fin.snoc y yNew) a (k + 1) = tupleSegProd y a k * yNew := by
  rw [tupleSegProd, Fin.prod_univ_castSucc, tupleSegProd]
  have hlast : a ≤ (Fin.last k).1 ∧ (Fin.last k).1 < k + 1 := by
    simpa using ha
  simp only [hlast, Fin.snoc_last]
  congr 1
  refine Finset.prod_congr rfl fun s _ ↦ ?_
  rw [Fin.snoc_castSucc]
  have hs : (s.1 < k + 1) ↔ (s.1 < k) := by
    have := s.isLt
    omega
  simp [hs]

private lemma tupleSegProd_mul_last {k : ℕ} (y : Fin k → ℕ+) {a : ℕ} {m : Fin k}
    (ham : a ≤ m.1) :
    tupleSegProd y a m.1 * y m = tupleSegProd y a (m.1 + 1) := by
  have hterm : y m = ∏ s : Fin k, if s = m then y s else 1 := by simp
  conv_lhs => rhs; rw [hterm]
  rw [tupleSegProd, tupleSegProd, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun s _ ↦ ?_
  by_cases hsm : s = m
  · subst hsm
    simp [ham]
  · have hsne : s.1 ≠ m.1 := fun h ↦ hsm (Fin.ext h)
    split_ifs <;> simp only [mul_one] <;> omega

private lemma tuplePrefixProd_mul_tupleSegProd {k : ℕ} (y : Fin k → ℕ+) {i j : Fin (k + 1)}
    (hij : i ≤ j) :
    tuplePrefixProd y i * tupleSegProd y i.1 j.1 = tuplePrefixProd y j := by
  rw [tuplePrefixProd, tupleSegProd, tuplePrefixProd, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun s _ ↦ ?_
  have hij' : i.1 ≤ j.1 := hij
  split_ifs <;> simp_all <;> omega

private lemma tupleSegProd_le_prefixProd_last {k : ℕ} (y : Fin k → ℕ+) (a : Fin (k + 1)) :
    (tupleSegProd y a.1 k : ℕ) ≤ (tuplePrefixProd y (Fin.last k) : ℕ) := by
  have hprod : tuplePrefixProd y a * tupleSegProd y a.1 k = tuplePrefixProd y (Fin.last k) :=
    tuplePrefixProd_mul_tupleSegProd y (Fin.le_last a)
  have hval : (tuplePrefixProd y a : ℕ) * (tupleSegProd y a.1 k : ℕ) =
      (tuplePrefixProd y (Fin.last k) : ℕ) := by
    simpa [PNat.mul_coe] using congrArg PNat.val hprod
  rw [← hval]
  exact Nat.le_mul_of_pos_left _ (tuplePrefixProd y a).pos

/-! ### `(multiplicatively central)*` Moreira Theorem and Rational Moreira -/

private lemma central_star_chain {P : Finset (Polynomial ℚ)} (hP : IsZeroConstRatPoly P)
    {κ : Type*} [Finite κ] (c : ℕ+ → κ) (col₀ : κ)
    (hcol₀ : ({n : ℕ+ | c n = col₀}).IsAddPiecewiseSyndeticSet)
    (S : ℕ+ → Finset ℕ+) (hScard : ∀ m : ℕ+, (S m).card = (m : ℕ)) :
    ∀ k : ℕ, ∃ (A : Fin (k + 1) → Set ℕ+) (idx : Fin k → ℕ+) (y : Fin k → ℕ+)
      (col : Fin (k + 1) → κ),
      (∀ i : Fin (k + 1), (A i).IsAddPiecewiseSyndeticSet) ∧
      (∀ s : Fin k, A s.succ ⊆ A s.castSucc) ∧
      StrictMono idx ∧
      (∀ s : Fin k, ∃ (F : Finset ℕ+) (hF : F.Nonempty),
        F ⊆ S (idx s) ∧ y s = PNat.finsetSum F hF) ∧
      (∀ i : Fin (k + 1), tuplePrefixProd y i • A i ⊆ {n : ℕ+ | c n = col i}) ∧
      (∀ (s : Fin k) (i : Fin (k + 1)), i.1 ≤ s.1 → ∀ p ∈ P,
        A s.succ ⊆
          Set.ratPolyShiftPreimage
            (Polynomial.C ((tuplePrefixProd y i : ℕ) : ℚ)⁻¹ *
              p.comp (Polynomial.C ((tupleSegProd y i.1 s.1 : ℕ) : ℚ) * Polynomial.X))
            (y s) (A s.castSucc)) := by
  classical
  intro k
  induction k with
  | zero =>
    refine ⟨fun _ ↦ {n : ℕ+ | c n = col₀}, Fin.elim0, Fin.elim0, fun _ ↦ col₀,
      fun _ ↦ hcol₀, fun s ↦ Fin.elim0 s, fun a ↦ Fin.elim0 a, fun s ↦ Fin.elim0 s,
      ?_, fun s ↦ Fin.elim0 s⟩
    intro i
    fin_cases i
    change (tuplePrefixProd Fin.elim0 0) • {n : ℕ+ | c n = col₀} ⊆ {n : ℕ+ | c n = col₀}
    rw [tuplePrefixProd_zero, one_smul]
  | succ k ih =>
    obtain ⟨A, idx, y, col, hAps, hAsub, hidx, hyFS, hmono, hshift⟩ := ih
    let A_last : Set ℕ+ := A (Fin.last k)
    let P_k : Finset (Polynomial ℚ) :=
      (P ×ˢ (Finset.univ : Finset (Fin (k + 1)))).image fun pi ↦
        Polynomial.C ((tuplePrefixProd y pi.2 : ℕ) : ℚ)⁻¹ *
          pi.1.comp (Polynomial.C ((tupleSegProd y pi.2.1 k : ℕ) : ℚ) * Polynomial.X)
    have hP_k : IsZeroConstRatPoly P_k := by
      refine isZeroConstRatPoly_iff.mpr fun q hq ↦ ?_
      rcases Finset.mem_image.mp hq with ⟨⟨p, i⟩, hpi, rfl⟩
      have hp : p ∈ P := (Finset.mem_product.mp hpi).1
      simp [isZeroConstRatPoly_iff.mp hP p hp]
    obtain ⟨n, hn⟩ := exists_finset_sum_ratPoly_vdw (hAps (Fin.last k)) hP_k
    let idxSup : ℕ := (Finset.univ : Finset (Fin k)).sup (fun s ↦ (idx s : ℕ)) + 1
    let idxNew : ℕ+ := ⟨max (n : ℕ) idxSup, Nat.lt_of_lt_of_le n.pos (le_max_left _ _)⟩
    have hn_le : (n : ℕ) ≤ (S idxNew).card := by
      rw [hScard idxNew]
      exact le_max_left _ _
    obtain ⟨FNew, hFNew_ne, hFNew_sub, hA'_ps⟩ := hn (S idxNew) hn_le
    let yNew : ℕ+ := PNat.finsetSum FNew hFNew_ne
    have hyNew_eq : (⟨∑ s ∈ FNew, (s : ℕ), Finset.sum_pos (fun s _ ↦ s.2) hFNew_ne⟩ : ℕ+) =
        yNew :=
      PNat.eq (PNat.coe_finsetSum FNew hFNew_ne).symm
    let A' : Set ℕ+ := A_last ∩ ⋂ q ∈ P_k, Set.ratPolyShiftPreimage q yNew A_last
    have hA'_ps' : A'.IsAddPiecewiseSyndeticSet := by
      simpa only [A', hyNew_eq] using hA'_ps
    let m : ℕ+ := tuplePrefixProd y (Fin.last k) * yNew
    have hmA' : (m • A').IsAddPiecewiseSyndeticSet :=
      IsAddPiecewiseSyndeticSet.smul_pnat hA'_ps' m
    obtain ⟨colNew, hE_ps⟩ := IsAddPiecewiseSyndeticSet.exists_color_subset hmA' c
    let E : Set ℕ+ := {z ∈ m • A' | c z = colNew}
    have hE_sub : E ⊆ m • (Set.univ : Set ℕ+) :=
      fun z hz ↦ Set.smul_set_mono (Set.subset_univ A') hz.1
    let ANew : Set ℕ+ := Set.leftPreimageSet m E
    have hANew_ps : ANew.IsAddPiecewiseSyndeticSet :=
      IsAddPiecewiseSyndeticSet.leftPreimageSet_of_subset_smul hE_ps hE_sub
    have hANew_sub_A' : ANew ⊆ A' := by
      intro z hz
      rw [Set.mem_leftPreimageSet_iff] at hz
      rcases hz.1 with ⟨z', hz', hzz'⟩
      exact (mul_left_cancel hzz') ▸ hz'
    have hmANew_sub : m • ANew ⊆ {z : ℕ+ | c z = colNew} := by
      rintro _ ⟨z, hz, rfl⟩
      exact (Set.mem_leftPreimageSet_iff.mp hz).2
    refine ⟨Fin.snoc A ANew, Fin.snoc idx idxNew, Fin.snoc y yNew, Fin.snoc col colNew,
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine Fin.lastCases ?_ ?_
      · simpa using hANew_ps
      · intro i; simpa using hAps i
    · refine Fin.lastCases ?_ ?_
      · have hsub : ANew ⊆ A_last := fun z hz ↦ (hANew_sub_A' hz).1
        simpa [Fin.castSucc_castLT, A_last] using hsub
      · intro s
        have hsucc : (s.castSucc).succ = (s.succ).castSucc := by ext; simp
        rw [hsucc, Fin.snoc_castSucc, Fin.snoc_castSucc]
        exact hAsub s
    · intro a b hab
      induction b using Fin.lastCases with
      | last =>
        induction a using Fin.lastCases with
        | last => exact absurd hab (lt_irrefl _)
        | cast a =>
          rw [Fin.snoc_castSucc, Fin.snoc_last]
          have hle : (idx a : ℕ) ≤ (Finset.univ : Finset (Fin k)).sup (fun s ↦ (idx s : ℕ)) :=
            Finset.le_sup (f := fun s ↦ (idx s : ℕ)) (Finset.mem_univ a)
          have hlt : (idx a : ℕ) < idxSup := Nat.lt_succ_of_le hle
          exact show (idx a : ℕ) < (idxNew : ℕ) from lt_of_lt_of_le hlt (le_max_right _ _)
      | cast b =>
        induction a using Fin.lastCases with
        | last => exact absurd hab (not_lt_of_ge (Fin.le_last _))
        | cast a =>
          rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
          exact hidx (Fin.castSucc_lt_castSucc_iff.mp hab)
    · refine Fin.lastCases ?_ ?_
      · rw [Fin.snoc_last, Fin.snoc_last]
        exact ⟨FNew, hFNew_ne, hFNew_sub, rfl⟩
      · intro s
        rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
        exact hyFS s
    · refine Fin.lastCases ?_ ?_
      · rw [Fin.snoc_last, Fin.snoc_last, tuplePrefixProd_snoc_last]
        exact hmANew_sub
      · intro i
        rw [Fin.snoc_castSucc, Fin.snoc_castSucc, tuplePrefixProd_snoc_castSucc]
        exact hmono i
    · intro s
      induction s using Fin.lastCases with
      | last =>
        intro i hi p hp
        have hik : i.1 < k + 1 := Nat.lt_succ_of_le hi
        let i₀ : Fin (k + 1) := ⟨i.1, hik⟩
        have hi_eq : i = i₀.castSucc := Fin.ext rfl
        let q : Polynomial ℚ :=
          Polynomial.C ((tuplePrefixProd y i₀ : ℕ) : ℚ)⁻¹ *
            p.comp (Polynomial.C ((tupleSegProd y i₀.1 k : ℕ) : ℚ) * Polynomial.X)
        have hq_mem : q ∈ P_k :=
          Finset.mem_image.mpr ⟨(p, i₀), Finset.mem_product.mpr ⟨hp, Finset.mem_univ _⟩, rfl⟩
        rw [hi_eq, tuplePrefixProd_snoc_castSucc, Fin.succ_last, Fin.snoc_last, Fin.snoc_last,
          Fin.snoc_castSucc]
        simp only [Fin.val_castSucc, Fin.val_last]
        rw [tupleSegProd_snoc_of_le y yNew i₀.1 k le_rfl]
        intro z hz
        exact (Set.mem_iInter₂.mp (hANew_sub_A' hz).2) q hq_mem
      | cast s₀ =>
        intro i hi p hp
        have hi_le : i.1 ≤ s₀.1 := hi
        have hik : i.1 < k + 1 := Nat.lt_succ_of_lt (Nat.lt_of_le_of_lt hi_le s₀.isLt)
        let i₀ : Fin (k + 1) := ⟨i.1, hik⟩
        have hi_eq : i = i₀.castSucc := Fin.ext rfl
        have hsucc : (s₀.castSucc).succ = (s₀.succ).castSucc := by ext; simp
        have hs₀k : s₀.1 ≤ k := Nat.le_of_lt s₀.isLt
        rw [hi_eq, tuplePrefixProd_snoc_castSucc, hsucc, Fin.snoc_castSucc, Fin.snoc_castSucc,
          Fin.snoc_castSucc]
        simp only [Fin.val_castSucc]
        rw [tupleSegProd_snoc_of_le y yNew i₀.1 s₀.1 hs₀k]
        exact hshift s₀ i₀ hi_le p hp

/-- For every finite zero-constant rational polynomial family `P ⊆ x ℚ[x]` and finite coloring
`c : ℕ+ → κ`, the set of step sizes `y` admitting a monochromatic
`{x, x * y, x + p(y) : p ∈ P}` configuration is `(multiplicatively central)*`. -/
theorem prop_central_star {P : Finset (Polynomial ℚ)} (hP : IsZeroConstRatPoly P)
    {κ : Type*} [Finite κ] (c : ℕ+ → κ) :
    IsMultCentralStar
      {y : ℕ+ | ∃ (col : κ) (x : ℕ+), ContainsRatPolyStepPattern P {n : ℕ+ | c n = col} x y} := by
  classical
  rcases isEmpty_or_nonempty κ with hemp | _
  · exact False.elim (IsEmpty.false (c 1))
  cases nonempty_fintype κ
  obtain ⟨col₀, hcol₀⟩ := exists_color_isAddPiecewiseSyndeticSet c
  rw [isMultCentralStar_iff]
  intro C hC
  obtain ⟨S, _, hScard, hSprod⟩ := hC.exists_pairwiseDisjoint_finset_prod_sum_mem
  let r : ℕ := Fintype.card κ
  obtain ⟨A, idx, y, col, hAps, hAsub, hidx, hyFS, hmono, hshift⟩ :=
    central_star_chain hP c col₀ hcol₀ S hScard r
  have hcard : Fintype.card κ < Fintype.card (Fin (r + 1)) := by simp [r]
  obtain ⟨a, b, hab, hcol_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt col hcard
  suffices hpair : ∀ {i j : Fin (r + 1)}, i < j → col i = col j →
      ∃ yFin ∈ C, ∃ x : ℕ+, ContainsRatPolyStepPattern P {n : ℕ+ | c n = col i} x yFin by
    rcases lt_or_gt_of_ne hab with h | h
    · obtain ⟨yFin, hyC, x, hx⟩ := hpair h hcol_eq
      exact ⟨yFin, ⟨col a, x, hx⟩, hyC⟩
    · obtain ⟨yFin, hyC, x, hx⟩ := hpair h hcol_eq.symm
      exact ⟨yFin, ⟨col b, x, hx⟩, hyC⟩
  intro i j hij hcol_ij
  let J : Finset (Fin r) :=
    (Finset.univ : Finset (Fin r)).filter fun s ↦ i.1 ≤ s.1 ∧ s.1 < j.1
  have hJne : J.Nonempty := by
    have hij' : i.1 < j.1 := hij
    have hjr : j.1 ≤ r := Nat.le_of_lt_succ j.2
    exact ⟨⟨i.1, Nat.lt_of_lt_of_le hij' hjr⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, hij'⟩⟩
  let yFin : ℕ+ := tupleSegProd y i.1 j.1
  have hyFin_prod : yFin = ∏ s ∈ J, y s := by
    change (∏ s : Fin r, if i.1 ≤ s.1 ∧ s.1 < j.1 then y s else 1) = ∏ s ∈ J, y s
    rw [Finset.prod_filter]
  let I : Finset ℕ+ := J.image idx
  have hIne : I.Nonempty := hJne.image idx
  let aFun : ℕ+ → ℕ+ := fun u ↦ ∏ s ∈ J.filter (fun s ↦ idx s = u), y s
  have haFun : ∀ u ∈ I, ∃ (F : Finset ℕ+) (hF : F.Nonempty),
      F ⊆ S u ∧ aFun u = PNat.finsetSum F hF := by
    intro u hu
    rcases Finset.mem_image.mp hu with ⟨s₀, hs₀J, rfl⟩
    have hfilt : J.filter (fun s ↦ idx s = idx s₀) = {s₀} := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨_, hEq⟩
        exact hidx.injective hEq
      · rintro rfl
        exact ⟨hs₀J, rfl⟩
    have ha_eq : aFun (idx s₀) = y s₀ := by
      dsimp only [aFun]
      rw [hfilt, Finset.prod_singleton]
    obtain ⟨F, hF, hFS, hy_eq⟩ := hyFS s₀
    exact ⟨F, hF, hFS, ha_eq.trans hy_eq⟩
  have hyFin_C : yFin ∈ C := by
    have hprod_eq : ∏ u ∈ I, aFun u = yFin := by
      rw [hyFin_prod]
      dsimp only [I]
      rw [Finset.prod_image fun s₁ _ s₂ _ h ↦ hidx.injective h]
      refine Finset.prod_congr rfl fun s hs ↦ ?_
      have hfilt : J.filter (fun t ↦ idx t = idx s) = {s} := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · intro h
          exact hidx.injective h.2
        · rintro rfl
          exact ⟨hs, rfl⟩
      dsimp only [aFun]
      rw [hfilt, Finset.prod_singleton]
    rw [← hprod_eq]
    exact hSprod I hIne aFun haFun
  have hAsub_le : ∀ {u v : Fin (r + 1)}, u ≤ v → A v ⊆ A u := by
    intro u v huv
    have hnat : ∀ m : ℕ, ∀ hm : m < r + 1, u.1 ≤ m → A ⟨m, hm⟩ ⊆ A u := by
      intro m
      induction m with
      | zero =>
        intro hm hum
        have hu0 : u = ⟨0, hm⟩ := Fin.ext (Nat.le_zero.mp hum)
        exact hu0 ▸ Set.Subset.rfl
      | succ m ihm =>
        intro hm hum
        rcases eq_or_lt_of_le hum with h_eq | h_lt
        · have hu_eq : u = ⟨m + 1, hm⟩ := Fin.ext h_eq
          exact hu_eq ▸ Set.Subset.rfl
        · let sm : Fin r := ⟨m, Nat.lt_of_succ_lt_succ hm⟩
          have h1 : A sm.succ ⊆ A sm.castSucc := hAsub sm
          have h2 : A sm.castSucc ⊆ A u := ihm sm.castSucc.isLt (Nat.lt_succ_iff.mp h_lt)
          exact h1.trans h2
    exact hnat v.1 v.2 huv
  have hAj_ne : (A j).Nonempty := Set.nonempty_iff_ne_empty.mpr fun hemp ↦
    Set.not_isAddPiecewiseSyndeticSet_empty (hemp ▸ hAps j)
  obtain ⟨x', hx'⟩ := hAj_ne
  let m_i : ℕ+ := tuplePrefixProd y i
  let x : ℕ+ := m_i * x'
  refine ⟨yFin, hyFin_C, x, ?_⟩
  rw [containsRatPolyStepPattern_iff]
  refine ⟨?_, ?_, fun p hp ↦ ?_⟩
  · have hx'_Ai : x' ∈ A i := hAsub_le hij.le hx'
    exact hmono i ⟨x', hx'_Ai, rfl⟩
  · have hprod_pref : m_i * yFin = tuplePrefixProd y j :=
      tuplePrefixProd_mul_tupleSegProd y hij.le
    have hmul_eq : x * yFin = tuplePrefixProd y j * x' := by
      dsimp only [x]
      rw [mul_right_comm, hprod_pref]
    rw [hmul_eq, hcol_ij]
    exact hmono j ⟨x', hx', rfl⟩
  · have hj_pos : 0 < j.1 := Nat.lt_of_le_of_lt (Nat.zero_le _) hij
    have hj_pred_lt : j.1 - 1 < r := by omega
    let j' : Fin r := ⟨j.1 - 1, hj_pred_lt⟩
    have hj'_succ : j'.succ = j := Fin.ext (by change j.1 - 1 + 1 = j.1; omega)
    have hij' : i.1 ≤ j'.1 := by change i.1 ≤ j.1 - 1; omega
    have hx'_succ : x' ∈ A j'.succ := hj'_succ.symm ▸ hx'
    have hpre := hshift j' i hij' p hp hx'_succ
    obtain ⟨z, hz_cast, hzeq⟩ := Set.mem_ratPolyShiftPreimage_iff.mp hpre
    have hcast_ge : i ≤ j'.castSucc := hij'
    have hz_Ai : z ∈ A i := hAsub_le hcast_ge hz_cast
    have hm_z : m_i * z ∈ {n : ℕ+ | c n = col i} := hmono i ⟨z, hz_Ai, rfl⟩
    refine Set.mem_ratPolyShiftPreimage_iff.mpr ⟨m_i * z, hm_z, ?_⟩
    have hseg_mul : tupleSegProd y i.1 j'.1 * y j' = yFin := by
      dsimp only [yFin]
      have hj_eq : j'.1 + 1 = j.1 := by change j.1 - 1 + 1 = j.1; omega
      rw [← hj_eq]
      exact tupleSegProd_mul_last y hij'
    have hm_ne : ((m_i : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr m_i.pos.ne'
    have heval :
        (Polynomial.C ((m_i : ℕ) : ℚ)⁻¹ *
          p.comp (Polynomial.C ((tupleSegProd y i.1 j'.1 : ℕ) : ℚ) * Polynomial.X)).eval
            ((y j' : ℕ) : ℚ) =
          ((m_i : ℕ) : ℚ)⁻¹ * p.eval ((yFin : ℕ) : ℚ) := by
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp, Polynomial.eval_X,
        m_i]
      congr 2
      have hval := congrArg PNat.val hseg_mul
      simpa [PNat.mul_coe] using congrArg (Nat.cast : ℕ → ℚ) hval
    rw [heval] at hzeq
    simp only [x, PNat.mul_coe, Nat.cast_mul]
    rw [hzeq, mul_add, ← mul_assoc, mul_inv_cancel₀ hm_ne, one_mul]

/-- Rational Moreira theorem: for every finite zero-constant rational polynomial family
`P ⊆ x ℚ[x]` and finite coloring `c : ℕ+ → κ`, there exist a color `col : κ` and `x, y : ℕ+` with
`{x, x * y, x + p(y) : p ∈ P}` monochromatic in color `col`. -/
theorem theorem_rational_moreira {P : Finset (Polynomial ℚ)} (hP : IsZeroConstRatPoly P)
    {κ : Type*} [Finite κ] (c : ℕ+ → κ) :
    ∃ (col : κ) (x y : ℕ+), ContainsRatPolyStepPattern P {n : ℕ+ | c n = col} x y := by
  obtain ⟨y, col, x, hpat⟩ := (prop_central_star hP c).nonempty
  exact ⟨col, x, y, hpat⟩

/-! ### Syndetic-Central and Syndetic-Cover Polynomial Patterns -/

/-- Any subset `S ⊆ ℕ+` that is both multiplicatively syndetic and multiplicatively central
contains `{x, y, x * y, x + p(y) : p ∈ P}` for every finite zero-constant integer polynomial
family `P ⊆ x ℤ[x]`. -/
theorem prop_s_plus_c {P : Finset (Polynomial ℤ)} (hP : IsZeroConstIntPoly P)
    {S : Set ℕ+} (hS_syn : S.IsSyndeticSet) (hS_cen : S.IsCentralSet) :
    ∃ x y : ℕ+, ContainsFullIntPolyPattern P S x y := by
  classical
  obtain ⟨F, hF⟩ := Set.isSyndeticSet_iff.mp hS_syn
  let c : ℕ+ → ↥F := fun n ↦ ⟨(hF n).choose, (hF n).choose_spec.1⟩
  have hc_mem : ∀ n : ℕ+, (c n : ℕ+) * n ∈ S := fun n ↦ (hF n).choose_spec.2
  let P' : Finset (Polynomial ℚ) :=
    (P.map intToRatPolyEmbedding ×ˢ F).image fun pf ↦
      Polynomial.C ((pf.2 : ℕ) : ℚ)⁻¹ * pf.1
  have hP' : IsZeroConstRatPoly P' := by
    refine isZeroConstRatPoly_iff.mpr fun q hq ↦ ?_
    rcases Finset.mem_image.mp hq with ⟨⟨p, f⟩, hpf, rfl⟩
    have hp : p ∈ P.map intToRatPolyEmbedding := (Finset.mem_product.mp hpf).1
    have hp0 : p.eval 0 = 0 :=
      isZeroConstRatPoly_iff.mp (isZeroConstRatPoly_map_intToRat_iff.mpr hP) p hp
    simp [hp0]
  obtain ⟨y, ⟨col, x', hpat⟩, hyS⟩ := (isMultCentralStar_iff.mp (prop_central_star hP' c)) hS_cen
  let f : ℕ+ := col.1
  have hfF : f ∈ F := col.2
  let x : ℕ+ := f * x'
  refine ⟨x, y, containsFullRatPolyPattern_map_intToRat_iff.mp ?_⟩
  rw [containsRatPolyStepPattern_iff] at hpat
  rcases hpat with ⟨hx'_col, hx'y_col, hpat_P'⟩
  have hx'c : c x' = col := hx'_col
  have hx'yc : c (x' * y) = col := hx'y_col
  have hxS : x ∈ S := by
    have h1 := hc_mem x'
    rwa [hx'c] at h1
  have hxyS : x * y ∈ S := by
    have h1 := hc_mem (x' * y)
    rw [hx'yc] at h1
    simpa only [x, mul_assoc] using h1
  refine containsFullRatPolyPattern_iff.mpr ⟨hxS, hyS, hxyS, fun q hq ↦ ?_⟩
  have hq' : Polynomial.C ((f : ℕ) : ℚ)⁻¹ * q ∈ P' :=
    Finset.mem_image.mpr ⟨(q, f), Finset.mem_product.mpr ⟨hq, hfF⟩, rfl⟩
  have hx'q := hpat_P' _ hq'
  have hsub : {n : ℕ+ | c n = col} ⊆ Set.leftPreimageSet f S := by
    intro n hn
    rw [Set.mem_leftPreimageSet_iff]
    have h1 := hc_mem n
    rwa [show c n = col from hn] at h1
  exact mul_mem_ratPolyShiftPreimage_of_div (ratPolyShiftPreimage_mono hsub hx'q)

/-- In any finite cover of `ℕ+` by multiplicatively syndetic sets `S i` (`i ∈ I`), some `S i`
contains `{x, y, x * y, x + p(y) : p ∈ P}` for every finite zero-constant integer polynomial
family `P ⊆ x ℤ[x]`. -/
theorem cor_all_syndetic {ι : Type*} (I : Finset ι) (S : ι → Set ℕ+)
    (hcov : (Set.univ : Set ℕ+) ⊆ ⋃ i ∈ I, S i)
    (hsyn : ∀ i ∈ I, (S i).IsSyndeticSet)
    {P : Finset (Polynomial ℤ)} (hP : IsZeroConstIntPoly P) :
    ∃ i ∈ I, ∃ x y : ℕ+, ContainsFullIntPolyPattern P (S i) x y := by
  obtain ⟨i, hiI, hi_cen⟩ := exists_mem_isCentralSet_of_cover I S hcov
  obtain ⟨x, y, hpat⟩ := prop_s_plus_c hP (hsyn i hiI) hi_cen
  exact ⟨i, hiI, x, y, hpat⟩

/-- Direct proof of the finite syndetic-cover polynomial pattern theorem via
`theorem_rational_moreira` without passing through `prop_s_plus_c` or multiplicatively central
sets. -/
theorem cor_all_syndetic_via_moreira {ι : Type*} (I : Finset ι) (S : ι → Set ℕ+)
    (hcov : (Set.univ : Set ℕ+) ⊆ ⋃ i ∈ I, S i)
    (hsyn : ∀ i ∈ I, (S i).IsSyndeticSet)
    {P : Finset (Polynomial ℤ)} (hP : IsZeroConstIntPoly P) :
    ∃ i ∈ I, ∃ x y : ℕ+, ContainsFullIntPolyPattern P (S i) x y := by
  classical
  have hF : ∀ i : ↥I, ∃ F : Finset ℕ+, ∀ n : ℕ+, ∃ f ∈ F, f * n ∈ S i.1 :=
    fun i ↦ Set.isSyndeticSet_iff.mp (hsyn i.1 i.2)
  let F : ↥I → Finset ℕ+ := fun i ↦ (hF i).choose
  have hF_cov : ∀ (i : ↥I) (n : ℕ+), ∃ f ∈ F i, f * n ∈ S i.1 :=
    fun i ↦ (hF i).choose_spec
  let c : ℕ+ → (∀ i : ↥I, ↥(F i)) :=
    fun n i ↦ ⟨(hF_cov i n).choose, (hF_cov i n).choose_spec.1⟩
  have hc_mem : ∀ (n : ℕ+) (i : ↥I), ((c n i : ↥(F i)) : ℕ+) * n ∈ S i.1 :=
    fun n i ↦ (hF_cov i n).choose_spec.2
  let F_all : Finset ℕ+ := I.attach.biUnion F
  let P' : Finset (Polynomial ℚ) :=
    (P.map intToRatPolyEmbedding ×ˢ F_all).image fun pf ↦
      Polynomial.C ((pf.2 : ℕ) : ℚ)⁻¹ * pf.1
  have hP' : IsZeroConstRatPoly P' := by
    refine isZeroConstRatPoly_iff.mpr fun q hq ↦ ?_
    rcases Finset.mem_image.mp hq with ⟨⟨p, f⟩, hpf, rfl⟩
    have hp : p ∈ P.map intToRatPolyEmbedding := (Finset.mem_product.mp hpf).1
    have hp0 : p.eval 0 = 0 :=
      isZeroConstRatPoly_iff.mp (isZeroConstRatPoly_map_intToRat_iff.mpr hP) p hp
    simp [hp0]
  obtain ⟨col, x', y, hpat⟩ := theorem_rational_moreira hP' c
  obtain ⟨i, hiI, hySi⟩ := Set.mem_iUnion₂.mp (hcov (Set.mem_univ y))
  let i₀ : ↥I := ⟨i, hiI⟩
  let f : ℕ+ := (col i₀).1
  have hf_all : f ∈ F_all :=
    Finset.mem_biUnion.mpr ⟨i₀, Finset.mem_attach I i₀, (col i₀).2⟩
  let x : ℕ+ := f * x'
  refine ⟨i, hiI, x, y, containsFullRatPolyPattern_map_intToRat_iff.mp ?_⟩
  rw [containsRatPolyStepPattern_iff] at hpat
  rcases hpat with ⟨hx'_col, hx'y_col, hpat_P'⟩
  have hx'c : c x' = col := hx'_col
  have hx'yc : c (x' * y) = col := hx'y_col
  have hxS : x ∈ S i := by
    have h1 := hc_mem x' i₀
    rwa [hx'c] at h1
  have hxyS : x * y ∈ S i := by
    have h1 := hc_mem (x' * y) i₀
    rw [hx'yc] at h1
    simpa only [x, mul_assoc] using h1
  refine containsFullRatPolyPattern_iff.mpr ⟨hxS, hySi, hxyS, fun q hq ↦ ?_⟩
  have hq' : Polynomial.C ((f : ℕ) : ℚ)⁻¹ * q ∈ P' :=
    Finset.mem_image.mpr ⟨(q, f), Finset.mem_product.mpr ⟨hq, hf_all⟩, rfl⟩
  have hx'q := hpat_P' _ hq'
  have hsub : {n : ℕ+ | c n = col} ⊆ Set.leftPreimageSet f (S i) := by
    intro n hn
    rw [Set.mem_leftPreimageSet_iff]
    have h1 := hc_mem n i₀
    have hcol_i : c n i₀ = col i₀ := congrFun hn i₀
    rwa [hcol_i] at h1
  exact mul_mem_ratPolyShiftPreimage_of_div (ratPolyShiftPreimage_mono hsub hx'q)

/-! ### Thick Binary Covers and Second Proof of Theorem 1.2 -/

private lemma all_thick_chain {k : ℕ} {R B : Set ℕ+} (hcov : R ∪ B = Set.univ)
    (hB_thick : B.IsThickSet) (hR_ps : R.IsAddPiecewiseSyndeticSet)
    (hnotB : ¬ HasMonoSumProdProg k B) :
    ∀ N : ℕ, ∃ (R_seq : Fin (N + 1) → Set ℕ+) (t : Fin N → ℕ+),
      (∀ m : Fin (N + 1), (R_seq m).IsAddPiecewiseSyndeticSet) ∧
      (∀ s : Fin N, R_seq s.succ ⊆ R_seq s.castSucc) ∧
      R_seq 0 ⊆ R ∧
      (∀ i j : Fin (N + 1), i < j → tupleSegProd t i.1 j.1 ∈ B) ∧
      (∀ m : Fin (N + 1), ∀ a ∈ R_seq m, a * tuplePrefixProd t m ∈ R) ∧
      (∀ (s : Fin N) (c : Fin (N + 1)), c.1 ≤ s.1 → ∀ a ∈ R_seq s.succ,
        ∀ l ∈ Finset.Icc 1 k,
          a ∈ Set.ratPolyShiftPreimage
            (Polynomial.C ((l : ℚ) * ((tupleSegProd t c.1 s.1 : ℕ) : ℚ) /
              ((tuplePrefixProd t c : ℕ) : ℚ)) * Polynomial.X)
            (t s) (R_seq s.castSucc)) := by
  classical
  intro N
  induction N with
  | zero =>
    refine ⟨fun _ ↦ R, Fin.elim0, fun _ ↦ hR_ps, fun s ↦ Fin.elim0 s, Set.Subset.rfl,
      fun i j hij ↦ by omega, fun m a ha ↦ ?_, fun s ↦ Fin.elim0 s⟩
    fin_cases m
    change a * tuplePrefixProd Fin.elim0 0 ∈ R
    rwa [tuplePrefixProd_zero, mul_one]
  | succ N ih =>
    obtain ⟨R_seq, t, hRps_seq, hRsub_seq, hR0_sub, htB, hmulR, hshift⟩ := ih
    let R_last : Set ℕ+ := R_seq (Fin.last N)
    let P_cur : Finset (Polynomial ℚ) :=
      ((Finset.univ : Finset (Fin (N + 1))) ×ˢ Finset.Icc 1 k).image fun cl ↦
        Polynomial.C ((cl.2 : ℚ) * ((tupleSegProd t cl.1.1 N : ℕ) : ℚ) /
          ((tuplePrefixProd t cl.1 : ℕ) : ℚ)) * Polynomial.X
    have hP_cur : IsZeroConstRatPoly P_cur := by
      refine isZeroConstRatPoly_iff.mpr fun q hq ↦ ?_
      rcases Finset.mem_image.mp hq with ⟨cl, _, rfl⟩
      simp
    let R_set : ℕ+ → Set ℕ+ :=
      fun u ↦ R_last ∩ ⋂ p ∈ P_cur, Set.ratPolyShiftPreimage p u R_last
    let T' : Set ℕ+ := {u : ℕ+ | (R_set u).IsAddPiecewiseSyndeticSet}
    obtain ⟨n, hT'_ip⟩ := exists_isIPrStar_ratPoly_vdw (hRps_seq (Fin.last N)) hP_cur
    let F : Finset ℕ+ :=
      (Finset.univ : Finset (Fin (N + 1))).image fun c ↦ tupleSegProd t c.1 N
    let T : Set ℕ+ := {u ∈ B | ∀ f ∈ F, u * f ∈ B}
    have hT_thick : T.IsThickSet := isThickSet_stabilizer hB_thick F
    have hTT'_thick : (T ∩ T').IsThickSet := isThickSet_inter_isIPrStar hT_thick hT'_ip
    have hstep : ∃ u ∈ T ∩ T', ∃ R_next : Set ℕ+,
        R_next.IsAddPiecewiseSyndeticSet ∧ R_next ⊆ R_set u ∧
        (tuplePrefixProd t (Fin.last N) * u) • R_next ⊆ R := by
      by_contra hcontra
      obtain ⟨u, huTT', _⟩ :=
        (isThickSet_iff_exists_mem_mul_subset (Γ := ℕ+) (T := T ∩ T')).mp hTT'_thick ∅
      have huT' : (R_set u).IsAddPiecewiseSyndeticSet := huTT'.2
      let m_N : ℕ+ := tuplePrefixProd t (Fin.last N)
      have hsmul_ps : ((m_N * u) • R_set u).IsAddPiecewiseSyndeticSet :=
        IsAddPiecewiseSyndeticSet.smul_pnat huT' (m_N * u)
      have hcov_smul : (m_N * u) • R_set u ⊆ R ∪ B :=
        fun z _ ↦ hcov.symm ▸ Set.mem_univ z
      have hB'_ps : (((m_N * u) • R_set u) ∩ B).IsAddPiecewiseSyndeticSet := by
        rcases IsAddPiecewiseSyndeticSet.union_or hsmul_ps hcov_smul with hR_case | hB_case
        · let R_next : Set ℕ+ := Set.leftPreimageSet (m_N * u) (((m_N * u) • R_set u) ∩ R)
          have hsub_univ : ((m_N * u) • R_set u) ∩ R ⊆ (m_N * u) • (Set.univ : Set ℕ+) :=
            fun _ hz ↦ Set.smul_set_mono (Set.subset_univ (R_set u)) hz.1
          have hR_next_ps : R_next.IsAddPiecewiseSyndeticSet :=
            IsAddPiecewiseSyndeticSet.leftPreimageSet_of_subset_smul hR_case hsub_univ
          have hR_next_sub : R_next ⊆ R_set u := by
            intro z hz
            rw [Set.mem_leftPreimageSet_iff] at hz
            rcases hz.1 with ⟨z', hz', hzz'⟩
            exact (mul_left_cancel hzz') ▸ hz'
          have hmR_next_sub : (m_N * u) • R_next ⊆ R := by
            rintro _ ⟨z, hz, rfl⟩
            exact (Set.mem_leftPreimageSet_iff.mp hz).2
          exact False.elim (hcontra ⟨u, huTT', R_next, hR_next_ps, hR_next_sub, hmR_next_sub⟩)
        · exact hB_case
      let B' : Set ℕ+ := ((m_N * u) • R_set u) ∩ B
      let M : ℕ := (m_N * u : ℕ) ^ 2 * k
      let Q_M : Finset ℚ := (Finset.Icc 1 M).image fun l : ℕ ↦ (l : ℚ)
      obtain ⟨_, hV_ip⟩ := exists_isIPrStar_ratShiftPreimage hB'_ps Q_M
      let V : Set ℕ+ :=
        {u' : ℕ+ | (B' ∩ ⋂ q ∈ Q_M, ratShiftPreimage q u' B').IsAddPiecewiseSyndeticSet}
      let U : Set ℕ+ := {u' ∈ T ∩ T' | ∀ f ∈ ({1, u} : Finset ℕ+), u' * f ∈ T ∩ T'}
      have hU_thick : U.IsThickSet := isThickSet_stabilizer hTT'_thick {1, u}
      have hUV_thick : (U ∩ V).IsThickSet := isThickSet_inter_isIPrStar hU_thick hV_ip
      obtain ⟨u', hu'UV, _⟩ :=
        (isThickSet_iff_exists_mem_mul_subset (Γ := ℕ+) (T := U ∩ V)).mp hUV_thick ∅
      have hu'U : u' ∈ U := hu'UV.1
      have hu'V : (B' ∩ ⋂ q ∈ Q_M, ratShiftPreimage q u' B').IsAddPiecewiseSyndeticSet := hu'UV.2
      let B'' : Set ℕ+ := B' ∩ ⋂ q ∈ Q_M, ratShiftPreimage q u' B'
      have hB''_sub_smul : B'' ⊆ (m_N * u) • (Set.univ : Set ℕ+) :=
        fun _ hz ↦ Set.smul_set_mono (Set.subset_univ (R_set u)) hz.1.1
      let R_next' : Set ℕ+ := Set.leftPreimageSet (m_N * u) B''
      have hR_next'_ps : R_next'.IsAddPiecewiseSyndeticSet :=
        IsAddPiecewiseSyndeticSet.leftPreimageSet_of_subset_smul hu'V hB''_sub_smul
      have hR_next'_sub : R_next' ⊆ R_set (u * u') := by
        intro a ha
        rw [Set.mem_leftPreimageSet_iff] at ha
        have ha_Rset : a ∈ R_set u := by
          rcases ha.1.1 with ⟨a', ha', haeq⟩
          exact (mul_left_cancel haeq) ▸ ha'
        refine ⟨ha_Rset.1, Set.mem_iInter₂.mpr fun p hp ↦ ?_⟩
        rcases Finset.mem_image.mp hp with ⟨⟨c, r⟩, hcr, rfl⟩
        rcases Finset.mem_Icc.mp (Finset.mem_product.mp hcr).2 with ⟨hr1, hrk⟩
        let l : ℕ := ((tupleSegProd t c.1 N : ℕ) ^ 2 * (u : ℕ) ^ 2) * r
        have hl1 : 1 ≤ l :=
          Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (tupleSegProd t c.1 N).pos) (Nat.pow_pos u.pos)) hr1
        have hseg_le : (tupleSegProd t c.1 N : ℕ) ≤ (m_N : ℕ) :=
          tupleSegProd_le_prefixProd_last t c
        have hlM : l ≤ M := by
          dsimp only [l, M]
          rw [mul_pow]
          exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hseg_le 2)) hrk
        have hlQ : (l : ℚ) ∈ Q_M :=
          Finset.mem_image.mpr ⟨l, Finset.mem_Icc.mpr ⟨hl1, hlM⟩, rfl⟩
        have hshift_B'' := Set.mem_iInter₂.mp ha.2 (l : ℚ) hlQ
        have hmem_B' : pnatAddNatMul ((m_N * u) * a) u' l ∈ B' :=
          mem_ratShiftPreimage_natCast_iff.mp hshift_B''
        rcases hmem_B'.1 with ⟨b, hb_Rset, hbeq⟩
        refine Set.mem_ratPolyShiftPreimage_iff.mpr ⟨b, hb_Rset.1, ?_⟩
        have hval : ((m_N * u : ℕ) : ℚ) * ((b : ℕ) : ℚ) =
            ((m_N * u : ℕ) : ℚ) * ((a : ℕ) : ℚ) + (l : ℚ) * ((u' : ℕ) : ℚ) := by
          have h1 := congrArg PNat.val hbeq
          simp only [PNat.mul_coe, coe_pnatAddNatMul] at h1
          exact_mod_cast h1
        have hprod_c : tuplePrefixProd t c * tupleSegProd t c.1 N = m_N :=
          tuplePrefixProd_mul_tupleSegProd t (Fin.le_last c)
        have hprod_cQ : ((tuplePrefixProd t c : ℕ) : ℚ) * ((tupleSegProd t c.1 N : ℕ) : ℚ) =
            ((m_N : ℕ) : ℚ) := by
          have h1 := congrArg PNat.val hprod_c
          rw [PNat.mul_coe] at h1
          exact_mod_cast h1
        have hpc0 : ((tuplePrefixProd t c : ℕ) : ℚ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (tuplePrefixProd t c).pos.ne'
        have hmu0 : ((m_N * u : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (m_N * u).pos.ne'
        have hl_eq : (l : ℚ) * ((u' : ℕ) : ℚ) =
            ((m_N * u : ℕ) : ℚ) *
              ((Polynomial.C ((r : ℚ) * ((tupleSegProd t c.1 N : ℕ) : ℚ) /
                ((tuplePrefixProd t c : ℕ) : ℚ)) * Polynomial.X).eval
                  ((u * u' : ℕ) : ℚ)) := by
          simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Nat.cast_mul,
            Nat.cast_pow, l]
          rw [← hprod_cQ]
          field_simp
        rw [hl_eq, ← mul_add] at hval
        exact mul_left_cancel₀ hmu0 hval
      have huu'_mem : u * u' ∈ T ∩ T' := by
        have h1 := hu'U.2 u (Finset.mem_insert_of_mem (Finset.mem_singleton_self u))
        rwa [mul_comm] at h1
      have hnot_smul_R : ¬ (((m_N * (u * u')) • R_next') ∩ R).IsAddPiecewiseSyndeticSet := by
        intro hps
        let R_fin : Set ℕ+ :=
          Set.leftPreimageSet (m_N * (u * u')) (((m_N * (u * u')) • R_next') ∩ R)
        have hsub_univ :
            (m_N * (u * u')) • R_next' ∩ R ⊆ (m_N * (u * u')) • (Set.univ : Set ℕ+) :=
          fun _ hz ↦ Set.smul_set_mono (Set.subset_univ R_next') hz.1
        have hR_fin_ps : R_fin.IsAddPiecewiseSyndeticSet :=
          IsAddPiecewiseSyndeticSet.leftPreimageSet_of_subset_smul hps hsub_univ
        have hR_fin_sub : R_fin ⊆ R_set (u * u') := by
          intro z hz
          rw [Set.mem_leftPreimageSet_iff] at hz
          rcases hz.1 with ⟨z', hz', hzz'⟩
          exact hR_next'_sub ((mul_left_cancel hzz') ▸ hz')
        have hmR_fin_sub : (m_N * (u * u')) • R_fin ⊆ R := by
          rintro _ ⟨z, hz, rfl⟩
          exact (Set.mem_leftPreimageSet_iff.mp hz).2
        exact hcontra ⟨u * u', huu'_mem, R_fin, hR_fin_ps, hR_fin_sub, hmR_fin_sub⟩
      have hsmul_eq : (m_N * (u * u')) • R_next' = u' • B'' := by
        have h1 : (m_N * u) • R_next' = B'' := by
          ext z
          constructor
          · rintro ⟨w, hw, rfl⟩
            exact Set.mem_leftPreimageSet_iff.mp hw
          · intro hz
            rcases hB''_sub_smul hz with ⟨w, -, rfl⟩
            exact ⟨w, Set.mem_leftPreimageSet_iff.mpr hz, rfl⟩
        have hmul_assoc : m_N * (u * u') = u' * (m_N * u) := by ring
        rw [hmul_assoc, mul_smul, h1]
      rw [hsmul_eq] at hnot_smul_R
      have hu'B''_ps : (u' • B'').IsAddPiecewiseSyndeticSet :=
        IsAddPiecewiseSyndeticSet.smul_pnat hu'V u'
      have hu'B''_cov : u' • B'' ⊆ R ∪ B := fun z _ ↦ hcov.symm ▸ Set.mem_univ z
      have hu'B''_B_ps : ((u' • B'') ∩ B).IsAddPiecewiseSyndeticSet := by
        rcases IsAddPiecewiseSyndeticSet.union_or hu'B''_ps hu'B''_cov with hR_case | hB_case
        · exact False.elim (hnot_smul_R hR_case)
        · exact hB_case
      have hne_B : ((u' • B'') ∩ B).Nonempty := Set.nonempty_iff_ne_empty.mpr fun hemp ↦
        Set.not_isAddPiecewiseSyndeticSet_empty (hemp ▸ hu'B''_B_ps)
      obtain ⟨z, ⟨x, hxB'', hzx⟩, hzB⟩ := hne_B
      have hzx' : u' * x = z := hzx
      have hxu'B : x * u' ∈ B := by
        rw [mul_comm, hzx']
        exact hzB
      have hxB : x ∈ B := hxB''.1.2
      have hu'B : u' ∈ B := hu'U.1.1.1
      have hkM : k ≤ M := Nat.le_mul_of_pos_left k (Nat.pow_pos (m_N * u).pos)
      refine hnotB (hasMonoSumProdProg_iff.mpr ⟨x, u', hxB, hu'B, hxu'B, fun i hi ↦ ?_⟩)
      rcases Nat.eq_zero_or_pos i with rfl | hipos
      · simpa using hxB
      · have hiQ : (i : ℚ) ∈ Q_M :=
          Finset.mem_image.mpr ⟨i, Finset.mem_Icc.mpr ⟨hipos, hi.trans hkM⟩, rfl⟩
        exact (mem_ratShiftPreimage_natCast_iff.mp (Set.mem_iInter₂.mp hxB''.2 (i : ℚ) hiQ)).2
    obtain ⟨u, huTT', R_next, hR_next_ps, hR_next_sub, hmR_next_sub⟩ := hstep
    refine ⟨Fin.snoc R_seq R_next, Fin.snoc t u, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine Fin.lastCases ?_ ?_
      · simpa using hR_next_ps
      · intro m; simpa using hRps_seq m
    · refine Fin.lastCases ?_ ?_
      · have hsub : R_next ⊆ R_last := fun a ha ↦ (hR_next_sub ha).1
        simpa [Fin.castSucc_castLT, R_last] using hsub
      · intro s
        have hsucc : (s.castSucc).succ = (s.succ).castSucc := by ext; simp
        rw [hsucc, Fin.snoc_castSucc, Fin.snoc_castSucc]
        exact hRsub_seq s
    · simpa using hR0_sub
    · intro i j hij
      induction j using Fin.lastCases with
      | last =>
        induction i using Fin.lastCases with
        | last => exact absurd hij (lt_irrefl _)
        | cast i =>
          have hiN : i.1 ≤ N := Nat.le_of_lt_succ i.isLt
          rw [Fin.castSucc_mk, Fin.val_last, tupleSegProd_snoc_last _ _ _ hiN]
          have hfF : tupleSegProd t i.1 N ∈ F :=
            Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
          have hu_mul := huTT'.1.2 (tupleSegProd t i.1 N) hfF
          rwa [mul_comm] at hu_mul
      | cast j =>
        induction i using Fin.lastCases with
        | last => exact absurd hij (not_lt_of_ge (Fin.le_last _))
        | cast i =>
          have hjN : j.1 ≤ N := Nat.le_of_lt_succ j.isLt
          rw [Fin.castSucc_mk, Fin.castSucc_mk, tupleSegProd_snoc_of_le _ _ _ _ hjN]
          exact htB i j (Fin.castSucc_lt_castSucc_iff.mp hij)
    · refine Fin.lastCases ?_ ?_
      · intro a ha
        rw [Fin.snoc_last] at ha
        rw [tuplePrefixProd_snoc_last, mul_comm]
        exact hmR_next_sub ⟨a, ha, rfl⟩
      · intro m a ha
        rw [Fin.snoc_castSucc] at ha
        rw [tuplePrefixProd_snoc_castSucc]
        exact hmulR m a ha
    · intro s
      induction s using Fin.lastCases with
      | last =>
        intro c hc a ha l hl
        have hcN : c.1 < N + 1 := Nat.lt_succ_of_le hc
        let c₀ : Fin (N + 1) := ⟨c.1, hcN⟩
        have hc_eq : c = c₀.castSucc := Fin.ext rfl
        have hp_mem :
            Polynomial.C ((l : ℚ) * ((tupleSegProd t c₀.1 N : ℕ) : ℚ) /
              ((tuplePrefixProd t c₀ : ℕ) : ℚ)) * Polynomial.X ∈ P_cur :=
          Finset.mem_image.mpr ⟨(c₀, l), Finset.mem_product.mpr ⟨Finset.mem_univ _, hl⟩, rfl⟩
        rw [Fin.succ_last, Fin.snoc_last] at ha
        rw [hc_eq, tuplePrefixProd_snoc_castSucc, Fin.snoc_last, Fin.snoc_castSucc]
        simp only [Fin.val_castSucc, Fin.val_last]
        rw [tupleSegProd_snoc_of_le t u c₀.1 N le_rfl]
        exact Set.mem_iInter₂.mp (hR_next_sub ha).2 _ hp_mem
      | cast s₀ =>
        intro c hc a ha l hl
        have hc_le : c.1 ≤ s₀.1 := hc
        have hcN : c.1 < N + 1 := Nat.lt_succ_of_lt (Nat.lt_of_le_of_lt hc_le s₀.isLt)
        let c₀ : Fin (N + 1) := ⟨c.1, hcN⟩
        have hc_eq : c = c₀.castSucc := Fin.ext rfl
        have hsucc : (s₀.castSucc).succ = (s₀.succ).castSucc := by ext; simp
        have hs₀N : s₀.1 ≤ N := Nat.le_of_lt s₀.isLt
        rw [hsucc, Fin.snoc_castSucc] at ha
        rw [hc_eq, tuplePrefixProd_snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]
        simp only [Fin.val_castSucc]
        rw [tupleSegProd_snoc_of_le t u c₀.1 s₀.1 hs₀N]
        exact hshift s₀ c₀ hc_le a ha l hl

private lemma lemma_all_thick_one_aux {R B : Set ℕ+} (hcov : R ∪ B = Set.univ)
    (hR_thick : R.IsThickSet) (hB_thick : B.IsThickSet)
    (hR_ps : R.IsAddPiecewiseSyndeticSet) :
    HasMonoSumProdProg 1 R ∨ HasMonoSumProdProg 1 B := by
  by_contra hneither
  rcases not_or.mp hneither with ⟨hnotR, hnotB⟩
  obtain ⟨R_seq, t, hRps_seq, hRsub_seq, hR0_sub, htB, hmulR, hshift⟩ :=
    all_thick_chain (k := 1) hcov hB_thick hR_ps hnotB 1
  have hR1_ne : (R_seq 1).Nonempty := Set.nonempty_iff_ne_empty.mpr fun hemp ↦
    Set.not_isAddPiecewiseSyndeticSet_empty (hemp ▸ hRps_seq 1)
  obtain ⟨a, ha1⟩ := hR1_ne
  let s₀ : Fin 1 := 0
  have ha_succ : a ∈ R_seq s₀.succ := ha1
  have hshift0 := hshift s₀ 0 (le_refl 0) a ha_succ 1 (Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩)
  have hseg00 : tupleSegProd t (0 : Fin 2).1 s₀.1 = 1 := tupleSegProd_self t 0
  have hpref0 : tuplePrefixProd t 0 = 1 := tuplePrefixProd_zero t
  rw [hseg00, hpref0] at hshift0
  simp only [PNat.val_ofNat, Nat.cast_one, one_mul, div_one, Polynomial.C_1] at hshift0
  obtain ⟨b, hb0, hbeq⟩ := Set.mem_ratPolyShiftPreimage_iff.mp hshift0
  have hb_eq : b = a + t 0 := PNat.eq <| by
    have hq : ((b : ℕ) : ℚ) = ((a : ℕ) : ℚ) + ((t 0 : ℕ) : ℚ) := by
      simpa [s₀] using hbeq
    have hnat : (b : ℕ) = (a : ℕ) + (t 0 : ℕ) := by exact_mod_cast hq
    simpa [PNat.add_coe] using hnat
  have ha0 : a ∈ R_seq 0 := hRsub_seq s₀ ha_succ
  have haR : a ∈ R := hR0_sub ha0
  have hbR : b ∈ R := hR0_sub hb0
  have ht0B : t 0 ∈ B := by
    have h01 := htB 0 1 (by decide)
    simp only [Fin.val_zero, Fin.val_one] at h01
    have hseg01 : tupleSegProd t 0 1 = t 0 := by
      have h1 := tupleSegProd_mul_last t (a := 0) (m := (0 : Fin 1)) (le_refl 0)
      simpa [tupleSegProd_self] using h1.symm
    rwa [hseg01] at h01
  have hat0R : a * t 0 ∈ R := by
    have h1 := hmulR 1 a ha1
    have hpref1 : tuplePrefixProd t 1 = t 0 := by
      have h1' := tuplePrefixProd_mul_tupleSegProd t (i := (0 : Fin 2)) (j := (1 : Fin 2))
        (by decide)
      simp only [Fin.val_zero, Fin.val_one] at h1'
      have hseg01 : tupleSegProd t 0 1 = t 0 := by
        have h2 := tupleSegProd_mul_last t (a := 0) (m := (0 : Fin 1)) (le_refl 0)
        simpa [tupleSegProd_self] using h2.symm
      rw [tuplePrefixProd_zero, one_mul, hseg01] at h1'
      exact h1'.symm
    rwa [hpref1] at h1
  let F : Finset ℕ+ := {a, b, t 0, a * t 0 ^ 2}
  obtain ⟨s, hsR, hsF⟩ := (isThickSet_iff_exists_mem_mul_subset (Γ := ℕ+) (T := R)).mp hR_thick F
  have hasR : a * s ∈ R := by
    rw [mul_comm]
    exact hsF a (Finset.mem_insert_self a _)
  have hbsR : b * s ∈ R := by
    rw [mul_comm]
    exact hsF b (Finset.mem_insert_of_mem (Finset.mem_insert_self b _))
  have ht0sR : t 0 * s ∈ R := by
    rw [mul_comm]
    exact hsF (t 0) (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_insert_self (t 0) _)))
  have hat02sR : (a * t 0 ^ 2) * s ∈ R := by
    rw [mul_comm]
    exact hsF (a * t 0 ^ 2) (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))))
  have hasB : a + s ∈ B := by
    refine (hcov.symm ▸ Set.mem_univ (a + s)).resolve_left ?_
    intro hasR'
    refine hnotR (hasMonoSumProdProg_iff.mpr ⟨a, s, haR, hsR, hasR, fun i hi ↦ ?_⟩)
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hi with rfl | rfl
    · simpa using haR
    · simpa using hasR'
  have hast0B : (a + s) + t 0 ∈ B := by
    have hbsB : b + s ∈ B := by
      refine (hcov.symm ▸ Set.mem_univ (b + s)).resolve_left ?_
      intro hbsR'
      refine hnotR (hasMonoSumProdProg_iff.mpr ⟨b, s, hbR, hsR, hbsR, fun i hi ↦ ?_⟩)
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hi with rfl | rfl
      · simpa using hbR
      · simpa using hbsR'
    have heq : (a + s) + t 0 = b + s := by
      rw [hb_eq]
      exact add_right_comm a s (t 0)
    rwa [heq]
  have hast0mulB : (a + s) * t 0 ∈ B := by
    have hmul_notR : a * t 0 + t 0 * s ∈ B := by
      refine (hcov.symm ▸ Set.mem_univ (a * t 0 + t 0 * s)).resolve_left ?_
      intro hsumR
      have hprodR : (a * t 0) * (t 0 * s) ∈ R := by
        have heq : (a * t 0) * (t 0 * s) = (a * t 0 ^ 2) * s := by ring
        rwa [heq]
      refine hnotR (hasMonoSumProdProg_iff.mpr ⟨a * t 0, t 0 * s, hat0R, ht0sR, hprodR,
        fun i hi ↦ ?_⟩)
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hi with rfl | rfl
      · simpa using hat0R
      · simpa using hsumR
    have heq : (a + s) * t 0 = a * t 0 + t 0 * s := by
      apply PNat.eq
      simp only [PNat.mul_coe, PNat.add_coe]
      ring
    rwa [heq]
  refine hnotB (hasMonoSumProdProg_iff.mpr ⟨a + s, t 0, hasB, ht0B, hast0mulB, fun i hi ↦ ?_⟩)
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hi with rfl | rfl
  · simpa using hasB
  · simpa using hast0B

/-- Binary thick-cover sum-product configuration for `k = 1`: if `R ∪ B = Set.univ` and both
`R` and `B` are multiplicatively thick, then `{x, y, x * y, x + y}` is monochromatic in `R` or
`B`, proved directly via the multiplicative inductive chain construction. -/
theorem lemma_all_thick_one {R B : Set ℕ+} (hcov : R ∪ B = Set.univ)
    (hR_thick : R.IsThickSet) (hB_thick : B.IsThickSet) :
    HasMonoSumProdProg 1 R ∨ HasMonoSumProdProg 1 B := by
  have huniv_cov : (Set.univ : Set ℕ+) ⊆ R ∪ B := hcov.symm.subset
  rcases IsAddPiecewiseSyndeticSet.union_or (Set.isAddPiecewiseSyndeticSet_univ (S := ℕ+))
      huniv_cov with hR_ps | hB_ps
  · rw [Set.univ_inter] at hR_ps
    exact lemma_all_thick_one_aux hcov hR_thick hB_thick hR_ps
  · rw [Set.univ_inter] at hB_ps
    exact (lemma_all_thick_one_aux (Set.union_comm R B ▸ hcov) hB_thick hR_thick hB_ps).symm

/-- Binary thick-cover sum-product configuration for arbitrary `k : ℕ`: if `R ∪ B = Set.univ` and
both `R` and `B` are multiplicatively thick, then `HasMonoSumProdProg k R ∨ HasMonoSumProdProg k B`.
For `k ≤ 1` this follows directly from `lemma_all_thick_one`; for `k ≥ 2` it routes through
`theorem_t1_first_proof` in view of the transfer obstruction `not_all_thick_transfer_step`. -/
theorem lemma_all_thick (k : ℕ) {R B : Set ℕ+} (hcov : R ∪ B = Set.univ)
    (hR_thick : R.IsThickSet) (hB_thick : B.IsThickSet) :
    HasMonoSumProdProg k R ∨ HasMonoSumProdProg k B := by
  match k with
  | 0 =>
    rcases lemma_all_thick_one hcov hR_thick hB_thick with hR | hB
    · exact Or.inl (hR.mono (Nat.zero_le 1) Set.Subset.rfl)
    · exact Or.inr (hB.mono (Nat.zero_le 1) Set.Subset.rfl)
  | 1 => exact lemma_all_thick_one hcov hR_thick hB_thick
  | k + 2 => exact theorem_t1_first_proof hcov (k + 2)

/-- Multiplicative-structure proof of the monochromatic sum-product progression theorem: for every
binary cover `R ∪ B = Set.univ` of `ℕ+` and every `k : ℕ`, either `R` or `B` contains a
monochromatic configuration `{x, y, x * y, x + i * y : i ≤ k}`. -/
theorem theorem_t1_second_proof {R B : Set ℕ+} (hcov : R ∪ B = Set.univ) (k : ℕ) :
    HasMonoSumProdProg k R ∨ HasMonoSumProdProg k B := by
  rcases two_cover_thick_or_syndetic_dichotomy hcov with
    ⟨hRt, hBt⟩ | ⟨hRs, hBs⟩ | ⟨hRt, hRs⟩ | ⟨hBt, hBs⟩
  · exact lemma_all_thick k hcov hRt hBt
  · classical
    let S : Bool → Set ℕ+ := fun b ↦ if b then R else B
    have hcov' : (Set.univ : Set ℕ+) ⊆ ⋃ b ∈ (Finset.univ : Finset Bool), S b := by
      intro n _
      rcases hcov.symm ▸ Set.mem_univ n with hnR | hnB
      · exact Set.mem_iUnion₂.mpr ⟨true, Finset.mem_univ _, hnR⟩
      · exact Set.mem_iUnion₂.mpr ⟨false, Finset.mem_univ _, hnB⟩
    have hsyn' : ∀ b ∈ (Finset.univ : Finset Bool), (S b).IsSyndeticSet := by
      intro b _
      cases b <;> assumption
    obtain ⟨b, -, x, y, hpat⟩ :=
      cor_all_syndetic (Finset.univ : Finset Bool) S hcov' hsyn'
        (isZeroConstIntPoly_linearIntPolyFinset k)
    cases b
    · exact Or.inr ((exists_containsFullIntPolyPattern_linear_iff k B).mp ⟨x, y, hpat⟩)
    · exact Or.inl ((exists_containsFullIntPolyPattern_linear_iff k R).mp ⟨x, y, hpat⟩)
  · obtain ⟨x, y, hpat⟩ :=
      prop_s_plus_c (isZeroConstIntPoly_linearIntPolyFinset k) hRs hRt.isCentralSet
    exact Or.inl ((exists_containsFullIntPolyPattern_linear_iff k R).mp ⟨x, y, hpat⟩)
  · obtain ⟨x, y, hpat⟩ :=
      prop_s_plus_c (isZeroConstIntPoly_linearIntPolyFinset k) hBs hBt.isCentralSet
    exact Or.inr ((exists_containsFullIntPolyPattern_linear_iff k B).mp ⟨x, y, hpat⟩)

/-- Boolean two-coloring formulation of the multiplicative-structure sum-product theorem. -/
theorem theorem_t1_second_proof_bool (c : ℕ+ → Bool) (k : ℕ) :
    HasMonoSumProdProg k {n : ℕ+ | c n = true} ∨
      HasMonoSumProdProg k {n : ℕ+ | c n = false} := by
  have hcov : {n : ℕ+ | c n = true} ∪ {n : ℕ+ | c n = false} = Set.univ := by
    ext n
    cases c n <;> simp
  exact theorem_t1_second_proof hcov k

/-- `Fin 2` coloring formulation of the multiplicative-structure sum-product theorem. -/
theorem theorem_t1_second_proof_fin2 (c : ℕ+ → Fin 2) (k : ℕ) :
    ∃ col : Fin 2, HasMonoSumProdProg k {n : ℕ+ | c n = col} := by
  have hcov : {n : ℕ+ | c n = 0} ∪ {n : ℕ+ | c n = 1} = Set.univ := by
    ext n
    have h01 : c n = 0 ∨ c n = 1 := by omega
    rcases h01 with h | h <;> simp [h]
  rcases theorem_t1_second_proof hcov k with h0 | h1
  · exact ⟨0, h0⟩
  · exact ⟨1, h1⟩

end Papers.arxiv_2512_09598
