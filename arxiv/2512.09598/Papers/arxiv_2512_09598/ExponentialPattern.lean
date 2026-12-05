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

import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exponential-Multiplicative Progressions in Two-Colorings of `ℕ+`

This module proves the exponential-multiplicative Ramsey theorem for two-colorings of the positive
integers `ℕ+` under standard Lean axioms:

1. **Logarithmic reduction**: Reduction of monochromatic `{x, y, x ^ y, x * y ^ i : i ≤ k}`
   patterns to base-2 additive-exponential patterns `{x, y, x * 2 ^ y, x + i * y : i ≤ k}`.
2. **`IP*` exponential step-size theorem**: For every finite coloring of `ℕ+` and every finite set
   `Q : Finset ℚ`, the set of step sizes `y` admitting a monochromatic rational pattern
   `{x, x * 2 ^ y, x + q * y : q ∈ Q}` is additively `IP*`.
3. **Syndetic exponential-pattern theorem**: Every multiplicatively syndetic subset `S ⊆ ℕ+`
   contains `{x, y, x * 2 ^ y, x + q * y : q ∈ Q}` for every finite `Q : Finset ℚ`.
4. **Two-coloring theorem**: Every two-coloring of `ℕ+` contains a monochromatic configuration
   `{x, y, x * 2 ^ y, x + i * y : i ≤ k}` and hence a monochromatic configuration
   `{x, y, x ^ y, x * y ^ i : i ≤ k}`.
-/

public section

namespace Papers.arxiv_2512_09598

open scoped Pointwise

/-! ### Monotonicity and Logarithmic Reduction -/

/-- Monotonicity of `HasMonoTwoPowProg` in the set `S` and anti-monotonicity in `k`. -/
theorem HasMonoTwoPowProg.mono {k₁ k₂ : ℕ} {S T : Set ℕ+} (hk : k₁ ≤ k₂) (hST : S ⊆ T)
    (h : HasMonoTwoPowProg k₂ S) : HasMonoTwoPowProg k₁ T := by
  rw [hasMonoTwoPowProg_iff] at h ⊢
  obtain ⟨x, y, hx, hy, hexp, hprog⟩ := h
  exact ⟨x, y, hST hx, hST hy, hST hexp, fun i hi ↦ hST (hprog i (hi.trans hk))⟩

/-- Monotonicity of `HasMonoExpProdProg` in the set `S` and anti-monotonicity in `k`. -/
theorem HasMonoExpProdProg.mono {k₁ k₂ : ℕ} {S T : Set ℕ+} (hk : k₁ ≤ k₂) (hST : S ⊆ T)
    (h : HasMonoExpProdProg k₂ S) : HasMonoExpProdProg k₁ T := by
  rw [hasMonoExpProdProg_iff] at h ⊢
  obtain ⟨x, y, hx, hy, hexp, hprog⟩ := h
  exact ⟨x, y, hST hx, hST hy, hST hexp, fun i hi ↦ hST (hprog i (hi.trans hk))⟩

/-- Single-coloring logarithmic reduction: pulling back a coloring `c` along `n ↦ 2 ^ n` turns
a monochromatic `{x, y, x * 2 ^ y, x + i * y : i ≤ k}` progression into a monochromatic
`{x, y, x ^ y, x * y ^ i : i ≤ k}` progression. -/
theorem hasMonoExpProdProg_of_twoPow_log {k : ℕ} {κ : Type*} {c : ℕ+ → κ} {col : κ}
    (h : HasMonoTwoPowProg k {n : ℕ+ | c ((2 : ℕ+) ^ (n : ℕ)) = col}) :
    HasMonoExpProdProg k {n : ℕ+ | c n = col} := by
  rw [hasMonoTwoPowProg_iff] at h
  rw [hasMonoExpProdProg_iff]
  obtain ⟨x', y', hx', hy', hexp, hprog⟩ := h
  refine ⟨(2 : ℕ+) ^ (x' : ℕ), (2 : ℕ+) ^ (y' : ℕ), hx', hy', ?_, fun i hi ↦ ?_⟩
  · rw [Set.mem_ofPred_eq, two_pow_pnat_pow]
    exact hexp
  · rw [Set.mem_ofPred_eq, ← two_pow_pnatAddNatMul]
    exact hprog i hi

/-- Logarithmic reduction for colorings of `ℕ+`: if every `κ`-coloring admits a monochromatic
`{x, y, x * 2 ^ y, x + i * y : i ≤ k}` progression, then every `κ`-coloring admits a
monochromatic `{x, y, x ^ y, x * y ^ i : i ≤ k}` progression. -/
theorem lemma_log_reduction (k : ℕ) (κ : Type*)
    (h : ∀ c' : ℕ+ → κ, ∃ col : κ, HasMonoTwoPowProg k {n : ℕ+ | c' n = col}) :
    ∀ c : ℕ+ → κ, ∃ col : κ, HasMonoExpProdProg k {n : ℕ+ | c n = col} := by
  intro c
  obtain ⟨col, hcol⟩ := h fun n ↦ c ((2 : ℕ+) ^ (n : ℕ))
  exact ⟨col, hasMonoExpProdProg_of_twoPow_log hcol⟩

/-! ### `IP*` and Syndetic Exponential-Pattern Theorems -/

private def mkPNat (n : ℕ) (hn : 0 < n) : ℕ+ := ⟨n, hn⟩

private lemma coe_mkPNat (n : ℕ) (hn : 0 < n) : ((mkPNat n hn : ℕ+) : ℕ) = n := rfl

private def tuplePrefixSum {k : ℕ} (y : Fin k → ℕ+) (i : Fin (k + 1)) : ℕ :=
  ∑ s : Fin k, if s.1 < i.1 then (y s : ℕ) else 0

private lemma tuplePrefixSum_zero {k : ℕ} (y : Fin k → ℕ+) :
    tuplePrefixSum y 0 = 0 := by
  simp [tuplePrefixSum]

private lemma tuplePrefixSum_snoc_castSucc {k : ℕ} (y : Fin k → ℕ+) (yNew : ℕ+)
    (i : Fin (k + 1)) :
    tuplePrefixSum (Fin.snoc y yNew) i.castSucc = tuplePrefixSum y i := by
  rw [tuplePrefixSum, Fin.sum_univ_castSucc, tuplePrefixSum]
  have hlast : ¬ (Fin.last k).1 < i.castSucc.1 := by
    have hi : i.1 ≤ k := Nat.le_of_lt_succ i.2
    simp [hi]
  simp only [hlast, ↓reduceIte, add_zero]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Fin.snoc_castSucc]
  rfl

private lemma tuplePrefixSum_snoc_last {k : ℕ} (y : Fin k → ℕ+) (yNew : ℕ+) :
    tuplePrefixSum (Fin.snoc y yNew) (Fin.last (k + 1)) =
      tuplePrefixSum y (Fin.last k) + (yNew : ℕ) := by
  rw [tuplePrefixSum, Fin.sum_univ_castSucc, tuplePrefixSum]
  have hlast : (Fin.last k).1 < (Fin.last (k + 1)).1 := by simp
  simp only [hlast, ↓reduceIte, Fin.snoc_last]
  congr 1
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Fin.snoc_castSucc]
  simp [Nat.lt_succ_of_lt s.2, s.2]

private lemma tuplePrefixSum_add_interval {k : ℕ} (y : Fin k → ℕ+) {i j : Fin (k + 1)}
    (hij : i ≤ j) :
    tuplePrefixSum y i +
      ∑ s ∈ (Finset.univ : Finset (Fin k)).filter (fun s ↦ i.1 ≤ s.1 ∧ s.1 < j.1), (y s : ℕ) =
      tuplePrefixSum y j := by
  rw [Finset.sum_filter, tuplePrefixSum, tuplePrefixSum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hij' : i.1 ≤ j.1 := hij
  split_ifs <;> omega

private lemma exp_ipStar_chain (Q : Finset ℚ) {κ : Type*} [Finite κ] (c : ℕ+ → κ)
    (w : Stream' ℕ+) (col₀ : κ)
    (hcol₀ : ({n : ℕ+ | c n = col₀}).IsAddPiecewiseSyndeticSet) :
    ∀ k : ℕ, ∃ (D : Fin (k + 1) → Set ℕ+) (y : Fin k → ℕ+) (H : Fin k → Finset ℕ)
      (col : Fin (k + 1) → κ) (bound : ℕ),
      (∀ i : Fin (k + 1), (D i).IsAddPiecewiseSyndeticSet) ∧
      (∀ s : Fin k, D s.succ ⊆ D s.castSucc) ∧
      (∀ s : Fin k, (H s).Nonempty) ∧
      (∀ s : Fin k, ∀ t ∈ H s, t < bound) ∧
      (∀ s : Fin k, ∑ t ∈ H s, (w.get t : ℕ) = (y s : ℕ)) ∧
      Pairwise (fun s₁ s₂ : Fin k ↦ Disjoint (H s₁) (H s₂)) ∧
      (∀ i : Fin (k + 1),
        ((2 : ℕ+) ^ tuplePrefixSum y i) • D i ⊆ {n : ℕ+ | c n = col i}) ∧
      (∀ (s : Fin k) (i : Fin (k + 1)), i.1 ≤ s.1 → ∀ q ∈ Q,
        D s.succ ⊆
          ratShiftPreimage (q / ((((2 : ℕ+) ^ tuplePrefixSum y i : ℕ+) : ℕ) : ℚ)) (y s)
            (D s.castSucc)) := by
  classical
  intro k
  induction k with
  | zero =>
    refine ⟨fun _ ↦ {n : ℕ+ | c n = col₀}, Fin.elim0, Fin.elim0, fun _ ↦ col₀, 0,
      fun _ ↦ hcol₀, fun s ↦ Fin.elim0 s, fun s ↦ Fin.elim0 s, fun s ↦ Fin.elim0 s,
      fun s ↦ Fin.elim0 s, fun s₁ ↦ Fin.elim0 s₁, ?_, fun s ↦ Fin.elim0 s⟩
    intro i
    fin_cases i
    change ((2 : ℕ+) ^ tuplePrefixSum Fin.elim0 0) • {n : ℕ+ | c n = col₀} ⊆
      {n : ℕ+ | c n = col₀}
    rw [tuplePrefixSum_zero, pow_zero, one_smul]
  | succ k ih =>
    obtain ⟨D, y, H, col, bound, hDps, hDsub, hHne, hHlt, hHsum, hHdisj, hmono, hshift⟩ := ih
    let D_last : Set ℕ+ := D (Fin.last k)
    let Q_k : Finset ℚ := (Q ×ˢ (Finset.univ : Finset (Fin (k + 1)))).image fun p ↦
      p.1 / ((((2 : ℕ+) ^ tuplePrefixSum y p.2 : ℕ+) : ℕ) : ℚ)
    obtain ⟨n, hn⟩ := exists_isIPrStar_ratShiftPreimage (hDps (Fin.last k)) Q_k
    let u : Fin (n : ℕ) → ℕ+ := fun j ↦ w.get (bound + j.1)
    obtain ⟨yNew, hyNew_ps, hyNew_fs⟩ :=
      hn (B := {s : ℕ+ | Hindman.FSFin u s}) ⟨u, fun _ hs ↦ hs⟩
    rw [Set.mem_ofPred_eq, Hindman.fsFin_pnat_iff_exists_finsetSum] at hyNew_fs
    obtain ⟨J, hJne, hJsum⟩ := hyNew_fs
    let emb : Fin (n : ℕ) ↪ ℕ :=
      ⟨fun j ↦ bound + j.1, fun j₁ j₂ hj ↦ Fin.ext (by dsimp at hj; omega)⟩
    let HNew : Finset ℕ := J.map emb
    have hHNew_ne : HNew.Nonempty := hJne.map
    have hHNew_bounds : ∀ t ∈ HNew, bound ≤ t ∧ t < bound + (n : ℕ) := by
      intro t ht
      rcases Finset.mem_map.mp ht with ⟨j, _, rfl⟩
      exact ⟨Nat.le_add_right bound j.1, Nat.add_lt_add_left j.2 bound⟩
    have hHNew_sum : ∑ t ∈ HNew, (w.get t : ℕ) = (yNew : ℕ) := by
      rw [Finset.sum_map]
      exact hJsum
    let D' : Set ℕ+ := D_last ∩ ⋂ r ∈ Q_k, ratShiftPreimage r yNew D_last
    have hD'_ps : D'.IsAddPiecewiseSyndeticSet := hyNew_ps
    let m : ℕ+ := (2 : ℕ+) ^ (tuplePrefixSum y (Fin.last k) + (yNew : ℕ))
    have hmD' : (m • D').IsAddPiecewiseSyndeticSet := IsAddPiecewiseSyndeticSet.smul_pnat hD'_ps m
    obtain ⟨colNew, hE_ps⟩ := IsAddPiecewiseSyndeticSet.exists_color_subset hmD' c
    let E : Set ℕ+ := {z ∈ m • D' | c z = colNew}
    have hE_sub : E ⊆ m • (Set.univ : Set ℕ+) :=
      fun z hz ↦ Set.smul_set_mono (Set.subset_univ D') hz.1
    let DNew : Set ℕ+ := Set.leftPreimageSet m E
    have hDNew_ps : DNew.IsAddPiecewiseSyndeticSet :=
      IsAddPiecewiseSyndeticSet.leftPreimageSet_of_subset_smul hE_ps hE_sub
    have hDNew_sub_D' : DNew ⊆ D' := by
      intro z hz
      rw [Set.mem_leftPreimageSet_iff] at hz
      rcases hz.1 with ⟨z', hz', hzz'⟩
      exact (mul_left_cancel hzz') ▸ hz'
    have hmDNew_sub : m • DNew ⊆ {z : ℕ+ | c z = colNew} := by
      rintro _ ⟨z, hz, rfl⟩
      exact (Set.mem_leftPreimageSet_iff.mp hz).2
    refine ⟨Fin.snoc D DNew, Fin.snoc y yNew, Fin.snoc H HNew, Fin.snoc col colNew,
      bound + (n : ℕ), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine Fin.lastCases ?_ ?_
      · simpa using hDNew_ps
      · intro i
        simpa using hDps i
    · refine Fin.lastCases ?_ ?_
      · have hsub : DNew ⊆ D_last := fun z hz ↦ (hDNew_sub_D' hz).1
        simpa [Fin.castSucc_castLT, D_last] using hsub
      · intro s
        have hsucc : (s.castSucc).succ = (s.succ).castSucc := by ext; simp
        rw [hsucc, Fin.snoc_castSucc, Fin.snoc_castSucc]
        exact hDsub s
    · refine Fin.lastCases ?_ ?_
      · simpa using hHNew_ne
      · intro s; simpa using hHne s
    · refine Fin.lastCases ?_ ?_
      · intro t ht
        rw [Fin.snoc_last] at ht
        exact (hHNew_bounds t ht).2
      · intro s t ht
        rw [Fin.snoc_castSucc] at ht
        exact Nat.lt_of_lt_of_le (hHlt s t ht) (Nat.le_add_right bound (n : ℕ))
    · refine Fin.lastCases ?_ ?_
      · simpa using hHNew_sum
      · intro s; simpa using hHsum s
    · intro s₁ s₂ hne
      induction s₁ using Fin.lastCases with
      | last =>
        induction s₂ using Fin.lastCases with
        | last => exact absurd rfl hne
        | cast s₂ =>
          rw [Fin.snoc_last, Fin.snoc_castSucc, Finset.disjoint_left]
          intro t ht₁ ht₂
          have h1 := (hHNew_bounds t ht₁).1
          have h2 := hHlt s₂ t ht₂
          omega
      | cast s₁ =>
        induction s₂ using Fin.lastCases with
        | last =>
          rw [Fin.snoc_castSucc, Fin.snoc_last, Finset.disjoint_left]
          intro t ht₁ ht₂
          have h1 := hHlt s₁ t ht₁
          have h2 := (hHNew_bounds t ht₂).1
          omega
        | cast s₂ =>
          rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
          exact hHdisj fun h ↦ hne (congrArg Fin.castSucc h)
    · refine Fin.lastCases ?_ ?_
      · rw [Fin.snoc_last, Fin.snoc_last, tuplePrefixSum_snoc_last]
        exact hmDNew_sub
      · intro i
        rw [Fin.snoc_castSucc, Fin.snoc_castSucc, tuplePrefixSum_snoc_castSucc]
        exact hmono i
    · intro s
      induction s using Fin.lastCases with
      | last =>
        intro i hi q hq
        have hik : i.1 < k + 1 := Nat.lt_succ_of_le hi
        let i₀ : Fin (k + 1) := ⟨i.1, hik⟩
        have hi_eq : i = i₀.castSucc := Fin.ext rfl
        have hq_mem : q / ((((2 : ℕ+) ^ tuplePrefixSum y i₀ : ℕ+) : ℕ) : ℚ) ∈ Q_k :=
          Finset.mem_image.mpr ⟨(q, i₀), Finset.mem_product.mpr ⟨hq, Finset.mem_univ _⟩, rfl⟩
        rw [hi_eq, tuplePrefixSum_snoc_castSucc, Fin.succ_last, Fin.snoc_last, Fin.snoc_last,
          Fin.snoc_castSucc]
        intro z hz
        exact (Set.mem_iInter₂.mp (hDNew_sub_D' hz).2) _ hq_mem
      | cast s₀ =>
        intro i hi q hq
        have hi_le : i.1 ≤ s₀.1 := hi
        have hik : i.1 < k + 1 := Nat.lt_succ_of_lt (Nat.lt_of_le_of_lt hi_le s₀.isLt)
        let i₀ : Fin (k + 1) := ⟨i.1, hik⟩
        have hi_eq : i = i₀.castSucc := Fin.ext rfl
        have hsucc : (s₀.castSucc).succ = (s₀.succ).castSucc := by ext; simp
        rw [hi_eq, tuplePrefixSum_snoc_castSucc, hsucc, Fin.snoc_castSucc, Fin.snoc_castSucc,
          Fin.snoc_castSucc]
        exact hshift s₀ i₀ hi_le q hq

/-- Exponential Moreira `IP*` theorem: for every finite `Q : Finset ℚ` and finite coloring
`c : ℕ+ → κ`, the set of step sizes `y` for which some color class contains
`{x, x * 2 ^ y, x + q * y : q ∈ Q}` is additively `IP*`. -/
theorem prop_exp_IPStar (Q : Finset ℚ) {κ : Type*} [Finite κ] (c : ℕ+ → κ) :
    ({y : ℕ+ | ∃ (col : κ) (x : ℕ+),
      ContainsRatExpStepPattern Q {n : ℕ+ | c n = col} x y}).IsIPStar := by
  classical
  cases nonempty_fintype κ
  obtain ⟨col₀, hcol₀⟩ := exists_color_isAddPiecewiseSyndeticSet c
  rw [Set.isIPStar_iff]
  intro I hI
  obtain ⟨w, hw⟩ := Set.isIPSet_iff.mp hI
  let r : ℕ := Fintype.card κ
  obtain ⟨D, y, H, col, _, hDps, hDsub, hHne, _, hHsum, hHdisj, hmono, hshift⟩ :=
    exp_ipStar_chain Q c w col₀ hcol₀ r
  have hcard : Fintype.card κ < Fintype.card (Fin (r + 1)) := by simp [r]
  obtain ⟨a, b, hab, hcol_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt col hcard
  have hlt_or_gt : a < b ∨ b < a := lt_or_gt_of_ne hab
  suffices hpair : ∀ {i j : Fin (r + 1)}, i < j → col i = col j →
      ∃ yFin ∈ I, ∃ x : ℕ+, ContainsRatExpStepPattern Q {n : ℕ+ | c n = col i} x yFin by
    rcases hlt_or_gt with h | h
    · obtain ⟨yFin, hyI, x, hx⟩ := hpair h hcol_eq
      exact ⟨yFin, ⟨col a, x, hx⟩, hyI⟩
    · obtain ⟨yFin, hyI, x, hx⟩ := hpair h hcol_eq.symm
      exact ⟨yFin, ⟨col b, x, hx⟩, hyI⟩
  intro i j hij hcol_ij
  let S : Finset (Fin r) :=
    (Finset.univ : Finset (Fin r)).filter fun s ↦ i.1 ≤ s.1 ∧ s.1 < j.1
  have hSne : S.Nonempty := by
    have hij' : i.1 < j.1 := hij
    have hjr : j.1 ≤ r := Nat.le_of_lt_succ j.2
    exact ⟨⟨i.1, Nat.lt_of_lt_of_le hij' hjr⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, hij'⟩⟩
  let yFin : ℕ+ := ⟨∑ s ∈ S, (y s : ℕ), Finset.sum_pos (fun s _ ↦ (y s).2) hSne⟩
  have hyFin_I : yFin ∈ I := by
    let K : Finset ℕ := S.biUnion H
    have hKne : K.Nonempty := by
      obtain ⟨s₀, hs₀⟩ := hSne
      obtain ⟨t₀, ht₀⟩ := hHne s₀
      exact ⟨t₀, Finset.mem_biUnion.mpr ⟨s₀, hs₀, ht₀⟩⟩
    have hKsum : ∑ t ∈ K, (w.get t : ℕ) = (yFin : ℕ) := by
      have hdisjS : (S : Set (Fin r)).PairwiseDisjoint H := fun s₁ _ s₂ _ hne ↦ hHdisj hne
      rw [Finset.sum_biUnion hdisjS]
      exact Finset.sum_congr rfl fun s _ ↦ hHsum s
    exact hw yFin (Hindman.fs_pnat_iff_exists_finsetSum.mpr ⟨K, hKne, hKsum⟩)
  have hDsub_le : ∀ {u v : Fin (r + 1)}, u ≤ v → D v ⊆ D u := by
    intro u v huv
    have hnat : ∀ m : ℕ, ∀ hm : m < r + 1, u.1 ≤ m → D ⟨m, hm⟩ ⊆ D u := by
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
          have h1 : D sm.succ ⊆ D sm.castSucc := hDsub sm
          have h2 : D sm.castSucc ⊆ D u := ihm sm.castSucc.isLt (Nat.lt_succ_iff.mp h_lt)
          exact h1.trans h2
    exact hnat v.1 v.2 huv
  have hDj_ne : (D j).Nonempty := Set.nonempty_iff_ne_empty.mpr fun hemp ↦
    Set.not_isAddPiecewiseSyndeticSet_empty (hemp ▸ hDps j)
  obtain ⟨x', hx'⟩ := hDj_ne
  let m_i : ℕ+ := (2 : ℕ+) ^ tuplePrefixSum y i
  let x : ℕ+ := m_i * x'
  refine ⟨yFin, hyFin_I, x, ?_⟩
  rw [containsRatExpStepPattern_iff]
  refine ⟨?_, ?_, fun q hq ↦ ?_⟩
  · have hx'_Di : x' ∈ D i := hDsub_le hij.le hx'
    exact hmono i ⟨x', hx'_Di, rfl⟩
  · have hsum_pref : tuplePrefixSum y i + (yFin : ℕ) = tuplePrefixSum y j :=
      tuplePrefixSum_add_interval y hij.le
    have hpow_eq : x * (2 : ℕ+) ^ (yFin : ℕ) = ((2 : ℕ+) ^ tuplePrefixSum y j) * x' := by
      dsimp only [x, m_i]
      rw [mul_right_comm, ← pow_add, hsum_pref]
    rw [hpow_eq, hcol_ij]
    exact hmono j ⟨x', hx', rfl⟩
  · let q₀ : ℚ := q / ((m_i : ℕ) : ℚ)
    have hstep_chain : ∀ (m : ℕ) (hm : m ≤ r) (hlt : i.1 < m),
        ∀ a ∈ D ⟨m, Nat.lt_succ_of_le hm⟩,
          a ∈ ratShiftPreimage q₀
            ⟨∑ s ∈ (Finset.univ : Finset (Fin r)).filter (fun s ↦ i.1 ≤ s.1 ∧ s.1 < m),
                (y s : ℕ),
              Finset.sum_pos (fun s _ ↦ (y s).2)
                ⟨⟨i.1, Nat.lt_of_lt_of_le hlt hm⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, hlt⟩⟩⟩
            (D i) := by
      intro m
      induction m with
      | zero => intro _ hlt; omega
      | succ m ihm =>
        intro hm hlt a ha
        let sm : Fin r := ⟨m, hm⟩
        have hstep_m : a ∈ ratShiftPreimage q₀ (y sm) (D sm.castSucc) := by
          have ha' : a ∈ D sm.succ := ha
          exact hshift sm i (Nat.lt_succ_iff.mp hlt) q hq ha'
        rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hlt) with hi_eq | hi_lt
        · have hfilter : (Finset.univ : Finset (Fin r)).filter (fun s ↦ i.1 ≤ s.1 ∧ s.1 < m + 1) =
              {sm} := by
            ext s
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
              Fin.ext_iff, sm]
            omega
          have hsum_sm :
              (⟨∑ s ∈ (Finset.univ : Finset (Fin r)).filter (fun s ↦ i.1 ≤ s.1 ∧ s.1 < m + 1),
                (y s : ℕ),
                Finset.sum_pos (fun s _ ↦ (y s).2)
                  ⟨⟨i.1, Nat.lt_of_lt_of_le hlt hm⟩,
                    Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, hlt⟩⟩⟩ :
                ℕ+) = y sm := PNat.eq <| by
            change ∑ s ∈ (Finset.univ : Finset (Fin r)).filter (fun s ↦ i.1 ≤ s.1 ∧ s.1 < m + 1),
              (y s : ℕ) = (y sm : ℕ)
            rw [hfilter, Finset.sum_singleton]
          have hcast_eq : sm.castSucc = i := Fin.ext hi_eq.symm
          rw [hsum_sm, ← hcast_eq]
          exact hstep_m
        · let S_m : Finset (Fin r) :=
            (Finset.univ : Finset (Fin r)).filter (fun s ↦ i.1 ≤ s.1 ∧ s.1 < m)
          have hSm_ne : S_m.Nonempty :=
            ⟨⟨i.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, hi_lt⟩⟩
          let d_m : ℕ+ := ⟨∑ s ∈ S_m, (y s : ℕ), Finset.sum_pos (fun s _ ↦ (y s).2) hSm_ne⟩
          let S_m1 : Finset (Fin r) :=
            (Finset.univ : Finset (Fin r)).filter (fun s ↦ i.1 ≤ s.1 ∧ s.1 < m + 1)
          have hSm1_eq : S_m1 = insert sm S_m := by
            ext s
            simp only [S_m1, S_m, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Fin.ext_iff, sm]
            omega
          have hsm_notMem : sm ∉ S_m := by
            simp [S_m, sm]
          have hdm1_eq :
              (∑ s ∈ S_m1, (y s : ℕ)) = (y sm : ℕ) + ∑ s ∈ S_m, (y s : ℕ) := by
            rw [hSm1_eq, Finset.sum_insert hsm_notMem]
          have hrat_eq : q₀ * ((y sm : ℕ) : ℚ) + q₀ * ((d_m : ℕ) : ℚ) =
              q₀ * ((∑ s ∈ S_m1, (y s : ℕ) : ℕ) : ℚ) := by
            have hdm : (d_m : ℕ) = ∑ s ∈ S_m, (y s : ℕ) := rfl
            rw [hdm, hdm1_eq]
            push_cast
            ring
          exact mem_ratShiftPreimage_trans hstep_m
            (fun b hb ↦ ihm (Nat.le_of_lt hm) hi_lt b hb) hrat_eq
    have hx'_rat : x' ∈ ratShiftPreimage q₀ yFin (D i) :=
      hstep_chain j.1 (Nat.le_of_lt_succ j.2) hij x' hx'
    exact ratShiftPreimage_mono (hmono i) (mul_mem_ratShiftPreimage_smul_of_div hx'_rat)

/-- Every multiplicatively syndetic subset `S ⊆ ℕ+` contains a configuration
`{x, y, x * 2 ^ y, x + q * y : q ∈ Q}` for every finite `Q : Finset ℚ`. -/
theorem prop_exp_syndetic {S : Set ℕ+} (hS : S.IsSyndeticSet) (Q : Finset ℚ) :
    ∃ x y : ℕ+, ContainsFullRatExpPattern Q S x y := by
  classical
  have hSip : S.IsIPSet := isIPSet_of_isSyndeticSet_pnat hS
  obtain ⟨F, hcov⟩ := Set.isSyndeticSet_iff_iUnion_eq_univ.mp hS
  have hc_ex : ∀ n : ℕ+, ∃ f : ↥F, f.1 * n ∈ S := by
    intro n
    have hn : n ∈ ⋃ f ∈ F, Set.leftPreimageSet f S := hcov.symm ▸ Set.mem_univ n
    rw [Set.mem_iUnion₂] at hn
    obtain ⟨f, hfF, hfn⟩ := hn
    exact ⟨⟨f, hfF⟩, Set.mem_leftPreimageSet_iff.mp hfn⟩
  choose c hc using hc_ex
  let Q' : Finset ℚ := (Q ×ˢ F).image fun p ↦ p.1 / ((p.2 : ℕ) : ℚ)
  obtain ⟨y, ⟨f, x', hx'⟩, hyS⟩ := prop_exp_IPStar Q' c hSip
  rw [containsRatExpStepPattern_iff] at hx'
  refine ⟨f.1 * x', y, ?_⟩
  rw [containsFullRatExpPattern_iff]
  refine ⟨?_, hyS, ?_, fun q hq ↦ ?_⟩
  · have hcx : c x' = f := hx'.1
    rw [← hcx]
    exact hc x'
  · have hcxy : c (x' * (2 : ℕ+) ^ (y : ℕ)) = f := hx'.2.1
    rw [mul_assoc, ← hcxy]
    exact hc (x' * (2 : ℕ+) ^ (y : ℕ))
  · have hq' : q / ((f.1 : ℕ) : ℚ) ∈ Q' :=
      Finset.mem_image.mpr ⟨(q, f.1), Finset.mem_product.mpr ⟨hq, f.2⟩, rfl⟩
    have hx'q := hx'.2.2 _ hq'
    have hsub : {n : ℕ+ | c n = f} ⊆ Set.leftPreimageSet f.1 S := by
      intro n hn
      have hcn : c n = f := hn
      exact Set.mem_leftPreimageSet_iff.mpr (by rw [← hcn]; exact hc n)
    exact mul_mem_ratShiftPreimage_of_div (ratShiftPreimage_mono hsub hx'q)

/-! ### Two-Coloring Theorems for Base-2 and General Exponential Patterns -/

private lemma not_addPiecewiseSyndetic_imp_twoPow {k : ℕ} {R B : Set ℕ+}
    (hcov : R ∪ B = Set.univ) (hnotR : ¬ R.IsAddPiecewiseSyndeticSet) :
    HasMonoTwoPowProg k B := by
  classical
  have hB_thick : B.IsAddThickSet := by
    rw [Set.isAddThickSet_iff_not_isAddSyndeticSet_compl]
    intro hBc
    have hBc_sub : Bᶜ ⊆ R := fun z hz ↦ (hcov.symm ▸ Set.mem_univ z).resolve_right hz
    exact hnotR (hBc.mono hBc_sub).isAddPiecewiseSyndeticSet
  have hB_ne : B.Nonempty := by
    rw [Set.isAddThickSet_iff] at hB_thick
    obtain ⟨s, hs⟩ := hB_thick {1}
    exact ⟨1 + s, hs 1 (Finset.mem_singleton_self 1)⟩
  obtain ⟨y, hyB⟩ := hB_ne
  let A : Set ℕ+ := {a ∈ B | ∀ i ≤ k, pnatAddNatMul a y i ∈ B}
  have hA_thick : A.IsAddThickSet := by
    rw [Set.isAddThickSet_iff] at hB_thick ⊢
    intro F
    let G : Finset ℕ+ := (Finset.Icc 1 k).image fun i ↦
      mkPNat (max 1 i) (Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_left 1 i)) * y
    let F' : Finset ℕ+ := F ∪ (F ×ˢ G).image fun p ↦ p.2 + p.1
    obtain ⟨s, hs⟩ := hB_thick F'
    refine ⟨s, fun t htF ↦ ⟨hs t (Finset.mem_union_left _ htF), fun i hi ↦ ?_⟩⟩
    rcases Nat.eq_zero_or_pos i with rfl | hipos
    · simpa using hs t (Finset.mem_union_left _ htF)
    · have hiIcc : i ∈ Finset.Icc 1 k := Finset.mem_Icc.mpr ⟨hipos, hi⟩
      let g : ℕ+ :=
        mkPNat (max 1 i) (Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_left 1 i)) * y
      have hgG : g ∈ G := Finset.mem_image.mpr ⟨i, hiIcc, rfl⟩
      have hgtF' : g + t ∈ F' :=
        Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨(t, g), Finset.mem_product.mpr ⟨htF, hgG⟩, rfl⟩)
      have hmem := hs (g + t) hgtF'
      have heq : pnatAddNatMul (t + s) y i = g + t + s := PNat.eq <| by
        dsimp only [g]
        rw [coe_pnatAddNatMul, PNat.add_coe, PNat.add_coe, PNat.add_coe, PNat.mul_coe,
          coe_mkPNat, max_eq_right hipos]
        ring
      rwa [heq]
  have hmA_ps : (((2 : ℕ+) ^ (y : ℕ)) • A).IsAddPiecewiseSyndeticSet :=
    IsAddPiecewiseSyndeticSet.smul_pnat hA_thick.isAddPiecewiseSyndeticSet ((2 : ℕ+) ^ (y : ℕ))
  have hmA_cov : ((2 : ℕ+) ^ (y : ℕ)) • A ⊆ R ∪ B := hcov ▸ Set.subset_univ _
  have hmAB_ps : (((2 : ℕ+) ^ (y : ℕ)) • A ∩ B).IsAddPiecewiseSyndeticSet := by
    rcases IsAddPiecewiseSyndeticSet.union_or hmA_ps hmA_cov with hAR | hAB
    · exact False.elim (hnotR (hAR.mono Set.inter_subset_right))
    · exact hAB
  have hmAB_ne : (((2 : ℕ+) ^ (y : ℕ)) • A ∩ B).Nonempty :=
    Set.nonempty_iff_ne_empty.mpr fun hemp ↦
      Set.not_isAddPiecewiseSyndeticSet_empty (hemp ▸ hmAB_ps)
  obtain ⟨z, ⟨x, hxA, hzx⟩, hzB⟩ := hmAB_ne
  rw [hasMonoTwoPowProg_iff]
  refine ⟨x, y, hxA.1, hyB, ?_, hxA.2⟩
  have hzx' : (2 : ℕ+) ^ (y : ℕ) * x = z := hzx
  have hxz : x * (2 : ℕ+) ^ (y : ℕ) = z := by rw [mul_comm, hzx']
  rwa [hxz]

private def ratBand (M : ℕ) : Finset ℚ :=
  (Finset.Icc 1 M ×ˢ Finset.Icc 1 M).image fun p ↦ (p.1 : ℚ) / (p.2 : ℚ)

private lemma mem_ratBand_natDiv {M i j : ℕ} (hi₁ : 1 ≤ i) (hi₂ : i ≤ M)
    (hj₁ : 1 ≤ j) (hj₂ : j ≤ M) :
    (i : ℚ) / (j : ℚ) ∈ ratBand M :=
  Finset.mem_image.mpr
    ⟨(i, j), Finset.mem_product.mpr
      ⟨Finset.mem_Icc.mpr ⟨hi₁, hi₂⟩, Finset.mem_Icc.mpr ⟨hj₁, hj₂⟩⟩, rfl⟩

private lemma ratMul_zero_or_mem_ratBand {M j q : ℕ} (hq : 0 < q) (hM : 1 ≤ M)
    (hprod : j * q ≤ M) :
    ((j * q : ℕ) : ℚ) = 0 ∨ ((j * q : ℕ) : ℚ) ∈ ratBand M := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · exact Or.inl (by simp)
  · right
    simpa using mem_ratBand_natDiv (Nat.mul_pos hj hq) hprod le_rfl hM

private lemma ratDiv_zero_or_mem_ratBand {M j q d : ℕ} (hq : 0 < q) (hd : 1 ≤ d)
    (hdM : d ≤ M) (hprod : j * q ≤ M) :
    ((j * q : ℕ) : ℚ) / (d : ℚ) = 0 ∨ ((j * q : ℕ) : ℚ) / (d : ℚ) ∈ ratBand M := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · exact Or.inl (by simp)
  · exact Or.inr (mem_ratBand_natDiv (Nat.mul_pos hj hq) hprod hd hdM)

private lemma step_ratBand_extension {R_prev B_prev C : Set ℕ+}
    (hR : R_prev.IsAddPiecewiseSyndeticSet) (hB : B_prev.IsAddPiecewiseSyndeticSet)
    (hC : C.IsThickSet) {M : ℕ} (hM : 1 ≤ M) :
    ∃ (d : ℕ+) (R_next B_next : Set ℕ+),
      R_next ⊆ R_prev ∧
      B_next ⊆ B_prev ∧
      R_next.IsAddPiecewiseSyndeticSet ∧
      B_next.IsAddPiecewiseSyndeticSet ∧
      (∀ q ∈ ratBand M, R_next ⊆ ratShiftPreimage q d R_prev) ∧
      (∀ q ∈ ratBand M, B_next ⊆ ratShiftPreimage q d B_prev) ∧
      M.factorial ∣ (d : ℕ) ∧
      ∀ i j : ℕ, 1 ≤ i → i ≤ M → 1 ≤ j → j ≤ M →
        ∃ u ∈ C, ((u : ℕ) : ℚ) = (i : ℚ) / (j : ℚ) * ((d : ℕ) : ℚ) := by
  classical
  let Q := ratBand M
  obtain ⟨nR, hnR⟩ := exists_isIPrStar_ratShiftPreimage hR Q
  obtain ⟨nB, hnB⟩ := exists_isIPrStar_ratShiftPreimage hB Q
  obtain ⟨N, hN⟩ := hnR.inter_exists_pnat hnB
  let D : ℕ+ := ⟨M.factorial, Nat.factorial_pos M⟩
  let I : Set ℕ+ := {d : ℕ+ | D * d ∈
    {d' | (R_prev ∩ ⋂ q ∈ Q, ratShiftPreimage q d' R_prev).IsAddPiecewiseSyndeticSet} ∩
    {d' | (B_prev ∩ ⋂ q ∈ Q, ratShiftPreimage q d' B_prev).IsAddPiecewiseSyndeticSet}}
  have hI : I.IsIPrStar N := hN.preimage_mul_left_pnat D
  let mkMul : ℕ × ℕ → ℕ+ := fun p ↦
    ⟨max 1 p.1 * (M.factorial / min (max 1 p.2) M),
      Nat.mul_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_left 1 p.1))
        (Nat.div_pos (Nat.le_of_dvd (Nat.factorial_pos M)
          (Nat.dvd_factorial (le_min (Nat.le_max_left 1 p.2) hM) (min_le_right _ _)))
          (lt_min (Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_left 1 p.2)) hM))⟩
  let F : Finset ℕ+ := (Finset.Icc 1 M ×ˢ Finset.Icc 1 M).image mkMul
  have hT : ({t ∈ C | ∀ f ∈ F, t * f ∈ C}).IsThickSet := isThickSet_stabilizer hC F
  have hTI : ({t ∈ C | ∀ f ∈ F, t * f ∈ C} ∩ I).IsThickSet :=
    isThickSet_inter_isIPrStar hT hI
  have hTI_ne : ({t ∈ C | ∀ f ∈ F, t * f ∈ C} ∩ I).Nonempty := by
    rw [Set.isThickSet_iff] at hTI
    obtain ⟨s, hs⟩ := hTI {1}
    exact ⟨1 * s, hs 1 (Finset.mem_singleton_self 1)⟩
  obtain ⟨s, hsC, hsI⟩ := hTI_ne
  let d : ℕ+ := D * s
  let R_next : Set ℕ+ := R_prev ∩ ⋂ q ∈ Q, ratShiftPreimage q d R_prev
  let B_next : Set ℕ+ := B_prev ∩ ⋂ q ∈ Q, ratShiftPreimage q d B_prev
  refine ⟨d, R_next, B_next, Set.inter_subset_left, Set.inter_subset_left,
    hsI.1, hsI.2, ?_, ?_, ?_, ?_⟩
  · intro q hq a ha
    exact (Set.mem_iInter₂.mp ha.2) q hq
  · intro q hq a ha
    exact (Set.mem_iInter₂.mp ha.2) q hq
  · exact ⟨(s : ℕ), rfl⟩
  · intro i j hi₁ hi₂ hj₁ hj₂
    let f : ℕ+ := mkMul (i, j)
    have hfF : f ∈ F := Finset.mem_image.mpr
      ⟨(i, j), Finset.mem_product.mpr
        ⟨Finset.mem_Icc.mpr ⟨hi₁, hi₂⟩, Finset.mem_Icc.mpr ⟨hj₁, hj₂⟩⟩, rfl⟩
    refine ⟨s * f, hsC.2 f hfF, ?_⟩
    have hjdvd : j ∣ M.factorial := Nat.dvd_factorial hj₁ hj₂
    have hf_nat : (f : ℕ) = i * (M.factorial / j) := by
      simp [f, mkMul, max_eq_right hi₁, max_eq_right hj₁, min_eq_left hj₂]
    have hmul_rat : ((s * f : ℕ+) : ℚ) * (j : ℚ) = (i : ℚ) * ((d : ℕ) : ℚ) := by
      have hnat : ((s * f : ℕ+) : ℕ) * j = i * (d : ℕ) := by
        change (s : ℕ) * (f : ℕ) * j = i * (M.factorial * (s : ℕ))
        rw [hf_nat]
        calc
          (s : ℕ) * (i * (M.factorial / j)) * j
            = (s : ℕ) * i * (M.factorial / j * j) := by ring
          _ = (s : ℕ) * i * M.factorial := by rw [Nat.div_mul_cancel hjdvd]
          _ = i * (M.factorial * (s : ℕ)) := by ring
      exact_mod_cast hnat
    have hj_ne : (j : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp
    linarith

private lemma mem_of_three_ratShift {Q₁ Q₂ Q₃ : Finset ℚ} {d₁ d₂ d₃ : ℕ+}
    {A₀ A₁ A₂ A₃ : Set ℕ+}
    (h₃₂ : A₃ ⊆ A₂) (h₂₁ : A₂ ⊆ A₁) (h₁₀ : A₁ ⊆ A₀)
    (hs₃ : ∀ q ∈ Q₃, A₃ ⊆ ratShiftPreimage q d₃ A₂)
    (hs₂ : ∀ q ∈ Q₂, A₂ ⊆ ratShiftPreimage q d₂ A₁)
    (hs₁ : ∀ q ∈ Q₁, A₁ ⊆ ratShiftPreimage q d₁ A₀)
    {a z : ℕ+} (ha : a ∈ A₃)
    {q₁ q₂ q₃ : ℚ} (hq₁ : q₁ = 0 ∨ q₁ ∈ Q₁) (hq₂ : q₂ = 0 ∨ q₂ ∈ Q₂) (hq₃ : q₃ = 0 ∨ q₃ ∈ Q₃)
    (hz : ((z : ℕ) : ℚ) = ((a : ℕ) : ℚ) + q₁ * (d₁ : ℕ) + q₂ * (d₂ : ℕ) + q₃ * (d₃ : ℕ)) :
    z ∈ A₀ := by
  have step : ∀ {Q : Finset ℚ} {d x : ℕ+} {U V : Set ℕ+},
      U ⊆ V → (∀ q ∈ Q, U ⊆ ratShiftPreimage q d V) → x ∈ U →
      ∀ {q : ℚ}, q = 0 ∨ q ∈ Q → ∃ y ∈ V, ((y : ℕ) : ℚ) = ((x : ℕ) : ℚ) + q * (d : ℕ) := by
    intro Q d x U V hUV hs hx q hq
    rcases hq with rfl | hqQ
    · exact ⟨x, hUV hx, by simp⟩
    · exact mem_ratShiftPreimage_iff.mp (hs q hqQ hx)
  obtain ⟨a₂, ha₂, h2⟩ := step h₃₂ hs₃ ha hq₃
  obtain ⟨a₁, ha₁, h1⟩ := step h₂₁ hs₂ ha₂ hq₂
  obtain ⟨a₀, ha₀, h0⟩ := step h₁₀ hs₁ ha₁ hq₁
  have hcast : ((a₀ : ℕ) : ℚ) = ((z : ℕ) : ℚ) := by
    rw [h0, h1, h2, hz]
    ring
  have heq : a₀ = z := PNat.eq (Nat.cast_injective hcast)
  exact heq ▸ ha₀

private lemma case_one_pattern {k : ℕ} {C₁ C₂ : Set ℕ+} (hcov : C₁ ∪ C₂ = Set.univ)
    (a : ℕ+) {u₁ u₂ v : ℕ+} (hu₁ : u₁ ∈ C₁) (hu₂ : u₂ ∈ C₂) (hu₁₂ : u₁ + u₂ ∈ C₁)
    (hv : v * (2 : ℕ+) ^ (u₁ : ℕ) = u₂)
    (hprog₁ : ∀ i ≤ k, pnatAddNatMul a (u₁ + u₂) i ∈ C₁)
    (hprog₂ : ∀ i j : ℕ, i ≤ k → j ≤ k → pnatAddNatMul (pnatAddNatMul a v j) u₁ i ∈ C₁) :
    HasMonoTwoPowProg k C₁ ∨ HasMonoTwoPowProg k C₂ := by
  by_cases hC₁ : HasMonoTwoPowProg k C₁
  · exact Or.inl hC₁
  · right
    have mem_C₂ : ∀ z : ℕ+, z ∉ C₁ → z ∈ C₂ :=
      fun z hz ↦ (hcov.symm ▸ Set.mem_univ z).resolve_left hz
    have hprogB : ∀ j ≤ k, pnatAddNatMul (a * (2 : ℕ+) ^ (u₁ : ℕ)) u₂ j ∈ C₂ := by
      intro j hj
      let xj : ℕ+ := pnatAddNatMul a v j
      have hexp_not : xj * (2 : ℕ+) ^ (u₁ : ℕ) ∉ C₁ := by
        intro hmem
        apply hC₁
        rw [hasMonoTwoPowProg_iff]
        exact ⟨xj, u₁, by simpa [xj] using hprog₂ 0 j (Nat.zero_le k) hj, hu₁, hmem,
          fun i hi ↦ hprog₂ i j hi hj⟩
      have heq : xj * (2 : ℕ+) ^ (u₁ : ℕ) =
          pnatAddNatMul (a * (2 : ℕ+) ^ (u₁ : ℕ)) u₂ j := by
        dsimp only [xj]
        rw [pnatAddNatMul_mul, hv]
      exact heq ▸ mem_C₂ _ hexp_not
    have hexp_not : a * (2 : ℕ+) ^ ((u₁ + u₂ : ℕ+) : ℕ) ∉ C₁ := by
      intro hmem
      apply hC₁
      rw [hasMonoTwoPowProg_iff]
      exact ⟨a, u₁ + u₂, by simpa using hprog₁ 0 (Nat.zero_le k), hu₁₂, hmem, hprog₁⟩
    have hexp_B : (a * (2 : ℕ+) ^ (u₁ : ℕ)) * (2 : ℕ+) ^ (u₂ : ℕ) ∈ C₂ := by
      have heq : a * (2 : ℕ+) ^ ((u₁ + u₂ : ℕ+) : ℕ) =
          (a * (2 : ℕ+) ^ (u₁ : ℕ)) * (2 : ℕ+) ^ (u₂ : ℕ) := by
        rw [PNat.add_coe, pow_add, mul_assoc]
      exact heq ▸ mem_C₂ _ hexp_not
    rw [hasMonoTwoPowProg_iff]
    exact ⟨a * (2 : ℕ+) ^ (u₁ : ℕ), u₂, by simpa using hprogB 0 (Nat.zero_le k), hu₂,
      hexp_B, hprogB⟩

private lemma exists_div_pow_factor {M : ℕ} {d u₁ : ℕ+} {q : ℕ}
    (hq : 0 < q) (hdvdM : M.factorial ∣ (d : ℕ)) (hle : 2 ^ (u₁ : ℕ) ≤ M) :
    ∃ v : ℕ+, v * (2 : ℕ+) ^ (u₁ : ℕ) = mkPNat q hq * d ∧
      ((v : ℕ) : ℚ) = ((q : ℚ) / (((2 ^ (u₁ : ℕ) : ℕ) : ℚ))) * ((d : ℕ) : ℚ) := by
  have hpow_pos : 0 < 2 ^ (u₁ : ℕ) := by positivity
  have hdvd : 2 ^ (u₁ : ℕ) ∣ (d : ℕ) :=
    dvd_trans (Nat.dvd_factorial hpow_pos hle) hdvdM
  let v : ℕ+ := ⟨q * ((d : ℕ) / 2 ^ (u₁ : ℕ)),
    Nat.mul_pos hq (Nat.div_pos (Nat.le_of_dvd d.pos hdvd) hpow_pos)⟩
  refine ⟨v, PNat.eq ?_, ?_⟩
  · have hpow_coe : (((2 : ℕ+) ^ (u₁ : ℕ) : ℕ+) : ℕ) = 2 ^ (u₁ : ℕ) := by
      change PNat.coeMonoidHom ((2 : ℕ+) ^ (u₁ : ℕ)) = 2 ^ (u₁ : ℕ)
      rw [map_pow]
      rfl
    change q * ((d : ℕ) / 2 ^ (u₁ : ℕ)) * (((2 : ℕ+) ^ (u₁ : ℕ) : ℕ+) : ℕ) =
      ((mkPNat q hq * d : ℕ+) : ℕ)
    rw [PNat.mul_coe, coe_mkPNat, hpow_coe, Nat.mul_assoc, Nat.div_mul_cancel hdvd]
  · have hpow_ne : ((2 ^ (u₁ : ℕ) : ℕ) : ℚ) ≠ 0 := by positivity
    have hv_nat : (v : ℕ) * 2 ^ (u₁ : ℕ) = q * (d : ℕ) := by
      change q * ((d : ℕ) / 2 ^ (u₁ : ℕ)) * 2 ^ (u₁ : ℕ) = q * (d : ℕ)
      rw [Nat.mul_assoc, Nat.div_mul_cancel hdvd]
    have hv_rat : ((v : ℕ) : ℚ) * ((2 ^ (u₁ : ℕ) : ℕ) : ℚ) = (q : ℚ) * ((d : ℕ) : ℚ) := by
      exact_mod_cast hv_nat
    field_simp
    linarith

private lemma mem_of_ratBand_mul {C : Set ℕ+} {d : ℕ+} {M q : ℕ}
    (hq : 0 < q) (hqM : q ≤ M) (hM : 1 ≤ M)
    (hC : ∀ i j : ℕ, 1 ≤ i → i ≤ M → 1 ≤ j → j ≤ M →
      ∃ u ∈ C, ((u : ℕ) : ℚ) = (i : ℚ) / (j : ℚ) * ((d : ℕ) : ℚ)) :
    mkPNat q hq * d ∈ C := by
  obtain ⟨u, hu, hu_eq⟩ := hC q 1 hq hqM le_rfl hM
  have hcast : ((u : ℕ) : ℚ) = (((mkPNat q hq * d : ℕ+) : ℕ) : ℚ) := by
    rw [hu_eq, PNat.mul_coe, coe_mkPNat, Nat.cast_mul]
    simp
  exact (PNat.eq (Nat.cast_injective hcast)) ▸ hu

/-- Two-coloring theorem for `{x, y, x * 2 ^ y, x + i * y : i ≤ k}` on `ℕ+`: for every `k : ℕ`
and every binary cover `R ∪ B = Set.univ`, either `R` or `B` contains a configuration
`{x, y, x * 2 ^ y, x + i * y : i ≤ k}`. -/
theorem theorem_t2_twoPow (k : ℕ) (R B : Set ℕ+) (hcov : R ∪ B = Set.univ) :
    HasMonoTwoPowProg k R ∨ HasMonoTwoPowProg k B := by
  suffices hge1 : ∀ k' : ℕ, 1 ≤ k' → ∀ {R' B' : Set ℕ+}, R' ∪ B' = Set.univ →
      HasMonoTwoPowProg k' R' ∨ HasMonoTwoPowProg k' B' by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rcases hge1 1 le_rfl hcov with hR | hB
      · exact Or.inl (hR.mono (Nat.zero_le 1) Set.Subset.rfl)
      · exact Or.inr (hB.mono (Nat.zero_le 1) Set.Subset.rfl)
    · exact hge1 k hk hcov
  clear k R B hcov
  intro k hk R B hcov
  rcases two_cover_both_thick_or_exists_syndetic hcov with ⟨hRt, hBt⟩ | hRs | hBs
  · by_cases hRp : R.IsAddPiecewiseSyndeticSet
    · by_cases hBp : B.IsAddPiecewiseSyndeticSet
      · have hcov' : B ∪ R = Set.univ := by rw [Set.union_comm]; exact hcov
        let M₁ : ℕ := k ^ 2
        have hM₁ : 1 ≤ M₁ := by dsimp only [M₁]; nlinarith
        obtain ⟨d₁, R₁, B₁, hR₁₀, hB₁₀, hR₁p, hB₁p, hR₁s, hB₁s, _, hR_d₁⟩ :=
          step_ratBand_extension hRp hBp hRt hM₁
        let M₂ : ℕ := k ^ 2 * 2 ^ (k * (d₁ : ℕ))
        have hM₂ : 1 ≤ M₂ := Nat.mul_pos hM₁ (by positivity)
        obtain ⟨d₂, R₂, B₂, hR₂₁, hB₂₁, hR₂p, hB₂p, hR₂s, hB₂s, hdvd₂, hB_d₂⟩ :=
          step_ratBand_extension hR₁p hB₁p hBt hM₂
        let M₃ : ℕ := k ^ 2 * 2 ^ (k * (d₁ : ℕ) + k * 2 ^ (k * (d₁ : ℕ)) * (d₂ : ℕ))
        have hM₃ : 1 ≤ M₃ := Nat.mul_pos hM₁ (by positivity)
        obtain ⟨d₃, R₃, B₃, hR₃₂, hB₃₂, hR₃p, hB₃p, hR₃s, hB₃s, hdvd₃, hR_d₃⟩ :=
          step_ratBand_extension hR₂p hB₂p hRt hM₃
        have ha_ne : R₃.Nonempty := Set.nonempty_iff_ne_empty.mpr fun h ↦
          Set.not_isAddPiecewiseSyndeticSet_empty (h ▸ hR₃p)
        have hb_ne : B₃.Nonempty := Set.nonempty_iff_ne_empty.mpr fun h ↦
          Set.not_isAddPiecewiseSyndeticSet_empty (h ▸ hB₃p)
        obtain ⟨a, ha⟩ := ha_ne
        obtain ⟨b, hb⟩ := hb_ne
        have memR : ∀ {z : ℕ+} {q₁ q₂ q₃ : ℚ},
            (q₁ = 0 ∨ q₁ ∈ ratBand M₁) → (q₂ = 0 ∨ q₂ ∈ ratBand M₂) →
            (q₃ = 0 ∨ q₃ ∈ ratBand M₃) →
            ((z : ℕ) : ℚ) = ((a : ℕ) : ℚ) + q₁ * (d₁ : ℕ) + q₂ * (d₂ : ℕ) + q₃ * (d₃ : ℕ) →
            z ∈ R :=
          mem_of_three_ratShift hR₃₂ hR₂₁ hR₁₀ hR₃s hR₂s hR₁s ha
        have memB : ∀ {z : ℕ+} {q₁ q₂ q₃ : ℚ},
            (q₁ = 0 ∨ q₁ ∈ ratBand M₁) → (q₂ = 0 ∨ q₂ ∈ ratBand M₂) →
            (q₃ = 0 ∨ q₃ ∈ ratBand M₃) →
            ((z : ℕ) : ℚ) = ((b : ℕ) : ℚ) + q₁ * (d₁ : ℕ) + q₂ * (d₂ : ℕ) + q₃ * (d₃ : ℕ) →
            z ∈ B :=
          mem_of_three_ratShift hB₃₂ hB₂₁ hB₁₀ hB₃s hB₂s hB₁s hb
        have k_le_k2 : k ≤ k ^ 2 := by nlinarith
        have hk2 : k * k ≤ M₁ := (sq k).symm.le
        have h1_le_k2 : 1 ≤ k ^ 2 := hM₁
        let B₂_bound : ℕ := k * 2 ^ (k * (d₁ : ℕ))
        let B₃_bound : ℕ := k * 2 ^ (k * (d₁ : ℕ) + k * 2 ^ (k * (d₁ : ℕ)) * (d₂ : ℕ))
        have hB₂_le_M₂ : B₂_bound ≤ M₂ := by
          dsimp only [B₂_bound, M₂]
          exact Nat.mul_le_mul_right _ k_le_k2
        have hB₃_le_M₃ : B₃_bound ≤ M₃ := by
          dsimp only [B₃_bound, M₃]
          exact Nat.mul_le_mul_right _ k_le_k2
        have hkB₂_le_M₂ : k * B₂_bound ≤ M₂ := by
          dsimp only [B₂_bound, M₂]
          calc
            k * (k * 2 ^ (k * (d₁ : ℕ))) = k ^ 2 * 2 ^ (k * (d₁ : ℕ)) := by ring
            _ ≤ M₂ := le_rfl
        have hkB₃_le_M₃ : k * B₃_bound ≤ M₃ := by
          dsimp only [B₃_bound, M₃]
          calc
            k * (k * 2 ^ (k * (d₁ : ℕ) + k * 2 ^ (k * (d₁ : ℕ)) * (d₂ : ℕ))) = M₃ := by ring
            _ ≤ M₃ := le_rfl
        by_cases hcase1 : ∃ (q₁ q₂ : ℕ) (hq₁ : 0 < q₁) (hq₂ : 0 < q₂),
            q₁ ≤ k ∧ q₂ ≤ B₂_bound ∧
            mkPNat q₁ hq₁ * d₁ + mkPNat q₂ hq₂ * d₂ ∈ R
        · obtain ⟨q₁, q₂, hq₁, hq₂, hq₁k, hq₂b, hu₁₂⟩ := hcase1
          let u₁ : ℕ+ := mkPNat q₁ hq₁ * d₁
          let u₂ : ℕ+ := mkPNat q₂ hq₂ * d₂
          have hu₁_le : 2 ^ (u₁ : ℕ) ≤ M₂ := by
            have hu₁_nat : (u₁ : ℕ) ≤ k * (d₁ : ℕ) := by
              change q₁ * (d₁ : ℕ) ≤ k * (d₁ : ℕ)
              exact Nat.mul_le_mul_right _ hq₁k
            calc
              2 ^ (u₁ : ℕ) ≤ 2 ^ (k * (d₁ : ℕ)) := Nat.pow_le_pow_right (by omega) hu₁_nat
              _ = 1 * 2 ^ (k * (d₁ : ℕ)) := (one_mul _).symm
              _ ≤ M₂ := Nat.mul_le_mul_right _ h1_le_k2
          obtain ⟨v, hv_mul, hv_rat⟩ := exists_div_pow_factor hq₂ hdvd₂ hu₁_le
          refine case_one_pattern hcov a
            (mem_of_ratBand_mul hq₁ (hq₁k.trans k_le_k2) hM₁ hR_d₁)
            (mem_of_ratBand_mul hq₂ (hq₂b.trans hB₂_le_M₂) hM₂ hB_d₂)
            hu₁₂ hv_mul ?_ ?_
          · intro i hi
            exact memR
              (ratMul_zero_or_mem_ratBand hq₁ hM₁ ((Nat.mul_le_mul hi hq₁k).trans hk2))
              (ratMul_zero_or_mem_ratBand hq₂ hM₂
                ((Nat.mul_le_mul hi hq₂b).trans hkB₂_le_M₂))
              (Or.inl rfl) (by
                simp only [coe_pnatAddNatMul, PNat.add_coe, PNat.mul_coe, coe_mkPNat]
                push_cast
                ring)
          · intro i j hi hj
            exact memR
              (ratMul_zero_or_mem_ratBand hq₁ hM₁ ((Nat.mul_le_mul hi hq₁k).trans hk2))
              (ratDiv_zero_or_mem_ratBand hq₂ Nat.one_le_two_pow hu₁_le
                ((Nat.mul_le_mul hj hq₂b).trans hkB₂_le_M₂))
              (Or.inl rfl) (by
                rw [coe_pnatAddNatMul, coe_pnatAddNatMul]
                push_cast
                rw [hv_rat]
                simp only [coe_mkPNat]
                push_cast
                ring)
        · have hcase2 : ∀ (q₁ q₂ : ℕ) (hq₁ : 0 < q₁) (hq₂ : 0 < q₂),
              q₁ ≤ k → q₂ ≤ B₂_bound → mkPNat q₁ hq₁ * d₁ + mkPNat q₂ hq₂ * d₂ ∈ B := by
            intro q₁ q₂ hq₁ hq₂ hq₁k hq₂b
            have hnot : mkPNat q₁ hq₁ * d₁ + mkPNat q₂ hq₂ * d₂ ∉ R :=
              fun hmem ↦ hcase1 ⟨q₁, q₂, hq₁, hq₂, hq₁k, hq₂b, hmem⟩
            exact (hcov.symm ▸ Set.mem_univ _).resolve_left hnot
          by_cases hsub1 : ∃ (q₁ q₂ q₃ : ℕ) (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) (hq₃ : 0 < q₃),
              q₁ ≤ k ∧ q₂ ≤ B₂_bound ∧ q₃ ≤ B₃_bound ∧
              (mkPNat q₁ hq₁ * d₁ + mkPNat q₂ hq₂ * d₂) + mkPNat q₃ hq₃ * d₃ ∈ B
          · obtain ⟨q₁, q₂, q₃, hq₁, hq₂, hq₃, hq₁k, hq₂b, hq₃b, hu₁₂⟩ := hsub1
            let u₁ : ℕ+ := mkPNat q₁ hq₁ * d₁ + mkPNat q₂ hq₂ * d₂
            let u₂ : ℕ+ := mkPNat q₃ hq₃ * d₃
            have hu₁_le : 2 ^ (u₁ : ℕ) ≤ M₃ := by
              have hu₁_nat :
                  (u₁ : ℕ) ≤ k * (d₁ : ℕ) + k * 2 ^ (k * (d₁ : ℕ)) * (d₂ : ℕ) := by
                change q₁ * (d₁ : ℕ) + q₂ * (d₂ : ℕ) ≤
                  k * (d₁ : ℕ) + k * 2 ^ (k * (d₁ : ℕ)) * (d₂ : ℕ)
                exact Nat.add_le_add (Nat.mul_le_mul_right _ hq₁k) (Nat.mul_le_mul_right _ hq₂b)
              calc
                2 ^ (u₁ : ℕ)
                  ≤ 2 ^ (k * (d₁ : ℕ) + k * 2 ^ (k * (d₁ : ℕ)) * (d₂ : ℕ)) :=
                      Nat.pow_le_pow_right (by omega) hu₁_nat
                _ = 1 * 2 ^ (k * (d₁ : ℕ) + k * 2 ^ (k * (d₁ : ℕ)) * (d₂ : ℕ)) :=
                      (one_mul _).symm
                _ ≤ M₃ := Nat.mul_le_mul_right _ h1_le_k2
            obtain ⟨v, hv_mul, hv_rat⟩ := exists_div_pow_factor hq₃ hdvd₃ hu₁_le
            refine (case_one_pattern hcov' b
              (hcase2 q₁ q₂ hq₁ hq₂ hq₁k hq₂b)
              (mem_of_ratBand_mul hq₃ (hq₃b.trans hB₃_le_M₃) hM₃ hR_d₃)
              hu₁₂ hv_mul ?_ ?_).symm
            · intro i hi
              exact memB
                (ratMul_zero_or_mem_ratBand hq₁ hM₁ ((Nat.mul_le_mul hi hq₁k).trans hk2))
                (ratMul_zero_or_mem_ratBand hq₂ hM₂
                  ((Nat.mul_le_mul hi hq₂b).trans hkB₂_le_M₂))
                (ratMul_zero_or_mem_ratBand hq₃ hM₃
                  ((Nat.mul_le_mul hi hq₃b).trans hkB₃_le_M₃))
                (by
                  simp only [coe_pnatAddNatMul, PNat.add_coe, PNat.mul_coe, coe_mkPNat]
                  push_cast
                  ring)
            · intro i j hi hj
              exact memB
                (ratMul_zero_or_mem_ratBand hq₁ hM₁ ((Nat.mul_le_mul hi hq₁k).trans hk2))
                (ratMul_zero_or_mem_ratBand hq₂ hM₂
                  ((Nat.mul_le_mul hi hq₂b).trans hkB₂_le_M₂))
                (ratDiv_zero_or_mem_ratBand hq₃ Nat.one_le_two_pow hu₁_le
                  ((Nat.mul_le_mul hj hq₃b).trans hkB₃_le_M₃))
                (by
                  rw [coe_pnatAddNatMul, coe_pnatAddNatMul]
                  push_cast
                  rw [hv_rat]
                  simp only [coe_mkPNat]
                  push_cast
                  ring)
          · have hsub2 : ∀ (q₁ q₂ q₃ : ℕ) (hq₁ : 0 < q₁) (hq₂ : 0 < q₂) (hq₃ : 0 < q₃),
                q₁ ≤ k → q₂ ≤ B₂_bound → q₃ ≤ B₃_bound →
                (mkPNat q₁ hq₁ * d₁ + mkPNat q₂ hq₂ * d₂) + mkPNat q₃ hq₃ * d₃ ∈ R := by
              intro q₁ q₂ q₃ hq₁ hq₂ hq₃ hq₁k hq₂b hq₃b
              have hnot : (mkPNat q₁ hq₁ * d₁ + mkPNat q₂ hq₂ * d₂) + mkPNat q₃ hq₃ * d₃ ∉ B :=
                fun hmem ↦ hsub1 ⟨q₁, q₂, q₃, hq₁, hq₂, hq₃, hq₁k, hq₂b, hq₃b, hmem⟩
              exact (hcov.symm ▸ Set.mem_univ _).resolve_right hnot
            by_cases hsubsub1 : ∃ (q₂ q₃ : ℕ) (hq₂ : 0 < q₂) (hq₃ : 0 < q₃),
                q₂ ≤ B₂_bound ∧ q₃ ≤ B₃_bound ∧
                mkPNat q₂ hq₂ * d₂ + mkPNat q₃ hq₃ * d₃ ∈ B
            · obtain ⟨q₂, q₃, hq₂, hq₃, hq₂b, hq₃b, hu₁₂⟩ := hsubsub1
              let u₁ : ℕ+ := mkPNat q₂ hq₂ * d₂
              let u₂ : ℕ+ := mkPNat q₃ hq₃ * d₃
              have hu₁_le : 2 ^ (u₁ : ℕ) ≤ M₃ := by
                have hu₁_nat :
                    (u₁ : ℕ) ≤ k * (d₁ : ℕ) + k * 2 ^ (k * (d₁ : ℕ)) * (d₂ : ℕ) := by
                  change q₂ * (d₂ : ℕ) ≤ k * (d₁ : ℕ) + k * 2 ^ (k * (d₁ : ℕ)) * (d₂ : ℕ)
                  exact le_trans (Nat.mul_le_mul_right _ hq₂b) (Nat.le_add_left _ _)
                calc
                  2 ^ (u₁ : ℕ)
                    ≤ 2 ^ (k * (d₁ : ℕ) + k * 2 ^ (k * (d₁ : ℕ)) * (d₂ : ℕ)) :=
                        Nat.pow_le_pow_right (by omega) hu₁_nat
                  _ = 1 * 2 ^ (k * (d₁ : ℕ) + k * 2 ^ (k * (d₁ : ℕ)) * (d₂ : ℕ)) :=
                        (one_mul _).symm
                  _ ≤ M₃ := Nat.mul_le_mul_right _ h1_le_k2
              obtain ⟨v, hv_mul, hv_rat⟩ := exists_div_pow_factor hq₃ hdvd₃ hu₁_le
              refine (case_one_pattern hcov' b
                (mem_of_ratBand_mul hq₂ (hq₂b.trans hB₂_le_M₂) hM₂ hB_d₂)
                (mem_of_ratBand_mul hq₃ (hq₃b.trans hB₃_le_M₃) hM₃ hR_d₃)
                hu₁₂ hv_mul ?_ ?_).symm
              · intro i hi
                exact memB (Or.inl rfl)
                  (ratMul_zero_or_mem_ratBand hq₂ hM₂
                    ((Nat.mul_le_mul hi hq₂b).trans hkB₂_le_M₂))
                  (ratMul_zero_or_mem_ratBand hq₃ hM₃
                    ((Nat.mul_le_mul hi hq₃b).trans hkB₃_le_M₃))
                  (by
                    simp only [coe_pnatAddNatMul, PNat.add_coe, PNat.mul_coe, coe_mkPNat]
                    push_cast
                    ring)
              · intro i j hi hj
                exact memB (Or.inl rfl)
                  (ratMul_zero_or_mem_ratBand hq₂ hM₂
                    ((Nat.mul_le_mul hi hq₂b).trans hkB₂_le_M₂))
                  (ratDiv_zero_or_mem_ratBand hq₃ Nat.one_le_two_pow hu₁_le
                    ((Nat.mul_le_mul hj hq₃b).trans hkB₃_le_M₃))
                  (by
                    rw [coe_pnatAddNatMul, coe_pnatAddNatMul]
                    push_cast
                    rw [hv_rat]
                    simp only [coe_mkPNat]
                    push_cast
                    ring)
            · have hsubsub2 : ∀ (q₂ q₃ : ℕ) (hq₂ : 0 < q₂) (hq₃ : 0 < q₃),
                  q₂ ≤ B₂_bound → q₃ ≤ B₃_bound →
                  mkPNat q₂ hq₂ * d₂ + mkPNat q₃ hq₃ * d₃ ∈ R := by
                intro q₂ q₃ hq₂ hq₃ hq₂b hq₃b
                have hnot : mkPNat q₂ hq₂ * d₂ + mkPNat q₃ hq₃ * d₃ ∉ B :=
                  fun hmem ↦ hsubsub1 ⟨q₂, q₃, hq₂, hq₃, hq₂b, hq₃b, hmem⟩
                exact (hcov.symm ▸ Set.mem_univ _).resolve_right hnot
              left
              rw [hasMonoTwoPowProg_iff]
              have h1_B₂ : 1 ≤ B₂_bound := Nat.mul_pos hk (by positivity)
              have h1_B₃ : 1 ≤ B₃_bound := Nat.mul_pos hk (by positivity)
              have hxR : d₂ + d₃ ∈ R := by
                have h := hsubsub2 1 1 Nat.zero_lt_one Nat.zero_lt_one h1_B₂ h1_B₃
                have heq : mkPNat 1 Nat.zero_lt_one * d₂ + mkPNat 1 Nat.zero_lt_one * d₃ =
                    d₂ + d₃ := PNat.eq <| by
                  rw [PNat.add_coe, PNat.add_coe, PNat.mul_coe, PNat.mul_coe, coe_mkPNat]
                  ring
                exact heq ▸ h
              have hyR : d₁ ∈ R := by
                have h := mem_of_ratBand_mul Nat.zero_lt_one h1_le_k2 hM₁ hR_d₁
                have heq : mkPNat 1 Nat.zero_lt_one * d₁ = d₁ := PNat.eq <| by
                  rw [PNat.mul_coe, coe_mkPNat, one_mul]
                exact heq ▸ h
              have hexpR : (d₂ + d₃) * (2 : ℕ+) ^ (d₁ : ℕ) ∈ R := by
                let qpow : ℕ := 2 ^ (d₁ : ℕ)
                have hqpow_pos : 0 < qpow := by positivity
                have hqpow_le_B₂ : qpow ≤ B₂_bound := by
                  have hd1_le : (d₁ : ℕ) ≤ k * (d₁ : ℕ) := Nat.le_mul_of_pos_left _ hk
                  calc
                    qpow ≤ 2 ^ (k * (d₁ : ℕ)) := Nat.pow_le_pow_right (by omega) hd1_le
                    _ = 1 * 2 ^ (k * (d₁ : ℕ)) := (one_mul _).symm
                    _ ≤ B₂_bound := Nat.mul_le_mul_right _ hk
                have hqpow_le_B₃ : qpow ≤ B₃_bound := by
                  have hd1_le :
                      (d₁ : ℕ) ≤ k * (d₁ : ℕ) + k * 2 ^ (k * (d₁ : ℕ)) * (d₂ : ℕ) :=
                    le_trans (Nat.le_mul_of_pos_left _ hk) (Nat.le_add_right _ _)
                  calc
                    qpow ≤ 2 ^ (k * (d₁ : ℕ) + k * 2 ^ (k * (d₁ : ℕ)) * (d₂ : ℕ)) :=
                        Nat.pow_le_pow_right (by omega) hd1_le
                    _ = 1 * 2 ^ (k * (d₁ : ℕ) + k * 2 ^ (k * (d₁ : ℕ)) * (d₂ : ℕ)) :=
                        (one_mul _).symm
                    _ ≤ B₃_bound := Nat.mul_le_mul_right _ hk
                have heq : (d₂ + d₃) * (2 : ℕ+) ^ (d₁ : ℕ) =
                    mkPNat qpow hqpow_pos * d₂ + mkPNat qpow hqpow_pos * d₃ := PNat.eq <| by
                  have hpow_coe : (((2 : ℕ+) ^ (d₁ : ℕ) : ℕ+) : ℕ) = qpow := by
                    change PNat.coeMonoidHom ((2 : ℕ+) ^ (d₁ : ℕ)) = 2 ^ (d₁ : ℕ)
                    rw [map_pow]
                    rfl
                  rw [PNat.mul_coe, PNat.add_coe, PNat.add_coe, PNat.mul_coe, PNat.mul_coe,
                    coe_mkPNat, hpow_coe]
                  ring
                rw [heq]
                exact hsubsub2 qpow qpow hqpow_pos hqpow_pos hqpow_le_B₂ hqpow_le_B₃
              refine ⟨d₂ + d₃, d₁, hxR, hyR, hexpR, fun i hi ↦ ?_⟩
              rcases Nat.eq_zero_or_pos i with rfl | hipos
              · simpa using hxR
              · have heq : pnatAddNatMul (d₂ + d₃) d₁ i =
                    (mkPNat i hipos * d₁ + mkPNat 1 Nat.zero_lt_one * d₂) +
                      mkPNat 1 Nat.zero_lt_one * d₃ := PNat.eq <| by
                  rw [coe_pnatAddNatMul, PNat.add_coe, PNat.add_coe, PNat.add_coe,
                    PNat.mul_coe, PNat.mul_coe, PNat.mul_coe, coe_mkPNat, coe_mkPNat]
                  ring
                rw [heq]
                exact hsub2 i 1 1 hipos Nat.zero_lt_one Nat.zero_lt_one hi h1_B₂ h1_B₃
      · exact Or.inl
          (not_addPiecewiseSyndetic_imp_twoPow (by rw [Set.union_comm]; exact hcov) hBp)
    · exact Or.inr (not_addPiecewiseSyndetic_imp_twoPow hcov hRp)
  · obtain ⟨x, y, hx⟩ := prop_exp_syndetic hRs (natRangeRatFinset k)
    exact Or.inl ((exists_containsFullRatExpPattern_natRange_iff k R).mp ⟨x, y, hx⟩)
  · obtain ⟨x, y, hx⟩ := prop_exp_syndetic hBs (natRangeRatFinset k)
    exact Or.inr ((exists_containsFullRatExpPattern_natRange_iff k B).mp ⟨x, y, hx⟩)

/-- Two-coloring theorem for `{x, y, x ^ y, x * y ^ i : i ≤ k}` on `ℕ+`: for every `k : ℕ` and
every `Bool`-coloring `c : ℕ+ → Bool`, one color class contains
`{x, y, x ^ y, x * y ^ i : i ≤ k}`. -/
theorem theorem_t2 (k : ℕ) (c : ℕ+ → Bool) :
    HasMonoExpProdProg k {n : ℕ+ | c n = true} ∨
      HasMonoExpProdProg k {n : ℕ+ | c n = false} := by
  have htwo : ∀ c' : ℕ+ → Bool, ∃ col : Bool, HasMonoTwoPowProg k {n : ℕ+ | c' n = col} := by
    intro c'
    have hcov : {n : ℕ+ | c' n = true} ∪ {n : ℕ+ | c' n = false} = Set.univ := by
      ext n
      simp
    rcases theorem_t2_twoPow k {n : ℕ+ | c' n = true} {n : ℕ+ | c' n = false} hcov with hT | hF
    · exact ⟨true, hT⟩
    · exact ⟨false, hF⟩
  obtain ⟨col, hcol⟩ := lemma_log_reduction k Bool htwo c
  cases col
  · exact Or.inr hcol
  · exact Or.inl hcol

/-- Binary-cover formulation of the exponential two-coloring theorem on `ℕ+`: for every `k : ℕ`
and every binary cover `R ∪ B = Set.univ`, either `R` or `B` contains a configuration
`{x, y, x ^ y, x * y ^ i : i ≤ k}`. -/
theorem theorem_t2_cover (k : ℕ) (R B : Set ℕ+) (hcov : R ∪ B = Set.univ) :
    HasMonoExpProdProg k R ∨ HasMonoExpProdProg k B := by
  classical
  let c : ℕ+ → Bool := fun n ↦ decide (n ∈ R)
  rcases theorem_t2 k c with hR | hB
  · left
    refine hR.mono le_rfl fun n hn ↦ ?_
    simpa [c] using hn
  · right
    refine hB.mono le_rfl fun n hn ↦ ?_
    have hnR : n ∉ R := by simpa [c] using hn
    exact (hcov.symm ▸ Set.mem_univ n).resolve_left hnR

/-- `Fin 2` coloring formulation of the exponential two-coloring theorem on `ℕ+`. -/
theorem theorem_t2_fin2 (k : ℕ) (c : ℕ+ → Fin 2) :
    ∃ col : Fin 2, HasMonoExpProdProg k {n : ℕ+ | c n = col} := by
  have hcov : {n : ℕ+ | c n = 0} ∪ {n : ℕ+ | c n = 1} = Set.univ := by
    ext n
    have h01 : c n = 0 ∨ c n = 1 := by omega
    rcases h01 with h | h <;> simp [h]
  rcases theorem_t2_cover k {n : ℕ+ | c n = 0} {n : ℕ+ | c n = 1} hcov with h0 | h1
  · exact ⟨0, h0⟩
  · exact ⟨1, h1⟩

end Papers.arxiv_2512_09598
