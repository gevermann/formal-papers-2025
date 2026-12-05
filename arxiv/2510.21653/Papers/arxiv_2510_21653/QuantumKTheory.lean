module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xingyu Cheng, Reese Lance, Nikhil
   Nagabandi, Andrey Smirnov, "Quantum Difference Equations for Grassmannians", arXiv:2510.21653
   (v1), https://arxiv.org/abs/2510.21653. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.RingTheory.PowerSeries.Basic
public import Papers.arxiv_2510_21653.Combinatorics
public import Papers.arxiv_2510_21653.QuantumKPieri
public import Papers.arxiv_2510_21653.SymmetricPolynomials

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Quantum Difference Equation Solutions and Nonequivariant Limit

Formalization of `Theorem \ref{mainthm}` (Section 4.3) and `Subsection 4.5` (nonequivariant
specialization `u_l = 1`) of Cheng, Lance, Nagabandi, and Smirnov (`arXiv:2510.21653v1`). All
results are proved under standard Lean axioms.

## Main declarations

- **Equivariant QDE solution (`Theorem \ref{mainthm}`)**: `phiKernel`, `qkSolCoeff`,
  `qkSolSeries`, `qShiftSeries`, `qkMOperatorSeries`, `qkSolSeries_solves_qde`.
- **Nonequivariant specialization (`Subsection 4.5`)**: `phiKernelNoneq`, `qkSolNoneqCoeff`,
  `qkSolNoneqSeries`, `phiKernelNoneq_eq`, `qkSolNoneqSeries_eq`.

## Source correspondence

- `maindraft.tex`:
  - Section 4.3, `Theorem \ref{mainthm}` and eq. `(\ref{psiKEQkn})`: `phiKernel`, `qkSolCoeff`,
    `qkSolSeries`, `qShiftSeries`, `qkMOperatorSeries`, `qkSolSeries_solves_qde`.
  - Section 4.5: `phiKernelNoneq`, `qkSolNoneqCoeff`, `qkSolNoneqSeries`, `phiKernelNoneq_eq`,
    `qkSolNoneqSeries_eq`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2510_21653

open YoungDiagram

/-! ### Shifted determinants and minor expansions -/

private noncomputable def shiftedMat (k : ℕ) (y : Fin k → ℂ) (u : ℕ → ℂ)
    (ν : YoungDiagram) : Matrix (Fin k) (Fin k) ℂ :=
  Matrix.of fun i j : Fin k ↦
    if i.val + 1 < k then
      (y j) ^ i.val * kFallingFact (y j) u (ν.rowLen (i.val + 1) + k - 1 - (i.val + 1))
    else
      (y j) ^ (k - 1)

private noncomputable def minorEta {k : ℕ} (hk : 1 ≤ k) (y : Fin k → ℂ) (u : ℕ → ℂ)
    (ν : YoungDiagram) (η : Fin k) : ℂ :=
  (Matrix.of fun (i : Fin (k - 1)) (j : Fin (k - 1)) ↦
    let η' : Fin (k - 1 + 1) := η.cast (by omega)
    let c : Fin k := (η'.succAbove j).cast (by omega)
    (y c) ^ i.val * kFallingFact (y c) u (ν.rowLen (i.val + 1) + k - 1 - (i.val + 1))).det

private theorem minorEta_update_eq {k : ℕ} (hk : 1 ≤ k) (x : Fin k → ℂ) (q : ℂ) (u : ℕ → ℂ)
    (ν : YoungDiagram) (η : Fin k) (d : Fin k → ℕ) (a : ℕ) :
    minorEta hk (fun b ↦ x b * q ^ Function.update d η a b) u ν η =
      minorEta hk (fun b ↦ x b * q ^ d b) u ν η := by
  dsimp only [minorEta]; congr 1; ext i j; simp only [Matrix.of_apply]
  have hne :
      ((η.cast (by omega : k = k - 1 + 1)).succAbove j).cast (by omega : k - 1 + 1 = k) ≠ η := by
    intro h
    have h' := congrArg Fin.val h
    have hne' : ((η.cast (by omega : k = k - 1 + 1)).succAbove j).val ≠
        (η.cast (by omega : k = k - 1 + 1)).val :=
      Fin.val_ne_of_ne (Fin.succAbove_ne (η.cast (by omega : k = k - 1 + 1)) j)
    exact hne' h'
  rw [Function.update_of_ne hne]

private theorem shiftedMat_det_eq_of_rowLen_pos {k : ℕ} (y : Fin k → ℂ)
    (u : ℕ → ℂ) {ν : YoungDiagram} (hcol : ν.colLen 0 ≤ k) (hν : 1 ≤ ν.rowLen (k - 1)) :
    (grothendieckAlternantMat k y u (stripFirstRowCol ν)).det =
      (shiftedMat k y u ν).det := by
  congr 1; ext i j; simp only [grothendieckAlternantMat_apply, shiftedMat, Matrix.of_apply]
  by_cases hi : i.val + 1 < k
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hi h), rowLen_stripFirstRowCol]
    have hpos : 1 ≤ ν.rowLen (i.val + 1) :=
      hν.trans (ν.rowLen_anti (i.val + 1) (k - 1) (by omega))
    have hexp : (ν.rowLen (i.val + 1) - 1) + k - 1 - i.val =
        ν.rowLen (i.val + 1) + k - 1 - (i.val + 1) := by omega
    rw [hexp]
  · have hik : i.val = k - 1 := by have := i.isLt; omega
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hi), rowLen_stripFirstRowCol]
    have h0 : ν.rowLen (i.val + 1) = 0 :=
      rowLen_eq_zero_of_colLen_le (hcol.trans (by omega))
    rw [h0, hik]; simp

private theorem kFallingFact_poly_expand (k : ℕ) (u : ℕ → ℂ) :
    ∀ (d m : ℕ), m + d < k →
      ∃ c : Fin k → ℂ, (∀ r : Fin k, r.val ≤ m → c r = 0) ∧
        ∀ z : ℂ, z ^ m * kFallingFact z u d = z ^ m + ∑ r : Fin k, c r * z ^ r.val := by
  intro d; induction d with
  | zero =>
    intro m _; exact ⟨0, fun _ _ ↦ rfl, fun z ↦ by simp [kFallingFact_zero]⟩
  | succ d ih =>
    intro m hmd
    obtain ⟨c₁, hc₁_supp, hc₁_eq⟩ := ih m (by omega)
    obtain ⟨c₂, hc₂_supp, hc₂_eq⟩ := ih (m + 1) (by omega)
    let i₁ : Fin k := ⟨m + 1, by omega⟩
    refine ⟨fun r ↦ c₁ r - (u d)⁻¹ * ((if r = i₁ then 1 else 0) + c₂ r), fun r hr ↦ ?_, ?_⟩
    · have hne : r ≠ i₁ := Fin.ne_of_val_ne (by simp [i₁]; omega)
      simp [hc₁_supp r hr, hc₂_supp r (by omega), hne]
    · intro z
      rw [kFallingFact_succ]
      have h1 := hc₁_eq z; have h2 := hc₂_eq z
      have hsplit : z ^ m * (kFallingFact z u d * (1 - z / u d)) =
          z ^ m * kFallingFact z u d - (u d)⁻¹ * (z ^ (m + 1) * kFallingFact z u d) := by
        rw [pow_succ]; ring
      rw [hsplit, h1, h2]
      have hsum : (∑ r : Fin k, (c₁ r - (u d)⁻¹ * ((if r = i₁ then 1 else 0) + c₂ r)) *
          z ^ r.val) =
          (∑ r : Fin k, c₁ r * z ^ r.val) -
            (u d)⁻¹ * (z ^ (m + 1) + ∑ r : Fin k, c₂ r * z ^ r.val) := by
        have hterm : ∀ r : Fin k,
            (c₁ r - (u d)⁻¹ * ((if r = i₁ then 1 else 0) + c₂ r)) * z ^ r.val =
            c₁ r * z ^ r.val -
              (u d)⁻¹ * ((if r = i₁ then z ^ r.val else 0) + c₂ r * z ^ r.val) :=
          fun r ↦ by split_ifs <;> ring
        simp only [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte, ← Finset.mul_sum]
        rfl
      rw [hsum]; ring

private theorem monom_in_kFallingFact_span (k : ℕ) (u : ℕ → ℂ) (e : Fin k → ℕ)
    (he : ∀ r : Fin k, e r ≤ k - 1 - r.val) :
    ∀ (t m : ℕ), m < k → k - 1 - m ≤ t →
      ∃ α : Fin k → ℂ, (∀ r : Fin k, r.val < m → α r = 0) ∧
        ∀ z : ℂ, z ^ m = ∑ r : Fin k, α r * (z ^ r.val * kFallingFact z u (e r)) := by
  intro t; induction t with
  | zero =>
    intro m hmk ht
    have hm : m = k - 1 := by omega
    let iM : Fin k := ⟨m, hmk⟩
    refine ⟨fun r ↦ if r = iM then 1 else 0, fun r hr ↦ ?_, fun z ↦ ?_⟩
    · have hne : r ≠ iM := Fin.ne_of_val_ne (by simp [iM]; omega)
      simp [hne]
    · simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have hsub : e iM = 0 := by have := he iM; simp only [iM] at *; omega
      simp [iM, hsub, kFallingFact_zero]
  | succ t ih =>
    intro m hmk ht
    let iM : Fin k := ⟨m, hmk⟩
    obtain ⟨c, hc_supp, hc_eq⟩ :=
      kFallingFact_poly_expand k u (e iM) m (by have := he iM; simp only [iM] at *; omega)
    have hrec : ∀ r : Fin k, ∃ β : Fin k → ℂ,
        (∀ q : Fin k, q.val < r.val → β q = 0) ∧ (¬ m < r.val → β = 0) ∧
        ∀ z : ℂ, (if m < r.val then c r else 0) * z ^ r.val =
          ∑ q : Fin k, β q * (z ^ q.val * kFallingFact z u (e q)) := fun r ↦ by
      by_cases hmr : m < r.val
      · obtain ⟨β₀, hβ₀_supp, hβ₀_eq⟩ := ih r.val r.isLt (by omega)
        refine ⟨fun q ↦ c r * β₀ q, fun q hq ↦ by simp [hβ₀_supp q hq],
          fun h ↦ absurd hmr h, fun z ↦ ?_⟩
        simp only [hmr, ↓reduceIte, hβ₀_eq z, Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ ↦ by ring
      · refine ⟨0, fun _ _ ↦ rfl, fun _ ↦ rfl, fun z ↦ by simp [hmr]⟩
    choose β hβ_supp hβ_zero hβ_eq using hrec
    refine ⟨fun q ↦ (if q = iM then 1 else 0) - ∑ r : Fin k, β r q, fun q hq ↦ ?_, fun z ↦ ?_⟩
    · have hne : q ≠ iM := Fin.ne_of_val_ne (by simp [iM]; omega)
      have hzero : ∀ r : Fin k, β r q = 0 := fun r ↦ by
        by_cases hmr : m < r.val
        · exact hβ_supp r q (by omega)
        · simp [hβ_zero r hmr]
      simp [hne, hzero]
    · have hpoly_m := hc_eq z
      have hsplit_c : (∑ r : Fin k, c r * z ^ r.val) =
          ∑ r : Fin k, (if m < r.val then c r else 0) * z ^ r.val := by
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        by_cases hmr : m < r.val
        · simp [hmr]
        · simp [hmr, hc_supp r (by omega)]
      simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]
      have hswap : (∑ q : Fin k, (∑ r : Fin k, β r q) * (z ^ q.val * kFallingFact z u (e q))) =
          ∑ r : Fin k, ∑ q : Fin k, β r q * (z ^ q.val * kFallingFact z u (e q)) := by
        simp_rw [Finset.sum_mul]; exact Finset.sum_comm
      rw [hswap]
      simp_rw [← hβ_eq _ z, ← hsplit_c]
      dsimp only [iM] at hpoly_m ⊢; rw [hpoly_m]; ring

private theorem det_updateRow_add_sum {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (i₀ : Fin n)
    (α : Fin n → ℂ) (S : Finset (Fin n)) (hi₀ : i₀ ∉ S) :
    (M.updateRow i₀ (M i₀ + ∑ r ∈ S, α r • M r)).det = M.det := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert r S hr ihS =>
    have hr_ne : i₀ ≠ r := fun h ↦ hi₀ (h ▸ Finset.mem_insert_self r S)
    have hS' : i₀ ∉ S := fun h ↦ hi₀ (Finset.mem_insert_of_mem h)
    have hupd : M.updateRow i₀ (M i₀ + ∑ x ∈ insert r S, α x • M x) =
        (M.updateRow i₀ (M i₀ + ∑ x ∈ S, α x • M x)).updateRow i₀
          ((M.updateRow i₀ (M i₀ + ∑ x ∈ S, α x • M x)) i₀ +
            (α r) • (M.updateRow i₀ (M i₀ + ∑ x ∈ S, α x • M x)) r) := by
      ext i j; by_cases hi : i = i₀
      · subst hi
        simp [Matrix.updateRow_self, Matrix.updateRow_ne hr_ne.symm, Finset.sum_insert hr]
        ring
      · simp [Matrix.updateRow_ne hi]
    rw [hupd, Matrix.det_updateRow_add_smul_self _ hr_ne, ihS hS']

private theorem shiftedMat_det_toggleRow_succ {k m : ℕ} (y : Fin k → ℂ) (u : ℕ → ℂ)
    (lam : BoxDiagram k m) (ν : BoxDiagram k m) (hν : ν ∈ boxRookStrips k m lam)
    {s : ℕ} (hs1 : 1 ≤ s) (hsk : s < k) (hm1 : 0 + 1 ≤ m)
    (hlam_s : lam.1.rowLen s = 0) (hprev : ∀ (_ : 1 ≤ s), 0 + 1 ≤ lam.1.rowLen (s - 1)) :
    (shiftedMat k y u (toggleRow lam ν hν hm1 hlam_s hprev).1).det =
      (shiftedMat k y u ν.1).det := by
  let ν' := toggleRow lam ν hν hm1 hlam_s hprev
  let iPrev : Fin k := ⟨s - 1, by omega⟩
  have hrook := isRookStrip_iff.mp (mem_boxRookStrips_iff.mp hν)
  have hν_s_le : ν.1.rowLen s ≤ 1 := by have := (hrook s).2.1; omega
  have hν'_s : ν'.1.rowLen s = if ν.1.rowLen s = 0 then 1 else 0 := by
    change (toggleRow lam ν hν hm1 hlam_s hprev).1.rowLen s = _
    rw [rowLen_toggleRow, ite_eq_left_iff.mpr (fun h ↦ absurd hsk h)]; simp
  have hν'_other : ∀ r : ℕ, r ≠ s → ν'.1.rowLen r = ν.1.rowLen r := fun r hr ↦ by
    change (toggleRow lam ν hν hm1 hlam_s hprev).1.rowLen r = ν.1.rowLen r
    rw [rowLen_toggleRow]; split_ifs with hik
    · simp
    · exact (rowLen_eq_zero_of_colLen_le (ν.colLen_zero_le.trans (Nat.not_lt.mp hik))).symm
  have hν_ge_s : ∀ r : ℕ, s ≤ r → ν.1.rowLen (r + 1) = 0 := fun r hr ↦ by
    have hlam_r : lam.1.rowLen r = 0 :=
      le_antisymm ((lam.1.rowLen_anti s r hr).trans hlam_s.le) (Nat.zero_le _)
    have := (hrook r).2.2; omega
  let c : ℂ := if ν.1.rowLen s = 0 then -(u (k - 1 - s))⁻¹ else (u (k - 1 - s))⁻¹
  let e : Fin k → ℕ := fun r ↦ if r.val + 1 < k then k - 1 - (r.val + 1) else 0
  have he : ∀ r : Fin k, e r ≤ k - 1 - r.val := fun r ↦ by dsimp only [e]; split_ifs <;> omega
  obtain ⟨c₀, hc₀_supp, hc₀_eq⟩ := kFallingFact_poly_expand k u (k - 1 - s) s (by omega)
  choose α hα_supp hα_eq using
    fun m : Fin k ↦ monom_in_kFallingFact_span k u e he (k - 1 - m.val) m.val m.isLt le_rfl
  let iS : Fin k := ⟨s, hsk⟩
  let a : Fin k → ℂ := fun m ↦ (if m = iS then 1 else 0) + c₀ m
  let γ : Fin k → ℂ := fun r ↦ ∑ m : Fin k, a m * α m r
  have hγ_supp : ∀ r : Fin k, r.val < s → γ r = 0 := fun r hrs ↦ by
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    by_cases hms : m.val < s
    · have hne : m ≠ iS := Fin.ne_of_val_ne (by simp [iS]; omega)
      simp [a, hne, hc₀_supp m (by omega)]
    · simp [hα_supp m r (by omega)]
  have hγ_eq : ∀ z : ℂ, z ^ s * kFallingFact z u (k - 1 - s) =
      ∑ r : Fin k, γ r * (z ^ r.val * kFallingFact z u (e r)) := fun z ↦ by
    simp only [γ, Finset.sum_mul]
    rw [Finset.sum_comm]
    have hinner : ∀ m : Fin k,
        (∑ r : Fin k, a m * α m r * (z ^ r.val * kFallingFact z u (e r))) =
        a m * z ^ m.val := fun m ↦ by
      rw [hα_eq m z, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ by ring
    simp_rw [hinner]
    simp only [a, add_mul, ite_mul, one_mul, zero_mul, Finset.sum_add_distrib,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    exact hc₀_eq z
  let S : Finset (Fin k) := Finset.univ.filter (fun r : Fin k ↦ s ≤ r.val)
  have hiPrev_notMem : iPrev ∉ S := by simp [S, iPrev]; omega
  have hupd : shiftedMat k y u ν'.1 =
      (shiftedMat k y u ν.1).updateRow iPrev
        ((shiftedMat k y u ν.1) iPrev + ∑ r ∈ S, (c * γ r) • (shiftedMat k y u ν.1) r) := by
    ext i j; by_cases hi : i = iPrev
    · subst hi
      have hiPrev_lt : iPrev.val + 1 < k := by dsimp [iPrev]; omega
      have hiPrev_val : iPrev.val + 1 = s := by dsimp [iPrev]; omega
      have hsum_row : (∑ r ∈ S, (c * γ r) • (shiftedMat k y u ν.1) r) j =
          c * ((y j) ^ s * kFallingFact (y j) u (k - 1 - s)) := by
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        have hsub : (∑ r ∈ S, (c * γ r) * (shiftedMat k y u ν.1 r j)) =
            ∑ r : Fin k, c * (γ r * ((y j) ^ r.val * kFallingFact (y j) u (e r))) := by
          rw [← Finset.sum_subset (Finset.subset_univ S)]
          · refine Finset.sum_congr rfl fun r hr ↦ ?_
            have hrs : s ≤ r.val := (Finset.mem_filter.mp hr).2
            simp only [shiftedMat, Matrix.of_apply, e]
            split_ifs with hrk
            · rw [hν_ge_s r.val hrs]; simp only [Nat.zero_add]; ring
            · have hr_eq : r.val = k - 1 := by have := r.isLt; omega
              rw [hr_eq, kFallingFact_zero]; ring
          · intro r _ hr
            have hrs : r.val < s := by
              by_contra hle; exact hr (Finset.mem_filter.mpr ⟨Finset.mem_univ r, by omega⟩)
            simp [hγ_supp r hrs]
        rw [hsub, ← Finset.mul_sum, ← hγ_eq (y j)]
      rw [Matrix.updateRow_self, Pi.add_apply, hsum_row]
      simp only [shiftedMat, Matrix.of_apply]
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hiPrev_lt h),
        ite_eq_left_iff.mpr (fun h ↦ absurd hiPrev_lt h), hiPrev_val, hν'_s]
      have hexp0 : 0 + k - 1 - s = k - 1 - s := by simp only [Nat.zero_add]
      have hexp1 : 1 + k - 1 - s = (k - 1 - s) + 1 := by omega
      dsimp only [c]
      by_cases hs0 : ν.1.rowLen s = 0
      · simp only [hs0, ↓reduceIte, hexp0, hexp1, kFallingFact_succ]
        rw [← hiPrev_val, pow_succ, div_eq_mul_inv]; ring
      · have hs1' : ν.1.rowLen s = 1 := by omega
        simp only [hs1', one_ne_zero, ↓reduceIte, hexp0, hexp1, kFallingFact_succ]
        rw [← hiPrev_val, pow_succ, div_eq_mul_inv]; ring
    · rw [Matrix.updateRow_ne hi]
      simp only [shiftedMat, Matrix.of_apply]
      split_ifs with hik
      · have hne_s : i.val + 1 ≠ s := fun h ↦ hi (Fin.ext (by simp [iPrev]; omega))
        rw [hν'_other _ hne_s]
      · rfl
  rw [hupd, det_updateRow_add_sum _ iPrev (fun r ↦ c * γ r) S hiPrev_notMem]

private theorem det_vandermonde_kFallingFact (k : ℕ) (y : Fin k → ℂ) (u : ℕ → ℂ)
    (e : Fin k → ℕ) (he : ∀ i : Fin k, e i ≤ k - 1 - i.val) :
    (Matrix.of fun i j : Fin k ↦ (y j) ^ i.val * kFallingFact (y j) u (e i)).det =
      vandermondeAsc k y := by
  rw [vandermondeAsc_eq_det_vandermonde]
  have hstep : ∀ s : ℕ, s ≤ k →
      (Matrix.of fun i j : Fin k ↦
        (y j) ^ i.val * kFallingFact (y j) u (if k - s ≤ i.val then 0 else e i)).det =
      (Matrix.of fun i j : Fin k ↦
        (y j) ^ i.val * kFallingFact (y j) u (e i)).det := by
    intro s hs; induction s with
    | zero =>
      congr 1; ext i j
      have hnot : ¬ (k - 0 ≤ i.val) := by have := i.isLt; omega
      simp only [Matrix.of_apply, hnot, ↓reduceIte]
    | succ s ih =>
      rw [← ih (by omega)]
      let m := k - (s + 1)
      have hmk : m < k := by have := hs; omega
      let iM : Fin k := ⟨m, hmk⟩
      have hiM_val : iM.val = m := rfl
      obtain ⟨c, hc_supp, hc_eq⟩ := kFallingFact_poly_expand k u (e iM) m (by have := he iM; omega)
      let A := Matrix.of fun i j : Fin k ↦
        (y j) ^ i.val * kFallingFact (y j) u (if k - s ≤ i.val then 0 else e i)
      let B := Matrix.of fun i j : Fin k ↦
        (y j) ^ i.val * kFallingFact (y j) u (if k - (s + 1) ≤ i.val then 0 else e i)
      have hB_row : ∀ j : Fin k, B iM j = A iM j - ∑ r ∈ Finset.univ.erase iM, c r * A r j := by
        intro j
        have hnot_s : ¬ (k - s ≤ iM.val) := by dsimp [iM, m]; omega
        have hle_s1 : k - (s + 1) ≤ iM.val := by dsimp [iM, m]; omega
        simp only [B, A, Matrix.of_apply, hnot_s, hle_s1, ↓reduceIte, kFallingFact_zero, mul_one]
        have hsum_erase : (∑ r ∈ Finset.univ.erase iM,
            c r * ((y j) ^ r.val * kFallingFact (y j) u (if k - s ≤ r.val then 0 else e r))) =
            ∑ r : Fin k, c r * (y j) ^ r.val := by
          rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.erase iM))]
          · refine Finset.sum_congr rfl fun r hr ↦ ?_
            have hne : r ≠ iM := (Finset.mem_erase.mp hr).1
            by_cases hgt : m < r.val
            · have hks : k - s ≤ r.val := by omega
              simp [hks, kFallingFact_zero]
            · have hle : r.val ≤ m := by omega
              simp [hc_supp r hle]
          · intro r _ hr
            have hreq : r = iM := by
              by_contra hne; exact hr (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ r⟩)
            subst hreq; simp [hc_supp iM le_rfl]
        rw [hsum_erase, hc_eq (y j)]; ring
      have hBA : B = A.updateRow iM (A iM + ∑ r ∈ Finset.univ.erase iM, (-c r) • A r) := by
        ext i j; by_cases hi : i = iM
        · subst hi
          simp only [Matrix.updateRow_self, Pi.add_apply, Finset.sum_apply, Pi.smul_apply,
            smul_eq_mul, neg_mul, Finset.sum_neg_distrib, ← sub_eq_add_neg]
          exact hB_row j
        · rw [Matrix.updateRow_ne hi]
          simp only [B, A, Matrix.of_apply]
          have hne_m : i.val ≠ m := fun h ↦ hi (Fin.ext h)
          have hiff : k - (s + 1) ≤ i.val ↔ k - s ≤ i.val := by omega
          simp only [hiff]
      rw [show (Matrix.of fun i j : Fin k ↦
          (y j) ^ i.val * kFallingFact (y j) u (if k - (s + 1) ≤ i.val then 0 else e i)) = B
        from rfl, hBA, det_updateRow_add_sum A iM (fun r ↦ -c r) (Finset.univ.erase iM)
          (Finset.notMem_erase _ _)]
  have hfull := hstep k le_rfl
  simp only [Nat.sub_self, Nat.zero_le, ↓reduceIte, kFallingFact_zero, mul_one] at hfull
  rw [← hfull, ← Matrix.det_transpose]; congr 1

private theorem sum_boxRookStrips_stripFirstRowCol_eq_shiftedDet {k n : ℕ} (hk1 : 1 ≤ k)
    (y : Fin k → ℂ) (u : ℕ → ℂ) (hyinj : Function.Injective y)
    (lam : BoxDiagram k (n - k)) :
    (∑ ν ∈ boxRookStrips k (n - k) lam,
      (-1 : ℂ) ^ (ν.1.card - lam.1.card) *
        evalDoubleGrothendieck k (stripFirstRowCol ν.1) y u) =
    ∑ ν ∈ boxRookStrips k (n - k) lam,
      (-1 : ℂ) ^ (ν.1.card - lam.1.card) * ((shiftedMat k y u ν.1).det / vandermondeAsc k y) := by
  by_cases hlast : 1 ≤ lam.1.rowLen (k - 1)
  · refine Finset.sum_congr rfl fun ν hν ↦ ?_
    have hν_last : 1 ≤ ν.1.rowLen (k - 1) :=
      hlast.trans (isRookStrip_iff.mp (mem_boxRookStrips_iff.mp hν) (k - 1)).1
    rw [evalDoubleGrothendieck_eq_det_div k _ hyinj u,
      shiftedMat_det_eq_of_rowLen_pos y u ν.colLen_zero_le hν_last]
  · by_cases hrow0 : lam.1.rowLen 0 = 0
    · refine Finset.sum_congr rfl fun ν hν ↦ ?_
      have hrook := isRookStrip_iff.mp (mem_boxRookStrips_iff.mp hν)
      have hstrip_bot : stripFirstRowCol ν.1 = ⊥ := rowLen_injective (funext fun i ↦ by
        rw [rowLen_stripFirstRowCol]; have := (hrook i).2.2
        have hlam_i : lam.1.rowLen i = 0 :=
          le_antisymm ((lam.1.rowLen_anti 0 i (Nat.zero_le _)).trans hrow0.le) (Nat.zero_le _)
        simp; omega)
      have hshift_bot : shiftedMat k y u ν.1 = shiftedMat k y u ⊥ := by
        ext i j; simp only [shiftedMat, Matrix.of_apply]; split_ifs with hik
        · have := (hrook i.val).2.2
          have hlam_i : lam.1.rowLen i.val = 0 :=
            le_antisymm ((lam.1.rowLen_anti 0 i.val (Nat.zero_le _)).trans hrow0.le) (Nat.zero_le _)
          have hν_i1 : ν.1.rowLen (i.val + 1) = 0 := by omega
          simp [hν_i1]
        · rfl
      rw [hstrip_bot, hshift_bot, evalDoubleGrothendieck_eq_det_div k _ hyinj u]
      have hbot1 :
          (grothendieckAlternantMat k y u ⊥).det = vandermondeAsc k y := by
        have h := det_vandermonde_kFallingFact k y u
          (fun i : Fin k ↦ k - 1 - i.val) (fun _ ↦ le_rfl)
        rw [← h]; congr 1; ext i j
        simp [grothendieckAlternantMat_apply]
      have hbot2 : (shiftedMat k y u ⊥).det = vandermondeAsc k y := by
        have h := det_vandermonde_kFallingFact k y u
          (fun i : Fin k ↦ if i.val + 1 < k then k - 2 - i.val else 0)
          (fun i ↦ by split_ifs <;> omega)
        rw [← h]; congr 1; ext i j
        simp only [shiftedMat, YoungDiagram.rowLen_bot, Matrix.of_apply]
        split_ifs with hik
        · have hexp : 0 + k - 1 - (i.val + 1) = k - 2 - i.val := by omega
          rw [hexp]
        · have hik' : i.val = k - 1 := by have := i.isLt; omega
          simp [hik']
      rw [hbot1, hbot2]
    · have hm1 : 0 + 1 ≤ n - k := by have := lam.rowLen_le 0; omega
      have hex : ∃ r < k, lam.1.rowLen r = 0 := ⟨k - 1, by omega, by omega⟩
      let s := Nat.find hex
      have hs_spec : s < k ∧ lam.1.rowLen s = 0 := Nat.find_spec hex
      have hs1 : 1 ≤ s := by
        by_contra h0; exact hrow0 ((by omega : s = 0) ▸ hs_spec.2)
      have hprev : ∀ (_ : 1 ≤ s), 0 + 1 ≤ lam.1.rowLen (s - 1) := fun _ ↦ by
        by_contra h0; exact Nat.find_min hex (by omega : s - 1 < s) ⟨by omega, by omega⟩
      have h1 := sum_boxRookStrips_involution (K := ℂ) lam hs_spec.1 hm1 hs_spec.2 hprev
        (fun ν ↦ evalDoubleGrothendieck k (stripFirstRowCol ν.1) y u) fun ν hν ↦ by
          congr 1; have hrook_s := isRookStrip_iff.mp (mem_boxRookStrips_iff.mp hν) s
          have hνs : ν.1.rowLen s ≤ 1 := by
            have := hrook_s.2.1; have := hs_spec.2; omega
          refine rowLen_injective (funext fun i ↦ ?_)
          rw [rowLen_stripFirstRowCol, rowLen_stripFirstRowCol, rowLen_toggleRow]
          by_cases hik : i + 1 < k
          · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hik h)]
            by_cases his : i + 1 = s
            · rw [his]; simp only [↓reduceIte]; split_ifs <;> omega
            · simp [his]
          · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hik)]
            have h0 : ν.1.rowLen (i + 1) = 0 :=
              rowLen_eq_zero_of_colLen_le (ν.colLen_zero_le.trans (Nat.not_lt.mp hik))
            omega
      have h2 := sum_boxRookStrips_involution (K := ℂ) lam hs_spec.1 hm1 hs_spec.2 hprev
        (fun ν ↦ (shiftedMat k y u ν.1).det / vandermondeAsc k y) fun ν hν ↦ by
          rw [shiftedMat_det_toggleRow_succ y u lam ν hν hs1 hs_spec.1 hm1 hs_spec.2 hprev]
      simpa only [smul_eq_mul] using h1.trans h2.symm

private theorem evalDoubleGrothendieck_extendFirstRow_sub_shiftedDet {k n : ℕ} (hk1 : 1 ≤ k)
    (hk : k ≤ n) (y : Fin k → ℂ) (u : ℕ → ℂ) (z : ℂ) (hy0 : ∀ b, y b ≠ 0)
    (hyinj : Function.Injective y) {ν : YoungDiagram} (hν0 : ν.rowLen 0 = n - k) :
    z * ((shiftedMat k y u ν).det / vandermondeAsc k y) -
        evalDoubleGrothendieck k (extendFirstRow k ν) y u =
      -(vandermondeAsc k y)⁻¹ *
        ∑ η : Fin k, (-1 : ℂ) ^ η.val * minorEta hk1 y u ν η *
          (kFallingFact (y η) u n * (∏ m ∈ Finset.univ.erase η, y m) - z * (-y η) ^ (k - 1)) := by
  have hvan : vandermondeAsc k y ≠ 0 := vandermondeAsc_ne_zero_of_injective hyinj
  apply mul_right_cancel₀ hvan
  rw [evalDoubleGrothendieck_eq_det_div k _ hyinj u, sub_mul, mul_assoc z,
    div_mul_cancel₀ _ hvan, div_mul_cancel₀ _ hvan,
    mul_right_comm (-(vandermondeAsc k y)⁻¹), neg_mul, inv_mul_cancel₀ hvan, neg_one_mul]
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  let M_ext : Matrix (Fin (k' + 1)) (Fin (k' + 1)) ℂ := Matrix.of fun i j ↦
    Fin.cases
      (kFallingFact (y j) u n * ∏ m ∈ Finset.univ.erase j, y m)
      (fun i' ↦ (y j) ^ i'.val *
        kFallingFact (y j) u (ν.rowLen (i'.val + 1) + (k' + 1) - 1 - (i'.val + 1))) i
  let M_sh : Matrix (Fin (k' + 1)) (Fin (k' + 1)) ℂ := Matrix.of fun i j ↦
    Fin.cases
      (z * (-y j) ^ k')
      (fun i' ↦ (y j) ^ i'.val *
        kFallingFact (y j) u (ν.rowLen (i'.val + 1) + (k' + 1) - 1 - (i'.val + 1))) i
  have hdet_ext :
      (grothendieckAlternantMat (k' + 1) y u (extendFirstRow (k' + 1) ν)).det =
      M_ext.det := by
    let P : ℂ := ∏ m : Fin (k' + 1), y m
    have hP : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun m _ ↦ hy0 m
    let B := grothendieckAlternantMat (k' + 1) y u (extendFirstRow (k' + 1) ν)
    let A := B.updateRow 0 (P • B 0)
    have hA_det : A.det = P * B.det := by
      rw [Matrix.det_updateRow_smul, Matrix.updateRow_eq_self]
    have hcol : M_ext.transpose = Matrix.of fun j i ↦ (y j)⁻¹ * A.transpose j i := by
      ext j i; refine Fin.cases ?_ (fun i' ↦ ?_) i
      · simp only [M_ext, A, B, grothendieckAlternantMat_apply, Matrix.transpose_apply,
          Matrix.of_apply, Fin.cases_zero, Matrix.updateRow_self, Pi.smul_apply, smul_eq_mul,
          rowLen_extendFirstRow, Nat.zero_lt_succ, ↓reduceIte, Fin.val_zero, pow_zero, one_mul,
          Nat.sub_zero]
        dsimp only [P]
        rw [hν0, ← Finset.mul_prod_erase Finset.univ y (Finset.mem_univ j),
          mul_assoc (y j), inv_mul_cancel_left₀ (hy0 j), mul_comm]
        congr 2; omega
      · have hlt' : i'.val + 1 < k' + 1 := i'.succ.isLt
        simp only [M_ext, A, B, grothendieckAlternantMat_apply, Matrix.transpose_apply,
          Matrix.of_apply, Fin.cases_succ, Matrix.updateRow_ne (Fin.succ_ne_zero i'),
          rowLen_extendFirstRow, hlt', ↓reduceIte, Fin.val_succ, Nat.add_eq_zero_iff,
          one_ne_zero, and_false, pow_succ']
        rw [mul_assoc (y j), inv_mul_cancel_left₀ (hy0 j)]
    rw [← Matrix.det_transpose M_ext, hcol, Matrix.det_mul_column, Matrix.det_transpose, hA_det,
      Finset.prod_inv_distrib]
    dsimp only [P, B]; rw [inv_mul_cancel_left₀ hP]
  have hdet_sh : z * (shiftedMat (k' + 1) y u ν).det = M_sh.det := by
    let σ := (Fin.last k').cycleRange.symm
    have hperm : (shiftedMat (k' + 1) y u ν).submatrix σ id =
        Matrix.of fun i j : Fin (k' + 1) ↦
          Fin.cases
            ((y j) ^ k')
            (fun i' ↦ (y j) ^ i'.val *
              kFallingFact (y j) u (ν.rowLen (i'.val + 1) + (k' + 1) - 1 - (i'.val + 1))) i := by
      ext i j; refine Fin.cases ?_ (fun i' ↦ ?_) i
      · simp [σ, shiftedMat]
      · cases k' with
        | zero => exact Fin.elim0 i'
        | succ k'' =>
          have hsub1 : i'.succ - 1 = i'.castSucc := by
            apply sub_eq_of_eq_add; ext
            simp only [Fin.val_add, Fin.val_castSucc, Fin.val_one, Fin.val_succ]
            exact (Nat.mod_eq_of_lt i'.succ.isLt).symm
          have hval : (σ i'.succ).val = i'.val := by simp [σ, hsub1]
          have hnot : ¬ k'' < i'.val := by omega
          simp [shiftedMat, Matrix.submatrix_apply, hval, hnot]
    have hdet_perm : ((shiftedMat (k' + 1) y u ν).submatrix σ id).det =
        (-1 : ℂ) ^ k' * (shiftedMat (k' + 1) y u ν).det := by
      rw [Matrix.det_permute]; simp [σ]
    have hMsh_upd : M_sh = ((shiftedMat (k' + 1) y u ν).submatrix σ id).updateRow 0
        ((z * (-1 : ℂ) ^ k') • ((shiftedMat (k' + 1) y u ν).submatrix σ id) 0) := by
      ext i j; refine Fin.cases ?_ (fun i' ↦ ?_) i
      · simp only [M_sh, hperm, Matrix.of_apply, Fin.cases_zero, Matrix.updateRow_self,
          Pi.smul_apply, smul_eq_mul]
        rw [neg_pow]; ring
      · simp only [M_sh, hperm, Matrix.of_apply, Fin.cases_succ,
          Matrix.updateRow_ne (Fin.succ_ne_zero i')]
    rw [hMsh_upd, Matrix.det_updateRow_smul, Matrix.updateRow_eq_self, hdet_perm]
    have hsign : (-1 : ℂ) ^ k' * (-1 : ℂ) ^ k' = 1 := by
      rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
    calc
      z * (shiftedMat (k' + 1) y u ν).det
        = z * (((-1 : ℂ) ^ k' * (-1 : ℂ) ^ k') * (shiftedMat (k' + 1) y u ν).det) := by
            rw [hsign, one_mul]
      _ = _ := by ring
  let M_diff : Matrix (Fin (k' + 1)) (Fin (k' + 1)) ℂ := M_ext.updateRow 0 (M_ext 0 - M_sh 0)
  have hM_sh_upd : M_sh = M_ext.updateRow 0 (M_sh 0) := by
    ext i j; refine Fin.cases ?_ (fun i' ↦ ?_) i <;> simp [M_sh, M_ext]
  have hM_ext_upd : M_ext = M_ext.updateRow 0 (M_ext 0) := by
    ext i j; refine Fin.cases ?_ (fun i' ↦ ?_) i <;> simp [M_ext]
  have hdiff_det : M_sh.det - M_ext.det = -M_diff.det := by
    have h1 : M_ext.det = M_diff.det + M_sh.det := by
      rw [hM_ext_upd, show M_ext 0 = (M_ext 0 - M_sh 0) + M_sh 0 by abel,
        Matrix.det_updateRow_add, ← hM_sh_upd]
    calc
      M_sh.det - M_ext.det = M_sh.det - (M_diff.det + M_sh.det) := by rw [h1]
      _ = -M_diff.det := by ring
  rw [hdet_sh, hdet_ext, hdiff_det]; congr 1
  rw [Matrix.det_succ_row_zero M_diff]
  refine Finset.sum_congr rfl fun η _ ↦ ?_
  have hminor : (M_diff.submatrix Fin.succ η.succAbove).det = minorEta hk1 y u ν η := rfl
  simp only [M_diff, Matrix.updateRow_self, Pi.sub_apply, M_ext, M_sh, Matrix.of_apply,
    Fin.cases_zero, hminor, Nat.succ_sub_one]; ring

private theorem int_tri_succ (m : ℤ) : (m + 1) * (m + 1 - 1) / 2 = m * (m - 1) / 2 + m := by
  have h : (m + 1) * (m + 1 - 1) = m * (m - 1) + m * 2 := by ring
  rw [h, Int.add_mul_ediv_right _ _ (by decide)]

private theorem weightW_update_succ (k : ℕ) {x : Fin k → ℂ} (hx0 : ∀ i, x i ≠ 0)
    {q : ℂ} (hq0 : q ≠ 0) (d : Fin k → ℕ) (η : Fin k) :
    weightW k x q (Function.update d η (d η + 1)) *
        (∏ m ∈ Finset.univ.erase η, (x m * q ^ Function.update d η (d η + 1) m)) =
      weightW k x q d * (-x η * q ^ d η) ^ (k - 1) := by
  let d₁ := Function.update d η (d η + 1)
  have herase_prod : (∏ m ∈ Finset.univ.erase η, (x m * q ^ d₁ m)) =
      (∏ i ∈ Finset.Iio η, (x i * q ^ d i)) * (∏ j ∈ Finset.Ioi η, (x j * q ^ d j)) := by
    have hunion : Finset.univ.erase η = Finset.Iio η ∪ Finset.Ioi η := by
      ext m; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
        Finset.mem_Iio, Finset.mem_Ioi]; exact ne_iff_lt_or_gt
    rw [hunion, Finset.prod_union (Finset.disjoint_left.mpr fun m hm1 hm2 ↦
      (Finset.mem_Iio.mp hm1).not_gt (Finset.mem_Ioi.mp hm2))]
    congr 1
    · exact Finset.prod_congr rfl fun i hi ↦ by simp [d₁, (Finset.mem_Iio.mp hi).ne]
    · exact Finset.prod_congr rfl fun j hj ↦ by simp [d₁, (Finset.mem_Ioi.mp hj).ne']
  let term (e : Fin k → ℕ) (i j : Fin k) : ℂ :=
    (x j - x i)⁻¹ * (-x j / x i) ^ ((e j : ℤ) - (e i : ℤ)) *
      q ^ (((e j : ℤ) - (e i : ℤ)) * ((e j : ℤ) - (e i : ℤ) - 1) / 2 - (e i : ℤ))
  have hW_split : ∀ e : Fin k → ℕ,
      weightW k x q e =
        (∏ i ∈ Finset.Iio η, term e i η) *
        (∏ j ∈ Finset.Ioi η, term e η j) *
        (∏ i ∈ Finset.univ.erase η, ∏ j ∈ (Finset.Ioi i).erase η, term e i j) := fun e ↦ by
    change (∏ i : Fin k, ∏ j ∈ Finset.Ioi i, term e i j) = _
    rw [← Finset.mul_prod_erase Finset.univ (fun i : Fin k ↦ ∏ j ∈ Finset.Ioi i, term e i j)
      (Finset.mem_univ η)]
    have hrest :
        (∏ i ∈ Finset.univ.erase η, ∏ j ∈ Finset.Ioi i, term e i j) =
        (∏ i ∈ Finset.Iio η, term e i η) *
          (∏ i ∈ Finset.univ.erase η, ∏ j ∈ (Finset.Ioi i).erase η, term e i j) := by
      have hfactor : ∀ i ∈ Finset.univ.erase η,
          (∏ j ∈ Finset.Ioi i, term e i j) =
            (if i < η then term e i η else 1) * (∏ j ∈ (Finset.Ioi i).erase η, term e i j) := by
        intro i _; by_cases hi : i < η
        · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hi h),
            ← Finset.mul_prod_erase (Finset.Ioi i) (fun j ↦ term e i j) (Finset.mem_Ioi.mpr hi)]
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hi), one_mul,
            Finset.erase_eq_of_notMem (by simp [hi])]
      rw [Finset.prod_congr rfl hfactor, Finset.prod_mul_distrib]; congr 1
      rw [← Finset.prod_filter]; congr 1; ext i
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_Iio]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.ne, h⟩⟩
    rw [hrest]; ring
  have hother :
      (∏ i ∈ Finset.univ.erase η, ∏ j ∈ (Finset.Ioi i).erase η, term d₁ i j) =
      ∏ i ∈ Finset.univ.erase η, ∏ j ∈ (Finset.Ioi i).erase η, term d i j :=
    Finset.prod_congr rfl fun i hi ↦ Finset.prod_congr rfl fun j hj ↦ by
      simp [term, d₁, (Finset.mem_erase.mp hi).1, (Finset.mem_erase.mp hj).1]
  have hleft :
      (∏ i ∈ Finset.Iio η, term d₁ i η) * (∏ i ∈ Finset.Iio η, (x i * q ^ d i)) =
      (∏ i ∈ Finset.Iio η, term d i η) * (-x η * q ^ d η) ^ (Finset.Iio η).card := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hi' : i ≠ η := (Finset.mem_Iio.mp hi).ne
    let m : ℤ := (d η : ℤ) - (d i : ℤ)
    have hd1_i : (d₁ i : ℤ) = (d i : ℤ) := by simp [d₁, hi']
    have hdiff : (d₁ η : ℤ) - (d₁ i : ℤ) = m + 1 := by simp [d₁, hi', m]; omega
    have hqexp : ((m + 1) * (m + 1 - 1) / 2 - (d₁ i : ℤ)) =
        (m * (m - 1) / 2 - (d i : ℤ)) + m := by rw [hd1_i, int_tri_succ m]; ring
    have hbase : -x η / x i ≠ 0 := div_ne_zero (neg_ne_zero.mpr (hx0 η)) (hx0 i)
    dsimp only [term]
    rw [hdiff, hqexp, zpow_add_one₀ hbase, zpow_add₀ hq0]
    have hcancel : (-x η / x i) * q ^ m * (x i * q ^ d i) = -x η * q ^ d η := by
      dsimp only [m]; rw [zpow_sub₀ hq0, zpow_natCast, zpow_natCast]
      field_simp [hx0 i, pow_ne_zero _ hq0]
    calc
      (x η - x i)⁻¹ * ((-x η / x i) ^ m * (-x η / x i)) *
          (q ^ (m * (m - 1) / 2 - (d i : ℤ)) * q ^ m) * (x i * q ^ d i)
        = (x η - x i)⁻¹ * (-x η / x i) ^ m * q ^ (m * (m - 1) / 2 - (d i : ℤ)) *
            ((-x η / x i) * q ^ m * (x i * q ^ d i)) := by ring
      _ = _ := by rw [hcancel]
  have hright :
      (∏ j ∈ Finset.Ioi η, term d₁ η j) * (∏ j ∈ Finset.Ioi η, (x j * q ^ d j)) =
      (∏ j ∈ Finset.Ioi η, term d η j) * (-x η * q ^ d η) ^ (Finset.Ioi η).card := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hj' : j ≠ η := (Finset.mem_Ioi.mp hj).ne'
    let m : ℤ := (d j : ℤ) - (d η : ℤ)
    have hdiff : (d₁ j : ℤ) - (d₁ η : ℤ) = m - 1 := by simp [d₁, hj', m]; omega
    have htri := int_tri_succ (m - 1); rw [sub_add_cancel] at htri
    have hqexp : ((m - 1) * (m - 1 - 1) / 2 - (d₁ η : ℤ)) =
        (m * (m - 1) / 2 - (d η : ℤ)) - m := by simp [d₁, htri]; ring
    have hbase : -x j / x η ≠ 0 := div_ne_zero (neg_ne_zero.mpr (hx0 j)) (hx0 η)
    dsimp only [term]
    rw [hdiff, hqexp, zpow_sub_one₀ hbase, zpow_sub₀ hq0]
    have hcancel : (-x j / x η)⁻¹ * (q ^ m)⁻¹ * (x j * q ^ d j) = -x η * q ^ d η := by
      dsimp only [m]; rw [zpow_sub₀ hq0, zpow_natCast, zpow_natCast]
      field_simp [hx0 j, hx0 η, pow_ne_zero _ hq0]
    calc
      (x j - x η)⁻¹ * ((-x j / x η) ^ m * (-x j / x η)⁻¹) *
          (q ^ (m * (m - 1) / 2 - (d η : ℤ)) * (q ^ m)⁻¹) * (x j * q ^ d j)
        = (x j - x η)⁻¹ * (-x j / x η) ^ m * q ^ (m * (m - 1) / 2 - (d η : ℤ)) *
            ((-x j / x η)⁻¹ * (q ^ m)⁻¹ * (x j * q ^ d j)) := by ring
      _ = _ := by rw [hcancel]
  have hcards : (Finset.Iio η).card + (Finset.Ioi η).card = k - 1 := by
    have hunion : Finset.Iio η ∪ Finset.Ioi η = Finset.univ.erase η := by
      ext m; simp only [Finset.mem_union, Finset.mem_Iio, Finset.mem_Ioi, Finset.mem_erase,
        Finset.mem_univ, and_true]; exact ne_iff_lt_or_gt.symm
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun m hm1 hm2 ↦
      (Finset.mem_Iio.mp hm1).not_gt (Finset.mem_Ioi.mp hm2)), hunion,
      Finset.card_erase_of_mem (Finset.mem_univ η), Finset.card_univ, Fintype.card_fin]
  rw [hW_split d₁, hW_split d, herase_prod, hother]
  calc
    (∏ i ∈ Finset.Iio η, term d₁ i η) * (∏ j ∈ Finset.Ioi η, term d₁ η j) *
        (∏ i ∈ Finset.univ.erase η, ∏ j ∈ (Finset.Ioi i).erase η, term d i j) *
        ((∏ i ∈ Finset.Iio η, (x i * q ^ d i)) * (∏ j ∈ Finset.Ioi η, (x j * q ^ d j)))
      = ((∏ i ∈ Finset.Iio η, term d₁ i η) * (∏ i ∈ Finset.Iio η, (x i * q ^ d i))) *
        ((∏ j ∈ Finset.Ioi η, term d₁ η j) * (∏ j ∈ Finset.Ioi η, (x j * q ^ d j))) *
        (∏ i ∈ Finset.univ.erase η, ∏ j ∈ (Finset.Ioi i).erase η, term d i j) := by ring
    _ = (∏ i ∈ Finset.Iio η, term d i η) * (∏ j ∈ Finset.Ioi η, term d η j) *
        (∏ i ∈ Finset.univ.erase η, ∏ j ∈ (Finset.Ioi i).erase η, term d i j) *
        (-x η * q ^ d η) ^ ((Finset.Iio η).card + (Finset.Ioi η).card) := by
      rw [hleft, hright, pow_add]; ring
    _ = _ := by rw [hcards]

/-! ### Equivariant QDE solution (`Theorem \ref{mainthm}`) -/

/-- The `q`-Pochhammer kernel `Φ(x, u)` (`Theorem \ref{mainthm}`). -/
noncomputable def phiKernel (k n : ℕ) (x : Fin k → ℂ) (u : ℕ → ℂ) (q : ℂ) : ℂ :=
  (∏ b : Fin k, ∏ l : Fin n, qPochhammerInf (x b / u l.val) q) /
    (∏ b : Fin k, ∏ c : Fin k, qPochhammerInf (x b / x c) q)

/-- The finite set of `k`-tuples `d : Fin k → ℕ` with total degree `∑ b, d b = N`. -/
private def degTuples (k N : ℕ) : Finset (Fin k → ℕ) :=
  (Fintype.piFinset fun _ : Fin k ↦ Finset.range (N + 1)).filter (fun d ↦ ∑ b : Fin k, d b = N)

private theorem mem_degTuples {k N : ℕ} {d : Fin k → ℕ} :
    d ∈ degTuples k N ↔ ∑ b : Fin k, d b = N := by
  simp only [degTuples, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    and_iff_right_iff_imp]
  intro hsum b
  have hle : d b ≤ ∑ c : Fin k, d c :=
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ b)
  omega

/-- The `z^N`-coefficient of the formal power series solution `Ψ_lam(x, z)`. -/
noncomputable def qkSolCoeff (k n : ℕ) (x : Fin k → ℂ) (u : ℕ → ℂ) (q : ℂ)
    (lam : YoungDiagram) (N : ℕ) : ℂ :=
  ∑ d ∈ degTuples k N,
    phiKernel k n (fun b ↦ x b * q ^ d b) u q *
      evalDoubleGrothendieck k lam (fun b ↦ x b * q ^ d b) u

/-- Formal power series solution `Ψ_lam(x, z) ∈ ℂ[[z]]` to the quantum difference equation
(`Theorem \ref{mainthm}`). -/
noncomputable def qkSolSeries (k n : ℕ) (x : Fin k → ℂ) (u : ℕ → ℂ) (q : ℂ)
    (lam : YoungDiagram) : PowerSeries ℂ :=
  PowerSeries.mk (qkSolCoeff k n x u q lam)

/-- The `q`-shift operator `Ψ(z) ↦ Ψ(q z)` sending `∑_N a_N z^N` to `∑_N a_N q^N z^N`. -/
noncomputable def qShiftSeries (q : ℂ) (F : PowerSeries ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun N ↦ q ^ N * PowerSeries.coeff N F

/-- Action of the quantum multiplication operator `M(z)` on a `YoungDiagram`-indexed family of
formal power series (`Proposition \ref{kpieri}` and `Theorem \ref{mainthm}`). -/
noncomputable def qkMOperatorSeries (k n : ℕ) (hk : k ≤ n) (u : ℕ → ℂ)
    (Ψ : YoungDiagram → PowerSeries ℂ) (lam : BoxDiagram k (n - k)) : PowerSeries ℂ :=
  (∏ i : Fin k, u (subsetEmb hk lam i).val) •
    ∑ ν ∈ boxRookStrips k (n - k) lam,
      (-1 : ℂ) ^ (ν.1.card - lam.1.card) •
        (Ψ ν.1 - PowerSeries.X * Ψ (qkStripFirstRowCol ν).1)

private theorem kFallingFact_eq_of_u_agree (x : ℂ) {u u' : ℕ → ℂ} {b n : ℕ}
    (hb : b ≤ n) (hu : ∀ m < n, u' m = u m) :
    kFallingFact x u b = kFallingFact x u' b := by
  induction b with
  | zero => simp [kFallingFact_zero]
  | succ b ih =>
    simp only [kFallingFact_succ, ih (by omega), hu b (by omega)]

private theorem kFallingFact_eq_zero_of_eq_u {x : ℂ} {u : ℕ → ℂ} {n m : ℕ}
    (hm : m < n) (hx : x = u m) (hu : u m ≠ 0) : kFallingFact x u n = 0 := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [kFallingFact_succ]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt | rfl
    · rw [ih hlt, zero_mul]
    · rw [hx, div_self hu, sub_self, mul_zero]

private theorem qPoch_prod_mul_kFallingFact (z : ℂ) (u : ℕ → ℂ) {q : ℂ} (hq : ‖q‖ < 1) (n : ℕ) :
    (∏ l : Fin n, qPochhammerInf ((z * q) / u l.val) q) * kFallingFact (z * q) u n =
      ∏ l : Fin n, qPochhammerInf (z / u l.val) q := by
  induction n with
  | zero => simp [kFallingFact_zero]
  | succ n ih =>
    rw [Fin.prod_univ_castSucc, kFallingFact_succ]
    conv_rhs => rw [Fin.prod_univ_castSucc]
    have hstep : qPochhammerInf ((z * q) / u n) q * (1 - (z * q) / u n) =
        qPochhammerInf (z / u n) q := by
      have harg : (z * q) / u n = (z / u n) * q := by ring
      rw [mul_comm, harg, qPochhammerInf_mul_one_sub _ hq]
    calc
      ((∏ i : Fin n, qPochhammerInf ((z * q) / u i.val) q) *
          qPochhammerInf ((z * q) / u n) q) *
          (kFallingFact (z * q) u n * (1 - (z * q) / u n))
        = ((∏ i : Fin n, qPochhammerInf ((z * q) / u i.val) q) *
            kFallingFact (z * q) u n) *
            (qPochhammerInf ((z * q) / u n) q * (1 - (z * q) / u n)) := by ring
      _ = _ := by rw [ih, hstep]; rfl

private theorem phiKernel_div_vandermondeAsc {k n : ℕ} {x : Fin k → ℂ} {u : ℕ → ℂ} {q : ℂ}
    (hx0 : ∀ b : Fin k, x b ≠ 0) (hxinj : Function.Injective x) (hq : ‖q‖ < 1) (hq0 : q ≠ 0)
    (d : Fin k → ℕ)
    (hdenom : ∀ b c : Fin k, ∀ a : ℕ,
      ((x b * q ^ d b) / (x c * q ^ d c)) * q ^ (a + 1) ≠ 1) :
    phiKernel k n (fun b ↦ x b * q ^ d b) u q *
        (vandermondeAsc k (fun b ↦ x b * q ^ d b))⁻¹ =
      (∏ b : Fin k, ∏ c : Fin k, qPochhammerInf (x b / x c) q)⁻¹ * weightW k x q d *
        ∏ b : Fin k, ∏ l : Fin n, qPochhammerInf ((x b * q ^ d b) / u l.val) q := by
  have hpoch := prod_sub_eq_inv_weightW_mul_qPochhammer k hx0 hxinj hq hq0 d hdenom
  rw [vandermondeAsc_eq_det_vandermonde, Matrix.det_vandermonde, hpoch, mul_inv, inv_inv]
  dsimp only [phiKernel]
  have hden_ne :
      (∏ b : Fin k, ∏ c : Fin k,
        qPochhammerInf ((x b * q ^ d b) / (x c * q ^ d c)) q) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun b _ ↦ Finset.prod_ne_zero_iff.mpr fun c _ ↦
      qPochhammerInf_ne_zero hq fun a ↦ hdenom b c a
  have hprod_div :
      (∏ b : Fin k, ∏ c : Fin k,
        qPochhammerInf (x b / x c) q /
          qPochhammerInf ((x b * q ^ d b) / (x c * q ^ d c)) q) =
      (∏ b : Fin k, ∏ c : Fin k, qPochhammerInf (x b / x c) q) *
        (∏ b : Fin k, ∏ c : Fin k,
          qPochhammerInf ((x b * q ^ d b) / (x c * q ^ d c)) q)⁻¹ := by
    simp_rw [div_eq_mul_inv, Finset.prod_mul_distrib, Finset.prod_inv_distrib]
  rw [hprod_div, mul_inv, inv_inv, div_eq_mul_inv]
  calc
    (∏ b : Fin k, ∏ l : Fin n, qPochhammerInf ((x b * q ^ d b) / u l.val) q) *
        (∏ b : Fin k, ∏ c : Fin k,
          qPochhammerInf ((x b * q ^ d b) / (x c * q ^ d c)) q)⁻¹ *
        (weightW k x q d *
          ((∏ b : Fin k, ∏ c : Fin k, qPochhammerInf (x b / x c) q)⁻¹ *
            ∏ b : Fin k, ∏ c : Fin k,
              qPochhammerInf ((x b * q ^ d b) / (x c * q ^ d c)) q))
      = (∏ b : Fin k, ∏ c : Fin k, qPochhammerInf (x b / x c) q)⁻¹ * weightW k x q d *
          (∏ b : Fin k, ∏ l : Fin n, qPochhammerInf ((x b * q ^ d b) / u l.val) q) *
          ((∏ b : Fin k, ∏ c : Fin k,
            qPochhammerInf ((x b * q ^ d b) / (x c * q ^ d c)) q)⁻¹ *
            ∏ b : Fin k, ∏ c : Fin k,
              qPochhammerInf ((x b * q ^ d b) / (x c * q ^ d c)) q) := by ring
    _ = _ := by rw [inv_mul_cancel₀ hden_ne, mul_one]

private theorem sum_telescoping_eta {k n : ℕ} (hk1 : 1 ≤ k) (x : Fin k → ℂ) (u : ℕ → ℂ) (q : ℂ)
    (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (hx0 : ∀ b : Fin k, x b ≠ 0)
    (hfp_zero : ∀ η : Fin k, kFallingFact (x η * q ^ 0) u n = 0)
    (ν : YoungDiagram) (M : ℕ) (η : Fin k) :
    (∑ d ∈ degTuples k (M + 1),
      minorEta hk1 (fun b ↦ x b * q ^ d b) u ν η * weightW k x q d *
        (∏ b : Fin k, ∏ l : Fin n, qPochhammerInf ((x b * q ^ d b) / u l.val) q) *
        (kFallingFact (x η * q ^ d η) u n * ∏ m ∈ Finset.univ.erase η, (x m * q ^ d m))) =
    ∑ d ∈ degTuples k M,
      minorEta hk1 (fun b ↦ x b * q ^ d b) u ν η * weightW k x q d *
        (∏ b : Fin k, ∏ l : Fin n, qPochhammerInf ((x b * q ^ d b) / u l.val) q) *
        (-x η * q ^ d η) ^ (k - 1) := by
  have hdrop0 :
      (∑ d ∈ degTuples k (M + 1),
        minorEta hk1 (fun b ↦ x b * q ^ d b) u ν η * weightW k x q d *
          (∏ b : Fin k, ∏ l : Fin n, qPochhammerInf ((x b * q ^ d b) / u l.val) q) *
          (kFallingFact (x η * q ^ d η) u n * ∏ m ∈ Finset.univ.erase η, (x m * q ^ d m))) =
      ∑ d ∈ (degTuples k (M + 1)).filter (fun d ↦ d η ≠ 0),
        minorEta hk1 (fun b ↦ x b * q ^ d b) u ν η * weightW k x q d *
          (∏ b : Fin k, ∏ l : Fin n, qPochhammerInf ((x b * q ^ d b) / u l.val) q) *
          (kFallingFact (x η * q ^ d η) u n * ∏ m ∈ Finset.univ.erase η, (x m * q ^ d m)) := by
    rw [← Finset.sum_filter_add_sum_filter_not (s := degTuples k (M + 1)) (p := fun d ↦ d η ≠ 0)]
    have hzero0 :
        (∑ d ∈ (degTuples k (M + 1)).filter (fun d ↦ ¬ d η ≠ 0),
          minorEta hk1 (fun b ↦ x b * q ^ d b) u ν η * weightW k x q d *
            (∏ b : Fin k, ∏ l : Fin n, qPochhammerInf ((x b * q ^ d b) / u l.val) q) *
            (kFallingFact (x η * q ^ d η) u n *
              ∏ m ∈ Finset.univ.erase η, (x m * q ^ d m))) = 0 := by
      refine Finset.sum_eq_zero fun d hd ↦ ?_
      have hd0 : d η = 0 := not_ne_iff.mp (Finset.mem_filter.mp hd).2
      rw [hd0, hfp_zero η]; ring
    rw [hzero0, add_zero]
  rw [hdrop0]
  refine Finset.sum_bij
    (fun d _ ↦ Function.update d η (d η - 1))
    (fun d hd ↦ ?_) (fun d₁ hd₁ d₂ hd₂ h ↦ ?_) (fun d₀ hd₀ ↦ ?_) (fun d hd ↦ ?_)
  · obtain ⟨hdS1, hdη⟩ := Finset.mem_filter.mp hd
    have hdsum := mem_degTuples.mp hdS1
    refine mem_degTuples.mpr ?_
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ η)] at hdsum ⊢
    simp only [Function.update_self]
    have hrest : ∑ b ∈ Finset.univ.erase η, Function.update d η (d η - 1) b =
        ∑ b ∈ Finset.univ.erase η, d b :=
      Finset.sum_congr rfl fun b hb ↦ Function.update_of_ne (Finset.mem_erase.mp hb).1 _ _
    rw [hrest]; omega
  · obtain ⟨_, hd₁η⟩ := Finset.mem_filter.mp hd₁
    obtain ⟨_, hd₂η⟩ := Finset.mem_filter.mp hd₂
    ext b; by_cases hb : b = η
    · subst hb; have hval := congrFun h b; simp only [Function.update_self] at hval; omega
    · have hval := congrFun h b; simpa only [Function.update_of_ne hb] using hval
  · have hd₀sum := mem_degTuples.mp hd₀
    refine ⟨Function.update d₀ η (d₀ η + 1),
      Finset.mem_filter.mpr ⟨mem_degTuples.mpr ?_, by simp⟩, ?_⟩
    · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ η)] at hd₀sum ⊢
      simp only [Function.update_self]
      have hrest : ∑ b ∈ Finset.univ.erase η, Function.update d₀ η (d₀ η + 1) b =
          ∑ b ∈ Finset.univ.erase η, d₀ b :=
        Finset.sum_congr rfl fun b hb ↦ Function.update_of_ne (Finset.mem_erase.mp hb).1 _ _
      rw [hrest]; omega
    · ext b; by_cases hb : b = η
      · subst hb; simp
      · simp [hb]
  · obtain ⟨_, hdη⟩ := Finset.mem_filter.mp hd
    let d₀ := Function.update d η (d η - 1)
    have hd_eq : d = Function.update d₀ η (d₀ η + 1) := by
      ext b; by_cases hb : b = η
      · subst hb; simp only [d₀, Function.update_self]; omega
      · simp [d₀, hb]
    have hupd_back : Function.update (Function.update d₀ η (d₀ η + 1)) η
        (Function.update d₀ η (d₀ η + 1) η - 1) = d₀ := by
      ext b; by_cases hb : b = η
      · subst hb; simp
      · simp [hb]
    rw [hd_eq, hupd_back, minorEta_update_eq]
    have hpoch_shift :
        (∏ b : Fin k, ∏ l : Fin n,
          qPochhammerInf ((x b * q ^ Function.update d₀ η (d₀ η + 1) b) / u l.val) q) *
          kFallingFact (x η * q ^ (Function.update d₀ η (d₀ η + 1) η)) u n =
        ∏ b : Fin k, ∏ l : Fin n,
          qPochhammerInf ((x b * q ^ d₀ b) / u l.val) q := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ η),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ η)]
      have hrest :
          (∏ b ∈ Finset.univ.erase η, ∏ l : Fin n,
            qPochhammerInf
              ((x b * q ^ Function.update d₀ η (d₀ η + 1) b) / u l.val) q) =
          ∏ b ∈ Finset.univ.erase η, ∏ l : Fin n,
            qPochhammerInf ((x b * q ^ d₀ b) / u l.val) q :=
        Finset.prod_congr rfl fun b hb ↦ Finset.prod_congr rfl fun l _ ↦ by
          simp [Function.update_of_ne (Finset.mem_erase.mp hb).1]
      rw [hrest, mul_right_comm]; congr 1
      simp only [Function.update_self]
      have harg : x η * q ^ (d₀ η + 1) = (x η * q ^ d₀ η) * q := by rw [pow_succ]; ring
      rw [harg]; exact qPoch_prod_mul_kFallingFact (x η * q ^ d₀ η) u hq n
    calc
      minorEta hk1 (fun b ↦ x b * q ^ d₀ b) u ν η *
          weightW k x q (Function.update d₀ η (d₀ η + 1)) *
          (∏ b : Fin k, ∏ l : Fin n,
            qPochhammerInf
              ((x b * q ^ Function.update d₀ η (d₀ η + 1) b) / u l.val) q) *
          (kFallingFact (x η * q ^ (Function.update d₀ η (d₀ η + 1) η)) u n *
            ∏ m ∈ Finset.univ.erase η, (x m * q ^ Function.update d₀ η (d₀ η + 1) m))
        = minorEta hk1 (fun b ↦ x b * q ^ d₀ b) u ν η *
          (weightW k x q (Function.update d₀ η (d₀ η + 1)) *
            ∏ m ∈ Finset.univ.erase η, (x m * q ^ Function.update d₀ η (d₀ η + 1) m)) *
          ((∏ b : Fin k, ∏ l : Fin n,
            qPochhammerInf
              ((x b * q ^ Function.update d₀ η (d₀ η + 1) b) / u l.val) q) *
            kFallingFact (x η * q ^ (Function.update d₀ η (d₀ η + 1) η)) u n) := by ring
      _ = minorEta hk1 (fun b ↦ x b * q ^ d₀ b) u ν η *
          (weightW k x q d₀ * (-x η * q ^ d₀ η) ^ (k - 1)) *
          (∏ b : Fin k, ∏ l : Fin n,
            qPochhammerInf ((x b * q ^ d₀ b) / u l.val) q) := by
        rw [weightW_update_succ k hx0 hq0 d₀ η, hpoch_shift]
      _ = _ := by ring

/-- **Main Theorem** (`Theorem \ref{mainthm}`): at torus fixed points `x_b = u_{r_b}` (`r_b < n`),
the formal power series `Ψ_lam(x, z)` solves the quantum difference equation
`Ψ(q z) O(-1) = M(z) Ψ(z)` in `QK_T(Gr(k, n))`. -/
theorem qkSolSeries_solves_qde {k n : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ n)
    (x : Fin k → ℂ) (u : ℕ → ℂ) (q : ℂ)
    (hq : ‖q‖ < 1) (hq0 : q ≠ 0)
    (hx0 : ∀ b : Fin k, x b ≠ 0) (hu0 : ∀ l : Fin n, u l.val ≠ 0)
    (hx_nonres : ∀ b c : Fin k, b ≠ c → ∀ m : ℤ, x b ≠ x c * q ^ m)
    (hx_fp : ∀ b : Fin k, ∃ l : Fin n, x b = u l.val)
    (lam : BoxDiagram k (n - k)) :
    (∏ b : Fin k, x b) • qShiftSeries q (qkSolSeries k n x u q lam.1) =
      qkMOperatorSeries k n hk u (qkSolSeries k n x u q) lam := by
  classical
  let u' : ℕ → ℂ := fun m ↦ if hm : m < n then u m else 1
  have hu' : ∀ m : ℕ, u' m ≠ 0 := fun m ↦ by
    dsimp only [u']; split_ifs with hm
    · exact hu0 ⟨m, hm⟩
    · exact one_ne_zero
  have hu_eq : ∀ m < n, u' m = u m := fun m hm ↦ dite_eq_left hm
  have hxinj : Function.Injective x := fun b c hbc ↦ by
    by_contra hne; exact hx_nonres b c hne 0 (by simpa using hbc)
  have hy_inj : ∀ d : Fin k → ℕ, Function.Injective (fun b : Fin k ↦ x b * q ^ d b) :=
    fun d b c hbc ↦ by
      by_contra hne
      apply hx_nonres b c hne ((d c : ℤ) - (d b : ℤ))
      rw [zpow_sub₀ hq0, zpow_natCast, zpow_natCast]
      field_simp [pow_ne_zero _ hq0] at hbc ⊢; exact hbc
  have hy_ne0 : ∀ (d : Fin k → ℕ) (b : Fin k), x b * q ^ d b ≠ 0 := fun d b ↦
    mul_ne_zero (hx0 b) (pow_ne_zero _ hq0)
  have hbox_bound : ∀ (μ : BoxDiagram k (n - k)) (i : Fin k),
      μ.1.rowLen i.val + k - 1 - i.val ≤ n := fun μ i ↦ by
    have hi := i.isLt; have hrow' := μ.rowLen_le i.val; omega
  have hphi_u : ∀ d : Fin k → ℕ,
      phiKernel k n (fun b ↦ x b * q ^ d b) u q =
        phiKernel k n (fun b ↦ x b * q ^ d b) u' q := fun d ↦ by
    dsimp only [phiKernel]; congr 1
    refine Finset.prod_congr rfl fun b _ ↦ Finset.prod_congr rfl fun l _ ↦ ?_
    rw [hu_eq l.val l.isLt]
  have hdet_u : ∀ {μ : YoungDiagram} (hμ : ∀ i : Fin k, μ.rowLen i.val + k - 1 - i.val ≤ n)
      (y : Fin k → ℂ), Function.Injective y →
      evalDoubleGrothendieck k μ y u = evalDoubleGrothendieck k μ y u' := fun hμ y hy ↦ by
    rw [evalDoubleGrothendieck_eq_det_div k _ hy u, evalDoubleGrothendieck_eq_det_div k _ hy u']
    congr 2; ext i j
    simp only [grothendieckAlternantMat_apply]; congr 1
    exact kFallingFact_eq_of_u_agree (y j) (hμ i) hu_eq
  have hcoeff_u : ∀ {μ : YoungDiagram} (hμ : ∀ i : Fin k, μ.rowLen i.val + k - 1 - i.val ≤ n)
      (M : ℕ), qkSolCoeff k n x u q μ M = qkSolCoeff k n x u' q μ M := fun hμ M ↦ by
    dsimp only [qkSolCoeff]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [hphi_u d, hdet_u hμ _ (hy_inj d)]
  have hu_prod : (∏ i : Fin k, u (subsetEmb hk lam i).val) =
      ∏ i : Fin k, u' (subsetEmb hk lam i).val :=
    Finset.prod_congr rfl fun i _ ↦ (hu_eq _ (subsetEmb hk lam i).isLt).symm
  ext N
  simp only [PowerSeries.coeff_smul, smul_eq_mul, qShiftSeries, qkSolSeries, PowerSeries.coeff_mk,
    qkMOperatorSeries, map_sum, map_sub]
  rw [hu_prod, hcoeff_u (hbox_bound lam) N]
  have hcoeff_box : ∀ ν : BoxDiagram k (n - k),
      qkSolCoeff k n x u q ν.1 N = qkSolCoeff k n x u' q ν.1 N := fun ν ↦
    hcoeff_u (hbox_bound ν) N
  simp_rw [hcoeff_box]
  have hle : lam.1.rowLen 0 ≤ n - k := lam.rowLen_le 0
  rcases hle.lt_or_eq with hrow | hrow
  · have hvan : ∀ M : ℕ,
        (∑ ν ∈ boxRookStrips k (n - k) lam,
          (-1 : ℂ) ^ (ν.1.card - lam.1.card) *
            qkSolCoeff k n x u q (qkStripFirstRowCol ν).1 M) = 0 := fun M ↦ by
      simpa only [smul_eq_mul] using
        sum_boxRookStrips_stripFirstRowCol_eq_zero_of_rowLen_lt (K := ℂ) hk1 lam hrow
          (fun μ : BoxDiagram k (n - k) ↦ qkSolCoeff k n x u q μ.1 M)
    have hrhs_strip :
        (∑ ν ∈ boxRookStrips k (n - k) lam,
          (-1 : ℂ) ^ (ν.1.card - lam.1.card) *
            (qkSolCoeff k n x u' q ν.1 N -
              (PowerSeries.coeff N)
                (PowerSeries.X * PowerSeries.mk (qkSolCoeff k n x u q (qkStripFirstRowCol ν).1)))) =
        ∑ ν ∈ boxRookStrips k (n - k) lam,
          (-1 : ℂ) ^ (ν.1.card - lam.1.card) * qkSolCoeff k n x u' q ν.1 N := by
      cases N with
      | zero => simp only [PowerSeries.coeff_zero_X_mul, sub_zero]
      | succ M =>
        simp only [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk, mul_sub,
          Finset.sum_sub_distrib, hvan M, sub_zero]
    rw [hrhs_strip, qkSolCoeff, Finset.mul_sum, Finset.mul_sum]
    have hbij_strips : ∀ (y : Fin k → ℂ),
        (∑ μ ∈ rookStrips k lam.1,
          (-1 : ℂ) ^ (μ.card - lam.1.card) * evalDoubleGrothendieck k μ y u') =
        ∑ ν ∈ boxRookStrips k (n - k) lam,
          (-1 : ℂ) ^ (ν.1.card - lam.1.card) * evalDoubleGrothendieck k ν.1 y u' := fun y ↦ by
      refine Finset.sum_bij
        (fun μ hμ ↦ (⟨μ, fitsInBox_iff.mpr
          ⟨(mem_rookStrips_iff.mp hμ).2,
            by have := (isRookStrip_iff.mp (mem_rookStrips_iff.mp hμ).1 0).2.1; omega⟩⟩ :
          BoxDiagram k (n - k)))
        (fun μ hμ ↦ mem_boxRookStrips_iff.mpr (mem_rookStrips_iff.mp hμ).1)
        (fun _ _ _ _ h ↦ congrArg Subtype.val h)
        (fun ν hν ↦ ⟨ν.1, val_mem_rookStrips_of_mem_boxRookStrips hν, Subtype.ext rfl⟩)
        (fun _ _ ↦ rfl)
    have hsub_u :
        (∏ i : Fin k, u' (lam.1.rowLen (k - 1 - i.val) + i.val)) =
          ∏ i : Fin k, u' (subsetEmb hk lam i).val :=
      Finset.prod_congr rfl fun i _ ↦ by rw [coe_subsetEmb_apply]
    simp_rw [qkSolCoeff, Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hdN : ∑ b : Fin k, d b = N := (Finset.mem_filter.mp hd).2
    have hprod_xq : (∏ b : Fin k, x b) * q ^ N = ∏ b : Fin k, (x b * q ^ d b) := by
      rw [← hdN, ← Finset.prod_pow_eq_pow_sum (s := Finset.univ) (a := q) (f := d),
        ← Finset.prod_mul_distrib]
    have hpieri := prod_mul_evalDoubleGrothendieck_eq_sum_rookStrips k lam.colLen_zero_le
      (fun b ↦ x b * q ^ d b) hu'
    rw [hbij_strips] at hpieri
    calc
      (∏ b : Fin k, x b) * (q ^ N *
          (phiKernel k n (fun b ↦ x b * q ^ d b) u' q *
            evalDoubleGrothendieck k lam.1 (fun b ↦ x b * q ^ d b) u'))
        = phiKernel k n (fun b ↦ x b * q ^ d b) u' q *
            (((∏ b : Fin k, x b) * q ^ N) *
              evalDoubleGrothendieck k lam.1 (fun b ↦ x b * q ^ d b) u') := by ring
      _ = phiKernel k n (fun b ↦ x b * q ^ d b) u' q *
            ((∏ i : Fin k, u' (subsetEmb hk lam i).val) *
              ∑ ν ∈ boxRookStrips k (n - k) lam,
                (-1 : ℂ) ^ (ν.1.card - lam.1.card) *
                  evalDoubleGrothendieck k ν.1 (fun b ↦ x b * q ^ d b) u') := by
          rw [hprod_xq, hpieri, hsub_u]
      _ = _ := by rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun ν _ ↦ by ring
  · have hsub_u :
        (∏ i : Fin k, u' (lam.1.rowLen (k - 1 - i.val) + i.val)) =
          ∏ i : Fin k, u' (subsetEmb hk lam i).val :=
      Finset.prod_congr rfl fun i _ ↦ by rw [coe_subsetEmb_apply]
    have hdenom : ∀ (d : Fin k → ℕ) (b c : Fin k) (a : ℕ),
        ((x b * q ^ d b) / (x c * q ^ d c)) * q ^ (a + 1) ≠ 1 := by
      intro d b c a h
      by_cases hbc : b = c
      · subst hbc; rw [div_self (hy_ne0 d b), one_mul] at h
        have h1 : ‖q ^ (a + 1)‖ = 1 := by rw [h, norm_one]
        rw [norm_pow] at h1
        linarith [pow_lt_one₀ (norm_nonneg q) hq (by omega : a + 1 ≠ 0)]
      · apply hx_nonres b c hbc ((d c : ℤ) - (d b : ℤ) - (a + 1 : ℤ))
        rw [zpow_sub₀ hq0, zpow_sub₀ hq0, zpow_natCast, zpow_natCast]
        have h' : (x b * q ^ d b) * q ^ (a + 1) = x c * q ^ d c := by
          field_simp [hx0 c, pow_ne_zero _ hq0] at h ⊢; linear_combination h
        have hpow1 : q ^ (a + 1 : ℤ) = q ^ (a + 1) := by exact_mod_cast zpow_natCast q (a + 1)
        rw [hpow1]; field_simp [pow_ne_zero _ hq0]; linear_combination h'
    have hfp_zero : ∀ η : Fin k, kFallingFact (x η * q ^ 0) u' n = 0 := fun η ↦ by
      obtain ⟨l, hl⟩ := hx_fp η; rw [pow_zero, mul_one]
      exact kFallingFact_eq_zero_of_eq_u l.isLt (hl.trans (hu_eq l.val l.isLt).symm) (hu' l.val)
    let C_denom : ℂ := ∏ b : Fin k, ∏ c : Fin k, qPochhammerInf (x b / x c) q
    have hphi_van : ∀ d : Fin k → ℕ,
        phiKernel k n (fun b ↦ x b * q ^ d b) u' q *
          (vandermondeAsc k (fun b ↦ x b * q ^ d b))⁻¹ =
        C_denom⁻¹ * weightW k x q d *
          (∏ b : Fin k, ∏ l : Fin n, qPochhammerInf ((x b * q ^ d b) / u' l.val) q) :=
      fun d ↦ phiKernel_div_vandermondeAsc hx0 hxinj hq hq0 d (hdenom d)
    cases N with
    | zero =>
      simp only [PowerSeries.coeff_zero_X_mul, sub_zero, pow_zero, one_mul]
      have hd0_set : degTuples k 0 = {0} := by
        ext d; simp only [mem_degTuples, Finset.mem_singleton]
        refine ⟨fun h ↦ funext fun b ↦ ?_, fun h ↦ by simp [h]⟩
        have hle' : d b ≤ ∑ c : Fin k, d c :=
          Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ b)
        simp only [Pi.zero_apply]; omega
      simp only [qkSolCoeff, hd0_set, Finset.sum_singleton, Pi.zero_apply, pow_zero, mul_one]
      rw [← mul_assoc, mul_comm (∏ b, x b), mul_assoc,
        prod_mul_evalDoubleGrothendieck_of_rowLen_eq hk1 lam hrow x hu', hsub_u,
        ← mul_assoc, mul_comm (phiKernel k n x u' q), mul_assoc]
      congr 1; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ν hν ↦ ?_
      have hext_zero : evalDoubleGrothendieck k (extendFirstRow k ν.1) x u' = 0 := by
        rw [evalDoubleGrothendieck_eq_det_div k _ hxinj u', div_eq_zero_iff]; left
        refine Matrix.det_eq_zero_of_row_eq_zero ⟨0, hk1⟩ fun j ↦ ?_
        have hν0 : ν.1.rowLen 0 = n - k := by
          have h1 := (isRookStrip_iff.mp (mem_boxRookStrips_iff.mp hν) 0).1
          have h2 := ν.rowLen_le 0; have := hrow; omega
        simp only [grothendieckAlternantMat_apply, rowLen_extendFirstRow, Nat.zero_lt_of_lt hk1,
          ↓reduceIte, hν0, pow_zero, one_mul, Nat.sub_zero]
        have hexp' : n - k + 1 + k - 1 = n := by omega
        rw [hexp']; have hfp0 := hfp_zero j; rw [pow_zero, mul_one] at hfp0; exact hfp0
      rw [hext_zero, sub_zero]; ring
    | succ M =>
      simp only [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk]
      have hcoeff_strip : ∀ ν : BoxDiagram k (n - k),
          qkSolCoeff k n x u q (qkStripFirstRowCol ν).1 M =
            qkSolCoeff k n x u' q (qkStripFirstRowCol ν).1 M := fun ν ↦
        hcoeff_u (hbox_bound (qkStripFirstRowCol ν)) M
      simp_rw [hcoeff_strip]
      have hlhs :
          (∏ b : Fin k, x b) * (q ^ (M + 1) * qkSolCoeff k n x u' q lam.1 (M + 1)) =
          (∏ i : Fin k, u' (subsetEmb hk lam i).val) *
            ∑ ν ∈ boxRookStrips k (n - k) lam,
              (-1 : ℂ) ^ (ν.1.card - lam.1.card) *
                ∑ d ∈ degTuples k (M + 1),
                  phiKernel k n (fun b ↦ x b * q ^ d b) u' q *
                    (evalDoubleGrothendieck k ν.1 (fun b ↦ x b * q ^ d b) u' -
                      evalDoubleGrothendieck k (extendFirstRow k ν.1)
                        (fun b ↦ x b * q ^ d b) u') := by
        rw [qkSolCoeff, Finset.mul_sum, Finset.mul_sum]
        have hterm : ∀ d ∈ degTuples k (M + 1),
            (∏ b : Fin k, x b) * (q ^ (M + 1) *
              (phiKernel k n (fun b ↦ x b * q ^ d b) u' q *
                evalDoubleGrothendieck k lam.1 (fun b ↦ x b * q ^ d b) u')) =
            (∏ i : Fin k, u' (subsetEmb hk lam i).val) *
              ∑ ν ∈ boxRookStrips k (n - k) lam,
                (-1 : ℂ) ^ (ν.1.card - lam.1.card) *
                  (phiKernel k n (fun b ↦ x b * q ^ d b) u' q *
                    (evalDoubleGrothendieck k ν.1 (fun b ↦ x b * q ^ d b) u' -
                      evalDoubleGrothendieck k (extendFirstRow k ν.1)
                        (fun b ↦ x b * q ^ d b) u')) := by
          intro d hd
          have hdM : ∑ b : Fin k, d b = M + 1 := mem_degTuples.mp hd
          have hprod_xq : (∏ b : Fin k, x b) * q ^ (M + 1) = ∏ b : Fin k, (x b * q ^ d b) := by
            rw [← hdM, ← Finset.prod_pow_eq_pow_sum (s := Finset.univ) (a := q) (f := d),
              ← Finset.prod_mul_distrib]
          have hpieri := prod_mul_evalDoubleGrothendieck_of_rowLen_eq hk1 lam hrow
            (fun b ↦ x b * q ^ d b) hu'
          calc
            (∏ b : Fin k, x b) * (q ^ (M + 1) *
                (phiKernel k n (fun b ↦ x b * q ^ d b) u' q *
                  evalDoubleGrothendieck k lam.1 (fun b ↦ x b * q ^ d b) u'))
              = phiKernel k n (fun b ↦ x b * q ^ d b) u' q *
                  (((∏ b : Fin k, x b) * q ^ (M + 1)) *
                    evalDoubleGrothendieck k lam.1 (fun b ↦ x b * q ^ d b) u') := by ring
            _ = phiKernel k n (fun b ↦ x b * q ^ d b) u' q *
                  ((∏ i : Fin k, u' (subsetEmb hk lam i).val) *
                    ∑ ν ∈ boxRookStrips k (n - k) lam,
                      (-1 : ℂ) ^ (ν.1.card - lam.1.card) *
                        (evalDoubleGrothendieck k ν.1 (fun b ↦ x b * q ^ d b) u' -
                          evalDoubleGrothendieck k (extendFirstRow k ν.1)
                            (fun b ↦ x b * q ^ d b) u')) := by rw [hprod_xq, hpieri, hsub_u]
            _ = _ := by
              rw [← mul_assoc, mul_comm (phiKernel k n (fun b ↦ x b * q ^ d b) u' q), mul_assoc]
              congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ν _ ↦ by ring
        rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_comm]
        congr 1; refine Finset.sum_congr rfl fun ν _ ↦ ?_
        rw [← Finset.mul_sum]
      have hrhs_strip :
          (∑ ν ∈ boxRookStrips k (n - k) lam,
            (-1 : ℂ) ^ (ν.1.card - lam.1.card) *
              qkSolCoeff k n x u' q (qkStripFirstRowCol ν).1 M) =
          ∑ ν ∈ boxRookStrips k (n - k) lam,
            (-1 : ℂ) ^ (ν.1.card - lam.1.card) *
              ∑ d ∈ degTuples k M,
                phiKernel k n (fun b ↦ x b * q ^ d b) u' q *
                  ((shiftedMat k (fun b ↦ x b * q ^ d b) u' ν.1).det /
                    vandermondeAsc k (fun b ↦ x b * q ^ d b)) := by
        simp_rw [qkSolCoeff, Finset.mul_sum]
        conv_lhs => rw [Finset.sum_comm]
        conv_rhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun d _ ↦ ?_
        have h := sum_boxRookStrips_stripFirstRowCol_eq_shiftedDet hk1
          (fun b ↦ x b * q ^ d b) u' (hy_inj d) lam
        have h1 : ∀ (g : BoxDiagram k (n - k) → ℂ),
            (∑ ν ∈ boxRookStrips k (n - k) lam,
              (-1 : ℂ) ^ (ν.1.card - lam.1.card) *
                (phiKernel k n (fun b ↦ x b * q ^ d b) u' q * g ν)) =
            phiKernel k n (fun b ↦ x b * q ^ d b) u' q *
              ∑ ν ∈ boxRookStrips k (n - k) lam,
                (-1 : ℂ) ^ (ν.1.card - lam.1.card) * g ν := fun g ↦ by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ν _ ↦ by ring
        rw [h1 _, h1 _]; simp only [val_qkStripFirstRowCol]; rw [h]
      rw [hlhs]; congr 1
      simp_rw [mul_sub, Finset.sum_sub_distrib]
      rw [hrhs_strip, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun ν hν ↦ ?_
      have hν0 : ν.1.rowLen 0 = n - k := by
        have h1 := (isRookStrip_iff.mp (mem_boxRookStrips_iff.mp hν) 0).1
        have h2 := ν.rowLen_le 0; have := hrow; omega
      dsimp only [qkSolCoeff]; rw [mul_sub]; congr 1
      apply neg_injective; rw [← mul_neg, ← mul_neg]
      have h1 := fun d ↦
        evalDoubleGrothendieck_extendFirstRow_sub_shiftedDet hk1 hk (fun b ↦ x b * q ^ d b) u' 0
          (hy_ne0 d) (hy_inj d) hν0
      have h2 := fun d ↦
        evalDoubleGrothendieck_extendFirstRow_sub_shiftedDet hk1 hk (fun b ↦ x b * q ^ d b) u' 1
          (hy_ne0 d) (hy_inj d) hν0
      have hsum1 :
          -(∑ d ∈ degTuples k (M + 1),
            phiKernel k n (fun b ↦ x b * q ^ d b) u' q *
              evalDoubleGrothendieck k (extendFirstRow k ν.1) (fun b ↦ x b * q ^ d b) u') =
          C_denom⁻¹ * ∑ η : Fin k, (-1 : ℂ) ^ η.val *
            ∑ d ∈ degTuples k (M + 1),
              -(minorEta hk1 (fun b ↦ x b * q ^ d b) u' ν.1 η * weightW k x q d *
                (∏ b : Fin k, ∏ l : Fin n,
                  qPochhammerInf ((x b * q ^ d b) / u' l.val) q) *
                (kFallingFact (x η * q ^ d η) u' n *
                  ∏ m ∈ Finset.univ.erase η, (x m * q ^ d m))) := by
        have hterm1 : ∀ d,
            -(phiKernel k n (fun b ↦ x b * q ^ d b) u' q *
              evalDoubleGrothendieck k (extendFirstRow k ν.1) (fun b ↦ x b * q ^ d b) u') =
            ∑ η : Fin k, C_denom⁻¹ * (-1 : ℂ) ^ η.val *
              -(minorEta hk1 (fun b ↦ x b * q ^ d b) u' ν.1 η * weightW k x q d *
                (∏ b : Fin k, ∏ l : Fin n,
                  qPochhammerInf ((x b * q ^ d b) / u' l.val) q) *
                (kFallingFact (x η * q ^ d η) u' n *
                  ∏ m ∈ Finset.univ.erase η, (x m * q ^ d m))) := fun d ↦ by
          have hd := h1 d; simp only [zero_mul, zero_sub, sub_zero] at hd
          rw [← mul_neg, hd, ← mul_assoc, mul_neg, hphi_van d, Finset.mul_sum]
          refine Finset.sum_congr rfl fun η _ ↦ by ring
        simp_rw [← Finset.sum_neg_distrib, hterm1]
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun η _ ↦ by rw [← mul_assoc, Finset.mul_sum]
      have hsum2 :
          -(∑ d ∈ degTuples k M,
            phiKernel k n (fun b ↦ x b * q ^ d b) u' q *
              ((shiftedMat k (fun b ↦ x b * q ^ d b) u' ν.1).det /
                vandermondeAsc k (fun b ↦ x b * q ^ d b))) =
          C_denom⁻¹ * ∑ η : Fin k, (-1 : ℂ) ^ η.val *
            ∑ d ∈ degTuples k M,
              -(minorEta hk1 (fun b ↦ x b * q ^ d b) u' ν.1 η * weightW k x q d *
                (∏ b : Fin k, ∏ l : Fin n,
                  qPochhammerInf ((x b * q ^ d b) / u' l.val) q) *
                (-x η * q ^ d η) ^ (k - 1)) := by
        have hterm2 : ∀ d,
            -(phiKernel k n (fun b ↦ x b * q ^ d b) u' q *
              ((shiftedMat k (fun b ↦ x b * q ^ d b) u' ν.1).det /
                vandermondeAsc k (fun b ↦ x b * q ^ d b))) =
            ∑ η : Fin k, C_denom⁻¹ * (-1 : ℂ) ^ η.val *
              -(minorEta hk1 (fun b ↦ x b * q ^ d b) u' ν.1 η * weightW k x q d *
                (∏ b : Fin k, ∏ l : Fin n,
                  qPochhammerInf ((x b * q ^ d b) / u' l.val) q) *
                (-x η * q ^ d η) ^ (k - 1)) := fun d ↦ by
          have hd1 := h1 d; have hd2 := h2 d
          simp only [zero_mul, zero_sub, sub_zero, one_mul] at hd1 hd2
          have hsh : ((shiftedMat k (fun b ↦ x b * q ^ d b) u' ν.1).det /
              vandermondeAsc k (fun b ↦ x b * q ^ d b)) =
            (vandermondeAsc k (fun b ↦ x b * q ^ d b))⁻¹ *
              ∑ η : Fin k, (-1 : ℂ) ^ η.val * minorEta hk1 (fun b ↦ x b * q ^ d b) u' ν.1 η *
                (-x η * q ^ d η) ^ (k - 1) := by
            have hsub :
                ((shiftedMat k (fun b ↦ x b * q ^ d b) u' ν.1).det /
                  vandermondeAsc k (fun b ↦ x b * q ^ d b)) =
                (((shiftedMat k (fun b ↦ x b * q ^ d b) u' ν.1).det /
                    vandermondeAsc k (fun b ↦ x b * q ^ d b)) -
                  evalDoubleGrothendieck k (extendFirstRow k ν.1) (fun b ↦ x b * q ^ d b) u') -
                (-evalDoubleGrothendieck k (extendFirstRow k ν.1)
                  (fun b ↦ x b * q ^ d b) u') := by
              ring
            rw [hsub, hd2, hd1, neg_mul, neg_mul, neg_sub_neg, ← mul_sub, ← Finset.sum_sub_distrib]
            congr 1; refine Finset.sum_congr rfl fun η _ ↦ by ring
          rw [hsh, ← mul_assoc, hphi_van d, Finset.mul_sum, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun η _ ↦ by ring
        simp_rw [← Finset.sum_neg_distrib, hterm2]
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun η _ ↦ by rw [← mul_assoc, Finset.mul_sum]
      rw [hsum1, hsum2]; congr 2
      refine Finset.sum_congr rfl fun η _ ↦ ?_
      congr 1
      simp_rw [Finset.sum_neg_distrib, neg_inj]
      exact sum_telescoping_eta hk1 x u' q hq hq0 hx0 hfp_zero ν.1 M η

/-! ### Nonequivariant specialization (`Subsection 4.5`) -/

/-- Nonequivariant `q`-Pochhammer kernel obtained by setting `u_l = 1` (`Subsection 4.5`). -/
noncomputable def phiKernelNoneq (k n : ℕ) (x : Fin k → ℂ) (q : ℂ) : ℂ :=
  ((∏ b : Fin k, qPochhammerInf (x b) q) ^ n) /
    (∏ b : Fin k, ∏ c : Fin k, qPochhammerInf (x b / x c) q)

/-- Coefficient of `z^N` in the nonequivariant QDE solution `Ψ^N_lam(x, z)`. -/
noncomputable def qkSolNoneqCoeff (k n : ℕ) (x : Fin k → ℂ) (q : ℂ)
    (lam : YoungDiagram) (N : ℕ) : ℂ :=
  ∑ d ∈ degTuples k N,
    phiKernelNoneq k n (fun b ↦ x b * q ^ d b) q *
      evalDoubleGrothendieck k lam (fun b ↦ x b * q ^ d b) (fun _ ↦ 1)

/-- Nonequivariant formal power series solution `Ψ^N_lam(x, z)` (`Subsection 4.5`). -/
noncomputable def qkSolNoneqSeries (k n : ℕ) (x : Fin k → ℂ) (q : ℂ)
    (lam : YoungDiagram) : PowerSeries ℂ :=
  PowerSeries.mk (qkSolNoneqCoeff k n x q lam)

/-- `phiKernelNoneq` equals `phiKernel` specialized at `u = fun _ ↦ 1`. -/
theorem phiKernelNoneq_eq (k n : ℕ) (x : Fin k → ℂ) (q : ℂ) :
    phiKernelNoneq k n x q = phiKernel k n x (fun _ ↦ 1) q := by
  simp [phiKernelNoneq, phiKernel, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Finset.prod_pow]

/-- `qkSolNoneqSeries` equals `qkSolSeries` specialized at `u = fun _ ↦ 1` (`Subsection 4.5`). -/
theorem qkSolNoneqSeries_eq (k n : ℕ) (x : Fin k → ℂ) (q : ℂ) (lam : YoungDiagram) :
    qkSolNoneqSeries k n x q lam = qkSolSeries k n x (fun _ ↦ 1) q lam := by
  ext N; simp [qkSolNoneqSeries, qkSolSeries, qkSolNoneqCoeff, qkSolCoeff, phiKernelNoneq_eq]

end Papers.arxiv_2510_21653
