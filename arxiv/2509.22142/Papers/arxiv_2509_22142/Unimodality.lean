module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaxia Guan, Xian'an Jin, Tianlong Ma,
   Weihua Yang, "On the coefficients of interior and exterior polynomials of polymatroids",
   arXiv:2509.22142, https://arxiv.org/abs/2509.22142. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_22142.MainTheorem
public import PaperLib.Order.Monotone.UnimodalSequence
public import PaperLib.Combinatorics.Polymatroid.DeletionContraction
public import Mathlib.Basic.Real.Basic

/-!
# Partial Unimodality of Exterior and Interior Polynomials for `arxiv-2509.22142`

Formalizes Section 4 (`L453–509`) of Guan–Jin–Ma–Yang (`arXiv:2509.22142`), proving the partial
unimodality of the lower-degree coefficients of the exterior polynomial `X_P(y)` (up to `r_2(P)`)
and the interior polynomial `I_P(x)` (up to `r'_2(P)`), together with the specialization to the
top-degree coefficients of `T_M(1, y)` and `T_M(x, 1)` for finite matroids.

## Main declarations

- `IsPaperUnimodal`, `isPaperUnimodal_iff_isUnimodalFin`, `isUnimodalFin_intCast_real_iff`,
  `isPaperUnimodal_intCast_real_iff`: Definition 4.1 (`L457–459`) and its equivalence with the
  canonical `PaperLib` predicate `IsUnimodalFin` on any linear order.
- `one_le_eRCut_two`, `one_le_rCut_two_of_le`, `one_le_eRPrimeCut_two`,
  `one_le_rPrimeCut_two_of_le`: positivity bounds `1 ≤ r_2(P)` (`2 ≤ P.r`) and `1 ≤ r'_2(P)`
  (`2 ≤ excess P`).
- `antitone_coeff_exteriorPoly_of_r_le_one`, `isUnimodalFin_coeff_exteriorPoly_of_r_le_one`,
  `isPaperUnimodal_coeff_exteriorPoly_of_r_le_one`: base cases `P.r ≤ 1` (`L471–473`).
- `coeff_exteriorPoly_sub_pred_eq_of_lt_eRCut`,
  `coeff_exteriorPoly_succ_le_of_le_pred_of_lt_eRCut`,
  `coeff_exteriorPoly_succ_le_of_le_pred_of_lt_rCut`: first-difference formula (`L488–492`) and
  downward-step Claim (`L477–503`).
- `isUnimodalFin_coeff_exteriorPoly_of_lt_eRCut`, `isPaperUnimodal_coeff_exteriorPoly_of_lt_eRCut`,
  `isUnimodalFin_coeff_exteriorPoly_of_le_eRCut`, `isUnimodalFin_coeff_exteriorPoly_rCut`,
  `isPaperUnimodal_coeff_exteriorPoly_rCut`, `antitone_coeff_interiorPoly_of_excess_le_one`,
  `isUnimodalFin_coeff_interiorPoly_of_excess_le_one`,
  `isPaperUnimodal_coeff_interiorPoly_of_excess_le_one`,
  `isUnimodalFin_coeff_interiorPoly_of_lt_eRPrimeCut`,
  `isPaperUnimodal_coeff_interiorPoly_of_lt_eRPrimeCut`,
  `isUnimodalFin_coeff_interiorPoly_of_le_eRPrimeCut`,
  `isUnimodalFin_coeff_interiorPoly_rPrimeCut`, `isPaperUnimodal_coeff_interiorPoly_rPrimeCut`:
  Theorem `\ref{unimodality}` (i)–(ii) (`L460–466`).
- `isUnimodalFin_toLaurent_aeval_one_X_tuttePoly_of_lt_f2`,
  `isPaperUnimodal_toLaurent_aeval_one_X_tuttePoly_of_lt_f2`,
  `isUnimodalFin_coeff_aeval_one_X_tuttePoly_of_lt_f2`,
  `isPaperUnimodal_coeff_aeval_one_X_tuttePoly_of_lt_f2`,
  `isUnimodalFin_toLaurent_aeval_X_one_tuttePoly_of_lt_fPrime2`,
  `isPaperUnimodal_toLaurent_aeval_X_one_tuttePoly_of_lt_fPrime2`,
  `isUnimodalFin_coeff_aeval_X_one_tuttePoly_of_lt_fPrime2`,
  `isPaperUnimodal_coeff_aeval_X_one_tuttePoly_of_lt_fPrime2`: Remark `L506–508` deducing partial
  unimodality of `[y^{|E|-d-i}] T_M(1, y)` and `[x^{d-i}] T_M(x, 1)` for finite matroids.

## Source correspondence

In `The_coefficients_of_interior_and_exterior_polynomials.tex`:
- Definition 4.1 (`L457–459`),
- Theorem `\ref{unimodality}` (`L460–466`) and its proof (`L468–504`, Claim at `L477`),
- Concluding Remark (`L506–508`).

## Formalization Notes

Definition 4.1 (`L457–459`) leaves the single adjacent comparison at `i = k` unconstrained, which
is nevertheless equivalent to `IsUnimodalFin` over any linear order (`ℝ`, `ℤ`, `ℕ`) because
totality of `≤` resolves `a_k ≤ a_{k+1}` (mode `k + 1`) vs. `a_{k+1} ≤ a_k` (mode `k`). In Theorem
`\ref{unimodality}` (`L463–464`), `r_2(P)` and `r'_2(P)` exist as finite positive lengths iff
`2 ≤ P.r` and `2 ≤ excess P` respectively (Proposition `\ref{rP+r'P}`(i)); when `P.r ≤ 1` or
`excess P ≤ 1`, `eRCut P 2 = ⊤` / `eRPrimeCut P 2 = ⊤` and the entire coefficient sequence is
antitone (hence unimodal on every prefix, matching `L471–473`).
-/

public section

namespace Papers.arxiv_2509_22142

open Set
open scoped Finset

section PaperUnimodality

/-- Paper Definition 4.1 (`L457–459`): a finite sequence `a_0, a_1, …, a_n` (`Fin (n + 1) → β`) is
unimodal if there exists `k : ℤ` such that `a_i ≤ a_{i+1}` whenever `i < k` and `a_{i+1} ≤ a_i`
whenever `k < i`. -/
def IsPaperUnimodal {β : Type*} [Preorder β] {n : ℕ} (a : Fin (n + 1) → β) : Prop :=
  ∃ k : ℤ,
    (∀ (i : ℕ) (hi : i + 1 < n + 1), (i : ℤ) < k →
      a ⟨i, Nat.lt_of_succ_lt hi⟩ ≤ a ⟨i + 1, hi⟩) ∧
    (∀ (i : ℕ) (hi : i + 1 < n + 1), k < (i : ℤ) →
      a ⟨i + 1, hi⟩ ≤ a ⟨i, Nat.lt_of_succ_lt hi⟩)

/-- Definitional unfolding of `IsPaperUnimodal`. -/
lemma isPaperUnimodal_def {β : Type*} [Preorder β] {n : ℕ} (a : Fin (n + 1) → β) :
    IsPaperUnimodal a =
      (∃ k : ℤ,
        (∀ (i : ℕ) (hi : i + 1 < n + 1), (i : ℤ) < k →
          a ⟨i, Nat.lt_of_succ_lt hi⟩ ≤ a ⟨i + 1, hi⟩) ∧
        (∀ (i : ℕ) (hi : i + 1 < n + 1), k < (i : ℤ) →
          a ⟨i + 1, hi⟩ ≤ a ⟨i, Nat.lt_of_succ_lt hi⟩)) := by rfl

/-- Characterization of `IsPaperUnimodal`. -/
@[simp, grind =] lemma isPaperUnimodal_iff {β : Type*} [Preorder β] {n : ℕ}
    {a : Fin (n + 1) → β} :
    IsPaperUnimodal a ↔
      ∃ k : ℤ,
        (∀ (i : ℕ) (hi : i + 1 < n + 1), (i : ℤ) < k →
          a ⟨i, Nat.lt_of_succ_lt hi⟩ ≤ a ⟨i + 1, hi⟩) ∧
        (∀ (i : ℕ) (hi : i + 1 < n + 1), k < (i : ℤ) →
          a ⟨i + 1, hi⟩ ≤ a ⟨i, Nat.lt_of_succ_lt hi⟩) := Iff.rfl

/-- Over any preorder, `IsUnimodalFin a` implies `IsPaperUnimodal a`. -/
theorem IsUnimodalFin.isPaperUnimodal {β : Type*} [Preorder β] {n : ℕ} {a : Fin (n + 1) → β}
    (h : IsUnimodalFin a) : IsPaperUnimodal a := by
  obtain ⟨m, hm⟩ := h
  obtain ⟨hleft, hright⟩ := isModeOfFin_iff_adjacent.mp hm
  refine ⟨(m.1 : ℤ), fun i hi hik ↦ ?_, fun i hi hki ↦ ?_⟩
  · exact hleft ⟨i, Nat.lt_of_succ_lt hi⟩ hi (Fin.mk_lt_mk.mpr (Int.ofNat_lt.mp hik))
  · exact hright ⟨i, Nat.lt_of_succ_lt hi⟩ hi (Fin.mk_le_mk.mpr (by omega))

/-- Over any linear order (including `ℝ` and `ℤ`), Paper Definition 4.1 (`IsPaperUnimodal`) is
equivalent to the canonical `PaperLib` unimodality predicate `IsUnimodalFin`. -/
theorem isPaperUnimodal_iff_isUnimodalFin {β : Type*} [LinearOrder β] {n : ℕ}
    {a : Fin (n + 1) → β} : IsPaperUnimodal a ↔ IsUnimodalFin a := by
  refine ⟨fun ⟨k, hleft, hright⟩ ↦ ?_, IsUnimodalFin.isPaperUnimodal⟩
  rcases lt_or_ge k 0 with hk0 | hk0
  · exact ⟨0, IsModeOfFin.of_adjacent (fun i _ hi ↦ absurd hi (Fin.not_lt_zero i))
      (fun j hj _ ↦ hright j.1 hj (by omega))⟩
  · rcases le_or_gt (n : ℤ) k with hnk | hkn
    · refine ⟨Fin.last n, IsModeOfFin.of_adjacent (fun i hi _ ↦ hleft i.1 hi (by omega))
        (fun j hj hlast ↦ ?_)⟩
      have hjl : n ≤ j.1 := by simpa [Fin.le_def] using hlast
      omega
    · let k₀ : ℕ := k.toNat
      have hk_eq : (k₀ : ℤ) = k := Int.toNat_of_nonneg hk0
      have hk₀_n : k₀ < n := Int.ofNat_lt.mp (hk_eq.trans_lt hkn)
      have hk₀_succ : k₀ + 1 < n + 1 := Nat.succ_lt_succ hk₀_n
      have hk₀_lt : k₀ < n + 1 := Nat.lt_of_succ_lt hk₀_succ
      rcases le_total (a ⟨k₀, hk₀_lt⟩) (a ⟨k₀ + 1, hk₀_succ⟩) with hle | hge
      · refine ⟨⟨k₀ + 1, hk₀_succ⟩, IsModeOfFin.of_adjacent (fun i hi hik ↦ ?_)
          (fun j hj hkj ↦ hright j.1 hj (by
            have h1 : k₀ + 1 ≤ j.1 := Fin.le_def.mp hkj
            omega))⟩
        have hik' : i.1 < k₀ + 1 := Fin.lt_def.mp hik
        rcases eq_or_lt_of_le (Nat.le_of_lt_succ hik') with heq | hlt
        · have hi_eq : a i = a ⟨k₀, hk₀_lt⟩ := congrArg a (Fin.ext heq)
          have hi1_eq : a ⟨i.1 + 1, hi⟩ = a ⟨k₀ + 1, hk₀_succ⟩ :=
            congrArg a (Fin.ext (congrArg (· + 1) heq))
          rwa [hi_eq, hi1_eq]
        · exact hleft i.1 hi (hk_eq ▸ Int.ofNat_lt.mpr hlt)
      · refine ⟨⟨k₀, hk₀_lt⟩, IsModeOfFin.of_adjacent
          (fun i hi hik ↦ hleft i.1 hi (hk_eq ▸ Int.ofNat_lt.mpr (Fin.lt_def.mp hik)))
          (fun j hj hkj ↦ ?_)⟩
        have hkj' : k₀ ≤ j.1 := Fin.le_def.mp hkj
        rcases eq_or_lt_of_le hkj' with heq | hlt
        · have hj_eq : a j = a ⟨k₀, hk₀_lt⟩ := congrArg a (Fin.ext heq.symm)
          have hj1_eq : a ⟨j.1 + 1, hj⟩ = a ⟨k₀ + 1, hk₀_succ⟩ :=
            congrArg a (Fin.ext (congrArg (· + 1) heq.symm))
          rwa [hj_eq, hj1_eq]
        · exact hright j.1 hj (hk_eq ▸ Int.ofNat_lt.mpr hlt)

/-- Casting an integer sequence `Fin m → ℤ` to `ℝ` preserves `IsUnimodalFin`. -/
theorem isUnimodalFin_intCast_real_iff {m : ℕ} {a : Fin m → ℤ} :
    IsUnimodalFin (fun i ↦ (a i : ℝ)) ↔ IsUnimodalFin a := by
  simp only [isUnimodalFin_iff, isModeOfFin_iff, Int.cast_le]

/-- `IsPaperUnimodal` on the real cast of `a : Fin (n + 1) → ℤ` is equivalent to
`IsUnimodalFin a`. -/
theorem isPaperUnimodal_intCast_real_iff {n : ℕ} {a : Fin (n + 1) → ℤ} :
    IsPaperUnimodal (fun i ↦ (a i : ℝ)) ↔ IsUnimodalFin a :=
  isPaperUnimodal_iff_isUnimodalFin.trans isUnimodalFin_intCast_real_iff

private lemma isUnimodalFin_of_step_down {β : Type*} [LinearOrder β] :
    ∀ {n : ℕ} {a : Fin (n + 1) → β},
      (∀ (i : ℕ) (hi : i + 2 < n + 1),
        a ⟨i + 1, Nat.lt_of_succ_lt hi⟩ ≤
          a ⟨i, Nat.lt_trans (Nat.lt_succ_self i) (Nat.lt_of_succ_lt hi)⟩ →
        a ⟨i + 2, hi⟩ ≤ a ⟨i + 1, Nat.lt_of_succ_lt hi⟩) →
      IsUnimodalFin a
  | 0, a, _ =>
    ⟨0, isModeOfFin_zero_of_antitone fun i j _ ↦ by
      rw [Fin.eq_zero i, Fin.eq_zero j]⟩
  | n + 1, a, hstep => by
    rcases le_total (a 1) (a 0) with h10 | h01
    · have hanti : ∀ (j : ℕ) (hj : j + 1 < n + 2),
          a ⟨j + 1, hj⟩ ≤ a ⟨j, Nat.lt_of_succ_lt hj⟩ := by
        intro j
        induction j with
        | zero => intro _; exact h10
        | succ m ih =>
          intro hm
          exact hstep m hm (ih (Nat.lt_of_succ_lt hm))
      exact ⟨0, IsModeOfFin.of_adjacent (fun i _ hi ↦ absurd hi (Fin.not_lt_zero i))
        (fun j hj _ ↦ hanti j.1 hj)⟩
    · obtain ⟨m', hm'⟩ := isUnimodalFin_of_step_down (a := fun i : Fin (n + 1) ↦ a i.succ)
        fun i hi hle ↦ hstep (i + 1) (Nat.succ_lt_succ hi) hle
      obtain ⟨hleft, hright⟩ := isModeOfFin_iff_adjacent.mp hm'
      refine ⟨m'.succ, IsModeOfFin.of_adjacent (fun i hi hik ↦ ?_) (fun j hj hmj ↦ ?_)⟩
      · cases i using Fin.cases with
        | zero => exact h01
        | succ i' =>
          exact hleft i' (Nat.lt_of_succ_lt_succ hi) (Fin.succ_lt_succ_iff.mp hik)
      · cases j using Fin.cases with
        | zero => exact absurd hmj (not_le_of_gt (Fin.succ_pos m'))
        | succ j' =>
          exact hright j' (Nat.lt_of_succ_lt_succ hj) (Fin.succ_le_succ_iff.mp hmj)

end PaperUnimodality

section PolymatroidUnimodality
variable {α : Type*}

/-- Every polymatroid satisfies `(1 : ℕ∞) ≤ eRCut P 2`. -/
theorem one_le_eRCut_two (P : Polymatroid α) : (1 : ℕ∞) ≤ eRCut P 2 := by
  change ((1 : ℕ) : ℕ∞) ≤ eRCut P 2
  refine le_eRCut_iff.mpr fun F hFE hrk ↦ ?_
  have hne : (P.E \ F).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
    have hFEq : F = P.E := Set.Subset.antisymm hFE hemp
    rw [hFEq, P.rk_ground] at hrk
    omega
  exact (Set.ncard_pos (P.finite_ground.subset Set.sdiff_subset)).mpr hne

/-- Whenever `2 ≤ P.r`, the finite cut invariant `rCut P 2` satisfies `1 ≤ rCut P 2`. -/
theorem one_le_rCut_two_of_le {P : Polymatroid α} (hr : 2 ≤ P.r) : 1 ≤ rCut P 2 := by
  have hle : ((1 : ℕ) : ℕ∞) ≤ (rCut P 2 : ℕ∞) := by
    rw [coe_rCut_of_le hr]
    exact one_le_eRCut_two P
  exact Nat.cast_le.mp hle

/-- Every polymatroid satisfies `(1 : ℕ∞) ≤ eRPrimeCut P 2`. -/
theorem one_le_eRPrimeCut_two (P : Polymatroid α) : (1 : ℕ∞) ≤ eRPrimeCut P 2 := by
  rw [eRPrimeCut_eq_eRCut_dual]
  exact one_le_eRCut_two P.dual

/-- Whenever `2 ≤ excess P`, the finite dual cut invariant `rPrimeCut P 2` satisfies
`1 ≤ rPrimeCut P 2`. -/
theorem one_le_rPrimeCut_two_of_le {P : Polymatroid α} (hg : 2 ≤ excess P) :
    1 ≤ rPrimeCut P 2 := by
  rw [rPrimeCut_eq_rCut_dual_of_le P hg]
  exact one_le_rCut_two_of_le (excess_eq_dual_r P ▸ hg)

/-- When `P.r ≤ 1`, the full coefficient sequence of `X_P(y)` is antitone (`L471–473`). -/
theorem antitone_coeff_exteriorPoly_of_r_le_one {P : Polymatroid α} (hr : P.r ≤ 1) :
    Antitone (fun i : ℕ ↦ P.toBasePolymatroid.exteriorPoly.coeff i) := by
  refine antitone_nat_of_succ_le fun i ↦ ?_
  rcases eq_or_ne P.r 0 with hr0 | hrne0
  · have hhyp : ∀ j : ℕ, (hyperplanesOfCorank P j).card = 0 := fun j ↦ by
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro H hH
      have := (mem_hyperplanesOfCorank_iff.mp hH).2.2.1
      omega
    rw [coeff_exteriorPoly_eq_of_r_eq_zero hr0 i, coeff_exteriorPoly_eq_of_r_eq_zero hr0 (i + 1),
      hr0]
    simp only [hhyp, Nat.cast_zero, mul_zero, Finset.sum_const_zero, sub_zero, zero_add,
      Nat.add_sub_cancel, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self i)]
    cases i <;> simp
  · have hr1 : P.r = 1 := by omega
    rw [coeff_exteriorPoly_eq_of_r_eq_one hr1 i, coeff_exteriorPoly_eq_of_r_eq_one hr1 (i + 1),
      hr1]
    have hsum : ∀ m : ℕ, ∑ j ∈ Finset.range (m + 1),
        (Nat.choose (1 + m - 1 - j) (m - j) : ℤ) * ((hyperplanesOfCorank P j).card : ℤ) =
        ∑ j ∈ Finset.range (m + 1), ((hyperplanesOfCorank P j).card : ℤ) := fun m ↦
      Finset.sum_congr rfl fun j _ ↦ by
        rw [show 1 + m - 1 - j = m - j by omega, Nat.choose_self, Nat.cast_one, one_mul]
    rw [hsum i, hsum (i + 1), show 1 + i - 1 = i by omega, show 1 + (i + 1) - 1 = i + 1 by omega,
      Nat.choose_self, Nat.choose_self, Finset.sum_range_succ]
    have hnonneg : (0 : ℤ) ≤ ((hyperplanesOfCorank P (i + 1)).card : ℤ) :=
      Int.natCast_nonneg _
    omega

/-- When `P.r ≤ 1`, every finite prefix `Fin (n + 1)` of coefficients of `X_P(y)` is unimodal
(`L471–473`). -/
theorem isUnimodalFin_coeff_exteriorPoly_of_r_le_one {P : Polymatroid α} (hr : P.r ≤ 1) (n : ℕ) :
    IsUnimodalFin (fun i : Fin (n + 1) ↦ P.toBasePolymatroid.exteriorPoly.coeff i) :=
  IsUnimodalFin.of_antitone fun _ _ hij ↦ antitone_coeff_exteriorPoly_of_r_le_one hr hij

/-- Paper-definition real-cast form of `isUnimodalFin_coeff_exteriorPoly_of_r_le_one`
(`L471–473`). -/
theorem isPaperUnimodal_coeff_exteriorPoly_of_r_le_one {P : Polymatroid α} (hr : P.r ≤ 1)
    (n : ℕ) :
    IsPaperUnimodal (fun i : Fin (n + 1) ↦ (P.toBasePolymatroid.exteriorPoly.coeff i : ℝ)) :=
  isPaperUnimodal_intCast_real_iff.mpr (isUnimodalFin_coeff_exteriorPoly_of_r_le_one hr n)

/-- First-difference identity (`L488–492`): for `2 ≤ P.r`, `1 ≤ i`, and `(i : ℕ∞) < eRCut P 2`,
`[y^i] X_P(y) - [y^{i-1}] X_P(y) = \binom{P.r + i - 2}{i} -
\sum_{j=0}^i \binom{P.r + i - 2 - j}{i - j} |H_j(P)|`. -/
theorem coeff_exteriorPoly_sub_pred_eq_of_lt_eRCut {P : Polymatroid α} (hr : 2 ≤ P.r) {i : ℕ}
    (hi1 : 1 ≤ i) (hlt : (i : ℕ∞) < eRCut P 2) :
    P.toBasePolymatroid.exteriorPoly.coeff i - P.toBasePolymatroid.exteriorPoly.coeff (i - 1) =
      (Nat.choose (P.r + i - 2) i : ℤ) -
        ∑ j ∈ Finset.range (i + 1),
          (Nat.choose (P.r + i - 2 - j) (i - j) : ℤ) * ((hyperplanesOfCorank P j).card : ℤ) := by
  have hipred : ((i - 1 : ℕ) : ℕ∞) < eRCut P 2 :=
    lt_of_le_of_lt (Nat.cast_le.mpr (Nat.sub_le i 1)) hlt
  rw [coeff_exteriorPoly_eq_of_lt_eRCut P hlt, coeff_exteriorPoly_eq_of_lt_eRCut P hipred]
  let k := i - 1
  have hik : i = k + 1 := (Nat.sub_add_cancel hi1).symm
  rw [hik, show k + 1 - 1 = k by omega]
  have hlead : (Nat.choose (P.r + (k + 1) - 1) (k + 1) : ℤ) -
      (Nat.choose (P.r + k - 1) k : ℤ) = (Nat.choose (P.r + (k + 1) - 2) (k + 1) : ℤ) := by
    rw [show P.r + (k + 1) - 1 = (P.r + k - 1) + 1 by omega,
      show P.r + (k + 1) - 2 = P.r + k - 1 by omega,
      Nat.choose_succ_succ (P.r + k - 1) k, Nat.cast_add]
    ring
  simp only [Finset.sum_range_succ (n := k + 1), Nat.sub_self, Nat.choose_zero_right,
    Nat.cast_one, one_mul]
  have hsum : ∑ j ∈ Finset.range (k + 1),
        (Nat.choose (P.r + (k + 1) - 1 - j) (k + 1 - j) : ℤ) *
          ((hyperplanesOfCorank P j).card : ℤ) -
      ∑ j ∈ Finset.range (k + 1),
        (Nat.choose (P.r + k - 1 - j) (k - j) : ℤ) * ((hyperplanesOfCorank P j).card : ℤ) =
      ∑ j ∈ Finset.range (k + 1),
        (Nat.choose (P.r + (k + 1) - 2 - j) (k + 1 - j) : ℤ) *
          ((hyperplanesOfCorank P j).card : ℤ) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjle : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [← sub_mul, show P.r + (k + 1) - 1 - j = (P.r + k - 1 - j) + 1 by omega,
      show k + 1 - j = (k - j) + 1 by omega,
      show P.r + (k + 1) - 2 - j = P.r + k - 1 - j by omega,
      Nat.choose_succ_succ (P.r + k - 1 - j) (k - j), Nat.cast_add, add_sub_cancel_left]
  linarith [hlead, hsum]

private lemma choose_ratio_cleared (d k j : ℕ) (hj : j ≤ k + 1) :
    ((d + k + 2 : ℕ) : ℤ) * (Nat.choose (d + k + 1 - j) (k + 1 - j) : ℤ) ≤
      ((k + 2 : ℕ) : ℤ) * (Nat.choose (d + k + 2 - j) (k + 2 - j) : ℤ) := by
  have hsucc_mul : (k + 2 - j) * Nat.choose (d + k + 2 - j) (k + 2 - j) =
      (d + k + 2 - j) * Nat.choose (d + k + 1 - j) (k + 1 - j) := by
    have h := (Nat.add_one_mul_choose_eq (d + k + 1 - j) (k + 1 - j)).symm
    rw [mul_comm] at h
    rwa [show (d + k + 1 - j) + 1 = d + k + 2 - j by omega,
      show (k + 1 - j) + 1 = k + 2 - j by omega] at h
  have hcast := congrArg (Nat.cast : ℕ → ℤ) hsucc_mul
  push_cast at hcast
  have hpos : (0 : ℤ) < ((k + 2 - j : ℕ) : ℤ) := by omega
  refine le_of_mul_le_mul_left ?_ hpos
  have hcoef : ((k + 2 - j : ℕ) : ℤ) * ((d + k + 2 : ℕ) : ℤ) ≤
      ((k + 2 : ℕ) : ℤ) * ((d + k + 2 - j : ℕ) : ℤ) := by
    have hsub1 : ((k + 2 - j : ℕ) : ℤ) = (k : ℤ) + 2 - (j : ℤ) := by omega
    have hsub2 : ((d + k + 2 - j : ℕ) : ℤ) = (d : ℤ) + (k : ℤ) + 2 - (j : ℤ) := by omega
    rw [hsub1, hsub2]
    push_cast
    nlinarith
  have hc_nonneg : (0 : ℤ) ≤ (Nat.choose (d + k + 1 - j) (k + 1 - j) : ℤ) := Int.natCast_nonneg _
  calc ((k + 2 - j : ℕ) : ℤ) *
        (((d + k + 2 : ℕ) : ℤ) * (Nat.choose (d + k + 1 - j) (k + 1 - j) : ℤ))
      = (((k + 2 - j : ℕ) : ℤ) * ((d + k + 2 : ℕ) : ℤ)) *
          (Nat.choose (d + k + 1 - j) (k + 1 - j) : ℤ) := by ring
    _ ≤ (((k + 2 : ℕ) : ℤ) * ((d + k + 2 - j : ℕ) : ℤ)) *
          (Nat.choose (d + k + 1 - j) (k + 1 - j) : ℤ) :=
        mul_le_mul_of_nonneg_right hcoef hc_nonneg
    _ = ((k + 2 : ℕ) : ℤ) *
          (((d + k + 2 - j : ℕ) : ℤ) * (Nat.choose (d + k + 1 - j) (k + 1 - j) : ℤ)) := by ring
    _ = ((k + 2 : ℕ) : ℤ) *
          (((k + 2 - j : ℕ) : ℤ) * (Nat.choose (d + k + 2 - j) (k + 2 - j) : ℤ)) := by rw [hcast]
    _ = ((k + 2 - j : ℕ) : ℤ) *
          (((k + 2 : ℕ) : ℤ) * (Nat.choose (d + k + 2 - j) (k + 2 - j) : ℤ)) := by ring

/-- Claim (`L477–503`, `eRCut` form): for `2 ≤ P.r`, `1 ≤ i`, and `((i + 1 : ℕ) : ℕ∞) < eRCut P 2`,
if `[y^i] X_P(y) ≤ [y^{i-1}] X_P(y)`, then `[y^{i+1}] X_P(y) ≤ [y^i] X_P(y)`. -/
theorem coeff_exteriorPoly_succ_le_of_le_pred_of_lt_eRCut {P : Polymatroid α} (hr : 2 ≤ P.r)
    {i : ℕ} (hi1 : 1 ≤ i) (hlt : ((i + 1 : ℕ) : ℕ∞) < eRCut P 2)
    (hstep : P.toBasePolymatroid.exteriorPoly.coeff i ≤
      P.toBasePolymatroid.exteriorPoly.coeff (i - 1)) :
    P.toBasePolymatroid.exteriorPoly.coeff (i + 1) ≤
      P.toBasePolymatroid.exteriorPoly.coeff i := by
  have hi_lt : (i : ℕ∞) < eRCut P 2 := lt_of_le_of_lt (Nat.cast_le.mpr (Nat.le_succ i)) hlt
  have hΔ₁ := coeff_exteriorPoly_sub_pred_eq_of_lt_eRCut hr hi1 hi_lt
  have hΔ₂ := coeff_exteriorPoly_sub_pred_eq_of_lt_eRCut hr (by omega : 1 ≤ i + 1) hlt
  rw [Nat.add_sub_cancel] at hΔ₂
  let d := P.r - 2
  let k := i - 1
  have hlead : ((k + 2 : ℕ) : ℤ) * (Nat.choose (P.r + (i + 1) - 2) (i + 1) : ℤ) =
      ((d + k + 2 : ℕ) : ℤ) * (Nat.choose (P.r + i - 2) i : ℤ) := by
    have hnat : (k + 2) * Nat.choose (P.r + (i + 1) - 2) (i + 1) =
        (d + k + 2) * Nat.choose (P.r + i - 2) i := by
      rw [show P.r + (i + 1) - 2 = (d + k + 1) + 1 by omega, show i + 1 = (k + 1) + 1 by omega,
        show P.r + i - 2 = d + k + 1 by omega, show i = k + 1 by omega,
        show k + 2 = (k + 1) + 1 by omega, show d + k + 2 = (d + k + 1) + 1 by omega,
        mul_comm, ← Nat.add_one_mul_choose_eq]
    exact_mod_cast hnat
  have hsum_le : ((d + k + 2 : ℕ) : ℤ) *
        ∑ j ∈ Finset.range (i + 1),
          (Nat.choose (P.r + i - 2 - j) (i - j) : ℤ) * ((hyperplanesOfCorank P j).card : ℤ) ≤
      ((k + 2 : ℕ) : ℤ) *
        ∑ j ∈ Finset.range (i + 1),
          (Nat.choose (P.r + (i + 1) - 2 - j) (i + 1 - j) : ℤ) *
            ((hyperplanesOfCorank P j).card : ℤ) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hjle : j ≤ k + 1 := by have := Finset.mem_range.mp hj; omega
    have hbin := choose_ratio_cleared d k j hjle
    rw [show P.r + i - 2 - j = d + k + 1 - j by omega, show i - j = k + 1 - j by omega,
      show P.r + (i + 1) - 2 - j = d + k + 2 - j by omega, show i + 1 - j = k + 2 - j by omega,
      ← mul_assoc, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hbin (Int.natCast_nonneg _)
  rw [Finset.sum_range_succ (n := i + 1), Nat.sub_self, Nat.choose_zero_right, Nat.cast_one,
    one_mul] at hΔ₂
  have hmul_nonpos : ((k + 2 : ℕ) : ℤ) *
      (P.toBasePolymatroid.exteriorPoly.coeff (i + 1) -
        P.toBasePolymatroid.exteriorPoly.coeff i) ≤ 0 := by
    have hprod : ((d + k + 2 : ℕ) : ℤ) *
        (P.toBasePolymatroid.exteriorPoly.coeff i -
          P.toBasePolymatroid.exteriorPoly.coeff (i - 1)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg _) (sub_nonpos.mpr hstep)
    rw [hΔ₁, mul_sub] at hprod
    have hextra : (0 : ℤ) ≤ ((k + 2 : ℕ) : ℤ) * ((hyperplanesOfCorank P (i + 1)).card : ℤ) :=
      mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    rw [hΔ₂, mul_sub, mul_add]
    linarith [hlead, hsum_le, hprod, hextra]
  have hk2_pos : (0 : ℤ) < ((k + 2 : ℕ) : ℤ) := by omega
  exact sub_nonpos.mp (nonpos_of_mul_nonpos_right hmul_nonpos hk2_pos)

/-- Claim (`L477–503`, `rCut` form): for `2 ≤ P.r`, `1 ≤ i`, and `i + 1 < rCut P 2`,
if `[y^i] X_P(y) ≤ [y^{i-1}] X_P(y)`, then `[y^{i+1}] X_P(y) ≤ [y^i] X_P(y)`. -/
theorem coeff_exteriorPoly_succ_le_of_le_pred_of_lt_rCut {P : Polymatroid α} (hr : 2 ≤ P.r)
    {i : ℕ} (hi1 : 1 ≤ i) (hlt : i + 1 < rCut P 2)
    (hstep : P.toBasePolymatroid.exteriorPoly.coeff i ≤
      P.toBasePolymatroid.exteriorPoly.coeff (i - 1)) :
    P.toBasePolymatroid.exteriorPoly.coeff (i + 1) ≤
      P.toBasePolymatroid.exteriorPoly.coeff i := by
  have hlt' : ((i + 1 : ℕ) : ℕ∞) < eRCut P 2 := by
    rw [← coe_rCut_of_le hr]
    exact Nat.cast_lt.mpr hlt
  exact coeff_exteriorPoly_succ_le_of_le_pred_of_lt_eRCut hr hi1 hlt' hstep

/-- Theorem `\ref{unimodality}`(i) (`L463`, general `eRCut` prefix form): for every polymatroid
`P` and every `n : ℕ` with `(n : ℕ∞) < eRCut P 2`, the coefficient sequence
`[y^0] X_P(y), …, [y^n] X_P(y)` is unimodal. -/
theorem isUnimodalFin_coeff_exteriorPoly_of_lt_eRCut (P : Polymatroid α) {n : ℕ}
    (hn : (n : ℕ∞) < eRCut P 2) :
    IsUnimodalFin (fun i : Fin (n + 1) ↦ P.toBasePolymatroid.exteriorPoly.coeff i) := by
  rcases le_or_gt P.r 1 with hr1 | hr2
  · exact isUnimodalFin_coeff_exteriorPoly_of_r_le_one hr1 n
  · refine isUnimodalFin_of_step_down fun i hi hle ↦ ?_
    have hlt : ((i + 2 : ℕ) : ℕ∞) < eRCut P 2 :=
      lt_of_le_of_lt (Nat.cast_le.mpr (Nat.le_of_lt_succ hi)) hn
    exact coeff_exteriorPoly_succ_le_of_le_pred_of_lt_eRCut hr2 (Nat.le_add_left 1 i) hlt hle

/-- Paper-definition real-cast form of `isUnimodalFin_coeff_exteriorPoly_of_lt_eRCut`. -/
theorem isPaperUnimodal_coeff_exteriorPoly_of_lt_eRCut (P : Polymatroid α) {n : ℕ}
    (hn : (n : ℕ∞) < eRCut P 2) :
    IsPaperUnimodal (fun i : Fin (n + 1) ↦ (P.toBasePolymatroid.exteriorPoly.coeff i : ℝ)) :=
  isPaperUnimodal_intCast_real_iff.mpr (isUnimodalFin_coeff_exteriorPoly_of_lt_eRCut P hn)

/-- Prefix-length form of Theorem `\ref{unimodality}`(i) (`L463`): for `1 ≤ m` with
`(m : ℕ∞) ≤ eRCut P 2`, `fun i : Fin m ↦ [y^i] X_P(y)` is unimodal. -/
theorem isUnimodalFin_coeff_exteriorPoly_of_le_eRCut (P : Polymatroid α) {m : ℕ} (hm1 : 1 ≤ m)
    (hm : (m : ℕ∞) ≤ eRCut P 2) :
    IsUnimodalFin (fun i : Fin m ↦ P.toBasePolymatroid.exteriorPoly.coeff i) := by
  have hm_eq : (m - 1) + 1 = m := Nat.sub_add_cancel hm1
  have hlt : ((m - 1 : ℕ) : ℕ∞) < eRCut P 2 :=
    lt_of_lt_of_le (Nat.cast_lt.mpr (by omega : m - 1 < m)) hm
  exact hm_eq ▸ isUnimodalFin_coeff_exteriorPoly_of_lt_eRCut P hlt

/-- Exact `rCut P 2` form of Theorem `\ref{unimodality}`(i) (`L463`): when `2 ≤ P.r`,
`[y^0] X_P(y), …, [y^{r_2(P) - 1}] X_P(y)` (`Fin (rCut P 2) → ℤ`) is unimodal. -/
theorem isUnimodalFin_coeff_exteriorPoly_rCut (P : Polymatroid α) (hr : 2 ≤ P.r) :
    IsUnimodalFin (fun i : Fin (rCut P 2) ↦ P.toBasePolymatroid.exteriorPoly.coeff i) :=
  isUnimodalFin_coeff_exteriorPoly_of_le_eRCut P (one_le_rCut_two_of_le hr)
    (coe_rCut_of_le hr).le

/-- Exact `rCut P 2` paper-definition form of Theorem `\ref{unimodality}`(i) (`L463`) over `ℝ`
when `2 ≤ P.r`. -/
theorem isPaperUnimodal_coeff_exteriorPoly_rCut (P : Polymatroid α) (hr : 2 ≤ P.r) :
    IsPaperUnimodal
      (fun i : Fin (rCut P 2 - 1 + 1) ↦ (P.toBasePolymatroid.exteriorPoly.coeff i : ℝ)) := by
  have h1 : 1 ≤ rCut P 2 := one_le_rCut_two_of_le hr
  have hlt : ((rCut P 2 - 1 : ℕ) : ℕ∞) < eRCut P 2 := by
    rw [← coe_rCut_of_le hr]
    exact Nat.cast_lt.mpr (by omega)
  exact isPaperUnimodal_coeff_exteriorPoly_of_lt_eRCut P hlt

/-- When `excess P ≤ 1`, the full coefficient sequence of `I_P(x)` is antitone. -/
theorem antitone_coeff_interiorPoly_of_excess_le_one {P : Polymatroid α} (hg : excess P ≤ 1) :
    Antitone (fun i : ℕ ↦ P.toBasePolymatroid.interiorPoly.coeff i) := by
  have h := antitone_coeff_exteriorPoly_of_r_le_one (P := P.dual) (excess_eq_dual_r P ▸ hg)
  simpa only [dual_exteriorPoly_eq_interiorPoly] using h

/-- When `excess P ≤ 1`, every finite prefix `Fin (n + 1)` of coefficients of `I_P(x)` is
unimodal. -/
theorem isUnimodalFin_coeff_interiorPoly_of_excess_le_one {P : Polymatroid α}
    (hg : excess P ≤ 1) (n : ℕ) :
    IsUnimodalFin (fun i : Fin (n + 1) ↦ P.toBasePolymatroid.interiorPoly.coeff i) :=
  IsUnimodalFin.of_antitone fun _ _ hij ↦ antitone_coeff_interiorPoly_of_excess_le_one hg hij

/-- Paper-definition real-cast form of `isUnimodalFin_coeff_interiorPoly_of_excess_le_one`. -/
theorem isPaperUnimodal_coeff_interiorPoly_of_excess_le_one {P : Polymatroid α}
    (hg : excess P ≤ 1) (n : ℕ) :
    IsPaperUnimodal (fun i : Fin (n + 1) ↦ (P.toBasePolymatroid.interiorPoly.coeff i : ℝ)) :=
  isPaperUnimodal_intCast_real_iff.mpr (isUnimodalFin_coeff_interiorPoly_of_excess_le_one hg n)

/-- Theorem `\ref{unimodality}`(ii) (`L464`, general `eRPrimeCut` prefix form): for every
polymatroid `P` and every `n : ℕ` with `(n : ℕ∞) < eRPrimeCut P 2`, the coefficient sequence
`[x^0] I_P(x), …, [x^n] I_P(x)` is unimodal. -/
theorem isUnimodalFin_coeff_interiorPoly_of_lt_eRPrimeCut (P : Polymatroid α) {n : ℕ}
    (hn : (n : ℕ∞) < eRPrimeCut P 2) :
    IsUnimodalFin (fun i : Fin (n + 1) ↦ P.toBasePolymatroid.interiorPoly.coeff i) := by
  have h := isUnimodalFin_coeff_exteriorPoly_of_lt_eRCut P.dual (eRPrimeCut_eq_eRCut_dual P 2 ▸ hn)
  simpa only [dual_exteriorPoly_eq_interiorPoly] using h

/-- Paper-definition real-cast form of `isUnimodalFin_coeff_interiorPoly_of_lt_eRPrimeCut`. -/
theorem isPaperUnimodal_coeff_interiorPoly_of_lt_eRPrimeCut (P : Polymatroid α) {n : ℕ}
    (hn : (n : ℕ∞) < eRPrimeCut P 2) :
    IsPaperUnimodal (fun i : Fin (n + 1) ↦ (P.toBasePolymatroid.interiorPoly.coeff i : ℝ)) :=
  isPaperUnimodal_intCast_real_iff.mpr (isUnimodalFin_coeff_interiorPoly_of_lt_eRPrimeCut P hn)

/-- Prefix-length form of Theorem `\ref{unimodality}`(ii) (`L464`): for `1 ≤ m` with
`(m : ℕ∞) ≤ eRPrimeCut P 2`, `fun i : Fin m ↦ [x^i] I_P(x)` is unimodal. -/
theorem isUnimodalFin_coeff_interiorPoly_of_le_eRPrimeCut (P : Polymatroid α) {m : ℕ}
    (hm1 : 1 ≤ m) (hm : (m : ℕ∞) ≤ eRPrimeCut P 2) :
    IsUnimodalFin (fun i : Fin m ↦ P.toBasePolymatroid.interiorPoly.coeff i) := by
  have h := isUnimodalFin_coeff_exteriorPoly_of_le_eRCut P.dual hm1
    (eRPrimeCut_eq_eRCut_dual P 2 ▸ hm)
  simpa only [dual_exteriorPoly_eq_interiorPoly] using h

/-- Exact `rPrimeCut P 2` form of Theorem `\ref{unimodality}`(ii) (`L464`): when `2 ≤ excess P`,
`[x^0] I_P(x), …, [x^{r'_2(P) - 1}] I_P(x)` (`Fin (rPrimeCut P 2) → ℤ`) is unimodal. -/
theorem isUnimodalFin_coeff_interiorPoly_rPrimeCut (P : Polymatroid α) (hg : 2 ≤ excess P) :
    IsUnimodalFin (fun i : Fin (rPrimeCut P 2) ↦ P.toBasePolymatroid.interiorPoly.coeff i) :=
  isUnimodalFin_coeff_interiorPoly_of_le_eRPrimeCut P (one_le_rPrimeCut_two_of_le hg)
    (coe_rPrimeCut_of_le hg).le

/-- Exact `rPrimeCut P 2` paper-definition form of Theorem `\ref{unimodality}`(ii) (`L464`) over
`ℝ` when `2 ≤ excess P`. -/
theorem isPaperUnimodal_coeff_interiorPoly_rPrimeCut (P : Polymatroid α) (hg : 2 ≤ excess P) :
    IsPaperUnimodal
      (fun i : Fin (rPrimeCut P 2 - 1 + 1) ↦ (P.toBasePolymatroid.interiorPoly.coeff i : ℝ)) := by
  have h1 : 1 ≤ rPrimeCut P 2 := one_le_rPrimeCut_two_of_le hg
  have hlt : ((rPrimeCut P 2 - 1 : ℕ) : ℕ∞) < eRPrimeCut P 2 := by
    rw [← coe_rPrimeCut_of_le hg]
    exact Nat.cast_lt.mpr (by omega)
  exact isPaperUnimodal_coeff_interiorPoly_of_lt_eRPrimeCut P hlt

end PolymatroidUnimodality

section MatroidTutteUnimodality
variable {α : Type*}

private lemma exists_subset_rk_sdiff_add_eq_rank (M : Matroid α) [M.Finite] {k : ℕ} :
    ∀ (c : ℕ) {I : Set α}, I ⊆ M.E → I.ncard = c → M.rk (M.E \ I) + k ≤ M.rank →
      ∃ F ⊆ I, M.rk (M.E \ F) + k = M.rank
  | 0, I, hIE, hc0, hrk => by
    have hI0 : I = ∅ := (Set.ncard_eq_zero (M.ground_finite.subset hIE)).mp hc0
    subst hI0
    rw [Set.sdiff_empty, Matroid.rk_ground] at hrk
    exact ⟨∅, Set.Subset.rfl, by rw [Set.sdiff_empty, Matroid.rk_ground]; omega⟩
  | c + 1, I, hIE, hc, hrk => by
    rcases eq_or_lt_of_le hrk with heq | hlt
    · exact ⟨I, Set.Subset.rfl, heq⟩
    · have hne : I.Nonempty :=
        (Set.ncard_pos (M.ground_finite.subset hIE)).mp (by omega)
      obtain ⟨x, hxI⟩ := hne
      have hsub' : I \ {x} ⊆ M.E := Set.sdiff_subset.trans hIE
      have hcard' : (I \ {x}).ncard = c := by
        have := Set.ncard_sdiff_singleton_of_mem hxI
        omega
      have hsdiff : M.E \ (I \ {x}) = insert x (M.E \ I) := by
        ext e
        simp only [Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_insert_iff]
        refine ⟨fun ⟨heE, h⟩ ↦ ?_, fun h ↦ h.elim (fun hex ↦ ⟨hex ▸ hIE hxI, fun h' ↦ h'.2 hex⟩)
          fun ⟨heE, heI⟩ ↦ ⟨heE, fun h' ↦ heI h'.1⟩⟩
        by_cases hex : e = x
        · exact Or.inl hex
        · exact Or.inr ⟨heE, fun heI ↦ h ⟨heI, hex⟩⟩
      have hstep_rk : M.rk (insert x (M.E \ I)) ≤ M.rk (M.E \ I) + 1 := by
        let P := Polymatroid.ofMatroid M
        have h1 : P.rk {x} ≤ 1 :=
          Polymatroid.ofMatroid_isKPolymatroid_one M x
            (by rw [Polymatroid.ofMatroid_ground]; exact hIE hxI)
        have h2 : P.rk (insert x (M.E \ I)) ≤ P.rk {x} + P.rk (M.E \ I) := by
          rw [← Set.singleton_union]
          exact P.rk_union_le_add {x} (M.E \ I)
        simp only [P, Polymatroid.ofMatroid_rk] at h1 h2
        omega
      obtain ⟨F, hFI', hFrk⟩ := exists_subset_rk_sdiff_add_eq_rank M (k := k) c hsub' hcard'
        (by rw [hsdiff]; omega)
      exact ⟨F, hFI'.trans Set.sdiff_subset, hFrk⟩

private lemma lt_eRCut_ofMatroid_iff (M : Matroid α) [M.Finite] {k n : ℕ} :
    (n : ℕ∞) < eRCut (Polymatroid.ofMatroid M) k ↔
      ∀ F ⊆ M.E, M.rk (M.E \ F) + k = M.rank → n < F.ncard := by
  rw [lt_eRCut_iff]
  simp only [Polymatroid.ofMatroid_ground, Polymatroid.ofMatroid_r, Polymatroid.ofMatroid_rk]
  refine ⟨fun h F hFE hrk ↦ ?_, fun h I hIE hIcard ↦ ?_⟩
  · by_contra hle
    have hlt := h F hFE (not_lt.mp hle)
    omega
  · by_contra hle
    obtain ⟨F, hFI, hFrk⟩ :=
      exists_subset_rk_sdiff_add_eq_rank M I.ncard hIE rfl (not_lt.mp hle)
    have hFcard : F.ncard ≤ I.ncard := Set.ncard_le_ncard hFI (M.ground_finite.subset hIE)
    have hlt := h F (hFI.trans hIE) hFrk
    omega

private lemma lt_eRCut_ofMatroid_dual_iff (M : Matroid α) [M.Finite] {k n : ℕ} :
    (n : ℕ∞) < eRCut (Polymatroid.ofMatroid M✶) k ↔
      ∀ F ⊆ M.E, M.rk F + k = F.ncard → n < F.ncard := by
  rw [lt_eRCut_ofMatroid_iff M✶]
  simp only [Matroid.dual_ground]
  refine forall₂_congr fun F hFE ↦ ?_
  have hsdiff : M.E \ (M.E \ F) = F := Set.sdiff_sdiff_cancel_left hFE
  have hd := M.dual_rk_add_rank (Set.sdiff_subset : M.E \ F ⊆ M.E)
  rw [hsdiff] at hd
  have hsum_rk := M.rank_add_dual_rank
  have hcard : F.ncard + (M.E \ F).ncard = M.E.ncard := by
    have hu : F ∪ (M.E \ F) = M.E := Set.union_sdiff_cancel hFE
    have hc := Set.ncard_union_eq Set.disjoint_sdiff_right
      (M.ground_finite.subset hFE) (M.ground_finite.subset Set.sdiff_subset)
    rw [hu] at hc
    exact hc.symm
  exact imp_congr_left (by omega)

/-- Remark `L506–508` (Laurent-coefficient form for `T_M(1, y)`): for every finite matroid `M` and
every `n : ℕ` strictly below `f_2(M)` (`∀ F ⊆ M.E, M.rk (M.E \ F) + 2 = M.rank → n < F.ncard`),
the sequence `i ↦ [y^{|E| - d - i}] T_M(1, y)` on `Fin (n + 1)` is unimodal. -/
theorem isUnimodalFin_toLaurent_aeval_one_X_tuttePoly_of_lt_f2 (M : Matroid α) [M.Finite] {n : ℕ}
    (hf2 : ∀ F ⊆ M.E, M.rk (M.E \ F) + 2 = M.rank → n < F.ncard) :
    IsUnimodalFin (fun i : Fin (n + 1) ↦
      (Polynomial.toLaurent
        (MvPolynomial.aeval ![(1 : Polynomial ℤ), Polynomial.X] M.tuttePoly)).coeff
        ((M.E.ncard : ℤ) - (M.rank : ℤ) - (i.1 : ℤ))) := by
  have hn : (n : ℕ∞) < eRCut (Polymatroid.ofMatroid M) 2 :=
    (lt_eRCut_ofMatroid_iff M).mpr hf2
  have hunim := isUnimodalFin_coeff_exteriorPoly_of_lt_eRCut (Polymatroid.ofMatroid M) hn
  rw [← Matroid.toBasePolymatroid_def] at hunim
  have heq : (fun i : Fin (n + 1) ↦
      (Polynomial.toLaurent
        (MvPolynomial.aeval ![(1 : Polynomial ℤ), Polynomial.X] M.tuttePoly)).coeff
        ((M.E.ncard : ℤ) - (M.rank : ℤ) - (i.1 : ℤ))) =
      (fun i : Fin (n + 1) ↦ M.toBasePolymatroid.exteriorPoly.coeff i.1) := by
    funext i
    exact M.toLaurent_aeval_one_X_tuttePoly_apply i.1
  rwa [heq]

/-- Paper-definition real-cast form of
`isUnimodalFin_toLaurent_aeval_one_X_tuttePoly_of_lt_f2`. -/
theorem isPaperUnimodal_toLaurent_aeval_one_X_tuttePoly_of_lt_f2 (M : Matroid α) [M.Finite]
    {n : ℕ} (hf2 : ∀ F ⊆ M.E, M.rk (M.E \ F) + 2 = M.rank → n < F.ncard) :
    IsPaperUnimodal (fun i : Fin (n + 1) ↦
      (((Polynomial.toLaurent
        (MvPolynomial.aeval ![(1 : Polynomial ℤ), Polynomial.X] M.tuttePoly)).coeff
        ((M.E.ncard : ℤ) - (M.rank : ℤ) - (i.1 : ℤ)) : ℤ) : ℝ)) :=
  isPaperUnimodal_intCast_real_iff.mpr
    (isUnimodalFin_toLaurent_aeval_one_X_tuttePoly_of_lt_f2 M hf2)

/-- Remark `L506–508` (`Polynomial.coeff` form for `T_M(1, y)`): when `n ≤ M.E.ncard - M.rank` and
`n < f_2(M)`, `i ↦ (T_M(1, Y)).coeff (|E| - d - i)` on `Fin (n + 1)` is unimodal. -/
theorem isUnimodalFin_coeff_aeval_one_X_tuttePoly_of_lt_f2 (M : Matroid α) [M.Finite] {n : ℕ}
    (hn_corank : n ≤ M.E.ncard - M.rank)
    (hf2 : ∀ F ⊆ M.E, M.rk (M.E \ F) + 2 = M.rank → n < F.ncard) :
    IsUnimodalFin (fun i : Fin (n + 1) ↦
      (MvPolynomial.aeval ![(1 : Polynomial ℤ), Polynomial.X] M.tuttePoly).coeff
        (M.E.ncard - M.rank - i.1)) := by
  have hn : (n : ℕ∞) < eRCut (Polymatroid.ofMatroid M) 2 :=
    (lt_eRCut_ofMatroid_iff M).mpr hf2
  have hunim := isUnimodalFin_coeff_exteriorPoly_of_lt_eRCut (Polymatroid.ofMatroid M) hn
  rw [← Matroid.toBasePolymatroid_def] at hunim
  have heq : (fun i : Fin (n + 1) ↦
      (MvPolynomial.aeval ![(1 : Polynomial ℤ), Polynomial.X] M.tuttePoly).coeff
        (M.E.ncard - M.rank - i.1)) =
      (fun i : Fin (n + 1) ↦ M.toBasePolymatroid.exteriorPoly.coeff i.1) := by
    funext i
    exact M.coeff_aeval_one_X_tuttePoly_eq_coeff_exteriorPoly (by omega)
  rwa [heq]

/-- Paper-definition real-cast form of `isUnimodalFin_coeff_aeval_one_X_tuttePoly_of_lt_f2`. -/
theorem isPaperUnimodal_coeff_aeval_one_X_tuttePoly_of_lt_f2 (M : Matroid α) [M.Finite] {n : ℕ}
    (hn_corank : n ≤ M.E.ncard - M.rank)
    (hf2 : ∀ F ⊆ M.E, M.rk (M.E \ F) + 2 = M.rank → n < F.ncard) :
    IsPaperUnimodal (fun i : Fin (n + 1) ↦
      (((MvPolynomial.aeval ![(1 : Polynomial ℤ), Polynomial.X] M.tuttePoly).coeff
        (M.E.ncard - M.rank - i.1) : ℤ) : ℝ)) :=
  isPaperUnimodal_intCast_real_iff.mpr
    (isUnimodalFin_coeff_aeval_one_X_tuttePoly_of_lt_f2 M hn_corank hf2)

/-- Remark `L506–508` (Laurent-coefficient form for `T_M(x, 1)` via `M✶`): for every finite
matroid `M` and every `n : ℕ` strictly below `f'_2(M)`
(`∀ F ⊆ M.E, M.rk F + 2 = F.ncard → n < F.ncard`), the sequence `i ↦ [x^{d - i}] T_M(x, 1)` on
`Fin (n + 1)` is unimodal. -/
theorem isUnimodalFin_toLaurent_aeval_X_one_tuttePoly_of_lt_fPrime2 (M : Matroid α) [M.Finite]
    {n : ℕ} (hf2' : ∀ F ⊆ M.E, M.rk F + 2 = F.ncard → n < F.ncard) :
    IsUnimodalFin (fun i : Fin (n + 1) ↦
      (Polynomial.toLaurent
        (MvPolynomial.aeval ![Polynomial.X, (1 : Polynomial ℤ)] M.tuttePoly)).coeff
        ((M.rank : ℤ) - (i.1 : ℤ))) := by
  have hn : (n : ℕ∞) < eRCut (Polymatroid.ofMatroid M✶) 2 :=
    (lt_eRCut_ofMatroid_dual_iff M).mpr hf2'
  have hunim := isUnimodalFin_coeff_exteriorPoly_of_lt_eRCut (Polymatroid.ofMatroid M✶) hn
  rw [← Matroid.toBasePolymatroid_def, Matroid.dual_toBasePolymatroid_exteriorPoly] at hunim
  have heq : (fun i : Fin (n + 1) ↦
      (Polynomial.toLaurent
        (MvPolynomial.aeval ![Polynomial.X, (1 : Polynomial ℤ)] M.tuttePoly)).coeff
        ((M.rank : ℤ) - (i.1 : ℤ))) =
      (fun i : Fin (n + 1) ↦ M.toBasePolymatroid.interiorPoly.coeff i.1) := by
    funext i
    exact M.toLaurent_aeval_X_one_tuttePoly_apply i.1
  rwa [heq]

/-- Paper-definition real-cast form of
`isUnimodalFin_toLaurent_aeval_X_one_tuttePoly_of_lt_fPrime2`. -/
theorem isPaperUnimodal_toLaurent_aeval_X_one_tuttePoly_of_lt_fPrime2 (M : Matroid α) [M.Finite]
    {n : ℕ} (hf2' : ∀ F ⊆ M.E, M.rk F + 2 = F.ncard → n < F.ncard) :
    IsPaperUnimodal (fun i : Fin (n + 1) ↦
      (((Polynomial.toLaurent
        (MvPolynomial.aeval ![Polynomial.X, (1 : Polynomial ℤ)] M.tuttePoly)).coeff
        ((M.rank : ℤ) - (i.1 : ℤ)) : ℤ) : ℝ)) :=
  isPaperUnimodal_intCast_real_iff.mpr
    (isUnimodalFin_toLaurent_aeval_X_one_tuttePoly_of_lt_fPrime2 M hf2')

/-- Remark `L506–508` (`Polynomial.coeff` form for `T_M(x, 1)` via `M✶`): when `n ≤ M.rank` and
`n < f'_2(M)`, `i ↦ (T_M(X, 1)).coeff (d - i)` on `Fin (n + 1)` is unimodal. -/
theorem isUnimodalFin_coeff_aeval_X_one_tuttePoly_of_lt_fPrime2 (M : Matroid α) [M.Finite] {n : ℕ}
    (hn_rk : n ≤ M.rank) (hf2' : ∀ F ⊆ M.E, M.rk F + 2 = F.ncard → n < F.ncard) :
    IsUnimodalFin (fun i : Fin (n + 1) ↦
      (MvPolynomial.aeval ![Polynomial.X, (1 : Polynomial ℤ)] M.tuttePoly).coeff
        (M.rank - i.1)) := by
  have hn : (n : ℕ∞) < eRCut (Polymatroid.ofMatroid M✶) 2 :=
    (lt_eRCut_ofMatroid_dual_iff M).mpr hf2'
  have hunim := isUnimodalFin_coeff_exteriorPoly_of_lt_eRCut (Polymatroid.ofMatroid M✶) hn
  rw [← Matroid.toBasePolymatroid_def, Matroid.dual_toBasePolymatroid_exteriorPoly] at hunim
  have heq : (fun i : Fin (n + 1) ↦
      (MvPolynomial.aeval ![Polynomial.X, (1 : Polynomial ℤ)] M.tuttePoly).coeff (M.rank - i.1)) =
      (fun i : Fin (n + 1) ↦ M.toBasePolymatroid.interiorPoly.coeff i.1) := by
    funext i
    exact M.coeff_aeval_X_one_tuttePoly_eq_coeff_interiorPoly (by omega)
  rwa [heq]

/-- Paper-definition real-cast form of `isUnimodalFin_coeff_aeval_X_one_tuttePoly_of_lt_fPrime2`. -/
theorem isPaperUnimodal_coeff_aeval_X_one_tuttePoly_of_lt_fPrime2 (M : Matroid α) [M.Finite]
    {n : ℕ} (hn_rk : n ≤ M.rank) (hf2' : ∀ F ⊆ M.E, M.rk F + 2 = F.ncard → n < F.ncard) :
    IsPaperUnimodal (fun i : Fin (n + 1) ↦
      (((MvPolynomial.aeval ![Polynomial.X, (1 : Polynomial ℤ)] M.tuttePoly).coeff
        (M.rank - i.1) : ℤ) : ℝ)) :=
  isPaperUnimodal_intCast_real_iff.mpr
    (isUnimodalFin_coeff_aeval_X_one_tuttePoly_of_lt_fPrime2 M hn_rk hf2')

end MatroidTutteUnimodality

end Papers.arxiv_2509_22142
